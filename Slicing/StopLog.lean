module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A maximum principle for the stopping comparison in §5.1

The vertical axis has variance rate one. Each horizontal driver has the
displacement vector given by a column of the factor of the covariance.
A comparison by second derivatives avoids any choice of Brownian paths.
-/

noncomputable section
namespace Slicing.StopLog
open Finset Filter Topology

/-- A twice differentiable test along one direction, with specified
second derivative at zero. -/
def Second (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ d : ℝ → ℝ, (∀ t, HasDerivAt f (d t) t) ∧ HasDerivAt d c 0

namespace Second
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem nonpos (h : Second f a) (hm : IsLocalMax f 0) : a ≤ 0 := by
  obtain ⟨d,hd,hdd⟩ := h
  have e : deriv f = d := funext fun t => (hd t).deriv
  have h2 : deriv (deriv f) 0 = a := by rw [e, hdd.deriv]
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos (h2.symm ▸ hp : deriv (deriv f) 0 > 0)
    hm.deriv_eq_zero (hd 0).continuousAt
  have eq : f =ᶠ[𝓝 0] fun _ => f 0 := by
    exact (show ∀ᶠ t in 𝓝 0, f t ≤ f 0 from hm).mp
      ((show ∀ᶠ t in 𝓝 0, f 0 ≤ f t from hmin).mono fun _ h₁ h₂ => le_antisymm h₂ h₁)
  rw [eq.deriv.deriv_eq] at h2
  simp at h2
  exact hp.ne h2

theorem add (h : Second f a) (k : Second g b) :
    Second (fun t => f t + g t) (a+b) := by
  obtain ⟨d,hd,hdd⟩ := h
  obtain ⟨e,he,hee⟩ := k
  exact ⟨fun t => d t + e t, fun t => (hd t).fun_add (he t), hdd.fun_add hee⟩

theorem sub (h : Second f a) (k : Second g b) :
    Second (fun t => f t - g t) (a-b) := by
  obtain ⟨d,hd,hdd⟩ := h
  obtain ⟨e,he,hee⟩ := k
  exact ⟨fun t => d t - e t, fun t => (hd t).fun_sub (he t), hdd.fun_sub hee⟩

theorem mul (s : ℝ) (h : Second f a) : Second (fun t => s * f t) (s*a) := by
  obtain ⟨d,hd,hdd⟩ := h
  exact ⟨fun t => s * d t, fun t => (hd t).const_mul s, hdd.const_mul s⟩

theorem sum {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ} {c : ι → ℝ}
    (h : ∀ i, Second (F i) (c i)) :
    Second (fun t => ∑ i, F i t) (∑ i, c i) := by
  unfold Second at h
  choose d hd hdd using h
  exact ⟨fun t => ∑ i, d i t, fun t => HasDerivAt.fun_sum
    (A := F) (A' := fun i => d i t) (fun i _ => hd i t), HasDerivAt.fun_sum
    (A := d) (A' := c) (fun i _ => hdd i)⟩

theorem const (s : ℝ) : Second (fun _ => s) 0 :=
  ⟨fun _ => 0, fun t => hasDerivAt_const t s, hasDerivAt_const 0 _⟩

theorem affine (s v : ℝ) : Second (fun t => s + t*v) 0 := by
  refine ⟨fun _ => v, fun t => ?_, hasDerivAt_const 0 _⟩
  simpa using ((hasDerivAt_id' t).mul_const v).const_add s

theorem square (s v : ℝ) : Second (fun t => (s + t*v)^2) (2*v^2) := by
  have h (t : ℝ) : HasDerivAt (fun u => s + u*v) v t := by
    simpa using ((hasDerivAt_id' t).mul_const v).const_add s
  refine ⟨fun t => 2*(s+t*v)*v, fun t => ?_, ?_⟩
  · simpa using (h t).fun_pow 2
  · convert ((h 0).const_mul 2).mul_const v using 1
    ring

theorem exp (s v : ℝ) : Second (fun t => Real.exp (s + t*v)) (Real.exp s * v^2) := by
  have h (t : ℝ) : HasDerivAt (fun u => s + u*v) v t := by
    simpa using ((hasDerivAt_id' t).mul_const v).const_add s
  refine ⟨fun t => Real.exp (s+t*v)*v, fun t => (h t).exp, ?_⟩
  simpa [pow_two, mul_assoc] using (h 0).exp.mul_const v

theorem log_sq (s v a : ℝ) (ha : 0 < a) :
    Second (fun t => Real.log ((s+t*v)^2+a))
      (((2*(s^2+a) - 4*s^2)/(s^2+a)^2)*v^2) := by
  have h (t : ℝ) : HasDerivAt (fun u => s + u*v) v t := by
    simpa using ((hasDerivAt_id' t).mul_const v).const_add s
  have q (t : ℝ) : HasDerivAt (fun u => (s+u*v)^2+a) (2*(s+t*v)*v) t := by
    simpa using ((h t).fun_pow 2).add_const a
  refine ⟨fun t => 2*(s+t*v)*v / ((s+t*v)^2+a), fun t => (q t).log (by positivity), ?_⟩
  convert (((h 0).const_mul 2).mul_const v).div (q 0) (by positivity) using 1
  · simp
    ring

end Second

variable {n d k : ℕ}
abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Factor (n d : ℕ) := Fin n → Fin d → ℝ

def dir (U : Factor n d) (x : Space n) (l : Fin d) (t : ℝ) : Space n :=
  fun i => x i + t*U i l

/-- The second derivative in height plus the sum of the second derivatives
along the horizontal drivers. -/
def Trace (U : Factor n d) (x : Space n) (y : ℝ) (F : Space n → ℝ → ℝ) (L : ℝ) : Prop :=
  ∃ (v : ℝ) (w : Fin d → ℝ), Second (fun t => F x (y+t)) v ∧
    (∀ l, Second (fun t => F (dir U x l t) y) (w l)) ∧ v + ∑ l, w l = L

namespace Trace
variable {U : Factor n d} {x : Space n} {y : ℝ} {F G : Space n → ℝ → ℝ} {a b : ℝ}

theorem add (h : Trace U x y F a) (k : Trace U x y G b) :
    Trace U x y (fun z r => F z r + G z r) (a+b) := by
  obtain ⟨v,w,hv,hw,rfl⟩ := h
  obtain ⟨v',w',hv',hw',rfl⟩ := k
  exact ⟨v+v',fun l => w l + w' l, hv.add hv', fun l => (hw l).add (hw' l),
    by rw [sum_add_distrib]; ring⟩

theorem sub (h : Trace U x y F a) (k : Trace U x y G b) :
    Trace U x y (fun z r => F z r - G z r) (a-b) := by
  obtain ⟨v,w,hv,hw,rfl⟩ := h
  obtain ⟨v',w',hv',hw',rfl⟩ := k
  exact ⟨v-v',fun l => w l - w' l, hv.sub hv', fun l => (hw l).sub (hw' l),
    by rw [sum_sub_distrib]; ring⟩

theorem mul (s : ℝ) (h : Trace U x y F a) :
    Trace U x y (fun z r => s * F z r) (s*a) := by
  obtain ⟨v,w,hv,hw,rfl⟩ := h
  exact ⟨s*v,fun l => s*w l, hv.mul s, fun l => (hw l).mul s,
    by rw [← mul_sum, mul_add]⟩

theorem sum {ι : Type*} [Fintype ι] {f : ι → Space n → ℝ → ℝ} {c : ι → ℝ}
    (h : ∀ i, Trace U x y (f i) (c i)) :
    Trace U x y (fun z r => ∑ i, f i z r) (∑ i, c i) := by
  unfold Trace at h
  choose v w hv hw he using h
  refine ⟨∑ i, v i,fun l => ∑ i, w i l,
    Second.sum (F := fun i t => f i x (y+t)) hv, fun l =>
      Second.sum (F := fun i t => f i (dir U x l t) y) (fun i => hw i l), ?_⟩
  rw [sum_comm (f := fun l i => w i l), ← sum_add_distrib]
  exact sum_congr rfl fun i _ => he i

theorem const (s : ℝ) : Trace U x y (fun _ _ => s) 0 :=
  ⟨0, fun _ => 0, Second.const _, fun _ => Second.const _, by simp⟩

theorem height : Trace U x y (fun _ r => r) 0 :=
  ⟨0, fun _ => 0, by simpa using Second.affine y 1, fun _ => Second.const _, by simp⟩

theorem height_sq : Trace U x y (fun _ r => r^2) 2 :=
  ⟨2, fun _ => 0, by simpa using Second.square y 1, fun _ => Second.const _, by simp⟩

theorem coord (i : Fin n) : Trace U x y (fun z _ => z i) 0 :=
  ⟨0, fun _ => 0, Second.const _, fun _ => Second.affine _ _, by simp⟩

theorem coord_sq (i : Fin n) :
    Trace U x y (fun z _ => (z i)^2) (2 * ∑ l, (U i l)^2) :=
  ⟨0, fun l => 2*(U i l)^2, Second.const _, fun _ => Second.square _ _,
    by rw [← mul_sum, zero_add]⟩

end Trace

def lin (u x : Space n) : ℝ := ∑ i, u i * x i

def variance (U : Factor n d) (u : Space n) : ℝ :=
  ∑ l, (∑ i, u i * U i l)^2

theorem variance_nn (U : Factor n d) (u : Space n) : 0 ≤ variance U u :=
  sum_nonneg fun _ _ => sq_nonneg _

def scoreSq (U : Factor n d) (u : Space n) (b ε : ℝ) (x : Space n) (y : ℝ) :=
  (b + lin u x)^2 + (y^2 * variance U u + ε^2)

def row (U : Factor n d) (u : Space n) (b ε : ℝ) (x : Space n) (y : ℝ) :=
  Real.log (scoreSq U u b ε x y)

theorem row_trace (U : Factor n d) (u : Space n) (b : ℝ) {ε : ℝ} (he : 0 < ε)
    (x : Space n) (y : ℝ) :
    Trace U x y (row U u b ε)
      (4 * ε^2 * variance U u / (scoreSq U u b ε x y)^2) := by
  let s := b + lin u x
  let a := variance U u
  let q := scoreSq U u b ε x y
  let w (l : Fin d) := ∑ i, u i * U i l
  have ha : 0 ≤ a := variance_nn U u
  have hq : q = s^2 + (y^2*a+ε^2) := rfl
  have hsum : ∑ l, (w l)^2 = a := rfl
  refine ⟨((2*q-4*(y^2*a))/q^2)*a,fun l => ((2*q-4*s^2)/q^2)*(w l)^2,?_,?_,?_⟩
  · have h := Second.log_sq (y * Real.sqrt a) (Real.sqrt a) (s^2 + ε^2)
      (by positivity)
    have eq (t : ℝ) : (y * Real.sqrt a + t * Real.sqrt a)^2 + (s^2 + ε^2) =
        scoreSq U u b ε x (y+t) := by
      change _ = s^2 + ((y+t)^2*a+ε^2)
      rw [← add_mul, mul_pow, Real.sq_sqrt ha]; ring
    simp_rw [eq, mul_pow, Real.sq_sqrt ha] at h
    rw [show y^2*a + (s^2 + ε^2) = q by rw [hq]; ring] at h
    exact h
  · intro l
    have e (t : ℝ) : b + lin u (dir U x l t) = s + t * w l := by
      unfold lin dir s w lin
      simp_rw [mul_add, sum_add_distrib, mul_sum]
      rw [add_assoc]
      congr 2
      apply sum_congr rfl
      intro i _
      ring
    simp only [row, scoreSq, e]
    exact Second.log_sq s (w l) (y^2*a+ε^2) (by positivity)
  · rw [← mul_sum, hsum]
    change _ = 4 * ε^2 * a / q^2
    rw [hq]
    ring


def inside (r x : Space n) := ∀ i, |x i| ≤ r i

/-- Weak maximum principle for a rectangular strip, with degenerate horizontal covariance
permitted. This includes a test independent of all the horizontal coordinates. -/
theorem box_maximum (U : Factor n d) (r : Space n) (m : ℝ) (F : Space n → ℝ → ℝ)
    (hc : Continuous (fun p : Space n × ℝ => F p.1 p.2))
    (ht : ∀ x y, inside r x → 0 ≤ y → y ≤ m → ∃ L, Trace U x y F L ∧ 0 ≤ L)
    (hb : ∀ x y, inside r x → 0 ≤ y → y ≤ m →
       (y = 0 ∨ y = m ∨ ∃ i, |x i| = r i) → F x y ≤ 0)
    {z : Space n} {s : ℝ} (hz : inside r z) (hs : 0 ≤ s) (hs' : s ≤ m) :
    F z s ≤ 0 := by
  by_contra! hgt
  let δ := F z s / (1 + m^2)
  have hd : 0 < δ := div_pos hgt (by positivity)
  have hδ : δ*m^2 < F z s := by
    simpa [δ, div_mul_cancel₀ _ (show 1+m^2 ≠ (0:ℝ) by positivity)] using
      (mul_lt_mul_of_pos_left (show m^2 < 1+m^2 by linarith) hd)
  let G (v : Space n × ℝ) := F v.1 v.2 + δ*v.2^2
  let K := Set.Icc (-r,(0:ℝ)) (r,m)
  have hK (x : Space n) (y : ℝ) : (x,y) ∈ K ↔ inside r x ∧ 0 ≤ y ∧ y ≤ m := by
    simp only [K, Set.mem_Icc, Prod.mk_le_mk, Pi.le_def, Pi.neg_apply, inside, abs_le,
      forall_and]
    tauto
  have hmem := (hK z s).mpr ⟨hz,hs,hs'⟩
  have hcg : Continuous G := hc.add (continuous_const.mul (continuous_snd.pow 2))
  obtain ⟨⟨x,y⟩,he,hmax⟩ := (show IsCompact K from isCompact_Icc).exists_isMaxOn
    ⟨(z,s),hmem⟩ hcg.continuousOn
  obtain ⟨hx,hy,hy'⟩ := (hK x y).mp he
  have hxy : F z s + δ*s^2 ≤ F x y + δ*y^2 := hmax hmem
  have hfx : 0 < F x y := by
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hy' 2) hd.le
    linarith only [hδ,hxy,hu,mul_nonneg hd.le (sq_nonneg s)]
  have hn := mt (hb x y hx hy hy') hfx.not_ge
  push Not at hn
  have hv : IsLocalMax (fun t => G (x,y+t)) 0 := by
    have ha : ∀ᶠ t in 𝓝 (0:ℝ), y+t ∈ Set.Icc 0 m := by
      have hc' : ContinuousAt (fun t : ℝ => y+t) 0 := by fun_prop
      exact hc'.eventually (Icc_mem_nhds (by simpa using lt_of_le_of_ne hy hn.1.symm)
        (by simpa using lt_of_le_of_ne hy' hn.2.1))
    change ∀ᶠ t in 𝓝 (0:ℝ), G (x,y+t) ≤ G (x,y+0)
    rw [add_zero]
    exact ha.mono fun t ht' => hmax ((hK x _).mpr ⟨hx,ht'⟩)
  have hw (l : Fin d) : IsLocalMax (fun t => G (dir U x l t,y)) 0 := by
    have ha : ∀ᶠ t in 𝓝 (0:ℝ), inside r (dir U x l t) := by
      apply eventually_all.mpr
      intro i
      have hc' : ContinuousAt (fun t : ℝ => |x i + t * U i l|) 0 := by fun_prop
      exact (hc'.eventually (gt_mem_nhds (show |x i + 0 * U i l| < r i by
        simpa using lt_of_le_of_ne (hx i) (hn.2.2 i)))).mono fun _ hh => hh.le
    change ∀ᶠ t in 𝓝 (0:ℝ), G (dir U x l t,y) ≤ G (dir U x l 0,y)
    rw [show dir U x l 0 = x by funext i; simp [dir]]
    exact ha.mono fun t ht' => hmax ((hK _ y).mpr ⟨ht',hy,hy'⟩)
  obtain ⟨L,hL,hL'⟩ := ht x y hx hy hy'
  obtain ⟨v,w,hv',hw',heq⟩ := hL.add (Trace.height_sq.mul δ)
  have hc' : v + ∑ l, w l ≤ 0 := add_nonpos (hv'.nonpos hv)
    (sum_nonpos fun l _ => (hw' l).nonpos (hw l))
  rw [heq] at hc'
  linarith only [hc',hd,hL']

end Slicing.StopLog
