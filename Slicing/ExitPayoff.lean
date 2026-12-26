module

public import Slicing.StopLogCompare
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Combination
public import Slicing.LineTest

@[expose] public section

/-!
# Different quadratic coefficients at the two heights

The correction for a quadratic that appears only at the top is the
harmonic extension y‖x‖² + y(m²−y²) tr(UUᵀ)/3. This retains its exact
contribution, including when it has a negative coefficient in the
comparison of the upper and lower tests.
-/
noncomputable section
namespace Slicing.StopLog
open Finset
variable {n d k : ℕ} {U : Factor n d} {x : Space n} {y : ℝ}

theorem Second.unique {f : ℝ → ℝ} {a b : ℝ} (h : Second f a) (k : Second f b) : a = b := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,k⟩ := k
  have e : u = v := funext fun t => (hu t).unique (hv t)
  subst v
  exact h.unique k

theorem Trace.by_height {F : Space n → ℝ} {L : ℝ}
    (h : Trace U x y (fun z _ => F z) L) :
    Trace U x y (fun z t => t * F z) (y * L) := by
  obtain ⟨v,w,hv,hw,rfl⟩ := h
  have hz := hv.unique (Second.const _)
  refine ⟨0,fun l => y*w l, ?_, fun l => (hw l).mul y, by rw [hz,zero_add,zero_add,mul_sum]⟩
  have ht : Second (fun t => y+t) 0 := by simpa using Second.affine y 1
  simpa [mul_comm] using ht.mul (F x)

theorem Trace.height_cube : Trace U x y (fun _ t => t^3) (6*y) := by
  refine ⟨6*y, fun _ => 0, ?_, fun _ => Second.const _, by simp⟩
  have h (t : ℝ) : HasDerivAt (fun z => y+z) 1 t := (hasDerivAt_id' t).const_add y
  refine ⟨fun t => 3*(y+t)^2,fun t => ?_, ?_⟩
  · simpa using (h t).fun_pow 3
  · convert ((h 0).fun_pow 2).const_mul 3 using 1
    simp
    ring

theorem Trace.pay (c : Space n) (p : ℝ) :
    Trace U x y (fun z _ => penalty c p z) (2*p*total U) := by
  have hlin : Trace U x y (fun z _ => lin c z) 0 := by
    simpa [lin] using (Trace.sum (U := U) (x := x) (y := y)
      (f := fun i z _ => c i * z i) (c := fun i => c i * 0)
      (fun i => (Trace.coord i).mul (c i)))
  have hsq : Trace U x y (fun z _ => ∑ i, (z i)^2) (2 * total U) := by
    simp only [total, power, mul_sum]
    exact Trace.sum (f := fun i z _ => (z i)^2) (fun i => by
      simpa only [mul_sum] using (Trace.coord_sq (U := U) (x := x) (y := y) i))
  convert hlin.add (hsq.mul p) using 1
  · rfl
  · ring

def interpolate (c v : Space n) (p q A C m : ℝ) (x : Space n) (y : ℝ) :=
  penalty c p x + A + (1/m)*(y*((penalty v q x + C)-(penalty c p x + A)))

def correction (p q m y : ℝ) :=
  p*(m*y-y^2) + ((q-p)/(3*m))*(m^2*y-y^3)

theorem correction_nn {p q m y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : 0 < m)
    (hy : 0 ≤ y) (hy' : y ≤ m) : 0 ≤ correction p q m y := by
  have h : correction p q m y = y*(m-y)*(p*(2*m-y)+q*(m+y))/(3*m) := by
    unfold correction
    field_simp
    ring
  rw [h]
  have h₁ : 0 ≤ m-y := by linarith
  have h₂ : 0 ≤ 2*m-y := by linarith
  positivity

def extension (U : Factor n d) (c v : Space n) (p q A C m : ℝ) (x : Space n) (y : ℝ) :=
  interpolate c v p q A C m x y + total U * correction p q m y

theorem extension_trace (U : Factor n d) (c v : Space n) (p q A C m : ℝ) (x : Space n) (y : ℝ) :
    Trace U x y (extension U c v p q A C m) 0 := by
  have h₀ := (Trace.pay (U:=U) (x:=x) (y:=y) c p).add (Trace.const A)
  have h₁ := (Trace.pay (U:=U) (x:=x) (y:=y) v q).add (Trace.const C)
  have hI := h₀.add (((h₁.sub h₀).by_height).mul (1/m))
  have hT : Trace U x y (fun _ t => t) 0 := Trace.height
  have hJ := ((((hT.mul m).sub Trace.height_sq).mul p).add
    ((((hT.mul (m^2)).sub Trace.height_cube)).mul ((q-p)/(3*m)))).mul (total U)
  convert hI.add hJ using 1
  · rfl
  · rw [div_mul_eq_div_div, div_right_comm (q-p) 3 m]
    ring

/-- Upper and lower quadratics may differ. The bound on their difference
is only used in the exponentially small side term. -/
theorem split_comparison (U : Factor n d) (u : Fin k → Space n) (b : Fin k → ℝ)
    (r a c v : Space n) {p q m ε : ℝ} (A C D : ℝ)
    (he : 0 < ε) (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : 0 < m) (hd : 0 ≤ D)
    (hr : ∀ i, 0 ≤ r i) (ha : ∀ i, (a i)^2 * power U i * m^2 ≤ 1)
    (hlo : ∀ x, inside r x → logs U u b ε x 0 ≤ penalty c p x + A)
    (hhi : ∀ x, inside r x → logs U u b ε x m ≤ penalty v q x + C)
    (hdiff : ∀ x, inside r x → penalty v q x + C - (penalty c p x + A) ≤ D)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ m) :
    logs U u b ε 0 s ≤ A + (s/m)*(C-A) + total U * correction p q m s +
      4 * D * ∑ i, Real.exp (-(a i*r i)) := by
  let F := fun x y => logs U u b ε x y - extension U c v p q A C m x y
  have h : F 0 s ≤ 4 * D * ∑ i, Real.exp (-(a i*r i)) := by
    refine two_heights U r a hm hd hr ha F ((logs_continuous U u b he).sub ?_)
      ?_ ?_ ?_ ?_ hs hs'
    · unfold extension interpolate correction penalty lin
      fun_prop
    · intro x y _ _ _
      obtain ⟨L,h,hL⟩ := logs_trace U u b he x y
      exact ⟨_,h.sub (extension_trace U c v p q A C m x y), by rwa [sub_zero]⟩
    · intro x hx
      apply sub_nonpos.mpr
      simpa [extension,interpolate,correction] using hlo x hx
    · intro x hx
      apply sub_nonpos.mpr
      refine (hhi x hx).trans_eq ?_
      have heq : correction p q m m = 0 := by unfold correction; ring
      rw [extension,heq]
      unfold interpolate
      field_simp
      ring
    · intro x y hx hy hy' _
      have huv := (logs_mono U u b he x hy hy').trans (hhi x hx)
      have hcost := mul_nonneg (total_nn U) (correction_nn hp hq hm hy hy')
      have hcoef : 0 ≤ 1-y/m := sub_nonneg.mpr ((div_le_one hm).mpr hy')
      have hI := (mul_le_mul_of_nonneg_left (hdiff x hx) hcoef).trans
        (mul_le_of_le_one_left hd (sub_le_self _ (div_nonneg hy hm.le)))
      unfold F extension interpolate
      rw [← mul_assoc, one_div, inv_mul_eq_div]
      linarith only [huv,hcost,hI]
  have hz (c : Space n) (p : ℝ) : penalty c p 0 = 0 := by simp [penalty,lin]
  unfold F extension interpolate at h
  rw [hz,hz,zero_add,zero_add,← mul_assoc, one_div, inv_mul_eq_div] at h
  linarith only [h]

end Slicing.StopLog
end
end

@[expose] public section

/-! # Centered quadratic tests on a full-rank driver space
If a centered combination of first and second moments is bounded above
by zero everywhere, it vanishes identically. The proof averages a single
coordinate at a time. No nonsingularity of the actual covariance is needed. -/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog
variable {d k : ℕ}

def ident (d : ℕ) : Factor d d := fun i l => if i = l then 1 else 0

@[simp] theorem identity_variance (u : Space d) :
    variance (ident d) u = ∑ i, (u i)^2 := by simp [variance,ident]

@[simp] theorem identity_power (i : Fin d) :
    power (ident d) i = 1 := by simp [power,ident,ite_pow]

def center (u : Fin k → Space d) (a b : Fin k → ℝ) (v : ℝ)
    (I : Finset (Fin d)) (x : Space d) :=
  ∑ j, (a j * lin (u j) x + b j * ((lin (u j) x)^2 - v * ∑ i ∈ I, (u j i)^2))

def shift (x : Space d) (i : Fin d) (t : ℝ) (r : Fin d) :=
  x r + if r = i then t else 0

theorem lin_shift (u x : Space d) (i : Fin d) (t : ℝ) :
    lin u (shift x i t) = lin u x + t*u i := by
  simp [lin,shift,mul_add,sum_add_distrib,mul_comm]

theorem shift_poly (u : Fin k → Space d) (a b : Fin k → ℝ) (v : ℝ)
    {I : Finset (Fin d)} {i : Fin d} (hi : i ∉ I) (x : Space d) :
    ∃ A B : ℝ, ∀ t, center u a b v (insert i I) (shift x i t) =
      center u a b v I x + A*t + B*(t^2-v) := by
  refine ⟨∑ j, (a j*(u j i)+2*b j*lin (u j) x*(u j i)),
    ∑ j, b j*(u j i)^2, fun t => ?_⟩
  simp only [center, sum_insert hi,lin_shift,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem scalar {v A B C : ℝ} (hv : 0 < v)
    (h : ∀ t, C + A*t + B*(t^2-v) ≤ 0) :
    C ≤ 0 ∧ (C = 0 → ∀ t, C + A*t + B*(t^2-v) = 0) := by
  have ha := h (Real.sqrt v)
  have hb := h (-Real.sqrt v)
  rw [Real.sq_sqrt hv.le] at ha
  rw [neg_sq,Real.sq_sqrt hv.le] at hb
  refine ⟨by linarith only [ha,hb],fun hc => ?_⟩
  have h1 : A * Real.sqrt v = 0 := by linarith only [ha,hb,hc]
  have hA := (mul_eq_zero.mp h1).resolve_right (Real.sqrt_pos.mpr hv).ne'
  have h2 := h (Real.sqrt (2*v))
  rw [Real.sq_sqrt (by positivity),hA] at h2
  have h3 : B*v = 0 := by linarith only [h2,h 0,hc]
  have hB := (mul_eq_zero.mp h3).resolve_right hv.ne'
  simp [hc,hA,hB]

variable {u : Fin k → Space d} {a b : Fin k → ℝ} {v C : ℝ}

theorem center_bound_aux {I : Finset (Fin d)} (hv : 0 < v)
    (h : ∀ x, center u a b v I x ≤ C) :
    0 ≤ C ∧ (C = 0 → ∀ x, (∀ r ∉ I, x r = 0) → center u a b v I x = 0) := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨by simpa [center,lin] using h 0,fun _ x hx => ?_⟩
    have e : x = 0 := funext fun i => hx i (notMem_empty _)
    simp [e,center,lin]
  | @insert i I hi ih =>
    have hc (x : Space d) : center u a b v I x ≤ C ∧
        (center u a b v I x = C → ∀ t, center u a b v (insert i I) (shift x i t) = C) := by
      obtain ⟨A,B,he⟩ := shift_poly u a b v hi x
      have hh := scalar (A:=A) (B:=B) (C:=center u a b v I x-C) hv fun t => by
        linarith only [he t,h (shift x i t)]
      refine ⟨sub_nonpos.mp hh.1, fun e t => ?_⟩
      linarith only [he t,hh.2 (sub_eq_zero.mpr e) t]
    have hh := ih fun x => (hc x).1
    refine ⟨hh.1,fun h₀ x hx => ?_⟩
    let z : Space d := fun r => if r = i then 0 else x r
    have hz (r) (hr : r ∉ I) : z r = 0 := by
      by_cases hri : r = i
      · simp [z,hri]
      · simp [z,hri,hx r (by simp [hr,hri])]
    have he : shift z i (x i) = x := by
      funext r
      by_cases hri : r = i <;> simp [shift,z,hri]
    have ha := (hc z).2 ((hh.2 h₀ z hz).trans h₀.symm) (x i)
    rwa [he,h₀] at ha

theorem center_bound (hv : 0 < v) (h : ∀ x, center u a b v univ x ≤ C) :
    0 ≤ C ∧ (C = 0 → ∀ x, center u a b v univ x = 0) :=
  ⟨(center_bound_aux hv h).1,fun e x => (center_bound_aux hv h).2 e x (by simp)⟩

/-- Both conditional test families are centered with positive conditional variances. -/
theorem centers_zero {v₀ v₁ : ℝ} {a₀ b₀ a₁ b₁ : Fin k → ℝ}
    (h₀ : 0 < v₀) (h₁ : 0 < v₁)
    (h : ∀ x y, center u a₀ b₀ v₀ univ x + center u a₁ b₁ v₁ univ y ≤ 0) :
    ∀ x y, center u a₀ b₀ v₀ univ x + center u a₁ b₁ v₁ univ y = 0 := by
  have hq (x : Space d) := (center_bound (u:=u) (a:=a₁) (b:=b₁)
    (C := - center u a₀ b₀ v₀ univ x) h₁ fun y => by linarith only [h x y])
  have ho := (center_bound (u:=u) (a:=a₀) (b:=b₀) (C := 0) h₀
    fun x => neg_nonneg.mp (hq x).1).2 rfl
  intro x y
  rw [ho x,(hq x).2 (by rw [ho x,neg_zero]) y,zero_add]

end Slicing.Exit
end
end

@[expose] public section

/-! # Dual comparison on the unbounded strip -/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog Filter Topology
variable {d k : ℕ} {m s : ℝ}

def deviation (m : ℝ) (F : Space d → ℝ → ℝ) (x : Space d) (y : ℝ) :=
  F x y - ((1-y/m)*F x 0 + y/m*F x m)

structure Test (m : ℝ) (F : Space d → ℝ → ℝ) : Prop where
  cont : Continuous (fun w : Space d × ℝ => F w.1 w.2)
  bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ x y, 0 ≤ y → y ≤ m → |deviation m F x y| ≤ D

namespace Test
variable {F G : Space d → ℝ → ℝ}

theorem add (hf : Test m F) (hg : Test m G) : Test m (fun x y => F x y + G x y) := by
  obtain ⟨A,hA,hf'⟩ := hf.bound
  obtain ⟨B,hB,hg'⟩ := hg.bound
  refine ⟨hf.cont.add hg.cont,A+B,by positivity,fun x y hy hy' => ?_⟩
  have he : deviation m (fun x y => F x y + G x y) x y =
      deviation m F x y + deviation m G x y := by unfold deviation; ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hf' _ _ hy hy') (hg' _ _ hy hy'))

theorem mul (hf : Test m F) (c : ℝ) : Test m (fun x y => c * F x y) := by
  obtain ⟨A,hA,hf'⟩ := hf.bound
  refine ⟨continuous_const.mul hf.cont,|c| * A,by positivity,fun x y hy hy' => ?_⟩
  have he : deviation m (fun x y => c*F x y) x y = c*deviation m F x y := by
    unfold deviation; ring
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf' _ _ hy hy') (abs_nonneg _)

theorem horizontal (f : Space d → ℝ) (hc : Continuous f) :
    Test m (fun x _ => f x) := by
  refine ⟨hc.comp continuous_fst,0,le_rfl,fun x y _ _ => ?_⟩
  apply abs_nonpos_iff.mpr
  unfold deviation
  ring

theorem weighted (hm : 0 < m) (f : Space d → ℝ) (hc : Continuous f) :
    Test m (fun x y => y*f x) := by
  refine ⟨continuous_snd.mul (hc.comp continuous_fst),0,le_rfl,fun x y _ _ => ?_⟩
  apply abs_nonpos_iff.mpr
  unfold deviation
  field_simp
  ring

theorem vertical (f : ℝ → ℝ) (hc : Continuous f) :
    Test m (d:=d) (fun _ y => f y) := by
  let g (y : ℝ) := f y - ((1-y/m)*f 0 + y/m*f m)
  have h : Continuous (fun y => |g y|) := by unfold g; fun_prop
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=0) (b:=m)).bddAbove_image h.continuousOn
  refine ⟨hc.comp continuous_snd,max D 0,le_max_right _ _,fun _ y hy hy' => ?_⟩
  exact (hD ⟨y,⟨hy,hy'⟩,rfl⟩).trans (le_max_left _ _)

theorem const (c : ℝ) : Test m (d:=d) (fun _ _ => c) :=
  horizontal (fun _ => c) continuous_const

theorem sub (hf : Test m F) (hg : Test m G) : Test m (fun x y => F x y - G x y) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.mul (-1))

theorem sum {ι : Type*} [Fintype ι] {f : ι → Space d → ℝ → ℝ}
    (h : ∀ i, Test m (f i)) : Test m (fun x y => ∑ i, f i x y) := by
  choose D hD hD' using fun i => (h i).bound
  refine ⟨continuous_finsetSum _ (fun i _ => (h i).cont),∑ i,D i,
    sum_nonneg fun i _ => hD i,fun x y hy hy' => ?_⟩
  have e : deviation m (fun x y => ∑ i, f i x y) x y =
      ∑ i, deviation m (f i) x y := by
    simp only [deviation,mul_sum,sum_add_distrib,sum_sub_distrib]
  rw [e]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hD' i _ _ hy hy')

theorem for_logs (u : Fin k → Space d) (b : Fin k → ℝ) {ε : ℝ}
    (hm : 0 < m) (he : 0 < ε) : Test m (logs (ident d) u b ε) := by
  let V := ident d
  let F := logs V u b ε
  let B := ∑ j, m^2*variance V (u j)/ε^2
  have hbound (x : Space d) : F x m - F x 0 ≤ B := by
    unfold F logs B
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have h₀ := score_pos V (u i) (b i) he x 0
    have h₁ := score_pos V (u i) (b i) he x m
    have hne : ε^2 ≤ scoreSq V (u i) (b i) ε x 0 := by
      simp [scoreSq,sq_nonneg]
    have hv := variance_nn V (u i)
    rw [row,row,← Real.log_div h₁.ne' h₀.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos h₁ h₀)).trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_left
      (show 0 ≤ m^2*variance V (u i) by positivity) (sq_pos_of_pos he) hne)
    rw [sub_le_iff_le_add,div_le_iff₀ h₀,add_mul,div_mul_cancel₀ _ h₀.ne']
    unfold scoreSq
    linarith
  have hmono (x : Space d) {y : ℝ} (hy : 0 ≤ y) (hym : y ≤ m) :
      F x 0 ≤ F x y ∧ F x y ≤ F x m :=
    ⟨logs_mono _ _ _ he x le_rfl hy,logs_mono _ _ _ he x hy hym⟩
  refine ⟨logs_continuous _ _ _ he,B,((sub_nonneg.mpr (hmono 0 hm.le le_rfl).1).trans
    (hbound 0)),fun x y hy hym => ?_⟩
  obtain ⟨h₀,h₁⟩ := hmono x hy hym
  have h₂ := mul_nonneg (div_nonneg hy hm.le) (sub_nonneg.mpr (h₀.trans h₁))
  have h₃ := mul_nonneg (sub_nonneg.mpr ((div_le_one hm).mpr hym)) (sub_nonneg.mpr (h₀.trans h₁))
  change |deviation m F x y| ≤ B
  unfold deviation
  apply abs_le.mpr
  constructor <;> linarith only [h₀,h₁,h₂,h₃,hbound x]

end Test

variable {F : Space d → ℝ → ℝ}

theorem translate (x z : Space d) (y : ℝ) {L : ℝ}
    (h : Trace (ident d) (z+x) y F L) :
    Trace (ident d) x y (fun x y => F (z+x) y) L := by
  obtain ⟨c,e,hc,he,hce⟩ := h
  refine ⟨c,e,hc,fun i => ?_,hce⟩
  have hd (t) : z + dir (ident d) x i t = dir (ident d) (z+x) i t := by
    funext j
    simp only [dir,Pi.add_apply,add_assoc]
  simp_rw [hd]
  exact he i

theorem strip (hm : 0 < m) (hf : Test m F)
    (ht : ∀ x y, 0 ≤ y → y ≤ m → ∃ L, Trace (ident d) x y F L ∧ 0 ≤ L)
    (h₀ : ∀ x, F x 0 ≤ 0) (h₁ : ∀ x, F x m ≤ 0)
    (z : Space d) (hs : 0 ≤ s) (hs' : s ≤ m) : F z s ≤ 0 := by
  obtain ⟨D,hD,hf'⟩ := hf.bound
  have hbox (x : Space d) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ m) : F x y ≤ D := by
    have h := (le_abs_self _).trans (hf' x y hy hy')
    unfold deviation at h
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ((div_le_one hm).mpr hy')) (h₀ x),
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hy hm.le) (h₁ x)]
  by_contra! hz
  let A := 4*D*d / F z s
  have ha : 0 ≤ A := by unfold A; positivity
  have h := two_heights (ident d) (fun _ => A*m) (fun _ => 1/m) hm hD
    (fun _ => by positivity) (fun _ => by rw [identity_power]; field_simp; exact le_rfl)
    (fun x y => F (z+x) y)
    (hf.cont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd))
    (fun x y _ hy hy' => by
      obtain ⟨L,hL,hL'⟩ := ht (z+x) y hy hy'
      exact ⟨L,translate x z y hL,hL'⟩)
    (fun x _ => h₀ _) (fun x _ => h₁ _) (fun x y _ hy hy' _ => hbox _ _ hy hy') hs hs'
  rw [add_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    one_div,mul_comm A m,inv_mul_cancel_left₀ hm.ne',Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)] at h
  have hlt : A < Real.exp A := by linarith only [Real.add_one_le_exp A]
  exact hlt.not_ge ((le_div_iff₀ hz).mpr (by rw [mul_comm]; exact h))

theorem strip_strict (hs : 0 < s) (hs' : s < m) (hf : Test m F)
    (ht : ∀ x y, ∃ L, Trace (ident d) x y F L ∧ 0 < L)
    (h₀ : ∀ x, F x 0 ≤ 0) (h₁ : ∀ x, F x m ≤ 0) :
    F 0 s < 0 := by
  have h {u : ℝ} := strip (s:=u) (hs.trans hs') hf (fun x y _ _ => by
    obtain ⟨L,hL,hL'⟩ := ht x y; exact ⟨L,hL,hL'.le⟩) h₀ h₁
  by_contra! he
  obtain ⟨L,⟨v,w,hv,hw,hL⟩,hpos⟩ := ht 0 s
  have hv' : v ≤ 0 := by
    apply hv.nonpos
    have hm : ∀ᶠ t : ℝ in 𝓝 0, s+t ∈ Set.Ioo 0 m :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (isOpen_Ioo.eventually_mem (show s+(id (0:ℝ)) ∈ Set.Ioo 0 m by simpa using And.intro hs hs'))
    filter_upwards [hm] with t ht
    rw [add_zero]
    exact (h _ ht.1.le ht.2.le).trans he
  have hw' (i) : w i ≤ 0 := by
    apply (hw i).nonpos
    filter_upwards with t
    have he₀ : dir (ident d) 0 i 0 = 0 := by ext; simp [dir]
    rw [he₀]
    exact (h _ hs.le hs'.le).trans he
  exact hpos.not_ge (hL ▸ add_nonpos hv' (sum_nonpos fun i _ => hw' i) : L ≤ 0)

end Slicing.Exit
end
end

@[expose] public section

/-! # Harmonic continuation of conditional moments
At the bottom the conditional variance per driver is s(2m−s)/3.
At the top it is (m²−s²)/3. -/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog

variable {d k : ℕ} {m s : ℝ}
def mass (u : Fin k → Space d) (b : Fin k → ℝ) :=
  ∑ j, b j * variance (ident d) (u j)

theorem lin_trace (u : Space d) (x : Space d) (y : ℝ) :
    Trace (ident d) x y (fun z _ => lin u z) 0 := by
  simpa only [mul_zero,sum_const_zero,lin] using Trace.sum
    (U:=ident d) (x:=x) (y:=y) (f:=fun i z (_:ℝ) => u i * z i)
    (fun i => (Trace.coord i).mul (u i))

theorem lin_sq_trace (u : Space d) (x : Space d) (y : ℝ) :
    Trace (ident d) x y (fun z _ => (lin u z)^2) (2 * variance (ident d) u) := by
  refine ⟨0,fun i => 2*(u i)^2,Second.const _,fun i => ?_,?_⟩
  · have h (t) : dir (ident d) x i t = shift x i t := by
      ext j
      simp [dir,ident,shift]
    simp_rw [h,lin_shift]
    exact Second.square _ _
  · rw [zero_add,identity_variance,mul_sum]

theorem center_trace (u : Fin k → Space d) (a b : Fin k → ℝ) (v : ℝ)
    (x : Space d) (y : ℝ) :
    Trace (ident d) x y (fun z _ => center u a b v univ z) (2*mass u b) := by
  have h (j : Fin k) : Trace (ident d) x y (fun z _ =>
      a j * lin (u j) z + b j * ((lin (u j) z)^2 - v*∑ i, (u j i)^2))
      (2*(b j * variance (ident d) (u j))) := by
    convert ((lin_trace (u j) x y).mul (a j)).add
      (((lin_sq_trace (u j) x y).sub (Trace.const (v*∑ i, (u j i)^2))).mul (b j)) using 1
    ring
  rw [mass,mul_sum]
  exact Trace.sum h

theorem center_cont (u : Fin k → Space d) (a b : Fin k → ℝ) (v : ℝ) :
    Continuous (center u a b v univ) := by unfold center lin; fun_prop

theorem center_zero (u : Fin k → Space d) (a b : Fin k → ℝ) (v : ℝ) :
    center u a b v univ 0 = -v * mass u b := by
  rw [mass,mul_sum,center]
  apply sum_congr rfl
  intro i _
  simp only [lin,identity_variance,Pi.zero_apply,mul_zero,sum_const_zero]
  ring

def lower (m s : ℝ) := s*(2*m-s)/3
def upper (m s : ℝ) := (m^2-s^2)/3

theorem lower_pos (hs : 0 < s) (hs' : s < m) : 0 < lower m s :=
  div_pos (mul_pos hs (by linarith)) (by norm_num)

theorem upper_pos (hs : 0 < s) (hs' : s < m) : 0 < upper m s :=
  div_pos (sub_pos.mpr (by nlinarith)) (by norm_num)

variable (u : Fin k → Space d) (a b A B : Fin k → ℝ)

def harmonic (m s : ℝ) (x : Space d) (y : ℝ) :=
  let f := center u a b (lower m s) univ
  let g := center u A B (upper m s) univ
  f x + (1/m)*(y*(g x-f x)) + correction (mass u b) (mass u B) m y

theorem harmonic_trace (m s : ℝ) (x : Space d) (y : ℝ) :
    Trace (ident d) x y (harmonic u a b A B m s) 0 := by
  have h₀ := center_trace u a b (lower m s) x y
  have h₁ := center_trace u A B (upper m s) x y
  have hI := h₀.add (((h₁.sub h₀).by_height).mul (1/m))
  have hT : Trace (ident d) x y (fun _ t => t) 0 := Trace.height
  have hJ := (((hT.mul m).sub Trace.height_sq).mul (mass u b)).add
    (((hT.mul (m^2)).sub Trace.height_cube).mul ((mass u B - mass u b)/(3*m)))
  convert hI.add hJ using 1
  · rfl
  · rw [div_mul_eq_div_div, div_right_comm (mass u B - mass u b) 3 m]
    ring

theorem harmonic_test (s : ℝ) (hm : 0 < m) : Test m (harmonic u a b A B m s) := by
  have hf := center_cont u a b (lower m s)
  have hg := center_cont u A B (upper m s)
  exact ((Test.horizontal _ hf).add ((Test.weighted hm _ (hg.sub hf)).mul (1/m))).add
    (Test.vertical (correction (mass u b) (mass u B) m) (by unfold correction; fun_prop))

theorem harmonic_bottom (m s : ℝ) (x : Space d) :
    harmonic u a b A B m s x 0 = center u a b (lower m s) univ x := by
  simp [harmonic, correction]

theorem harmonic_top (s : ℝ) (hm : 0 < m) (x : Space d) :
    harmonic u a b A B m s x m = center u A B (upper m s) univ x := by
  simp only [harmonic,correction]
  field_simp
  ring

theorem harmonic_start (s : ℝ) (hm : 0 < m) :
    harmonic u a b A B m s 0 s = 0 := by
  simp only [harmonic,center_zero,lower,upper,correction]
  field_simp
  ring

end Slicing.Exit
end
end

@[expose] public section

/-! # Duality for an exact finite stopping law

A nonnegative slack coordinate enforces the sign of the coefficient of
the subharmonic test in the separation argument. The remaining tests
include arbitrary prescribed linear and quadratic probes separately at
each endpoint. -/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog

variable {d k : ℕ} {m s : ℝ} {F : Space d → ℝ → ℝ}

def Active (F : Space d → ℝ → ℝ) : Prop :=
  ∀ x y, ∃ L, Trace (ident d) x y F L ∧ 0 < L

theorem dual_strict {r c : ℝ} {u : Fin k → Space d} {a b A B : Fin k → ℝ}
    (hs : 0 < s) (hs' : s < m) (ht : Test m F) (ha : Active F) (hc : 0 < c)
    (h₀ : ∀ x, center u a b (lower m s) univ x + r*(0-s) + c*(F x 0 - F 0 s) ≤ 0)
    (h₁ : ∀ x, center u A B (upper m s) univ x + r*(m-s) + c*(F x m - F 0 s) ≤ 0) :
    False := by
  have hm := hs.trans hs'
  let G := fun x y => harmonic u a b A B m s x y + r*(y-s) + c*(F x y - F 0 s)
  have good : Test m G :=
    ((harmonic_test u a b A B s hm).add
      ((Test.vertical (fun y => y-s) (by fun_prop)).mul r)).add
      ((ht.sub (Test.const (F 0 s))).mul c)
  have pos : Active G := by
    intro x y
    obtain ⟨L,hh,hl⟩ := ha x y
    refine ⟨_,((harmonic_trace u a b A B m s x y).add
      ((Trace.height.sub (Trace.const s)).mul r)).add
        ((hh.sub (Trace.const (F 0 s))).mul c),?_⟩
    simpa using mul_pos hc hl
  have h := strip_strict hs hs' good pos
    (fun x => by simpa only [G,harmonic_bottom] using h₀ x)
    (fun x => by simpa only [G,harmonic_top _ _ _ _ _ s hm] using h₁ x)
  simp [G,harmonic_start _ _ _ _ _ s hm] at h

abbrev Slack (F : Space d → ℝ → ℝ) := { t : ℝ // 0 ≤ t ∧ (t = 0 ∨ Active F) }
def noSlack (F : Space d → ℝ → ℝ) : Slack F := ⟨0,le_rfl, Or.inl rfl⟩

theorem dual {r c : ℝ} {u : Fin k → Space d} {a b A B : Fin k → ℝ}
    (hs : 0 < s) (hs' : s < m) (ht : Test m F)
    (ha : Active F ∨ ∀ x y, F x y = F 0 s)
    (h₀ : ∀ x (z : Slack F), center u a b (lower m s) univ x +
      r*(0-s) + c*(F x 0 - F 0 s - z.val) ≤ 0)
    (h₁ : ∀ x (z : Slack F), center u A B (upper m s) univ x +
      r*(m-s) + c*(F x m - F 0 s - z.val) ≤ 0) :
    (∀ x (z : Slack F), center u a b (lower m s) univ x +
      r*(0-s) + c*(F x 0 - F 0 s - z.val) = 0) ∧
    (∀ x (z : Slack F), center u A B (upper m s) univ x +
      r*(m-s) + c*(F x m - F 0 s - z.val) = 0) := by
  have hz (x y) (z : Slack F) : c*(F x y - F 0 s - z.val) = 0 := by
    by_cases hact : Active F
    · rcases lt_trichotomy c 0 with hc|hc|hc
      · let R := center u a b (lower m s) univ 0 + r*(0-s) + c*(F 0 0 - F 0 s)
        have hR : R ≤ 0 := by simpa only [noSlack, sub_zero] using h₀ 0 (noSlack F)
        have hr : 0 ≤ R/c := div_nonneg_of_nonpos hR hc.le
        have hh := h₀ 0 ⟨R/c+1, by positivity, Or.inr hact⟩
        change center _ _ _ _ _ _ + _ + c*(_ - (R/c+1)) ≤ 0 at hh
        rw [mul_sub c,mul_add,mul_div_cancel₀ _ hc.ne] at hh
        unfold R at hh
        linarith only [hc,hh]
      · rw [hc,zero_mul]
      · exact (dual_strict (r:=r) (u:=u) (a:=a) (b:=b) (A:=A) (B:=B) hs hs' ht hact hc
          (fun x => by simpa only [noSlack,sub_zero] using h₀ x (noSlack F))
          (fun x => by simpa only [noSlack,sub_zero] using h₁ x (noSlack F))).elim
    · rw [ha.resolve_left hact x y,z.property.2.resolve_right hact,sub_self,sub_zero,mul_zero]
  simp_rw [hz,add_zero] at h₀ h₁ ⊢
  have bot := center_bound (u:=u) (a:=a) (b:=b) (C:= -(r*(0-s))) (lower_pos hs hs')
    (fun x => by linarith only [h₀ x (noSlack F)])
  have top := center_bound (u:=u) (a:=A) (b:=B) (C:= -(r*(m-s))) (upper_pos hs hs')
    (fun x => by linarith only [h₁ x (noSlack F)])
  have hr : r = 0 := by
    rcases lt_trichotomy r 0 with h|h|h
    · exact ((mul_pos_of_neg_of_neg h (sub_neg.mpr hs)).not_ge (neg_nonneg.mp bot.1)).elim
    · exact h
    · exact ((mul_pos h (sub_pos.mpr hs')).not_ge (neg_nonneg.mp top.1)).elim
  simp [hr,bot.2 (by simp [hr]),top.2 (by simp [hr])]

end Slicing.Exit
end
end

@[expose] public section

/-! # Finite laws from non-strict separation tests
In finite dimension it suffices to exclude a functional that is
nonpositive everywhere and strictly negative somewhere. The range
may be unbounded. -/
noncomputable section
namespace Slicing.Exit
open Finset
open scoped RealInnerProductSpace

theorem origin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {α : Type*} [Nonempty α] (f : α → E)
    (h : ∀ w : E, (∀ a, ⟪w, f a⟫ ≤ 0) → ∀ a, ⟪w, f a⟫ = 0) :
    (0:E) ∈ convexHull ℝ (Set.range f) := by
  classical
  let S := Submodule.span ℝ (Set.range f)
  let B := Metric.sphere (0:E) 1 ∩ (S : Set E)
  have hb : IsCompact B := (isCompact_sphere (0:E) 1).inter_right S.closed_of_finiteDimensional
  let U (a : α) := {w : E | 0 < ⟪w, f a⟫}
  have ho (a) : IsOpen (U a) := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hcover : B ⊆ ⋃ a, U a := by
    intro w hw
    by_contra hno
    have le (a) : ⟪w, f a⟫ ≤ 0 :=
      le_of_not_gt (fun h => hno (Set.mem_iUnion.mpr ⟨a,h⟩))
    have eq : ∀ x ∈ S, ⟪w,x⟫ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨a,rfl⟩ := hx; exact h w le a
      | zero => simp
      | add x y _ _ h₁ h₂ => rw [inner_add_right,h₁,h₂,zero_add]
      | smul t x _ ht => rw [real_inner_smul_right,ht,mul_zero]
    have he := eq w hw.2
    have hh : ‖w‖ = 1 := by simpa using hw.1
    rw [real_inner_self_eq_norm_sq,hh] at he
    norm_num at he
  obtain ⟨I,hI⟩ := hb.elim_finite_subcover U ho hcover
  obtain ⟨a⟩ := ‹Nonempty α›
  let K := f '' (↑(insert a I) : Set α)
  have hk : K.Nonempty := ⟨f a,a,mem_insert_self _ _,rfl⟩
  have hkc : IsCompact (convexHull ℝ K) :=
    (((insert a I).finite_toSet.image f).isCompact_convexHull ℝ)
  have sub : K ⊆ Set.range f := Set.image_subset_range _ _
  have hsub : convexHull ℝ K ⊆ S := convexHull_min
    (fun _ hx => Submodule.subset_span (sub hx)) S.convex
  obtain ⟨x,hx,he⟩ := exists_norm_eq_iInf_of_complete_convex
    (hk.mono (subset_convexHull ℝ K)) hkc.isComplete (convex_convexHull _ _) 0
  by_cases hzero : x = 0
  · exact hzero ▸ convexHull_mono sub hx
  have hnorm := norm_pos_iff.mpr hzero
  have hub : ‖x‖⁻¹ • (-x) ∈ B := by
    refine ⟨?_,S.smul_mem _ (S.neg_mem (hsub hx))⟩
    simp [norm_smul,inv_mul_cancel₀ hnorm.ne']
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hI hub)
  obtain ⟨hi,hpos⟩ := Set.mem_iUnion.mp hi
  change 0 < ⟪‖x‖⁻¹ • (-x), f i⟫ at hpos
  rw [real_inner_smul_left] at hpos
  have hgt := pos_of_mul_pos_right hpos (inv_nonneg.mpr hnorm.le)
  have hle := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull _ _) hx).mp he (f i)
    (subset_convexHull ℝ K ⟨i,mem_insert_of_mem hi,rfl⟩)
  rw [zero_sub,inner_sub_right,inner_neg_left x x,real_inner_self_eq_norm_sq] at hle
  linarith only [hgt,hle,sq_nonneg ‖x‖]

theorem finite_law {α ι : Type*} [Nonempty α] [Fintype ι] (f : α → ι → ℝ)
    (h : ∀ w : ι → ℝ, (∀ a, ∑ i, w i * f a i ≤ 0) → ∀ a, ∑ i, w i * f a i = 0) :
    ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (z : J → α),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧ ∀ i, ∑ j, p j * f (z j) i = 0 := by
  let g (a) : EuclideanSpace ℝ ι := WithLp.toLp 2 (f a)
  have ht (w : EuclideanSpace ℝ ι) (a : α) : ⟪w,g a⟫ = ∑ i, w i * f a i := by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun i _ => by simp [g, mul_comm]
  have ha (w : EuclideanSpace ℝ ι) (hle : ∀ a, ⟪w,g a⟫ ≤ 0) : ∀ a, ⟪w,g a⟫ = 0 := by
    simp_rw [ht] at hle ⊢
    exact h w hle
  obtain ⟨J,inst,p,v,hp,hs,hv,he⟩ := mem_convexHull_iff_exists_fintype.mp (origin g ha)
  choose z hz using hv
  refine ⟨J,inst,p,z,hp,hs,fun i => ?_⟩
  have h₀ := congrArg (fun x : EuclideanSpace ℝ ι => x i) he
  simp only [WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,WithLp.ofLp_zero,Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at h₀
  simp_rw [← hz] at h₀
  exact h₀

end Slicing.Exit
end
end

@[expose] public section

/-! # A finite replacement for stopping on the horizontal strip -/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog

variable {d k : ℕ} {m s : ℝ} {F : Space d → ℝ → ℝ}

def level (m : ℝ) (t : Bool) := if t then m else 0
def duration (m s : ℝ) (t : Bool) := if t then upper m s else lower m s

abbrev Point (F : Space d → ℝ → ℝ) := Bool × Space d × Slack F
abbrev Index (k : ℕ) := Option (Option (Bool × Bool × Fin k))

def statistics (u : Fin k → Space d) (F : Space d → ℝ → ℝ) (m s : ℝ)
    (z : Point F) : Index k → ℝ
  | none => F z.2.1 (level m z.1) - F 0 s - z.2.2.val
  | some none => level m z.1 - s
  | some (some (t,q,j)) => if t = z.1 then
      if q then (lin (u j) z.2.1)^2 - duration m s t * variance (ident d) (u j)
      else lin (u j) z.2.1
    else 0

def coeff (w : Index k → ℝ) (t q : Bool) (j : Fin k) := w (some (some (t,q,j)))

theorem expand (u : Fin k → Space d) (w : Index k → ℝ) (m s : ℝ)
    (t : Bool) (x : Space d) (z : Slack F) :
    ∑ i, w i * statistics u F m s (t,x,z) i =
      center u (coeff w t false) (coeff w t true) (duration m s t) univ x +
      w (some none) * (level m t - s) +
      w none * (F x (level m t) - F 0 s - z.val) := by
  cases t <;>
    simp [statistics,coeff,Fintype.sum_option,Fintype.sum_prod_type,center,
      sum_add_distrib] <;> ring

theorem dual_stats (u : Fin k → Space d) (hs : 0 < s) (hs' : s < m) (ht : Test m F)
    (ha : Active F ∨ ∀ x y, F x y = F 0 s) (w : Index k → ℝ)
    (h : ∀ z, ∑ i, w i * statistics u F m s z i ≤ 0) :
    ∀ z, ∑ i, w i * statistics u F m s z i = 0 := by
  have hh (t : Bool) (x : Space d) (z : Slack F) := h (t,x,z)
  simp_rw [expand] at hh
  have e := dual (r:=w (some none)) (c:=w none) (u:=u) (a:=coeff w false false)
    (b:=coeff w false true) (A:=coeff w true false) (B:=coeff w true true)
    hs hs' ht ha (hh false) (hh true)
  rintro ⟨t,x,z⟩
  rw [expand]
  cases t
  · exact e.1 x z
  · exact e.2 x z

structure Law (d : ℕ) where
  J : Type
  [inst : Fintype J]
  p : J → ℝ
  top : J → Bool
  x : J → Space d
  nn : ∀ j, 0 ≤ p j
  norm : (∑ j, p j) = 1

attribute [instance] Law.inst

namespace Law
variable (L : Law d)

def stopped (m s : ℝ) : Prop :=
  ∑ i, L.p i * level m (L.top i) = s

def moments (m s : ℝ) (v : Space d) : Prop :=
  ∀ t : Bool, (∑ i, L.p i * (if t = L.top i then lin v (L.x i) else 0)) = 0 ∧
    (∑ i, L.p i * (if t = L.top i then
      (lin v (L.x i))^2 - duration m s t * variance (ident d) v else 0)) = 0

def comparison (m s : ℝ) (G : Space d → ℝ → ℝ) : Prop :=
  G 0 s ≤ ∑ i, L.p i * G (L.x i) (level m (L.top i))

end Law

theorem finite_exit (u : Fin k → Space d) (hs : 0 < s) (hs' : s < m) (ht : Test m F)
    (ha : Active F ∨ ∀ x y, F x y = F 0 s) :
    ∃ L : Law d, L.stopped m s ∧ (∀ j, L.moments m s (u j)) ∧ L.comparison m s F := by
  have : Nonempty (Point F) := ⟨false,0,noSlack F⟩
  obtain ⟨J,inst,p,z,hp,hn,h⟩ := finite_law _ (dual_stats u hs hs' ht ha)
  refine ⟨⟨J,p,fun i => (z i).1, fun i => (z i).2.1,hp,hn⟩,?_,?_,?_⟩
  · have h₁ := h (some none)
    simp only [statistics,mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul] at h₁
    exact sub_eq_zero.mp h₁
  · intro j t
    exact ⟨h (some (some (t,false,j))), h (some (some (t,true,j)))⟩
  · have h₀ := h none
    simp only [statistics,mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul] at h₀
    exact sub_nonneg.mp ((sub_eq_zero.mp h₀).symm ▸
      sum_nonneg (s:=univ) (fun i _ => mul_nonneg (hp i) (z i).2.2.property.1))

end Slicing.Exit
end
end

@[expose] public section

/-! # The complete first and second moment matrices from finitely many probes -/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog
variable {d k : ℕ} {m s : ℝ} {F : Space d → ℝ → ℝ}

namespace Law
variable (L : Law d)
def weight (t : Bool) (i : L.J) := if t = L.top i then L.p i else 0
def prob (t : Bool) := ∑ i, L.weight t i

theorem weight_split (i : L.J) : L.weight false i + L.weight true i = L.p i := by
  unfold weight
  cases L.top i <;> simp

theorem split (f : L.J → ℝ) : ∑ i, L.p i * f i =
    ∑ i, L.weight false i * f i + ∑ i, L.weight true i * f i := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← add_mul,weight_split]

theorem prob_sum : L.prob false + L.prob true = 1 := by
  rw [prob,prob,← sum_add_distrib]
  simp_rw [weight_split,L.norm]

variable {L}

theorem stopped.top_prob (h : L.stopped m s) (hm : 0 < m) : L.prob true = s/m := by
  rw [eq_div_iff hm.ne',← h,prob,sum_mul]
  apply sum_congr rfl
  intro i _
  unfold weight level
  cases L.top i <;> simp

theorem stopped.bot_prob (h : L.stopped m s) (hm : 0 < m) : L.prob false = 1-s/m := by
  rw [← h.top_prob hm,← eq_sub_iff_add_eq.mpr L.prob_sum]

variable {v : Space d}
theorem moments.mean (h : L.moments m s v) (t : Bool) :
    ∑ i, L.weight t i * lin v (L.x i) = 0 := by
  simpa only [weight,ite_mul,zero_mul,mul_ite,mul_zero] using (h t).1

theorem moments.second (h : L.moments m s v) (t : Bool) :
    ∑ i, L.weight t i * (lin v (L.x i))^2 =
      L.prob t * duration m s t * variance (ident d) v := by
  rw [mul_assoc,prob,sum_mul,← sub_eq_zero,← sum_sub_distrib]
  simp_rw [← mul_sub]
  simpa only [weight,ite_mul,zero_mul,mul_ite,mul_zero] using (h t).2

theorem of_mean_second (h : ∀ t, ∑ i, L.weight t i * lin v (L.x i) = 0)
    (h' : ∀ t, ∑ i, L.weight t i * (lin v (L.x i))^2 =
      L.prob t * duration m s t * variance (ident d) v) : L.moments m s v := by
  intro t
  constructor
  · simpa only [weight,ite_mul,zero_mul,mul_ite,mul_zero] using h t
  · have he := h' t
    rw [mul_assoc,prob,sum_mul,← sub_eq_zero,← sum_sub_distrib] at he
    simp_rw [← mul_sub] at he
    simpa only [weight,ite_mul,zero_mul,mul_ite,mul_zero] using he

theorem moments.mean_all (h : L.moments m s v) :
    ∑ i, L.p i * lin v (L.x i) = 0 := by
  rw [split,h.mean,h.mean,zero_add]

theorem moments.second_all (h : L.moments m s v) (hs : L.stopped m s) (hm : 0 < m) :
    ∑ i, L.p i * (lin v (L.x i))^2 = s*(m-s) * variance (ident d) v := by
  rw [split,h.second,h.second,hs.bot_prob hm,hs.top_prob hm]
  simp only [duration,Bool.false_eq_true,ite_false,ite_true,lower,upper]
  field_simp
  ring

end Law

def basis (j : Fin d) : Space d := fun i => if i = j then 1 else 0
@[simp] theorem basis_lin (j : Fin d) (x : Space d) : lin (basis j) x = x j := by
  simp [basis,lin]
@[simp] theorem basis_variance (j : Fin d) : variance (ident d) (basis j) = 1 := by
  simp [basis,ite_pow]

theorem lin_add (u v x : Space d) : lin (u + v) x = lin u x + lin v x := by
  simp [lin,add_mul,sum_add_distrib]

theorem variance_add (u v : Space d) :
    variance (ident d) (u + v) = variance (ident d) u + variance (ident d) v + 2*lin u v := by
  simp only [identity_variance,Pi.add_apply,lin,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

variable {L : Law d}

theorem cross (h : ∀ j, L.moments m s (basis j)) (h' : ∀ j k, L.moments m s (basis j + basis k))
    (t : Bool) (j k : Fin d) :
    ∑ i, L.weight t i * (L.x i j * L.x i k) =
      L.prob t * duration m s t * basis k j := by
  have he := (h' j k).second t
  have e₁ := (h j).second t
  have e₂ := (h k).second t
  simp only [lin_add,basis_lin,variance_add,basis_variance] at he e₁ e₂
  have eq : ∑ i, L.weight t i * (L.x i j + L.x i k)^2 =
      ∑ i, L.weight t i * (L.x i j)^2 + ∑ i, L.weight t i * (L.x i k)^2 +
      2 * ∑ i, L.weight t i * (L.x i j * L.x i k) := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith only [eq,he,e₁,e₂]

theorem Law.swap (L : Law d) (p : L.J → ℝ) (v : Space d) :
    ∑ i, p i*lin v (L.x i) = ∑ j, v j*∑ i,p i*L.x i j := by
  simp only [lin,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem all_moments (h : ∀ j, L.moments m s (basis j))
    (h' : ∀ j k, L.moments m s (basis j + basis k)) (v : Space d) : L.moments m s v := by
  apply Law.of_mean_second
  · intro t
    rw [L.swap]
    refine sum_eq_zero fun j _ => ?_
    have e := (h j).mean t
    simp only [basis_lin] at e
    rw [e,mul_zero]
  intro t
  have eq (j) : ∑ i, L.weight t i * lin v (L.x i) * L.x i j =
      v j * (L.prob t * duration m s t) := by
    have e (i) : L.weight t i * lin v (L.x i) * L.x i j =
        (L.weight t i * L.x i j) * lin v (L.x i) := by ring
    simp_rw [e]
    rw [L.swap]
    simp_rw [mul_assoc (L.weight t _),cross h h' t j]
    simp [basis]
  simp_rw [sq,← mul_assoc]
  rw [L.swap,identity_variance,mul_sum]
  exact sum_congr rfl fun j _ => by rw [eq]; ring

def probes (d : ℕ) (i : Fin d ⊕ (Fin d × Fin d)) : Space d :=
  Sum.elim basis (fun jk => basis jk.1 + basis jk.2) i

/-- At either endpoint the first and second moment identities hold simultaneously
for every linear form, including ones chosen after the law is constructed. -/
theorem finite_exit_all (hs : 0 < s) (hs' : s < m) (ht : Test m F)
    (ha : Active F ∨ ∀ x y, F x y = F 0 s) :
    ∃ L : Law d, L.stopped m s ∧ (∀ v, L.moments m s v) ∧ L.comparison m s F := by
  let e := Fintype.equivFin (Fin d ⊕ (Fin d × Fin d))
  obtain ⟨L,hL,h,hf⟩ := finite_exit (fun j => probes d (e.symm j)) hs hs' ht ha
  have hh (i) : L.moments m s (probes d i) := by simpa using h (e i)
  exact ⟨L,hL,all_moments (fun j => hh (.inl j)) (fun j k => hh (.inr (j,k))),hf⟩

end Slicing.Exit
end
end

@[expose] public section

/-! # A stopped logarithmic comparison for every covariance factor

The law is supported on finitely many points on two horizontal faces.
It gives the exact first and second moments in every direction and at
both endpoints, as well as the comparison in §5.1. Arbitrary lower
heights allow application between consecutive jumps.
-/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog
variable {d k n : ℕ} {m s h ε : ℝ} {F : Space d → ℝ → ℝ}

theorem Test.shift (hm : 0 < m) (hh : 0 ≤ h) (ht : Test (h+m) F) :
    Test m (fun x y => F x (h+y)) := by
  obtain ⟨D,hD,hf⟩ := ht.bound
  refine ⟨ht.cont.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)),
    2*D,by positivity,fun x y hy hy' => ?_⟩
  have hm' := add_pos_of_nonneg_of_pos hh hm
  have hz : deviation m (fun x y => F x (h+y)) x y = deviation (h+m) F x (h+y) -
      (1-y/m)*deviation (h+m) F x h - (y/m)*deviation (h+m) F x (h+m) := by
    simp only [deviation,add_zero]
    field_simp
    ring
  have h₀ := abs_le.mp (hf x h hh (by linarith))
  have h₁ := abs_le.mp (hf x (h+m) hm'.le le_rfl)
  have h₂ := abs_le.mp (hf x (h+y) (by linarith) (by linarith))
  have hw := sub_nonneg.mpr ((div_le_one hm).mpr hy')
  have hw' := div_nonneg hy hm.le
  rw [hz,abs_le]
  constructor
  · linarith only [h₂.1,mul_le_mul_of_nonneg_left h₀.2 hw,mul_le_mul_of_nonneg_left h₁.2 hw']
  · linarith only [h₂.2,mul_le_mul_of_nonneg_left h₀.1 hw,mul_le_mul_of_nonneg_left h₁.1 hw']

theorem Active.shift (ha : Active F) (h : ℝ) : Active (fun x y => F x (h+y)) := by
  intro x y
  obtain ⟨L,⟨v,w,hv,hw,hL⟩,hp⟩ := ha x (h+y)
  exact ⟨L,⟨v,w,by simpa only [add_assoc] using hv,hw,hL⟩,hp⟩

theorem logs_active (u : Fin k → Space d) (b : Fin k → ℝ) (he : 0 < ε) (s : ℝ) :
    Active (logs (ident d) u b ε) ∨
      ∀ x y, logs (ident d) u b ε x y = logs (ident d) u b ε 0 s := by
  by_cases h : ∃ j, 0 < variance (ident d) (u j)
  · obtain ⟨j,hj⟩ := h
    left
    intro x y
    refine ⟨_,Trace.sum (f := fun i => row (ident d) (u i) (b i) ε)
      (c := fun i => 4*ε^2*variance (ident d) (u i) / (scoreSq (ident d) (u i) (b i) ε x y)^2)
      (fun i => row_trace _ _ _ he x y), sum_pos' (fun i _ => ?_) ⟨j,mem_univ j,?_⟩⟩
    · have hv := variance_nn (ident d) (u i)
      positivity
    · have hv := score_pos (ident d) (u j) (b j) he x y
      positivity
  right
  push Not at h
  have hu (j i) : u j i = 0 := by
    have he := h j
    rw [identity_variance] at he
    have hi := single_le_sum (f := fun i => (u j i)^2) (fun i _ => sq_nonneg _) (mem_univ i)
    nlinarith
  intro x y
  simp [logs,row,scoreSq,lin,hu]

def push (U : Factor n d) (x : Space d) : Space n := fun i => lin (U i) x
def pull (U : Factor n d) (u : Space n) : Space d := fun l => ∑ i, u i * U i l

@[simp] theorem push_zero (U : Factor n d) : push U 0 = 0 := by ext; simp [push,lin]

theorem pairing (U : Factor n d) (u : Space n) (x : Space d) :
    lin (pull U u) x = lin u (push U x) := by
  simp only [lin,push,pull,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem pull_variance (U : Factor n d) (u : Space n) :
    variance (ident d) (pull U u) = variance U u := by
  rw [identity_variance]
  rfl

theorem pull_logs (U : Factor n d) (u : Fin k → Space n) (b : Fin k → ℝ)
    (x : Space d) (y : ℝ) :
    logs (ident d) (fun j => pull U (u j)) b ε x y = logs U u b ε (push U x) y := by
  simp only [logs,row,scoreSq,pairing,pull_variance]

theorem between_heights (U : Factor n d) (u : Fin k → Space n) (b : Fin k → ℝ)
    (he : 0 < ε) (hh : 0 ≤ h) (hs : 0 < s) (hs' : s < m) :
    ∃ L : Law d, L.stopped m s ∧ (∀ v, L.moments m s v) ∧
      logs U u b ε 0 (h+s) ≤
        ∑ i, L.p i * logs U u b ε (push U (L.x i)) (h + level m (L.top i)) := by
  let w j := pull U (u j)
  have ht := Test.shift (hs.trans hs') hh (Test.for_logs w b (by linarith) he)
  have ha : Active (fun x y => logs (ident d) w b ε x (h+y)) ∨
      ∀ x y, logs (ident d) w b ε x (h+y) = logs (ident d) w b ε 0 (h+s) := by
    rcases logs_active w b he (h+s) with hz|hz
    · exact Or.inl (hz.shift h)
    · exact Or.inr fun x y => hz x (h+y)
  obtain ⟨L,hL,hM,hF⟩ := finite_exit_all hs hs' ht ha
  refine ⟨L,hL,hM,?_⟩
  simpa only [Law.comparison,w,pull_logs,push_zero] using hF

/-- Exact finite stopping law from §5.1 at initial height one. -/
theorem at_one (U : Factor n d) (u : Fin k → Space n) (b : Fin k → ℝ)
    (he : 0 < ε) (hm : 1 < m) :
    ∃ L : Law d, L.prob true = 1/m ∧
      (∀ v : Space n, (∑ i, L.p i * lin v (push U (L.x i))) = 0 ∧
        (∑ i, L.p i * (lin v (push U (L.x i)))^2) = (m-1)*variance U v) ∧
      logs U u b ε 0 1 ≤ ∑ i, L.p i * logs U u b ε (push U (L.x i)) (level m (L.top i)) := by
  obtain ⟨L,hL,hM,hF⟩ := between_heights U u b he (le_refl 0) zero_lt_one hm
  have hm' := zero_lt_one.trans hm
  refine ⟨L,hL.top_prob hm',fun v => ?_,by simpa only [zero_add] using hF⟩
  simpa only [pairing,one_mul,pull_variance] using
    And.intro (hM (pull U v)).mean_all ((hM (pull U v)).second_all hL hm')

end Slicing.Exit
end
end

@[expose] public section

/-!
# Two-height comparison from the real optimizer

Use the lower test at the real displacement optimum (9) and the upper
test (4). The allowance on the penalty at the lower exit is a uniform one
on the chosen box. The upper gap can be subtracted by taking its minimum
on the upper box. The formula applies to fixed covariance factors.
-/
noncomputable section
namespace Slicing.StopLog
open Finset RealMove
variable {n k : ℕ}

def tilt (c D : Space n) (p : ℝ) : Space n := fun i => c i + 2*p*D i

theorem shift_penalty (c D z : Space n) (p A : ℝ) :
    penalty (tilt c D p) p z + (penalty c p D + A) =
      penalty c p (D+z) + A := by
  unfold penalty lin tilt
  simp only [Pi.add_apply,mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

def center (t : LogTest n k) (D : Space n) (j : Fin k) :=
  t.value j + lin (t.normal j) D

def scaled (y : ℝ) (U : Factor n n) : Factor n n := fun i h => y * U i h

theorem scaled_power (U : Factor n n) (y : ℝ) (i : Fin n) :
    power (scaled y U) i = y^2 * power U i := by
  simp only [power, scaled, mul_pow, mul_sum]

theorem scaled_variance (U : Factor n n) (y : ℝ) (u : Space n) :
    variance (scaled y U) u = y^2 * variance U u := by
  have he (l : Fin n) : ∑ i, u i * scaled y U i l = y * ∑ i, u i * U i l := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp only [variance,he,mul_pow]
  rw [mul_sum]

theorem at_height (t : LogTest n k) (U : Factor n n) (D z : Space n) (y : ℝ) :
    logs U t.normal (center t D) t.eps z y =
      t.payoff (D+z) (scaled y U) + penalty t.slope t.ap (D+z) + t.p*y^2*total U := by
  have hsum : logs U t.normal (center t D) t.eps z y =
      ∑ j, Real.log ((t.value j + lin (t.normal j) (D+z))^2 +
        variance (scaled y U) (t.normal j) + t.eps^2) := by
    apply sum_congr rfl
    intro j _
    rw [row,scoreSq,center,scaled_variance]
    simp only [lin,Pi.add_apply,mul_add,sum_add_distrib,add_assoc]
  have htr : total (scaled y U) = y^2 * total U := by simp only [total,scaled_power,mul_sum]
  rw [hsum]
  unfold LogTest.payoff penalty
  change _ = _ - _ - _ - t.p * total (scaled y U) + _ + _
  rw [htr]
  unfold variance lin
  ring

def sideTerm (r a : Space n) (D : ℝ) :=
  4 * max 0 D * ∑ i, Real.exp (-(a i * r i))

/-- The same unshifted slope occurs in the two majorants. The larger
quadratic coefficient at the lower exit gives a negative term at height one. -/
theorem payoff_bound (t : LogTest n k) (U : Factor n n) (D r a : Space n) {p m : ℝ}
    (A C : ℝ) (hp : t.ap ≤ p) (hq : 0 ≤ t.ap) (hm : 1 ≤ m)
    (hr : ∀ i, 0 ≤ r i) (ha : ∀ i, (a i)^2 * power U i * m^2 ≤ 1)
    (hlo : ∀ z, inside r z → t.payoff (D+z) 0 ≤ A + (p-t.ap)*sqLen (D+z))
    (hhi : ∀ z, inside r z → t.payoff (D+z) (scaled m U) + t.p*m^2*total U ≤ C) :
    t.payoff D U + t.p*total U ≤
      A + (p-t.ap)*sqLen D + 1/m*(C-A-(p-t.ap)*sqLen D)
        + total U * correction p t.ap m 1 + sideTerm r a (C-A) := by
  have ee (z : Space n) : penalty t.slope p z =
      penalty t.slope t.ap z + (p-t.ap)*sqLen z := by
    unfold penalty sqLen
    ring
  have h := split_comparison U t.normal (center t D) r a (tilt t.slope D p)
    (tilt t.slope D t.ap) (penalty t.slope p D + A) (penalty t.slope t.ap D + C)
    (max 0 (C-A)) t.eps_pos (hq.trans hp) hq (zero_lt_one.trans_le hm) (le_max_left _ _) hr ha
    (fun z hz => by
      rw [at_height, shift_penalty, ee]
      rw [show scaled 0 U = 0 by funext i j; simp [scaled]]
      linarith only [hlo z hz])
    (fun z hz => by
      rw [at_height, shift_penalty]
      linarith only [hhi z hz])
    (fun z _ => by
      rw [shift_penalty,shift_penalty,ee]
      linarith only [mul_nonneg (sub_nonneg.mpr hp) (sqLen_nonneg (D+z)), le_max_right 0 (C-A)])
    zero_le_one hm
  rw [at_height,add_zero,show scaled 1 U = U by funext i j; simp [scaled],ee] at h
  unfold sideTerm
  linarith only [h]

/-- Deterministic fixed-covariance version of the endpoint part of (27).
D may include the shift D*, the outgoing test and its chosen correction.
The upper gap admits G=0 with no extra hypothesis beyond feasibility. -/
theorem from_optimum {x : Allowance n k} {P : Space n → ℝ} (w : Optimum x P)
    (U : Factor n n) (D r a : Space n) {m : ℝ} (M G : ℝ)
    (hq : 0 ≤ x.test.ap) (hm : 1 ≤ m)
    (hr : ∀ i, 0 ≤ r i) (ha : ∀ i, (a i)^2 * power U i * m^2 ≤ 1)
    (hD : ∀ i, |D i| + r i ≤ x.test.rad)
    (hM : ∀ z, inside r z → P (D+z) ≤ M)
    (hG : ∀ z, inside r z → G ≤ x.gap (D+z) (scaled m U)) :
    let R := w.delta + x.test.p*m^2*total U - G - M
    x.test.payoff D U + x.test.p*total U - x.test.ap/2*sqLen D ≤
      objective x P w.D + M + 1/m*(R - x.test.ap/2*sqLen D) +
      total U * correction (3/2*x.test.ap) x.test.ap m 1 + sideTerm r a R := by
  let A := objective x P w.D + M
  let C := x.test.best + x.test.p*m^2*total U - G
  have h := payoff_bound x.test U D r a (p := 3/2*x.test.ap) A C
    (by linarith only [hq]) hq hm hr ha
    (fun z hz => by
      have hd : ∀ i, |(D+z) i| ≤ x.test.rad := fun i =>
        (abs_add_le (D i) (z i)).trans ((add_le_add le_rfl (hz i)).trans (hD i))
      have h := w.maximal _ hd
      unfold A
      unfold objective at h ⊢
      linarith only [h,hM z hz])
    (fun z hz => by
      have h := hG z hz
      unfold Allowance.gap Allowance.beta at h
      unfold C
      linarith only [h])
  have he : w.delta + x.test.p*m^2*total U - G - M = C - A := by
    unfold Optimum.delta C A
    ring
  dsimp only
  rw [he]
  change _ ≤ A + _ + _ + _
  linarith only [h]

/-- The choice G = 0 follows from the stated diagonal and displacement caps. -/
theorem admissible_gap (x : Allowance n k) (U : Factor n n) (D r : Space n) (m : ℝ)
    (hD : ∀ i, |D i| + r i ≤ x.test.rad)
    (hU : ∀ i, m^2 * power U i ≤ x.test.cap) :
    ∀ z, inside r z → 0 ≤ x.gap (D+z) (scaled m U) := by
  intro z hz
  apply x.gap_nonneg
  intro i
  refine ⟨(abs_add_le (D i) (z i)).trans ((add_le_add le_rfl (hz i)).trans (hD i)), ?_⟩
  change power (scaled m U) i ≤ _
  rw [scaled_power]
  exact hU i

end Slicing.StopLog
end
end

@[expose] public section

/-! # Subtracting the optimizer at both exits, §5.1
The same tilted linear form occurs at either exit. The upper gap and
the quadratic saving on the real move are retained. -/
noncomputable section
namespace Slicing.Exit
open Finset StopLog
open Slicing.RealMove (Optimum objective objective_eq sqLen sqLen_nonneg oriented)
variable {n k : ℕ} {d : Allowance n k} {P : Space n → ℝ}

theorem square_save (D v : Space n) :
    sqLen D / 20 - sqLen v / 19 ≤ sqLen (D+v) := by
  unfold sqLen
  rw [sum_div,sum_div,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.add_apply]
  linarith only [sq_nonneg (19*D i + 20*v i)]

def gain (t : LogTest n k) (U : Factor n n) (D v : Space n) (y : ℝ) :=
  logs U t.normal (StopLog.center t D) t.eps v y - RealMove.logs t D

theorem expansion (t : LogTest n k) (D v : Space n) :
    penalty t.slope t.ap (D+v) + t.ap/2 * sqLen (D+v) =
      penalty t.slope t.ap D + t.ap/2 * sqLen D + oriented t D v +
        3/2*t.ap*sqLen v := by
  have h := shift_penalty t.slope D v (3/2*t.ap) 0
  have ht : lin (tilt t.slope D (3/2*t.ap)) v = oriented t D v := by
    refine sum_congr rfl fun i _ => ?_
    unfold tilt
    ring
  unfold penalty at h ⊢
  rw [ht] at h
  unfold sqLen
  linarith only [h]

theorem bottom (w : Optimum d P) (U : Factor n n) (v : Space n)
    (h : ∀ j, |(w.D+v) j| ≤ d.test.rad) :
    gain d.test U w.D v 0 ≤ oriented d.test w.D v +
    3/2*d.test.ap*sqLen v + P (w.D+v) - P w.D := by
  have he := w.maximal _ h
  unfold gain
  rw [at_height,show scaled 0 U = 0 by ext i j; simp [scaled]]
  rw [objective,objective_eq] at he
  have hc := expansion d.test w.D v
  change _ + _ = (∑ i, d.test.slope i*w.D i) + d.test.ap*sqLen w.D + _ + _ + _ at hc
  linarith only [he,hc]

theorem top (w : Optimum d P) (U : Factor n n) (v : Space n)
    (m : ℝ) (ha : 0 ≤ d.test.ap) :
    gain d.test U w.D v m ≤ oriented d.test w.D v +
      (3/2+1/38)*d.test.ap*sqLen v - P w.D +
      (w.delta + d.test.p*m^2*total U - d.test.ap*sqLen w.D/40 -
       d.gap (w.D+v) (scaled m U)) := by
  unfold gain
  rw [at_height, Optimum.delta, objective_eq, Allowance.gap, Allowance.beta]
  have hc := expansion d.test w.D v
  change _ + _ = (∑ i, d.test.slope i*w.D i) + d.test.ap*sqLen w.D + _ + _ + _ at hc
  linarith only [hc,mul_le_mul_of_nonneg_left (square_save w.D v) ha]

end Slicing.Exit
end
end
