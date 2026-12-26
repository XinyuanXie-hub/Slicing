module

public import Slicing.ExitPayoff
public import Slicing.StripMove

@[expose] public section

/-! # Strip comparison for one-sided deviation bounds

Exponential tests used for clipping have unbounded negative deviation
from the linear interpolation between their boundary values. The maximum
principle only needs a uniform upper bound on this deviation. -/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog Filter Topology
variable {d k : ℕ} {m s : ℝ} {F G : Space d → ℝ → ℝ}

structure UpperTest (m : ℝ) (F : Space d → ℝ → ℝ) : Prop where
  cont : Continuous (fun w : Space d × ℝ => F w.1 w.2)
  bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ x y, 0 ≤ y → y ≤ m → deviation m F x y ≤ D

theorem Test.upper (hf : Test m F) : UpperTest m F := by
  obtain ⟨D,hD,hf'⟩ := hf.bound
  exact ⟨hf.cont,D,hD,fun x y hy hy' => (le_abs_self _).trans (hf' _ _ hy hy')⟩

namespace UpperTest

theorem add (hf : UpperTest m F) (hg : UpperTest m G) :
    UpperTest m (fun x y => F x y + G x y) := by
  obtain ⟨A,hA,hf'⟩ := hf.bound
  obtain ⟨B,hB,hg'⟩ := hg.bound
  refine ⟨hf.cont.add hg.cont,A+B,by positivity,fun x y hy hy' => ?_⟩
  have he : deviation m (fun x y => F x y + G x y) x y =
      deviation m F x y + deviation m G x y := by unfold deviation; ring
  rw [he]
  exact add_le_add (hf' _ _ hy hy') (hg' _ _ hy hy')

theorem mul (hf : UpperTest m F) {c : ℝ} (hc : 0 ≤ c) :
    UpperTest m (fun x y => c * F x y) := by
  obtain ⟨A,hA,hf'⟩ := hf.bound
  refine ⟨continuous_const.mul hf.cont,c * A,by positivity,fun x y hy hy' => ?_⟩
  have he : deviation m (fun x y => c*F x y) x y = c*deviation m F x y := by
    unfold deviation; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (hf' _ _ hy hy') hc

theorem sum {ι : Type*} [Fintype ι] {f : ι → Space d → ℝ → ℝ}
    (h : ∀ i, UpperTest m (f i)) : UpperTest m (fun x y => ∑ i, f i x y) := by
  choose D hD hD' using fun i => (h i).bound
  refine ⟨continuous_finsetSum _ (fun i _ => (h i).cont),∑ i,D i,
    sum_nonneg fun i _ => hD i,fun x y hy hy' => ?_⟩
  have e : deviation m (fun x y => ∑ i, f i x y) x y =
      ∑ i, deviation m (f i) x y := by
    simp only [deviation,mul_sum,sum_add_distrib,sum_sub_distrib]
  rw [e]
  exact sum_le_sum fun i _ => hD' i _ _ hy hy'

theorem strip (hm : 0 < m) (hf : UpperTest m F)
    (ht : ∀ x y, 0 ≤ y → y ≤ m → ∃ L, Trace (ident d) x y F L ∧ 0 ≤ L)
    (h₀ : ∀ x, F x 0 ≤ 0) (h₁ : ∀ x, F x m ≤ 0)
    (z : Space d) (hs : 0 ≤ s) (hs' : s ≤ m) : F z s ≤ 0 := by
  obtain ⟨D,hD,hf'⟩ := hf.bound
  have hbox (x : Space d) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ m) : F x y ≤ D := by
    have h := hf' x y hy hy'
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

theorem strip_strict (hs : 0 < s) (hs' : s < m) (hf : UpperTest m F)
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

end UpperTest
end Slicing.Exit
end
end

@[expose] public section

/-! # Simultaneous comparisons on the same stopping law -/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog
variable {d k : ℕ} {m s : ℝ} {ι : Type} [Fintype ι]
variable {F : ι → Space d → ℝ → ℝ}

abbrev Allowance (ι : Type) := ι → {r : ℝ // 0 ≤ r}

theorem allowance_zero : ((0 : {r : ℝ // 0 ≤ r}) : ℝ) = 0 := rfl

def joint (F : ι → Space d → ℝ → ℝ) (c : ι → ℝ) (s : ℝ)
    (x : Space d) (y : ℝ) (z : Allowance ι) :=
  ∑ j, c j * (F j x y - F j 0 s - (z j).val)

theorem joint_nonneg {c : ι → ℝ} {s y A : ℝ} {x : Space d}
    (h : ∀ z, A + joint F c s x y z ≤ 0) : ∀ i, 0 ≤ c i := by
  classical
  intro i
  by_contra! hc
  let R := A + joint F c s x y 0
  have hR : R ≤ 0 := h 0
  let w := R/c i + 1
  have hw := div_nonneg_of_nonpos hR hc.le
  let z : Allowance ι := fun j => if j = i then ⟨w,by unfold w; positivity⟩ else 0
  have e : joint F c s x y z = joint F c s x y 0 - c i * w := by
    simp only [joint,Pi.zero_apply,allowance_zero,sub_zero]
    have he : ∑ j, c j * (z j).val = c i*w := by
      rw [sum_eq_single i]
      · simp [z]
      · intro j _ hj
        simp [z,hj]
      · simp
    simp_rw [mul_sub _ (_ - _) _,sum_sub_distrib,he]
  have hz := h z
  rw [e,← add_sub_assoc] at hz
  change R - c i * (R/c i+1) ≤ 0 at hz
  rw [mul_add,mul_div_cancel₀ _ hc.ne] at hz
  linarith

theorem joint_active {c : ι → ℝ} (s : ℝ) (ha : ∀ i, Active (F i))
    (hc : ∀ i, 0 ≤ c i) (hpos : ∃ i, 0 < c i) :
    Active (fun x y => joint F c s x y 0) := by
  intro x y
  choose L hL hp using fun i => ha i x y
  obtain ⟨j,hj⟩ := hpos
  simp only [joint,Pi.zero_apply,allowance_zero,sub_zero]
  refine ⟨_,Trace.sum (f:= fun i x y => c i*(F i x y - F i 0 s))
    (c:= fun i => c i*(L i-0)) (fun i => ((hL i).sub (Trace.const _)).mul _), ?_⟩
  simp only [sub_zero]
  exact sum_pos' (fun i _ => mul_nonneg (hc i) (hp i).le) ⟨j,mem_univ j,mul_pos hj (hp j)⟩

theorem joint_bound {c : ι → ℝ} (s : ℝ) (ht : ∀ i, UpperTest m (F i))
    (hc : ∀ i, 0 ≤ c i) : UpperTest m (fun x y => joint F c s x y 0) := by
  simp only [joint,Pi.zero_apply,allowance_zero,sub_eq_add_neg,neg_zero,add_zero]
  exact UpperTest.sum (f:= fun i x y => c i*(F i x y + -(F i 0 s)))
    (fun i => ((ht i).add (Test.const _).upper).mul (hc i))

theorem joint_dual {r : ℝ} {c : ι → ℝ} {u : Fin k → Space d} {a b A B : Fin k → ℝ}
    (hs : 0 < s) (hs' : s < m) (ht : ∀ i, UpperTest m (F i)) (ha : ∀ i, Active (F i))
    (h₀ : ∀ x z, center u a b (lower m s) univ x + r*(0-s) + joint F c s x 0 z ≤ 0)
    (h₁ : ∀ x z, center u A B (upper m s) univ x + r*(m-s) + joint F c s x m z ≤ 0) :
    (∀ x z, center u a b (lower m s) univ x + r*(0-s) + joint F c s x 0 z = 0) ∧
    (∀ x z, center u A B (upper m s) univ x + r*(m-s) + joint F c s x m z = 0) := by
  have hm := hs.trans hs'
  have hc := joint_nonneg (h₀ 0)
  by_cases hpos : ∃ i, 0 < c i
  · let G := fun x y => harmonic u a b A B m s x y + r*(y-s) + joint F c s x y 0
    have good : UpperTest m G := ((harmonic_test u a b A B s hm).add
      ((Test.vertical (fun y => y-s) (by fun_prop)).mul r)).upper.add (joint_bound s ht hc)
    have pos : Active G := by
      intro x y
      obtain ⟨L,hh,hl⟩ := joint_active s ha hc hpos x y
      refine ⟨_,((harmonic_trace u a b A B m s x y).add
        ((Trace.height.sub (Trace.const s)).mul r)).add hh,?_⟩
      simpa using hl
    have h := UpperTest.strip_strict hs hs' good pos
      (fun x => by simpa only [G,harmonic_bottom] using h₀ x 0)
      (fun x => by simpa only [G,harmonic_top _ _ _ _ _ s hm] using h₁ x 0)
    simp [G,harmonic_start _ _ _ _ _ s hm,joint] at h
  have hz (i) := (not_lt.mp (fun h => hpos ⟨i,h⟩)).antisymm (hc i)
  have h := dual (F:=fun _ _ => 0) (r:=r) (c:=0) (u:=u) (a:=a) (b:=b) (A:=A) (B:=B)
    hs hs' (Test.const 0) (Or.inr fun _ _ => rfl)
    (fun x _ => by simpa [joint,hz] using h₀ x 0)
    (fun x _ => by simpa [joint,hz] using h₁ x 0)
  exact ⟨fun x _ => by simpa [joint,hz] using h.1 x (noSlack _),
    fun x _ => by simpa [joint,hz] using h.2 x (noSlack _)⟩

abbrev JointPoint (d : ℕ) (ι : Type) := Bool × Space d × Allowance ι
abbrev JointIndex (k : ℕ) (ι : Type) := ι ⊕ Option (Bool × Bool × Fin k)

def features (u : Fin k → Space d) (F : ι → Space d → ℝ → ℝ) (m s : ℝ)
    (z : JointPoint d ι) : JointIndex k ι → ℝ
  | .inl j => F j z.2.1 (level m z.1) - F j 0 s - (z.2.2 j).val
  | .inr i => statistics u (fun _ _ => 0) m s (z.1,z.2.1,noSlack _) (some i)

def aux_weight (w : JointIndex k ι → ℝ) : Index k → ℝ
  | none => 0
  | some i => w (.inr i)

theorem joint_expand (u : Fin k → Space d) (F : ι → Space d → ℝ → ℝ)
    (w : JointIndex k ι → ℝ) (m s : ℝ) (t : Bool) (x : Space d) (z : Allowance ι) :
    ∑ i, w i * features u F m s (t,x,z) i =
      center u (coeff (aux_weight w) t false) (coeff (aux_weight w) t true) (duration m s t) univ x +
      w (.inr none) * (level m t - s) +
      joint F (fun i => w (.inl i)) s x (level m t) z := by
  have he := expand (F:=fun _ _ => 0) u (aux_weight w) m s t x (noSlack _)
  rw [Fintype.sum_option] at he
  simp only [aux_weight,zero_mul,zero_add,add_zero] at he
  rw [Fintype.sum_sum_type,add_comm]
  exact congrArg (· + joint F (fun i => w (.inl i)) s x (level m t) z) he

theorem dual_features (u : Fin k → Space d) (hs : 0 < s) (hs' : s < m)
    (ht : ∀ i, UpperTest m (F i)) (ha : ∀ i, Active (F i)) (w : JointIndex k ι → ℝ)
    (h : ∀ z, ∑ i, w i * features u F m s z i ≤ 0) :
    ∀ z, ∑ i, w i * features u F m s z i = 0 := by
  have hh (t : Bool) (x : Space d) (z : Allowance ι) := h (t,x,z)
  simp_rw [joint_expand] at hh
  let a := coeff (aux_weight w)
  have e := joint_dual (r:=w (.inr none)) (c:=fun i => w (.inl i)) (u:=u)
    (a:=a false false) (b:=a false true) (A:=a true false) (B:=a true true)
    hs hs' ht ha (hh false) (hh true)
  rintro ⟨t,x,z⟩
  rw [joint_expand]
  cases t
  · exact e.1 x z
  · exact e.2 x z

theorem simultaneous (hs : 0 < s) (hs' : s < m)
    (ht : ∀ i, UpperTest m (F i)) (ha : ∀ i, Active (F i)) :
    ∃ L : Law d, L.stopped m s ∧ (∀ v, L.moments m s v) ∧ ∀ j, L.comparison m s (F j) := by
  let e := Fintype.equivFin (Fin d ⊕ (Fin d × Fin d))
  let u j := probes d (e.symm j)
  have : Nonempty (JointPoint d ι) := ⟨false,0,0⟩
  obtain ⟨J,inst,p,z,hp,hn,h⟩ := finite_law _ (dual_features u hs hs' ht ha)
  let L : Law d := ⟨J,p,fun i => (z i).1, fun i => (z i).2.1,hp,hn⟩
  have hm (j) : L.moments m s (u j) :=
    fun t => ⟨h (.inr (some (t,false,j))), h (.inr (some (t,true,j)))⟩
  have hh (i) : L.moments m s (probes d i) := by simpa only [u,e.symm_apply_apply] using hm (e i)
  refine ⟨L,?_,all_moments (fun j => hh (.inl j)) (fun j k => hh (.inr (j,k))),fun j => ?_⟩
  · have h₁ := h (.inr none)
    simp only [features,statistics,mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul] at h₁
    exact sub_eq_zero.mp h₁
  · have h₀ := h (.inl j)
    simp only [features,mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul] at h₀
    exact sub_nonneg.mp ((sub_eq_zero.mp h₀).symm ▸
      sum_nonneg (s:=univ) (fun i _ => mul_nonneg (hp i) ((z i).2.2 j).property))

end Slicing.Exit
end
end

@[expose] public section

/-! # Exponential moment control on the same law as the logarithmic comparison -/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog
variable {d k n : ℕ} {m s h ε : ℝ} {ι : Type} [Fintype ι]

def expTest (m : ℝ) (v x : Space d) (y : ℝ) :=
  (-Real.exp (lin v x)) * cap m y

theorem exp_upper (m : ℝ) (v : Space d) : UpperTest m (expTest m v) := by
  refine ⟨by unfold expTest lin cap; fun_prop,0,le_rfl,fun x y hy hy' => ?_⟩
  have hc := mul_le_mul_of_nonneg_left (cap_lower hy hy') (Real.exp_pos (lin v x)).le
  unfold deviation expTest cap
  unfold cap at hc
  linarith only [hc]

theorem exp_active (v : Space d) (hv : variance (ident d) v * m^2 ≤ 1) :
    Active (expTest m v) := by
  intro x y
  let f := Real.exp (lin v x)
  refine ⟨f*(2-variance (ident d) v * cap m y),
    ⟨-f * (-2), fun l => (-cap m y)*(f * (v l)^2), ?_, ?_, ?_⟩, ?_⟩
  · have hcap : Second (fun t => cap m (y+t)) (-2) := by
      have h₁ : Second (fun t => y+t) 0 := by simpa using Second.affine y 1
      have h₂ : Second (fun t => (y+t)^2) 2 := by simpa using Second.square y 1
      simpa [cap] using ((Second.const (m^2)).add (h₁.mul m)).sub h₂
    exact hcap.mul (-f)
  · intro l
    have e : (fun t => expTest m v (dir (ident d) x l t) y) =
        (fun t => (-cap m y) * Real.exp (lin v x + t * v l)) := by
      funext t
      have h : dir (ident d) x l t = shift x l t := by ext; simp [dir,ident,shift]
      rw [h,expTest,lin_shift]
      ring
    rw [e]
    exact (Second.exp _ _).mul _
  · rw [← mul_sum,← mul_sum,identity_variance]
    ring
  · apply mul_pos (Real.exp_pos _)
    have hc : cap m y ≤ (5/4)*m^2 := by unfold cap; nlinarith [sq_nonneg (m-2*y)]
    linarith only [hv,mul_le_mul_of_nonneg_left hc (variance_nn (ident d) v)]

def Law.mgf (L : Law d) (v : Space d) := ∑ i, L.p i * Real.exp (lin v (L.x i))

theorem Law.comparison.exponential {L : Law d} {v : Space d} (hm : 0 < m)
    (h : L.comparison m s (expTest m v)) :
    L.mgf v ≤ 1 + s*(m-s)/m^2 := by
  have e (t : Bool) : cap m (level m t) = m^2 := by cases t <;> simp [cap,level]; ring
  simp only [comparison,expTest,e,show lin v (0:Space d) = 0 by simp [lin],Real.exp_zero,
    neg_mul,mul_neg,sum_neg_distrib,← mul_assoc,← sum_mul] at h
  unfold mgf
  rw [← mul_le_mul_iff_left₀ (sq_pos_of_pos hm),add_mul,div_mul_cancel₀ _ (sq_pos_of_pos hm).ne']
  unfold cap at h
  linarith only [h]

theorem simultaneous_extra {F : ι → Space d → ℝ → ℝ} {G : Space d → ℝ → ℝ}
    (hs : 0 < s) (hs' : s < m) (ht : ∀ i, UpperTest m (F i)) (ha : ∀ i, Active (F i))
    (hg : UpperTest m G) (hga : Active G ∨ ∀ x y, G x y = G 0 s) :
    ∃ L : Law d, L.stopped m s ∧ (∀ v, L.moments m s v) ∧
      (∀ j, L.comparison m s (F j)) ∧ L.comparison m s G := by
  rcases hga with hga|hga
  · let A : Option ι → Space d → ℝ → ℝ := fun i => Option.elim i G F
    obtain ⟨L,hL,hM,hF⟩ := simultaneous (F:=A) hs hs'
      (fun i => by cases i with | none => exact hg | some i => exact ht i)
      (fun i => by cases i with | none => exact hga | some i => exact ha i)
    exact ⟨L,hL,hM,fun i => hF (some i),hF none⟩
  obtain ⟨L,hL,hM,hF⟩ := simultaneous hs hs' ht ha
  refine ⟨L,hL,hM,hF,?_⟩
  unfold Law.comparison
  simp_rw [fun i => hga (L.x i) (level m (L.top i)),← sum_mul,L.norm,one_mul]
  exact le_rfl

/-- Joint exact moments, exponential bounds for finitely many directions, and
the logarithmic submartingale inequality between two heights. -/
theorem with_exponentials (U : Factor n d) (u : Fin k → Space n) (b : Fin k → ℝ)
    (v : ι → Space d) (hv : ∀ i, variance (ident d) (v i) * m^2 ≤ 1)
    (he : 0 < ε) (hh : 0 ≤ h) (hs : 0 < s) (hs' : s < m) :
    ∃ L : Law d, L.stopped m s ∧ (∀ a, L.moments m s a) ∧
      (∀ i, L.mgf (v i) ≤ 1 + s*(m-s)/m^2) ∧
      logs U u b ε 0 (h+s) ≤
        ∑ i, L.p i * logs U u b ε (push U (L.x i)) (h + level m (L.top i)) := by
  let w j := pull U (u j)
  have ht := Test.shift (hs.trans hs') hh (Test.for_logs w b (by linarith) he)
  have ha : Active (fun x y => logs (ident d) w b ε x (h+y)) ∨
      ∀ x y, logs (ident d) w b ε x (h+y) = logs (ident d) w b ε 0 (h+s) := by
    rcases logs_active w b he (h+s) with hz|hz
    · exact Or.inl (hz.shift h)
    · exact Or.inr fun x y => hz x (h+y)
  obtain ⟨L,hL,hM,hE,hF⟩ := simultaneous_extra (F:=fun i => expTest m (v i)) hs hs'
    (fun i => exp_upper m _) (fun i => exp_active _ (hv i)) ht.upper ha
  refine ⟨L,hL,hM,fun i => (hE i).exponential (hs.trans hs'),?_⟩
  simpa only [Law.comparison,w,pull_logs,push_zero] using hF

end Slicing.Exit
end
end

@[expose] public section

/-! The threshold for the clipping argument in §5.1. The horizontal
projection has unit variance rate before multiplication by q. -/
noncomputable section
namespace Slicing.Exit
open Finset StopLog
variable {d : ℕ} {m τ q b e : ℝ}

def low (m τ q b e z : ℝ) (t : Bool) : Prop :=
  (b + q*z)^2 + e + (level m t)^2*q^2 ≤ τ^6

theorem low_score {z : ℝ} {t : Bool} (he : 0 ≤ e) (ht : 0 < τ)
    (h : low m τ q b e z t) : |b+q*z| ≤ τ^3 := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,show 3*2=6 by rfl]
  unfold low at h
  linarith only [he,h,mul_nonneg (sq_nonneg (level m t)) (sq_nonneg q)]

theorem low_large {z : ℝ} {t : Bool} (he : 0 ≤ e) (ht : 0 < τ) (ht' : τ ≤ 1/8)
    (hm : 1 < m) (hq : 0 < q) (h : low m τ q b e z t) (hh : τ ≤ q^2) :
    t = false ∧ |b/q+z| ≤ τ^2 := by
  have hp : τ^6 < τ := (pow_le_pow_of_le_one ht.le (by linarith) (by decide : 2 ≤ 6)).trans_lt (by nlinarith)
  have hy : τ ≤ q := by
    apply le_of_sq_le_sq _ hq.le
    nlinarith
  constructor
  · cases t
    · rfl
    · simp only [low,level,ite_true] at h
      exfalso
      linarith only [h,he,hp,hh,sq_nonneg (b+q*z),mul_le_mul_of_nonneg_right
        (one_le_pow₀ hm.le (n:=2)) (sq_nonneg q)]
  · rw [show b/q + z = (b+q*z)/q by field_simp,abs_div,abs_of_pos hq,div_le_iff₀ hq]
    exact (low_score he ht h).trans (by rw [pow_succ]; gcongr)

theorem low_small {z : ℝ} {t : Bool} (he : 0 ≤ e) (ht : 0 < τ) (ht' : τ ≤ 1/8)
    (hs : b^2 + e + q^2 = 1) (h : low m τ q b e z t) (hh : q^2 ≤ τ) :
    1/2 ≤ |q*z| := by
  have hp : τ^6 ≤ τ := pow_le_of_le_one ht.le (by linarith) (by decide)
  have hp' : τ^3 ≤ τ := pow_le_of_le_one ht.le (by linarith) (by decide)
  have hb : 3/4 ≤ |b| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    unfold low at h
    linarith only [h,hs,hh,hp,ht',sq_nonneg (b+q*z),
      mul_nonneg (sq_nonneg (level m t)) (sq_nonneg q)]
  have h' := abs_sub (b+q*z) (q*z)
  rw [add_sub_cancel_right] at h'
  linarith only [h',hb,ht',hp',low_score he ht h]

theorem fourth_exp (z : ℝ) :
    z^4 ≤ 4096 * (Real.exp (z/2) + Real.exp (-(z/2))) := by
  have aux (x : ℝ) (hx : 0 ≤ x) : x^4 ≤ 4096 * Real.exp (x/2) := by
    have h := Real.add_one_le_exp (x/8)
    have hq := pow_le_pow_left₀ (by positivity : 0 ≤ x/8)
      (by linarith only [h] : x/8 ≤ Real.exp (x/8)) 4
    rw [← Real.exp_nat_mul,show ((4:ℕ):ℝ)*(x/8) = x/2 by norm_num; ring] at hq
    linarith only [hq]
  rcases le_total 0 z with hz|hz
  · linarith only [aux z hz,Real.exp_pos (-(z/2))]
  have h := aux (-z) (neg_nonneg.mpr hz)
  rw [neg_div] at h
  linarith only [h,Real.exp_pos (z/2)]
end Slicing.Exit
end
end

@[expose] public section

/-! A regularized Poisson kernel for measuring concentration at the lower exit.
The pole is placed below the lower boundary. -/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog
variable {d : ℕ}

def poisson (v : Space d) (b a : ℝ) (x : Space d) (y : ℝ) :=
  -(y+a) / ((b + lin v x)^2 + (y+a)^2 + a^2)

private theorem poisson_line (s r u w : ℝ) {a : ℝ} (ha : 0 < a) :
    let q := s^2 + r^2 + a^2
    let h := 2*s*u + 2*r*w
    Second (fun t => -(r+t*w) / ((s+t*u)^2 + (r+t*w)^2 + a^2))
      ((r*(2*u^2+2*w^2)+2*w*h)/q^2 - 2*r*h^2/q^3) := by
  dsimp only
  let D (t : ℝ) := (s+t*u)^2 + (r+t*w)^2 + a^2
  let H (t : ℝ) := 2*(s+t*u)*u + 2*(r+t*w)*w
  have hD (t) : 0 < D t := by unfold D; positivity
  have h (c v t : ℝ) : HasDerivAt (fun z => c+z*v) v t := by
    simpa using ((hasDerivAt_id' t).mul_const v).const_add c
  have hq (t) : HasDerivAt D (H t) t := by
    simpa [D,H] using (((h s u t).fun_pow 2).fun_add ((h r w t).fun_pow 2)).add_const (a^2)
  have hh : HasDerivAt H (2*u^2+2*w^2) 0 := by
    convert (((h s u 0).const_mul 2).mul_const u).fun_add (((h r w 0).const_mul 2).mul_const w) using 1
    ring
  refine ⟨fun t => ((-w)*D t - (-(r+t*w))*H t) / D t ^ 2,
    fun t => (h r w t).neg.div (hq t) (hD t).ne', ?_⟩
  have hnum := ((hq 0).const_mul (-w)).fun_sub ((h r w 0).neg.mul hh)
  convert hnum.div ((hq 0).fun_pow 2) (pow_ne_zero 2 (hD 0).ne') using 1
  simp only [Pi.neg_apply,Pi.mul_apply,D,H,zero_mul,add_zero]
  field_simp
  ring

theorem poisson_trace (v : Space d) (b : ℝ) {a : ℝ} (ha : 0 < a)
    (hv : variance (ident d) v = 1) (x : Space d) (y : ℝ) (hy : 0 ≤ y) :
    ∃ L, Trace (ident d) x y (poisson v b a) L ∧ 0 < L := by
  let s := b + lin v x
  let r := y + a
  let q := s^2 + r^2 + a^2
  have hr : 0 < r := add_pos_of_nonneg_of_pos hy ha
  have hq : 0 < q := by unfold q; positivity
  refine ⟨8*a^2*r/q^3, ⟨6*r/q^2 - 8*r^3/q^3,
    fun l => (2*r/q^2 - 8*r*s^2/q^3)*(v l)^2, ?_, ?_, ?_⟩, by positivity⟩
  · have e : (fun t => poisson v b a x (y+t)) =
        (fun t => -(r+t*1) / ((s+t*0)^2 + (r+t*1)^2 + a^2)) := by
      funext t
      simp [poisson,s,r,add_right_comm y t a]
    rw [e]
    convert poisson_line s r 0 1 ha using 1
    unfold q
    ring
  · intro l
    have e : (fun t => poisson v b a (dir (ident d) x l t) y) =
        (fun t => -(r+t*0) / ((s+t*v l)^2 + (r+t*0)^2 + a^2)) := by
      funext t
      have h : dir (ident d) x l t = shift x l t := by ext; simp [dir,ident,shift]
      simp [poisson,s,r,h,lin_shift,add_assoc]
    rw [e]
    convert poisson_line s r (v l) 0 ha using 1
    unfold q
    ring
  · rw [identity_variance] at hv
    rw [← mul_sum,hv]
    field_simp
    unfold q
    ring

theorem poisson_upper (v : Space d) (b : ℝ) {a m : ℝ} (ha : 0 < a)
    (hm : 0 < m) : UpperTest m (poisson v b a) := by
  refine ⟨?_,1/a,by positivity,fun x y hy hy' => ?_⟩
  · unfold poisson
    apply Continuous.div
    · fun_prop
    · unfold lin
      fun_prop
    · intro z
      positivity
  · have lo (t : ℝ) (ht : 0 ≤ t) : -(1/a) ≤ poisson v b a x t := by
      rw [poisson, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) ha]
      nlinarith only [sq_nonneg (b + lin v x),sq_nonneg a,sq_nonneg t,mul_nonneg ht ha.le]
    have hn : poisson v b a x y ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    unfold deviation
    linarith only [hn, mul_le_mul_of_nonneg_left (lo m hm.le) (div_nonneg hy hm.le),
      mul_le_mul_of_nonneg_left (lo 0 le_rfl) (sub_nonneg.mpr ((div_le_one hm).mpr hy'))]

end Slicing.Exit
end
end

@[expose] public section

/-! A lower-exit estimate from a Poisson kernel, paired with exponential
tails at low variance. The bound is proportional to the row variance. -/
noncomputable section
namespace Slicing.Exit
open Finset StopLog
open scoped Classical
variable {d : ℕ} {m τ q b e : ℝ} {L : Law d} {v : Space d}

theorem poisson_prob {a c : ℝ} (ha : 0 < a) (hm : 1 < m)
    (h : L.comparison m 1 (poisson v c a)) (S : Finset L.J)
    (hs : ∀ i ∈ S, L.top i = false ∧ |c+lin v (L.x i)| ≤ a) :
    ∑ i ∈ S, L.p i ≤ 3*a := by
  have hn (i : L.J) : poisson v c a (L.x i) (level m (L.top i)) ≤ 0 := by
    have hy : 0 ≤ level m (L.top i) := by unfold level; split <;> linarith
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by linarith)) (by positivity)
  have hl : -1 ≤ poisson v c a 0 1 := by
    rw [poisson,le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (c+lin v 0),ha,sq_nonneg a]
  have bound (i : L.J) (hi : i ∈ S) :
      L.p i ≤ -(3*a)*(L.p i*poisson v c a (L.x i) (level m (L.top i))) := by
    obtain ⟨ht,hv⟩ := hs i hi
    rw [ht,show level m false = 0 by rfl,poisson,zero_add,mul_left_comm]
    apply le_mul_of_one_le_right (L.nn i)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hv' := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at hv'
    linarith only [hv']
  refine (sum_le_sum bound).trans ?_
  have hh := sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (f:=fun i => -(3*a)*(L.p i*poisson v c a (L.x i) (level m (L.top i))))
    (fun i _ _ => mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos (L.nn i) (hn i)))
  apply hh.trans
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (hl.trans h) ha.le]

theorem fourth_mgf (hp : L.mgf ((1/2:ℝ) • v) ≤ 2)
    (hn : L.mgf (-((1/2:ℝ) • v)) ≤ 2) :
    ∑ i, L.p i*(lin v (L.x i))^4 ≤ 16384 := by
  have linp (x : Space d) : lin ((1/2:ℝ) • v) x = lin v x / 2 := by
    unfold lin
    rw [sum_div]
    exact sum_congr rfl fun j _ => by rw [Pi.smul_apply,smul_eq_mul]; ring
  have linn (x : Space d) : lin (-((1/2:ℝ) • v)) x = -(lin v x / 2) := by
    rw [← linp]
    simp [lin,sum_neg_distrib]
  apply (sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (fourth_exp (lin v (L.x i))) (L.nn i)).trans
  simp only [Law.mgf,linp,linn] at hp hn
  simp only [mul_left_comm (L.p _) (4096:ℝ),← mul_sum,mul_add,sum_add_distrib]
  linarith only [hp,hn]

theorem rare (hm : 1 < m) (ht : 0 < τ) (ht' : τ ≤ 1/8)
    (he : 0 ≤ e) (hq : 0 < q) (hs : b^2 + e + q^2 = 1)
    (h : L.comparison m 1 (poisson v (b/q) (τ^2)))
    (hp : L.mgf ((1/2:ℝ) • v) ≤ 2) (hn : L.mgf (-((1/2:ℝ) • v)) ≤ 2) :
    (∑ i ∈ univ.filter (fun i => low m τ q b e (lin v (L.x i)) (L.top i)), L.p i)
      ≤ 262144*τ*q^2 := by
  let S := univ.filter (fun i => low m τ q b e (lin v (L.x i)) (L.top i))
  change ∑ i ∈ S, L.p i ≤ _
  rcases le_total τ (q^2) with hh|hh
  · apply (poisson_prob (by positivity) hm h S (fun i hi =>
      low_large he ht ht' hm hq (mem_filter.mp hi).2 hh)).trans
    linarith only [mul_le_mul_of_nonneg_left hh ht.le,sq_nonneg τ]
  have bound (i) (hi : i ∈ S) :
      L.p i ≤ (16*q^4)*(L.p i * (lin v (L.x i))^4) := by
    have hqz := low_small he ht ht' hs (mem_filter.mp hi).2 hh
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hqz 4
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul (|_|),sq_abs,← pow_mul,mul_pow] at hu
    linarith only [mul_le_mul_of_nonneg_left hu (L.nn i)]
  refine (sum_le_sum bound).trans ?_
  rw [← mul_sum]
  have ht₄ : ∑ i ∈ S, L.p i * (lin v (L.x i))^4 ≤ 16384 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => mul_nonneg (L.nn i) (by positivity))).trans (fourth_mgf hp hn)
  linarith only [mul_le_mul_of_nonneg_left ht₄ (show 0 ≤ q^4 by positivity),
    mul_le_mul_of_nonneg_left hh (sq_nonneg q)]

end Slicing.Exit
end
end

@[expose] public section

/-! # Subharmonic tests on the closed strip

It suffices to check positivity of the trace on the interval of
heights reached by the law. The separation variables at the two
endpoints are unchanged. -/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog Filter Topology
variable {d k : ℕ} {m s : ℝ}

def LocalActive (m : ℝ) (F : Space d → ℝ → ℝ) : Prop :=
  ∀ x y, 0 ≤ y → y ≤ m → ∃ L, Trace (ident d) x y F L ∧ 0 < L

theorem Active.toLocal {F : Space d → ℝ → ℝ} (h : Active F) : LocalActive m F :=
  fun x y _ _ => h x y

namespace UpperTest
variable {F : Space d → ℝ → ℝ}

theorem strip_strict_local (hs : 0 < s) (hs' : s < m) (hf : UpperTest m F)
    (ht : LocalActive m F)
    (h₀ : ∀ x, F x 0 ≤ 0) (h₁ : ∀ x, F x m ≤ 0) :
    F 0 s < 0 := by
  have h {u : ℝ} := strip (s:=u) (hs.trans hs') hf (fun x y hy hz => by
    obtain ⟨L,hL,hL'⟩ := ht x y hy hz; exact ⟨L,hL,hL'.le⟩) h₀ h₁
  by_contra! he
  obtain ⟨L,⟨v,w,hv,hw,hL⟩,hpos⟩ := ht 0 s hs.le hs'.le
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

end UpperTest

variable {ι : Type} [Fintype ι] {F : ι → Space d → ℝ → ℝ}

theorem joint_local_active {c : ι → ℝ} (s : ℝ) (ha : ∀ i, LocalActive m (F i))
    (hc : ∀ i, 0 ≤ c i) (hpos : ∃ i, 0 < c i) :
    LocalActive m (fun x y => joint F c s x y 0) := by
  intro x y hy hz
  choose L hL hp using fun i => ha i x y hy hz
  obtain ⟨j,hj⟩ := hpos
  simp only [joint,Pi.zero_apply,allowance_zero,sub_zero]
  refine ⟨_,Trace.sum (f:= fun i x y => c i*(F i x y - F i 0 s))
    (c:= fun i => c i*(L i-0)) (fun i => ((hL i).sub (Trace.const _)).mul _), ?_⟩
  simp only [sub_zero]
  exact sum_pos' (fun i _ => mul_nonneg (hc i) (hp i).le) ⟨j,mem_univ j,mul_pos hj (hp j)⟩

theorem joint_local_dual {r : ℝ} {c : ι → ℝ} {u : Fin k → Space d} {a b A B : Fin k → ℝ}
    (hs : 0 < s) (hs' : s < m) (ht : ∀ i, UpperTest m (F i)) (ha : ∀ i, LocalActive m (F i))
    (h₀ : ∀ x z, center u a b (lower m s) univ x + r*(0-s) + joint F c s x 0 z ≤ 0)
    (h₁ : ∀ x z, center u A B (upper m s) univ x + r*(m-s) + joint F c s x m z ≤ 0) :
    (∀ x z, center u a b (lower m s) univ x + r*(0-s) + joint F c s x 0 z = 0) ∧
    (∀ x z, center u A B (upper m s) univ x + r*(m-s) + joint F c s x m z = 0) := by
  have hm := hs.trans hs'
  have hc := joint_nonneg (h₀ 0)
  by_cases hpos : ∃ i, 0 < c i
  · let G := fun x y => harmonic u a b A B m s x y + r*(y-s) + joint F c s x y 0
    have good : UpperTest m G := ((harmonic_test u a b A B s hm).add
      ((Test.vertical (fun y => y-s) (by fun_prop)).mul r)).upper.add (joint_bound s ht hc)
    have pos : LocalActive m G := by
      intro x y hy hz
      obtain ⟨L,hh,hl⟩ := joint_local_active s ha hc hpos x y hy hz
      refine ⟨_,((harmonic_trace u a b A B m s x y).add
        ((Trace.height.sub (Trace.const s)).mul r)).add hh,?_⟩
      simpa using hl
    have h := UpperTest.strip_strict_local hs hs' good pos
      (fun x => by simpa only [G,harmonic_bottom] using h₀ x 0)
      (fun x => by simpa only [G,harmonic_top _ _ _ _ _ s hm] using h₁ x 0)
    simp [G,harmonic_start _ _ _ _ _ s hm,joint] at h
  have hz (i) := (not_lt.mp (fun h => hpos ⟨i,h⟩)).antisymm (hc i)
  have h := dual (F:=fun _ _ => 0) (r:=r) (c:=0) (u:=u) (a:=a) (b:=b) (A:=A) (B:=B)
    hs hs' (Test.const 0) (Or.inr fun _ _ => rfl)
    (fun x _ => by simpa [joint,hz] using h₀ x 0)
    (fun x _ => by simpa [joint,hz] using h₁ x 0)
  exact ⟨fun x _ => by simpa [joint,hz] using h.1 x (noSlack _),
    fun x _ => by simpa [joint,hz] using h.2 x (noSlack _)⟩

theorem dual_local_features (u : Fin k → Space d) (hs : 0 < s) (hs' : s < m)
    (ht : ∀ i, UpperTest m (F i)) (ha : ∀ i, LocalActive m (F i)) (w : JointIndex k ι → ℝ)
    (h : ∀ z, ∑ i, w i * features u F m s z i ≤ 0) :
    ∀ z, ∑ i, w i * features u F m s z i = 0 := by
  have hh (t : Bool) (x : Space d) (z : Allowance ι) := h (t,x,z)
  simp_rw [joint_expand] at hh
  let a := coeff (aux_weight w)
  have e := joint_local_dual (r:=w (.inr none)) (c:=fun i => w (.inl i)) (u:=u)
    (a:=a false false) (b:=a false true) (A:=a true false) (B:=a true true)
    hs hs' ht ha (hh false) (hh true)
  rintro ⟨t,x,z⟩
  rw [joint_expand]
  cases t
  · exact e.1 x z
  · exact e.2 x z

theorem simultaneous_local (hs : 0 < s) (hs' : s < m)
    (ht : ∀ i, UpperTest m (F i)) (ha : ∀ i, LocalActive m (F i)) :
    ∃ L : Law d, L.stopped m s ∧ (∀ v, L.moments m s v) ∧ ∀ j, L.comparison m s (F j) := by
  let e := Fintype.equivFin (Fin d ⊕ (Fin d × Fin d))
  let u j := probes d (e.symm j)
  have : Nonempty (JointPoint d ι) := ⟨false,0,0⟩
  obtain ⟨J,inst,p,z,hp,hn,h⟩ := finite_law _ (dual_local_features u hs hs' ht ha)
  let L : Law d := ⟨J,p,fun i => (z i).1, fun i => (z i).2.1,hp,hn⟩
  have hm (j) : L.moments m s (u j) :=
    fun t => ⟨h (.inr (some (t,false,j))), h (.inr (some (t,true,j)))⟩
  have hh (i) : L.moments m s (probes d i) := by simpa only [u,e.symm_apply_apply] using hm (e i)
  refine ⟨L,?_,all_moments (fun j => hh (.inl j)) (fun j k => hh (.inr (j,k))),fun j => ?_⟩
  · have h₁ := h (.inr none)
    simp only [features,statistics,mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul] at h₁
    exact sub_eq_zero.mp h₁
  · have h₀ := h (.inl j)
    simp only [features,mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul] at h₀
    exact sub_nonneg.mp ((sub_eq_zero.mp h₀).symm ▸
      sum_nonneg (s:=univ) (fun i _ => mul_nonneg (hp i) ((z i).2.2 j).property))

theorem simultaneous_local_extra {G : Space d → ℝ → ℝ}
    (hs : 0 < s) (hs' : s < m) (ht : ∀ i, UpperTest m (F i)) (ha : ∀ i, LocalActive m (F i))
    (hg : UpperTest m G) (hga : Active G ∨ ∀ x y, G x y = G 0 s) :
    ∃ L : Law d, L.stopped m s ∧ (∀ v, L.moments m s v) ∧
      (∀ j, L.comparison m s (F j)) ∧ L.comparison m s G := by
  rcases hga with hga|hga
  · let A : Option ι → Space d → ℝ → ℝ := fun i => Option.elim i G F
    obtain ⟨L,hL,hM,hF⟩ := simultaneous_local (F:=A) hs hs'
      (fun i => by cases i with | none => exact hg | some i => exact ht i)
      (fun i => by cases i with | none => exact hga.toLocal | some i => exact ha i)
    exact ⟨L,hL,hM,fun i => hF (some i),hF none⟩
  obtain ⟨L,hL,hM,hF⟩ := simultaneous_local hs hs' ht ha
  refine ⟨L,hL,hM,hF,?_⟩
  unfold Law.comparison
  simp_rw [fun i => hga (L.x i) (level m (L.top i)),← sum_mul,L.norm,one_mul]
  exact le_rfl

end Slicing.Exit
end
end

@[expose] public section

/-! # Common exit law with exponential and Poisson kernel tests -/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog

variable {d n k : ℕ} {ι α : Type} [Fintype ι] [Fintype α] {m a ε : ℝ}

theorem small_joint (U : Factor n d) (u : Fin k → Space n) (b : Fin k → ℝ)
    (v : ι → Space d) (hv : ∀ i, variance (ident d) (v i) * m^2 ≤ 1)
    (z : α → Space d) (c : α → ℝ) (hz : ∀ i, variance (ident d) (z i) = 1)
    (he : 0 < ε) (hm : 1 < m) (hm' : m ≤ 2) (ha : 0 < a) :
    ∃ L : Law d, L.stopped m 1 ∧ (∀ w, L.moments m 1 w) ∧ (∀ i, L.mgf (v i) ≤ 2) ∧
      (∀ i, L.comparison m 1 (poisson (z i) (c i) a)) ∧
      (∀ i, L.mgf ((1/2:ℝ) • z i) ≤ 2 ∧ L.mgf (-((1/2:ℝ) • z i)) ≤ 2) ∧
      logs U u b ε 0 1 ≤ ∑ i, L.p i * logs U u b ε (push U (L.x i)) (level m (L.top i)) := by
  have hp := zero_lt_one.trans hm
  let w : ι ⊕ α ⊕ α → Space d := Sum.elim v
    (Sum.elim (fun i => (1/2:ℝ) • z i) (fun i => -((1/2:ℝ) • z i)))
  have hhalf (i) : variance (ident d) ((1/2:ℝ) • z i) * m^2 ≤ 1 := by
    have hi := hz i
    rw [identity_variance] at hi
    simp only [identity_variance,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,hi]
    nlinarith only [pow_le_pow_left₀ hp.le hm' 2]
  have hw (j) : variance (ident d) (w j) * m^2 ≤ 1 := by
    rcases j with j|j|j
    · exact hv j
    · exact hhalf j
    · simpa only [w,Sum.elim_inr,identity_variance,Pi.neg_apply,neg_sq] using hhalf j
  let F : (ι ⊕ α ⊕ α) ⊕ α → Space d → ℝ → ℝ :=
    Sum.elim (fun j => expTest m (w j)) (fun i => poisson (z i) (c i) a)
  have ht (j) : UpperTest m (F j) := by
    rcases j with j|i
    · exact exp_upper m (w j)
    · exact poisson_upper (z i) (c i) ha hp
  have hf (j) : LocalActive m (F j) := by
    rcases j with j|i
    · exact (exp_active _ (hw j)).toLocal
    · exact fun x y hy _ => poisson_trace (z i) (c i) ha (hz i) x y hy
  let q j := pull U (u j)
  obtain ⟨L,hL,hM,hF,hG⟩ := simultaneous_local_extra zero_lt_one hm ht hf
    (Test.for_logs q b hp he).upper (logs_active q b he 1)
  have hmgf (j) : L.mgf (w j) ≤ 2 := by
    have hh : L.comparison m 1 (expTest m (w j)) := hF (.inl j)
    refine (hh.exponential hp).trans ?_
    have hq : 1 * (m-1) / m^2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (m-1)])
    linarith only [hq]
  refine ⟨L,hL,hM,fun i => hmgf (.inl i),fun i => hF (.inr i),
    fun i => ⟨hmgf (.inr (.inl i)),hmgf (.inr (.inr i))⟩,?_⟩
  simpa only [Law.comparison,q,pull_logs,push_zero] using hG

end Slicing.Exit
end
end

@[expose] public section

/-! Joint control of all normalized rows at exit from the strip. -/
noncomputable section
namespace Slicing.Exit
open Finset StopLog
open scoped Classical
variable {n k d : ℕ} {m τ ε : ℝ} {ι : Type} [Fintype ι]

def probe (U : Factor n d) (u : Space n) : Space d :=
  (Real.sqrt (variance U u))⁻¹ • pull U u

theorem unit_probe (U : Factor n d) (u : Space n) (h : 0 < variance U u) :
    variance (ident d) (probe U u) = 1 := by
  have hh := pull_variance U u
  rw [identity_variance] at hh
  simp only [probe,identity_variance,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,hh,
    inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem lin_probe (U : Factor n d) (u : Space n) (x : Space d) :
    lin (probe U u) x = (Real.sqrt (variance U u))⁻¹ * lin u (push U x) := by
  rw [← pairing]
  simp only [probe,lin,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

def RareRow (U : Factor n d) (u : Space n) (b ε m τ : ℝ) (L : Law d) : Prop :=
  (∑ i ∈ univ.filter (fun i =>
    scoreSq U u b ε (push U (L.x i)) (level m (L.top i)) ≤ τ^6*scoreSq U u b ε 0 1),
    L.p i) ≤ 262144*τ*(variance U u / scoreSq U u b ε 0 1)

theorem rare_zero (U : Factor n d) (u : Space n) (b : ℝ) (L : Law d)
    (he : 0 < ε) (ht : 0 < τ) (ht' : τ ≤ 1/8) (h : variance U u = 0) :
    RareRow U u b ε m τ L := by
  have hv : pull U u = 0 := by
    have hh := pull_variance U u
    rw [identity_variance,h] at hh
    ext i
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hh i (mem_univ i))
  have hp : τ^6 < 1 := pow_lt_one₀ ht.le (by linarith) (by decide)
  have hq := mul_lt_of_lt_one_left (show 0 < b^2+ε^2 by positivity) hp
  simp only [RareRow,scoreSq,← pairing,hv]
  simp [h,lin,hq.not_ge]

theorem rare_row (U : Factor n d) (u : Space n) (b : ℝ) (L : Law d)
    (he : 0 < ε) (hm : 1 < m) (ht : 0 < τ) (ht' : τ ≤ 1/8) (h : 0 < variance U u)
    (hp : L.comparison m 1 (poisson (probe U u) (b/Real.sqrt (variance U u)) (τ^2)))
    (hg : L.mgf ((1/2:ℝ) • probe U u) ≤ 2 ∧ L.mgf (-((1/2:ℝ) • probe U u)) ≤ 2) :
    RareRow U u b ε m τ L := by
  let s := Real.sqrt (scoreSq U u b ε 0 1)
  let q := Real.sqrt (variance U u)
  have hscore : scoreSq U u b ε 0 1 = b^2+(variance U u+ε^2) := by simp [scoreSq,lin]
  have hpos : 0 < scoreSq U u b ε 0 1 := by rw [hscore]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hpos
  have hq : 0 < q := Real.sqrt_pos.mpr h
  have hs2 : s^2 = scoreSq U u b ε 0 1 := Real.sq_sqrt hpos.le
  have hq2 : q^2 = variance U u := Real.sq_sqrt h.le
  have hratio : (q/s)^2 = variance U u / scoreSq U u b ε 0 1 := by rw [div_pow,hq2,hs2]
  have heq : (b/s)^2+(ε/s)^2+(q/s)^2 = 1 := by
    rw [div_pow,div_pow,div_pow,← add_div,← add_div,div_eq_iff (by positivity),
      hs2,hq2,hscore]
    ring
  have hc : b / Real.sqrt (variance U u) = (b/s)/(q/s) := by
    change b/q = _
    field_simp
  rw [hc] at hp
  have hh := rare hm ht ht' (sq_nonneg _) (div_pos hq hs) heq hp hg.1 hg.2
  rw [hratio] at hh
  apply le_trans _ hh
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => L.nn i)
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have hbound := (mem_filter.mp hi).2
  unfold low
  rw [lin_probe,show Real.sqrt (variance U u) = q by rfl,
    show b/s+q/s*(q⁻¹*lin u (push U (L.x i))) = (b+lin u (push U (L.x i)))/s by
      field_simp, div_pow, div_pow, div_pow,← mul_div_assoc,← add_div,← add_div,
    div_le_iff₀ (by positivity),hq2,hs2]
  unfold scoreSq at *
  linarith only [hbound]

theorem small_rows (U : Factor n d) (u : Fin k → Space n) (b : Fin k → ℝ)
    (v : ι → Space d) (hv : ∀ i, variance (ident d) (v i) * m^2 ≤ 1)
    (he : 0 < ε) (hm : 1 < m) (hm' : m ≤ 2) (ht : 0 < τ) (ht' : τ ≤ 1/8) :
    ∃ L : Law d, L.stopped m 1 ∧ (∀ w, L.moments m 1 w) ∧ (∀ i, L.mgf (v i) ≤ 2) ∧
      (∀ j, RareRow U (u j) (b j) ε m τ L) ∧
      logs U u b ε 0 1 ≤ ∑ i, L.p i * logs U u b ε (push U (L.x i)) (level m (L.top i)) := by
  let A := {j : Fin k // 0 < variance U (u j)}
  let z (j : A) := probe U (u j.val)
  let c (j : A) := b j.val / Real.sqrt (variance U (u j.val))
  obtain ⟨L,hL,hM,hv',hp,hg,hlog⟩ := small_joint (a:=τ^2) U u b v hv z c
    (fun j => unit_probe U _ j.property) he hm hm' (by positivity)
  refine ⟨L,hL,hM,hv',fun j => ?_,hlog⟩
  rcases (variance_nn U (u j)).eq_or_lt with h|h
  · exact rare_zero U _ _ L he ht ht' h.symm
  · exact rare_row U _ _ L he hm ht ht' h (hp ⟨j,h⟩) (hg ⟨j,h⟩)

end Slicing.Exit
end
end

@[expose] public section

/-! # Centered clipping under the finite stopping law -/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog

def clamp (R x : ℝ) := max (-R) (min R x)

theorem clamp_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clamp R x| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hR) (min_le_left _ _)⟩

theorem clamp_exp {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    (clamp R x - x)^2 ≤ 4*Real.exp (-R) * (Real.exp x + Real.exp (-x)) := by
  have e (u : ℝ) (hu : R ≤ u) : (u-R)^2 ≤ 4*Real.exp (-R) * Real.exp u := by
    rw [mul_assoc,← Real.exp_add,show -R+u = (u-R)/2 + (u-R)/2 by ring,Real.exp_add]
    have h := Real.add_one_le_exp ((u-R)/2)
    have h' : 0 ≤ (u-R)/2 := by linarith
    nlinarith only [pow_le_pow_left₀ h' (show (u-R)/2 ≤ Real.exp ((u-R)/2) by linarith) 2]
  rcases le_total x (-R) with hx|hx
  · rw [clamp,max_eq_left ((min_le_right R x).trans hx),show -R-x = -x-R by ring]
    exact (e (-x) (by linarith)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.exp_pos x).le) (by positivity))
  rcases le_total x R with hy|hy
  · rw [clamp,min_eq_right hy,max_eq_right hx,sub_self]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity
  rw [clamp,min_eq_left hy,max_eq_right (neg_le_self hR),sub_sq_comm]
  exact (e x hy).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity))

variable {d : ℕ}
namespace Law
variable (L : Law d)

theorem clip_second {R : ℝ} (hR : 0 ≤ R) (v : Space d) :
    ∑ i, L.p i * (clamp R (lin v (L.x i)) - lin v (L.x i))^2 ≤
      4 * Real.exp (-R) * (L.mgf v + L.mgf (-v)) := by
  have hn (x : Space d) : lin (-v) x = -lin v x := by simp [lin,sum_neg_distrib]
  simp only [mgf,hn,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_add,mul_left_comm (4 * Real.exp (-R))]
  exact mul_le_mul_of_nonneg_left (clamp_exp hR _) (L.nn i)

/-- Recentering preserves zero mean at the price of doubling the clipping radius.
The second moment of the error can only decrease. -/
theorem centered {R : ℝ} (hR : 0 ≤ R) (v : Space d)
    (hm : ∑ i, L.p i * lin v (L.x i) = 0) :
    ∃ y : L.J → ℝ, (∀ i, |y i| ≤ 2*R) ∧ (∑ i, L.p i*y i) = 0 ∧
      ∑ i, L.p i * (y i - lin v (L.x i))^2 ≤
        4 * Real.exp (-R) * (L.mgf v + L.mgf (-v)) := by
  let x i := lin v (L.x i)
  let z i := clamp R (x i)
  let a := ∑ i, L.p i * z i
  have ha : |a| ≤ R := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, L.p i * R := sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (L.nn i)]
        exact mul_le_mul_of_nonneg_left (clamp_abs hR _) (L.nn i)
      _ = R := by rw [← sum_mul,L.norm,one_mul]
  refine ⟨fun i => z i - a, fun i => ?_, ?_, ?_⟩
  · linarith only [abs_sub (z i) a,ha,clamp_abs hR (x i),show z i = clamp R (x i) from rfl]
  · simp only [mul_sub,sum_sub_distrib,← sum_mul,L.norm,one_mul,a,sub_self]
  refine le_trans ?_ (L.clip_second hR v)
  have e (i) : L.p i * (z i - a - x i)^2 =
      L.p i * (z i - x i)^2 - 2*a*(L.p i*z i) + 2*a*(L.p i*x i) + L.p i*a^2 := by ring
  change ∑ i, L.p i * (z i - a - x i)^2 ≤ ∑ i, L.p i * (z i - x i)^2
  change ∑ i, L.p i * x i = 0 at hm
  simp only [e,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,L.norm,hm]
  have ha' : ∑ i, L.p i * z i = a := rfl
  rw [ha']
  linarith only [sq_nonneg a]

end Law
end Slicing.Exit
end
end

@[expose] public section

/-! # A centered vector with bounded coordinates on the same exit law

Normalize each nonzero row by its Euclidean length times the strip height.
Both signs of every normalized row occur among the exponential probes.
Centering reduces the second moment both for the clipped variables and
for their errors, since the original variables are centered. -/
noncomputable section
namespace Slicing.Exit
open Finset Slicing.StopLog
variable {n k : ℕ}

private theorem clamp_small {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    (clamp R x)^2 ≤ x^2 := by
  apply sq_le_sq.mpr
  by_cases hx : |x| ≤ R
  · obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
    simp [clamp,min_eq_right hx₂,max_eq_right hx₁]
  exact (clamp_abs hR x).trans (le_of_not_ge hx)

namespace Law
variable (L : Law n)

private theorem recenter (f : L.J → ℝ) (a : ℝ) (ha : ∑ i, L.p i * f i = a) :
    ∑ i, L.p i * (f i - a)^2 ≤ ∑ i, L.p i * (f i)^2 := by
  have e (i) : L.p i * (f i - a)^2 =
      L.p i * (f i)^2 - 2*a*(L.p i*f i) + L.p i*a^2 := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,L.norm,ha]
  linarith only [sq_nonneg a]

private theorem clip_contract {R : ℝ} (hR : 0 ≤ R) (v : Space n)
    (hm : ∑ i, L.p i * lin v (L.x i) = 0)
    (hp : L.mgf v ≤ 2) (hn : L.mgf (-v) ≤ 2) :
    ∃ y : L.J → ℝ, (∀ i, |y i| ≤ 2*R) ∧ (∑ i, L.p i*y i) = 0 ∧
      (∑ i, L.p i * (y i - lin v (L.x i))^2 ≤ 16 * Real.exp (-R)) ∧
      ∑ i, L.p i * (y i)^2 ≤ ∑ i, L.p i * (lin v (L.x i))^2 := by
  let x i := lin v (L.x i)
  let z i := clamp R (x i)
  let a := ∑ i, L.p i * z i
  have ha : |a| ≤ R := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, L.p i * R := sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (L.nn i)]
        exact mul_le_mul_of_nonneg_left (clamp_abs hR _) (L.nn i)
      _ = R := by rw [← sum_mul,L.norm,one_mul]
  refine ⟨fun i => z i - a, fun i => ?_, ?_, ?_, ?_⟩
  · linarith only [abs_sub (z i) a,ha,clamp_abs hR (x i),show z i = clamp R (x i) from rfl]
  · simp only [mul_sub,sum_sub_distrib,← sum_mul,L.norm,one_mul,a,sub_self]
  · simp_rw [sub_right_comm (z _) a]
    have h : ∑ i, L.p i * (z i - lin v (L.x i)) = a := by
      simp only [mul_sub,sum_sub_distrib,hm,sub_zero,a]
    refine (L.recenter _ a h).trans ((L.clip_second hR v).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hp (Real.exp_pos (-R)).le,
      mul_le_mul_of_nonneg_left hn (Real.exp_pos (-R)).le]
  · exact (L.recenter z a rfl).trans
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (clamp_small hR _) (L.nn i))

end Law

private def normProbe (m : ℝ) (U : Factor n n) (j : Fin n) : Space n :=
  fun t => U j t / (m * Real.sqrt (power U j))

private theorem probe_size {m : ℝ} (hm : 0 < m) (U : Factor n n) (j : Fin n) :
    variance (ident n) (normProbe m U j) * m^2 ≤ 1 := by
  have hd : 0 ≤ power U j := sum_nonneg fun t _ => sq_nonneg _
  rw [identity_variance]
  simp only [normProbe,div_pow,← sum_div,mul_pow,Real.sq_sqrt hd]
  change power U j / (m^2 * power U j) * m^2 ≤ 1
  rcases hd.eq_or_lt with hz|hz
  · simp [← hz]
  · field_simp
    exact le_rfl

private theorem probe_value {m : ℝ} (hm : 0 < m) (U : Factor n n)
    (j : Fin n) (x : Space n) :
    push U x j = (m * Real.sqrt (power U j)) * lin (normProbe m U j) x := by
  have hd : 0 ≤ power U j := sum_nonneg fun t _ => sq_nonneg _
  rcases hd.eq_or_lt with hz|hz
  · have hu (t : Fin n) : U j t = 0 := by
      have h : (U j t)^2 ≤ power U j := single_le_sum (f := fun t => (U j t)^2)
        (fun _ _ => sq_nonneg _) (mem_univ t)
      exact sq_eq_zero_iff.mp ((h.trans hz.ge).antisymm (sq_nonneg _))
    simp [push,lin,hu,← hz]
  · have hs := Real.sqrt_pos.mpr hz
    simp only [push,lin,normProbe,mul_sum]
    apply sum_congr rfl
    intro t _
    field_simp

private theorem rescale_sq (L : Law n) (c : ℝ) (f : L.J → ℝ) :
    ∑ i, L.p i * (c * f i)^2 = c^2 * ∑ i, L.p i * (f i)^2 := by
  simp only [mul_pow,mul_sum,mul_left_comm (L.p _) (c^2)]

theorem clipped_joint (U : Factor n n) (u : Fin k → Space n) (b : Fin k → ℝ)
    {ε m R : ℝ} (_he : 0 < ε) (hm : 1 < m) (hR : 0 < R)
    (Q : Law n → Prop)
    (hQ : ∀ (v : Bool × Fin n → Space n), (∀ i, variance (ident n) (v i) * m^2 ≤ 1) →
      ∃ L : Law n, L.stopped m 1 ∧ (∀ w, L.moments m 1 w) ∧ (∀ i, L.mgf (v i) ≤ 2) ∧
        Q L ∧ logs U u b ε 0 1 ≤ ∑ i, L.p i * logs U u b ε (push U (L.x i)) (level m (L.top i))) :
    ∃ (L : Law n) (Y : L.J → Space n), Q L ∧ L.prob true = 1/m ∧
      (∀ v, (∑ i, L.p i * lin v (push U (L.x i))) = 0 ∧
        (∑ i, L.p i * (lin v (push U (L.x i)))^2) = (m-1)*variance U v) ∧
      logs U u b ε 0 1 ≤ ∑ i, L.p i * logs U u b ε (push U (L.x i)) (level m (L.top i)) ∧
      (∀ i j, |Y i j| ≤ 2*R*m*Real.sqrt (power U j)) ∧
      (∀ j, ∑ i, L.p i * Y i j = 0) ∧
      (∀ j, ∑ i, L.p i * (Y i j - push U (L.x i) j)^2 ≤
        16 * Real.exp (-R) * m^2 * power U j) ∧
      (∑ i, L.p i * RealMove.sqLen (Y i)) ≤ (m-1)*total U := by
  have hm' := zero_lt_one.trans hm
  let v := normProbe m U
  let probes (q : Bool × Fin n) : Space n := if q.1 then v q.2 else -v q.2
  have probe (q) : variance (ident n) (probes q) * m^2 ≤ 1 := by
    obtain ⟨s,j⟩ := q
    cases s <;> simpa [probes,identity_variance,v] using probe_size hm' U j
  obtain ⟨L,hL,hM,hE',hprop,hF⟩ := hQ probes probe
  have hv (j : Fin n) := L.clip_contract hR.le (v j) (hM (v j)).mean_all
    (hE' (true,j)) (hE' (false,j))
  choose y hbound hmean herr hcontract using hv
  let c (j : Fin n) := m * Real.sqrt (power U j)
  let Y (i : L.J) (j : Fin n) := c j * y j i
  refine ⟨L,Y,hprop,hL.top_prob hm',fun w => ?_,?_,fun i j => ?_,fun j => ?_,fun j => ?_,?_⟩
  · simpa only [pairing,one_mul,pull_variance] using
      And.intro (hM (pull U w)).mean_all ((hM (pull U w)).second_all hL hm')
  · exact hF
  · rw [show Y i j = c j * y j i from rfl,abs_mul,
      abs_of_nonneg (show 0 ≤ c j by unfold c; positivity)]
    exact (mul_le_mul_of_nonneg_left (hbound j i) (by unfold c; positivity :
      0 ≤ c j)).trans_eq (by unfold c; ring)
  · simp only [Y,mul_left_comm (L.p _) (c j),← mul_sum,hmean,mul_zero]
  · have hd : 0 ≤ power U j := sum_nonneg fun t _ => sq_nonneg _
    have hv' (i : L.J) : Y i j - push U (L.x i) j =
        c j * (y j i - lin (v j) (L.x i)) := by
      rw [mul_sub,probe_value hm']
    simp_rw [hv']
    rw [rescale_sq]
    apply (mul_le_mul_of_nonneg_left (herr j) (sq_nonneg (c j))).trans_eq
    rw [show (c j)^2 = m^2 * power U j by unfold c; rw [mul_pow,Real.sq_sqrt hd]]
    ring
  · simp only [RealMove.sqLen,total,mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    have hZ : ∑ i, L.p i * (push U (L.x i) j)^2 = (m-1)*power U j := by
      simpa only [one_mul,identity_variance,power,push] using
        (hM (U j)).second_all hL hm'
    rw [← hZ]
    simp_rw [Y,probe_value hm']
    rw [rescale_sq,rescale_sq]
    exact mul_le_mul_of_nonneg_left (hcontract j) (sq_nonneg _)

theorem clipped_one (U : Factor n n) (u : Fin k → Space n) (b : Fin k → ℝ)
    {ε m R : ℝ} (he : 0 < ε) (hm : 1 < m) (hR : 0 < R) :
    ∃ (L : Law n) (Y : L.J → Space n), L.prob true = 1/m ∧
      (∀ v, (∑ i, L.p i * lin v (push U (L.x i))) = 0 ∧
        (∑ i, L.p i * (lin v (push U (L.x i)))^2) = (m-1)*variance U v) ∧
      logs U u b ε 0 1 ≤ ∑ i, L.p i * logs U u b ε (push U (L.x i)) (level m (L.top i)) ∧
      (∀ i j, |Y i j| ≤ 2*R*m*Real.sqrt (power U j)) ∧
      (∀ j, ∑ i, L.p i * Y i j = 0) ∧
      (∀ j, ∑ i, L.p i * (Y i j - push U (L.x i) j)^2 ≤
        16 * Real.exp (-R) * m^2 * power U j) ∧
      (∑ i, L.p i * RealMove.sqLen (Y i)) ≤ (m-1)*total U := by
  have hm' := zero_lt_one.trans hm
  have h := clipped_joint U u b he hm hR (fun _ => True) (by
    intro probes probe
    obtain ⟨L,hL,hM,hE,hF⟩ :=
      with_exponentials U u b probes probe he (le_refl 0) zero_lt_one hm
    refine ⟨L,hL,hM,fun q => ?_,trivial,by simpa only [zero_add] using hF⟩
    refine (hE q).trans ?_
    have hlo : 1 * (m-1) / m^2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (m-1)])
    linarith only [hlo])
  simpa only [true_and] using h

theorem clipped_rows (U : Factor n n) (u : Fin k → Space n) (b : Fin k → ℝ)
    {ε m R : ℝ} (he : 0 < ε) (hm : 1 < m) (hR : 0 < R)
    {τ : ℝ} (hm' : m ≤ 2) (ht : 0 < τ) (ht' : τ ≤ 1/8) :
    ∃ (L : Law n) (Y : L.J → Space n), (∀ j, RareRow U (u j) (b j) ε m τ L) ∧
      L.prob true = 1/m ∧
      (∀ v, (∑ i, L.p i * lin v (push U (L.x i))) = 0 ∧
        (∑ i, L.p i * (lin v (push U (L.x i)))^2) = (m-1)*variance U v) ∧
      logs U u b ε 0 1 ≤ ∑ i, L.p i * logs U u b ε (push U (L.x i)) (level m (L.top i)) ∧
      (∀ i j, |Y i j| ≤ 2*R*m*Real.sqrt (power U j)) ∧
      (∀ j, ∑ i, L.p i * Y i j = 0) ∧
      (∀ j, ∑ i, L.p i * (Y i j - push U (L.x i) j)^2 ≤
        16 * Real.exp (-R) * m^2 * power U j) ∧
      (∑ i, L.p i * RealMove.sqLen (Y i)) ≤ (m-1)*total U := by
  exact clipped_joint U u b he hm hR (fun L => ∀ j, RareRow U (u j) (b j) ε m τ L)
    (fun v hv => small_rows U u b v hv he hm hm' ht ht')

end Slicing.Exit
end
end

@[expose] public section

/-! The expectation at the two exits, preserving the upper gap. -/
noncomputable section
namespace Slicing.Exit
open Finset StopLog
open Slicing.RealMove (Optimum sqLen sqLen_nonneg oriented)
variable {n k r : ℕ} {d : Slicing.Allowance n k} {P : Space n → ℝ}
  {L : Law r} {m : ℝ}

theorem centered_sum (D : Space n) (Y : L.J → Space n)
    (h : ∀ j, ∑ i, L.p i * Y i j = 0) :
    (∑ i, L.p i * sqLen (D+Y i)) =
      sqLen D + ∑ i, L.p i * sqLen (Y i) := by
  have e (i : L.J) (j : Fin n) :
      L.p i * ((D+Y i) j)^2 = L.p i*(D j)^2 + 2*D j*(L.p i*Y i j) +
        L.p i*(Y i j)^2 := by rw [Pi.add_apply]; ring
  simp only [sqLen,mul_sum,e]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun i j => L.p i * (Y i j)^2),
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,h,L.norm]
  ring

theorem centered_slope (t : LogTest n k) (X D : Space n) (Y : L.J → Space n)
    (h : ∀ j, ∑ i, L.p i * Y i j = 0) :
    (∑ i, L.p i * oriented t X (D+Y i)) = oriented t X D := by
  unfold oriented
  simp only [mul_sum, Pi.add_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_add,mul_left_comm (L.p _),sum_add_distrib,← mul_sum,← sum_mul,h,L.norm]
  ring

theorem weight_nonneg (L : Law r) (t : Bool) (i) : 0 ≤ L.weight t i := by
  unfold Law.weight
  split
  · exact L.nn i
  · exact le_rfl

def gapSum (d : Slicing.Allowance n k) (L : Law r) (X : Space n)
    (Y : L.J → Space n) (U : L.J → Factor n n) (m : ℝ) :=
  ∑ i, L.weight true i * d.gap (X + Y i) (scaled m (U i))

theorem gapSum_nn (d : Slicing.Allowance n k) (X : Space n)
    (Y : L.J → Space n) (U : L.J → Factor n n)
    (hD : ∀ i j, |(X + Y i) j| ≤ d.test.rad)
    (hU : ∀ i j, m^2*power (U i) j ≤ d.test.cap) :
    0 ≤ gapSum d L X Y U m := by
  refine sum_nonneg fun i _ => mul_nonneg (weight_nonneg _ _ _) (d.gap_nonneg ?_)
  intro j
  refine ⟨hD i j,?_⟩
  change power (scaled m (U i)) j ≤ _
  rw [scaled_power]
  exact hU i j

theorem both (w : Optimum d P) (U : Factor n n) (v : Space n) (m : ℝ)
    (ha : 0 ≤ d.test.ap) (h : ∀ j, |(w.D+v) j| ≤ d.test.rad) (i : L.J) :
    L.p i * gain d.test U w.D v (level m (L.top i)) ≤
      L.p i * (oriented d.test w.D v + ((3/2+1/38)*d.test.ap)*sqLen v - P w.D) +
      L.weight false i * P (w.D+v) +
      L.weight true i * (w.delta - d.test.ap*sqLen w.D/40 +
        (d.test.p*m^2)*total U - d.gap (w.D+v) (scaled m U)) := by
  cases ht : L.top i
  · simp only [Law.weight,ht,level,Bool.true_eq_false,Bool.false_eq_true,ite_false,ite_true,zero_mul,add_zero]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (L.nn i)
    linarith only [bottom w U v h,mul_nonneg ha (sqLen_nonneg v)]
  · simp only [Law.weight,ht,level,Bool.false_eq_true,ite_false,ite_true,zero_mul,add_zero]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (L.nn i)
    linarith only [top w U v m ha]

set_option maxHeartbeats 600000 in
theorem average (w : Optimum d P) (U : L.J → Factor n n) (D : Space n)
    (Y : L.J → Space n) (ha : 0 ≤ d.test.ap) (ht : L.prob true = 1/m)
    (h : ∀ i j, |(w.D + (D + Y i)) j| ≤ d.test.rad)
    (hc : ∀ j, ∑ i, L.p i * Y i j = 0) :
    (∑ i, L.p i * gain d.test (U i) w.D (D + Y i) (level m (L.top i))) +
      gapSum d L w.D (fun i => D + Y i) U m ≤
      oriented d.test w.D D +
      (3/2+1/38)*d.test.ap*(sqLen D + ∑ i, L.p i * sqLen (Y i)) +
      (w.delta - d.test.ap*sqLen w.D/40) / m +
      (d.test.p*m^2)*(∑ i, L.weight true i * total (U i)) +
      (∑ i, L.weight false i * P (w.D + (D + Y i))) - P w.D := by
  have hs := sum_le_sum (s:=univ) (fun i _ => both w (U i) (D+Y i) m ha (h i) (L:=L) i)
  rw [sum_add_distrib,sum_add_distrib] at hs
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    mul_left_comm (L.p _) ((3/2+1/38)*d.test.ap),
    mul_left_comm (L.weight true _) (d.test.p*m^2),
    ← mul_sum,← sum_mul, L.norm, one_mul] at hs
  have ht' : ∑ i, L.weight true i = 1/m := ht
  rw [centered_slope d.test w.D D Y hc,centered_sum D Y hc,ht'] at hs
  unfold gapSum
  rw [div_eq_mul_one_div (w.delta - _)]
  linarith only [hs]

end Slicing.Exit
end
end

@[expose] public section

/-! The upper gap, cancellation of the linear terms and the trace
coefficient in the no-jump case of (27). -/
noncomputable section
namespace Slicing.Exit
open Finset StopLog
open Slicing.RealMove (Optimum sqLen sqLen_nonneg oriented radial)
variable {n k : ℕ} {d : Slicing.Allowance n k} {P : Space n → ℝ}
  {L : Law n} {m R B : ℝ}

theorem shift_logs (t : LogTest n k) (U : Factor n n)
    (X D z : Space n) (y : ℝ) :
    logs U t.normal (StopLog.center t (X+D)) t.eps z y =
      logs U t.normal (StopLog.center t X) t.eps (D+z) y := by
  simp only [logs,row,scoreSq,StopLog.center,lin,Pi.add_apply,mul_add,
    sum_add_distrib,add_assoc]

theorem trace_coefficient {p a : ℝ} (ha : 0 ≤ a)
    (hm : 1 < m) (U : Factor n n) :
    (3/2+1/38)*a*((m-1)*total U) + (p*m^2)*(1/m*total U) + 2*a*total U ≤
      (p+2*a)*m*total U := by
  have hm' := zero_lt_one.trans hm
  have he : (p*m^2)*(1/m*total U) = p*m*total U := by field_simp
  rw [he]
  have h := total_nn U
  linarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hm.le)) h]

def loss (t : LogTest n k) (U : Factor n n) (X : Space n)
    (L : Law n) (Y : L.J → Space n) (m : ℝ) :=
  (∑ i, L.p i * logs U t.normal (StopLog.center t X) t.eps
    (push U (L.x i)) (level m (L.top i))) -
  ∑ i, L.p i * logs U t.normal (StopLog.center t X) t.eps
    (Y i) (level m (L.top i))

theorem lower_gain (t : LogTest n k) (U : Factor n n) (X D : Space n)
    (L : Law n) (Y : L.J → Space n) (m : ℝ)
    (h : logs U t.normal (StopLog.center t (X+D)) t.eps 0 1 ≤
      ∑ i, L.p i * logs U t.normal (StopLog.center t (X+D)) t.eps
        (push U (L.x i)) (level m (L.top i))) :
    gain t U X D 1 - loss t U (X+D) L Y m ≤
      ∑ i, L.p i * gain t U X (D+Y i) (level m (L.top i)) := by
  unfold gain loss
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul,L.norm,one_mul]
  simp_rw [shift_logs,add_zero] at h ⊢
  linarith only [h]

theorem lower_penalty (w : Optimum d P) (D : Space n) (Y : L.J → Space n)
    (h : ∀ i, P (w.D + (D + Y i)) ≤ P w.D) (hn : 0 ≤ P w.D) :
    (∑ i, L.weight false i * P (w.D + (D + Y i))) ≤ P w.D := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i)
    (weight_nonneg L false i)).trans ?_
  rw [← sum_mul]
  refine mul_le_of_le_one_left hn ?_
  exact le_trans (le_add_of_nonneg_right
    (sum_nonneg (s:=univ) (fun i _ => weight_nonneg L true i))) L.prob_sum.le

set_option maxHeartbeats 700000 in
theorem compare_fixed (w : Optimum d P) (U : Factor n n) (D : Space n)
    (Y : L.J → Space n) (ha : 0 ≤ d.test.ap) (hm : 1 < m)
    (ht : L.prob true = 1/m)
    (h : ∀ i j, |(w.D + (D + Y i)) j| ≤ d.test.rad)
    (hc : ∀ j, ∑ i, L.p i * Y i j = 0)
    (hs : (∑ i, L.p i * sqLen (Y i)) ≤ (m-1)*total U)
    (hP : ∀ i, P (w.D + (D + Y i)) ≤ P w.D) (hn : 0 ≤ P w.D)
    (hl : logs U d.test.normal (StopLog.center d.test (w.D+D)) d.test.eps 0 1 ≤
      ∑ i, L.p i * logs U d.test.normal (StopLog.center d.test (w.D+D)) d.test.eps
        (push U (L.x i)) (level m (L.top i))) :
    gain d.test U w.D D 1 + gapSum d L w.D (fun i => D+Y i) (fun _ => U) m +
      2*d.test.ap*total U ≤
      oriented d.test w.D D + (8/5)*d.test.ap*sqLen D +
      (d.test.p + 2*d.test.ap)*m*total U +
      (w.delta - d.test.ap*sqLen w.D/40)/m + loss d.test U (w.D+D) L Y m := by
  have q := average w (fun _ => U) D Y ha ht h hc
  have ht' : ∑ i, L.weight true i = 1/m := ht
  rw [← sum_mul,ht'] at q
  have h₀ := lower_gain d.test U w.D D L Y m hl
  have h₁ := trace_coefficient (p:=d.test.p) ha hm U
  have h₂ := lower_penalty w D Y hP hn
  linarith only [q,h₀,h₁,h₂,mul_le_mul_of_nonneg_left hs ha,
    mul_nonneg ha (sqLen_nonneg D)]

end Slicing.Exit
end
end
