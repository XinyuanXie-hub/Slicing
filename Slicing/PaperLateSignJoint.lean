module

public import Slicing.PaperCorrectionMapLists
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-! # Section 4, pp. 7–8. The constraints on the lift and on the signing error

The scalar forms use the dual norm for the joint Euclidean space.
The number of forms may grow as exp(CL). The number of seminorms
contributes only to their common threshold. -/
noncomputable section
namespace Slicing.Paper.Lift
open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Pointwise Topology
variable {d m h r : ℕ} {C L : ℝ}

def unpack (d m : ℕ) : X (d*m) ≃L[ℝ] Blocks d m :=
  ((WithLp.linearEquiv 2 ℝ (Fin (d*m) → ℝ)).trans (assemble d m)).toContinuousLinearEquiv

theorem unpack_preserving (d m : ℕ) :
    MeasurePreserving (unpack d m) (stdGaussian (X (d*m))) (law d m) := by
  refine ⟨(unpack d m).continuous.measurable,?_⟩
  rw [← map_pi_eq_stdGaussian, Measure.map_map (unpack d m).continuous.measurable (by fun_prop)]
  exact (assemble_preserving d m).map_eq

theorem unpack_norm (x : Blocks d m) :
    ‖(unpack d m).symm x‖^2 = ∑ i, ‖x i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  exact assemble_norm x

theorem unpack_energy (x : X (d*m)) : (∑ i, ‖unpack d m x i‖^2) = ‖x‖^2 := by
  rw [← unpack_norm,ContinuousLinearEquiv.symm_apply_apply]

def euclidNorm (f : StrongDual ℝ (Blocks d m)) :=
  ‖f.comp (unpack d m).toContinuousLinearMap‖

theorem euclidNorm_nn (f : StrongDual ℝ (Blocks d m)) : 0 ≤ euclidNorm f := norm_nonneg _

theorem eval_le (f : StrongDual ℝ (Blocks d m)) (x : Blocks d m) :
    |f x| ≤ euclidNorm f * ‖(unpack d m).symm x‖ := by
  have h := (f.comp (unpack d m).toContinuousLinearMap).le_opNorm ((unpack d m).symm x)
  simpa only [euclidNorm,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,Real.norm_eq_abs] using h

def Dominated (H : Seminorm ℝ (Blocks d m)) :=
  ∀ x : Blocks d m, H x ≤ Real.sqrt (∑ i, ‖x i‖^2)

theorem Dominated.bound {H : Seminorm ℝ (Blocks d m)} (hH : Dominated H)
    (x : Blocks d m) : H x ≤ ‖(unpack d m).symm x‖ := by
  simpa only [← unpack_norm,Real.sqrt_sq (norm_nonneg _)] using hH x

theorem Dominated.continuous {H : Seminorm ℝ (Blocks d m)} (hH : Dominated H) :
    Continuous H := by
  apply Seminorm.continuous (r := 1)
  have ho : IsOpen {x | ‖(unpack d m).symm x‖ < 1} :=
    isOpen_lt (unpack d m).symm.continuous.norm continuous_const
  refine Filter.mem_of_superset (ho.mem_nhds (show (0 : Blocks d m) ∈ _ by simp)) ?_
  exact fun x hx => H.mem_ball_zero.mpr ((hH.bound x).trans_lt hx)

def Contractive (P : Blocks d m →L[ℝ] Blocks d m) :=
  ∀ x : Blocks d m, (∑ i, ‖P x i‖^2) ≤ ∑ i, ‖x i‖^2

variable {P : Blocks d m →L[ℝ] Blocks d m}

theorem Contractive.norm_le (hP : Contractive P) (x : X (d*m)) :
    ‖(unpack d m).symm (P (unpack d m x))‖ ≤ ‖x‖ := by
  have h := hP (unpack d m x)
  rw [unpack_energy,← unpack_norm] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

theorem Contractive.dual_le (hP : Contractive P) (f : StrongDual ℝ (Blocks d m)) :
    euclidNorm (f.comp P) ≤ euclidNorm f := by
  refine ContinuousLinearMap.opNorm_le_bound _ (euclidNorm_nn f) ?_
  intro x
  rw [Real.norm_eq_abs]
  exact (eval_le f (P (unpack d m x))).trans
    (mul_le_mul_of_nonneg_left (hP.norm_le x) (euclidNorm_nn f))

private theorem scalar_upper (f : StrongDual ℝ (X m)) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (X m)).real {x | t*‖f‖ < f x} ≤ Real.exp (-t^2/2) := by
  by_cases hf : f = 0
  · subst f
    simp [Real.exp_nonneg]
  have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  refine (measureReal_mono (fun x h => (show t*‖f‖ < f x from h).le : {x | t*‖f‖ < f x} ⊆
    {x | t*‖f‖ ≤ f x})).trans ((linear_tail f _ (div_nonneg ht hn.le)).trans_eq ?_)
  congr 1
  field_simp
  ring

theorem scalar_tail (f : StrongDual ℝ (X m)) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (X m)).real {x | t*‖f‖ < |f x|} ≤ 2*Real.exp (-t^2/2) := by
  have h : {x | t*‖f‖ < |f x|} ⊆ {x | t*‖f‖ < f x} ∪ {x | t*‖-f‖ < (-f) x} := by
    intro x hx
    simpa [lt_abs] using hx
  rw [two_mul]
  exact (measureReal_mono h).trans ((measureReal_union_le _ _).trans
    (add_le_add (scalar_upper f ht) (scalar_upper (-f) ht)))

theorem Contractive.tail (hP : Contractive P) (f : StrongDual ℝ (Blocks d m))
    {t : ℝ} (ht : 0 ≤ t) :
    (law d m).real {x | t*euclidNorm f < |f (P x)|} ≤ 2*Real.exp (-t^2/2) := by
  have hm : MeasurableSet {x | t*euclidNorm f < |f (P x)|} :=
    (isOpen_lt continuous_const (f.continuous.comp P.continuous).abs).measurableSet
  rw [← (unpack_preserving d m).measureReal_preimage hm.nullMeasurableSet]
  refine (measureReal_mono ?_).trans
    (scalar_tail ((f.comp P).comp (unpack d m).toContinuousLinearMap) ht)
  intro x hx
  exact (mul_le_mul_of_nonneg_left (hP.dual_le f) ht).trans_lt hx

theorem Contractive.integrable (hP : Contractive P)
    {H : Seminorm ℝ (Blocks d m)} (hH : Dominated H) :
    Integrable (fun x => H (P x)) (law d m) := by
  have hc := hH.continuous.comp P.continuous
  apply ((unpack_preserving d m).integrable_comp hc.aestronglyMeasurable).mp
  refine (IsGaussian.integrable_fun_id (μ := stdGaussian (X (d*m)))).mono
    (hc.comp (unpack d m).continuous).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change ‖H (P (unpack d m x))‖ ≤ ‖x‖
  rw [Real.norm_of_nonneg (apply_nonneg H _)]
  exact (hH.bound _).trans (hP.norm_le x)

theorem Contractive.markov (hP : Contractive P)
    {H : Seminorm ℝ (Blocks d m)} (hH : Dominated H)
    (hm : (∫ x, H (P x) ∂law d m) ≤ 1) {t : ℝ} (ht : 0 < t) :
    (law d m).real {x | t < H (P x)} ≤ 1/t := by
  refine (measureReal_mono (fun x h => (show t < H (P x) from h).le :
    {x | t < H (P x)} ⊆ {x | t ≤ H (P x)})).trans ?_
  rw [le_div_iff₀ ht,mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => apply_nonneg H (P x))
    (hP.integrable hH) _).trans hm

def semiBound (h : ℕ) := 2000*((h:ℝ)+1)
def formBound (C L : ℝ) := Real.sqrt (2*(C+16))*Real.sqrt L

theorem semiBound_one (h : ℕ) : 1 ≤ semiBound h := by
  unfold semiBound
  linarith only [Nat.cast_nonneg (α := ℝ) h]

theorem formBound_one (hC : 0 ≤ C) (hL : 1 ≤ L) : 1 ≤ formBound C L :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith only [hC]))
    (Real.one_le_sqrt.mpr hL)

variable (H : Fin h → Seminorm ℝ (Blocks d m)) (f : Fin r → StrongDual ℝ (Blocks d m))

def constraints (C L : ℝ) : Set (Blocks d m) :=
  (⋂ j, {x | H j x ≤ semiBound h}) ∩
    (⋂ j, {x | |f j x| ≤ formBound C L * euclidNorm (f j)})

theorem mem_constraints {x : Blocks d m} :
    x ∈ constraints H f C L ↔
      (∀ j, H j x ≤ semiBound h) ∧ (∀ j, |f j x| ≤ formBound C L * euclidNorm (f j)) := by
  simp only [constraints,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]

theorem constraints_body (hC : 0 ≤ C) (hL : 1 ≤ L) (hd : ∀ j, Dominated (H j)) :
    Body (constraints H f C L) := by
  apply Body.inter
  · apply Body.iInter
    intro j
    refine ⟨isClosed_le (hd j).continuous continuous_const,?_,?_,?_⟩
    · have he : {x | H j x ≤ semiBound h} = (H j).closedBall 0 (semiBound h) :=
        Set.ext fun _ => (H j).mem_closedBall_zero.symm
      rw [he]
      exact (H j).convex_closedBall _ _
    · intro x hx
      change H j (-x) ≤ _
      rwa [map_neg_eq_map]
    · intro x hx
      exact (hd j x).trans ((Real.sqrt_le_one.mpr hx).trans (semiBound_one h))
  · apply Body.iInter
    intro j
    refine ⟨isClosed_le (f j).continuous.abs continuous_const,?_,?_,?_⟩
    · let a := formBound C L * euclidNorm (f j)
      have he : {x | |f j x| ≤ a} = (f j) ⁻¹' Set.Icc (-a) a :=
        by ext x; simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_Icc,abs_le]
      rw [he]
      exact (convex_Icc _ _).linear_preimage (f j).toLinearMap
    · intro x hx
      change |f j (-x)| ≤ _
      rwa [map_neg,abs_neg]
    · intro x hx
      have hn : ‖(unpack d m).symm x‖ ≤ 1 := by
        refine le_of_sq_le_sq ?_ zero_le_one
        rw [unpack_norm, one_pow]
        exact hx
      refine (eval_le (f j) x).trans ?_
      rw [mul_comm (formBound C L)]
      exact mul_le_mul_of_nonneg_left (hn.trans (formBound_one hC hL)) (euclidNorm_nn _)

private theorem finite_loss (B : Fin r → Set (Blocks d m)) {a : ℝ}
    (ha : ∀ j, (law d m).real (B j) ≤ a) :
    (law d m).real (⋃ j ∈ (univ : Finset (Fin r)), B j) ≤ r*a := by
  refine (measureReal_biUnion_finset_le _ B).trans ((sum_le_sum fun j _ => ha j).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

private theorem semi_arith (h : ℕ) : (h:ℝ)*(1/semiBound h) ≤ 1/2000 := by
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (zero_lt_one.trans_le (semiBound_one h)) (by norm_num)]
  unfold semiBound
  linarith only

private theorem form_arith (hC : 0 ≤ C) (hL : 1 ≤ L) (hr : (r:ℝ) ≤ Real.exp (C*L)) :
    (r:ℝ)*(2*Real.exp (-(formBound C L)^2/2)) ≤ 1/2000 := by
  have he : -(formBound C L)^2/2 = -(C+16)*L := by
    rw [formBound,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by linarith only [hL])]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 2*Real.exp (-(C+16)*L))).trans ?_
  rw [mul_left_comm,← Real.exp_add,show C*L + -(C+16)*L = -(16*L) by ring,Real.exp_neg]
  have h₂ : (2:ℝ)^16 ≤ Real.exp (16*L) := by
    have h : (2:ℝ) ≤ Real.exp L := by linarith only [hL,Real.add_one_le_exp L]
    exact (pow_le_pow_left₀ (by norm_num) h 16).trans_eq (by
      rw [← Real.exp_nat_mul]; norm_num)
  rw [← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith only [h₂]

theorem constraints_preimage_loss (hP : Contractive P) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hr : (r:ℝ) ≤ Real.exp (C*L)) (hd : ∀ j, Dominated (H j))
    (hm : ∀ j, (∫ x, H j (P x) ∂law d m) ≤ 1) :
    (law d m).real (P ⁻¹' constraints H f C L)ᶜ ≤ 1/1000 := by
  let B (i : Fin h) := {x | semiBound h < H i (P x)}
  let D (j : Fin r) := {x | formBound C L * euclidNorm (f j) < |f j (P x)|}
  have hb := (finite_loss B fun i =>
    hP.markov (hd i) (hm i) (zero_lt_one.trans_le (semiBound_one h))).trans (semi_arith h)
  have hc := (finite_loss D fun j =>
    hP.tail (f j) (zero_le_one.trans (formBound_one hC hL))).trans (form_arith hC hL hr)
  have hcov : (P ⁻¹' constraints H f C L)ᶜ ⊆ (⋃ i ∈ univ, B i) ∪ (⋃ j ∈ univ, D j) := by
    intro x hx
    by_contra h
    exact hx ((mem_constraints H f).mpr
      ⟨fun i => le_of_not_gt fun hi => h (Or.inl (Set.mem_iUnion₂.mpr ⟨i,mem_univ _,hi⟩)),
       fun j => le_of_not_gt fun hj => h (Or.inr (Set.mem_iUnion₂.mpr ⟨j,mem_univ _,hj⟩))⟩)
  exact (measureReal_mono hcov).trans ((measureReal_union_le _ _).trans
    ((add_le_add hb hc).trans (by norm_num)))

theorem constraints_loss (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hr : (r:ℝ) ≤ Real.exp (C*L)) (hd : ∀ j, Dominated (H j))
    (hm : ∀ j, (∫ x, H j x ∂law d m) ≤ 1) :
    (law d m).real (constraints H f C L)ᶜ ≤ 1/1000 :=
  constraints_preimage_loss H f (P := ContinuousLinearMap.id ℝ _) (fun _ => le_rfl)
    hC hL hr hd hm

variable (p : Fin d → Submodule ℝ (X m))

def projCLM : Blocks d m →L[ℝ] Blocks d m where
  toFun := proj p
  map_add' x y := funext fun i => map_add (p i).starProjection (x i) (y i)
  map_smul' c x := proj_smul p c x
  cont := proj_continuous p

def resCLM : Blocks d m →L[ℝ] Blocks d m where
  toFun := res p
  map_add' x y := by
    funext i
    simp only [res_apply,Pi.add_apply,map_add]
  map_smul' c x := by
    funext i
    simp only [res_apply,Pi.smul_apply,map_smul,RingHom.id_apply]
  cont := res_continuous p

theorem proj_contractive : Contractive (projCLM p) := by
  intro x
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    ((p i).norm_starProjection_apply_le (x i)) 2

theorem res_contractive : Contractive (resCLM p) := res_energy_le p

theorem res_eq_resCLM : res p = ⇑(resCLM p) := rfl

theorem constraints_kernel_loss (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hr : (r:ℝ) ≤ Real.exp (C*L)) (hd : ∀ j, Dominated (H j))
    (hm : ∀ j, (∫ x, H j (res p x) ∂law d m) ≤ 1) :
    (law d m).real (res p ⁻¹' constraints H f C L)ᶜ ≤ 1/1000 := by
  rw [res_eq_resCLM p] at hm ⊢
  exact constraints_preimage_loss H f (P := resCLM p) (res_contractive p) hC hL hr hd hm

theorem mem_scaled_constraints {c : ℝ} (hc : 0 ≤ c) {x : Blocks d m}
    (hx : x ∈ c • constraints H f C L) :
    (∀ j, H j x ≤ c*semiBound h) ∧
      (∀ j, |f j x| ≤ c*(formBound C L * euclidNorm (f j))) := by
  obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hx
  obtain ⟨hh,hf⟩ := (mem_constraints H f).mp hy
  constructor
  · intro j
    rw [map_smul_eq_mul,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hh j) hc
  · intro j
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hf j) hc

/-- The raw error is tested by H and f. The same scalar bounds are also
imposed on its projection, without any additional seminorm assumptions. -/
def extraBody (C L : ℝ) := constraints H f C L ∩
  proj p ⁻¹' constraints (fun i : Fin 0 => Fin.elim0 i) f C L

theorem extraBody_body (hC : 0 ≤ C) (hL : 1 ≤ L) (hd : ∀ j, Dominated (H j)) :
    Body (extraBody H f p C L) := by
  have h := constraints_body (fun i : Fin 0 => Fin.elim0 i) f hC hL
    (fun i => Fin.elim0 i)
  refine (constraints_body H f hC hL hd).inter ⟨h.closed.preimage (proj_continuous p),?_,?_,?_⟩
  · exact h.convex.linear_preimage (projCLM p).toLinearMap
  · intro x hx
    change projCLM p (-x) ∈ constraints (fun i : Fin 0 => Fin.elim0 i) f C L
    rw [map_neg]
    exact h.symm _ hx
  · exact fun x hx => h.unit _ ((proj_contractive p x).trans hx)

theorem extraBody_loss (hC : 0 ≤ C) (hL : 1 ≤ L) (hr : (r:ℝ) ≤ Real.exp (C*L))
    (hd : ∀ j, Dominated (H j)) (hm : ∀ j, (∫ x, H j x ∂law d m) ≤ 1) :
    (law d m).real (extraBody H f p C L)ᶜ ≤ 1/500 := by
  rw [extraBody, Set.compl_inter]
  have h := constraints_preimage_loss (fun i : Fin 0 => Fin.elim0 i) f
    (proj_contractive p) hC hL hr (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  refine (measureReal_union_le _ _).trans ?_
  exact (add_le_add (constraints_loss H f hC hL hr hd hm) h).trans (by norm_num)

end Slicing.Paper.Lift
end
end

@[expose] public section

/-! # §4, page 8. Comparison of the increment variances in (19)

The two normalized coordinates contribute two independent linear terms.
The radial term is the increment of a single nondecreasing clock. -/
noncomputable section
namespace Slicing.Paper.Gauss
open Finset
open scoped NNReal
variable {m n k : ℕ} {r s u0 w : ℝ} {C : ℝ≥0} {F : ℝ × ℝ → ℝ}
  {z y : ℝ × ℝ}

def coeff (F : ℝ × ℝ → ℝ) (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ)
    (M : Fin k → Fin n → ℝ) (r : ℝ) (u : UnitTest m) (l : Fin n) :=
  ∑ j, M j l * (σ j * scaled F r (u.z (v j)))

def timeAt (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) (r : ℝ) :=
  ∑ j, σ j^2 * length (v j) * clock (length (v j)) r

theorem timeAt_nonneg (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) (hr : 0 ≤ r) :
    0 ≤ timeAt v σ r :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (sq_nonneg _) (length_nn _))
    (clock_nonneg hr)

theorem timeAt_le (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) (hr : 0 ≤ r) :
    timeAt v σ r ≤ 2 * B1 v σ := by
  rw [timeAt,B1,mul_sum]
  exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (clock_le (length_nn (v j)) hr)
    (mul_nonneg (sq_nonneg _) (length_nn _))).trans_eq (by ring)

theorem timeAt_mono (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) : Monotone (timeAt v σ) :=
  fun _ _ hrs => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (clock_mono hrs)
    (mul_nonneg (sq_nonneg _) (length_nn _))

private theorem pair_bound (z : ℝ × ℝ) : ‖z‖^2 ≤ z.1^2 + z.2^2 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |z.1| |z.2| with h|h
  · rw [max_eq_right h,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

namespace ScalarTest
variable (h : ScalarTest F C)
include h

theorem scaled_lip_sq (hz : 0 ≤ z.2) (hy : 0 ≤ y.2) (hr : 0 < r) :
    (scaled F r z - scaled F r y)^2 ≤ (C:ℝ)^2 * ((z.1-y.1)^2 + (z.2-y.2)^2) := by
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (h.scaled_lip hz hy hr) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pair_bound (z-y)) (sq_nonneg _)

private theorem row_increment (a : ℝ) (hz : 0 ≤ z.2) (hy : 0 ≤ y.2) (hw : 0 ≤ w)
    (hyw : y.1^2 + y.2^2 ≤ w^2) (hr : 0 < r) (hrs : r ≤ s) :
    (a * scaled F r z - a * scaled F s y)^2 ≤
      (2*(C:ℝ))^2 * ((a*z.1-a*y.1)^2 + (a*z.2-a*y.2)^2 +
        (a^2*w*clock w s - a^2*w*clock w r)) := by
  have h₁ := h.scaled_lip_sq hz hy hr
  have h₂ := h.radial hy hw hyw hr hrs
  have h₃ : 0 ≤ (C:ℝ)^2 * ((z.1-y.1)^2 + (z.2-y.2)^2) := by positivity
  have h₄ : (scaled F r z - scaled F s y)^2 ≤
      (2*(C:ℝ))^2 * ((z.1-y.1)^2 + (z.2-y.2)^2 + w*(clock w s-clock w r)) := by
    linarith only [h₁,h₂,h₃,sq_nonneg (scaled F r z - 2*scaled F r y + scaled F s y)]
  rw [← mul_sub,mul_pow]
  exact (mul_le_mul_of_nonneg_left h₄ (sq_nonneg a)).trans_eq (by ring)

private theorem row_zero (a : ℝ) (hz : 0 ≤ z.2) (hr : 0 < r) :
    (a * scaled F r z)^2 ≤ (2*(C:ℝ))^2 * ((a*z.1)^2 + (a*z.2)^2) := by
  have h₁ := h.scaled_lip_sq hz (y := 0) le_rfl hr
  rw [show scaled F r 0 = 0 by simp [scaled,h.zero],sub_zero,
    Prod.fst_zero,Prod.snd_zero,sub_zero,sub_zero] at h₁
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg a)).trans ?_
  linarith only [show 0 ≤ a^2 * (C:ℝ)^2 * (z.1^2 + z.2^2) by positivity]

variable (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) (M : Fin k → Fin n → ℝ)
  (hM : ∀ a : Fin k → ℝ, (∑ l, (∑ j, M j l*a j)^2) ≤ u0^2 * ∑ j, a j^2)

include hM

private theorem increment_le (u u' : UnitTest m) (hr : 0 < r) (hrs : r ≤ s) :
    (∑ l, (coeff F v σ M r u l - coeff F v σ M s u' l)^2) ≤
      (2*(C:ℝ)*u0)^2 *
        ((∑ j, (σ j*(u.z (v j)).1 - σ j*(u'.z (v j)).1)^2) +
         (∑ j, (σ j*(u.z (v j)).2 - σ j*(u'.z (v j)).2)^2) +
         |timeAt v σ r - timeAt v σ s|) := by
  have h₁ := hM (fun j => σ j * scaled F r (u.z (v j)) - σ j * scaled F s (u'.z (v j)))
  simp only [mul_sub,sum_sub_distrib] at h₁
  have h₂ := sum_le_sum (s := univ) fun j _ =>
    h.row_increment (σ j) (u.z_nn (v j)) (u'.z_nn (v j)) (length_nn (v j))
      (u'.z_le (v j)) hr hrs
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_sub_distrib] at h₂
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg u0)).trans_eq ?_)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (timeAt_mono v σ hrs)),mul_pow (2*(C:ℝ)) u0,
    mul_comm _ (u0^2),mul_assoc]
  rfl

theorem increment (u u' : UnitTest m) (hr : 0 < r) (hs : 0 < s) :
    (∑ l, (coeff F v σ M r u l - coeff F v σ M s u' l)^2) ≤
      (2*(C:ℝ)*u0)^2 *
        ((∑ j, (σ j*(u.z (v j)).1 - σ j*(u'.z (v j)).1)^2) +
         (∑ j, (σ j*(u.z (v j)).2 - σ j*(u'.z (v j)).2)^2) +
         |timeAt v σ r - timeAt v σ s|) := by
  rcases le_total r s with hrs|hsr
  · exact h.increment_le v σ M hM u u' hr hrs
  · have he := h.increment_le v σ M hM u' u hs hsr
    have hsq (a b : ℝ) : (a-b)^2 = (b-a)^2 := by ring
    simpa only [hsq,abs_sub_comm] using he

theorem versus_zero (u : UnitTest m) (hr : 0 < r) :
    (∑ l, (coeff F v σ M r u l)^2) ≤
      (2*(C:ℝ)*u0)^2 *
        ((∑ j, (σ j*(u.z (v j)).1)^2) +
         (∑ j, (σ j*(u.z (v j)).2)^2) +
         timeAt v σ r) := by
  have h₁ := hM (fun j => σ j * scaled F r (u.z (v j)))
  have h₂ := sum_le_sum (s := univ) fun j _ =>
    h.row_zero (σ j) (u.z_nn (v j)) hr
  rw [← mul_sum,sum_add_distrib] at h₂
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg u0)).trans ?_)
  rw [mul_pow (2*(C:ℝ)) u0,mul_comm _ (u0^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (timeAt_nonneg v σ hr.le)) (sq_nonneg _)) (sq_nonneg _)

end ScalarTest
end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # §4, (19). From finite Gaussian comparisons to the supremum

Take the first n+1 vectors of a dense sequence of coefficients. Their
maxima increase to the required supremum, with a common integrable bound.
-/
noncomputable section
namespace Slicing.Paper.Gauss
open Finset MeasureTheory Filter Topology
variable {k m : ℕ} {A : Set (Fin m → ℝ)} {a : Fin m → ℝ} {B : ℝ}

def supProcess (A : Set (Fin m → ℝ)) (x : Fin m → ℝ) := ⨆ a : A, ∑ i, a.val i * x i

theorem bounded_coeffs (C : ℝ) (h : ∀ a ∈ A, ∀ i, |a i| ≤ C) : Bornology.IsBounded A := by
  refine isBounded_iff_forall_norm_le.mpr ⟨|C|,fun a ha => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (h a ha i).trans (le_abs_self _)

theorem coeff_envelope {C : ℝ} (hc : ‖a‖ ≤ C) (x : Fin m → ℝ) :
    ‖∑ i, a i * x i‖ ≤ C * ∑ i, |x i| := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,Real.norm_eq_abs (x i)]
  exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm a i).trans hc) (abs_nonneg _)

theorem bddAbove_process (hb : Bornology.IsBounded A) (x : Fin m → ℝ) :
    BddAbove (Set.range (fun a : A => ∑ i, a.val i * x i)) := by
  obtain ⟨C,hc⟩ := hb.exists_norm_le
  refine ⟨C * ∑ i, |x i|,?_⟩
  rintro _ ⟨a,rfl⟩
  exact (le_abs_self _).trans (coeff_envelope (hc a.val a.property) x)

theorem le_supProcess (hb : Bornology.IsBounded A) (ha : a ∈ A) (x : Fin m → ℝ) :
    (∑ i, a i * x i) ≤ supProcess A x :=
  le_ciSup (bddAbove_process hb x) ⟨a,ha⟩

theorem supProcess_nonneg (h0 : 0 ∈ A) (hb : Bornology.IsBounded A) (x : Fin m → ℝ) :
    0 ≤ supProcess A x := by simpa using le_supProcess hb h0 x

theorem maximum_le_supProcess (hk : 0 < k) (hb : Bornology.IsBounded A)
    {a : Fin k → Fin m → ℝ} (ha : ∀ i, a i ∈ A) (x : Fin m → ℝ) :
    maximum hk (process a x) ≤ supProcess A x := by
  obtain ⟨i,hi⟩ := exists_maximum hk (process a x)
  rw [hi]
  exact le_supProcess hb (ha i) x

def prefixList (s : ℕ → A) (n : ℕ) (i : Fin (n+1)) : Fin m → ℝ := (s i.val).val
def prefixMax (s : ℕ → A) (n : ℕ) (x : Fin m → ℝ) :=
  maximum (Nat.succ_pos n) (process (prefixList s n) x)

theorem prefixMax_mono (s : ℕ → A) (x : Fin m → ℝ) :
    Monotone (fun n => prefixMax s n x) := by
  intro n l h
  obtain ⟨i,hi⟩ := exists_maximum (Nat.succ_pos n) (process (prefixList s n) x)
  exact hi.trans_le (le_maximum (Nat.succ_pos l) (process (prefixList s l) x)
    (i.castLE (Nat.succ_le_succ h)))

theorem prefixMax_tendsto (hb : Bornology.IsBounded A) {s : ℕ → A} (hs : DenseRange s)
    (x : Fin m → ℝ) :
    Tendsto (fun n => prefixMax s n x) atTop (𝓝 (supProcess A x)) := by
  let : Nonempty A := ⟨s 0⟩
  apply tendsto_atTop_isLUB (prefixMax_mono s x)
  constructor
  · rintro _ ⟨n,rfl⟩
    exact maximum_le_supProcess _ hb (a := prefixList s n) (fun i => (s i.val).property) x
  · intro c hc
    refine ciSup_le fun a => hs.induction_on (p := fun b => (∑ i, b.val i * x i) ≤ c)
      a (isClosed_le (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_subtype_val).mul continuous_const) continuous_const) ?_
    intro n
    exact (le_maximum (Nat.succ_pos n) (process (prefixList s n) x) ⟨n,Nat.lt_succ_self n⟩).trans
      (hc (Set.mem_range_self n))


theorem dense_limit (hb : Bornology.IsBounded A) {s : ℕ → A} (hs : DenseRange s) :
    Integrable (supProcess A) (Body.law m) ∧
    Tendsto (fun n => ∫ x, prefixMax s n x ∂Body.law m) atTop
      (𝓝 (∫ x, supProcess A x ∂Body.law m)) := by
  obtain ⟨C,hc⟩ := hb.exists_norm_le
  let g := fun x : Fin m → ℝ => C * ∑ i, |x i|
  have hg : Integrable g (Body.law m) :=
    (integrable_finsetSum _ fun i _ => (integrable_sample_coord i).abs).const_mul C
  have hm (n : ℕ) : AEStronglyMeasurable (prefixMax s n) (Body.law m) :=
    ((continuous_maximum (Nat.succ_pos n)).comp
      (continuous_process (prefixList s n))).aestronglyMeasurable
  have hdom (n : ℕ) (x : Fin m → ℝ) : ‖prefixMax s n x‖ ≤ g x := by
    obtain ⟨i,hi⟩ := exists_maximum (Nat.succ_pos n) (process (prefixList s n) x)
    rw [prefixMax,hi]
    exact coeff_envelope (hc _ (s i.val).property) x
  have hl : ∀ᵐ x ∂Body.law m, Tendsto (fun n => prefixMax s n x) atTop (𝓝 (supProcess A x)) :=
    ae_of_all _ (prefixMax_tendsto hb hs)
  refine ⟨hg.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_,
    tendsto_integral_of_dominated_convergence g hm hg (fun n => ae_of_all _ (hdom n)) hl⟩
  exact ae_of_all _ fun x => le_of_tendsto (prefixMax_tendsto hb hs x).norm
    (Eventually.of_forall fun n => hdom n x)

theorem dense_bound (h0 : 0 ∈ A) (hb : Bornology.IsBounded A)
    (h : ∀ {k : ℕ} (hk : 0 < k) (a : Fin k → Fin m → ℝ), (∀ i, a i ∈ A) →
      (∫ x, maximum hk (process a x) ∂Body.law m) ≤ B) :
    Integrable (supProcess A) (Body.law m) ∧
      (∫ x, supProcess A x ∂Body.law m) ≤ B := by
  let : Nonempty A := ⟨⟨0,h0⟩⟩
  let s := TopologicalSpace.denseSeq A
  obtain ⟨hi,hl⟩ := dense_limit hb (TopologicalSpace.denseRange_denseSeq A)
  exact ⟨hi,le_of_tendsto hl (Eventually.of_forall fun n =>
    h (Nat.succ_pos n) (prefixList s n) (fun i => (s i.val).property))⟩

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # §4, (19). Adding the zero index to the Gaussian comparison
The zero index is present even if there are no tests of positive size.
It anchors both the one-sided supremum and the coefficient bound. -/
noncomputable section
namespace Slicing.Paper.Gauss
open Finset
open scoped NNReal
variable {m n k : ℕ} {u0 : ℝ} {C : ℝ≥0} {F : ℝ × ℝ → ℝ}

abbrev Index (m : ℕ) := Option (ℝ × UnitTest m)

namespace Index

def Valid : Index m → Prop
  | none => True
  | some (r,_) => 0 < r

def row (x : Index m) (F : ℝ × ℝ → ℝ) (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ)
    (M : Fin k → Fin n → ℝ) : Fin n → ℝ :=
  match x with
  | none => 0
  | some (r,u) => coeff F v σ M r u

def left (x : Index m) (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) : Fin k → ℝ :=
  match x with
  | none => 0
  | some (_,u) => fun j => σ j * (u.z (v j)).1

def right (x : Index m) (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) : Fin k → ℝ :=
  match x with
  | none => 0
  | some (_,u) => fun j => σ j * (u.z (v j)).2

def time (x : Index m) (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) : ℝ :=
  match x with
  | none => 0
  | some (r,_) => timeAt v σ r

theorem time_bounds (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) {x : Index m}
    (hx : x.Valid) : 0 ≤ x.time v σ ∧ x.time v σ ≤ 2 * B1 v σ := by
  rcases x with _|⟨r,u⟩
  · exact ⟨le_rfl,mul_nonneg (by norm_num) (B1_nonneg v σ)⟩
  · change 0 < r at hx
    exact ⟨timeAt_nonneg v σ hx.le,timeAt_le v σ hx.le⟩

theorem coords_le (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) (x : Index m) :
    (∑ j, (x.left v σ j)^2) + (∑ j, (x.right v σ j)^2) ≤ B1 v σ := by
  rcases x with _|⟨r,u⟩
  · simpa [left,right] using B1_nonneg v σ
  · rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    simp only [left,right,mul_pow,← mul_add]
    exact mul_le_mul_of_nonneg_left (u.z_le (v j)) (sq_nonneg _)

end Index

def coeffSet (F : ℝ × ℝ → ℝ) (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ)
    (M : Fin k → Fin n → ℝ) :=
  {a | ∃ x : Index m, x.Valid ∧ x.row F v σ M = a}

theorem zero_mem_coeffSet (F : ℝ × ℝ → ℝ) (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ)
    (M : Fin k → Fin n → ℝ) : 0 ∈ coeffSet F v σ M := ⟨none,trivial,rfl⟩

namespace ScalarTest
variable (h : ScalarTest F C) (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ)
  (M : Fin k → Fin n → ℝ)
  (hM : ∀ a : Fin k → ℝ, (∑ l, (∑ j, M j l*a j)^2) ≤ u0^2 * ∑ j, a j^2)
  {x y : Index m}
include h hM

theorem increment_index (hx : x.Valid) (hy : y.Valid) :
    (∑ l, (x.row F v σ M l - y.row F v σ M l)^2) ≤
      (2*(C:ℝ)*u0)^2 *
        ((∑ j, (x.left v σ j - y.left v σ j)^2) +
         (∑ j, (x.right v σ j - y.right v σ j)^2) +
         |x.time v σ - y.time v σ|) := by
  rcases x with _|⟨r,u⟩ <;> rcases y with _|⟨s,u'⟩
  · simp [Index.row,Index.left,Index.right,Index.time]
  · change 0 < s at hy
    simpa [Index.row,Index.left,Index.right,Index.time,abs_of_nonneg
      (timeAt_nonneg v σ hy.le)] using h.versus_zero v σ M hM u' hy
  · change 0 < r at hx
    simpa [Index.row,Index.left,Index.right,Index.time,abs_of_nonneg
      (timeAt_nonneg v σ hx.le)] using h.versus_zero v σ M hM u hx
  · exact h.increment v σ M hM u u' (show 0 < r from hx) (show 0 < s from hy)

theorem row_norm_le (hx : x.Valid) :
    (∑ l, (x.row F v σ M l)^2) ≤ (2*(C:ℝ)*u0)^2 * (3*B1 v σ) := by
  obtain ⟨h₀,h₁⟩ := Index.time_bounds v σ hx
  have hi := h.increment_index v σ M hM hx (y := none) trivial
  simp only [Index.row,Index.left,Index.right,Index.time,Pi.zero_apply,sub_zero] at hi
  change _ ≤ (2*(C:ℝ)*u0)^2 *
    ((∑ j, (x.left v σ j)^2) + (∑ j, (x.right v σ j)^2) + |x.time v σ|) at hi
  rw [abs_of_nonneg h₀] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left
    ((add_le_add (Index.coords_le v σ x) h₁).trans_eq (by ring)) (sq_nonneg _))

theorem coeffSet_bounded : Bornology.IsBounded (coeffSet F v σ M) := by
  apply bounded_coeffs (Real.sqrt ((2*(C:ℝ)*u0)^2 * (3*B1 v σ)))
  rintro _ ⟨x,hx,rfl⟩ l
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (single_le_sum (f := fun l => (x.row F v σ M l)^2)
    (fun _ _ => sq_nonneg _) (mem_univ l)).trans (h.row_norm_le v σ M hM hx)

end ScalarTest
end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # Section 4, page 8. Absolute linear forms on the Euclidean unit ball

The outer supremum is one-sided. Each Gaussian coordinate multiplies
the absolute value of a linear form on the common direction D. -/
noncomputable section
namespace Slicing.Paper.Gauss
open MeasureTheory Finset Matrix
open Slicing.Body (law)
variable {k m n : ℕ}
  (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ)

def absCoeffs : Set (Fin k → ℝ) :=
  {a | ∃ D : Fin m → ℝ, (∑ i, D i ^ 2) ≤ 1 ∧ a = fun j => σ j * |v j ⬝ᵥ D|}

def absEnvelope := supProcess (absCoeffs v σ)

theorem absCoeffs_zero : 0 ∈ absCoeffs v σ := by
  refine ⟨0,by simp,?_⟩
  ext
  simp

theorem absCoeffs_bounded : Bornology.IsBounded (absCoeffs v σ) := by
  apply bounded_coeffs (∑ j, |σ j| * length (v j))
  rintro _ ⟨D,hD,rfl⟩ j
  rw [abs_mul,abs_abs]
  exact (mul_le_mul_of_nonneg_left (dot_le_length (v j) D hD) (abs_nonneg _)).trans
    (single_le_sum (f := fun j => |σ j| * length (v j))
      (fun _ _ => mul_nonneg (abs_nonneg _) (length_nn _)) (mem_univ j))

theorem absEnvelope_nn (g : Fin k → ℝ) : 0 ≤ absEnvelope v σ g :=
  supProcess_nonneg (absCoeffs_zero v σ) (absCoeffs_bounded v σ) g

theorem abs_linear_le (g : Fin k → ℝ) (D : Fin m → ℝ) (hD : ∑ i, D i ^ 2 ≤ 1) :
    (∑ j, σ j*g j*|v j ⬝ᵥ D|) ≤ absEnvelope v σ g := by
  have ha : (fun j => σ j * |v j ⬝ᵥ D|) ∈ absCoeffs v σ := ⟨D,hD,rfl⟩
  refine le_trans ?_ (le_supProcess (absCoeffs_bounded v σ) ha g)
  exact le_of_eq (sum_congr rfl fun j _ => by ring)

theorem abs_linear_le_scaled (g : Fin k → ℝ) (D : Fin m → ℝ) :
    (∑ j, σ j*g j*|v j ⬝ᵥ D|) ≤ absEnvelope v σ g * length D := by
  rcases (length_nn D).eq_or_lt with hz | ht
  · have he : D = 0 := by
      funext i
      have h := single_le_sum (f := fun j => D j ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ i)
      rw [← length_sq,← hz] at h
      exact eq_zero_of_pow_eq_zero (le_antisymm (h.trans_eq (by norm_num)) (sq_nonneg _))
    rw [← hz,he]
    simp
  have hu : (∑ i, (D i / length D)^2) ≤ 1 := by
    rw [← div_self (show length D^2 ≠ 0 by positivity)] -- normalize on the sphere
    simp only [div_pow,← sum_div,length_sq]
    exact le_rfl
  have hh := abs_linear_le v σ g (fun i => D i / length D) hu
  simp only [dotProduct,← mul_div_assoc,← sum_div,abs_div,abs_of_pos ht] at hh
  exact (div_le_iff₀ ht).mp hh

theorem abs_increments (D : Fin n → Fin m → ℝ) (a b : Fin n) :
    (∑ j, (σ j * |v j ⬝ᵥ D a| - σ j * |v j ⬝ᵥ D b|)^2) ≤
      ∑ j, (σ j * (v j ⬝ᵥ D a) - σ j * (v j ⬝ᵥ D b))^2 := by
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sub,← mul_sub,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (abs_abs_sub_abs_le _ _)) (sq_nonneg _)

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # §4, page 8. Linearization of the second coordinate in (19)

For a fixed test with S = UUᵀ, replace √(vᵀSv) by the expectation
of |vᵀUG| divided by the absolute first moment of a standard Gaussian.
All rows use the same random direction UG. Its expected length is at
most one by the second moment bound for a normalized test. -/
noncomputable section
namespace Slicing.Paper.Gauss
open Finset MeasureTheory ProbabilityTheory Matrix
open Slicing.Body (law meanAbs meanAbs_pos)
variable {m k : ℕ}

theorem dot_abs_mean (b : Fin m → ℝ) :
    (∫ x, |b ⬝ᵥ x| ∂law m) = meanAbs * length b := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) := innerSL ℝ (WithLp.toLp 2 b)
  have hs : ‖L‖ = length b := by
    rw [length,← Real.sqrt_sq (norm_nonneg L)]
    congr 1
    rw [show L = innerSL ℝ (WithLp.toLp 2 b) from rfl,innerSL_apply_norm,
      PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  have hd : (fun x => b ⬝ᵥ x) = L ∘ (WithLp.toLp 2 : (Fin m → ℝ) → _) := by
    funext x
    simp only [Function.comp_apply,dotProduct,L,innerSL_apply_apply,PiLp.inner_apply,Real.inner_apply]
  have hm : (law m).map (fun x => b ⬝ᵥ x) =
      (gaussianReal 0 1).map (length b * ·) := by
    rw [hd,← Measure.map_map L.continuous.measurable (by fun_prop),
      show (law m).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin m)) from
        map_pi_eq_stdGaussian,IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,
      variance_dual_stdGaussian,hs,gaussianReal_map_const_mul,mul_zero,mul_one,
      Real.toNNReal_of_nonneg (sq_nonneg _)]
  calc
    _ = ∫ y, |y| ∂(law m).map (fun x => b ⬝ᵥ x) :=
      (integral_map (f := fun y : ℝ => |y|) (by apply Measurable.aemeasurable; apply Continuous.measurable; unfold dotProduct; fun_prop)
        (by fun_prop)).symm
    _ = ∫ y, |length b * y| ∂gaussianReal 0 1 := by
      rw [hm,integral_map (by fun_prop) (by fun_prop)]
    _ = _ := by
      simp_rw [abs_mul,abs_of_nonneg (length_nn b)]
      rw [integral_const_mul,meanAbs,mul_comm]

namespace UnitTest
variable (u : UnitTest m)

def image (x : Fin m → ℝ) := (Matrix.of u.U) *ᵥ x

theorem image_length :
    (fun x => length (u.image x)) =
      linearEnvelope (fun h i => u.U i h) (fun _ => 1) := by
  funext x
  unfold linearEnvelope
  congr 1
  funext i
  simp only [image,mulVec,dotProduct,Matrix.of_apply,one_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem image_length_integrable :
    Integrable (fun x => length (u.image x)) (law m) := by
  rw [u.image_length]
  exact linearEnvelope_integrable _ _

theorem image_length_mean : (∫ x, length (u.image x) ∂law m) ≤ 1 := by
  rw [u.image_length]
  apply (linearEnvelope_mean _ _).trans
  apply Real.sqrt_le_iff.mpr
  refine ⟨zero_le_one,?_⟩
  simp only [B1,length_sq,one_pow,one_mul]
  rw [sum_comm]
  exact u.U_norm

theorem image_abs_integrable (v : Fin m → ℝ) :
    Integrable (fun x => |v ⬝ᵥ u.image x|) (law m) := by
  simp_rw [image,dotProduct_mulVec]
  exact (integrable_finsetSum _ fun i _ =>
    (integrable_sample_coord i).const_mul ((v ᵥ* Matrix.of u.U) i)).abs

theorem image_abs_mean (v : Fin m → ℝ) :
    (∫ x, |v ⬝ᵥ u.image x| ∂law m) = meanAbs * (u.z v).2 := by
  simp_rw [image,dotProduct_mulVec]
  rw [dot_abs_mean,z]
  simp only [Frame.gram_quad,length,vecMul,dotProduct,Matrix.of_apply]

end UnitTest

variable (v : Fin k → Fin m → ℝ) (σ g : Fin k → ℝ) (u : UnitTest m)

/-- Any bound valid in every linear direction passes to the second
coordinate after division by the Gaussian absolute first moment. -/
theorem quadratic_le_of_bound {C : ℝ} (hc : 0 ≤ C)
    (hD : ∀ D : Fin m → ℝ, (∑ j, σ j * g j * |v j ⬝ᵥ D|) ≤ C * length D) :
    (∑ j, σ j * g j * (u.z (v j)).2) ≤ meanAbs⁻¹ * C := by
  have hi (j : Fin k) (_ : j ∈ univ) :
      Integrable (fun x => σ j*g j*|v j ⬝ᵥ u.image x|) (law m) :=
    (u.image_abs_integrable (v j)).const_mul _
  rw [le_inv_mul_iff₀ meanAbs_pos]
  calc
    _ = ∫ x, ∑ j, σ j*g j*|v j ⬝ᵥ u.image x| ∂law m := by
      rw [integral_finsetSum _ hi,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [integral_const_mul,u.image_abs_mean]
      ring
    _ ≤ ∫ x, C * length (u.image x) ∂law m :=
      integral_mono (integrable_finsetSum _ hi) (u.image_length_integrable.const_mul C)
        (fun x => hD (u.image x))
    _ ≤ C := by
      rw [integral_const_mul]
      exact mul_le_of_le_one_right hc u.image_length_mean

/-- The same absolute linear envelope dominates every normalized
second-coordinate process, before taking its expectation in g. -/
theorem quadratic_le :
    (∑ j, σ j * g j * (u.z (v j)).2) ≤ meanAbs⁻¹ * absEnvelope v σ g :=
  quadratic_le_of_bound v σ g u (absEnvelope_nn v σ g) (abs_linear_le_scaled v σ g)

theorem quadratic_integrable :
    Integrable (fun x => ∑ j, σ j * x j * (u.z (v j)).2) (law k) :=
  integrable_finsetSum _ fun j _ =>
    ((integrable_sample_coord j).const_mul (σ j)).mul_const _

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # Section 4, page 8. Removing the inner absolute value in (19)

First apply Gaussian comparison to a finite list of directions in
the unit ball. A dense sequence of coefficients gives the full supremum.
-/
noncomputable section
namespace Slicing.Paper.Gauss
open MeasureTheory Finset Matrix
open Slicing.Body (law)
variable {k m n : ℕ}
  (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ)

theorem linear_mean_finite (hn : 0 < n) (D : Fin n → Fin m → ℝ)
    (hD : ∀ i, ∑ l, D i l ^ 2 ≤ 1) :
    (∫ g, maximum hn (process (fun i j => σ j * (v j ⬝ᵥ D i)) g) ∂law k) ≤
      Real.sqrt (B1 v σ) := by
  let A (i : Fin n) (j : Fin k) := σ j * (v j ⬝ᵥ D i)
  refine le_trans (integral_mono (integrable_maximum_process hn A)
    (linearEnvelope_integrable v σ) ?_) (linearEnvelope_mean v σ)
  intro g
  obtain ⟨i,he⟩ := exists_maximum hn (process A g)
  change maximum hn (process A g) ≤ _
  rw [he,process]
  refine le_trans ?_ ((le_abs_self _).trans (linear_le v σ g (D i) (hD i)))
  exact le_of_eq (sum_congr rfl fun j _ => by unfold A; ring)

theorem abs_mean_finite (hn : 0 < n) (D : Fin n → Fin m → ℝ)
    (hD : ∀ i, ∑ l, D i l ^ 2 ≤ 1) :
    (∫ g, maximum hn (process (fun i j => σ j * |v j ⬝ᵥ D i|) g) ∂law k) ≤
      Real.sqrt (B1 v σ) := by
  refine le_trans ?_ (linear_mean_finite v σ hn D hD)
  exact comparison hn _ _ (abs_increments v σ D)

theorem absEnvelope_bound :
    Integrable (absEnvelope v σ) (law k) ∧
    (∫ g, absEnvelope v σ g ∂law k) ≤ Real.sqrt (B1 v σ) := by
  apply dense_bound (absCoeffs_zero v σ) (absCoeffs_bounded v σ)
  intro n hn a ha
  unfold absCoeffs at ha
  simp only [Set.mem_ofPred_eq] at ha
  choose D hD he using ha
  rw [funext he]
  exact abs_mean_finite v σ hn D hD

theorem absEnvelope_integrable : Integrable (absEnvelope v σ) (law k) :=
  (absEnvelope_bound v σ).1

theorem absEnvelope_mean :
    (∫ g, absEnvelope v σ g ∂law k) ≤ Real.sqrt (B1 v σ) :=
  (absEnvelope_bound v σ).2

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # §4, page 8. Finite Brownian motion for (19)

Sort the times, use independent Gaussian increments with the successive
time differences as variances, and undo the permutation on the rows.
Reflection after the first crossing controls the entire maximum by
twice the absolute terminal value in expectation. -/
noncomputable section
namespace Slicing.Paper.Gauss
open Finset MeasureTheory ProbabilityTheory
open Slicing.Body (law)
open scoped Classical ENNReal RealInnerProductSpace
variable {k : ℕ} {B : ℝ}

namespace Brownian

def weight (b : Fin k → ℝ) (j : ℕ) (i : Fin k) := if i.val < j then b i else 0

def linear (b x : Fin k → ℝ) := ∑ i, b i * x i

def flip (j : ℕ) (x : Fin k → ℝ) (i : Fin k) := if i.val < j then x i else -x i

theorem preserving (j : ℕ) : MeasurePreserving (flip j) (law k) (law k) := by
  let f := fun (i : Fin k) (t : ℝ) => if i.val < j then t else -t
  refine measurePreserving_pi _ _ (f := f) ?_
  intro i
  by_cases h : i.val < j
  · have he : f i = id := by funext x; simp [f,h]
    rw [he]
    exact MeasurePreserving.id _
  have he : f i = fun x => -x := by funext x; simp [f,h]
  rw [he]
  exact ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩

variable (b : Fin k → ℝ) (t : ℝ)

theorem prefix_flip {j l : ℕ} (h : l ≤ j) (x : Fin k → ℝ) :
    linear (weight b l) (flip j x) = linear (weight b l) x := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val < l
  · simp [weight,flip,hi,hi.trans_le h]
  · simp [weight,hi]

theorem pair_flip (j : ℕ) (x : Fin k → ℝ) :
    linear b x + linear b (flip j x) = 2 * linear (weight b j) x := by
  rw [linear,linear,linear,← sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : i.val < j <;> simp [weight,flip,h,two_mul]

def exit (j : ℕ) : Set (Fin k → ℝ) :=
  {x | t < |linear (weight b j) x| ∧ ∀ l < j, |linear (weight b l) x| ≤ t}

def endExit := {x | t < |linear b x|}

theorem exit_measurable (j : ℕ) : MeasurableSet (exit b t j) := by
  have he : exit b t j = {x | t < |linear (weight b j) x|} ∩
      ⋂ l : ℕ, ⋂ _ : l < j, {x | |linear (weight b l) x| ≤ t} := by
    ext x
    simp [exit]
  rw [he]
  exact (measurableSet_lt measurable_const (by unfold linear; fun_prop)).inter
    (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      measurableSet_le (by unfold linear; fun_prop) measurable_const)

theorem endExit_measurable : MeasurableSet (endExit b t) :=
  measurableSet_lt measurable_const (by unfold linear; fun_prop)

theorem exit_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (exit b t i) (exit b t j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne h with h|h
  · exact hi.1.not_ge (hj.2 i h)
  exact hj.1.not_ge (hi.2 j h)

theorem exit_bound (j : ℕ) : (law k).real (exit b t j) ≤
    2*(law k).real (exit b t j ∩ endExit b t) := by
  let E := exit b t j ∩ endExit b t
  have hsub : exit b t j ⊆ E ∪ flip j ⁻¹' E := by
    intro x hx
    by_cases h : t < |linear b x|
    · exact Or.inl ⟨hx,h⟩
    right
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [prefix_flip b le_rfl]
      exact hx.1
    · intro i hi
      rw [prefix_flip b hi.le]
      exact hx.2 i hi
    · have hsum := abs_add_le (linear b x) (linear b (flip j x))
      rw [pair_flip,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hsum
      change t < |linear b (flip j x)|
      linarith only [hsum,h,hx.1]
  have hm : MeasurableSet E := (exit_measurable b t j).inter (endExit_measurable b t)
  have hp := (preserving j).measure_preimage (hm.nullMeasurableSet (μ := law k))
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
  simp only [measureReal_def,hp,two_mul,E]

theorem reflection : (law k).real {x | ∃ j ≤ k, t < |linear (weight b j) x|} ≤
    2*(law k).real (endExit b t) := by
  let s := range (k+1)
  let E := fun j => exit b t j ∩ endExit b t
  have cover : {x | ∃ j ≤ k, t < |linear (weight b j) x|} ⊆ ⋃ j ∈ s, exit b t j := by
    intro x hx
    change ∃ j ≤ k, t < |linear (weight b j) x| at hx
    obtain ⟨hd,hk⟩ := Nat.find_spec hx
    refine Set.mem_iUnion.mpr ⟨Nat.find hx,Set.mem_iUnion.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hd),hk,?_⟩⟩
    intro l hl
    exact le_of_not_gt fun h => Nat.find_min hx hl ⟨hl.le.trans hd,h⟩
  have hd : (↑s : Set ℕ).PairwiseDisjoint E :=
    fun _ _ _ _ hn => (exit_disjoint b t hn).mono Set.inter_subset_left Set.inter_subset_left
  have hm : ∀ j ∈ s, MeasurableSet (E j) :=
    fun j _ => (exit_measurable b t j).inter (endExit_measurable b t)
  calc
    _ ≤ ∑ j ∈ s, (law k).real (exit b t j) :=
      (measureReal_mono cover (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le s _)
    _ ≤ ∑ j ∈ s, 2 * (law k).real (E j) :=
      sum_le_sum fun j _ => exit_bound b t j
    _ = 2 * (law k).real (⋃ j ∈ s, E j) := by
      rw [← Finset.mul_sum,measureReal_biUnion_finset hd hm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (measureReal_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)) (by norm_num)

theorem integral_le_of_tail {f g : (Fin k → ℝ) → ℝ}
    (hf : Integrable f (law k)) (hg : Integrable g (law k))
    (hp : ∀ x, 0 ≤ f x) (hq : ∀ x, 0 ≤ g x)
    (ht : ∀ u : ℝ, 0 ≤ u → (law k).real {x | u < f x} ≤ 2*(law k).real {x | u < g x}) :
    (∫ x, f x ∂law k) ≤ 2*(∫ x, g x ∂law k) := by
  have hf' : 0 ≤ᵐ[law k] f := ae_of_all _ hp
  have hg' : 0 ≤ᵐ[law k] g := ae_of_all _ hq
  have h : (∫⁻ x, ENNReal.ofReal (f x) ∂law k) ≤
      2*(∫⁻ x, ENNReal.ofReal (g x) ∂law k) := by
    rw [lintegral_eq_lintegral_meas_lt _ hf' hf.aemeasurable,
      lintegral_eq_lintegral_meas_lt _ hg' hg.aemeasurable,
      ← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with u hu
    have hh := ENNReal.ofReal_le_ofReal (ht u (le_of_lt hu))
    simpa only [measureReal_def,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_ofNat] using hh
  rw [integral_eq_lintegral_of_nonneg_ae hf' hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hg' hg.aestronglyMeasurable]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hg.lintegral_lt_top.ne) h

theorem terminal_mean :
    (∫ x, |linear b x| ∂law k) ≤ Real.sqrt (∑ i, b i ^ 2) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin k)) := innerSL ℝ (WithLp.toLp 2 b)
  let μ := stdGaussian (EuclideanSpace ℝ (Fin k))
  have hlp := IsGaussian.memLp_dual μ L 2 (by simp)
  have he : (∫ x, |linear b x| ∂law k) = ∫ z, |L z| ∂μ := by
    have hi := integral_map (μ := law k) (φ := WithLp.toLp 2) (f := fun z => |L z|)
      (by fun_prop) (by fun_prop)
    rw [show Measure.map (WithLp.toLp 2) (law k) = μ from map_pi_eq_stdGaussian] at hi
    rw [hi]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [linear,L,innerSL_apply_apply,PiLp.inner_apply,Real.inner_apply]
  have hv := variance_nonneg |(⇑L)| μ
  rw [variance_eq_sub hlp.abs] at hv
  have hs := variance_dual_stdGaussian L
  rw [variance_eq_sub hlp,integral_strongDual_stdGaussian] at hs
  rw [he]
  apply Real.le_sqrt_of_sq_le
  have hh : ‖L‖^2 = ∑ i, b i^2 := by
    rw [show L = innerSL ℝ (WithLp.toLp 2 b) from rfl,innerSL_apply_norm,
      PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  simp only [Pi.pow_apply,Pi.abs_apply,sq_abs] at hv hs
  change (∫ z, |L z| ∂μ)^2 ≤ _
  rw [← hh,← hs]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero]
  exact sub_nonneg.mp hv

theorem integrable_max (W : Fin k → Fin k → ℝ) :
    Integrable (fun x => ⨆ i, |process W x i|) (law k) := by
  have hi : Integrable (fun x => ∑ i, |process W x i|) (law k) :=
    integrable_finsetSum _ fun i _ => (integrable_process W i).abs
  refine hi.mono' (Measurable.iSup (fun i =>
    ((continuous_apply i).comp (continuous_process W)).abs.measurable)).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.iSup_nonneg (fun _ => abs_nonneg _))]
  exact Real.iSup_le (fun i => single_le_sum (f := fun j => |process W x j|) (fun _ _ => abs_nonneg _) (mem_univ i))
    (sum_nonneg fun _ _ => abs_nonneg _)

theorem max_mean (u : Fin k → ℕ) (hu : ∀ i, u i ≤ k) :
    (∫ x, ⨆ i, |linear (weight b (u i)) x| ∂law k) ≤ 2*Real.sqrt (∑ j, b j ^ 2) := by
  have hi := integrable_max (fun i => weight b (u i))
  have hl : Integrable (fun x => |linear b x|) (law k) :=
    (integrable_finsetSum _ fun j _ => (integrable_sample_coord j).const_mul (b j)).abs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (terminal_mean b) (by norm_num : (0:ℝ) ≤ 2))
  apply integral_le_of_tail hi hl (fun _ => Real.iSup_nonneg (fun _ => abs_nonneg _))
    (fun _ => abs_nonneg _)
  intro t ht
  apply le_trans _ (reflection b t)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  by_contra hh
  change t < ⨆ i, |linear (weight b (u i)) x| at hx
  change ¬ ∃ j ≤ k, t < |linear (weight b j) x| at hh
  apply (not_le.mpr hx)
  exact Real.iSup_le (fun i => le_of_not_gt fun h => hh ⟨u i,hu i,h⟩) ht

variable (A : Fin k → ℝ)

/-- The zero time precedes the k sorted observation times. -/
def time : ℕ → ℝ
  | 0 => 0
  | j+1 => if h : j < k then A (Tuple.sort A ⟨j,h⟩) else 0

def rank (i : Fin k) := ((Tuple.sort A).symm i).val + 1
def increment (i : Fin k) := Real.sqrt (time A (i.val+1) - time A i.val)
def rows (i : Fin k) := weight (increment A) (rank A i)

theorem rank_le (i : Fin k) : rank A i ≤ k :=
  Nat.succ_le_of_lt ((Tuple.sort A).symm i).isLt

theorem time_rank (i : Fin k) : time A (rank A i) = A i := by
  rw [rank,time,dite_eq_left ((Tuple.sort A).symm i).isLt]
  simp

theorem increment_sq (ha : ∀ i, 0 ≤ A i) (i : Fin k) :
    increment A i ^ 2 = time A (i.val+1) - time A i.val := by
  apply Real.sq_sqrt
  rw [time,dite_eq_left i.isLt]
  apply sub_nonneg.mpr
  obtain ⟨i,hi⟩ := i
  cases i with
  | zero => exact ha _
  | succ i =>
    have hi' : i < k := by omega
    change time A (i+1) ≤ A (Tuple.sort A ⟨i+1, hi⟩)
    rw [time,dite_eq_left hi']
    exact Tuple.monotone_sort A (show (⟨i,hi'⟩ : Fin k) ≤ ⟨i+1,hi⟩ from Nat.le_succ _)

theorem partial_sq (ha : ∀ i, 0 ≤ A i) (j : ℕ) (hj : j ≤ k) :
    (∑ i, (weight (increment A) j i)^2) = time A j := by
  induction j with
  | zero => simp [weight,time]
  | succ j ih =>
    let v : Fin k := ⟨j,hj⟩
    have h (i : Fin k) : weight (increment A) (j+1) i ^ 2 =
        weight (increment A) j i ^ 2 + if v = i then increment A v ^ 2 else 0 := by
      by_cases he : v = i
      · subst i
        simp [weight,v]
      have hi : i.val ≠ j := fun h => he (Fin.ext h.symm)
      have hiff : i.val < j+1 ↔ i.val < j := by omega
      simp only [weight,hiff,ite_eq_right he,add_zero]
    simp_rw [h]
    rw [sum_add_distrib,ih (by omega),sum_ite_eq,ite_eq_left (mem_univ v),increment_sq A ha v]
    exact add_sub_cancel _ _

theorem rows_sq (ha : ∀ i, 0 ≤ A i) (i : Fin k) : (∑ j, rows A i j ^ 2) = A i :=
  (partial_sq A ha _ (rank_le A i)).trans (time_rank A i)

theorem dist_ordered (ha : ∀ i, 0 ≤ A i) (i l : Fin k) (h : rank A l ≤ rank A i) :
    (∑ j, (rows A i j - rows A l j)^2) = A i - A l := by
  rw [← rows_sq A ha i,← rows_sq A ha l,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h' : j.val < rank A l
  · simp [rows,weight,h',h'.trans_le h]
  · simp [rows,weight,h']

theorem dist (ha : ∀ i, 0 ≤ A i) (i l : Fin k) :
    (∑ j, (rows A i j - rows A l j)^2) = |A i - A l| := by
  rcases le_total (rank A l) (rank A i) with h|h
  · have he := dist_ordered A ha i l h
    rw [he,abs_of_nonneg (he ▸ sum_nonneg fun _ _ => sq_nonneg _)]
  · have he := dist_ordered A ha l i h
    rw [abs_sub_comm,abs_of_nonneg (show 0 ≤ A l - A i from
      (sum_nonneg fun _ _ => sq_nonneg _).trans_eq he),← he]
    exact sum_congr rfl (fun _ _ => sub_sq_comm _ _)

theorem total (hB : 0 ≤ B) (ha : ∀ i, 0 ≤ A i ∧ A i ≤ B) :
    (∑ i, increment A i ^ 2) ≤ B := by
  have he : weight (increment A) k = increment A := by
    funext i
    exact ite_eq_left i.isLt
  have hp := partial_sq A (fun i => (ha i).1) k le_rfl
  rw [he] at hp
  apply hp.trans_le
  cases k with
  | zero => exact hB
  | succ k =>
    rw [time,dite_eq_left (Nat.lt_succ_self k)]
    exact (ha _).2

end Brownian

/-- The finite Brownian process in (19). Repeated times and the empty
index set are allowed. -/
theorem brownian (A : Fin k → ℝ) (hB : 0 ≤ B) (hA : ∀ i, 0 ≤ A i ∧ A i ≤ B) :
    ∃ W : Fin k → Fin k → ℝ,
      (∀ i l, (∑ j, (W i j - W l j)^2) = |A i - A l|) ∧
      Integrable (fun x => ⨆ i, |∑ j, W i j * x j|) (law k) ∧
      (∫ x, ⨆ i, |∑ j, W i j * x j| ∂law k) ≤ 2*Real.sqrt B := by
  refine ⟨Brownian.rows A,Brownian.dist A (fun i => (hA i).1),Brownian.integrable_max _,?_⟩
  exact (Brownian.max_mean (Brownian.increment A) (Brownian.rank A)
    (Brownian.rank_le A)).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Brownian.total A hB hA)) (by norm_num))

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # §4, page 8. The three contributions to the finite comparison in (19)

Each linear part is bounded by a single envelope valid for all
directions. For the Brownian part we compare the one-sided maximum
with the maximum of absolute values. -/
noncomputable section
namespace Slicing.Paper.Gauss
open MeasureTheory Finset Matrix
open Slicing.Body (law meanAbs meanAbs_pos)
variable {d k m : ℕ} (hd : 0 < d)

theorem meanMax_upper (A : Fin d → Fin k → ℝ) {f : (Fin k → ℝ) → ℝ}
    (hf : Integrable f (law k)) (h : ∀ x i, process A x i ≤ f x) :
    meanMax hd A ≤ ∫ x, f x ∂law k := by
  refine integral_mono (integrable_maximum_process hd A) hf ?_
  intro x
  obtain ⟨i,he⟩ := exists_maximum hd (process A x)
  exact he.trans_le (h x i)

theorem meanBrownian (A : Fin d → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ i, 0 ≤ A i ∧ A i ≤ B) :
    ∃ W : Fin d → Fin d → ℝ,
      (∀ i l, (∑ j, (W i j - W l j)^2) = |A i - A l|) ∧
      meanMax hd W ≤ 2*Real.sqrt B := by
  obtain ⟨W,hw,hi,h⟩ := brownian A hB hA
  refine ⟨W,hw,(meanMax_upper hd W hi ?_).trans h⟩
  intro x i
  exact (le_abs_self (process W x i)).trans
    (le_ciSup (f := fun l => |process W x l|) (Set.finite_range _).bddAbove i)

variable (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) (q : Fin d → Index m)

theorem meanLeft :
    meanMax hd (fun i => (q i).left v σ) ≤ Real.sqrt (B1 v σ) := by
  refine (meanMax_upper hd _ (linearEnvelope_integrable v σ) ?_).trans
    (linearEnvelope_mean v σ)
  intro g i
  rw [process]
  rcases q i with _|⟨r,u⟩
  · simp only [Index.left,Pi.zero_apply,zero_mul,sum_const_zero]
    exact length_nn _
  · refine le_trans ?_ ((le_abs_self _).trans (linear_le v σ g u.D u.D_norm))
    apply le_of_eq
    apply sum_congr rfl
    intro j _
    change σ j * (v j ⬝ᵥ u.D) * g j = _
    ring

theorem meanRight :
    meanMax hd (fun i => (q i).right v σ) ≤ meanAbs⁻¹ * Real.sqrt (B1 v σ) := by
  have hm := (inv_pos.mpr meanAbs_pos).le
  refine (meanMax_upper hd _ ((absEnvelope_integrable v σ).const_mul meanAbs⁻¹) ?_).trans ?_
  swap
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (absEnvelope_mean v σ) hm
  intro g i
  rw [process]
  rcases q i with _|⟨r,u⟩
  · simp only [Index.right,Pi.zero_apply,zero_mul,sum_const_zero]
    exact mul_nonneg hm (absEnvelope_nn v σ g)
  · refine le_trans ?_ (quadratic_le v σ g u)
    apply le_of_eq
    apply sum_congr rfl
    intro j _
    change σ j * (u.z (v j)).2 * g j = _
    ring

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # §4, p. 8. The three comparison processes in (19) -/
noncomputable section
namespace Slicing.Paper.Gauss
open Finset MeasureTheory
open scoped NNReal
variable {m n k d : ℕ} {u0 : ℝ} {C : ℝ≥0} {F : ℝ × ℝ → ℝ}

def scalarConstant (C : ℝ≥0) := 4*(C:ℝ)*(1 + Body.meanAbs⁻¹ + 2*Real.sqrt 2)

namespace ScalarTest
variable (h : ScalarTest F C)
  (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) (M : Fin k → Fin n → ℝ)
  (hu : 0 ≤ u0)
  (hM : ∀ a : Fin k → ℝ, (∑ l, (∑ j, M j l*a j)^2) ≤ u0^2 * ∑ j, a j^2)
include h hu hM

theorem finite_mean (hd : 0 < d) (q : Fin d → Index m) (hq : ∀ i, (q i).Valid) :
    meanMax hd (fun i => (q i).row F v σ M) ≤
      scalarConstant C/2*u0*Real.sqrt (B1 v σ) := by
  let A := fun i => (q i).time v σ
  let X := fun i => (q i).left v σ
  let Y := fun i => (q i).right v σ
  let c := 2*(C:ℝ)*u0
  have hc : 0 ≤ c := by unfold c; positivity
  obtain ⟨W,hw,hm⟩ := meanBrownian hd A (mul_nonneg (by norm_num) (B1_nonneg v σ))
    (fun i => Index.time_bounds v σ (hq i))
  let Z := jointRows (jointRows X Y) W
  refine (comparison_general hd _ (fun i l => c*Z i l) ?_).trans ?_
  · intro i j
    simp only [← mul_sub, mul_pow, ← mul_sum]
    rw [show Z = jointRows (jointRows X Y) W from rfl,jointRows_increment,
      jointRows_increment,hw i j]
    exact h.increment_index v σ M hM (hq i) (hq j)
  · rw [meanMax_scale hd Z hc]
    have hu' := (meanMax_joint_le hd (jointRows X Y) W).trans
      (add_le_add ((meanMax_joint_le hd X Y).trans
        (add_le_add (meanLeft hd v σ q) (meanRight hd v σ q))) hm)
    refine (mul_le_mul_of_nonneg_left hu' hc).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    unfold c scalarConstant
    ring

theorem one_sided :
    Integrable (supProcess (coeffSet F v σ M)) (Body.law n) ∧
    (∫ x, supProcess (coeffSet F v σ M) x ∂Body.law n) ≤
      scalarConstant C/2*u0*Real.sqrt (B1 v σ) := by
  apply dense_bound (zero_mem_coeffSet _ _ _ _) (h.coeffSet_bounded v σ M hM)
  intro d hd a ha
  change ∀ i, ∃ x : Index m, x.Valid ∧ x.row F v σ M = a i at ha
  choose q hq hrow using ha
  rw [← show (fun i => (q i).row F v σ M) = a from funext hrow]
  exact h.finite_mean v σ M hu hM hd q hq

end ScalarTest
end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # §4, (19). Passing to the absolute supremum

A coefficient family containing zero gives two nonnegative one-sided
suprema. Their sum bounds the absolute supremum, and reflection of the
Gaussian vector makes their expectations equal.
-/
noncomputable section
namespace Slicing.Paper.Gauss
open Finset MeasureTheory ProbabilityTheory
variable {n : ℕ} {A : Set (Fin n → ℝ)} {a g : Fin n → ℝ} {K B : ℝ}

def absSup (A : Set (Fin n → ℝ)) (g : Fin n → ℝ) := ⨆ a : A, |∑ i, a.val i * g i|

theorem absSup_le_of_forall (h0 : 0 ∈ A) (h : ∀ a ∈ A, |∑ i, a i * g i| ≤ K) :
    absSup A g ≤ K := by
  let : Nonempty A := ⟨⟨0,h0⟩⟩
  exact ciSup_le fun a => h a.val a.property

theorem bddAbove_absProcess (hb : Bornology.IsBounded A) (g : Fin n → ℝ) :
    BddAbove (Set.range (fun a : A => |∑ i, a.val i * g i|)) := by
  obtain ⟨C,hc⟩ := hb.exists_norm_le
  refine ⟨C * ∑ i, |g i|,?_⟩
  rintro _ ⟨a,rfl⟩
  exact coeff_envelope (hc _ a.property) g

theorem le_absSup (hb : Bornology.IsBounded A) (ha : a ∈ A) (g : Fin n → ℝ) :
    |∑ i, a i * g i| ≤ absSup A g :=
  le_ciSup (bddAbove_absProcess hb g) ⟨a,ha⟩

theorem absSup_nonneg (h0 : 0 ∈ A) (hb : Bornology.IsBounded A) (g : Fin n → ℝ) :
    0 ≤ absSup A g := (abs_nonneg _).trans (le_absSup hb h0 g)

theorem absSup_le_length (h0 : 0 ∈ A) (h : ∀ a ∈ A, length a ≤ K) (g : Fin n → ℝ) :
    absSup A g ≤ K * length g := by
  refine absSup_le_of_forall h0 fun a ha => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h a ha) (length_nn g))
  apply le_of_sq_le_sq _ (mul_nonneg (length_nn a) (length_nn g))
  rw [sq_abs,mul_pow,length_sq,length_sq]
  exact sum_mul_sq_le_sq_mul_sq _ a g

def absSupSeminorm (h0 : 0 ∈ A) (hb : Bornology.IsBounded A) :
    Seminorm ℝ (Fin n → ℝ) :=
  Seminorm.ofSMulLE (absSup A)
    (le_antisymm (absSup_le_of_forall h0 fun _ _ => by simp) (absSup_nonneg h0 hb _))
    (fun x y => absSup_le_of_forall h0 fun a ha => by
      simp only [Pi.add_apply,mul_add,sum_add_distrib]
      exact (abs_add_le _ _).trans (add_le_add (le_absSup hb ha x) (le_absSup hb ha y)))
    (fun r x => absSup_le_of_forall h0 fun a ha => by
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ r,← mul_sum,abs_mul,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_absSup hb ha x) (abs_nonneg r))

@[simp] theorem absSupSeminorm_apply (h0 : 0 ∈ A) (hb : Bornology.IsBounded A)
    (g : Fin n → ℝ) : absSupSeminorm h0 hb g = absSup A g := rfl

theorem continuous_absSup (h0 : 0 ∈ A) (hb : Bornology.IsBounded A) :
    Continuous (absSup A) := by
  obtain ⟨C,hc⟩ := hb.exists_norm_le
  change Continuous (absSupSeminorm h0 hb)
  apply Seminorm.continuous (r := 1)
  have ho : IsOpen {g : Fin n → ℝ | C * (∑ i, |g i|) < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  refine Filter.mem_of_superset (ho.mem_nhds (show (0 : Fin n → ℝ) ∈ _ by simp)) ?_
  intro x hx
  exact (absSupSeminorm h0 hb).mem_ball_zero.mpr
    ((absSup_le_of_forall h0 (fun _ ha => coeff_envelope (hc _ ha) x)).trans_lt hx)


theorem absSup_eq_max (h0 : 0 ∈ A) (hb : Bornology.IsBounded A) (g : Fin n → ℝ) :
    absSup A g = max (supProcess A g) (supProcess A (-g)) := by
  let : Nonempty A := ⟨⟨0,h0⟩⟩
  apply le_antisymm
  · refine absSup_le_of_forall h0 fun a ha => ?_
    have hn := le_supProcess hb ha (-g)
    simp only [Pi.neg_apply,mul_neg,sum_neg_distrib] at hn
    rw [abs_eq_max_neg]
    exact max_le_max (le_supProcess hb ha g) hn
  · refine max_le (ciSup_le fun a => ?_) (ciSup_le fun a => ?_)
    · exact (le_abs_self _).trans (le_absSup hb a.property g)
    · simp only [Pi.neg_apply,mul_neg,sum_neg_distrib]
      exact (neg_le_abs _).trans (le_absSup hb a.property g)

theorem absSup_le_add (h0 : 0 ∈ A) (hb : Bornology.IsBounded A) (g : Fin n → ℝ) :
    absSup A g ≤ supProcess A g + supProcess A (-g) := by
  rw [absSup_eq_max h0 hb]
  exact max_le (le_add_of_nonneg_right (supProcess_nonneg h0 hb _))
    (le_add_of_nonneg_left (supProcess_nonneg h0 hb _))

theorem neg_preserving (n : ℕ) :
    MeasurePreserving (fun x : Fin n → ℝ => -x) (Body.law n) (Body.law n) := by
  refine measurePreserving_pi _ _ (f := fun (_ : Fin n) (x : ℝ) => -x) ?_
  exact fun _ => ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩

theorem absSup_bound (h0 : 0 ∈ A) (hb : Bornology.IsBounded A)
    (hi : Integrable (supProcess A) (Body.law n))
    (he : (∫ g, supProcess A g ∂Body.law n) ≤ B) :
    Integrable (absSup A) (Body.law n) ∧ (∫ g, absSup A g ∂Body.law n) ≤ 2*B := by
  have hp := neg_preserving n
  have hn : Integrable (fun g => supProcess A (-g)) (Body.law n) :=
    (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hne : (∫ g, supProcess A (-g) ∂Body.law n) = ∫ g, supProcess A g ∂Body.law n := by
    have hm := integral_map hp.measurable.aemeasurable (f := supProcess A)
      (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
    rw [hp.map_eq] at hm
    exact hm.symm
  have ha : Integrable (absSup A) (Body.law n) := by
    simp_rw [show absSup A = (supProcess A ⊔ (fun g => supProcess A (-g))) from
      funext (absSup_eq_max h0 hb)]
    exact hi.sup hn
  refine ⟨ha,(integral_mono ha (hi.add hn) (absSup_le_add h0 hb)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hn,hne,two_mul]
  exact add_le_add he he

theorem abs_dense_bound (h0 : 0 ∈ A) (hb : Bornology.IsBounded A)
    (h : ∀ {k : ℕ} (hk : 0 < k) (a : Fin k → Fin n → ℝ), (∀ i, a i ∈ A) →
      (∫ g, maximum hk (process a g) ∂Body.law n) ≤ B) :
    Integrable (absSup A) (Body.law n) ∧ (∫ g, absSup A g ∂Body.law n) ≤ 2*B := by
  obtain ⟨hi,he⟩ := dense_bound h0 hb h
  exact absSup_bound h0 hb hi he


theorem bounded_of_length (h : ∀ a ∈ A, length a ≤ K) : Bornology.IsBounded A := by
  refine bounded_coeffs K fun a ha i => le_trans ?_ (h a ha)
  apply le_of_sq_le_sq _ (length_nn _)
  rw [sq_abs,length_sq]
  exact single_le_sum (f := fun i => a i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # Section 4, page 8. Recovering the supremum in (19)

Each outgoing test gives a positive radius and a test of size one.
Conversely, every such pair is realized by scaling the vector and
a factor of the covariance. The extra index represents zero. -/
noncomputable section
namespace Slicing.Paper.Gauss
open Finset Matrix Slicing.Frame
variable {k m n : ℕ}

theorem UnitTest.rescale (u : UnitTest m) {r : ℝ} (hr : 0 < r) :
    ∃ (D : Fin m → ℝ) (S : Cov m), S.PosSemidef ∧
      0 < (∑ i, D i ^ 2) + S.trace ∧ Real.sqrt ((∑ i, D i ^ 2) + S.trace) = r ∧
      ∀ v : Fin m → ℝ, (v ⬝ᵥ D, Real.sqrt (quad S v)) = r • u.z v := by
  let D := fun i => r*u.D i
  let U := fun i h => r*u.U i h
  have he : (∑ i, D i ^ 2) + (gram U).trace = r^2 := by
    simp only [D,U,gram_trace,mul_pow,← mul_sum,← mul_add,u.size,mul_one]
  refine ⟨D,gram U,gram_psd _,by rw [he]; positivity,by rw [he,Real.sqrt_sq hr.le],?_⟩
  intro v
  apply Prod.ext
  · simp only [D,UnitTest.z,Prod.smul_fst,smul_eq_mul,dotProduct,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have hh (h) : (∑ i, v i * U i h) = r * (∑ i, v i * u.U i h) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by unfold U; ring
    simp only [UnitTest.z,Prod.smul_snd,smul_eq_mul,gram_quad,hh,mul_pow,← mul_sum]
    rw [Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le]

variable (F : ℝ × ℝ → ℝ) (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ)
  (M : Fin k → Fin n → ℝ) (g : Fin n → ℝ)

def scalarValue (D : Fin m → ℝ) (S : Cov m) :=
  |∑ j, σ j * (∑ l, M j l * g l) * F (v j ⬝ᵥ D, Real.sqrt (quad S (v j)))| /
    Real.sqrt ((∑ i, D i ^ 2) + S.trace)

def scalarSup := sSup (insert 0 {y : ℝ | ∃ (D : Fin m → ℝ) (S : Cov m), S.PosSemidef ∧
  0 < (∑ i, D i ^ 2) + S.trace ∧ y = scalarValue F v σ M g D S})

theorem scalarValue_eq {D : Fin m → ℝ} {S : Cov m} {r : ℝ} (hr : 0 < r)
    (hn : Real.sqrt ((∑ i, D i ^ 2) + S.trace) = r) (u : UnitTest m)
    (hu : ∀ a : Fin m → ℝ, (a ⬝ᵥ D, Real.sqrt (quad S a)) = r • u.z a) :
    scalarValue F v σ M g D S = |∑ l, coeff F v σ M r u l * g l| := by
  unfold scalarValue
  conv_lhs => rhs; rw [hn,← abs_of_pos hr]
  rw [← abs_div]
  apply congrArg abs
  simp only [hu,coeff,scaled,mul_sum,sum_mul,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
  ring

/-- Equality of the two sets of attained values. In particular no regularity
or boundedness assumptions on F are needed for the change of variables. -/
theorem scalar_range_eq :
    insert 0 {y : ℝ | ∃ (D : Fin m → ℝ) (S : Cov m), S.PosSemidef ∧
        0 < (∑ i, D i ^ 2) + S.trace ∧ y = scalarValue F v σ M g D S} =
      Set.range (fun a : coeffSet F v σ M => |∑ l, a.val l * g l|) := by
  ext y
  constructor
  · rintro (rfl|⟨D,S,hs,hN,rfl⟩)
    · exact ⟨⟨0,zero_mem_coeffSet F v σ M⟩,by simp⟩
    obtain ⟨u,hu⟩ := normalize D hs hN
    let r := Real.sqrt ((∑ i, D i ^ 2) + S.trace)
    have hr : 0 < r := Real.sqrt_pos.mpr hN
    exact ⟨⟨coeff F v σ M r u, some (r,u),hr,rfl⟩,
      (scalarValue_eq F v σ M g hr rfl u hu).symm⟩
  · rintro ⟨⟨a,ha⟩,rfl⟩
    obtain ⟨x,hx,rfl⟩ := ha
    rcases x with _|⟨r,u⟩
    · exact Or.inl (by simp [Index.row])
    · change 0 < r at hx
      obtain ⟨D,S,hs,hN,hr,hu⟩ := u.rescale hx
      exact Or.inr ⟨D,S,hs,hN,(scalarValue_eq F v σ M g hx hr u hu).symm⟩

theorem scalarSup_eq : scalarSup F v σ M g = absSup (coeffSet F v σ M) g :=
  congrArg sSup (scalar_range_eq F v σ M g)

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # §4, page 8. The supremum in equation (19)
The integrand ranges over all positive-size tests with positive
semidefinite covariance. The outside absolute value is included. -/
noncomputable section
namespace Slicing.Paper.Gauss.ScalarTest
open Finset MeasureTheory
open scoped NNReal
variable {m n k : ℕ} {u0 : ℝ} {C : ℝ≥0} {F : ℝ × ℝ → ℝ}
  (h : ScalarTest F C)
  (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) (M : Fin k → Fin n → ℝ)
  (hu : 0 ≤ u0)
  (hM : ∀ a : Fin k → ℝ, (∑ l, (∑ j, M j l*a j)^2) ≤ u0^2 * ∑ j, a j^2)
include h hu hM

theorem eq19 :
    Integrable (scalarSup F v σ M) (Body.law n) ∧
    (∫ g, scalarSup F v σ M g ∂Body.law n) ≤ scalarConstant C*u0*Real.sqrt (B1 v σ) := by
  obtain ⟨hi,he⟩ := h.one_sided v σ M hu hM
  have hb := h.coeffSet_bounded v σ M hM
  rw [show scalarSup F v σ M = absSup (coeffSet F v σ M) from funext (scalarSup_eq _ _ _ _)]
  obtain ⟨hi',he'⟩ := absSup_bound (zero_mem_coeffSet _ _ _ _) hb hi he
  exact ⟨hi',he'.trans_eq (by ring)⟩

theorem eq19_seminorm :
    ∃ H : Seminorm ℝ (Fin n → ℝ), Continuous H ∧
      (∀ g, H g = scalarSup F v σ M g) ∧
      ∀ g, H g ≤ scalarConstant C*u0*Real.sqrt (B1 v σ)*length g := by
  have hb := h.coeffSet_bounded v σ M hM
  have hz := zero_mem_coeffSet F v σ M
  refine ⟨absSupSeminorm hz hb,continuous_absSup hz hb,
    fun g => (scalarSup_eq _ _ _ _ _).symm,fun g => absSup_le_length hz ?_ g⟩
  rintro _ ⟨x,hx,rfl⟩
  have hc : 4*(C:ℝ) ≤ scalarConstant C := by
    unfold scalarConstant
    have hp := Body.meanAbs_pos
    exact le_mul_of_one_le_right (by positivity) (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  have hB := B1_nonneg v σ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc hu) (Real.sqrt_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [length_sq,mul_pow,Real.sq_sqrt hB]
  refine (h.row_norm_le v σ M hM hx).trans ?_
  linarith only [show 0 ≤ (C:ℝ)^2*u0^2*B1 v σ by positivity]

end Slicing.Paper.Gauss.ScalarTest
end
end

@[expose] public section

/-! # §9.1. Signing before the outgoing test

The first correction component may contain the entire initial and
heavy direct sum. A fixed projection matches rows in its range.
The lift matches the remaining large tests in every required
component, including the two components at scale one.
-/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Lift OrderData
open Slicing.Body (signingConstant signingConstant_pos)
open scoped RealInnerProductSpace Pointwise Classical
variable {n m k b a r : ℕ} {ι : Type*} {o : OrderData n m k}
  {s : MaxInput n m k ι} {C μ : ℝ} {J : Finset (Fin m)}

namespace LateSign

def row (U : Matrix (Fin m) (Fin b) ℝ) (c : Fin m → ℝ) : X b :=
  WithLp.toLp 2 (c ᵥ* U)

theorem row_eval (U : Matrix (Fin m) (Fin b) ℝ) (c : Fin m → ℝ) (x : X b) :
    ⟪row U c,x⟫ = c ⬝ᵥ (U *ᵥ x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_mulVec,dotProduct_comm]
  simp only [row,WithLp.ofLp_toLp,star_trivial]

variable (p : o.Component → Submodule ℝ (X b))
  (U : o.Component → Matrix (Fin m) (Fin b) ℝ)
  (u : Fin a → o.Component → X b) (x : Fin a → ℝ) (ε : Vertex a)

def fixed (g : o.Component) := proj p (errorVec u x ε) g

def correction (y : o.Component → X b) (g : o.Component) :=
  U g *ᵥ (fixed p u x ε g + y g).ofLp

def raw (g : o.Component) := U g *ᵥ (errorVec u x ε g).ofLp

/-- Rows used for the fixed projection match independently of the test. -/
theorem projected_match (g : o.Component) (c : Fin m → ℝ)
    (hc : row (U g) c ∈ p g) {y : o.Component → X b} (hy : proj p y = 0) :
    c ⬝ᵥ (U g *ᵥ (fixed p u x ε g).ofLp) = c ⬝ᵥ raw U u x ε g ∧
    c ⬝ᵥ (U g *ᵥ (y g).ofLp) = 0 := by
  have he : (p g).starProjection (y g) = 0 := congrFun hy g
  have hf : (p g).starProjection (row (U g) c) = row (U g) c :=
    Submodule.starProjection_eq_self_iff.mpr hc
  constructor
  · rw [raw,← row_eval,← row_eval,fixed,proj,← Submodule.inner_starProjection_left_eq_right,hf]
  · rw [← row_eval]
    exact calc
      _ = ⟪(p g).starProjection (row (U g) c),y g⟫ := by rw [hf]
      _ = 0 := by rw [Submodule.inner_starProjection_left_eq_right,he,inner_zero_right]

variable (w : Move s.data)

structure Matched (C : ℝ) {d : LogData m k} (t : d.Test) (y : o.Component → X b) : Prop where
  kernel : proj p y = 0
  large : ∀ g, ∀ j ∈ o.candidates (s.nonfalls w) (o.component g),
    1/4 < |(s.d.v j ⬝ᵥ t.D) / w.g j| →
      s.rows.c j ⬝ᵥ correction p U u x ε y g = s.rows.c j ⬝ᵥ raw U u x ε g
  length : ∀ g, ‖y g‖^2 ≤ liftCoeff C s.c₁ * (o.p*F (o.component g)*t.N + o.Q/L n^17)
  total : (∑ g, ‖y g‖^2) ≤ liftCoeff C s.c₁ * (3*o.p*t.N + 6*T n*(o.Q/L n^17))

/-- A single signing provides the lifts for all outgoing tests. The
quantifier on d allows the outgoing data to depend on the signs. -/
theorem simultaneous (hp : o.Prepared C) (ha : o.a ≤ 1/T n) (hC : C*T n ≤ L n)
    (hJ : o.Agrees J s) (hr : s.q.Rows s.rows s.c₁ C μ)
    (hm : o.M ≤ T n) (ha' : 1/L n ≤ o.a)
    (hf : ∀ j ∈ o.recent, 1/L n^80 ≤ o.f j)
    {K A : Set (o.Component → X b)} (hK : Lift.Body K) (hA : Lift.Body A)
    (hsmall : (Lift.law (o.scales.card+1) b).real (res p ⁻¹' K)ᶜ ≤ 1/1000)
    (hother : (Lift.law (o.scales.card+1) b).real Aᶜ ≤ 9/100)
    (B : Fin a → Fin r → ℝ) (c : Fin a → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hb : ∀ i, ∑ j, (B i j)^2 ≤ 1)
    (hu : ∀ i, ∑ g, ‖u i g‖^2 ≤ 1) :
    ∃ ε : Vertex a, (∀ j, |∑ i, (point ε i-x i)*B i j| ≤ signingConstant) ∧
      (∑ i, c i * (point ε i-x i)) ≤ 0 ∧ errorVec u x ε ∈ signingConstant • A ∧
      ∀ (d : LogData m k) (t : d.Test), ∃ y ∈ signingConstant • K,
        Matched p U u x ε w C t y := by
  let v := fun (g : o.Component) j => row (U g) (s.rows.c j)
  obtain ⟨e,he,ho,heA,hl⟩ := Lift.simultaneous p (o.padded v)
    (o.decoder (s.nonfalls w) (o.restrict J) s.c₁) o.lp o.ht rfl hK hA hsmall hother
    (o.component_loss hm) B u x c hx hb hu
  refine ⟨e,he,ho,heA,?_⟩
  intro d t
  obtain ⟨q,_,_,hcover⟩ := simultaneous_lists hp ha hC J hJ hr w t
  obtain ⟨y,hy,hy₀,hmatch,hlen,hzero⟩ := hl q.packed (prefix_of_antitone q.packed_anti)
  have hlength := fun g => q.lift_length hm ha' hf hr.constants.1 g (y g) (hlen g) (hzero g)
  refine ⟨y,hy,hy₀,?_,hlength,o.sum_length hm (liftCoeff_nn hp.pos.le) t.nn y hlength⟩
  intro g j hj hlarge
  have hrow := hcover _ (o.component_mem g) j hj hlarge
  obtain ⟨i,hi,heq⟩ := o.pack_mem (o.candidates_recent _ _ hj) hrow
  have he' := hmatch g i hi
  simp only [padded,heq,ite_true,v,row_eval] at he'
  exact he'

end LateSign
end Slicing.Paper
end
end

@[expose] public section

/-! # §9.1. The joint projection estimate

The squared norms of projected Gaussian blocks have an exponential
moment depending only on the sum of the ranks. Intersect this condition
with the signing body before the candidates or any test are specified.
-/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset MeasureTheory ProbabilityTheory Lift
open scoped RealInnerProductSpace Pointwise
variable {d b : ℕ}

private theorem projected_exp (V : Submodule ℝ (X b)) :
    (∫ x, Real.exp (‖V.starProjection x‖^2/4) ∂stdGaussian (X b)) =
       Real.sqrt 2 ^ Module.finrank ℝ V := by
  rw [← reassemble_gaussian V,integral_map (reassemble_continuous V).measurable.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  have he (x : V × Vᗮ) : ‖V.starProjection (reassemble V x)‖ = ‖x.1‖ := by
    have hh : V.starProjection (reassemble V x) = (x.1 : X b) :=
      Submodule.eq_starProjection_of_mem_orthogonal' x.1.2 x.2.2 rfl
    rw [hh]; rfl
  simp_rw [he]
  rw [integral_fun_fst (fun x : V => Real.exp (‖x‖^2/4)),probReal_univ,one_smul,chi_moment]

variable (p : Fin d → Submodule ℝ (X b))

def totalRank := ∑ g, Module.finrank ℝ (p g)

theorem joint_exp :
    (∫ x, Real.exp ((∑ g, ‖proj p x g‖^2)/4) ∂law d b) = Real.sqrt 2 ^ totalRank p := by
  simp only [law,proj,sum_div,Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun g x => Real.exp (‖(p g).starProjection x‖^2/4))]
  simp only [projected_exp,totalRank,Finset.prod_pow_eq_pow_sum]

def rankBody : Set (Blocks d b) := {x | (∑ g, ‖proj p x g‖^2) ≤ 400*totalRank p}

theorem zero_energy (h : totalRank p = 0) (x : Blocks d b) :
    (∑ g, ‖proj p x g‖^2) = 0 := by
  have hh := (sum_eq_zero_iff_of_nonneg (fun g _ => Nat.zero_le _)).mp
    (show (∑ g, Module.finrank ℝ (p g)) = 0 from h)
  refine sum_eq_zero fun i hi => ?_
  have hi' := Submodule.finrank_eq_zero.mp (hh i hi)
  simp [proj,hi']

theorem rank_body : Lift.Body (rankBody p) := by
  let W := (unpack d b).symm.toContinuousLinearMap.comp (projCLM p)
  have he : rankBody p = W ⁻¹' Metric.closedBall 0 (Real.sqrt (400*totalRank p)) := by
    ext x
    simp only [rankBody,Set.mem_ofPred_eq,Set.mem_preimage,Metric.mem_closedBall,dist_zero_right]
    change _ ↔ ‖(unpack d b).symm (proj p x)‖ ≤ _
    rw [Real.le_sqrt (norm_nonneg _) (by positivity),unpack_norm]
  refine ⟨?_,?_,?_,?_⟩
  · rw [he]; exact Metric.isClosed_closedBall.preimage W.continuous
  · rw [he]; exact (convex_closedBall _ _).linear_preimage W.toLinearMap
  · rw [he]
    intro x hx
    simpa only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right,map_neg,norm_neg] using hx
  · intro x hx
    change (∑ g, ‖proj p x g‖^2) ≤ _
    rcases Nat.eq_zero_or_pos (totalRank p) with hz|hp
    · rw [zero_energy p hz x]; positivity
    · have h : (1:ℝ) ≤ totalRank p := by exact_mod_cast hp
      exact (proj_contractive p x).trans (hx.trans (by linarith only [h]))

theorem rank_loss : (law d b).real (rankBody p)ᶜ ≤ 1/100 := by
  rcases Nat.eq_zero_or_pos (totalRank p) with hz|hp
  · have he : (rankBody p)ᶜ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      apply hx
      change (∑ g, ‖proj p x g‖^2) ≤ _
      rw [zero_energy p hz x]
      positivity
    rw [he,measureReal_empty]; norm_num
  let f := fun x : Blocks d b => Real.exp ((∑ g, ‖proj p x g‖^2)/4)
  have hi : Integrable f (law d b) :=
    Integrable.of_integral_ne_zero (by unfold f; rw [joint_exp]; positivity)
  let R := (totalRank p : ℝ)
  have hR : 1 ≤ R := by unfold R; exact_mod_cast hp
  have hs : (rankBody p)ᶜ ⊆ {x | Real.exp (100*R) ≤ f x} := by
    intro x hx
    have ht : 400*R < (∑ g, ‖proj p x g‖^2) := not_le.mp hx
    exact Real.exp_le_exp.mpr (by linarith only [ht])
  have h₁ := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun x => (show 0 ≤ f x from (Real.exp_pos _).le))) hi (Real.exp (100*R))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (100*R))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hs) (Real.exp_pos _).le).trans
    (h₁.trans ((joint_exp p).trans_le ?_))
  have he : Real.sqrt 2 ≤ Real.exp 1 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩ : Real.sqrt 2 ≤ 1+1).trans
      (Real.add_one_le_exp _)
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) he _).trans ?_
  rw [← Real.exp_nat_mul,mul_one,show 100*R = R + 99*R by ring,Real.exp_add,mul_assoc]
  apply le_mul_of_one_le_right (Real.exp_pos _).le
  linarith only [Real.add_one_le_exp (99*R),hR]

open Matrix OrderData
open Slicing.Body (signingConstant signingConstant_pos)

section
variable {n m k a r : ℕ} {ι : Type*} {o : OrderData n m k}
  {s : MaxInput n m k ι} {C μ : ℝ} {J : Finset (Fin m)}
  (p : o.Component → Submodule ℝ (X b))
  (U : o.Component → Matrix (Fin m) (Fin b) ℝ)
  (u : Fin a → o.Component → X b) (x : Fin a → ℝ) (w : Move s.data)

/-- The fixed part obeys the joint projection estimate. The family
of variable parts can be selected after the signing is fixed. -/
theorem joint (hp : o.Prepared C) (ha : o.a ≤ 1/T n) (hC : C*T n ≤ L n)
    (hJ : o.Agrees J s) (hr : s.q.Rows s.rows s.c₁ C μ)
    (hm : o.M ≤ T n) (ha' : 1/L n ≤ o.a)
    (hf : ∀ j ∈ o.recent, 1/L n^80 ≤ o.f j)
    {K A : Set (o.Component → X b)} (hK : Lift.Body K) (hA : Lift.Body A)
    (hsmall : (Lift.law (o.scales.card+1) b).real (res p ⁻¹' K)ᶜ ≤ 1/1000)
    (hother : (Lift.law (o.scales.card+1) b).real Aᶜ ≤ 8/100)
    (B : Fin a → Fin r → ℝ) (c : Fin a → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hb : ∀ i, ∑ j, (B i j)^2 ≤ 1)
    (hu : ∀ i, ∑ g, ‖u i g‖^2 ≤ 1) :
    ∃ ε : Vertex a, (∀ j, |∑ i, (point ε i-x i)*B i j| ≤ signingConstant) ∧
      (∑ i, c i * (point ε i-x i)) ≤ 0 ∧ errorVec u x ε ∈ signingConstant • A ∧
      (∑ g, ‖fixed p u x ε g‖^2) ≤ 400*signingConstant^2*totalRank p ∧
      ∃ y : ∀ d : LogData m k, d.Test → o.Component → X b,
        ∀ (d : LogData m k) (t : d.Test), y d t ∈ signingConstant • K ∧
          Matched p U u x ε w C t (y d t) := by
  have hl : (Lift.law (o.scales.card+1) b).real (A ∩ rankBody p)ᶜ ≤ 9/100 := by
    rw [Set.compl_inter]
    exact (measureReal_union_le _ _).trans ((add_le_add hother (rank_loss p)).trans (by norm_num))
  obtain ⟨ε,hε,hc,he,hmatch⟩ := simultaneous p U u x w hp ha hC hJ hr hm ha' hf
    hK (hA.inter (rank_body p)) hsmall hl B c hx hb hu
  obtain ⟨z,⟨hz,hrank⟩,hz'⟩ := Set.mem_smul_set.mp he
  choose y hy heq using hmatch
  refine ⟨ε,hε,hc,Set.mem_smul_set.mpr ⟨z,hz,hz'⟩,?_,y,fun d t => ⟨hy d t,heq d t⟩⟩
  simp only [fixed,← hz',proj_smul,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (show (∑ g, ‖proj p z g‖^2) ≤ 400*totalRank p from hrank)
    (sq_nonneg _)).trans_eq (by ring)

end
end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # Section 9.1, page 24. Summing the variable lifts in (57)

The components carry their own dyadic scales. Cancelling the scale
against the bound for the squared lift leaves the number of components
in the displacement estimate. The leakage to heavy rows is bounded by
the preceding-block estimate from (56). -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Matrix Finset
variable {N n k : ℕ} {γ β : Type*} (o : OrderData N n k)
    {D C : ℝ} {d : LogData n k} (t : d.Test)

include o in
theorem T_le_L : T N ≤ L N := by
  exact (le_self_pow₀ o.tg (by decide : (3:ℕ) ≠ 0)).trans o.log_cube

theorem variable_norm (hD : 1 < D) (ha : o.a ≤ 1) (hC : 0 ≤ C)
    {G : Finset γ} {F e : γ → ℝ} {Y : Fin n → ℝ}
    (hg : (G.card:ℝ) ≤ 6*T N) (hf : ∀ i ∈ G, 0 < F i)
    (hf' : ∀ i ∈ G, 1/F i ≤ L N*T N^2)
    (he : ∀ i ∈ G, e i ≤ C*(o.p*F i*t.N + o.Q/L N^17))
    (hy : (∑ i, Y i^2) ≤ ∑ i ∈ G, eta N D^2/(o.p*F i)*e i) :
    o.a*o.p*(∑ i, Y i^2) ≤
      6*C*(T N*eta N D^2*(o.a*o.p*t.N) + o.Q/L N^14) := by
  have hp := o.pp
  have h₁ := o.ap
  have ht := o.tp
  have hl := o.lp
  have hq := o.Q_nn
  have hn := t.nn
  have hT₂ : T N^2 ≤ L N :=
    (pow_le_pow_right₀ o.tg (by decide : 2 ≤ 3)).trans o.log_cube
  have hη := (mul_le_of_le_one_left h₁.le (eta_range o hD).2).trans ha
  have hrest (i : γ) (hi : i ∈ G) : eta N D^2*o.a*(1/F i)*(o.Q/L N^17) ≤ o.Q/L N^15 := by
    have hfi := hf i hi
    have hf₂ : 1/F i ≤ L N^2 :=
      (hf' i hi).trans ((mul_le_mul_of_nonneg_left hT₂ hl.le).trans_eq (sq _).symm)
    have h₀ := (mul_le_of_le_one_left (by positivity : 0 ≤ 1/F i) hη).trans hf₂
    exact (mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ o.Q/L N^17)).trans_eq
      (by field_simp)
  have hterm (i : γ) (hi : i ∈ G) :
      o.a*o.p*(eta N D^2/(o.p*F i)*e i) ≤
        C*(eta N D^2*(o.a*o.p*t.N) + o.Q/L N^15) := by
    have hfi := hf i hi
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (he i hi) (by positivity : 0 ≤ eta N D^2/(o.p*F i)))
      (mul_pos h₁ hp).le).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) (hrest i hi)) hC)
    field_simp
  refine (mul_le_mul_of_nonneg_left hy (mul_pos h₁ hp).le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hg (by positivity :
    0 ≤ C*(eta N D^2*(o.a*o.p*t.N)+o.Q/L N^15))).trans ?_
  have hrest' := (mul_le_mul_of_nonneg_right (T_le_L o)
    (by positivity : 0 ≤ o.Q/L N^15)).trans_eq
    (by field_simp : L N*(o.Q/L N^15) = o.Q/L N^14)
  linarith only [mul_le_mul_of_nonneg_left hrest' hC]

theorem rows_sum (A : Fin k → Fin n → ℝ) (S : Finset (Fin k))
    (I : Finset β) (Y : β → Fin n → ℝ) :
    rows A S (∑ i ∈ I, Y i) ≤ (I.card:ℝ) * ∑ i ∈ I, rows A S (Y i) := by
  unfold rows
  rw [sum_comm (s := I),mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [dotProduct_sum]
  simpa using sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => A j ⬝ᵥ Y i)


theorem variable_heavy (hD : 1 < D) (ha : 1/L N ≤ o.a)
    (hC : 0 ≤ C) {M : ℝ} (hM : 0 ≤ M)
    {A : Fin k → Fin n → ℝ} {I : Finset β} {e : β → ℝ} {Y : β → Fin n → ℝ}
    (hi : (I.card:ℝ) ≤ M*T N)
    (he : (∑ i ∈ I, e i) ≤ C*(o.p*t.N + o.Q/L N^16))
    (hs : ∀ i ∈ I, rows A o.heavy (Y i) ≤ e i/L N^12) :
    rows A o.heavy (∑ i ∈ I, Y i) ≤ M*C*(eta N D^2*(o.a*o.p*t.N) + o.Q/L N^14) := by
  have hl := o.lp
  have ht := o.tp
  have hq := o.Q_nn
  have hn := t.nn
  have hp := o.pp
  have h₀ : T N/L N^12 ≤ 1/L N^2 := by
    refine (div_le_div_of_nonneg_right (T_le_L o) (by positivity : 0 ≤ L N^12)).trans ?_
    field_simp
    exact one_le_pow₀ o.hl
  have h₁ : T N/L N^12 ≤ eta N D^2*o.a := by
    refine h₀.trans ?_
    rw [one_div,← inv_pow,sq]
    exact mul_le_mul (by simpa only [one_div] using (eta_range o hD).1)
      (by simpa only [one_div] using ha) (by positivity) (sq_nonneg _)
  have h₂ : T N/L N^12 * (o.Q/L N^16) ≤ o.Q/L N^14 := by
    have hc := h₀.trans (div_le_self zero_le_one (one_le_pow₀ o.hl))
    exact (mul_le_of_le_one_left (by positivity) hc).trans
      (div_le_div_of_nonneg_left hq (by positivity) (pow_le_pow_right₀ o.hl (by decide)))
  have h₃ := sum_le_sum hs
  rw [← sum_div] at h₃
  have hb := h₃.trans (div_le_div_of_nonneg_right he (by positivity))
  refine (rows_sum A o.heavy I Y).trans ?_
  refine (mul_le_mul hi hb (sum_nonneg fun i _ => rows_nn _ _ _) (by positivity)).trans ?_
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h₁
    (mul_nonneg hp.le hn)) h₂) (mul_nonneg hM hC)
  exact (le_of_eq (by ring : M*T N*(C*(o.p*t.N+o.Q/L N^16)/L N^12) =
    M*C*(T N/L N^12*(o.p*t.N)+T N/L N^12*(o.Q/L N^16)))).trans (h₄.trans_eq (by ring))

/-- The preceding rows use (56), and all other heavy evaluations vanish. -/
theorem heavy_block {A : Fin k → Fin n → ℝ} {Y : Fin n → ℝ}
    {P : Finset (Fin k)} {B : ℝ}
    (hzero : ∀ j ∈ o.heavy, j ∉ P → A j ⬝ᵥ Y = 0)
    (hP : rows A P Y ≤ B) : rows A o.heavy Y ≤ B := by
  have he : rows A o.heavy Y = rows A (o.heavy ∩ P) Y := by
    unfold rows
    exact (sum_subset inter_subset_left (fun j hj h => by
      rw [hzero j hj (fun hp => h (mem_inter.mpr ⟨hj,hp⟩)), zero_pow (by decide)])).symm
  rw [he]
  exact (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)).trans hP

/-- Apply the joint map after the per-component signed-index estimates. -/
theorem variable_scaled (hC : 0 ≤ C) {A : Fin k → Fin n → ℝ} {Y : Fin n → ℝ}
    {e : ℝ} (he : e ≤ C*(o.p*t.N+T N*(o.Q/L N^17)))
    (h57 : scaled o D A Y ≤ 21*e) :
    scaled o D A Y ≤ 21*C*(o.p*t.N + o.Q/L N^16) := by
  have hl := o.lp
  have hq := o.Q_nn
  have h := (mul_le_mul_of_nonneg_right (T_le_L o)
    (by positivity : 0 ≤ o.Q/L N^17)).trans_eq
    (by field_simp : L N*(o.Q/L N^17) = o.Q/L N^16)
  rw [mul_assoc 21]
  exact h57.trans (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hC)) (by norm_num))

theorem fixed_norm {M V : ℝ} (hC : 0 ≤ C)
    {I : Finset β} {r h : β → ℝ} {Y : Fin n → ℝ}
    (hf : (∑ i, (Y i)^2) ≤ C * ∑ i ∈ I, h i*r i)
    (hr : o.a*o.p*(∑ i ∈ I, h i*r i) ≤ M*(eta N D^2*(o.Q+T N*o.a*V))) :
    o.a*o.p*(∑ i, (Y i)^2) ≤ C*M*(eta N D^2*(o.Q+T N*o.a*V)) := by
  refine (mul_le_mul_of_nonneg_left hf (mul_pos o.ap o.pp).le).trans ?_
  rw [mul_left_comm,mul_assoc C]
  exact mul_le_mul_of_nonneg_left hr hC

theorem fixed_scaled {M V : ℝ} (hC : 0 ≤ C)
    {A : Fin k → Fin n → ℝ} {I : Finset β} {r : β → ℝ} {Y : Fin n → ℝ}
    (hf : scaled o D A Y ≤ C * ∑ i ∈ I, r i)
    (hr : (∑ i ∈ I, r i) ≤ M*(Real.sqrt (L N/o.a)*o.Q + T N*V)) :
    scaled o D A Y ≤ C*M*(Real.sqrt (L N/o.a)*o.Q + T N*V) := by
  rw [mul_assoc]
  exact hf.trans (mul_le_mul_of_nonneg_left hr hC)

end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # Section 9.1, page 24. Variable estimates for the frozen maps of (56)–(57)

The map from blocks to components may collect many blocks into the
first component. Its fibers are summed before the dyadic estimate.
The two signings are combined by the squared triangle inequality. -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset Matrix OrderData Correction Slicing.Manuscript.MatrixDrop
variable {N n k m J : ℕ} {D C : ℝ} {d : LogData n k}
    (o : OrderData N n k) (t : d.Test) (f : Correction.Frozen k m n J)
    (w : ℕ → Fin (n+k) → ℝ) (g : ℕ → o.Component)

def liftSum := ∑ i ∈ range (J+1), f.block i *ᵥ w i

def componentSq (b : o.Component) :=
  ∑ i ∈ range (J+1) with g i = b, normSq (w i)

theorem component_total (hm : o.M ≤ T N) (hC : 0 ≤ C)
    (he : ∀ b, componentSq o w g (J := J) b ≤
      C*(o.p*F (o.component b)*t.N + o.Q/L N^17)) :
    (∑ i ∈ range (J+1), normSq (w i)) ≤ 6*C*(o.p*t.N + T N*(o.Q/L N^17)) := by
  have hl := o.lp
  have hp := o.pp
  have hq := o.Q_nn
  have hn := t.nn
  have hh := sum_le_sum (s := univ) (fun b _ => he b)
  unfold componentSq at hh
  rw [Finset.sum_fiberwise,← mul_sum,sum_add_distrib,← sum_mul,← mul_sum,
    sum_const,card_univ,nsmul_eq_mul] at hh
  refine hh.trans ?_
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left o.component_sum hp.le) hn
  have hb := mul_le_mul_of_nonneg_right (o.component_count hm)
    (by positivity : 0 ≤ o.Q/L N^17)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add ha hb) hC,
    show 0 ≤ C*o.p*t.N by positivity]

theorem frozen_norm (hD : 1 < D) (ha : o.a ≤ 1) (hC : 0 ≤ C) (hm : o.M ≤ T N)
    (hs : ∀ i ≤ J, f.h i ≤ eta N D^2 / (o.p*F (o.component (g i))))
    (he : ∀ b, componentSq o w g (J := J) b ≤
      C*(o.p*F (o.component b)*t.N + o.Q/L N^17)) :
    o.a*o.p*(∑ i, (liftSum f w i)^2) ≤
      6*C*(T N*eta N D^2*(o.a*o.p*t.N) + o.Q/L N^14) := by
  refine variable_norm o t hD ha hC (G := univ)
    (F := fun b => F (o.component b)) (e := componentSq o w g (J := J))
    (by rw [card_univ]; exact o.component_count hm)
    (fun _ _ => F_pos _) (fun b _ => o.component_inv hm b) (fun b _ => he b) ?_
  have hh : (∑ i, (liftSum f w i)^2) ≤ ∑ j ∈ range (J+1), f.h j * normSq (w j) := by
    simpa only [liftSum,sq,normSq,dotProduct] using f.eq57 w
  refine hh.trans ?_
  unfold componentSq
  simp only [mul_sum]
  rw [← Finset.sum_fiberwise (range (J+1)) g (fun i => f.h i*normSq (w i))]
  refine sum_le_sum fun b _ => sum_le_sum fun i hi => ?_
  obtain ⟨hai,hgi⟩ := mem_filter.mp hi
  rw [← hgi]
  exact mul_le_mul_of_nonneg_right (hs i (Nat.le_of_lt_succ (mem_range.mp hai))) (normSq_nn _)

theorem frozen_scaled (hD : 1 < D) {A : Fin k → Fin n → ℝ} {Y : Fin n → ℝ}
    (hrow : ∀ j ∈ o.C, ∀ i, f.D j i = A j i / Real.sqrt (o.uSq D j)) :
    scaled o D A Y ≤ normSq (f.D *ᵥ Y) := by
  have he (j : Fin k) (hj : j ∈ o.C) :
      (f.D *ᵥ Y) j = A j ⬝ᵥ Y / Real.sqrt (o.uSq D j) := by
    simp only [mulVec,dotProduct,hrow j hj,div_mul_eq_mul_div,← sum_div]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ o.C)
    (f := fun j => (f.D *ᵥ Y) j * (f.D *ᵥ Y) j) (fun _ _ _ => mul_self_nonneg _))
  refine sum_le_sum fun j hj => ?_
  rw [← sq,he j hj,div_pow,Real.sq_sqrt (scale_pos o hD j).le]

theorem frozen_heavy_block {A : Fin k → Fin n → ℝ} {i : ℕ} (hi : i ≤ J)
    (hs : f.ρ*f.h i ≤ 1/L N^12)
    (hzero : ∀ j ∈ o.heavy, A j ⬝ᵥ (f.block i *ᵥ w i) = 0 ∨ (f.prior i) j = A j) :
    rows A o.heavy (f.block i *ᵥ w i) ≤ normSq (w i)/L N^12 := by
  have hb : normSq (f.prior i *ᵥ (f.block i *ᵥ w i)) ≤ f.ρ*f.h i*normSq (w i) :=
    eq56_preceding f.D (initial i) _ (f.P_psd i hi) (f.hp i hi)
      (f.prev_psd i) (f.P_le i) f.hρ (f.prior_bound i) (w i)
  have he := (mul_le_mul_of_nonneg_right hs (normSq_nn (w i))).trans_eq
    (by ring : 1/L N^12*normSq (w i) = normSq (w i)/L N^12)
  refine le_trans ?_ (hb.trans he)
  let Z := f.prior i *ᵥ (f.block i *ᵥ w i)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ o.heavy)
    (f := fun j => Z j * Z j) (fun _ _ _ => mul_self_nonneg _))
  refine sum_le_sum fun j hj => ?_
  rcases hzero j hj with hz|hz
  · rw [hz,zero_pow (by decide)]
    exact mul_self_nonneg _
  · rw [← hz,sq]
    exact le_rfl

theorem frozen_variable (hD : 1 < D) (ha : 1/L N ≤ o.a) (ha' : o.a ≤ 1)
    (hC : 0 ≤ C) (hm : o.M ≤ T N) {M : ℝ} (hM : 0 ≤ M)
    (hJ : ((J+1:ℕ):ℝ) ≤ M*T N)
    (hs : ∀ i ≤ J, f.h i ≤ eta N D^2 / (o.p*F (o.component (g i))))
    (he : ∀ b, componentSq o w g (J := J) b ≤
      C*(o.p*F (o.component b)*t.N + o.Q/L N^17))
    {A : Fin k → Fin n → ℝ}
    (hrow : ∀ j ∈ o.C, ∀ i, f.D j i = A j i / Real.sqrt (o.uSq D j))
    (hρ : ∀ i ≤ J, f.ρ*f.h i ≤ 1/L N^12)
    (hzero : ∀ i ≤ J, ∀ j ∈ o.heavy, A j ⬝ᵥ (f.block i *ᵥ w i) = 0 ∨ (f.prior i) j = A j) :
    let Yc := liftSum f w
    o.a*o.p*(∑ i, (Yc i)^2) ≤ 6*C*(T N*eta N D^2*(o.a*o.p*t.N) + o.Q/L N^14) ∧
    scaled o D A Yc ≤ 126*C*(o.p*t.N+o.Q/L N^16) ∧
    rows A o.heavy Yc ≤ M*(6*C)*(eta N D^2*(o.a*o.p*t.N)+o.Q/L N^14) := by
  have hh := component_total o t w g hm hC he
  refine ⟨frozen_norm o t f w g hD ha' hC hm hs he,?_,?_⟩
  · rw [show 126*C = 21*(6*C) by ring]
    exact variable_scaled o t (by positivity) hh ((frozen_scaled o f hD hrow).trans (f.eq57_D w))
  · have hl := o.lp
    have h₁ := (mul_le_mul_of_nonneg_right (T_le_L o)
      (div_nonneg o.Q_nn (by positivity : 0 ≤ L N^17))).trans_eq
      (by field_simp : L N*(o.Q/L N^17) = o.Q/L N^16)
    have h₂ := hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁)
      (by positivity : 0 ≤ 6*C))
    refine variable_heavy o t hD ha (by positivity) hM
      (show ((range (J+1)).card:ℝ) ≤ M*T N by rw [card_range]; exact hJ)
      h₂ (Y := fun i => f.block i *ᵥ w i) ?_
    intro i hi
    have hij := Nat.le_of_lt_succ (mem_range.mp hi)
    exact frozen_heavy_block o f w hij (hρ i hij) (hzero i hij)

theorem two_signings {b : ℕ} {u v : o.Component → Lift.X b}
    {w₁ w₂ : ℕ → Fin (n+k) → ℝ}
    (h₁ : ∀ a, componentSq o w₁ g (J := J) a ≤ ‖u a‖^2)
    (h₂ : ∀ a, componentSq o w₂ g (J := J) a ≤ ‖v a‖^2)
    (hu : ∀ a, ‖u a‖^2 ≤ C*(o.p*F (o.component a)*t.N+o.Q/L N^17))
    (hv : ∀ a, ‖v a‖^2 ≤ C*(o.p*F (o.component a)*t.N+o.Q/L N^17))
    (a : o.Component) :
    componentSq o (w₁+w₂) g (J := J) a ≤
      4*C*(o.p*F (o.component a)*t.N+o.Q/L N^17) := by
  have hh : componentSq o (w₁+w₂) g (J := J) a ≤
      2*(componentSq o w₁ g (J := J) a + componentSq o w₂ g (J := J) a) := by
    rw [componentSq,componentSq,componentSq,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    simpa only [Pi.add_apply,sq,normSq,dotProduct] using norm_add (w₁ i) (w₂ i)
  linarith only [hh,h₁ a,h₂ a,hu a,hv a]

end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # §9.1. Grouping the frozen correction maps

Use one block of the padded Euclidean space for each matrix in the
chain, with zeros outside the indicated component. The signed
columns map to the original telescoping difference, and the squared
length of any component lift covers all of its extracted blocks.
-/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Lift Slicing.Manuscript.MatrixDrop
variable {N n m k J : ℕ} (o : OrderData N n k)
  (f : Correction.Frozen k m n J) (g : ℕ → o.Component)

abbrev Width (n k J : ℕ) := (J+1)*(n+k)

def grouped (c : o.Component) : Matrix (Fin n) (Fin (Width n k J)) ℝ :=
  Matrix.of fun i j =>
    let z : Fin (J+1) × Fin (n+k) := finProdFinEquiv.symm j
    if g z.1 = c then f.block z.1 i z.2 else 0

def signedColumns (i : Fin n) (c : o.Component) : X (Width n k J) :=
  WithLp.toLp 2 ((assemble (J+1) (n+k)).symm fun j =>
    if g j = c then WithLp.toLp 2 ((f.columns j).col i) else 0)

def extracted (v : o.Component → X (Width n k J)) (i : ℕ) : Fin (n+k) → ℝ :=
  if hi : i < J+1 then (assemble (J+1) (n+k) (v (g i)).ofLp ⟨i,hi⟩).ofLp else 0

theorem column_energy (i : Fin n) :
    ∑ c, ‖signedColumns o f g i c‖^2 =
      ∑ j ∈ range (J+1), normSq ((f.columns j).col i) := by
  simp only [signedColumns,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,
    assemble_norm]
  rw [sum_comm,sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (g j)]
  · simp only [ite_true,WithLp.ofLp_toLp]
    simp only [normSq,dotProduct,sq]
  · intro c _ h
    simp [Ne.symm h]
  · simp

theorem extracted_energy (v : o.Component → X (Width n k J)) (c : o.Component) :
    LiftEnergy.componentSq o (extracted o g (J := J) (k := k) v) g (J := J) c ≤ ‖v c‖^2 := by
  let y := (assemble (J+1) (n+k)) (v c).ofLp
  have hh : ‖v c‖^2 = ∑ j, ‖y j‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs,y,← assemble_norm,LinearEquiv.symm_apply_apply]
  rw [hh,LiftEnergy.componentSq,sum_filter,sum_range]
  refine sum_le_sum fun j _ => ?_
  by_cases he : g j = c
  · rw [ite_eq_left he,extracted,dite_eq_left j.isLt,he,EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    simp [normSq,dotProduct,y,sq]
  · rw [ite_eq_right he]
    exact sq_nonneg _

theorem grouped_eval (v : o.Component → X (Width n k J)) (c : o.Component) :
    grouped o f g c *ᵥ (v c).ofLp = ∑ j ∈ range (J+1) with g j = c,
      f.block j *ᵥ extracted o g (J := J) (k := k) v j := by
  funext i
  rw [sum_filter,sum_range,Finset.sum_apply]
  change (∑ a, grouped o f g c i a * (v c).ofLp a) = _
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : g j = c
  · simp only [grouped,of_apply,Equiv.symm_apply_apply,ite_true,extracted,
      dite_eq_left j.isLt,he]
    rfl
  · simp only [grouped,of_apply,Equiv.symm_apply_apply,ite_eq_right he,zero_mul,sum_const_zero]
    rfl

theorem grouped_sum (v : o.Component → X (Width n k J)) :
    (∑ c, grouped o f g c *ᵥ (v c).ofLp) =
      LiftEnergy.liftSum f (extracted o g (J := J) (k := k) v) := by
  simp_rw [grouped_eval]
  exact Finset.sum_fiberwise _ g _


theorem extracted_error (x : Fin n → ℝ) (ε : Vertex n) (j : ℕ) (hj : j ≤ J) :
    extracted o g (J := J) (k := k) (errorVec (signedColumns o f g) x ε) j =
      f.columns j *ᵥ (point ε - x) := by
  have hj' : j < J+1 := Nat.lt_succ_of_le hj
  rw [extracted,dite_eq_left hj']
  simp only [errorVec,Finset.sum_apply,Pi.smul_apply,WithLp.ofLp_sum,WithLp.ofLp_smul,
    map_sum,map_smul,signedColumns,LinearEquiv.apply_symm_apply,
    ite_true]
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col,mulVec,dotProduct,Pi.sub_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem grouped_raw (x : Fin n → ℝ) (ε : Vertex n) (c : o.Component) :
    raw (grouped o f g) (signedColumns o f g) x ε c =
      ∑ j ∈ range (J+1) with g j = c, f.P j *ᵥ (point ε - x) := by
  rw [raw,grouped_eval]
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
  rw [extracted_error o f g x ε j hj',mulVec_mulVec,f.maps j hj']

theorem raw_sum (x : Fin n → ℝ) (ε : Vertex n) :
    (∑ c, raw (grouped o f g) (signedColumns o f g) x ε c) =
      (1 - R (f.base J)) *ᵥ (point ε - x) := by
  simp_rw [grouped_raw]
  rw [Finset.sum_fiberwise,← sum_mulVec,f.P_sum]

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §9.1. The component projection is the direct sum of block projections -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Lift
open scoped RealInnerProductSpace
section
variable {d b : ℕ} (p : Fin d → Submodule ℝ (X b))

def productSpace : Submodule ℝ (X (d*b)) where
  carrier := {x | ∀ i, unpack d b x i ∈ p i}
  add_mem' := by
    intro x y hx hy i
    rw [map_add,Pi.add_apply]
    exact (p i).add_mem (hx i) (hy i)
  zero_mem' := by intro i; rw [map_zero,Pi.zero_apply]; exact (p i).zero_mem
  smul_mem' := by
    intro r x hx i
    rw [map_smul,Pi.smul_apply]
    exact (p i).smul_mem _ (hx i)

def productEquiv : productSpace p ≃ₗ[ℝ] (∀ i, p i) where
  toFun x i := ⟨unpack d b x.val i,x.property i⟩
  invFun z := ⟨(unpack d b).symm (fun i => (z i).val),by
    intro i
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (z i).property⟩
  left_inv x := Subtype.ext (ContinuousLinearEquiv.symm_apply_apply _ _)
  right_inv z := by
    apply funext
    intro i
    apply Subtype.ext
    exact congrFun (ContinuousLinearEquiv.apply_symm_apply (unpack d b) (fun j => (z j).val)) i
  map_add' x y := by
    funext i
    apply Subtype.ext
    exact congrFun (map_add (unpack d b) x.val y.val) i
  map_smul' r x := by
    funext i
    apply Subtype.ext
    exact congrFun (map_smul (unpack d b) r x.val) i

theorem product_rank :
    Module.finrank ℝ (productSpace p) = ∑ i, Module.finrank ℝ (p i) :=
  (productEquiv p).finrank_eq.trans (Module.finrank_pi_fintype ℝ)

theorem unpack_inner (x y : X (d*b)) :
    ⟪x,y⟫ = ∑ i, ⟪unpack d b x i,unpack d b y i⟫ := by
  simp only [PiLp.inner_apply]
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  rfl

theorem product_project (x : X (d*b)) (i : Fin d) :
    unpack d b ((productSpace p).starProjection x) i =
      (p i).starProjection (unpack d b x i) := by
  let y := (unpack d b).symm (fun j => (p j).starProjection (unpack d b x j))
  have hy : unpack d b y = fun j => (p j).starProjection (unpack d b x j) :=
    (unpack d b).apply_symm_apply _
  have hm : y ∈ productSpace p := by
    intro j
    rw [hy]
    exact (p j).starProjection_apply_mem _
  have ho : x-y ∈ (productSpace p)ᗮ := by
    apply ((productSpace p).mem_orthogonal' _).mpr
    intro z hz
    rw [unpack_inner,map_sub,hy]
    exact sum_eq_zero fun j _ => Submodule.starProjection_inner_eq_zero _ _ (hz j)
  rw [Submodule.eq_starProjection_of_mem_orthogonal' hm ho (add_sub_cancel y x).symm,hy]

end

variable {N n k J : ℕ} (o : OrderData N n k)
  (g : ℕ → o.Component) (p : ℕ → Submodule ℝ (X (n+k)))

def groupedSpace (J : ℕ) (c : o.Component) : Submodule ℝ (X (Width n k J)) :=
  productSpace (fun i : Fin (J+1) => if g i = c then p i else ⊥)

theorem grouped_rank (J : ℕ) :
    totalRank (groupedSpace o g p J) = ∑ i ∈ range (J+1), Module.finrank ℝ (p i) := by
  unfold totalRank
  trans ∑ c : o.Component, ∑ i : Fin (J+1), Module.finrank ℝ (↥(if g i = c then p i else (⊥ : Submodule ℝ (X (n+k)))))
  · exact sum_congr rfl fun c _ => product_rank (fun i : Fin (J+1) => if g i = c then p i else ⊥)
  rw [sum_comm,sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (g i)]
  · rw [ite_eq_left rfl]
  · intro c _ hn
    rw [ite_eq_right (Ne.symm hn)]
    exact Submodule.finrank_eq_zero.mpr rfl
  · simp

theorem extracted_project (v : o.Component → X (Width n k J)) (i : ℕ) (hi : i ≤ J) :
    extracted o g (proj (groupedSpace o g p J) v) i =
      Correction.proj (p i) *ᵥ extracted o g v i := by
  let j : Fin (J+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  let P := fun l : Fin (J+1) => if g l = g i then p l else ⊥
  have h := product_project P (v (g i)) j
  have hp : P j = p i := by simp [P,j]
  rw [hp] at h
  simp only [extracted,dite_eq_left (Nat.lt_succ_of_le hi)]
  exact congrArg WithLp.ofLp (h.trans
    (Correction.proj_apply (p i) (unpack (J+1) (n+k) (v (g i)) j).ofLp).symm)

theorem extracted_kernel {v : o.Component → X (Width n k J)}
    (hv : proj (groupedSpace o g p J) v = 0) (i : ℕ) (hi : i ≤ J) :
    Correction.proj (p i) *ᵥ extracted o g v i = 0 := by
  rw [← extracted_project o g p v i hi,hv]
  simp [extracted,hi]


open Slicing.Manuscript.MatrixDrop

theorem extracted_fixed {m : ℕ} (f : Correction.Frozen k m n J)
    (x : Fin n → ℝ) (ε : Vertex n) (i : ℕ) (hi : i ≤ J) :
    extracted o g (fixed (groupedSpace o g p J) (signedColumns o f g) x ε) i =
      Correction.proj (p i) *ᵥ (f.columns i *ᵥ (point ε-x)) := by
  have h := extracted_project o g p (errorVec (signedColumns o f g) x ε) i hi
  rw [extracted_error o f g x ε i hi] at h
  exact h

theorem extracted_total (v : o.Component → X (Width n k J)) :
    ∑ i ∈ range (J+1), normSq (extracted o g (J:=J) (k:=k) v i) ≤ ∑ c, ‖v c‖^2 := by
  have h := sum_le_sum (s:=univ) (fun c _ => extracted_energy o g (J:=J) (k:=k) v c)
  unfold LiftEnergy.componentSq at h
  rw [sum_fiberwise] at h
  exact h

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §9.1. The two fixed quadratic bounds in the simultaneous signing

The columns for inactive blocks in a component are zero. Hence the
Frobenius norm of the flattened operator counts each block exactly once.
-/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Lift MeasureTheory Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant)
open Slicing.Manuscript.MatrixDrop.Insertions (frobSq)
open scoped Pointwise
variable {N n m k r d b J : ℕ}

section Matrix
variable (M : Rows r b)

theorem frob_rows : frobSq M = ∑ j, ∑ i, M j i ^2 := by
  simp only [frobSq,normSq,dotProduct,Matrix.col,sq]
  exact sum_comm

theorem frob_matrix_nn : 0 ≤ frobSq M := sum_nonneg fun _ _ => normSq_nn _

theorem matrix_bound (x : Fin b → ℝ) :
    normSq (M *ᵥ x) ≤ frobSq M * normSq x := by
  rw [frob_rows,sum_mul]
  simpa only [normSq,dotProduct,sq,mulVec] using sum_le_sum
    (s:=univ) (fun j _ => sum_mul_sq_le_sq_mul_sq univ (M j) x)

theorem matrix_mean :
    Integrable (fun x => normSq (M *ᵥ x)) (Slicing.Body.law b) ∧
    (∫ x, normSq (M *ᵥ x) ∂Slicing.Body.law b) = frobSq M := by
  have he (x : Fin b → ℝ) : normSq (M *ᵥ x) = ∑ i, (M i ⬝ᵥ x)^2 := by
    simp only [normSq,dotProduct,mulVec,sq]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => (Gauss.dot_second_moment _).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (Gauss.dot_second_moment (M i)).1),frob_rows]
  exact sum_congr rfl fun i _ => (Gauss.dot_second_moment _).2

theorem matrix_tail :
    (Slicing.Body.law b).real {x | 100*frobSq M < normSq (M *ᵥ x)} ≤ 1/100 := by
  have hf := frob_matrix_nn M
  rcases hf.eq_or_lt with hz|hp
  · have he : {x | 100*frobSq M < normSq (M *ᵥ x)} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have h := matrix_bound M x
      exact (not_lt_of_ge (h.trans (by rw [← hz]; simp))) hx
    rw [he,measureReal_empty]
    norm_num
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 100*frobSq M)
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => normSq_nn _)
    (matrix_mean M).1 (100*frobSq M)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)).trans
    (hm.trans ((matrix_mean M).2.trans_le (by linarith)))
  exact fun x hx => (show 100*frobSq M < _ from hx).le

end Matrix

section Block
variable (M : Rows r (d*b))

def matrixBody : Set (Blocks d b) :=
  {v | normSq (M *ᵥ (assemble d b).symm v) ≤ 100*frobSq M}

theorem matrix_body : Lift.Body (matrixBody M) := by
  let A := (toEuclideanLin M).comp (unpack d b).symm.toLinearEquiv.toLinearMap
  have he : matrixBody M = A ⁻¹' Metric.closedBall 0 (Real.sqrt (100*frobSq M)) := by
    ext v
    simp only [matrixBody,Set.mem_ofPred_eq,Set.mem_preimage,Metric.mem_closedBall,dist_zero_right]
    rw [Real.le_sqrt (norm_nonneg _) (mul_nonneg (by norm_num) (frob_matrix_nn M))]
    exact (congrArg (· ≤ 100*frobSq M) (Correction.sq_lp (M *ᵥ (assemble d b).symm v)).symm).to_iff
  refine ⟨?_,?_,?_,?_⟩
  · rw [he]
    exact Metric.isClosed_closedBall.preimage A.continuous_of_finiteDimensional
  · rw [he]
    exact (convex_closedBall _ _).linear_preimage A
  · rw [he]
    intro x hx
    simpa only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right,map_neg,norm_neg] using hx
  · intro v hv
    apply (matrix_bound M _).trans
    rw [mul_comm 100]
    apply mul_le_mul_of_nonneg_left _ (frob_matrix_nn M)
    have h : normSq ((assemble d b).symm v) = ∑ i, ‖v i‖^2 := by
      simpa only [normSq,dotProduct,sq] using assemble_norm v
    rw [h]
    exact hv.trans (by norm_num)

theorem matrix_loss : (law d b).real (matrixBody M)ᶜ ≤ 1/100 := by
  have hm : MeasurableSet (matrixBody M)ᶜ := (matrix_body M).closed.measurableSet.compl
  rw [← (assemble_preserving d b).measureReal_preimage hm.nullMeasurableSet]
  apply le_trans _ (matrix_tail M)
  refine measureReal_mono ?_
  intro x hx
  simpa [matrixBody] using hx

theorem matrix_scaled {v : Blocks d b} (hv : v ∈ signingConstant • matrixBody M) :
    normSq (M *ᵥ (assemble d b).symm v) ≤ 100*signingConstant^2*frobSq M := by
  obtain ⟨x,hx,rfl⟩ := Set.mem_smul_set.mp hv
  rw [map_smul,mulVec_smul,normSq_smul]
  exact (mul_le_mul_of_nonneg_left
    (show normSq (M *ᵥ (assemble d b).symm x) ≤ 100*frobSq M from hx)
    (sq_nonneg signingConstant)).trans_eq (by ring)

end Block


section Flatten
variable (o : OrderData N n k) (g : ℕ → o.Component) (A : ℕ → Rows r (n+k))

def flatten (J : ℕ) : Rows r ((o.scales.card+1)*Width n k J) :=
  Matrix.of fun i t =>
    let u : o.Component × Fin (Width n k J) := finProdFinEquiv.symm t
    let z : Fin (J+1) × Fin (n+k) := finProdFinEquiv.symm u.2
    if g z.1 = u.1 then A z.1 i z.2 else 0

theorem flatten_frob (J : ℕ) :
    frobSq (flatten o g A J) = ∑ j ∈ range (J+1), frobSq (A j) := by
  rw [frobSq,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp (finProdFinEquiv (m:=J+1) (n:=n+k)),
    Fintype.sum_prod_type]
  rw [sum_comm,sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (g i)]
  · simp only [frobSq,normSq,dotProduct,Matrix.col,transpose_apply,flatten,of_apply,
      Equiv.symm_apply_apply,ite_true]
  · intro c _ hc
    simp only [normSq,dotProduct,Matrix.col,transpose_apply,flatten,of_apply,Equiv.symm_apply_apply,ite_eq_right (Ne.symm hc),zero_mul,sum_const_zero]
  · simp

theorem flatten_eval (v : o.Component → X (Width n k J)) :
    flatten o g A J *ᵥ (assemble _ _).symm v =
      ∑ j ∈ range (J+1), A j *ᵥ extracted o g (J:=J) (k:=k) v j := by
  funext i
  rw [sum_range,Finset.sum_apply]
  change (∑ a, flatten o g A J i a * (assemble _ _).symm v a) = _
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp (finProdFinEquiv (m:=J+1) (n:=n+k)),
    Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (g j)]
  · simp only [flatten,of_apply,Equiv.symm_apply_apply,ite_true,assemble_symm_apply,
      extracted,dite_eq_left j.isLt]
    rfl
  · intro c _ hc
    simp only [flatten,of_apply,Equiv.symm_apply_apply,ite_eq_right (Ne.symm hc),zero_mul,sum_const_zero]
  · simp

end Flatten


variable (o : OrderData N n k) (f : Correction.Frozen k m n J) (g : ℕ → o.Component)
  (p : ℕ → Submodule ℝ (X (n+k)))

def frobBody : Set (o.Component → X (Width n k J)) :=
  matrixBody (flatten o g (fun j => f.block j * Correction.proj (p j)) J) ∩
  matrixBody (flatten o g (fun j => f.D * f.block j * Correction.proj (p j)) J)

theorem frob_body : Lift.Body (frobBody o f g p) :=
  (matrix_body _).inter (matrix_body _)

theorem frob_loss : (law (o.scales.card+1) (Width n k J)).real (frobBody o f g p)ᶜ ≤ 2/100 := by
  rw [frobBody,Set.compl_inter]
  exact (measureReal_union_le _ _).trans ((add_le_add (matrix_loss _) (matrix_loss _)).trans
    (by norm_num))

theorem frob_bounds {v : o.Component → X (Width n k J)}
    (hv : v ∈ signingConstant • frobBody o f g p) :
    let z := extracted o g (J:=J) (k:=k) (proj (groupedSpace o g p J) v)
    normSq (LiftEnergy.liftSum f z) ≤
      100*signingConstant^2*∑ j ∈ range (J+1), frobSq (f.block j * Correction.proj (p j)) ∧
    normSq (f.D *ᵥ LiftEnergy.liftSum f z) ≤
      100*signingConstant^2*∑ j ∈ range (J+1), frobSq (f.D * f.block j * Correction.proj (p j)) := by
  obtain ⟨x,⟨hx,hy⟩,he⟩ := Set.mem_smul_set.mp hv
  have h₁ := matrix_scaled (flatten o g (fun j => f.block j * Correction.proj (p j)) J)
    (v:=v) (Set.mem_smul_set.mpr ⟨x,hx,he⟩)
  have h₂ := matrix_scaled (flatten o g (fun j => f.D * f.block j * Correction.proj (p j)) J)
    (v:=v) (Set.mem_smul_set.mpr ⟨x,hy,he⟩)
  rw [flatten_eval,flatten_frob] at h₁ h₂
  dsimp only
  unfold LiftEnergy.liftSum
  rw [mulVec_sum]
  constructor
  · refine le_trans (le_of_eq ?_) h₁
    congr 1
    exact sum_congr rfl fun j hj => by
      rw [extracted_project o g p v j (Nat.le_of_lt_succ (mem_range.mp hj)),mulVec_mulVec]
  · refine le_trans (le_of_eq ?_) h₂
    congr 1
    exact sum_congr rfl fun j hj => by
      rw [extracted_project o g p v j (Nat.le_of_lt_succ (mem_range.mp hj)),
        mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §9.1. The lift and orientation for a signing on an arbitrary subset

Keep the full matrix for the correction. Set the mean equal to the chosen
endpoint off the signed set, so its error vanishes there. The signing itself
uses zero columns there and never needs those means. -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset Lift
open scoped Pointwise
open Slicing.Body (signingConstant)
variable {N n k b r : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}

def fill (S : Finset (Fin n)) (x : Fin n → ℝ) (ε : Vertex n) (i : Fin n) :=
  if i ∈ S then x i else point ε i

def displacement (S : Finset (Fin n)) (x : Fin n → ℝ) (ε : Vertex n) :=
  point ε - fill S x ε

theorem displacement_apply (S : Finset (Fin n)) (x : Fin n → ℝ) (ε : Vertex n) (i) :
    displacement S x ε i = if i ∈ S then point ε i - x i else 0 := by
  by_cases hi : i ∈ S <;> simp [displacement,fill,hi]

/-- The same block map, bodies, orientation and decoder are used on both subsets. -/
structure System (w : Move s.data) (o : OrderData N n k) (J : Finset (Fin n))
    (C μ : ℝ) (b : ℕ) where
  p : o.Component → Submodule ℝ (X b)
  U : o.Component → Matrix (Fin n) (Fin b) ℝ
  u : Fin n → o.Component → X b
  c : Fin n → ℝ
  K : Set (o.Component → X b)
  A : Set (o.Component → X b)
  hp : o.Prepared C
  ha : o.a ≤ 1/T N
  hC : C*T N ≤ L N
  /-- The incoming face can strictly contain the set of coordinates signed here. -/
  hJ : ∃ face, o.Agrees face s
  hr : s.q.Rows s.rows s.c₁ C μ
  hm : o.M ≤ T N
  ha' : 1/L N ≤ o.a
  hf : ∀ j ∈ o.recent, 1/L N^80 ≤ o.f j
  hK : Lift.Body K
  hA : Lift.Body A
  hsmall : (Lift.law (o.scales.card+1) b).real (res p ⁻¹' K)ᶜ ≤ 1/1000
  hother : (Lift.law (o.scales.card+1) b).real Aᶜ ≤ 8/100
  hu : ∀ i ∈ J, ∑ g, ‖u i g‖^2 ≤ 1

namespace System
variable (q : System w o J C μ b)

structure Signed (S : Finset (Fin n)) (x : Fin n → ℝ) (ε : Vertex n) : Prop where
  orient : q.c ⬝ᵥ displacement S x ε ≤ 0
  body : errorVec q.u (fill S x ε) ε ∈ signingConstant • q.A
  length : (∑ g, ‖LateSign.fixed q.p q.u (fill S x ε) ε g‖^2) ≤
    400*signingConstant^2*LateSign.totalRank q.p
  lifts : ∀ (d : LogData n k) (t : d.Test), ∃ y ∈ signingConstant • q.K,
    LateSign.Matched q.p q.U q.u (fill S x ε) ε w C t y

theorem sign {S : Finset (Fin n)} (hS : S ⊆ J) (x : Fin n → ℝ) (hx : ∀ i ∈ S, |x i| ≤ 1)
    (B : Fin r → Fin n → ℝ) (hB : ∀ i ∈ S, ∑ j, (B j i)^2 ≤ 1) :
    ∃ ε, q.Signed S x ε ∧ ∀ j, |B j ⬝ᵥ displacement S x ε| ≤ signingConstant := by
  let z := fun i => if i ∈ S then x i else 0
  let B' := fun i j => if i ∈ S then B j i else 0
  let c := fun i => if i ∈ S then q.c i else 0
  let u := fun i => if i ∈ S then q.u i else 0
  have hz (i) : |z i| ≤ 1 := by
    by_cases hi : i ∈ S
    · simpa [z,hi] using hx i hi
    · simp [z,hi]
  have hb (i) : ∑ j, (B' i j)^2 ≤ 1 := by
    by_cases hi : i ∈ S
    · simpa [B',hi] using hB i hi
    · simp [B',hi]
  have hu (i) : ∑ g, ‖u i g‖^2 ≤ 1 := by
    by_cases hi : i ∈ S
    · simpa [u,hi] using q.hu i (hS hi)
    · simp [u,hi]
  obtain ⟨ε,hε,hc,he,hf,y,hy⟩ := LateSign.joint q.p q.U u z w q.hp q.ha q.hC q.hJ.choose_spec
    q.hr q.hm q.ha' q.hf q.hK q.hA q.hsmall q.hother B' c hz hb hu
  have hm : errorVec u z ε = errorVec q.u (fill S x ε) ε := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [u,z,fill,hi]
  rw [hm] at he
  unfold LateSign.fixed at hf
  rw [hm] at hf
  refine ⟨ε,⟨?_,he,hf,?_⟩,?_⟩
  · refine le_trans (le_of_eq ?_) hc
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [c,z,displacement_apply,hi]
  · intro d t
    obtain ⟨hk,ht⟩ := hy d t
    refine ⟨y d t,hk,ht.kernel,?_,ht.length,ht.total⟩
    intro g j hj h
    have h' := ht.large g j hj h
    unfold LateSign.correction LateSign.raw LateSign.fixed at h' ⊢
    rwa [hm] at h'
  · intro j
    refine le_trans (le_of_eq (congrArg abs ?_)) (hε j)
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [B',z,displacement_apply,hi,mul_comm]

end System
end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9.1. Simultaneous signs and actual block lifts

Choose the signs on any subset of the halted columns, with zero error
elsewhere. Only then quantify over the outgoing test. Both signings
use exactly the same system, including the two Frobenius constraints.
-/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Lift OrderData Reserved Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant)
open Slicing.Manuscript.MatrixDrop.Insertions (frobSq)
open scoped Pointwise
variable {N n m k J r : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {C μ : ℝ} {I S : Finset (Fin n)}
  {f : Correction.Frozen k m n J} {g : ℕ → o.Component}
  {p : ℕ → Submodule ℝ (X (n+k))}

structure Setup (f : Correction.Frozen k m n J) (g : ℕ → o.Component)
    (p : ℕ → Submodule ℝ (X (n+k))) (w : Move s.data) (I : Finset (Fin n)) (C μ : ℝ) where
  c : Fin n → ℝ
  K : Set (o.Component → X (Width n k J))
  A : Set (o.Component → X (Width n k J))
  hp : o.Prepared C
  ha : o.a ≤ 1/T N
  hC : C*T N ≤ L N
  /-- The incoming face can strictly contain the set of coordinates signed here. -/
  hJ : ∃ face, o.Agrees face s
  hr : s.q.Rows s.rows s.c₁ C μ
  hm : o.M ≤ T N
  ha' : 1/L N ≤ o.a
  hf : ∀ j ∈ o.recent, 1/L N^80 ≤ o.f j
  hK : Lift.Body K
  hA : Lift.Body A
  hsmall : (Lift.law (o.scales.card+1) (Width n k J)).real
    (res (groupedSpace o g p J) ⁻¹' K)ᶜ ≤ 1/1000
  hother : (Lift.law (o.scales.card+1) (Width n k J)).real Aᶜ ≤ 6/100
  test : ∀ i ∈ I, f.test i ≤ 1

variable (q : Setup f g p w I C μ)

def system : Reserved.System w o I C μ (Width n k J) where
  p := groupedSpace o g p J
  U := grouped o f g
  u := signedColumns o f g
  c := q.c
  K := q.K
  A := q.A ∩ frobBody o f g p
  hp := q.hp
  ha := q.ha
  hC := q.hC
  hJ := q.hJ
  hr := q.hr
  hm := q.hm
  ha' := q.ha'
  hf := q.hf
  hK := q.hK
  hA := q.hA.inter (frob_body o f g p)
  hsmall := q.hsmall
  hother := by
    rw [Set.compl_inter]
    exact (MeasureTheory.measureReal_union_le _ _).trans
      ((add_le_add q.hother (frob_loss o f g p)).trans (by norm_num))
  hu i hi := by
    rw [column_energy]
    exact (le_add_of_nonneg_left (normSq_nn _)).trans ((f.column_test i).trans (q.test i hi))

def projected (_q : Setup f g p w I C μ) (S : Finset (Fin n)) (x : Fin n → ℝ) (ε : Vertex n) :=
  extracted o g (J:=J) (k:=k)
    (fixed (groupedSpace o g p J) (signedColumns o f g) (fill S x ε) ε)

structure Joint (q : Setup f g p w I C μ) (S : Finset (Fin n)) (x : Fin n → ℝ) (ε : Vertex n) : Prop where
  signed : (system q).Signed S x ε
  body : errorVec (signedColumns o f g) (fill S x ε) ε ∈ signingConstant • q.A
  fixed_total : (∑ i ∈ range (J+1), normSq (projected q S x ε i)) ≤
    400*signingConstant^2*(∑ i ∈ range (J+1), Module.finrank ℝ (p i) : ℕ)
  fixed_frob : normSq (LiftEnergy.liftSum f (projected q S x ε)) ≤
    100*signingConstant^2*∑ j ∈ range (J+1), frobSq (f.block j * Correction.proj (p j))
  fixed_D : normSq (f.D *ᵥ LiftEnergy.liftSum f (projected q S x ε)) ≤
    100*signingConstant^2*∑ j ∈ range (J+1), frobSq (f.D * f.block j * Correction.proj (p j))
  variable_lifts : ∀ (d : LogData n k) (t : d.Test), ∃ y ∈ signingConstant • q.K,
    Matched (groupedSpace o g p J) (grouped o f g) (signedColumns o f g) (fill S x ε) ε w C t y ∧
    let u := extracted o g (J:=J) (k:=k) y
    (∀ i ≤ J, Correction.proj (p i) *ᵥ u i = 0) ∧
    (∀ c, LiftEnergy.componentSq o u g (J:=J) c ≤
      liftCoeff C s.c₁ * (o.p*F (o.component c)*t.N + o.Q/L N^17)) ∧
    (∑ i ∈ range (J+1), normSq (u i)) ≤
      liftCoeff C s.c₁ * (3*o.p*t.N + 6*T N*(o.Q/L N^17))


theorem of_signed {x : Fin n → ℝ} {ε : Vertex n} (hε : (system q).Signed S x ε) :
    Joint q S x ε := by
  let v := errorVec (signedColumns o f g) (fill S x ε) ε
  have h : v ∈ signingConstant • (q.A ∩ frobBody o f g p) := hε.body
  obtain ⟨z,⟨hz,hz'⟩,he⟩ := Set.mem_smul_set.mp h
  have hf := frob_bounds o f g p (v:=v) (Set.mem_smul_set.mpr ⟨z,hz',he⟩)
  refine ⟨hε,Set.mem_smul_set.mpr ⟨z,hz,he⟩,?_,hf.1,hf.2,?_⟩
  · rw [← grouped_rank o g p J]
    exact (extracted_total o g (J:=J) (k:=k) (proj (groupedSpace o g p J) v)).trans hε.length
  · intro d t
    obtain ⟨y,hy,hmatch⟩ := hε.lifts d t
    refine ⟨y,hy,hmatch,extracted_kernel o g p (J:=J) (v:=y) hmatch.kernel,?_,?_⟩
    · exact fun c => (extracted_energy o g (J:=J) (k:=k) y c).trans (hmatch.length c)
    · exact (extracted_total o g (J:=J) (k:=k) y).trans hmatch.total

theorem joint_frob (hS : S ⊆ I) (x : Fin n → ℝ) (hx : ∀ i ∈ S, |x i| ≤ 1)
    (B : Fin r → Fin n → ℝ) (hB : ∀ i ∈ S, ∑ j, (B j i)^2 ≤ 1) :
    ∃ ε, Joint q S x ε ∧ ∀ j, |B j ⬝ᵥ displacement S x ε| ≤ signingConstant := by
  obtain ⟨ε,hε,h⟩ := (system q).sign hS x hx B hB
  exact ⟨ε,of_signed q hε,h⟩

end Slicing.Paper.LateSign
end
end
