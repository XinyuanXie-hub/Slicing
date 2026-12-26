module

public import Slicing.PaperChi
public import Slicing.PaperSeparation

@[expose] public section

/-! # §4, page 8. One Gaussian block conditional on its projection

The bad fibers over projections of small norm have mass at most exp(-t)
by separation. The remaining projections have mass at most exp(-t) by
the squared-norm bound. -/
noncomputable section
namespace Slicing.Paper.Lift
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (V : Submodule ℝ E)
  {A : Set E} {t R : ℝ}

def reassemble (x : V × Vᗮ) : E := (x.1 : E) + (x.2 : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem reassemble_continuous : Continuous (reassemble V) := by
  unfold reassemble
  fun_prop

theorem reassemble_gaussian :
    ((stdGaussian V).prod (stdGaussian Vᗮ)).map (reassemble V) = stdGaussian E := by
  apply Measure.ext_of_charFun
  funext z
  calc
    _ = charFun (stdGaussian V) (V.orthogonalProjectionOnto z) *
        charFun (stdGaussian Vᗮ) (Vᗮ.orthogonalProjectionOnto z) := by
      rw [charFun_apply,integral_map (reassemble_continuous V).measurable.aemeasurable
        (Measurable.aestronglyMeasurable (by fun_prop)),charFun_apply,charFun_apply,
        ← integral_prod_mul]
      simp only [reassemble,inner_add_left,Complex.ofReal_add,add_mul,Complex.exp_add,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    _ = _ := by
      rw [charFun_stdGaussian,charFun_stdGaussian,charFun_stdGaussian,← Complex.exp_add,
        ← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_pow,
        V.norm_sq_eq_add_norm_sq_projection z,Complex.ofReal_add]
      congr 1
      ring

def badFiber (A : Set E) (R : ℝ) : Set E :=
  {x | x ∈ A ∧ ¬∃ y ∈ A, V.starProjection y = V.starProjection x ∧ ‖y‖ ≤ R}

theorem measurable_badFiber (hc : IsClosed A) : MeasurableSet (badFiber V A R) := by
  have he : badFiber V A R =
      A \ V.starProjection ⁻¹' (V.starProjection '' (A ∩ Metric.closedBall 0 R)) := by
    ext x
    simp only [badFiber,Set.mem_ofPred_eq,Set.mem_sdiff,Set.mem_preimage,Set.mem_image,
      Set.mem_inter_iff,Metric.mem_closedBall,dist_zero_right]
    grind
  rw [he]
  have hk := ((isCompact_closedBall (0:E) R).inter_left hc).image V.starProjection.continuous
  exact hc.measurableSet.diff (V.starProjection.continuous.measurable hk.isClosed.measurableSet)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem section_convex (hv : Convex ℝ A) (x : V) :
    Convex ℝ {y : Vᗮ | (x:E) + (y:E) ∈ A} := by
  intro y hy z hz a b ha hb hab
  change (x:E) + (↑(a • y + b • z) : E) ∈ A
  have h := hv (x := (x:E) + (y:E)) hy (y := (x:E) + (z:E)) hz ha hb hab
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at h
  exact h

theorem small_section (hc : IsClosed A) (hv : Convex ℝ A) (ht : 0 ≤ t)
    (hr : Real.sqrt (10*t) ≤ R) (x : V) (hx : ‖x‖^2 ≤ 8*t) :
    (stdGaussian Vᗮ).real {y : Vᗮ | (x:E) + (y:E) ∈ badFiber V A R} ≤ Real.exp (-t) := by
  by_contra! h
  let S := {y : Vᗮ | (x:E) + (y:E) ∈ A}
  have hS : IsClosed S := hc.preimage
    (show Continuous (fun y : Vᗮ => (x:E) + (y:E)) by fun_prop)
  have hμ : Real.exp (-t) ≤ (stdGaussian Vᗮ).real S :=
    h.le.trans (measureReal_mono (fun _ hy => hy.1))
  obtain ⟨z,hz,hn⟩ := separation_sq hS (section_convex V hv x) ht hμ
  have he : ‖(x:E) + (z:E)‖^2 = ‖x‖^2 + ‖z‖^2 := by
    simp only [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      ((V.mem_orthogonal _).mp z.2 _ x.2)
  have hn' := ((Real.le_sqrt (norm_nonneg ((x:E) + (z:E))) (by positivity : 0 ≤ 10*t)).mpr
    (by linarith only [he,hn,hx])).trans hr
  have hp (y : Vᗮ) : V.starProjection ((x:E) + (y:E)) = (x:E) :=
    Submodule.eq_starProjection_of_mem_orthogonal' x.2 y.2 rfl
  have hem : {y : Vᗮ | (x:E) + (y:E) ∈ badFiber V A R} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro y hy
    exact hy.2 ⟨_,hz,(hp z).trans (hp y).symm,hn'⟩
  rw [hem,measureReal_empty] at h
  exact (Real.exp_pos _).not_gt h


theorem prod_section_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (X × Y)} {b : ℝ} (hs : MeasurableSet S) (hb : 0 ≤ b)
    (h : ∀ x, ν.real (Prod.mk x ⁻¹' S) ≤ b) :
    (μ.prod ν).real S ≤ b := by
  rw [Measure.real,Measure.prod_apply hs]
  apply ENNReal.toReal_le_of_le_ofReal hb
  calc
    _ ≤ ∫⁻ _ : X, ENNReal.ofReal b ∂μ := lintegral_mono fun x =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top ν _) hb).mpr (h x)
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

theorem fiber (hc : IsClosed A) (hv : Convex ℝ A) (ht : (Module.finrank ℝ V : ℝ) ≤ t)
    (hr : Real.sqrt (10*t) ≤ R) :
    (stdGaussian E).real (badFiber V A R) ≤ 2*Real.exp (-t) := by
  let B := reassemble V ⁻¹' badFiber V A R
  let H := {x : V | 8*t < ‖x‖^2}
  let S := B ∩ {z : V × Vᗮ | ‖z.1‖^2 ≤ 8*t}
  have hc' : MeasurableSet (badFiber V A R) := measurable_badFiber V hc
  have hS : MeasurableSet S := ((reassemble_continuous V).measurable hc').inter
    (measurableSet_le (by fun_prop) measurable_const)
  have hs : B ⊆ (H ×ˢ Set.univ) ∪ S := by
    intro z hz
    rcases lt_or_ge (8*t) (‖z.1‖^2) with h|h
    · exact Or.inl ⟨h,Set.mem_univ _⟩
    · exact Or.inr ⟨hz,h⟩
  rw [← reassemble_gaussian V,map_measureReal_apply (reassemble_continuous V).measurable hc',
    two_mul]
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add ?_ (prod_section_bound hS (Real.exp_pos _).le ?_)))
  · rw [Measure.real,Measure.prod_prod,measure_univ,mul_one]
    exact chi_tail V ht
  · intro x
    by_cases hx : ‖x‖^2 ≤ 8*t
    · exact (measureReal_mono (fun _ hy => hy.1)).trans
        (small_section V hc hv ((Nat.cast_nonneg _).trans ht) hr x hx)
    · have hem : Prod.mk x ⁻¹' S = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hy => hx hy.2
      rw [hem,measureReal_empty]
      exact (Real.exp_pos _).le

end Slicing.Paper.Lift
