module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

/-! # Section 4, page 8. A point of small norm in a Gaussian section

Project the origin onto the closed convex section. Its nearest point x
determines a supporting half-space with Gaussian measure at most
exp(-‖x‖²/2). This formulation applies on an orthogonal complement,
including one of dimension zero. -/
noncomputable section
namespace Slicing.Paper.Lift
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem linear_mgf (L : StrongDual ℝ E) (a : ℝ) :
    mgf L (stdGaussian E) a = Real.exp (‖L‖^2*a^2/2) := by
  have h : HasLaw L (gaussianReal 0 (‖L‖^2).toNNReal) (stdGaussian E) := by
    refine ⟨L.continuous.aemeasurable,?_⟩
    rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian]
  rw [mgf_gaussianReal h,Real.coe_toNNReal _ (sq_nonneg _),zero_mul,zero_add]

theorem linear_tail (L : StrongDual ℝ E) (u : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (stdGaussian E).real {y | u ≤ L y} ≤ Real.exp (-a*u + ‖L‖^2*a^2/2) := by
  have h : 0 < mgf L (stdGaussian E) a := (linear_mgf L a).symm ▸ Real.exp_pos _
  refine (measure_ge_le_exp_mul_mgf u ha (mgf_pos_iff.mp h)).trans_eq ?_
  rw [linear_mgf,Real.exp_add]

theorem halfspace (x : E) :
    (stdGaussian E).real {y | ‖x‖^2 ≤ ⟪x,y⟫} ≤ Real.exp (-‖x‖^2/2) := by
  refine (linear_tail (innerSL ℝ x) (‖x‖^2) zero_le_one).trans_eq ?_
  rw [innerSL_apply_norm]
  congr 1
  ring

variable {K : Set E} {t : ℝ}

theorem separation (hc : IsClosed K) (hv : Convex ℝ K) (ht : 0 ≤ t)
    (hμ : Real.exp (-t) ≤ (stdGaussian E).real K) : ∃ x ∈ K, ‖x‖ ≤ Real.sqrt (2*t) := by
  have hne : K.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h,measureReal_empty] at hμ
    exact (Real.exp_pos _).not_ge hμ
  obtain ⟨x,hx,he⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hv 0
  have hs : K ⊆ {y | ‖x‖^2 ≤ ⟪x,y⟫} := by
    intro y hy
    have h := (norm_eq_iInf_iff_real_inner_le_zero hv hx).mp he y hy
    rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at h
    exact sub_nonneg.mp (neg_nonpos.mp h)
  have h := Real.exp_le_exp.mp (hμ.trans ((measureReal_mono hs).trans (halfspace x)))
  refine ⟨x,hx,(Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ?_⟩
  linarith only [h]

theorem separation_sq (hc : IsClosed K) (hv : Convex ℝ K) (ht : 0 ≤ t)
    (hμ : Real.exp (-t) ≤ (stdGaussian E).real K) : ∃ x ∈ K, ‖x‖^2 ≤ 2*t := by
  obtain ⟨x,hx,hs⟩ := separation hc hv ht hμ
  exact ⟨x,hx,(Real.le_sqrt (norm_nonneg _) (by positivity)).mp hs⟩

end Slicing.Paper.Lift
