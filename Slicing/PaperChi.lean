module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

/-! # §4, page 8. Tail of the squared Gaussian projection norm

The exponential moment at 1/4 factors in an orthonormal basis. In
one dimension the tilted density is √2 times the variance-two density. -/
noncomputable section
namespace Slicing.Paper.Lift
open MeasureTheory ProbabilityTheory Finset

private theorem tilted_density (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (x^2/4) =
      Real.sqrt 2 * gaussianPDFReal 0 2 x := by
  simp only [gaussianPDFReal,NNReal.coe_one,NNReal.coe_ofNat,sub_zero,mul_one]
  rw [mul_assoc,← Real.exp_add,show -x^2/2 + x^2/4 = -x^2/(2*2) by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi)]
  field_simp

theorem chi_scalar :
    (∫ x : ℝ, Real.exp (x^2/4) ∂gaussianReal 0 1) = Real.sqrt 2 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul,tilted_density,integral_const_mul,
    integral_gaussianPDFReal_eq_one _ (by norm_num : (2:NNReal) ≠ 0),mul_one]

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem chi_moment :
    (∫ x : E, Real.exp (‖x‖^2/4) ∂stdGaussian E) =
      Real.sqrt 2 ^ Module.finrank ℝ E := by
  have he (x : Fin (Module.finrank ℝ E) → ℝ) :
      ‖∑ i, x i • stdOrthonormalBasis ℝ E i‖^2 = ∑ i, (x i)^2 := by
    rw [← real_inner_self_eq_norm_sq,(stdOrthonormalBasis ℝ E).orthonormal.inner_sum]
    simp [sq]
  rw [stdGaussian,integral_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [he,sum_div,Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (x^2/4)),chi_scalar,
    Fintype.card_fin]

theorem chi_tail {t : ℝ} (ht : (Module.finrank ℝ E : ℝ) ≤ t) :
    (stdGaussian E).real {x | 8*t < ‖x‖^2} ≤ Real.exp (-t) := by
  let g (x : E) := Real.exp (‖x‖^2/4)
  have hm : (∫ x, g x ∂stdGaussian E) = Real.sqrt 2 ^ Module.finrank ℝ E := chi_moment E
  have hi : Integrable g (stdGaussian E) := Integrable.of_integral_ne_zero (by rw [hm]; positivity)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x =>
    (show 0 ≤ g x from (Real.exp_pos _).le)) hi (Real.exp (2*t))
  have hs : {x : E | 8*t < ‖x‖^2} ⊆ {x | Real.exp (2*t) ≤ g x} := by
    intro x hx
    exact Real.exp_le_exp.mpr (by linarith only [show 8*t < ‖x‖^2 from hx])
  have h₂ : Real.sqrt 2 ≤ Real.exp 1 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩ : Real.sqrt 2 ≤ 1+1).trans
      (Real.add_one_le_exp _)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (2*t))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hs) (Real.exp_pos _).le).trans
    (hmarkov.trans (hm.trans_le ?_))
  rw [← Real.exp_add,show 2*t + -t = t by ring]
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂ _).trans
    (by rw [← Real.exp_nat_mul,mul_one]; exact Real.exp_le_exp.mpr ht)

end Slicing.Paper.Lift
