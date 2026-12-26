module

public import Slicing.FrameStep
public import Slicing.Move

@[expose] public section

/-!
# Exceptional logarithms versus the baseline, §5 (21)

Test the actual baseline with (Y Yᵀ + S) / M. Completing a square gives
the factor M + 1, improving the bound 2M. At M = L^14 the resulting trace
coefficient is at most p / L^8 when the baseline price is at most p L^6.
-/

noncomputable section
namespace Slicing.Allowance
open Matrix Finset Slicing.Frame
variable {n k : ℕ}

def exceptionalSum (x : Allowance n k) (Y : Fin n → ℝ) (S : Cov n) : ℝ :=
  ∑ j ∈ x.exceptional, Real.log ((x.test.value j + x.test.normal j ⬝ᵥ Y)^2 +
    quad S (x.test.normal j) + x.test.eps^2)

def ordinaryAtZero (x : Allowance n k) : ℝ :=
  ∑ j ∈ univ \ x.exceptional, Real.log ((x.test.value j)^2 + x.test.eps^2)

/-- The original zero-covariance ordinary rows are retained in the
baseline objective. -/
theorem baseline_payoff (x : Allowance n k) (U : Fin n → Fin n → ℝ) :
    x.baseline.payoff 0 U = x.ordinaryAtZero + x.exceptionalSum 0 (gram U)
      - x.basePrice * (gram U).trace := by
  rw [LogTest.payoff_eq_objective]
  unfold Slicing.Frame.objective
  simp only [baseline, LogTest.offsets, Pi.zero_apply, mul_zero, sum_const_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero]
  rw [← sum_sdiff (subset_univ x.exceptional)]
  congr 2
  · apply sum_congr rfl
    intro j hj
    simp [(mem_sdiff.mp hj).2, quad]
  · apply sum_congr rfl
    intro j hj
    simp only [hj, ite_true, dotProduct_zero, add_zero]
    rw [add_right_comm]

theorem baseline_trial (x : Allowance n k) {Q : Cov n}
    (hq : feasible (fun _ => x.baseCap) Q) :
    x.ordinaryAtZero + x.exceptionalSum 0 Q - x.basePrice * Q.trace ≤ x.baseline.best := by
  obtain ⟨U, rfl⟩ := factor hq.1
  rw [← baseline_payoff]
  apply x.baseline.le_best
  exact fun i => ⟨by simp [baseline], (gram_diag U i).symm.trans_le (hq.2 i)⟩

private theorem shift_le_scaled {M g z v e : ℝ} (hm : 0 < M)
    (hv : 0 ≤ v) (he : 0 < e) :
    Real.log ((g + z)^2 + v + e^2) ≤
      Real.log (g^2 + M⁻¹ * (z^2 + v) + e^2) + Real.log (M+1) := by
  have hf : 0 < g^2 + M⁻¹ * (z^2 + v) + e^2 := by positivity
  have hb : 0 < (g + z)^2 + v + e^2 := by positivity
  rw [← Real.log_mul hf.ne' (by positivity)]
  apply Real.log_le_log hb
  apply le_of_mul_le_mul_left _ hm
  have h : M * (g^2 + M⁻¹ * (z^2 + v) + e^2) = M * g^2 + (z^2 + v) + M * e^2 := by
    rw [mul_add, mul_add, mul_inv_cancel_left₀ hm.ne']
  rw [← mul_assoc, h]
  linarith only [sq_nonneg (M*g-z), hv, sq_nonneg (M*e)]

variable {x : Allowance n k} {Y : Fin n → ℝ} {S : Cov n} {M L : ℝ}

/-- Formula (21) for any positive scale and any covariance satisfying the
scaled diagonal caps. -/
theorem exceptional_upper (hm : 0 < M) (hs : S.PosSemidef)
    (hfit : ∀ i, Y i ^ 2 + S i i ≤ M * x.baseCap) :
    x.ordinaryAtZero + x.exceptionalSum Y S ≤ x.baseline.best +
      (x.exceptional.card : ℝ) * Real.log (M+1) +
      x.basePrice / M * (RealMove.sqLen Y + S.trace) := by
  let Q := M⁻¹ • (vecMulVec Y Y + S)
  have ho : (vecMulVec Y Y).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star Y
  have hq : feasible (fun _ => x.baseCap) Q := by
    refine ⟨(ho.add hs).smul (inv_pos.mpr hm).le, fun i => ?_⟩
    simp only [Q, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, vecMulVec_apply, ← sq]
    exact (inv_mul_le_iff₀ hm).mpr (hfit i)
  have htr : Q.trace = M⁻¹ * (RealMove.sqLen Y + S.trace) := by
    simp only [Q, trace_smul, smul_eq_mul, trace_add, trace_vecMulVec, dotProduct, ← sq,
      RealMove.sqLen]
  have hv (v : Fin n → ℝ) : quad Q v = M⁻¹ * ((v ⬝ᵥ Y)^2 + quad S v) := by
    rw [← outer_quad]
    simp only [Q, quad, smul_mulVec, add_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hsum : x.exceptionalSum Y S ≤
      x.exceptionalSum 0 Q + (x.exceptional.card : ℝ) * Real.log (M+1) := by
    unfold exceptionalSum
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [dotProduct_zero, add_zero, hv]
    exact shift_le_scaled hm (quad_nn hs _) x.test.eps_pos
  have h := x.baseline_trial hq
  rw [htr] at h
  rw [div_eq_mul_inv]
  linarith only [h, hsum]

/-- For an admissible test, the diagonal check reduces to a single
comparison of the radii. -/
theorem exceptional_upper_test {U : Fin n → Fin n → ℝ} (hm : 0 < M)
    (had : x.test.admissible Y U)
    (hcap : x.test.rad^2 + x.test.cap ≤ M * x.baseCap) :
    x.ordinaryAtZero + x.exceptionalSum Y (gram U) ≤ x.baseline.best +
      (x.exceptional.card : ℝ) * Real.log (M+1) +
      x.basePrice / M * (RealMove.sqLen Y + (gram U).trace) := by
  apply exceptional_upper hm (gram_psd _)
  intro i
  rw [gram_diag]
  have hy := (sq_le_sq₀ (abs_nonneg _) x.test.rad_nn).mpr (had i).1
  rw [sq_abs] at hy
  exact (add_le_add hy (had i).2).trans hcap

/-- The manuscript scale M = L^14. The price obtained here is p/L^8,
which also implies the stated p/L^4 estimate for L ≥ 2 and p ≥ 0. -/
theorem exceptional_upper_21 {U : Fin n → Fin n → ℝ} (hl : 2 ≤ L)
    (had : x.test.admissible Y U)
    (hcap : x.test.rad^2 + x.test.cap ≤ L^14 * x.baseCap)
    (hprice : x.basePrice ≤ x.test.p * L^6) :
    x.ordinaryAtZero + x.exceptionalSum Y (gram U) ≤ x.baseline.best +
      15 * Real.log L * (x.exceptional.card : ℝ) +
      x.test.p / L^8 * (RealMove.sqLen Y + (gram U).trace) := by
  have hl1 : 1 ≤ L := by linarith only [hl]
  have hl0 := zero_lt_one.trans_le hl1
  have hlog : Real.log (L^14 + 1) ≤ 15 * Real.log L := by
    have hh : L^14 + 1 ≤ L^15 := by
      rw [pow_succ L 14]
      linarith only [mul_le_mul_of_nonneg_left hl (pow_nonneg hl0.le 14),
        one_le_pow₀ hl1 (n := 14)]
    have h := Real.log_le_log (by positivity) hh
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hp : x.basePrice / L^14 ≤ x.test.p / L^8 := by
    calc
      _ ≤ x.test.p * L^6 / L^14 :=
        div_le_div_of_nonneg_right hprice (pow_nonneg hl0.le _)
      _ = _ := by rw [show L^14 = L^8 * L^6 by ring, mul_div_mul_right _ _ (pow_ne_zero _ hl0.ne')]
  refine (exceptional_upper_test (pow_pos hl0 _) had hcap).trans ?_
  rw [mul_comm (x.exceptional.card : ℝ)]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_right hp (add_nonneg (RealMove.sqLen_nonneg _) (gram_psd U).trace_nonneg))

end Slicing.Allowance
