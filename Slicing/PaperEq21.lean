module

public import Slicing.PaperAllowance
public import Slicing.BaselineUpper

@[expose] public section

/-! # §5, page 9. Exceptional rows versus the baseline, (21)

The trial covariance is (DDᵀ + S)/L¹⁴. Its trace contributes
p/L⁸ times the test size, which implies the p/L⁴ version in (21). -/
noncomputable section
namespace Slicing.Paper.LogData
open Finset Matrix Slicing.Frame
variable {n k : ℕ} (d : LogData n k) {D : Fin n → ℝ} {S : Cov n}

private theorem log_le (hT : d.T = Real.log d.L) : d.T ≤ d.L - 1 :=
  hT.trans_le (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le d.L_ge))

theorem eq21_log (hT : d.T = Real.log d.L) (ht : 1 ≤ d.T) :
    Real.log (d.L^14 + 1) ≤ 15*d.T := by
  have hl := zero_lt_one.trans_le d.L_ge
  have hl₂ : 2 ≤ d.L := by linarith only [d.log_le hT,ht]
  have hh : d.L^14 + 1 ≤ d.L^15 := by
    rw [pow_succ d.L 14]
    linarith only [one_le_pow₀ d.L_ge (n := 14),
      mul_le_mul_of_nonneg_left hl₂ (pow_nonneg hl.le 14)]
  refine (Real.log_le_log (by positivity) hh).trans_eq ?_
  rw [Real.log_pow,Nat.cast_ofNat,hT]

theorem eq21_cap (hT : d.T = Real.log d.L) (ht : 1 ≤ d.T)
    (hΓ : d.Γ ≤ d.Λ^2) (hr : d.r ≤ d.T*d.Λ/d.p) (hΛ : 0 ≤ d.Λ) :
    d.r^2 + d.Γ/d.p^2 ≤ d.L^14 * ((d.Λ^2 / d.L^12) / d.p^2) := by
  have hl := zero_lt_one.trans_le d.L_ge
  have hp := d.p_pos
  have ht' := zero_lt_one.trans_le ht
  have hh : d.T^2 + 1 ≤ d.L^2 := by
    have h := pow_le_pow_left₀ ht'.le (d.log_le hT) 2
    linarith only [h,d.L_ge]
  calc
    _ ≤ (d.T*d.Λ/d.p)^2 + d.Λ^2/d.p^2 :=
      add_le_add ((sq_le_sq₀ d.r_nn (by positivity)).mpr hr)
        (div_le_div_of_nonneg_right hΓ (sq_nonneg _))
    _ = (d.T^2+1) * d.Λ^2 / d.p^2 := by ring
    _ ≤ d.L^2 * d.Λ^2 / d.p^2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by field_simp

theorem eq21_trial (hT : d.T = Real.log d.L) (ht : 1 ≤ d.T)
    (had : d.allowed D S) (hΓ : d.Γ ≤ d.Λ^2) (hr : d.r ≤ d.T*d.Λ/d.p) (hΛ : 0 ≤ d.Λ) :
    d.baseAllowed ((d.L^14)⁻¹ • (vecMulVec D D + S)) := by
  have hl := zero_lt_one.trans_le d.L_ge
  have hd : (vecMulVec D D).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star D
  refine ⟨(hd.add had.2.1).smul (by positivity),fun i => ?_⟩
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,vecMulVec_apply,← sq]
  apply (inv_mul_le_iff₀ (pow_pos hl 14)).mpr
  have hdi : |D i| ≤ d.r := by
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg d.r_nn).mp had.1 i
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdi 2
  rw [sq_abs] at hsq
  exact (add_le_add hsq (had.2.2 i)).trans (d.eq21_cap hT ht hΓ hr hΛ)

theorem eq21_sharp (hT : d.T = Real.log d.L) (ht : 1 ≤ d.T)
    (had : d.allowed D S) (hΓ : d.Γ ≤ d.Λ^2) (hr : d.r ≤ d.T*d.Λ/d.p) (hΛ : 0 ≤ d.Λ) :
    d.allowance.ordinaryAtZero + d.allowance.exceptionalSum D S ≤
      d.Fxbase + 15*d.T*d.E.card + d.p/d.L^8*((∑ i, D i^2) + S.trace) := by
  obtain ⟨U,hu,rfl⟩ := (d.allowed_iff D S).mp had
  have hl := zero_lt_one.trans_le d.L_ge
  have hx := Allowance.exceptional_upper_test (x := d.allowance) (pow_pos hl 14)
    hu (d.eq21_cap hT ht hΓ hr hΛ)
  have hp : d.p*d.L^6/d.L^14 = d.p/d.L^8 := by
    rw [show d.L^14 = d.L^8*d.L^6 by ring,mul_div_mul_right _ _ (pow_ne_zero _ hl.ne')]
  rw [d.Fxbase_eq]
  refine hx.trans ?_
  change d.allowance.baseline.best + (d.E.card:ℝ)*Real.log (d.L^14+1) +
    d.p*d.L^6/d.L^14 * ((∑ i, D i^2) + (gram U).trace) ≤ _
  rw [hp,mul_comm (d.E.card:ℝ)]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (d.eq21_log hT ht) (Nat.cast_nonneg _))) le_rfl

theorem eq21 (hT : d.T = Real.log d.L) (ht : 1 ≤ d.T)
    (had : d.allowed D S) (hΓ : d.Γ ≤ d.Λ^2) (hr : d.r ≤ d.T*d.Λ/d.p) (hΛ : 0 ≤ d.Λ) :
    d.allowance.ordinaryAtZero + d.allowance.exceptionalSum D S ≤
      d.Fxbase + 15*d.T*d.E.card + d.p/d.L^4*((∑ i, D i^2) + S.trace) := by
  have hp : d.p/d.L^8 ≤ d.p/d.L^4 :=
    div_le_div_of_nonneg_left d.p_pos.le (pow_pos (zero_lt_one.trans_le d.L_ge) 4)
      (pow_le_pow_right₀ d.L_ge (by decide))
  exact (d.eq21_sharp hT ht had hΓ hr hΛ).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hp
      (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) had.2.1.trace_nonneg)))

end Slicing.Paper.LogData
