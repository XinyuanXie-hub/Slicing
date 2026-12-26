module

public import Slicing.Initialization

@[expose] public section

/-!
# Restricting the two maxima to a scalar strip

Along a line through the optimizer, the affine and quadratic terms cancel
at height zero. At positive height a rank-one covariance is a competitor in
(4). The two bounds here hold before any choice of height.
-/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.Frame
variable {n k : ℕ} {x : Allowance n k} {P : (Fin n → ℝ) → ℝ}

def response (x : LogTest n k) (v : Fin n → ℝ) (j : Fin k) :=
  ∑ i, x.normal j i * v i

def oriented (x : LogTest n k) (D v : Fin n → ℝ) :=
  ∑ i, (x.slope i + 3*x.ap*D i) * v i

def plane (x : LogTest n k) (D v : Fin n → ℝ) (s t : ℝ) :=
  (∑ j, Real.log ((eval x D j + s*response x v j)^2 + t^2 * (response x v j)^2 + x.eps^2)) -
    logs x D - oriented x D v * s - 3/2*x.ap*sqLen v * (s^2-t^2)

theorem shift_eval (x : LogTest n k) (D v : Fin n → ℝ) (s : ℝ) (j : Fin k) :
    eval x (D + s • v) j = eval x D j + s*response x v j := by
  simp only [eval, response, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    mul_left_comm (x.normal j _) s, sum_add_distrib, mul_sum, add_assoc]

theorem shift_price (x : LogTest n k) (D v : Fin n → ℝ) (s : ℝ) :
    (∑ i, x.slope i * (D + s • v) i) + 3/2*x.ap*sqLen (D+s • v) =
    (∑ i, x.slope i * D i) + 3/2*x.ap*sqLen D + oriented x D v*s +
      3/2*x.ap*sqLen v*s^2 := by
  simp only [sqLen, oriented, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum,
    sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem Optimum.line_zero (w : Optimum x P) (v : Fin n → ℝ) {s : ℝ}
    (h : ∀ i, |(w.D + s • v) i| ≤ x.test.rad) :
    plane x.test w.D v s 0 ≤ P (w.D + s • v) - P w.D := by
  have hh := w.maximal _ h
  rw [objective_eq, objective_eq] at hh
  have he : logs x.test (w.D + s • v) = ∑ j,
      Real.log ((eval x.test w.D j + s * response x.test v j)^2 + x.test.eps^2) :=
    sum_congr rfl fun j _ => by
      rw [← shift_eval]
      rfl
  simp only [plane, zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero, sub_zero, ← he]
  linarith only [hh, shift_price x.test w.D v s]

theorem Optimum.line_upper (w : Optimum x P) (v : Fin n → ℝ) {s t : ℝ}
    (h : ∀ i, |(w.D + s • v) i| ≤ x.test.rad)
    (hcap : ∀ i, t^2 * (v i)^2 ≤ x.test.cap)
    (ha : 0 ≤ x.test.ap) (hn : 0 ≤ P w.D) :
    plane x.test w.D v s t ≤ w.delta + (x.test.p + 3/2*x.test.ap)*t^2*sqLen v := by
  let S := moment (fun _ : Unit => t^2) (fun _ => v)
  have hs : S.PosSemidef := moment_psd (fun _ => sq_nonneg t) (fun _ => v)
  obtain ⟨U,hu⟩ := factor hs
  have hd (i) : (gram U) i i = t^2 * (v i)^2 := by simp [hu, S, moment_diag]
  have htest : x.test.admissible (w.D + s • v) U :=
    fun i => ⟨h i, by rw [← gram_diag, hd]; exact hcap i⟩
  have ht : (gram U).trace = t^2*sqLen v := by
    rw [Matrix.trace, sqLen, mul_sum]
    exact sum_congr rfl fun i _ => hd i
  have he : full x.test (w.D + s • v) U = ∑ j,
      Real.log ((eval x.test w.D j + s * response x.test v j)^2 +
        t^2 * (response x.test v j)^2 + x.test.eps^2) := by
    unfold full
    exact sum_congr rfl fun j _ => by
      simp [hu, S, moment_quad, shift_eval, response, dotProduct]
  have hh := x.test.le_best htest
  rw [full_eq, ht, he] at hh
  rw [plane, Optimum.delta, objective_eq]
  linarith only [hh, shift_price x.test w.D v s, hn,
    mul_nonneg ha (sqLen_nonneg (w.D + s • v))]

theorem plane_one (x : LogTest n k) (D v : Fin n → ℝ) :
    plane x D v 0 1 =
      (∑ j, Real.log (1 + (response x v j)^2 / regular x D j)) + 3/2*x.ap*sqLen v := by
  have ha (j) :
      Real.log ((eval x D j)^2 + (response x v j)^2 + x.eps^2) =
      Real.log (1 + (response x v j)^2 / regular x D j) + Real.log (regular x D j) := by
    have hg := reg_pos x D j
    rw [← Real.log_mul (by positivity) hg.ne', add_mul, one_mul, div_mul_cancel₀ _ hg.ne']
    rw [regular, add_right_comm]
  simp only [plane,zero_mul,mul_zero,add_zero,one_pow,one_mul,sub_zero,ha, sum_add_distrib]
  change _ + logs x D - logs x D - _ = _
  ring

end Slicing.RealMove
