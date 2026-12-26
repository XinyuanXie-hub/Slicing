module

public import Slicing.RadSmall
public import Slicing.Move
public import Slicing.Segment

@[expose] public section

/-!
# From the scalar strip estimate to a covariance bound

In section 6, use the logarithmic gains themselves as the row weights in
the finite selection lemma. A single feasible vector then suffices. The
fixed numerical factor in the trace estimate can be removed by applying
the scalar inequality at a smaller height.
-/
noncomputable section
namespace Slicing.RealMove
open Slicing.Frame Finset
variable {n k : ℕ}

private theorem log_scale_eight {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ 8*b) :
    Real.log (1 + a) ≤ 8 * Real.log (1 + b) := by
  have ht : (1:ℝ) + 8*b ≤ (1+b)^8 := by
    simpa only [Nat.cast_ofNat] using one_add_mul_le_pow (show -2 ≤ b by linarith) 8
  have hl := Real.log_le_log (show 0 < 1 + a by linarith)
    ((add_le_add_right h 1).trans ht)
  simpa only [Real.log_pow, Nat.cast_ofNat] using hl

/-- A covariance can be tested in one direction. The choice is made once
for all the rows, and zero diagonal constraints are permitted. -/
theorem select_gain (v : Fin k → Fin n → ℝ) (G : Fin k → ℝ) (hG : ∀ j, 0 < G j)
    {S : Cov n} (hs : S.PosSemidef) :
    ∃ y : Fin n → ℝ, (∀ i, (y i)^2 ≤ 1024 * S i i) ∧
      (∑ j, Real.log (1 + quad S (v j) / G j)) ≤
        128 * ∑ j, Real.log (1 + (∑ i, v j i * y i)^2 / G j) := by
  let w (j : Fin k) := Real.log (1 + quad S (v j) / G j)
  have hwn (j) : 0 ≤ w j :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (quad_nn hs _) (hG j).le))
  obtain ⟨y,hy,h⟩ := Rad.select v w hwn hs
  refine ⟨y, hy, h.trans ?_⟩
  rw [show (128:ℝ) = 16*8 by norm_num, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hn := div_nonneg (sq_nonneg (∑ i, v j i * y i)) (hG j).le
  split
  next hh =>
    apply log_scale_eight (div_nonneg (quad_nn hs _) (hG j).le) hn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hh (hG j).le
  next =>
    exact mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right hn))

/-- A scalar strip inequality lifts to arbitrary positive semidefinite
covariances. The squared length bound follows from the coordinate caps. -/
theorem gain_of_scalar_strip (v : Fin k → Fin n → ℝ) (G : Fin k → ℝ)
    (hG : ∀ j, 0 < G j) {S : Cov n} {d : Fin n → ℝ} (hs : feasible d S)
    {B m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p)
    (strip : ∀ y : Fin n → ℝ, (∀ i, (y i)^2 ≤ 1024 * d i) →
      (∑ j, Real.log (1 + (∑ i, v j i * y i)^2 / G j)) ≤
        B/m + 10*m*p*sqLen y) :
    (∑ j, Real.log (1 + quad S (v j) / G j)) ≤
      128*B/m + 1310720*m*p*S.trace := by
  obtain ⟨y, hy, h⟩ := select_gain v G hG hs.1
  have hc (i) : (y i)^2 ≤ 1024 * d i :=
    (hy i).trans (mul_le_mul_of_nonneg_left (hs.2 i) (by norm_num))
  have ht : sqLen y ≤ 1024 * S.trace := by
    rw [Matrix.trace, mul_sum]
    exact sum_le_sum (fun i _ => hy i)
  have hw := mul_le_mul_of_nonneg_left ht (show 0 ≤ 10*m*p by positivity)
  rw [mul_div_assoc 128]
  linarith only [strip y hc, h, hw]


/-- Applying the scalar strip inequality at height m/327680 restores the
coefficient 4 of the trace in (30). The scalar strip can then be used at
its ordinary diagonal caps there. -/
theorem gain_of_scaled_strip (v : Fin k → Fin n → ℝ) (G : Fin k → ℝ)
    (hG : ∀ j, 0 < G j) {S : Cov n} {d : Fin n → ℝ}
    {B m p : ℝ} (hm : 0 < m) (hp : 0 ≤ p)
    (hs : feasible (fun i => d i / m^2) S)
    (strip : ∀ y : Fin n → ℝ, (∀ i, (y i)^2 ≤ d i / (m/327680)^2) →
      (∑ j, Real.log (1 + (∑ i, v j i * y i)^2 / G j)) ≤
        B/(m/327680) + 10*(m/327680)*p*sqLen y) :
    (∑ j, Real.log (1 + quad S (v j) / G j)) ≤
      41943040*B/m + 4*m*p*S.trace := by
  have h (i) : 1024 * (d i / m^2) ≤ d i / (m/327680)^2 := by
    have hn : 0 ≤ d i / m^2 := le_trans hs.1.diag_nonneg (hs.2 i)
    rw [show d i / (m/327680)^2 = 327680^2 * (d i / m^2) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) hn
  apply (gain_of_scalar_strip v G hG hs (B := B) (m := m/327680) (by positivity) hp
    (fun y hy => strip y (fun i => (hy i).trans (h i)))).trans_eq
  ring

variable {x : Allowance n k} {P : (Fin n → ℝ) → ℝ}

/-- Converting the comparison at the maximum into a covariance log
inequality gives the low-height case in (30) directly. -/
theorem Optimum.gain_cap (w : Optimum x P) {S : Cov n}
    (hs : Frame.feasible (fun _ => x.test.cap) S) :
    (∑ j, Real.log (1 + quad S (x.test.normal j) / regular x.test w.D j)) ≤
      w.delta - (x.test.ap / 2 * sqLen w.D + P w.D) + x.test.p * S.trace := by
  obtain ⟨U, rfl⟩ := factor hs.1
  have hu : x.test.admissible w.D U :=
    fun i => ⟨w.feasible i, (gram_diag U i).symm.trans_le (hs.2 i)⟩
  have he (j) : Real.log (1 + quad (gram U) (x.test.normal j) / regular x.test w.D j) =
      Real.log ((x.test.value j + ∑ i, x.test.normal j i * w.D i)^2 +
        (∑ h, (∑ i, x.test.normal j i * U i h)^2) + x.test.eps^2) -
      Real.log ((x.test.value j + ∑ i, x.test.normal j i * w.D i)^2 + x.test.eps^2) := by
    let a := regular x.test w.D j
    let q := quad (gram U) (x.test.normal j)
    have ha := reg_pos x.test w.D j
    have hq := quad_nn (gram_psd U) (x.test.normal j)
    rw [show 1 + q/a = (a+q)/a by rw [add_div, div_self ha.ne'],
      Real.log_div (add_pos_of_pos_of_nonneg ha hq).ne' ha.ne']
    unfold regular eval
    rw [gram_quad, add_right_comm]
  have hg := w.covariance_gain hu
  simp only [LogTest.payoff, Pi.zero_apply, mul_zero, sum_const_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero] at hg
  simp_rw [he, sum_sub_distrib, gram_trace]
  linarith only [hg]


/-- The covariance estimate (30) at the maximizer. The hypothesis for
rank-one tests is needed only at a single smaller height, and only when
that height is at least one. A zero in d forces the displacement off that
coordinate. -/
theorem Optimum.gain_at_height (w : Optimum x P) {S : Cov n} {d : Fin n → ℝ}
    {B m : ℝ} (hm : 1 ≤ m) (hp : 0 ≤ x.test.p)
    (hB : x.gap w.D 0 ≤ B) (hd : ∀ i, d i ≤ x.test.cap)
    (hs : Frame.feasible (fun i => d i / m^2) S)
    (strip : 1 ≤ m/327680 → ∀ y : Fin n → ℝ, (∀ i, (y i)^2 ≤ d i / (m/327680)^2) →
      (∑ j, Real.log (1 + (∑ i, x.test.normal j i * y i)^2 / regular x.test w.D j)) ≤
        B/(m/327680) + 10*(m/327680)*x.test.p*sqLen y) :
    (∑ j, Real.log (1 + quad S (x.test.normal j) / regular x.test w.D j)) ≤
      41943040*B/m + 4*m*x.test.p*S.trace := by
  have hm' := zero_lt_one.trans_le hm
  by_cases h : 1 ≤ m/327680
  · exact gain_of_scaled_strip _ _ (reg_pos _ _) hm' hp hs (strip h)
  have hcap (i) : S i i ≤ x.test.cap := by
    have h₁ : S i i * m^2 ≤ d i := (le_div_iff₀ (sq_pos_of_pos hm')).mp (hs.2 i)
    exact (le_mul_of_one_le_right hs.1.diag_nonneg
      (one_le_pow₀ hm (n := 2))).trans (h₁.trans (hd i))
  have hn := (x.gap_nonneg w.feasible_zero).trans hB
  have hl : B ≤ 41943040 * B / m := by
    apply (le_div_iff₀ hm').mpr
    rw [mul_comm B m]
    exact mul_le_mul_of_nonneg_right (by linarith only [h]) hn
  have htr : x.test.p * S.trace ≤ 4*m*x.test.p*S.trace :=
    mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hp (by linarith only [hm])) hs.1.trace_nonneg
  have hg := w.gain_cap (S := S) ⟨hs.1, hcap⟩
  rw [w.split_delta] at hg
  linarith only [hg,hB,hl,htr]

end Slicing.RealMove
