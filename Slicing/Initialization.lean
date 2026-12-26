module

public import Slicing.BoxLog

@[expose] public section

/-! # Initialization in §5
The real box comparison supplies a trial displacement of low energy.
We use it directly at the maximizer in (9), when the initial penalties
are inactive on the half box and the initial linear functional is zero.
-/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.Frame
variable {n k : ℕ}

def full (x : LogTest n k) (Y : Fin n → ℝ) (U : Fin n → Fin n → ℝ) : ℝ :=
  ∑ j, Real.log ((eval x Y j)^2 + quad (gram U) (x.normal j) + x.eps^2)

theorem full_eq (x : LogTest n k) (Y : Fin n → ℝ) (U : Fin n → Fin n → ℝ) :
    x.payoff Y U = full x Y U - (∑ i, x.slope i * Y i) - x.ap * sqLen Y -
      x.p * (gram U).trace := by
  simp only [LogTest.payoff, full, eval, gram_quad, gram_trace, sqLen]

/-- Collapse both parts of an arbitrary covariance test to one real point. -/
theorem real_trial (x : LogTest n k) (Y : Fin n → ℝ) (U : Fin n → Fin n → ℝ) :
    ∃ z : Fin n → ℝ,
      (∀ i, (z i)^2 ≤ ((Y i)^2 + (∑ h, (U i h)^2)) / 256) ∧
      full x Y U ≤ logs x z + 1344 * k := by
  let R := moment (fun _ : Unit => (1:ℝ)) (fun _ => Y)
  let S := R + gram U
  have hs : S.PosSemidef :=
    (moment_psd (fun _ : Unit => zero_le_one) (fun _ => Y)).add (gram_psd U)
  let A := fun j => (eval x Y j)^2 + quad (gram U) (x.normal j) + x.eps^2
  have hp (j) : 0 < A j :=
    add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (quad_nn (gram_psd _) _))
      (sq_pos_of_pos x.eps_pos)
  have hA (j) : A j ≤ x.eps^2 + 2*(x.value j)^2 + 2 * quad S (x.normal j) := by
    have he : quad S (x.normal j) =
        (∑ i, x.normal j i * Y i)^2 + quad (gram U) (x.normal j) := by
      have ha : quad S (x.normal j) = quad R (x.normal j) + quad (gram U) (x.normal j) := by
        simp only [S, quad, Matrix.add_mulVec, dotProduct_add]
      simp [ha, R, moment_quad, dotProduct]
    rw [he]
    unfold A eval
    linarith only [sq_nonneg (x.value j - ∑ i, x.normal j i * Y i),
      quad_nn (gram_psd U) (x.normal j)]
  obtain ⟨z,hz,h⟩ := log_box x hs A hp hA
  exact ⟨z, fun i => by simpa [S, R, Matrix.add_apply, moment_diag, gram_diag] using hz i, h⟩

variable {x : Allowance n k} {P : (Fin n → ℝ) → ℝ}

theorem Optimum.initial_comparison (w : Optimum x P)
    (h₀ : x.test.slope = 0) (ha : 0 ≤ x.test.ap)
    (hcap : x.test.cap ≤ x.test.rad ^ 2)
    (hP : ∀ z, (∀ i, |z i| ≤ x.test.rad / 2) → P z = 0)
    {Y U} (hy : x.test.admissible Y U) :
    full x.test Y U ≤ objective x P w.D +
      (3/512 : ℝ) * x.test.ap * (sqLen Y + (gram U).trace) + 1344*k := by
  obtain ⟨z,hz,h⟩ := real_trial x.test Y U
  have hsmall (i) : |z i| ≤ x.test.rad / 2 := by
    apply abs_le_of_sq_le_sq _ (div_nonneg x.test.rad_nn (by norm_num))
    have hi := pow_le_pow_left₀ (abs_nonneg _) (hy i).1 2
    rw [sq_abs] at hi
    linarith only [hi, hz i, (hy i).2, hcap, sq_nonneg x.test.rad]
  have hu := w.maximal z fun i => (hsmall i).trans (half_le_self x.test.rad_nn)
  rw [objective_eq, hP z hsmall, h₀] at hu
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, sub_zero] at hu
  have hs : sqLen z ≤ (sqLen Y + (gram U).trace) / 256 := by
    rw [gram_trace, sqLen, sqLen, ← sum_add_distrib, sum_div]
    exact sum_le_sum fun i _ => hz i
  linarith only [h, hu, mul_le_mul_of_nonneg_left hs ha]


theorem Optimum.initial_delta (w : Optimum x P)
    (h₀ : x.test.slope = 0) (ha : 0 ≤ x.test.ap) (hp : x.test.ap ≤ x.test.p)
    (hcap : x.test.cap ≤ x.test.rad ^ 2)
    (hP : ∀ z, (∀ i, |z i| ≤ x.test.rad / 2) → P z = 0) :
    w.delta ≤ 1344 * k := by
  obtain ⟨Y,U,had,he⟩ := x.test.attained
  have h := w.initial_comparison h₀ ha hcap hP had
  have hn : 0 ≤ (gram U).trace := by
    rw [gram_trace]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [Optimum.delta, he, full_eq, h₀]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, sub_zero]
  linarith only [h, mul_nonneg ha (sqLen_nonneg Y),
    mul_nonneg ha hn, mul_le_mul_of_nonneg_right hp hn]

theorem radial_half {r B c t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (z : Fin n → ℝ) (hz : ∀ i, |z i| ≤ r / 2) :
    radial B r c t z = 0 := by
  have hle : ‖z‖ ≤ r / 2 :=
    (pi_norm_le_iff_of_nonneg (half_pos hr).le).mpr (by simpa only [Real.norm_eq_abs] using hz)
  have h : ‖z‖ / r - 3/4 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hr).mpr (by linarith))
  rw [radial, max_eq_right h, mul_zero, Real.zero_rpow ht.ne', mul_zero]

/-- Construct the first real displacement and the prescribed deletion set.
All rows may be exceptional. The coefficient and offset data are unrestricted. -/
theorem initial_move (x : Allowance n k) {B : ℝ} (hb : 0 < B)
    (hb' : 1344 * (k:ℝ) ≤ B) (h₀ : x.test.slope = 0)
    (ha : 0 ≤ x.test.ap) (hp : x.test.ap ≤ x.test.p)
    (hr : 0 < x.test.rad) (hcap : x.test.cap ≤ x.test.rad ^ 2) :
    ∃ w : Optimum x (radial B x.test.rad 16 2),
      w.delta ≤ 1344 * k ∧ x.test.ap * sqLen w.D ≤ 2 * B ∧
      radial B x.test.rad 16 2 w.D ≤ B ∧ ‖w.D‖ ≤ 7 * x.test.rad / 8 ∧
      x.test.ap * ((w.large.card : ℝ) * x.test.rad^2) ≤ 128 * B := by
  obtain ⟨w⟩ := exists_optimum x (continuous_radial (B := B) (r := x.test.rad)
    (c := 16) (by norm_num : (0:ℝ) ≤ 2))
  have hd := w.initial_delta h₀ ha hp hcap (radial_half hr (by norm_num))
  refine ⟨w, hd, ?_⟩
  have he := w.energy_penalty.trans (hd.trans hb')
  have h₁ : x.test.ap * sqLen w.D ≤ 2 * B := by
    linarith only [he, radial_nonneg (t := 2) (r := x.test.rad) hb.le
      (by norm_num : (0:ℝ) ≤ 16) w.D]
  have h₂ : radial B x.test.rad 16 2 w.D ≤ B := by
    linarith only [he, mul_nonneg ha (sqLen_nonneg w.D)]
  refine ⟨h₁,h₂,norm_le_of_radial hb hr (by norm_num) (by norm_num) h₂, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left w.count_large ha, h₁]

end Slicing.RealMove
