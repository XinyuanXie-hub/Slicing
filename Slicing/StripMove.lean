module

public import Slicing.Strip
public import Slicing.LineTest
public import Slicing.SelectGain

@[expose] public section

/-!
A direct proof of the covariance estimate in §6 for a radial penalty.
The two-dimensional maximum principle is applied to one line chosen by
the logarithmic gains, even if the covariance has high rank.
-/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.Frame
variable {n k : ℕ} {x : Allowance n k} {P : (Fin n → ℝ) → ℝ}

theorem Optimum.strip_gain (w : Optimum x P) (v : Fin n → ℝ) {m B : ℝ}
    (hm : 1 ≤ m) (ha : 0 ≤ x.test.ap) (hp : x.test.ap ≤ x.test.p)
    (hn : 0 ≤ P w.D) (hδ : w.delta ≤ B)
    (hv : ∀ i, m^2 * (v i)^2 ≤ x.test.cap)
    (hpos : ∀ s : ℝ, |s| ≤ m →
      (∀ i, |(w.D + s • v) i| ≤ x.test.rad) ∧ P (w.D + s • v) ≤ P w.D) :
    (∑ j, Real.log (1 + (response x.test v j)^2 / regular x.test w.D j)) ≤
      (4*B)/m + 10*m*x.test.p*sqLen v := by
  have hB : 0 ≤ B :=
    (add_nonneg (mul_nonneg (div_nonneg ha (by norm_num)) (sqLen_nonneg _)) hn).trans
      (w.energy_penalty.trans hδ)
  have hpp := ha.trans hp
  let B' := B + (5/2)*x.test.p*m^2*sqLen v
  have hB' : 0 ≤ B' := add_nonneg hB (mul_nonneg (by positivity) (sqLen_nonneg _))
  have h0 (s : ℝ) (hs : |s| ≤ m) : plane x.test w.D v s 0 ≤ 0 :=
    (w.line_zero v (hpos s hs).1).trans (sub_nonpos.mpr (hpos s hs).2)
  have h1 (s t : ℝ) (hs : |s| ≤ m) (ht : 0 ≤ t) (ht' : t ≤ m) :
      plane x.test w.D v s t ≤ B' := by
    have hsq := pow_le_pow_left₀ ht ht' 2
    apply (w.line_upper v (t := t) (hpos s hs).1 (fun i =>
      (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans (hv i)) ha hn).trans
    exact add_le_add hδ (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith only [hp]) hsq (sq_nonneg _) (by positivity)) (sqLen_nonneg _))
  have h : plane x.test w.D v 0 1 ≤ 4*B'/m :=
    Strip.strip (eval x.test w.D) (response x.test v) (oriented x.test w.D v)
      (3/2*x.test.ap*sqLen v) x.test.eps_pos hm hB' h0 h1
  rw [plane_one] at h
  have hmp := zero_lt_one.trans_le hm
  have he : 4*B'/m = 4*B/m + 10*m*x.test.p*sqLen v := by
    unfold B'
    field_simp
    ring
  rw [he] at h
  exact (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sqLen_nonneg v))).trans h


/-- On the free coordinates the radial penalty cannot increase. -/
theorem radial_free {B c t : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hr : 0 < x.test.rad) (w : Optimum x (radial B x.test.rad c t))
    {v : Fin n → ℝ} (hv : ∀ i ∈ w.large, v i = 0)
    (hm : ∀ i, |v i| ≤ x.test.rad / 2) :
    (∀ i, |(w.D + v) i| ≤ x.test.rad) ∧
    radial B x.test.rad c t (w.D + v) ≤ radial B x.test.rad c t w.D := by
  let r := x.test.rad
  have hn (i) : |(w.D + v) i| ≤ max ‖w.D‖ (3*r/4) := by
    by_cases h : i ∈ w.large
    · rw [Pi.add_apply, hv i h, add_zero]
      exact le_max_of_le_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w.D i)
    · have hi : |w.D i| ≤ r/8 := le_of_not_gt fun hh =>
        h (mem_filter.mpr ⟨mem_univ _, hh⟩)
      exact le_max_of_le_right ((abs_add_le _ _).trans (by
        unfold r at *; linarith only [hi, hm i, hr]))
  have hw : ‖w.D‖ ≤ r := (pi_norm_le_iff_of_nonneg hr.le).mpr fun i =>
    by simpa only [Real.norm_eq_abs] using w.feasible i
  refine ⟨fun i => (hn i).trans (max_le hw (by linarith)), ?_⟩
  have ht' : ‖w.D + v‖ ≤ max ‖w.D‖ (3*r/4) :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))).mpr fun i =>
      by simpa only [Real.norm_eq_abs] using hn i
  apply mul_le_mul_of_nonneg_left _ hb
  apply Real.rpow_le_rpow (mul_nonneg hc (le_max_right _ _)) _ ht
  apply mul_le_mul_of_nonneg_left _ hc
  refine max_le ?_ (le_max_right _ _)
  rcases le_max_iff.mp ht' with hd | hd
  · exact le_max_of_le_left (sub_le_sub (div_le_div_of_nonneg_right hd hr.le) le_rfl)
  · exact le_max_of_le_right (sub_nonpos.mpr ((div_le_iff₀ hr).mpr (by unfold r at hd; linarith)))

end Slicing.RealMove
