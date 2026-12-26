module

public import Slicing.Gap
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The real displacement on a face

Equations (9), (22) and (23) of *Slicing the hypercube with affine
hyperplanes*. The penalty argument may include both score penalties.
The displacement is constructed by maximizing on the closed box. Keeping
the exact difference between the two maxima makes the comparison valid
before one chooses a trial point for the baseline estimate.
-/

noncomputable section
namespace Slicing.RealMove
open Finset

variable {n k : ℕ}

/-- Squared Euclidean length. On our function space the ordinary norm is the
supremum norm instead. -/
def sqLen (Y : Fin n → ℝ) : ℝ := ∑ i, (Y i)^2

theorem sqLen_nonneg (Y : Fin n → ℝ) : 0 ≤ sqLen Y :=
  sum_nonneg (fun _ _ => sq_nonneg _)

/-- The zero-covariance part of the logarithmic test, before prices. -/
def logs (x : LogTest n k) (Y : Fin n → ℝ) : ℝ :=
  ∑ j, Real.log ((x.value j + ∑ i, x.normal j i * Y i)^2 + x.eps^2)

/-- Objective (9). The test payoff has already subtracted one copy of ap. -/
def objective (x : Allowance n k) (P : (Fin n → ℝ) → ℝ) (Y : Fin n → ℝ) : ℝ :=
  x.test.payoff Y 0 - x.test.ap / 2 * sqLen Y - P Y

theorem objective_eq (x : Allowance n k) (P : (Fin n → ℝ) → ℝ) (Y : Fin n → ℝ) :
    objective x P Y = logs x.test Y - (∑ i, x.test.slope i * Y i) -
      3/2*x.test.ap * sqLen Y - P Y := by
  simp only [objective, LogTest.payoff, logs, Pi.zero_apply, mul_zero,
    sum_const_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero, sqLen]
  ring

/-- The optimizer with its variational inequality. -/
structure Optimum (x : Allowance n k) (P : (Fin n → ℝ) → ℝ) where
  D : Fin n → ℝ
  feasible : ∀ i, |D i| ≤ x.test.rad
  maximal : ∀ Y, (∀ i, |Y i| ≤ x.test.rad) → objective x P Y ≤ objective x P D

variable {x : Allowance n k} {P : (Fin n → ℝ) → ℝ}

set_option maxHeartbeats 600000 in
theorem exists_optimum (x : Allowance n k) (hP : Continuous P) :
    Nonempty (Optimum x P) := by
  let r : Fin n → ℝ := fun _ => x.test.rad
  have hbox (Y : Fin n → ℝ) :
      Y ∈ Set.Icc (-r) r ↔ ∀ i, |Y i| ≤ x.test.rad := by
    simp only [Set.mem_Icc, Pi.le_def, Pi.neg_apply, abs_le, forall_and, r]
  have hne : (Set.Icc (-r) r).Nonempty :=
    ⟨0, (hbox 0).mpr (fun i => (x.test.zero_admissible i).1)⟩
  have hpay : Continuous (fun Y => x.test.payoff Y 0) :=
    Continuous.comp (f := fun Y : Fin n → ℝ => (Y, (0 : Fin n → Fin n → ℝ))) x.test.continuous_payoff
      (show Continuous (fun Y : Fin n → ℝ => (Y, (0 : Fin n → Fin n → ℝ))) by fun_prop)
  have hc : Continuous (objective x P) := by
    unfold objective sqLen
    refine Continuous.sub (Continuous.sub hpay ?_) hP
    fun_prop
  obtain ⟨D, hd, hm⟩ := isCompact_Icc.exists_isMaxOn hne hc.continuousOn
  exact ⟨⟨D, (hbox D).mp hd, fun Y hY => hm ((hbox Y).mpr hY)⟩⟩

namespace Optimum
variable (w : Optimum x P)

/-- Exact difference between the full test and (9). -/
def delta := x.test.best - objective x P w.D

theorem feasible_zero : x.test.admissible w.D 0 :=
  fun i => ⟨w.feasible i, (x.test.zero_admissible i).2⟩

theorem split_delta :
    w.delta = x.gap w.D 0 + x.test.ap/2 * sqLen w.D + P w.D := by
  unfold delta objective Allowance.gap Allowance.beta
  ring

/-- The energy, displacement penalty and gap draw on the same allowance. -/
theorem energy_penalty : x.test.ap/2 * sqLen w.D + P w.D ≤ w.delta := by
  rw [w.split_delta]
  linarith only [x.gap_nonneg w.feasible_zero]

/-- Any test point can be used as a lower bound for (9). -/
theorem delta_le_trial (Y : Fin n → ℝ) (hy : ∀ i, |Y i| ≤ x.test.rad) :
    w.delta ≤ x.beta + (x.baseline.best - objective x P Y) := by
  unfold delta Allowance.beta
  linarith only [w.maximal Y hy]

/-- Comparison (23), preserving the full test gap. -/
theorem comparison (Y : Fin n → ℝ) (U : Fin n → Fin n → ℝ) :
    x.test.payoff Y U - x.test.ap/2 * sqLen Y =
      objective x P w.D + w.delta - x.test.ap/2 * sqLen Y - x.gap Y U := by
  unfold delta Allowance.gap Allowance.beta
  ring

/-- A sharper version of the small-height case in (30). -/
theorem covariance_gain {U : Fin n → Fin n → ℝ} (hu : x.test.admissible w.D U) :
    x.test.payoff w.D U - x.test.payoff w.D 0 ≤
      w.delta - (x.test.ap/2 * sqLen w.D + P w.D) := by
  rw [w.split_delta]
  unfold Allowance.gap Allowance.beta
  linarith only [x.test.le_best hu]


theorem sqLen_pair (D Z : Fin n → ℝ) :
    sqLen (D + Z) + sqLen (D - Z) = 2 * sqLen D + 2 * sqLen Z := by
  unfold sqLen
  rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, Pi.sub_apply]
  ring

/-- Symmetric competitors in (9) cancel the linear functional exactly.
This is the input for the Cauchy averaging argument of section 6. -/
theorem symmetric (Z : Fin n → ℝ)
    (hp : ∀ i, |(w.D + Z) i| ≤ x.test.rad)
    (hm : ∀ i, |(w.D - Z) i| ≤ x.test.rad) :
    logs x.test (w.D + Z) + logs x.test (w.D - Z) - 2 * logs x.test w.D ≤
      3 * x.test.ap * sqLen Z + P (w.D + Z) + P (w.D - Z) - 2 * P w.D := by
  have hl : (∑ i, x.test.slope i * (w.D + Z) i) + (∑ i, x.test.slope i * (w.D - Z) i) =
      2 * ∑ i, x.test.slope i * w.D i := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, Pi.sub_apply]
    ring
  have h₁ := w.maximal _ hp
  have h₂ := w.maximal _ hm
  rw [objective_eq, objective_eq] at h₁ h₂
  linarith only [hl, h₁, h₂, congrArg (fun u => x.test.ap * u) (sqLen_pair w.D Z)]

/-- The prescribed deletion J₀. -/
def large : Finset (Fin n) := univ.filter fun i => x.test.rad / 8 < |w.D i|

theorem count_large :
    (w.large.card : ℝ) * x.test.rad^2 ≤ 64 * sqLen w.D := by
  have hh := card_nsmul_le_sum w.large (fun i => (w.D i)^2) ((x.test.rad / 8)^2) (by
    intro i hi
    rw [← sq_abs (w.D i)]
    exact pow_le_pow_left₀ (div_nonneg x.test.rad_nn (by norm_num))
      (mem_filter.mp hi).2.le _)
  rw [nsmul_eq_mul] at hh
  have he : ∑ i ∈ w.large, (w.D i)^2 ≤ sqLen w.D :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  linarith only [hh, he]

end Optimum

/-- Take c = 16, t = 2 in the ordinary range and c = 8, t = 20T in
the final range. -/
def radial (B r c t : ℝ) (Y : Fin n → ℝ) :=
  B * (c * max (‖Y‖ / r - 3/4) 0) ^ t

variable {B r c t : ℝ}

theorem continuous_radial (ht : 0 ≤ t) :
    Continuous (radial (n := n) B r c t) := by
  unfold radial
  refine Continuous.mul continuous_const (Continuous.rpow_const ?_ (fun _ => .inr ht))
  fun_prop

theorem radial_nonneg (hb : 0 ≤ B) (hc : 0 ≤ c) (Y : Fin n → ℝ) :
    0 ≤ radial B r c t Y := by
  unfold radial
  exact mul_nonneg hb (Real.rpow_nonneg (mul_nonneg hc (le_max_right _ _)) t)

theorem radial_zero (ht : 0 < t) : radial (n := n) B r c t 0 = 0 := by
  simp only [radial, norm_zero, zero_div, zero_sub, max_eq_right (show -(3/4 : ℝ) ≤ 0 by norm_num),
    mul_zero, Real.zero_rpow ht.ne']

theorem norm_le_of_radial {Y : Fin n → ℝ} (hb : 0 < B) (hr : 0 < r)
    (hc : 8 ≤ c) (ht : 0 < t) (hy : radial B r c t Y ≤ B) :
    ‖Y‖ ≤ 7 * r / 8 := by
  by_contra! h
  have hy' : 7/8 < ‖Y‖ / r := (lt_div_iff₀ hr).mpr (by linarith)
  have hp : 1 < c * max (‖Y‖ / r - 3/4) 0 := by
    have hm := le_max_left (‖Y‖ / r - 3/4) (0 : ℝ)
    have hh := mul_le_mul_of_nonneg_right hc (le_max_right (‖Y‖ / r - 3/4) (0 : ℝ))
    linarith only [hm, hh, hy']
  exact hy.not_gt (lt_mul_of_one_lt_right hb (Real.one_lt_rpow hp ht))

/-- The 7/8 box estimate, the energy estimate and the count of the
coordinates to be fixed in (22). The nonnegative score penalty Q can
contain both Φ and Π. -/
theorem controls {Q : (Fin n → ℝ) → ℝ}
    (w : Optimum x (fun Y => radial B x.test.rad c t Y + Q Y))
    (hq : ∀ Y, 0 ≤ Q Y) (hb : 0 < B) (hr : 0 < x.test.rad)
    (hc : 8 ≤ c) (ht : 0 < t) (ha : 0 ≤ x.test.ap) (hδ : w.delta ≤ B) :
    x.test.ap * sqLen w.D ≤ 2 * B ∧ radial B x.test.rad c t w.D ≤ B ∧
    ‖w.D‖ ≤ 7 * x.test.rad / 8 ∧
    x.test.ap * ((w.large.card : ℝ) * x.test.rad^2) ≤ 128 * B := by
  have h := w.energy_penalty.trans hδ
  have he : x.test.ap * sqLen w.D ≤ 2 * B := by
    linarith only [h, hq w.D, radial_nonneg (t := t) (r := x.test.rad) hb.le
      (show 0 ≤ c by linarith) w.D]
  have hp : radial B x.test.rad c t w.D ≤ B := by
    linarith only [h, hq w.D, mul_nonneg ha (sqLen_nonneg w.D)]
  refine ⟨he, hp, norm_le_of_radial hb hr hc ht hp, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left w.count_large ha, he]

end Slicing.RealMove
