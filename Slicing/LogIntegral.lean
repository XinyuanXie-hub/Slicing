module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The scalar uniform average in the initialization of section 5

For z far smaller than the regularized energy we have a pointwise bound.
Otherwise divide by z and integrate the unregularized logarithm directly,
ignoring the single root. No density estimate is needed.
-/

noncomputable section
namespace Slicing
open Real MeasureTheory

private theorem mul_log_bound {u : ℝ} (hu : |u| ≤ 3) : |u * log u| ≤ 6 := by
  rw [abs_mul, ← log_abs u, ← abs_abs u, ← abs_mul, abs_le, abs_abs]
  rcases (abs_nonneg u).eq_or_lt with h | h
  · rw [← h, zero_mul]
    norm_num
  constructor
  · have hl := mul_le_mul_of_nonneg_left (neg_inv_le_log h.le) h.le
    rw [mul_neg, mul_inv_cancel₀ h.ne'] at hl
    linarith only [hl]
  · calc
      _ ≤ |u| * (|u| - 1) :=
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) h.le
      _ ≤ 6 := by nlinarith only [hu, h]

private theorem shift_log_bound {u : ℝ} (h : |u| ≤ 2) :
    -13 ≤ ∫ s in (0:ℝ)..1, log (u+s) := by
  rw [intervalIntegral.integral_comp_add_left log u, integral_log, add_zero]
  have hu := (abs_le.mp (mul_log_bound (show |u| ≤ 3 by linarith))).2
  have hv := (abs_le.mp (mul_log_bound (show |u+1| ≤ 3 by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith))).1
  linarith only [hu, hv]

theorem regularized_log_integrable (g z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntervalIntegrable (fun t => log ((g+t*z)^2+ε^2)) volume 0 1 :=
  (Continuous.log (by fun_prop) (fun _ => by positivity)).intervalIntegrable _ _

theorem log_integral_lower (g z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Real.log (g^2+z^2+ε^2) - 30 ≤ ∫ t in (0:ℝ)..1, Real.log ((g+t*z)^2+ε^2) := by
  have hpos : 0 < g^2 + z^2 + ε^2 := by positivity
  have hi := regularized_log_integrable g z hε
  by_cases hs : g^2 + z^2 + ε^2 ≤ 4 * z^2
  · have hz : z ≠ 0 := by
      intro hz
      rw [hz] at hs hpos
      linarith
    have hz2 : 0 < z^2 := sq_pos_of_ne_zero hz
    let u := g / z
    have hu : |u| ≤ 2 := by
      rw [show u = g / z from rfl, abs_div, div_le_iff₀ (abs_pos.mpr hz)]
      exact le_of_sq_le_sq (by
        rw [sq_abs, mul_pow, sq_abs]
        linarith only [hs, sq_nonneg ε, hz2]) (by positivity)
    have hint : IntervalIntegrable (fun t => log (u + t)) volume 0 1 := by
      simpa using (intervalIntegral.intervalIntegrable_log' (a := u) (b := u+1)).comp_add_left u
    have hlow : (∫ t in (0:ℝ)..1, log (z^2) + 2 * log (u+t)) ≤
        ∫ t in (0:ℝ)..1, log ((g+t*z)^2+ε^2) := by
      apply intervalIntegral.integral_mono_ae zero_le_one
        (intervalIntegrable_const.add (hint.const_mul 2)) hi
      filter_upwards [volume.ae_ne (-u)] with t ht
      change log (z^2) + 2 * log (u+t) ≤ log ((g+t*z)^2+ε^2)
      have hut : 0 < (u+t)^2 := sq_pos_of_ne_zero (by intro h; apply ht; linarith)
      have he : g+t*z = z * (u+t) := by
        unfold u
        field_simp
      rw [he, mul_pow, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Real.log_pow,
        ← Real.log_mul hz2.ne' hut.ne']
      exact Real.log_le_log (mul_pos hz2 hut) (le_add_of_nonneg_right (sq_nonneg _))
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint.const_mul 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      sub_zero, one_smul] at hlow
    have hlog := log_le_log hpos hs
    rw [Real.log_mul (by norm_num) hz2.ne'] at hlog
    linarith only [hlow, hlog, shift_log_bound hu,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  · have hle (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
        log (g^2+z^2+ε^2) - 30 ≤ log ((g+t*z)^2+ε^2) := by
      have htz : (t*z)^2 ≤ z^2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [ht.1, ht.2])
      have hg : g^2 + z^2 + ε^2 ≤ 9 * ((g+t*z)^2 + ε^2) := by
        linarith only [hs, htz, sq_nonneg (g+2*(t*z)), sq_nonneg ε, hpos]
      have hlog := log_le_log hpos hg
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog
      linarith only [hlog, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9)]
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using
      (intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hi hle)

theorem sum_log_integral_lower {k : ℕ} (g z : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∑ j, Real.log ((g j)^2+(z j)^2+ε^2)) - 30 * (k:ℝ) ≤
      ∫ t in (0:ℝ)..1, ∑ j, Real.log ((g j+t*z j)^2+ε^2) := by
  rw [intervalIntegral.integral_finsetSum (fun j _ => regularized_log_integrable (g j) (z j) hε)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => log_integral_lower (g j) (z j) hε
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm (k:ℝ) 30] using h


/-- Select a single signed multiplier from a symmetric integral. The free
linear functional cancels exactly. -/
theorem choose_symmetric_shift {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) {L : ℝ}
    (hl : 2 * L ≤ (∫ t in (0:ℝ)..1, f t) + (∫ t in (0:ℝ)..1, f (-t))) :
    ∃ t : ℝ, |t| ≤ 1 ∧ L ≤ f t - c*t := by
  have hs : (Set.Icc (-1:ℝ) 1).Nonempty := ⟨0, by constructor <;> norm_num⟩
  have hcont : Continuous (fun t => f t - c*t) := by fun_prop
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn hs hcont.continuousOn
  refine ⟨s,abs_le.mpr hs,?_⟩
  have hneg : Continuous (fun t => f (-t)) := by fun_prop
  have h₁ : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t => f (-t)) volume 0 1 :=
    hneg.intervalIntegrable _ _
  have hu : (∫ t in (0:ℝ)..1, f t + f (-t)) ≤
      ∫ _t in (0:ℝ)..1, 2 * (f s - c*s) := by
    apply intervalIntegral.integral_mono_on zero_le_one (h₁.add h₂) intervalIntegrable_const
    intro t ht
    obtain ⟨h0,h1⟩ := ht
    have hpos : f t - c*t ≤ f s - c*s :=
      hmax (show t ∈ Set.Icc (-1:ℝ) 1 from ⟨by linarith, h1⟩)
    have hneg' : f (-t) - c*(-t) ≤ f s - c*s :=
      hmax (show -t ∈ Set.Icc (-1:ℝ) 1 from ⟨by linarith, by linarith⟩)
    linarith only [hpos, hneg']
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const,
    sub_zero, one_smul] at hu
  linarith only [hl, hu]

/-- A common signed shift for all rows, allowing an arbitrary linear term. -/
theorem exists_log_shift {k : ℕ} (g z : Fin k → ℝ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, |t| ≤ 1 ∧ (∑ j, Real.log ((g j)^2+(z j)^2+ε^2)) - 30 * (k:ℝ) ≤
      (∑ j, Real.log ((g j+t*z j)^2+ε^2)) - c*t := by
  let f := fun t => ∑ j, Real.log ((g j+t*z j)^2+ε^2)
  have hc : Continuous f := continuous_finsetSum _ fun j _ =>
    Continuous.log (by fun_prop) (by intro; positivity)
  refine choose_symmetric_shift hc c ?_
  have hp := sum_log_integral_lower g z hε
  have hm := sum_log_integral_lower g (-z) hε
  simp only [Pi.neg_apply, neg_sq, mul_neg] at hm
  simp only [f, neg_mul]
  linarith only [hp, hm]

end Slicing
