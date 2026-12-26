module

public import Slicing.LogTest
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
The baseline in §1 uses the exceptional rows only in its covariance term.
Setting the other normals to zero retains their original log terms. The
price on the trace can only increase and the diagonal cap can only shrink.
-/
noncomputable section
namespace Slicing
variable {n k : ℕ}

structure Allowance (n k : ℕ) where
  test : LogTest n k
  exceptional : Finset (Fin k)
  baseCap : ℝ
  basePrice : ℝ
  cap_nn : 0 ≤ baseCap
  cap_le : baseCap ≤ test.cap
  price_ge : test.p ≤ basePrice
  unit : ℝ
  unit_ge : 1 ≤ unit
  extra : ℝ
  extra_nn : 0 ≤ extra

namespace Allowance
variable (x : Allowance n k)

def baseline : LogTest n k :=
  { x.test with
    normal := fun j => if j ∈ x.exceptional then x.test.normal j else 0
    rad := 0
    rad_nn := le_rfl
    cap := x.baseCap
    cap_nn := x.cap_nn
    p := x.basePrice }

theorem base_le : x.baseline.best ≤ x.test.best := by
  obtain ⟨D, U, h, e⟩ := x.baseline.attained
  have hd : D = 0 := funext fun i => abs_nonpos_iff.mp ((h i).1 : |D i| ≤ 0)
  subst D
  rw [e]
  have hu : x.test.admissible 0 U := fun i =>
    ⟨(h i).1.trans x.test.rad_nn, (h i).2.trans x.cap_le⟩
  apply le_trans _ (x.test.le_best hu)
  unfold LogTest.payoff
  apply sub_le_sub
  · refine sub_le_sub (sub_le_sub (Finset.sum_le_sum ?_) le_rfl) le_rfl
    intro j _
    by_cases hj : j ∈ x.exceptional
    · simp only [baseline, hj, ite_true, le_refl]
    · simp only [baseline, hj, ite_false, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero]
      apply Real.log_le_log
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos x.test.eps_pos)
      · exact add_le_add_left (le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _
  · exact mul_le_mul_of_nonneg_right x.price_ge
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

def beta := x.test.best - x.baseline.best

def joint := x.beta + x.unit * (x.exceptional.card : ℝ) + x.extra

def gap (D : Fin n → ℝ) (U : Fin n → Fin n → ℝ) :=
  x.baseline.best + x.beta - x.test.payoff D U

theorem gap_nonneg {D U} (h : x.test.admissible D U) : 0 ≤ x.gap D U := by
  unfold gap beta
  linarith only [x.test.le_best h]

theorem gap_zero : ∃ D U, x.test.admissible D U ∧ x.gap D U = 0 := by
  obtain ⟨D, U, h, e⟩ := x.test.attained
  exact ⟨D, U, h, by unfold gap beta; linarith only [e]⟩

theorem least {b : ℝ}
    (h : ∀ D U, x.test.admissible D U → x.test.payoff D U ≤ x.baseline.best + b) :
    x.beta ≤ b := by
  obtain ⟨D, U, ha, he⟩ := x.test.attained
  unfold beta
  linarith only [h D U ha, he]

theorem exception_bound : (x.exceptional.card : ℝ) ≤ x.joint := by
  have h := mul_le_mul_of_nonneg_right x.unit_ge (Nat.cast_nonneg (α := ℝ) x.exceptional.card)
  unfold joint beta
  linarith only [x.base_le, x.extra_nn, h]

theorem nonneg : 0 ≤ x.joint := (Nat.cast_nonneg _).trans x.exception_bound

theorem no_exceptions (h : x.joint < 1) : x.exceptional = ∅ := by
  have hc := x.exception_bound.trans_lt h
  have hn : x.exceptional.card < 1 := by exact_mod_cast hc
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn))

/-- The same outgoing data have to work for every test. -/
theorem compare {c t : ℝ}
    (h : ∀ D U, x.test.admissible D U → 0 ≤ t * x.gap D U + c) : 0 ≤ c := by
  obtain ⟨D, U, ha, hz⟩ := x.gap_zero
  simpa only [hz, mul_zero, zero_add] using h D U ha

end Allowance
end Slicing
