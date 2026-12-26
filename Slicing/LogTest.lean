module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The logarithmic test in (4), before subtracting its baseline. A covariance is
represented by a square factor U. Its diagonal entries are the squared row
lengths of U, and its trace is the sum of those lengths squared.
-/

@[expose] public section

noncomputable section
namespace Slicing

/-- The data of the regularized finite-dimensional test in (4).
The field `ap` stores the coefficient of the squared displacement. -/
structure LogTest (n k : ℕ) where
  normal : Fin k → Fin n → ℝ
  value : Fin k → ℝ
  slope : Fin n → ℝ
  ap : ℝ
  p : ℝ
  eps : ℝ
  eps_pos : 0 < eps
  rad : ℝ
  cap : ℝ
  rad_nn : 0 ≤ rad
  cap_nn : 0 ≤ cap

namespace LogTest

variable {n k : ℕ} (x : LogTest n k)

/-- The displacement box and the diagonal cap on the covariance `U Uᵀ`. -/
def admissible (D : Fin n → ℝ) (U : Fin n → Fin n → ℝ) : Prop :=
  ∀ i, |D i| ≤ x.rad ∧ (∑ h, (U i h) ^ 2) ≤ x.cap

/-- The regularized sum of logarithms minus the linear and quadratic terms. -/
def payoff (D : Fin n → ℝ) (U : Fin n → Fin n → ℝ) : ℝ :=
  (∑ j, Real.log ((x.value j + ∑ i, x.normal j i * D i) ^ 2 +
    (∑ h, (∑ i, x.normal j i * U i h) ^ 2) + x.eps ^ 2)) -
  (∑ i, x.slope i * D i) - x.ap * (∑ i, (D i) ^ 2) -
  x.p * (∑ i, ∑ h, (U i h) ^ 2)

def tests : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
  {z | x.admissible z.1 z.2}

theorem zero_admissible : x.admissible 0 0 := by
  intro i
  simp [x.rad_nn, x.cap_nn]

theorem isClosed_tests : IsClosed x.tests := by
  unfold tests admissible
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  rw [Set.ofPred_and]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- Each entry of an admissible factor is bounded by the square root of the cap. -/
theorem abs_factor_le {D U} (h : x.admissible D U) (i l : Fin n) :
    |U i l| ≤ Real.sqrt x.cap := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact (Finset.single_le_sum (f := fun j => (U i j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ l)).trans (h i).2

theorem isCompact_tests : IsCompact x.tests := by
  let b : (Fin n → ℝ) × (Fin n → Fin n → ℝ) :=
    (fun _ => x.rad, fun _ _ => Real.sqrt x.cap)
  refine (isCompact_Icc (a := -b) (b := b)).of_isClosed_subset x.isClosed_tests ?_
  rintro ⟨D, U⟩ (h : x.admissible D U)
  exact ⟨⟨fun i => (abs_le.mp (h i).1).1,
          fun i l => (abs_le.mp (x.abs_factor_le h i l)).1⟩,
         ⟨fun i => (abs_le.mp (h i).1).2,
          fun i l => (abs_le.mp (x.abs_factor_le h i l)).2⟩⟩

theorem continuous_payoff :
    Continuous (fun z : (Fin n → ℝ) × (Fin n → Fin n → ℝ) => x.payoff z.1 z.2) := by
  unfold payoff
  refine Continuous.sub (Continuous.sub (Continuous.sub ?_ (by fun_prop))
    (by fun_prop)) (by fun_prop)
  apply continuous_finsetSum
  intro j _
  apply Continuous.log (by fun_prop)
  intro z
  exact (add_pos_of_nonneg_of_pos
    (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (sq_pos_of_pos x.eps_pos)).ne'

/-- The maximum of the raw test before subtraction of the baseline. -/
def best : ℝ := sSup ((fun z => x.payoff z.1 z.2) '' x.tests)

theorem best_spec : IsGreatest ((fun z => x.payoff z.1 z.2) '' x.tests) x.best := by
  have hne : x.tests.Nonempty := ⟨(0, 0), x.zero_admissible⟩
  obtain ⟨v, hv⟩ := (x.isCompact_tests.image x.continuous_payoff).exists_isGreatest
    (hne.image _)
  rwa [best, hv.csSup_eq]

theorem attained : ∃ D U, x.admissible D U ∧ x.best = x.payoff D U := by
  obtain ⟨⟨D, U⟩, h, he⟩ := x.best_spec.1
  exact ⟨D, U, h, he.symm⟩

theorem le_best {D U} (h : x.admissible D U) : x.payoff D U ≤ x.best :=
  x.best_spec.2 ⟨(D, U), h, rfl⟩

end LogTest
end Slicing
