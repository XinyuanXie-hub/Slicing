module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Lattice.Nat

@[expose] public section

noncomputable def Slicing.S (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ),
    ∀ (x : Fin n → Bool) (i : Fin n), ∃ j : Fin k,
      |(∑ r ∈ Finset.univ.erase i, if x r then a j r else -a j r) - b j| < |a j i|}

open Slicing Filter

theorem strict_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n / (Real.sqrt (Real.log n) * Real.log (Real.log n)) ≤ S n := by
  sorry
