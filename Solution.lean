module

public import Slicing.PaperRunComplete
public import Slicing.PaperEq16
public import Slicing.PaperCorrectionMapSign
public import Slicing.PaperFallMomentsReady
public import Slicing.PaperLiftEnergyConstruction
public import Slicing.PaperMotionClipError
public import Slicing.SecondRound

@[expose] public section

/-! # The manuscript lower bound

The reductions are retained for independent checks. The last theorem
uses the geometric construction proved in Slicing.Paper.Run. -/
open Slicing Slicing.Manuscript Filter

theorem strict_bound_of_geometric_induction (h : GeometricInduction) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n / (Real.sqrt (Real.log n) * Real.log (Real.log n)) ≤ S n :=
  bound_of_restrictions h

/-- Page 1, starting with the vertex statement and the countersequence.
This reduction takes the target-face construction as input. -/
theorem strict_bound_of_construction (h : Slicing.Paper.Construction) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n / (Real.sqrt (Real.log n) * Real.log (Real.log n)) ≤ S n :=
  Slicing.Paper.lower_bound_of_construction h

/-- The unconditional single target in Challenge.lean. -/
theorem strict_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n / (Real.sqrt (Real.log n) * Real.log (Real.log n)) ≤ S n :=
  strict_bound_of_construction Slicing.Paper.Run.construction
end
