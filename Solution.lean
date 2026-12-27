module

public import Slicing.PaperRunComplete

open Slicing Filter

public theorem strict_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n / (Real.sqrt (Real.log n) * Real.log (Real.log n)) ≤ S n :=
  Paper.lower_bound_of_construction Paper.Run.construction
