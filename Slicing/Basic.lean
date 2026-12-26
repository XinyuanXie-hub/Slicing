module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Slicing

abbrev Vertex (n : ℕ) := Fin n → Bool

variable {n k : ℕ}

def point (x : Vertex n) (i : Fin n) : ℝ := if x i then 1 else -1

def flipAt (x : Vertex n) (i : Fin n) : Vertex n := Function.update x i (!x i)

def score (a : Fin n → ℝ) (b : ℝ) (z : Fin n → ℝ) : ℝ := (∑ i, a i * z i) - b

def Covers (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ) : Prop :=
  ∀ (x : Vertex n) (i : Fin n), ∃ j : Fin k,
    score (a j) (b j) (point x) * score (a j) (b j) (point (flipAt x i)) < 0

theorem score_flip (a : Fin n → ℝ) (b : ℝ) (x : Vertex n) (i : Fin n) :
    score a b (point (flipAt x i)) = score a b (point x) - 2 * a i * point x i := by
  have hd : ∑ j, (a j * point (flipAt x i) j - a j * point x j) =
      -(2 * a i * point x i) := by
    rw [Finset.sum_eq_single i]
    · unfold point flipAt
      simp only [Function.update_self]
      cases x i <;> simp <;> ring
    · intro j _ hji
      simp [point, flipAt, Function.update_of_ne hji]
    · simp
  rw [Finset.sum_sub_distrib] at hd
  unfold score
  linarith

end Slicing
