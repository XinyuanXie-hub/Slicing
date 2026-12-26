module

public import Slicing.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Minimum size of a strict slicing family

The coordinate planes cover every edge, so the minimum exists in every
dimension, including dimension zero.
-/

noncomputable section
namespace Slicing

/-- The plane with equation `x i = 0` slices every edge in direction `i`. -/
theorem coordinate_cover (n : ℕ) :
    Covers (n := n) (k := n) (fun j i => if i = j then 1 else 0) (fun _ => 0) := by
  intro x i
  refine ⟨i, ?_⟩
  have hscore (y : Vertex n) :
      score (fun l => if l = i then 1 else 0) 0 (point y) = point y i := by
    simp [score, ite_mul]
  rw [hscore, hscore]
  unfold point flipAt
  simp only [Function.update_self]
  cases x i <;> norm_num

theorem exists_cover (n : ℕ) :
    ∃ (k : ℕ) (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ), Covers a b :=
  ⟨n, _, _, coordinate_cover n⟩

/-- The two endpoint scores have product equal to the squared midpoint
score minus the squared coefficient in the edge direction. -/
theorem strict_midpoint {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (x : Vertex n) (i : Fin n) :
    score a b (point x) * score a b (point (flipAt x i)) < 0 ↔
    |(∑ r ∈ Finset.univ.erase i, if x r then a r else -a r) - b| < |a i| := by
  let m := (∑ r ∈ Finset.univ.erase i, if x r then a r else -a r) - b
  have hs : score a b (point x) = m + a i * point x i := by
    unfold score m
    rw [← Finset.univ.sum_erase_add (fun r => a r * point x r) (Finset.mem_univ i)]
    simp only [point, mul_ite, mul_one, mul_neg]
    ring
  have hp : score a b (point x) * score a b (point (flipAt x i)) = m^2 - (a i)^2 := by
    rw [score_flip, hs]
    unfold point
    cases x i <;> simp <;> ring
  rw [hp, sub_neg, sq_lt_sq]

/-- The least number of affine hyperplanes strictly slicing every cube edge. -/
def S (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ),
    ∀ (x : Fin n → Bool) (i : Fin n), ∃ j : Fin k,
      |(∑ r ∈ Finset.univ.erase i, if x r then a j r else -a j r) - b j| < |a j i|}

theorem S_eq_endpoint_min (n : ℕ) :
    S n = sInf {k : ℕ | ∃ (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ), Covers a b} := by
  simp only [S, Covers, strict_midpoint]

theorem S_spec (n : ℕ) :
    ∃ (a : Fin (S n) → Fin n → ℝ) (b : Fin (S n) → ℝ), Covers a b := by
  rw [S_eq_endpoint_min]
  exact Nat.sInf_mem (s := {k : ℕ | ∃ (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ), Covers a b})
    (exists_cover n)

theorem S_le {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} (h : Covers a b) :
    S n ≤ k := by
  rw [S_eq_endpoint_min]
  exact Nat.sInf_le ⟨a, b, h⟩

theorem S_le_n (n : ℕ) : S n ≤ n := S_le (coordinate_cover n)

theorem S_pos {n : ℕ} (hn : 0 < n) : 0 < S n := by
  obtain ⟨a, b, hc⟩ := S_spec n
  obtain ⟨j, _⟩ := hc (fun _ => false) ⟨0, hn⟩
  exact lt_of_le_of_lt (Nat.zero_le j.val) j.isLt

end Slicing
