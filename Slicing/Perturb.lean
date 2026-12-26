module

public import Slicing.Basic

@[expose] public section

namespace Slicing

open Finset

/-- A positive step smaller than every positive value in a finite family.
The extra element 1 allows the family of positive values to be empty. -/
lemma small_step {ι : Type} [Fintype ι] (f : ι → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 0 < f i → t < f i := by
  classical
  let s := (univ.image f).filter (0 < ·)
  obtain ⟨m, hm, hmin⟩ := exists_min_image (insert 1 s) id (insert_nonempty 1 s)
  have hpos : 0 < m := by
    rcases mem_insert.mp hm with rfl | h
    · exact one_pos
    · exact (mem_filter.mp h).2
  refine ⟨m / 2, half_pos hpos, fun i hi => ?_⟩
  have hf : f i ∈ s := mem_filter.mpr ⟨mem_image_of_mem f (mem_univ i), hi⟩
  exact lt_of_lt_of_le (half_lt_self hpos) (hmin (f i) (mem_insert_of_mem hf))

/-- Perturb the coefficients by t and the offsets by (n+1)t. Every vertex
score decreases strictly, and the step is small enough that each positive
score stays positive and each negative coefficient stays negative. -/
theorem perturb {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} (h : Covers a b) :
    ∃ (a' : Fin k → Fin n → ℝ) (b' : Fin k → ℝ), Covers a' b' ∧
      (∀ j i, a' j i ≠ 0) ∧ (∀ j x, score (a' j) (b' j) (point x) ≠ 0) := by
  let d (x : Vertex n) := (n : ℝ) + 1 - ∑ i, point x i
  have hd (x : Vertex n) : 0 < d x := by
    have hsum : (∑ i, point x i) ≤ (n : ℝ) := by
      calc
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          cases hi : x i <;> simp [point, hi]
        _ = _ := by simp
    unfold d
    linarith
  obtain ⟨u, hu, ha⟩ := small_step (fun p : Fin k × Fin n => -a p.1 p.2)
  obtain ⟨v, hv, hs⟩ := small_step (fun p : Fin k × Vertex n =>
    score (a p.1) (b p.1) (point p.2) / d p.2)
  let t := min u v
  have ht : 0 < t := lt_min hu hv
  let a' (j : Fin k) (i : Fin n) := a j i + t
  let b' (j : Fin k) := b j + ((n : ℝ) + 1) * t
  have shift (j : Fin k) (x : Vertex n) :
      score (a' j) (b' j) (point x) = score (a j) (b j) (point x) - t * d x := by
    simp only [score, a', b', d, add_mul, sum_add_distrib, ← mul_sum]
    ring
  have pos (j : Fin k) (x : Vertex n) (hx : 0 < score (a j) (b j) (point x)) :
      0 < score (a' j) (b' j) (point x) := by
    rw [shift, sub_pos, ← lt_div_iff₀ (hd x)]
    exact lt_of_le_of_lt (min_le_right u v) (hs (j, x) (div_pos hx (hd x)))
  have neg (j : Fin k) (x : Vertex n) (hx : score (a j) (b j) (point x) ≤ 0) :
      score (a' j) (b' j) (point x) < 0 := by
    rw [shift, sub_neg]
    exact hx.trans_lt (mul_pos ht (hd x))
  refine ⟨a', b', ?_, ?_, ?_⟩
  · intro x i
    obtain ⟨j, hj⟩ := h x i
    refine ⟨j, mul_neg_iff.mpr ?_⟩
    rcases mul_neg_iff.mp hj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨pos j _ hx, neg j _ hy.le⟩
    · exact Or.inr ⟨neg j _ hx.le, pos j _ hy⟩
  · intro j i
    change a j i + t ≠ 0
    rcases lt_or_ge (a j i) 0 with hi | hi
    · have hlt : t < -a j i := lt_of_le_of_lt (min_le_left u v) (ha (j, i) (neg_pos.mpr hi))
      exact ne_of_lt (by linarith)
    · exact ne_of_gt (add_pos_of_nonneg_of_pos hi ht)
  · intro j x
    rcases lt_or_ge 0 (score (a j) (b j) (point x)) with hx | hx
    · exact ne_of_gt (pos j x hx)
    · exact ne_of_lt (neg j x hx)

end Slicing
