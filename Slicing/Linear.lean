module

public import Slicing.Rounding

@[expose] public section

/-!
# From signing to rounding

First round the residual point `2x - sign(x)` recursively. Its rounded signs
and `sign(x)` have midpoint coordinates in `{-1, 0, 1}`. A signing on just
the zero coordinates finishes the step. Thus a previous error bound `D`
becomes `36 + D/2`.
-/

noncomputable section
namespace Slicing

/-- A uniform signing bound for matrices with columns of norm at most one. -/
def Signs36 : Prop :=
  ∀ {n k : ℕ} (a : Fin k → Fin n → ℝ), (∀ i, ∑ j, (a j i)^2 ≤ 1) →
    ∃ v : Vertex n, ∀ j, |∑ i, a j i * point v i| ≤ 36

private theorem round_iterate (h : Signs36) {n k : ℕ} (a : Fin k → Fin n → ℝ)
    (ha : ∀ i, ∑ j, (a j i)^2 ≤ 1) (m : ℕ) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ∃ v : Vertex n, ∀ j, |∑ i, a j i * (point v i - x i)| ≤ 72 + 2 * n / 2^m := by
  induction m generalizing x with
  | zero =>
    refine ⟨fun _ => true, ?_⟩
    intro j
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, (2 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        have hs : (a j i)^2 ≤ 1 :=
          (Finset.single_le_sum (f := fun l => (a l i)^2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (ha i)
        have hb : |a j i| ≤ 1 := abs_le_of_sq_le_sq (by simpa using hs) zero_le_one
        rw [abs_mul]
        apply (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans
        simp only [one_mul, point, ↓reduceIte]
        exact (abs_sub _ _).trans (by rw [abs_one]; linarith [hx i])
      _ ≤ _ := by simp; linarith
  | succ m ih =>
    let s : Vertex n := fun i => decide (0 ≤ x i)
    let y (i : Fin n) := 2 * x i - point s i
    have hy : ∀ i, |y i| ≤ 1 := by
      intro i
      obtain ⟨hl, hr⟩ := abs_le.mp (hx i)
      rw [abs_le]
      by_cases hi : 0 ≤ x i <;> constructor <;> simp [y, point, s, hi] <;> linarith
    obtain ⟨u, hu⟩ := ih y hy
    let B (j : Fin k) (i : Fin n) := if s i = u i then 0 else a j i
    have hB : ∀ i, ∑ j, (B j i)^2 ≤ 1 := by
      intro i
      by_cases hi : s i = u i
      · simp [B, hi]
      · simpa [B, hi] using ha i
    obtain ⟨v, hv⟩ := h B hB
    let w : Vertex n := fun i => if s i = u i then s i else v i
    refine ⟨w, ?_⟩
    intro j
    have he :
        (∑ i, a j i * (point w i - x i)) =
        (∑ i, B j i * point v i) + (∑ i, a j i * (point u i - y i)) / 2 := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rcases Bool.eq_false_or_eq_true (s i) with hs | hs <;>
        rcases Bool.eq_false_or_eq_true (u i) with hu' | hu' <;>
        simp [w, y, B, point, hs, hu', mul_sub] <;> ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc
      _ ≤ 36 + (72 + 2 * (n : ℝ) / 2^m) / 2 :=
        add_le_add (hv j) (div_le_div_of_nonneg_right (hu j) (show (0 : ℝ) ≤ 2 by norm_num))
      _ = 72 + 2 * (n : ℝ) / 2^(m + 1) := by rw [pow_succ]; ring

/-- A signing bound of 36 suffices for linear discrepancy at most 73. -/
theorem linearDiscrepancy_of_signs36 (h : Signs36) : LinearDiscrepancy 73 := by
  intro n k a x hx ha
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * (n : ℝ)) (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨v, hv⟩ := round_iterate h a ha m x hx
  refine ⟨v, fun j => (hv j).trans ?_⟩
  have hlast : 2 * (n : ℝ) / 2^m ≤ 1 := (div_le_one (by positivity)).mpr hm.le
  linarith

end Slicing
