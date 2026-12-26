module

public import Slicing.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

/-!
# Rounding a separated point on a face of the cube

A rounded score can change by at most twice a single coefficient under a flip.
We first prove the conclusion for any supplied rounding witness. We then derive
such a witness conditionally on the dimension-independent discrepancy statement.
-/

noncomputable section
namespace Slicing

/-- The first-space conclusion of the signing lemma with universal bound
`C`. Every column has Euclidean norm at most one. -/
def LinearDiscrepancy (C : ℝ) : Prop :=
  ∀ {n k : ℕ} (A : Fin k → Fin n → ℝ) (x : Fin n → ℝ),
    (∀ i, |x i| ≤ 1) →
    (∀ i, ∑ j, (A j i) ^ 2 ≤ 1) →
    ∃ v : Vertex n, ∀ j, |∑ i, A j i * (point v i - x i)| ≤ C

variable {n k : ℕ} {a : Fin k → Fin n → ℝ} {b t : Fin k → ℝ}
  {fixed : Finset (Fin n)} {x : Fin n → ℝ} {C δ c : ℝ}

private theorem flip_preserves_sign {s y z r d : ℝ}
    (hround : |y - s| ≤ r) (hflip : |z - y| ≤ d) (hgap : r + d < |s|) :
    0 ≤ y * z := by
  have h := abs_sub_abs_le_abs_sub s y
  rw [abs_sub_comm s y] at h
  have hz : |z - y| < |y| := by linarith
  obtain ⟨hl, hu⟩ := abs_lt.mp hz
  rcases le_total y 0 with hy | hy
  · rw [abs_of_nonpos hy] at hu
    exact mul_nonneg_of_nonpos_of_nonpos hy (by linarith)
  · rw [abs_of_nonneg hy] at hl
    exact mul_nonneg hy (by linarith)

/-- A witness with the indicated score errors leaves every free edge at that
vertex unsliced. A cover can then have only fixed directions. -/
theorem card_le_fixed_of_witness
    (hcover : Covers a b) (ht : ∀ j, 0 < t j) (hδ : 0 < δ)
    (hsep : ∀ j, c * t j ≤ |score (a j) (b j) x|)
    (hcol : ∀ i ∉ fixed, ∑ j, (a j i / t j) ^ 2 ≤ δ ^ 2)
    (hsmall : (C + 2) * δ < c)
    (v : Vertex n)
    (hw : ∀ j, |score (a j) (b j) (point v) - score (a j) (b j) x| ≤ C * δ * t j) :
    n ≤ fixed.card := by
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ fixed := by
    intro i _
    by_contra hi
    obtain ⟨j, hj⟩ := hcover v i
    have hsq : (a j i / t j) ^ 2 ≤ δ ^ 2 :=
      (Finset.single_le_sum (f := fun l => (a l i / t l) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (hcol i hi)
    have ha := abs_le_of_sq_le_sq hsq hδ.le
    rw [abs_div, abs_of_pos (ht j), div_le_iff₀ (ht j)] at ha
    have hflip : |score (a j) (b j) (point (flipAt v i)) -
        score (a j) (b j) (point v)| ≤ 2 * δ * t j := by
      have hv : |point v i| = 1 := by
        unfold point
        cases v i <;> simp
      rw [score_flip, sub_right_comm, sub_self, zero_sub, abs_neg,
        abs_mul, hv, mul_one, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith
    have hgap : C * δ * t j + 2 * δ * t j < |score (a j) (b j) x| := by
      linarith only [mul_lt_mul_of_pos_right hsmall (ht j), hsep j]
    exact hj.not_ge (flip_preserves_sign (hw j) hflip hgap)
  simpa using Finset.card_le_card hsub

/-- Scale each row by its target and zero the fixed columns. After rounding,
restore the prescribed signs on those columns. -/
theorem exists_rounding_on_face
    (ht : ∀ j, 0 < t j) (hδ : 0 < δ)
    (hcol : ∀ i ∉ fixed, ∑ j, (a j i / t j) ^ 2 ≤ δ ^ 2)
    (hdisc : LinearDiscrepancy C)
    (hx : ∀ i, |x i| ≤ 1) (hfixed : ∀ i ∈ fixed, |x i| = 1) :
    ∃ v : Vertex n, (∀ i ∈ fixed, point v i = x i) ∧
      ∀ j, |score (a j) (b j) (point v) - score (a j) (b j) x| ≤ C * δ * t j := by
  classical
  let A (j : Fin k) (i : Fin n) := if i ∈ fixed then 0 else (a j i / t j) / δ
  have hA : ∀ i, ∑ j, (A j i) ^ 2 ≤ 1 := by
    intro i
    by_cases hi : i ∈ fixed
    · simp [A, hi]
    · simp only [A, ite_eq_right hi, div_pow, ← Finset.sum_div]
      rw [div_le_one (sq_pos_of_pos hδ)]
      simpa only [div_pow] using hcol i hi
  obtain ⟨u, hu⟩ := hdisc A x hx hA
  let v : Vertex n := fun i => if i ∈ fixed then decide (0 ≤ x i) else u i
  have hv : ∀ i ∈ fixed, point v i = x i := by
    intro i hi
    have he := hfixed i hi
    by_cases hxi : 0 ≤ x i
    · rw [abs_of_nonneg hxi] at he
      simpa [point, v, hi, hxi] using he.symm
    · rw [abs_of_neg (lt_of_not_ge hxi)] at he
      have hxneg : -1 = x i := by linarith
      simpa [point, v, hi, hxi] using hxneg
  refine ⟨v, hv, ?_⟩
  intro j
  have hsum : score (a j) (b j) (point v) - score (a j) (b j) x =
      (∑ i, A j i * (point u i - x i)) * δ * t j := by
    unfold score
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : i ∈ fixed
    · simp [hv i hi, A, hi]
    · have hv' : point v i = point u i := by simp [point, v, hi]
      simp only [A, ite_eq_right hi, hv', ← mul_sub]
      rw [mul_right_comm (_ / δ) _ δ, div_mul_cancel₀ _ hδ.ne',
        mul_right_comm _ _ (t j), div_mul_cancel₀ _ (ht j).ne']
  rw [hsum, abs_mul, abs_mul, abs_of_pos (ht j), abs_of_pos hδ]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hu j) hδ.le) (ht j).le

/-- A separated point on a face of a strictly covered cube with small
normalized columns in all free directions forces the face to be a vertex,
assuming the signing bound. -/
theorem card_le_fixed_of_discrepancy
    (hcover : Covers a b) (ht : ∀ j, 0 < t j) (hδ : 0 < δ)
    (hsep : ∀ j, c * t j ≤ |score (a j) (b j) x|)
    (hcol : ∀ i ∉ fixed, ∑ j, (a j i / t j) ^ 2 ≤ δ ^ 2)
    (hsmall : (C + 2) * δ < c)
    (hdisc : LinearDiscrepancy C)
    (hx : ∀ i, |x i| ≤ 1) (hfixed : ∀ i ∈ fixed, |x i| = 1) :
    n ≤ fixed.card := by
  obtain ⟨v, _, hw⟩ := exists_rounding_on_face (b := b) ht hδ hcol hdisc hx hfixed
  exact card_le_fixed_of_witness hcover ht hδ hsep hcol hsmall v hw

end Slicing
