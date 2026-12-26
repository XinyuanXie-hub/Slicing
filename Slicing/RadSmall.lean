module

public import Slicing.RadClip

@[expose] public section

/-! A lower tail estimate from just the first two even moments and the
empirical covariance of truncation errors. -/
namespace Slicing.Rad
open Finset
variable {n : ℕ}

private theorem minorant (z y q : ℝ) (hq : 0 ≤ q) :
    8 * q * z^2 - z^4 - 2 * q^2 ≤
      16 * q^2 * (if q ≤ 8 * y^2 then (1 : ℝ) else 0) + 16 * q * (z-y)^2 := by
  split
  next => linarith only [sq_nonneg (4*q - z^2), sq_nonneg q, mul_nonneg hq (sq_nonneg (z-y))]
  next hy =>
    have hz : z^2 ≤ q / 4 + 2 * (z-y)^2 := by linarith only [hy, sq_nonneg (z-2*y)]
    linarith only [mul_le_mul_of_nonneg_left hz hq, sq_nonneg (z^2)]

theorem small_ball {q e : ℝ} {z y : Vertex n → ℝ} (hq : 0 < q)
    (h2 : (∑ x, z x ^ 2) = (Fintype.card (Vertex n) : ℝ) * q)
    (h4 : (∑ x, z x ^ 4) ≤ (Fintype.card (Vertex n) : ℝ) * (3 * q^2))
    (he : 8 * (∑ x, (z x - y x)^2) = (Fintype.card (Vertex n) : ℝ) * e) :
    3 * (Fintype.card (Vertex n) : ℝ) ≤
      16 * (∑ x, if q ≤ 8 * (y x)^2 then (1 : ℝ) else 0) +
      2 * (Fintype.card (Vertex n) : ℝ) * (e/q) := by
  have h := sum_le_sum (s := univ) fun x _ => minorant (z x) (y x) q hq.le
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, h2] at h
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hq)
  rw [add_mul, mul_assoc _ (e/q), sq q, ← mul_assoc (e/q), div_mul_cancel₀ e hq.ne']
  linarith only [h, h4, congrArg (fun t : ℝ => t * q) he]

open Slicing.Frame

private theorem one_row {r p a e w : ℝ} {z y : Vertex n → ℝ}
    (hr : 0 ≤ r) (hp : 0 ≤ p) (ha : 0 < a) (hpos : 0 < r → a = r)
    (he : 0 ≤ e) (hw : 0 ≤ w)
    (h2 : (∑ x, z x ^ 2) = (Fintype.card (Vertex n) : ℝ) * (r+p))
    (h4 : (∑ x, z x ^ 4) ≤ (Fintype.card (Vertex n) : ℝ) * (3 * (r+p)^2))
    (herr : 8 * (∑ x, (z x - y x)^2) = (Fintype.card (Vertex n) : ℝ) * e) :
    3 * (Fintype.card (Vertex n) : ℝ) * w ≤
      16 * (∑ x, if r ≤ 8 * (y x)^2 then w else 0) +
      2 * (Fintype.card (Vertex n) : ℝ) * (w * (e / (a+p))) := by
  rcases hr.eq_or_lt with hz | h
  · subst r
    have eq (x : Vertex n) : (if 0 ≤ 8 * (y x)^2 then w else 0) = w := ite_eq_left (by positivity)
    simp only [eq, sum_const, card_univ, nsmul_eq_mul]
    exact le_add_of_le_of_nonneg
      (by linarith only [show 0 ≤ (Fintype.card (Vertex n) : ℝ) * w by positivity]) (by positivity)
  rw [hpos h]
  have hb := small_ball (add_pos_of_pos_of_nonneg h hp) h2 h4 herr
  have hs : w * (∑ x, if r + p ≤ 8 * (y x)^2 then (1:ℝ) else 0) ≤
      ∑ x, if r ≤ 8 * (y x)^2 then w else 0 := by
    rw [mul_sum]
    refine sum_le_sum (fun x _ => ?_)
    split
    next h' => rw [ite_eq_left ((le_add_of_nonneg_right hp).trans h'), mul_one]
    next => rw [mul_zero]; split <;> simp [hw]
  linarith only [mul_le_mul_of_nonneg_left hb hw, hs]

/-- For any prescribed nonnegative weights, a single deterministic vector
obeys all caps and realizes the target variance up to a factor eight on a
set of rows of total weight at least 1/16 of the original total weight. -/
theorem select {k : ℕ} (v : Fin k → Fin n → ℝ) (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j)
    {S : Cov n} (hs : S.PosSemidef) :
    ∃ y : Fin n → ℝ, (∀ i, (y i)^2 ≤ 1024 * S i i) ∧
      (∑ j, w j) ≤ 16 * ∑ j, if quad S (v j) ≤ 8 * (∑ i, v j i * y i)^2 then w j else 0 := by
  let d := fun i => S i i
  let a := fun j => if 0 < quad S (v j) then quad S (v j) else 1
  have ha (j) : 0 < a j := by unfold a; split <;> first | assumption | norm_num
  have hd (i) : 0 ≤ d i := hs.diag_nonneg
  obtain ⟨P, hP, hopt⟩ := weighted_support ha hd v w
  have hdiag (i) : (S+P) i i ≤ 2 * d i := by
    rw [Matrix.add_apply, two_mul]
    exact add_le_add le_rfl (hP.2 i)
  obtain ⟨X,Y,E,hE,hY,hZ⟩ := clipped (hs.add hP.1) hdiag
  have herr : (∑ j, w j * (quad E (v j) / (a j + quad P (v j)))) ≤ ∑ j, w j := by
    refine (hopt E hE).trans (sum_le_sum fun j _ => ?_)
    apply mul_le_of_le_one_right (hw j)
    rw [div_le_one (add_pos_of_pos_of_nonneg (ha j) (quad_nn hP.1 _))]
    exact le_add_of_nonneg_left (ha j).le
  let N : ℝ := Fintype.card (Vertex n)
  let A := fun (x : Vertex n) j =>
    if quad S (v j) ≤ 8 * (∑ i, v j i * Y x i)^2 then w j else 0
  have hrow (j) : 3 * N * w j ≤ 16 * (∑ x, A x j) +
      2 * N * (w j * (quad E (v j) / (a j + quad P (v j)))) := by
    have h := hZ (v j)
    rw [show quad (S+P) (v j) = quad S (v j) + quad P (v j) by
       rw [quad, Matrix.add_mulVec, dotProduct_add]; rfl] at h
    exact one_row (z := fun x => ∑ i, v j i * X x i)
      (y := fun x => ∑ i, v j i * Y x i) (quad_nn hs _) (quad_nn hP.1 _) (ha j)
      (fun he => ite_eq_left he) (quad_nn hE.1 _) (hw j) h.1 h.2.1 h.2.2
  have htot := sum_le_sum (s := univ) fun j _ => hrow j
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_comm] at htot
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have ex : ∃ x, (∑ j, w j) ≤ 16 * ∑ j, A x j := by
    by_contra! h
    have bad := sum_lt_sum_of_nonempty univ_nonempty (fun x _ => h x)
    rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul] at bad
    change 16 * (∑ x, ∑ j, A x j) < N * ∑ j, w j at bad
    linarith only [bad, htot, mul_le_mul_of_nonneg_left herr hN]
  obtain ⟨x,hx⟩ := ex
  exact ⟨Y x, hY x, hx⟩

end Slicing.Rad
