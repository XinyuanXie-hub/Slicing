module

public import Slicing.Segment
public import Slicing.RadSmall

@[expose] public section

/-!
# A deterministic comparison between covariance and displacement
Maximize the sum of logs over a smaller box. Choose the weights in the
clipped sign experiment to be the positive log deficits at the maximizer.
Two opposite competitors control the entire deficit.
-/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.Frame
variable {n k : ℕ}

private theorem log_majorant {A G b z : ℝ} (ha : 0 < A) (hg : 0 < G)
    (h : A ≤ G + 2*b^2 + 16*z^2) :
    Real.log A - Real.log G ≤ 22 +
      (Real.log (G + (b + z/512)^2) - Real.log G) +
      (Real.log (G + (b - z/512)^2) - Real.log G) := by
  let P := G + (b + z/512)^2
  let Q := G + (b - z/512)^2
  have hp : 0 < P := by unfold P; positivity
  have hq : 0 < Q := by unfold Q; positivity
  have hs : A ≤ 2^21 * (P+Q) := by
    unfold P Q
    linarith only [h, hg, sq_nonneg b]
  have hprod : (P+Q)*G ≤ 2 * P*Q := by
    have hu : G ≤ P := le_add_of_nonneg_right (sq_nonneg _)
    have hv : G ≤ Q := le_add_of_nonneg_right (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hu hq.le, mul_le_mul_of_nonneg_left hv hp.le]
  have hl := Real.log_le_log (mul_pos ha hg)
    (show A*G ≤ 2^22 * P * Q by
      linarith only [mul_le_mul_of_nonneg_right hs hg.le, hprod])
  rw [Real.log_mul ha.ne' hg.ne', Real.log_mul (by positivity) hq.ne',
      Real.log_mul (by positivity) hp.ne', Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  change _ ≤ 22 + (Real.log P - Real.log G) + (Real.log Q - Real.log G)
  linarith only [hl, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_box (x : LogTest n k) {S : Cov n} (hs : S.PosSemidef)
    (A : Fin k → ℝ) (ha : ∀ j, 0 < A j)
    (hA : ∀ j, A j ≤ x.eps^2 + 2*(x.value j)^2 + 2 * quad S (x.normal j)) :
    ∃ u : Fin n → ℝ, (∀ i, (u i)^2 ≤ S i i / 256) ∧
      (∑ j, Real.log (A j)) ≤ logs x u + 1344 * k := by
  obtain ⟨u, hu, hm⟩ := box_gain x (fun i => S i i / 256)
    (fun _ => div_nonneg hs.diag_nonneg (by norm_num))
  let w (j) := max (Real.log (A j) - Real.log (regular x u j)) 0
  obtain ⟨y, hy, hw⟩ := Rad.select x.normal w (fun _ => le_max_right _ _) hs
  let z (i) := y i / 512
  have hz (i) : (z i)^2 ≤ S i i / 256 := by
    unfold z
    linarith only [hy i]
  have hneg (i) : ((-z) i)^2 ≤ S i i / 256 := by simpa only [Pi.neg_apply, neg_sq] using hz i
  have hrow (j) :
      (if quad S (x.normal j) ≤ 8 * (∑ i, x.normal j i * y i)^2 then w j else 0)
      ≤ 22 + gain x u z j + gain x u (-z) j := by
    have hnn : 0 ≤ 22 + gain x u z j + gain x u (-z) j :=
      add_nonneg (add_nonneg (by norm_num) (gain_nn _ _ _ _)) (gain_nn _ _ _ _)
    split
    next h =>
      refine max_le ?_ hnn
      have h' := log_majorant (b := x.value j) (z := ∑ i, x.normal j i * y i)
        (ha j) (reg_pos x u j) (by
          unfold regular
          linarith only [h, hA j, sq_nonneg (eval x u j)])
      have he : eval x z j = x.value j + (∑ i, x.normal j i * y i) / 512 := by
        simp only [eval, z, ← mul_div_assoc, sum_div]
      have he' : eval x (-z) j = x.value j - (∑ i, x.normal j i * y i) / 512 := by
        simp only [eval, z, Pi.neg_apply, mul_neg, sum_neg_distrib, ← mul_div_assoc, sum_div,
          sub_eq_add_neg]
      rw [gain, gain, he, he']
      exact h'
    next => exact hnn
  have hsum := sum_le_sum (s := univ) fun j _ => hrow j
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hh : (∑ j, Real.log (A j)) - logs x u ≤ ∑ j, w j := by
    change _ - (∑ j, Real.log (regular x u j)) ≤ _
    rw [← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_max_left _ _
  refine ⟨u, hu, ?_⟩
  linarith only [hh, hw, hsum, hm z hz, hm (-z) hneg]

end Slicing.RealMove
