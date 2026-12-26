module

public import Slicing.RadFour
public import Slicing.Frame

@[expose] public section

/-! A finite covariance experiment for the initialization in §5. Its
coordinates are truncated at 32 √d. The empirical matrix of truncation
errors, multiplied by eight, is again feasible at caps d. -/
noncomputable section
namespace Slicing.Rad
open Slicing.Frame Finset

variable {n : ℕ}

private def clip (d x : ℝ) : ℝ := if x^2 ≤ 1024*d then x else 0

private theorem clip_bound {d : ℝ} (hd : 0 ≤ d) (x : ℝ) : (clip d x)^2 ≤ 1024*d := by
  unfold clip
  split
  · assumption
  · simp; positivity

private theorem clip_mass {d : ℝ} (v : Fin n → ℝ) (hv : ∑ i, v i ^ 2 ≤ 2*d) :
    let X := fun x : Vertex n => ∑ i, v i * point x i
    8 * (∑ x, (X x - clip d (X x))^2) ≤ (Fintype.card (Vertex n) : ℝ) * d := by
  intro X
  let N : ℝ := Fintype.card (Vertex n)
  have hn : 0 ≤ N := by unfold N; positivity
  have hv0 : 0 ≤ ∑ i, v i ^ 2 := by positivity
  have hd : 0 ≤ d := by linarith only [hv0,hv]
  rcases hd.eq_or_lt with he | hp
  · have e (z : ℝ) : (z - clip d z)^2 ≤ z^2 := by
      unfold clip
      split <;> simp [sq_nonneg]
    have h := sum_le_sum (s := univ) fun x => fun _ => e (X x)
    unfold X at h ⊢
    rw [second] at h
    unfold N at hn
    linarith only [h, he, mul_le_mul_of_nonneg_left hv hn, congrArg (fun a : ℝ =>
      (Fintype.card (Vertex n) : ℝ) * a) he]
  · have e (z : ℝ) : 1024*d * (z - clip d z)^2 ≤ z^4 := by
      unfold clip
      split
      · simp; positivity
      next h =>
        rw [sub_zero]
        exact (mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg z)).trans_eq (by ring)
    have h := sum_le_sum (s := univ) fun x => fun _ => e (X x)
    rw [← mul_sum] at h
    have h4 : (∑ x, X x ^ 4) ≤ N * (3 * (2*d)^2) :=
      (fourth v).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv 2) (by norm_num)) hn)
    change _ ≤ N*d
    apply le_of_mul_le_mul_left _ hp
    linarith only [h, h4, mul_nonneg hn (sq_nonneg d)]

theorem clipped {d : Fin n → ℝ} {S : Cov n} (h : S.PosSemidef) (hd : ∀ i, S i i ≤ 2 * d i) :
    ∃ (X Y : Vertex n → Fin n → ℝ) (E : Cov n), feasible d E ∧
      (∀ x i, (Y x i)^2 ≤ 1024 * d i) ∧ ∀ v : Fin n → ℝ,
      (∑ x, (∑ i, v i * X x i)^2) = (Fintype.card (Vertex n) : ℝ) * quad S v ∧
      (∑ x, (∑ i, v i * X x i)^4) ≤ (Fintype.card (Vertex n) : ℝ) * (3 * (quad S v)^2) ∧
      8 * (∑ x, ((∑ i, v i * X x i) - (∑ i, v i * Y x i))^2) =
        (Fintype.card (Vertex n) : ℝ) * quad E v := by
  obtain ⟨U,rfl⟩ := factor h
  simp only [gram_diag] at hd
  let N : ℝ := Fintype.card (Vertex n)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let X : Vertex n → Fin n → ℝ := fun x i => ∑ j, U i j * point x j
  let Y : Vertex n → Fin n → ℝ := fun x i => clip (d i) (X x i)
  let W : Vertex n → Fin n → ℝ := fun x i => X x i - Y x i
  let w : Vertex n → ℝ := fun _ => 8 / N
  refine ⟨X,Y,moment w W, ⟨moment_psd (w := w) (fun _ => by unfold w; positivity) W, ?_⟩, ?_, ?_⟩
  · intro i
    rw [moment_diag]
    simp only [w, ← mul_sum]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hn).mpr ((clip_mass (U i) (hd i)).trans_eq (mul_comm N (d i)))
  · intro x i
    apply clip_bound
    linarith only [hd i, show 0 ≤ ∑ j, U i j ^ 2 by positivity]
  · intro v
    have e (x : Vertex n) : (∑ i, v i * X x i) =
        ∑ j, (∑ i, v i * U i j) * point x j := by
      simp only [X, mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
    rw [gram_quad]
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [e]; exact second _
    · simp_rw [e]; exact fourth _
    · rw [moment_quad]
      simp only [dotProduct, W, w, mul_sub, sum_sub_distrib, ← mul_sum]
      change 8 * _ = N * (8 / N * _)
      rw [← mul_assoc, mul_div_cancel₀ _ hn.ne']

end Slicing.Rad
