module

public import Slicing.Frame

@[expose] public section

/-!
# The derivative remainder in §5.1

For the prescribed covariance T and an optimizer S, the exact identity keeps
both nonnegative remainders separate. The displacement estimate uses two
rank-one comparison directions. The hypotheses are segment tests so the
same argument also applies to the constrained optimization over the free
block and one scalar on the deleted block.
-/

noncomputable section
namespace Slicing.Frame
open Matrix Finset
variable {n k : ℕ} {S T : Cov n} {d : Fin n → ℝ} {a : Fin k → ℝ}
    {u : Fin k → Fin n → ℝ} {ω : ℝ}

theorem pairing_smul (c : ℝ) : pairing u a S (c • T) = c * pairing u a S T := by
  simp only [pairing, quad, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc, mul_sum]

/-- Last consequence of (20). It is enough to control each diagonal entry
of the new second moment matrix. -/
theorem scaled (ha : ∀ j, 0 < a j) (hω : 0 ≤ ω) (hs : feasible d S)
    (hmax : ∀ Q, feasible d Q → objective u a ω Q ≤ objective u a ω S)
    (ht : T.PosSemidef) {δ : ℝ} (hδ : 0 < δ) (htd : ∀ i, T i i ≤ δ * S i i) :
    pairing u a S T ≤ δ * pairing u a S S := by
  have hd : ∀ i, (δ⁻¹ • T) i i ≤ S i i := fun i =>
    (inv_mul_le_iff₀ hδ).mpr (htd i)
  have h := support ha hs hmax ⟨ht.smul (inv_pos.mpr hδ).le,
    fun i => (hd i).trans (hs.2 i)⟩
  have htr : (δ⁻¹ • T).trace ≤ S.trace := Finset.sum_le_sum fun i _ => hd i
  apply (inv_mul_le_iff₀ hδ).mp
  rw [← pairing_smul]
  linarith only [h, mul_le_mul_of_nonneg_left htr hω]

theorem expectation {ι : Type*} [Fintype ι] {w : ι → ℝ} {Z : ι → Fin n → ℝ}
    (ha : ∀ j, 0 < a j) (hω : 0 ≤ ω) (hs : feasible d S)
    (hmax : ∀ Q, feasible d Q → objective u a ω Q ≤ objective u a ω S)
    (hw : ∀ b, 0 ≤ w b) {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ i, (∑ b, w b * (Z b i)^2) ≤ δ * S i i) :
    (∑ b, w b * ∑ j, (u j ⬝ᵥ Z b)^2 / (a j + quad S (u j))) ≤
      δ * pairing u a S S := by
  refine le_trans (le_of_eq ?_)
    (scaled ha hω hs hmax (moment_psd hw Z) hδ (fun i => (moment_diag w Z i).trans_le (hz i)))
  simp only [pairing, moment_quad, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  rw [sum_comm]

def f₀ (x : ℝ) : ℝ := x - 1 - Real.log x

theorem f₀_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ f₀ x :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx)

def ratio (u : Fin k → Fin n → ℝ) (a : Fin k → ℝ) (S T : Cov n) (j : Fin k) : ℝ :=
  (a j + quad T (u j)) / (a j + quad S (u j))

def remainder (u : Fin k → Fin n → ℝ) (a : Fin k → ℝ) (ω : ℝ) (S T : Cov n) : ℝ :=
  (pairing u a S S - ω * S.trace) - (pairing u a S T - ω * T.trace)

theorem remainder_nonneg (ha : ∀ j, 0 < a j) (hs : S.PosSemidef)
    (hmax : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      objective u a ω ((1 - t) • S + t • T) ≤ objective u a ω S) :
    0 ≤ remainder u a ω S T := sub_nonneg.mpr (support_segment ha hs hmax)

theorem ratio_pos (ha : ∀ j, 0 < a j) (hs : S.PosSemidef) (ht : T.PosSemidef)
    (u : Fin k → Fin n → ℝ) (j : Fin k) : 0 < ratio u a S T j :=
  div_pos (add_pos_of_pos_of_nonneg (ha j) (quad_nn ht _))
    (add_pos_of_pos_of_nonneg (ha j) (quad_nn hs _))

theorem log_identity (ha : ∀ j, 0 < a j) (hs : S.PosSemidef)
    (u : Fin k → Fin n → ℝ) (ω : ℝ) (T : Cov n) :
    (∑ j, Real.log (ratio u a S T j)) =
      ω * (T.trace - S.trace) - remainder u a ω S T - ∑ j, f₀ (ratio u a S T j) := by
  have h (j) : Real.log (ratio u a S T j) =
      quad T (u j) / (a j + quad S (u j)) - quad S (u j) / (a j + quad S (u j)) -
      f₀ (ratio u a S T j) := by
    have hz := (add_pos_of_pos_of_nonneg (ha j) (quad_nn hs (u j))).ne'
    have hr : ratio u a S T j - 1 =
        quad T (u j) / (a j + quad S (u j)) - quad S (u j) / (a j + quad S (u j)) := by
      unfold ratio
      rw [← sub_div, ← div_self hz, ← sub_div]
      congr 1
      ring
    unfold f₀
    linarith only [hr]
  simp_rw [h]
  unfold remainder pairing
  rw [sum_sub_distrib, sum_sub_distrib]
  ring

theorem objective_identity (ha : ∀ j, 0 < a j) (hs : S.PosSemidef) (ht : T.PosSemidef)
    (u : Fin k → Fin n → ℝ) (ω : ℝ) :
    objective u a ω S - objective u a ω T =
      remainder u a ω S T + ∑ j, f₀ (ratio u a S T j) := by
  have h := log_identity ha hs u ω T
  have hr (j) : Real.log (ratio u a S T j) =
      Real.log (a j + quad T (u j)) - Real.log (a j + quad S (u j)) :=
    Real.log_div (add_pos_of_pos_of_nonneg (ha j) (quad_nn ht _)).ne'
      (add_pos_of_pos_of_nonneg (ha j) (quad_nn hs _)).ne'
  simp_rw [hr, sum_sub_distrib] at h
  unfold objective
  linarith only [h]

theorem outer_quad (v q : Fin n → ℝ) :
    quad (vecMulVec q q) v = (v ⬝ᵥ q)^2 := by
  rw [quad, vecMulVec_mulVec, dotProduct_smul, dotProduct_comm q v, sq]
  rfl

/-- The first variation for a segment ending at a rank-one enlargement of
the prescribed test. The added covariance only needs to be feasible along
this one segment. -/
theorem rank_one (ha : ∀ j, 0 < a j) (hs : S.PosSemidef)
    {q : Fin n → ℝ} {c : ℝ} (hc : 0 < c)
    (hmax : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      objective u a ω ((1 - t) • S + t • (T + c • vecMulVec q q)) ≤ objective u a ω S) :
    (∑ j, (u j ⬝ᵥ q)^2 / (a j + quad S (u j))) ≤
      ω * (q ⬝ᵥ q) + remainder u a ω S T / c := by
  have hp : pairing u a S (T + c • vecMulVec q q) =
      pairing u a S T + c * ∑ j, (u j ⬝ᵥ q)^2 / (a j + quad S (u j)) := by
    unfold pairing
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hq : quad (T + c • vecMulVec q q) (u j) =
        quad T (u j) + c * (u j ⬝ᵥ q)^2 := by
      rw [← outer_quad]
      simp only [quad, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hq, add_div, mul_div_assoc]
  have h := support_segment ha hs hmax
  rw [hp, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul] at h
  rw [← sub_le_iff_le_add', le_div_iff₀ hc]
  unfold remainder
  linarith only [h]

/-- The diagonal slack is exactly what is needed to test a rank-one addition. -/
theorem feasible_add_outer (ht : T.PosSemidef) {q : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, T i i + c * (q i)^2 ≤ d i) :
    feasible d (T + c • vecMulVec q q) := by
  have hq : (vecMulVec q q).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star q
  refine ⟨ht.add (hq.smul hc), fun i => ?_⟩
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, sq] using h i

/-- (24) and (24') with explicit constants. Use c proportional to a/T for
(24) and proportional to a in (24'). The two pieces q and r can be tested
separately even if the outer product of their sum is inadmissible. -/
theorem displacement (ha : ∀ j, 0 < a j) (hs : S.PosSemidef)
    {q r : Fin n → ℝ} {c : ℝ} (hc : 0 < c)
    (hq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      objective u a ω ((1 - t) • S + t • (T + c • vecMulVec q q)) ≤ objective u a ω S)
    (hr : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      objective u a ω ((1 - t) • S + t • (T + c • vecMulVec r r)) ≤ objective u a ω S) :
    (∑ j, (u j ⬝ᵥ (q + r))^2 / (a j + quad S (u j))) ≤
      2 * ω * (q ⬝ᵥ q + r ⬝ᵥ r) + 4 * (remainder u a ω S T / c) := by
  have h₁ := rank_one ha hs hc hq
  have h₂ := rank_one ha hs hc hr
  have h₃ (j : Fin k) : (u j ⬝ᵥ (q + r))^2 / (a j + quad S (u j)) ≤
      2 * ((u j ⬝ᵥ q)^2 / (a j + quad S (u j))) +
      2 * ((u j ⬝ᵥ r)^2 / (a j + quad S (u j))) := by
    rw [dotProduct_add, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (u j ⬝ᵥ q - u j ⬝ᵥ r)])
      (add_nonneg (ha j).le (quad_nn hs _))
  have h := sum_le_sum (s := univ) fun j _ => h₃ j
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  linarith only [h₁, h₂, h]

/-- A direct application when the only constraints are diagonal caps. -/
theorem displacement_of_slack (ha : ∀ j, 0 < a j) (hs : feasible d S)
    (hmax : ∀ Q, feasible d Q → objective u a ω Q ≤ objective u a ω S)
    (ht : T.PosSemidef) {q r : Fin n → ℝ} {c : ℝ} (hc : 0 < c)
    (hq : ∀ i, T i i + c * (q i)^2 ≤ d i)
    (hr : ∀ i, T i i + c * (r i)^2 ≤ d i) :
    (∑ j, (u j ⬝ᵥ (q + r))^2 / (a j + quad S (u j))) ≤
      2 * ω * (q ⬝ᵥ q + r ⬝ᵥ r) + 4 * (remainder u a ω S T / c) :=
  displacement ha hs.1 hc
    (fun _ ht0 ht1 => hmax _ (segment hs (feasible_add_outer ht hc.le hq) ht0 ht1))
    (fun _ ht0 ht1 => hmax _ (segment hs (feasible_add_outer ht hc.le hr) ht0 ht1))

end Slicing.Frame

namespace Slicing.LogTest
open Slicing.Frame
variable {n k : ℕ} (x : LogTest n k)

/-- Positive offsets in the covariance objective after fixing displacement. -/
def offsets (D : Fin n → ℝ) (j : Fin k) :=
  (x.value j + ∑ i, x.normal j i * D i) ^ 2 + x.eps^2

theorem offsets_pos (D : Fin n → ℝ) (j : Fin k) : 0 < x.offsets D j :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos x.eps_pos)

theorem payoff_eq_objective (D : Fin n → ℝ) (U : Fin n → Fin n → ℝ) :
    x.payoff D U = objective x.normal (x.offsets D) x.p (gram U)
      - (∑ i, x.slope i * D i) - x.ap * ∑ i, (D i)^2 := by
  unfold payoff objective offsets
  simp_rw [gram_quad, gram_trace, add_right_comm _ (x.eps ^ 2) _]
  ring

variable {x} {D : Fin n → ℝ} {U : Fin n → Fin n → ℝ}

theorem feasible_of_admissible (h : x.admissible D U) :
    feasible (fun _ => x.cap) (gram U) :=
  ⟨gram_psd U, fun i => (gram_diag U i).trans_le (h i).2⟩

theorem max_covariance (h : x.admissible D U) (he : x.best = x.payoff D U)
    (T : Cov n) (ht : feasible (fun _ => x.cap) T) :
    objective x.normal (x.offsets D) x.p T ≤
      objective x.normal (x.offsets D) x.p (gram U) := by
  obtain ⟨V, rfl⟩ := factor ht.1
  have hv : x.admissible D V := fun i =>
    ⟨(h i).1, (gram_diag V i).symm.trans_le (ht.2 i)⟩
  have hle := x.le_best hv
  rw [he, payoff_eq_objective, payoff_eq_objective] at hle
  linarith only [hle]

/-- The same optimizing displacement and covariance work for every
competitor. -/
theorem attained_with_support (x : LogTest n k) :
    ∃ D U, x.admissible D U ∧ x.best = x.payoff D U ∧
    ∀ T, feasible (fun _ => x.cap) T →
      pairing x.normal (x.offsets D) (gram U) T - x.p * T.trace ≤
        pairing x.normal (x.offsets D) (gram U) (gram U) - x.p * (gram U).trace := by
  obtain ⟨D, U, h, he⟩ := x.attained
  exact ⟨D, U, h, he, fun _ => support (x.offsets_pos D) (feasible_of_admissible h)
    (max_covariance h he)⟩

end Slicing.LogTest
