module

public import Slicing.Pack

@[expose] public section

/-!
# From the logarithmic gain estimate (30) to the row and column bounds (31)

At twice the input trace price, the optimizer has log gain at most 2B.
The supporting functional therefore satisfies the hypothesis of pack_price
with the original B. The same optimizer identifies all omitted rows.
-/

noncomputable section
namespace Slicing.Frame
open Matrix Finset

variable {n k : ℕ} {u : Fin k → Fin n → ℝ} {a : Fin k → ℝ}
    {S T : Cov n} {ω c B l : ℝ}

def logGain (u : Fin k → Fin n → ℝ) (a : Fin k → ℝ) (S : Cov n) : ℝ :=
  ∑ j, Real.log (1 + quad S (u j) / a j)

theorem logGain_eq (ha : ∀ j, 0 < a j) (hs : S.PosSemidef)
    (u : Fin k → Fin n → ℝ) (ω : ℝ) :
    logGain u a S - ω * S.trace = objective u a ω S - objective u a ω 0 := by
  have h (j) : Real.log (1 + quad S (u j) / a j) =
      Real.log (a j + quad S (u j)) - Real.log (a j) := by
    rw [show 1 + quad S (u j) / a j = (a j + quad S (u j)) / a j by
      rw [add_div, div_self (ha j).ne']]
    exact Real.log_div (add_pos_of_pos_of_nonneg (ha j) (quad_nn hs _)).ne' (ha j).ne'
  have h₀ (v : Fin n → ℝ) : quad 0 v = 0 := by simp [quad]
  simp only [logGain, h, sum_sub_distrib, objective, h₀, add_zero, trace_zero,
    mul_zero, sub_zero]
  ring

theorem pairing_le_logGain (ha : ∀ j, 0 < a j) (hs : S.PosSemidef)
    (u : Fin k → Fin n → ℝ) : pairing u a S S ≤ logGain u a S := by
  apply sum_le_sum
  intro j _
  have hq := quad_nn hs (u j)
  have hp := add_pos_of_pos_of_nonneg (ha j) hq
  rw [show 1 + quad S (u j) / a j = (a j + quad S (u j)) / a j by
    rw [add_div, div_self (ha j).ne']]
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (div_pos hp (ha j)))
  rw [inv_div]
  apply (le_sub_iff_add_le).mpr
  rw [← add_div, add_comm, div_self hp.ne']

/-- Both bounds needed in (31) follow from the same maximizing covariance. -/
theorem regularize (hω : 0 ≤ ω) (ha : ∀ j, 0 < a j) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hb : ∀ T : Cov n, feasible d T → logGain u a T ≤ B + ω * T.trace) :
    ∃ S, feasible d S ∧ pairing u a S S ≤ 2*B ∧
      ∀ T, feasible d T → pairing u a S T - 2*ω*T.trace ≤ B := by
  obtain ⟨S, hs, hmax⟩ := attained ha hd u (2*ω)
  have hn : 0 ≤ logGain u a S - 2*ω*S.trace := by
    rw [logGain_eq ha hs.1]
    exact sub_nonneg.mpr (hmax 0 ⟨PosSemidef.zero, hd⟩)
  have h := hb S hs
  have hp := pairing_le_logGain ha hs.1 u
  refine ⟨S, hs, by linarith only [hp, hn, h], fun T ht => ?_⟩
  exact (support ha hs hmax ht).trans (by linarith only [hp, h, mul_nonneg hω hs.1.trace_nonneg])

/-- Dropping rows with variance larger than the initial squared score
removes the regularization at a factor of two on the remaining rows. -/
theorem omit_rows (ha : ∀ j, 0 < a j) (hs : S.PosSemidef)
    (hp : pairing u a S S ≤ 2*B) :
    ∃ I : Finset (Fin k), (I.card : ℝ) ≤ 4*B ∧ ∀ z : Fin n → ℝ,
      (∑ j ∈ univ \ I, (u j ⬝ᵥ z)^2 / a j) ≤
        2 * ∑ j, (u j ⬝ᵥ z)^2 / (a j + quad S (u j)) := by
  classical
  let I := univ.filter (fun j => a j < quad S (u j))
  have hpos (j) := add_pos_of_pos_of_nonneg (ha j) (quad_nn hs (u j))
  refine ⟨I, ?_, fun z => ?_⟩
  · calc
      (I.card : ℝ) = ∑ _j ∈ I, (1:ℝ) := by simp
      _ ≤ ∑ j ∈ I, 2 * (quad S (u j)/(a j + quad S (u j))) := by
        apply sum_le_sum
        intro j hj
        rw [← mul_div_assoc, le_div_iff₀ (hpos j)]
        linarith only [(mem_filter.mp hj).2]
      _ ≤ ∑ j, 2 * (quad S (u j)/(a j + quad S (u j))) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
          mul_nonneg (by norm_num) (div_nonneg (quad_nn hs _) (hpos j).le)
      _ = 2 * pairing u a S S := by rw [pairing, mul_sum]
      _ ≤ 4*B := by linarith only [hp]
  · rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := I))
      (fun j _ _ => mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (hpos j).le)))
    apply sum_le_sum
    intro j hj
    have hj' : quad S (u j) ≤ a j := le_of_not_gt
      (fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _, h⟩))
    rw [← mul_div_assoc, div_le_div_iff₀ (ha j) (hpos j)]
    linarith only [mul_le_mul_of_nonneg_left hj' (sq_nonneg (u j ⬝ᵥ z))]

/-- An abstract single level of (31). The price increment l can vary by
level. For l = ω this gives 6ω on the right hand side. -/
theorem pack_log (hω : 0 ≤ ω) (ha : ∀ j, 0 < a j) (hc : 0 < c) (hl : 0 < l)
    (hb : ∀ T : Cov n, feasible (fun _ => c) T →
      (∑ j, Real.log (1 + quad T (u j) / a j)) ≤ B + ω * T.trace) :
    ∃ (J : Finset (Fin n)) (I : Finset (Fin k)),
      (J.card : ℝ) ≤ B / (l*c) ∧ (I.card : ℝ) ≤ 4*B ∧ ∀ z : Fin n → ℝ,
      (∀ i ∈ J, z i = 0) →
      (∑ j ∈ univ \ I, (u j ⬝ᵥ z)^2 / a j) ≤ (4*ω + 2*l) * (z ⬝ᵥ z) := by
  obtain ⟨S,hs,hp,hT⟩ := regularize (u := u) hω ha (fun _ => hc.le) hb
  obtain ⟨J,hJ,hz⟩ := pack_price hc hl hT
  obtain ⟨I,hI,hz'⟩ := omit_rows ha hs.1 hp
  refine ⟨J,I,hJ,hI,fun z hz0 => ?_⟩
  linarith only [hz' z, hz z hz0]

/-- Version with an existing free set F. Zero caps on the complement are
allowed, and no previously fixed coordinate is counted again. -/
theorem pack_log_on {d : Fin n → ℝ} (F : Finset (Fin n))
    (hd : ∀ i, 0 ≤ d i) (hF : ∀ i ∈ F, c ≤ d i)
    (hω : 0 ≤ ω) (ha : ∀ j, 0 < a j) (hc : 0 < c) (hl : 0 < l)
    (hb : ∀ T : Cov n, feasible d T →
      (∑ j, Real.log (1 + quad T (u j) / a j)) ≤ B + ω * T.trace) :
    ∃ (J : Finset (Fin n)) (I : Finset (Fin k)),
      J ⊆ F ∧ (J.card : ℝ) ≤ B / (l*c) ∧ (I.card : ℝ) ≤ 4*B ∧ ∀ z : Fin n → ℝ,
      (∀ i ∉ F, z i = 0) → (∀ i ∈ J, z i = 0) →
      (∑ j ∈ univ \ I, (u j ⬝ᵥ z)^2 / a j) ≤ (4*ω + 2*l) * (z ⬝ᵥ z) := by
  obtain ⟨S,hs,hp,hT⟩ := regularize (u := u) hω ha hd hb
  obtain ⟨J,hsub,hJ,hz⟩ := pack_on F hd hF hc hl hT
  obtain ⟨I,hI,hz'⟩ := omit_rows ha hs.1 hp
  refine ⟨J,I,hsub,hJ,hI,fun z hout hz0 => ?_⟩
  linarith only [hz' z, hz z hout hz0]

/-- At height m a cap Γ/(mp)^2 and a trace price 4mp give a deletion
count independent of m. The same free set works throughout the estimate. -/
theorem pack_level {d : Fin n → ℝ} (F : Finset (Fin n)) {m p Γ : ℝ}
    (hm : 0 < m) (hp : 0 < p) (hΓ : 0 < Γ) (ha : ∀ j, 0 < a j)
    (hd : ∀ i, 0 ≤ d i) (hF : ∀ i ∈ F, Γ / p^2 ≤ d i)
    (hb : ∀ T : Cov n, feasible (fun i => d i / m^2) T →
      (∑ j, Real.log (1 + quad T (u j) / a j)) ≤ B/m + 4*m*p*T.trace) :
    ∃ (J : Finset (Fin n)) (I : Finset (Fin k)),
      J ⊆ F ∧ (J.card : ℝ) ≤ p*B/Γ ∧ (I.card : ℝ) ≤ 4*B/m ∧ ∀ z : Fin n → ℝ,
      (∀ i ∉ F, z i = 0) → (∀ i ∈ J, z i = 0) →
      (∑ j ∈ univ \ I, (u j ⬝ᵥ z)^2 / a j) ≤ 18*m*p * (z ⬝ᵥ z) := by
  obtain ⟨J,I,hJ,hn,hI,hz⟩ :=
    pack_log_on (u := u) (ω := 4*m*p) (l := m*p) (B := B/m)
      (c := Γ/p^2/m^2) (d := fun i => d i/m^2) F
      (fun i => div_nonneg (hd i) (sq_nonneg _))
      (fun i hi => div_le_div_of_nonneg_right (hF i hi) (sq_nonneg _))
      (by positivity) ha (by positivity) (by positivity) hb
  refine ⟨J,I,hJ,hn.trans_eq ?_,hI.trans_eq ?_,fun z hout h0 => (hz z hout h0).trans_eq ?_⟩
  · field_simp
  · ring
  · ring

end Slicing.Frame
