module

public import Slicing.FrameBlock

@[expose] public section

/-!
# Removing saturated directions, §6 (31)

Maximize the *linear* functional tr(F T) − (ω+λ) tr(T) over the original
cap. Since zero is feasible, the optimizer has trace at most B/λ. Removing
the saturated coordinates leaves an admissible positive rank-one step in
every remaining direction. This proves the restricted frame bound without
diagonal multipliers. The adjustable λ also permits the phase-one threshold.
-/

noncomputable section
namespace Slicing.Frame
open Matrix Finset Filter Topology

variable {n k : ℕ} {u : Fin k → Fin n → ℝ} {a : Fin k → ℝ}
    {S T : Cov n} {ω c B l : ℝ}

private theorem rank_step {d : Fin n → ℝ} (ht : feasible d T)
    {z : Fin n → ℝ} (hz : ∀ i, T i i = d i → z i = 0) :
    ∃ t : ℝ, 0 < t ∧ feasible d (T + t • vecMulVec z z) := by
  have h (i : Fin n) : ∀ᶠ t : ℝ in 𝓝[>] 0, T i i + t * z i ^ 2 ≤ d i := by
    rcases (ht.2 i).eq_or_lt with hi | hi
    · exact Eventually.of_forall fun t => by simp [hi, hz i hi]
    · have hv : Continuous (fun t : ℝ => T i i + t * z i ^ 2) := by fun_prop
      have hl : Tendsto (fun t : ℝ => T i i + t * z i ^ 2) (𝓝[>] 0) (𝓝 (T i i)) := by
        simpa only [zero_mul, add_zero] using
          (hv.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
      exact (hl.eventually (gt_mem_nhds hi)).mono fun _ hlt => hlt.le
  obtain ⟨t, ht0, hfit⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
    self_mem_nhdsWithin).and (eventually_all.mpr h)).exists
  exact ⟨t, ht0, feasible_add_outer ht.1 ht0.le hfit⟩

private theorem pair_add_outer (u : Fin k → Fin n → ℝ) (a : Fin k → ℝ) (S T : Cov n)
    (t : ℝ) (z : Fin n → ℝ) :
    pairing u a S (T + t • vecMulVec z z) =
      pairing u a S T + t * ∑ j, (u j ⬝ᵥ z)^2 / (a j + quad S (u j)) := by
  unfold pairing
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have hq : quad (T + t • vecMulVec z z) (u j) = quad T (u j) + t * (u j ⬝ᵥ z)^2 := by
    rw [← outer_quad]
    simp only [quad, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hq, add_div, mul_div_assoc]

/-- A trace bound for every feasible covariance implies a restricted
quadratic-form bound at any strictly higher price. -/
theorem pack_on {d : Fin n → ℝ} (F : Finset (Fin n))
    (hd : ∀ i, 0 ≤ d i) (hF : ∀ i ∈ F, c ≤ d i)
    (hc : 0 < c) (hl : 0 < l)
    (hb : ∀ T : Cov n, feasible d T → pairing u a S T - ω * T.trace ≤ B) :
    ∃ J ⊆ F, (J.card : ℝ) ≤ B / (l*c) ∧ ∀ z : Fin n → ℝ,
      (∀ i ∉ F, z i = 0) → (∀ i ∈ J, z i = 0) →
      (∑ j, (u j ⬝ᵥ z)^2 / (a j + quad S (u j))) ≤ (ω+l) * (z ⬝ᵥ z) := by
  classical
  let f (T : Cov n) := pairing u a S T - (ω+l) * T.trace
  have hf : Continuous f := by
    unfold f pairing
    refine Continuous.sub (continuous_finsetSum _ fun j _ => Continuous.div_const ?_ _)
      (continuous_const.mul continuous_id.matrix_trace)
    exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have h0 : feasible d 0 := ⟨PosSemidef.zero, hd⟩
  obtain ⟨T, ht, hmax⟩ :=
    (compact_feasible d).exists_isMaxOn ⟨0,h0⟩ hf.continuousOn
  change feasible d T at ht
  let J := F.filter fun i => T i i = d i
  refine ⟨J, filter_subset _ _, ?_, ?_⟩
  · have hz : 0 ≤ f T := by
      have h : f 0 ≤ f T := hmax h0
      simpa only [f, pairing, quad, zero_mulVec, dotProduct_zero, zero_div,
        sum_const_zero, trace_zero, mul_zero, sub_zero] using h
    have htr : (J.card : ℝ) * c ≤ T.trace := by
      calc
        _ = ∑ _i ∈ J, c := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ J, T i i := sum_le_sum fun i hi =>
          (hF i (mem_filter.mp hi).1).trans_eq (mem_filter.mp hi).2.symm
        _ ≤ T.trace := sum_le_sum_of_subset_of_nonneg (subset_univ J)
          (fun _ _ _ => ht.1.diag_nonneg)
    apply (le_div_iff₀ (mul_pos hl hc)).mpr
    unfold f at hz
    linarith only [mul_le_mul_of_nonneg_left htr hl.le, hz, hb T ht]
  · intro z hout hz
    obtain ⟨t, ht0, hfit⟩ := rank_step ht
      (z := z) fun i hi => if hiF : i ∈ F then hz i (mem_filter.mpr ⟨hiF, hi⟩)
        else hout i hiF
    have h : f (T + t • vecMulVec z z) ≤ f T := hmax hfit
    unfold f at h
    rw [pair_add_outer, trace_add, trace_smul, smul_eq_mul, trace_vecMulVec] at h
    apply le_of_mul_le_mul_left _ ht0
    linarith only [h]

theorem pack_price (hc : 0 < c) (hl : 0 < l)
    (hb : ∀ T : Cov n, feasible (fun _ => c) T → pairing u a S T - ω * T.trace ≤ B) :
    ∃ J : Finset (Fin n), (J.card : ℝ) ≤ B / (l*c) ∧ ∀ z : Fin n → ℝ,
      (∀ i ∈ J, z i = 0) →
      (∑ j, (u j ⬝ᵥ z)^2 / (a j + quad S (u j))) ≤ (ω+l) * (z ⬝ᵥ z) := by
  obtain ⟨J, _, hJ, hz⟩ := pack_on univ (fun _ => hc.le) (fun _ _ => le_rfl) hc hl hb
  exact ⟨J, hJ, fun z => hz z (by simp)⟩

theorem pack (hc : 0 < c) (hω : 0 < ω)
    (hb : ∀ T : Cov n, feasible (fun _ => c) T → pairing u a S T - ω * T.trace ≤ B) :
    ∃ J : Finset (Fin n), (J.card : ℝ) ≤ B / (ω*c) ∧ ∀ z : Fin n → ℝ,
      (∀ i ∈ J, z i = 0) →
      (∑ j, (u j ⬝ᵥ z)^2 / (a j + quad S (u j))) ≤ 2*ω * (z ⬝ᵥ z) := by
  simpa only [two_mul ω] using pack_price hc hω hb

end Slicing.Frame
