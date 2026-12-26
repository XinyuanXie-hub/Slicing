module

public import Slicing.FrameStep

@[expose] public section

/-!
# The constrained optimizer in §5.1

The fixed covariance R accounts for the reserved terms. The free matrix
has zero diagonal caps on the deleted coordinates. The scalar parameter
multiplies the outer product of the displacement r on those coordinates.
The maximum is chosen once, before testing any prescribed competitor.
-/

noncomputable section
namespace Slicing.Frame
open Matrix Finset
variable {n k : ℕ} {S T R A : Cov n} {d r : Fin n → ℝ} {h : ℝ}
    {a : Fin k → ℝ} {u : Fin k → Fin n → ℝ} {ω : ℝ}

/-- The cap bounds imply compactness even if some entries vanish. -/
theorem compact_feasible (d : Fin n → ℝ) : IsCompact {A | feasible d A} := by
  let C := {U : Fin n → Fin n → ℝ | ∀ i, (∑ j, (U i j)^2) ≤ d i}
  have hc : IsClosed C := by
    unfold C
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  have hk : IsCompact C := by
    let b : Fin n → Fin n → ℝ := fun i _ => Real.sqrt (d i)
    apply (isCompact_Icc (a := -b) (b := b)).of_isClosed_subset hc
    intro U hU
    have hv (i l) : |U i l| ≤ b i l := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ((single_le_sum (f := fun j => (U i j)^2)
        (fun _ _ => sq_nonneg _) (mem_univ l)).trans (hU i))
    exact ⟨fun i l => (abs_le.mp (hv i l)).1, fun i l => (abs_le.mp (hv i l)).2⟩
  have hset : {A | feasible d A} = gram '' C := by
    ext A
    constructor
    · rintro ⟨hA, hd⟩
      obtain ⟨U, rfl⟩ := factor hA
      exact ⟨U, fun i => (gram_diag U i).symm.trans_le (hd i), rfl⟩
    · rintro ⟨U, hU, rfl⟩
      exact ⟨gram_psd _, fun i => (gram_diag U i).trans_le (hU i)⟩
  rw [hset]
  apply hk.image
  unfold gram
  exact (continuous_id.matrixOf).matrix_mul (continuous_id.matrixOf).matrix_transpose

/-- Fixed R plus a capped free block plus at most h times the outer square. -/
def block (R : Cov n) (d r : Fin n → ℝ) (h : ℝ) : Set (Cov n) :=
  (fun p : Cov n × ℝ => R + p.1 + p.2 • vecMulVec r r) ''
    ({A | feasible d A} ×ˢ Set.Icc 0 h)

theorem block_compact (R : Cov n) (d r : Fin n → ℝ) (h : ℝ) :
    IsCompact (block R d r h) :=
  ((compact_feasible d).prod isCompact_Icc).image (by fun_prop)

theorem block_psd (hR : R.PosSemidef) (hs : S ∈ block R d r h) : S.PosSemidef := by
  obtain ⟨⟨A,t⟩, ⟨ha,ht⟩, rfl⟩ := hs
  have hr : (vecMulVec r r).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star r
  exact (hR.add ha.1).add (hr.smul ht.1)

theorem block_mem (R : Cov n) (ha : feasible d A) (r : Fin n → ℝ) (hh : 0 ≤ h) :
    R + A ∈ block R d r h :=
  ⟨(A,0), ⟨ha, le_rfl, hh⟩, by simp⟩

theorem block_segment (hs : S ∈ block R d r h) (ht : T ∈ block R d r h)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • S + t • T ∈ block R d r h := by
  obtain ⟨⟨A,c⟩, ⟨ha,hc⟩, rfl⟩ := hs
  obtain ⟨⟨B,e⟩, ⟨hb,he⟩, rfl⟩ := ht
  change c ∈ Set.Icc 0 h at hc
  change e ∈ Set.Icc 0 h at he
  have hce : (1 - t) * c + t * e ∈ Set.Icc 0 h := by
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hc.1) (mul_nonneg ht0 he.1), ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hc.2 (sub_nonneg.mpr ht1),
      mul_le_mul_of_nonneg_left he.2 ht0]
  refine ⟨((1-t) • A + t • B, (1-t)*c + t*e),
    ⟨segment ha hb ht0 ht1, hce⟩, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem block_attained (ha : ∀ j, 0 < a j) (hR : R.PosSemidef) (hd : ∀ i, 0 ≤ d i)
    (r : Fin n → ℝ) (hh : 0 ≤ h) (u : Fin k → Fin n → ℝ) (ω : ℝ) :
    ∃ S ∈ block R d r h, ∀ T ∈ block R d r h,
      objective u a ω T ≤ objective u a ω S := by
  have h0 : (block R d r h).Nonempty := ⟨_, block_mem R
    (show feasible d 0 from ⟨PosSemidef.zero, hd⟩) r hh⟩
  have hf : ContinuousOn (objective u a ω) (block R d r h) := by
    unfold objective
    refine ContinuousOn.sub (continuousOn_finsetSum _ fun j _ =>
      ContinuousOn.log (Continuous.continuousOn ?_) ?_)
      (Continuous.continuousOn (continuous_const.mul continuous_id.matrix_trace))
    · exact continuous_const.add (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
    · intro S hs
      exact (add_pos_of_pos_of_nonneg (ha j) (quad_nn (block_psd hR hs) _)).ne'
  obtain ⟨S,hs,hmax⟩ := (block_compact R d r h).exists_isMaxOn h0 hf
  exact ⟨S,hs,fun _ ht => hmax ht⟩

/-- For every fixed free-block cap d, scalar cap h, displacement r and
reserved covariance R, one optimizer admits both nonnegative remainders
and the displacement estimate for every prescribed feasible A. -/
theorem block_comparison (ha : ∀ j, 0 < a j) (hR : R.PosSemidef) (hd : ∀ i, 0 ≤ d i)
    (r : Fin n → ℝ) (hh : 0 ≤ h) (u : Fin k → Fin n → ℝ) (ω : ℝ) :
    ∃ S ∈ block R d r h, (∀ T ∈ block R d r h, objective u a ω T ≤ objective u a ω S) ∧
      ∀ A, feasible d A →
      0 ≤ remainder u a ω S (R + A) ∧
      (∀ j, 0 ≤ f₀ (ratio u a S (R + A) j)) ∧
      objective u a ω S - objective u a ω (R + A) =
        remainder u a ω S (R + A) + (∑ j, f₀ (ratio u a S (R + A) j)) ∧
      ∀ (q : Fin n → ℝ) (c : ℝ), 0 < c → c ≤ h → (∀ i, A i i + c * (q i)^2 ≤ d i) →
        (∑ j, (u j ⬝ᵥ (q + r))^2 / (a j + quad S (u j))) ≤
          2 * ω * (q ⬝ᵥ q + r ⬝ᵥ r) + 4 * (remainder u a ω S (R + A) / c) := by
  obtain ⟨S,hs,hmax⟩ := block_attained ha hR hd r hh u ω
  have hS := block_psd hR hs
  have hh' (T) (ht : T ∈ block R d r h) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      objective u a ω ((1 - t) • S + t • T) ≤ objective u a ω S :=
    hmax _ (block_segment hs ht ht0 ht1)
  refine ⟨S,hs,hmax, fun A hA => ⟨remainder_nonneg ha hS (hh' _ (block_mem R hA r hh)),
    fun j => f₀_nonneg (ratio_pos ha hS (hR.add hA.1) u j),
    objective_identity ha hS (hR.add hA.1) u ω, ?_⟩⟩
  intro q c hc hch hq
  apply displacement ha hS hc
  · apply hh'
    rw [add_assoc]
    exact block_mem R (feasible_add_outer hA.1 hc.le hq) r hh
  · exact hh' _ ⟨(A, c), ⟨hA, hc.le, hch⟩, rfl⟩

end Slicing.Frame
