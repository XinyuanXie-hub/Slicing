module

public import Slicing.PaperCovariance
public import Slicing.FrameBlock

@[expose] public section

/-! # §5.1. The diagonal multipliers on the free coordinates

Project the covariance to the free coordinates before applying the
supporting functional in (20). The caps outside that set can then be
assigned any strictly positive value in the separation argument. -/
noncomputable section
namespace Slicing.Paper.Covariance
open Slicing.Frame Matrix Finset
variable {n k : ℕ} {R S : Cov n} {d r : Fin n → ℝ} {h ω : ℝ}
  {a : Fin k → ℝ} {u : Fin k → Fin n → ℝ}

private def mask (J : Finset (Fin n)) : Cov n :=
  diagonal fun i => if i ∈ J then 1 else 0

private def restrictFree (J : Finset (Fin n)) : Cov n →ₗ[ℝ] Cov n where
  toFun A := mask J * A * mask J
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

private theorem restrictFree_psd (J : Finset (Fin n)) {X : Cov n} (hx : X.PosSemidef) :
    (restrictFree J X).PosSemidef := by
  have hm : (mask J)ᴴ = mask J := isHermitian_diagonal _
  change (mask J * X * mask J).PosSemidef
  simpa only [hm] using hx.conjTranspose_mul_mul_same (mask J)

private theorem restrictFree_diag (J : Finset (Fin n)) (X : Cov n) (i : Fin n) :
    restrictFree J X i i = if i ∈ J then X i i else 0 := by
  change (mask J * X * mask J) i i = _
  rw [mask,mul_diagonal,diagonal_mul]
  split <;> simp

private theorem restrictFree_rank {J : Finset (Fin n)} {v : Fin n → ℝ}
    (hv : ∀ i ∉ J, v i = 0) :
    restrictFree J (vecMulVec v v) = vecMulVec v v := by
  change mask J * vecMulVec v v * mask J = _
  ext i j
  rw [mask,mul_diagonal,diagonal_mul,vecMulVec_apply]
  by_cases hi : i ∈ J
  · by_cases hj : j ∈ J
    · simp [hi,hj]
    · simp [hv j hj]
  · simp [hv i hi]

private theorem block_trace_le (hs : S ∈ block R d r h) : R.trace ≤ S.trace ∧ 0 ≤ h := by
  obtain ⟨⟨A,t⟩,⟨hA,ht⟩,rfl⟩ := hs
  change t ∈ Set.Icc 0 h at ht
  have hr : (vecMulVec r r).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star r
  refine ⟨?_,ht.1.trans ht.2⟩
  rw [trace_add,trace_add]
  exact (le_add_of_nonneg_right hA.1.trace_nonneg).trans
    (le_add_of_nonneg_right (hr.smul ht.1).trace_nonneg)

private theorem block_slope_le (ha : ∀ j, 0 < a j) (hR : R.PosSemidef)
    (hs : S ∈ block R d r h)
    (hm : ∀ U ∈ block R d r h, objective u a ω U ≤ objective u a ω S)
    (hω : 0 ≤ ω) {T : Cov n} (ht : feasible d T) :
    slope (F u a S) ω T ≤ pairing u a S S := by
  have hS := block_psd hR hs
  obtain ⟨htr,hh⟩ := block_trace_le hs
  have hpair : 0 ≤ pairing u a S R := sum_nonneg fun j _ =>
    div_nonneg (quad_nn hR _) (add_nonneg (ha j).le (quad_nn hS _))
  have hsup := support_segment (u := u) (ω := ω) (T := R+T) ha hS
    (fun _ h₀ h₁ => hm _ (block_segment hs (block_mem R ht r hh) h₀ h₁))
  rw [← trace_F,Matrix.mul_add,trace_add,trace_F,trace_F,trace_add] at hsup
  change (F u a S * T).trace - ω*T.trace ≤ _
  rw [trace_F]
  linarith only [hsup,hpair,mul_le_mul_of_nonneg_left htr hω]

/-- The free-coordinate dual estimate at any maximizer in the constrained block.
The deleted-coordinate part and the reserved covariance remain fixed. -/
theorem block_dual {F : Finset (Fin n)}
    (ha : ∀ j, 0 < a j) (hR : R.PosSemidef)
    (hd : ∀ i ∈ F, 0 < d i) (dz : ∀ i ∉ F, d i = 0)
    (hs : S ∈ block R d r h)
    (hm : ∀ U ∈ block R d r h, objective u a ω U ≤ objective u a ω S)
    (hω : 0 ≤ ω) :
    ∃ ψ : Fin n → ℝ, (∀ i, 0 ≤ ψ i) ∧
      (∑ i, ψ i*d i) ≤ ∑ j, quad S (u j)/(a j + quad S (u j)) ∧
      ∀ v : Fin n → ℝ, (∀ i ∉ F, v i = 0) →
        (∑ j, (u j ⬝ᵥ v)^2/(a j + quad S (u j))) ≤
          ω*(∑ i, v i^2) + ∑ i, ψ i*v i^2 := by
  let b (i : Fin n) := if i ∈ F then d i else 1
  have hb (i : Fin n) : 0 < b i := by
    unfold b
    split
    · exact hd i ‹_›
    · exact zero_lt_one
  let f := (slope (Covariance.F u a S) ω).comp (restrictFree F)
  have hsup (X : Cov n) (hx : X.PosSemidef) (hc : ∀ i, X i i ≤ b i) :
      f X ≤ pairing u a S S := by
    refine block_slope_le ha hR hs hm hω (T := restrictFree F X)
      ⟨restrictFree_psd F hx,fun i => ?_⟩
    rw [restrictFree_diag]
    by_cases hi : i ∈ F
    · simpa [b,hi] using hc i
    · rw [ite_eq_right hi,dz i hi]
  obtain ⟨ψ,hψ,hval,hslope⟩ :=
    multiplier (diagLinearMap (Fin n) ℝ ℝ) f hb hsup
  refine ⟨ψ,hψ,?_,?_⟩
  · refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hψ i)) hval
    by_cases hi : i ∈ F
    · exact (ite_eq_left hi).symm.le
    · simp [b,hi,dz i hi]
  · intro v hv
    have hv' : (vecMulVec v v).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star v
    have hl := hslope _ hv'
    change (Covariance.F u a S * restrictFree F (vecMulVec v v)).trace -
      ω * (restrictFree F (vecMulVec v v)).trace ≤ ∑ i, ψ i*(vecMulVec v v) i i at hl
    rw [restrictFree_rank hv,trace_rank,quad_F,trace_vecMulVec,dotProduct] at hl
    simp only [vecMulVec_apply,← sq] at hl
    exact sub_le_iff_le_add'.mp hl

end Slicing.Paper.Covariance
