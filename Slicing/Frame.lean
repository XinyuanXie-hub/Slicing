module

public import Slicing.LogTest
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Covariance maximization, §5 (20)

Interpolate the covariances themselves, even when the log test uses square
factors. The derivative at zero gives the supporting functional on every
feasible covariance. This implies the bound on perturbations with smaller
second moments without constructing diagonal Lagrange multipliers.
-/

noncomputable section
namespace Slicing.Frame
open Matrix Finset Filter Topology
variable {n k : ℕ}

abbrev Cov (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def quad (S : Cov n) (v : Fin n → ℝ) : ℝ := v ⬝ᵥ (S *ᵥ v)

def feasible (d : Fin n → ℝ) (S : Cov n) : Prop :=
  S.PosSemidef ∧ ∀ i, S i i ≤ d i

def weightedObjective (w : Fin k → ℝ) (u : Fin k → Fin n → ℝ) (a : Fin k → ℝ)
    (ω : ℝ) (S : Cov n) : ℝ :=
  (∑ j, w j * Real.log (a j + quad S (u j))) - ω * S.trace

def weightedPairing (w : Fin k → ℝ) (u : Fin k → Fin n → ℝ) (a : Fin k → ℝ)
    (S T : Cov n) : ℝ :=
  ∑ j, w j * (quad T (u j) / (a j + quad S (u j)))

def objective (u : Fin k → Fin n → ℝ) (a : Fin k → ℝ) (ω : ℝ) (S : Cov n) : ℝ :=
  (∑ j, Real.log (a j + quad S (u j))) - ω * S.trace

/-- If F = ∑ uⱼ uⱼᵀ / (aⱼ + uⱼᵀ S uⱼ), this is tr(F T). -/
def pairing (u : Fin k → Fin n → ℝ) (a : Fin k → ℝ) (S T : Cov n) : ℝ :=
  ∑ j, quad T (u j) / (a j + quad S (u j))

def gram (U : Fin n → Fin n → ℝ) : Cov n :=
  (Matrix.of U) * (Matrix.of U)ᵀ

theorem gram_psd (U : Fin n → Fin n → ℝ) : (gram U).PosSemidef := by
  simpa only [gram, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    posSemidef_conjTranspose_mul_self ((Matrix.of U)ᵀ)

open scoped MatrixOrder in
theorem factor {S : Cov n} (hs : S.PosSemidef) : ∃ U, gram U = S := by
  let W := CFC.sqrt S
  have hw : Wᵀ = W := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      ((CFC.sqrt_nonneg S).posSemidef.isHermitian.eq)
  refine ⟨fun i j => W i j, ?_⟩
  change W * Wᵀ = S
  rw [hw]
  exact CFC.sqrt_mul_sqrt_self S hs.nonneg

theorem gram_diag (U : Fin n → Fin n → ℝ) (i : Fin n) :
    gram U i i = ∑ h, U i h ^ 2 := by
  simp only [gram, Matrix.mul_apply, transpose_apply, of_apply, sq]

theorem gram_trace (U : Fin n → Fin n → ℝ) :
    (gram U).trace = ∑ i, ∑ h, U i h ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, gram_diag]

theorem gram_quad (U : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    quad (gram U) v = ∑ h, (∑ i, v i * U i h) ^ 2 := by
  rw [quad, gram, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec]
  simp only [dotProduct, vecMul, of_apply, sq]

variable {S T : Cov n} {d : Fin n → ℝ} {a : Fin k → ℝ}
    {u : Fin k → Fin n → ℝ} {ω : ℝ}

theorem quad_nn (hs : S.PosSemidef) (v : Fin n → ℝ) : 0 ≤ quad S v := by
  simpa only [quad, star_trivial] using hs.dotProduct_mulVec_nonneg v

/-- Compactness in the factor coordinates allows zero diagonal caps. -/
theorem weighted_attained (w : Fin k → ℝ) (ha : ∀ j, 0 < a j) (hd : ∀ i, 0 ≤ d i)
    (u : Fin k → Fin n → ℝ) (ω : ℝ) :
    ∃ S, feasible d S ∧ ∀ T, feasible d T → weightedObjective w u a ω T ≤ weightedObjective w u a ω S := by
  let C := {U : Fin n → Fin n → ℝ | ∀ i, (∑ h, (U i h)^2) ≤ d i}
  have h0 : C.Nonempty := ⟨0, by intro i; simpa using hd i⟩
  have hc : IsClosed C := by
    unfold C
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  have hk : IsCompact C := by
    let b : Fin n → Fin n → ℝ := fun i _ => Real.sqrt (d i)
    apply (isCompact_Icc (a := -b) (b := b)).of_isClosed_subset hc
    intro U hU
    have h (i l) : |U i l| ≤ b i l := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ((single_le_sum (f := fun h => (U i h)^2)
        (fun _ _ => sq_nonneg _) (mem_univ l)).trans (hU i))
    exact ⟨fun i l => (abs_le.mp (h i l)).1, fun i l => (abs_le.mp (h i l)).2⟩
  have hf : Continuous (fun U => weightedObjective w u a ω (gram U)) := by
    unfold weightedObjective
    simp_rw [gram_trace, gram_quad]
    refine Continuous.sub (continuous_finsetSum _ fun j _ =>
      Continuous.mul continuous_const (Continuous.log (by fun_prop) ?_)) (by fun_prop)
    intro U
    exact (add_pos_of_pos_of_nonneg (ha j) (sum_nonneg fun _ _ => sq_nonneg _)).ne'
  obtain ⟨U, hU, hmax⟩ := hk.exists_isMaxOn h0 hf.continuousOn
  refine ⟨gram U, ⟨gram_psd U, fun i => (gram_diag U i).trans_le (hU i)⟩, ?_⟩
  intro T ht
  obtain ⟨V, rfl⟩ := factor ht.1
  exact hmax (show V ∈ C from fun i => (gram_diag V i).symm.trans_le (ht.2 i))

theorem segment (hs : feasible d S) (ht : feasible d T) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    feasible d ((1 - t) • S + t • T) := by
  refine ⟨(hs.1.smul (sub_nonneg.mpr ht1)).add (ht.1.smul ht0), ?_⟩
  intro i
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hs.2 i) (sub_nonneg.mpr ht1),
    mul_le_mul_of_nonneg_left (ht.2 i) ht0]

private theorem deriv_nonpos {f : ℝ → ℝ} {g : ℝ} (h : HasDerivAt f g 0)
    (hmax : ∀ t, 0 ≤ t → t ≤ 1 → f t ≤ f 0) : g ≤ 0 := by
  apply le_of_tendsto h.tendsto_slope_zero_right
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    (sub_nonpos.mpr (hmax t ht.1.le ht.2))

/-- A one-sided derivative along a segment. No regularity is needed away
from the point at which the supporting functional is evaluated. -/
theorem weighted_support_segment (w : Fin k → ℝ) (ha : ∀ j, 0 < a j) (hs : S.PosSemidef)
    (hmax : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      weightedObjective w u a ω ((1 - t) • S + t • T) ≤ weightedObjective w u a ω S) :
    weightedPairing w u a S T - ω * T.trace ≤ weightedPairing w u a S S - ω * S.trace := by
  let f (t : ℝ) := weightedObjective w u a ω ((1 - t) • S + t • T)
  have h (b c : ℝ) : HasDerivAt (fun t : ℝ => (1 - t)*b + t*c) (c-b) 0 := by
    convert (((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const b).add
      ((hasDerivAt_id' (0:ℝ)).mul_const c) using 1
    ring
  have hr (j : Fin k) :
      HasDerivAt (fun t : ℝ => Real.log (a j + ((1-t)*quad S (u j) + t*quad T (u j))))
        ((quad T (u j) - quad S (u j))/(a j + quad S (u j))) 0 := by
    have hz : a j + ((1-(0:ℝ))*quad S (u j) + 0*quad T (u j)) ≠ 0 := by
      simpa using (add_pos_of_pos_of_nonneg (ha j) (quad_nn hs (u j))).ne'
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using
      ((h (quad S (u j)) (quad T (u j))).const_add (a j)).log hz
  have hf : HasDerivAt f
      ((∑ j, w j * ((quad T (u j) - quad S (u j))/(a j + quad S (u j)))) -
        ω * (T.trace - S.trace)) 0 := by
    unfold f weightedObjective
    simp only [trace_add, trace_smul, quad, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    exact (HasDerivAt.fun_sum (fun j _ => (hr j).const_mul (w j))).sub ((h S.trace T.trace).const_mul ω)
  have hle := deriv_nonpos hf (by
    intro t ht0 ht1
    simpa only [f, sub_zero, zero_smul, add_zero, one_smul] using hmax t ht0 ht1)
  simp only [sub_div, mul_sub, sum_sub_distrib] at hle
  unfold weightedPairing
  linarith only [hle]

/-- Existence of a weighted maximizer with its supporting functional.
The weights may even be signed because the proof uses only a necessary
condition at a maximum. -/
theorem weighted_support (ha : ∀ j, 0 < a j) (hd : ∀ i, 0 ≤ d i)
    (u : Fin k → Fin n → ℝ) (w : Fin k → ℝ) :
    ∃ S, feasible d S ∧ ∀ T, feasible d T →
      (∑ j, w j * (quad T (u j) / (a j + quad S (u j)))) ≤
      (∑ j, w j * (quad S (u j) / (a j + quad S (u j)))) := by
  obtain ⟨S,hs,hmax⟩ := weighted_attained w ha hd u 0
  refine ⟨S,hs,fun T ht => ?_⟩
  have h := weighted_support_segment (u := u) (a := a) (ω := 0) (T := T) w ha hs.1
    (fun _ ht0 ht1 => hmax _ (segment hs ht ht0 ht1))
  simpa only [weightedPairing, zero_mul, sub_zero] using h

theorem attained (ha : ∀ j, 0 < a j) (hd : ∀ i, 0 ≤ d i)
    (u : Fin k → Fin n → ℝ) (ω : ℝ) :
    ∃ S, feasible d S ∧ ∀ T, feasible d T → objective u a ω T ≤ objective u a ω S := by
  simpa only [weightedObjective, one_mul, objective] using
    weighted_attained (fun _ => 1) ha hd u ω

theorem support_segment (ha : ∀ j, 0 < a j) (hs : S.PosSemidef)
    (hmax : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      objective u a ω ((1 - t) • S + t • T) ≤ objective u a ω S) :
    pairing u a S T - ω * T.trace ≤ pairing u a S S - ω * S.trace := by
  simpa only [weightedPairing, one_mul, pairing] using
    weighted_support_segment (u := u) (ω := ω) (T := T) (fun _ => 1) ha hs
      (by simpa only [weightedObjective, one_mul, objective] using hmax)

/-- Equation (20) as a comparison against an arbitrary feasible covariance. -/
theorem support (ha : ∀ j, 0 < a j) (hs : feasible d S)
    (hmax : ∀ Q, feasible d Q → objective u a ω Q ≤ objective u a ω S)
    (ht : feasible d T) :
    pairing u a S T - ω * T.trace ≤ pairing u a S S - ω * S.trace :=
  support_segment ha hs.1 fun _ ht0 ht1 => hmax _ (segment hs ht ht0 ht1)

/-- Second moments of a finite random vector. Normalizing the weights is
unnecessary, allowing restrictions to arbitrary events. -/
def moment {ι : Type*} [Fintype ι] (w : ι → ℝ) (Z : ι → Fin n → ℝ) : Cov n :=
  ∑ b, w b • vecMulVec (Z b) (Z b)

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {Z : ι → Fin n → ℝ}

theorem moment_psd (hw : ∀ b, 0 ≤ w b) (Z : ι → Fin n → ℝ) :
    (moment w Z).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro b _
  apply PosSemidef.smul _ (hw b)
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (Z b)

theorem moment_diag (w : ι → ℝ) (Z : ι → Fin n → ℝ) (i : Fin n) :
    moment w Z i i = ∑ b, w b * (Z b i)^2 := by
  simp only [moment, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, sq]

theorem moment_quad (w : ι → ℝ) (Z : ι → Fin n → ℝ) (v : Fin n → ℝ) :
    quad (moment w Z) v = ∑ b, w b * (v ⬝ᵥ Z b)^2 := by
  simp only [quad, moment, Matrix.sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec, dotProduct_smul,
    dotProduct_comm (Z b) v, sq]
  rfl

end Slicing.Frame
