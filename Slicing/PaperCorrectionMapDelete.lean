module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-! # Section 4, pp. 7–8. Joint lifts

A block of index i in Lean is the manuscript's block i+1. The truncated
point with j blocks is tested against K j before the backward replacements.
The Euclidean unit ball on blocks is expressed by the sum of squared norms. -/
noncomputable section
namespace Slicing.Paper.Lift
open Finset
open scoped RealInnerProductSpace
abbrev X (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Blocks (d m : ℕ) := Fin d → X m
variable {d m k : ℕ}

def trunc (j : ℕ) (x : Blocks d m) (i : Fin d) := if i.val < j then x i else 0

theorem trunc_continuous (j : ℕ) : Continuous (trunc (d := d) (m := m) j) := by
  apply continuous_pi
  intro i
  by_cases h : i.val < j
  · simpa only [trunc,ite_eq_left h] using (continuous_apply i : Continuous fun x : Blocks d m => x i)
  · simp only [trunc,ite_eq_right h]
    exact continuous_const

structure Body (A : Set (Blocks d m)) : Prop where
  closed : IsClosed A
  convex : Convex ℝ A
  symm : ∀ x ∈ A, -x ∈ A
  unit : ∀ x : Blocks d m, (∑ i, ‖x i‖^2) ≤ 1 → x ∈ A

variable (v : Fin d → Fin k → X m) (R : Fin d → Finset (Fin k) → ℝ)
  (K₀ : Set (Blocks d m))

def replace (A : Set (Blocks d m)) (i : Fin d) (I : Finset (Fin k)) :=
  {x : Blocks d m | ∃ y : X m, ‖y‖ ≤ R i I ∧
    (∀ l ∈ I, ⟪v i l,y⟫ = ⟪v i l,x i⟫) ∧ Function.update x i y ∈ A}

def step (A : Set (Blocks d m)) (i : Fin d) :=
  A ∩ ⋂ (I : Finset (Fin k)) (_ : I.Nonempty), replace v R A i I

def K : ℕ → Set (Blocks d m)
  | 0 => K₀
  | j+1 => if hj : j < d then step v R (K j) ⟨j,hj⟩ else K j

def good := ⋂ (j : ℕ) (_ : j ≤ d), trunc j ⁻¹' K v R K₀ j

@[simp] theorem K_zero : K v R K₀ 0 = K₀ := rfl

theorem K_succ {j : ℕ} (hj : j < d) :
    K v R K₀ (j+1) = step v R (K v R K₀ j) ⟨j,hj⟩ := by
  rw [K, dite_eq_left hj]

theorem K_anti : Antitone (K v R K₀) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [K]
  split
  · exact Set.inter_subset_left
  · exact le_rfl

theorem mem_good {x : Blocks d m} :
    x ∈ good v R K₀ ↔ ∀ j ≤ d, trunc j x ∈ K v R K₀ j :=
  Set.mem_iInter₂

namespace Body
variable {A B : Set (Blocks d m)}

theorem inter (ha : Body A) (hb : Body B) : Body (A ∩ B) where
  closed := ha.closed.inter hb.closed
  convex := ha.convex.inter hb.convex
  symm x hx := ⟨ha.symm x hx.1,hb.symm x hx.2⟩
  unit x hx := ⟨ha.unit x hx,hb.unit x hx⟩

theorem iInter {ι : Sort*} {S : ι → Set (Blocks d m)} (h : ∀ i, Body (S i)) :
    Body (⋂ i, S i) where
  closed := isClosed_iInter fun i => (h i).closed
  convex := convex_iInter fun i => (h i).convex
  symm x hx := Set.mem_iInter.mpr fun i => (h i).symm x (Set.mem_iInter.mp hx i)
  unit x hx := Set.mem_iInter.mpr fun i => (h i).unit x hx

theorem pre_trunc (ha : Body A) (j : ℕ) : Body (trunc j ⁻¹' A) where
  closed := ha.closed.preimage (trunc_continuous j)
  convex := by
    intro x hx y hy a b hab hba he
    change trunc j (a • x + b • y) ∈ A
    have ht : trunc j (a • x + b • y) = a • trunc j x + b • trunc j y := by
      funext i
      by_cases hi : i.val < j <;> simp [trunc,hi]
    rw [ht]
    exact ha.convex hx hy hab hba he
  symm x hx := by
    change trunc j (-x) ∈ A
    have ht : trunc j (-x) = -(trunc j x) := by
      funext i
      by_cases hi : i.val < j <;> simp [trunc,hi]
    rw [ht]
    exact ha.symm _ hx
  unit x hx := by
    apply ha.unit
    refine le_trans (sum_le_sum fun i _ => ?_) hx
    by_cases hi : i.val < j <;> simp [trunc,hi]

end Body

variable {A : Set (Blocks d m)}

/-- Project the closed constraints along the compact ball of replacements. -/
theorem replace_closed (hA : IsClosed A) (i : Fin d) (I : Finset (Fin k)) :
    IsClosed (replace v R A i I) := by
  let B := Metric.closedBall (0 : X m) (R i I)
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let U : Blocks d m × B → Blocks d m := fun z => Function.update z.1 i z.2.val
  let E (l : Fin k) : Set (Blocks d m × B) :=
    {z | ⟪v i l,z.2.val⟫ = ⟪v i l,z.1 i⟫}
  have hc : Continuous U := continuous_fst.update i (continuous_subtype_val.comp continuous_snd)
  have he (l : Fin k) : IsClosed (E l) :=
    isClosed_eq (continuous_const.inner (continuous_subtype_val.comp continuous_snd))
      (continuous_const.inner ((continuous_apply i).comp continuous_fst))
  have h : replace v R A i I = Prod.fst '' ((⋂ l ∈ (I : Set (Fin k)), E l) ∩ U ⁻¹' A) := by
    ext x
    constructor
    · rintro ⟨y,hy,hl,hu⟩
      let b : B := ⟨y, by simpa [B,Metric.mem_closedBall] using hy⟩
      exact ⟨(x,b), ⟨Set.mem_iInter₂.mpr hl,hu⟩,rfl⟩
    · rintro ⟨⟨z,y⟩,⟨hl,hu⟩,rfl⟩
      exact ⟨y.val, by simpa only [B,Metric.mem_closedBall,dist_zero_right] using y.property,
        Set.mem_iInter₂.mp hl,hu⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _
    ((isClosed_biInter fun l _ => he l).inter (hA.preimage hc))

theorem replace_convex (hA : Convex ℝ A) (i : Fin d) (I : Finset (Fin k)) :
    Convex ℝ (replace v R A i I) := by
  rintro x ⟨u,hu,he,hx⟩ y ⟨w,hw,hf,hy⟩ a b ha hb hab
  refine ⟨a • u + b • w,?_,?_,?_⟩
  · have hu' : u ∈ Metric.closedBall (0 : X m) (R i I) := by simpa [Metric.mem_closedBall]
    have hw' : w ∈ Metric.closedBall (0 : X m) (R i I) := by simpa [Metric.mem_closedBall]
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      convex_closedBall _ _ hu' hw' ha hb hab
  · intro l hl
    simp only [Pi.add_apply,Pi.smul_apply,inner_add_right,real_inner_smul_right,he l hl,hf l hl]
  · have h : Function.update (a • x + b • y) i (a • u + b • w) =
        a • Function.update x i u + b • Function.update y i w := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [h]
    exact hA hx hy ha hb hab

theorem replace_body (hA : Body A) (i : Fin d) (I : Finset (Fin k)) (hR : 1 ≤ R i I) :
    Body (replace v R A i I) where
  closed := replace_closed v R hA.closed i I
  convex := replace_convex v R hA.convex i I
  symm := by
    rintro x ⟨y,hy,he,hx⟩
    refine ⟨-y, by simpa, ?_, ?_⟩
    · intro l hl
      simp [he l hl]
    · have h : Function.update (-x) i (-y) = -Function.update x i y := by
        funext j
        by_cases hj : j = i <;> simp [hj]
      rw [h]
      exact hA.symm _ hx
  unit x hx := by
    have hi : ‖x i‖^2 ≤ 1 :=
      (single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hx
    have h : ‖x i‖ ≤ 1 := by nlinarith only [hi]
    exact ⟨x i,h.trans hR,fun _ _ => rfl, by rw [Function.update_eq_self]; exact hA.unit _ hx⟩

theorem K_body (h₀ : Body K₀) (hR : ∀ i I, I.Nonempty → 1 ≤ R i I) (j : ℕ) :
    Body (K v R K₀ j) := by
  induction j with
  | zero => exact h₀
  | succ j ih =>
    rw [K]
    split
    · exact ih.inter (Body.iInter fun I => Body.iInter fun hI =>
        replace_body v R ih _ I (hR _ I hI))
    · exact ih

theorem good_body (h₀ : Body K₀) (hR : ∀ i I, I.Nonempty → 1 ≤ R i I) :
    Body (good v R K₀) :=
  Body.iInter fun j => Body.iInter fun _ => (K_body v R K₀ h₀ hR j).pre_trunc j

theorem mem_K_succ {x : Blocks d m} {j : ℕ} (hj : j < d) :
    x ∈ K v R K₀ (j+1) ↔ x ∈ K v R K₀ j ∧
      ∀ I : Finset (Fin k), I.Nonempty → x ∈ replace v R (K v R K₀ j) ⟨j,hj⟩ I := by
  rw [K_succ v R K₀ hj,step,Set.mem_inter_iff,Set.mem_iInter₂]

/-- Replace the first j components in descending order. Each replacement
preserves the coordinates not yet processed. -/
theorem backwards (I : Fin d → Finset (Fin k)) {j : ℕ} (hj : j ≤ d)
    (hI : ∀ i : Fin d, i.val < j → (I i).Nonempty)
    {x : Blocks d m} (hx : x ∈ K v R K₀ j) :
    ∃ y ∈ K₀, (∀ i : Fin d, i.val < j → ‖y i‖ ≤ R i (I i) ∧
      ∀ l ∈ I i, ⟪v i l,y i⟫ = ⟪v i l,x i⟫) ∧ (∀ i : Fin d, j ≤ i.val → y i = x i) := by
  induction j generalizing x with
  | zero => exact ⟨x,hx,fun i hi => (Nat.not_lt_zero i.val hi).elim,fun _ _ => rfl⟩
  | succ j ih =>
    let t : Fin d := ⟨j,hj⟩
    obtain ⟨z,hz,he,hx'⟩ := ((mem_K_succ v R K₀ hj).mp hx).2 (I t) (hI t (Nat.lt_succ_self j))
    obtain ⟨y,hy,ha,hb⟩ := ih (Nat.le_of_lt hj)
      (fun i hi => hI i (Nat.lt_succ_of_lt hi)) hx'
    refine ⟨y,hy,?_,?_⟩
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with heq|hlt
      · have hit : i = t := Fin.ext heq
        subst i
        rw [hb t le_rfl,Function.update_self]
        exact ⟨hz,he⟩
      · have hit : i ≠ t := fun h => hlt.ne (congrArg Fin.val h)
        have h := ha i hlt
        rw [Function.update_of_ne hit] at h
        exact h
    · intro i hi
      have hit : i ≠ t := fun h => (ne_of_gt hi) (congrArg Fin.val h)
      rw [hb i (Nat.le_of_succ_le hi),Function.update_of_ne hit]

def Prefix (I : Fin d → Finset (Fin k)) :=
  ∃ j ≤ d, ∀ i : Fin d, (I i).Nonempty ↔ i.val < j

theorem prefix_of_initial {I : Fin d → Finset (Fin k)}
    (h : ∀ i l : Fin d, i ≤ l → (I l).Nonempty → (I i).Nonempty) : Prefix I := by
  classical
  let P (j : ℕ) := ∀ i : Fin d, i.val < j → (I i).Nonempty
  have h₀ : P 0 := fun i hi => (Nat.not_lt_zero i.val hi).elim
  refine ⟨Nat.findGreatest P d,Nat.findGreatest_le _,fun i =>
    ⟨fun hi => ?_,Nat.findGreatest_spec (Nat.zero_le d) h₀ i⟩⟩
  exact Nat.le_findGreatest i.isLt fun l hl => h l i (Nat.le_of_lt_succ hl) hi

theorem prefix_of_antitone {I : Fin d → Finset (Fin k)} (h : Antitone I) : Prefix I :=
  prefix_of_initial fun _ _ hil hi => hi.mono (h hil)

/-- Joint lift from the truncation conditions, before applying the
orthogonal projections onto the kernels. -/
theorem joint {I : Fin d → Finset (Fin k)} (hI : Prefix I)
    {x : Blocks d m} (hx : x ∈ good v R K₀) :
    ∃ y ∈ K₀, (∀ i, ∀ l ∈ I i, ⟪v i l,y i⟫ = ⟪v i l,x i⟫) ∧
      (∀ i, (I i).Nonempty → ‖y i‖ ≤ R i (I i)) ∧ (∀ i, I i = ∅ → y i = 0) := by
  obtain ⟨j,hj,h⟩ := hI
  obtain ⟨y,hy,ha,hb⟩ := backwards v R K₀ I hj (fun i => (h i).mpr)
    ((mem_good v R K₀).mp hx j hj)
  refine ⟨y,hy,?_,?_,?_⟩
  · intro i l hl
    have hi := (h i).mp ⟨l,hl⟩
    simpa only [trunc,ite_eq_left hi] using (ha i hi).2 l hl
  · exact fun i hi => (ha i ((h i).mp hi)).1
  · intro i hi
    have he : ¬ i.val < j := fun hlt => ((h i).mpr hlt).ne_empty hi
    rw [hb i (le_of_not_gt he),trunc,ite_eq_right he]

end Slicing.Paper.Lift
end
end

@[expose] public section

/-! # Section 4, pp. 7–8. The kernel condition in (17) and (18)

Working on the full product, test the body only on the orthogonal
complement and project each representing vector to that complement.
The projected replacement is the required lift. -/
noncomputable section
namespace Slicing.Paper.Lift
open Finset
open scoped RealInnerProductSpace Pointwise
variable {d m k : ℕ} (p : Fin d → Submodule ℝ (X m))

def proj (x : Blocks d m) (i : Fin d) := (p i).starProjection (x i)
def res (x : Blocks d m) := x - proj p x

theorem proj_continuous : Continuous (proj p) :=
  continuous_pi fun i => (p i).starProjection.continuous.comp (continuous_apply i)

theorem res_continuous : Continuous (res p) :=
  continuous_id.sub (proj_continuous p)

theorem proj_smul (c : ℝ) (x : Blocks d m) : proj p (c • x) = c • proj p x :=
  funext fun i => (p i).starProjection.map_smul c (x i)

theorem res_apply (x : Blocks d m) (i : Fin d) :
    res p x i = (p i)ᗮ.starProjection (x i) :=
  (Submodule.starProjection_orthogonal_val (K := p i) (x i)).symm

theorem res_norm_le (x : Blocks d m) (i : Fin d) : ‖res p x i‖ ≤ ‖x i‖ := by
  rw [res_apply]
  exact (p i)ᗮ.norm_starProjection_apply_le _

theorem res_energy_le (x : Blocks d m) :
    (∑ i, ‖res p x i‖^2) ≤ ∑ i, ‖x i‖^2 :=
  sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (res_norm_le p x i) 2

theorem proj_res (x : Blocks d m) : proj p (res p x) = 0 := by
  funext i
  have h : (p i).starProjection ((p i).starProjection (x i)) = (p i).starProjection (x i) :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _)
  simp only [proj,res,Pi.sub_apply,map_sub,h,sub_self,Pi.zero_apply]

theorem res_body {K₀ : Set (Blocks d m)} (h₀ : Body K₀) :
    Body (res p ⁻¹' K₀) where
  closed := h₀.closed.preimage (res_continuous p)
  convex := by
    intro x hx y hy a b ha hb hab
    change res p (a • x + b • y) ∈ K₀
    have h : res p (a • x + b • y) = a • res p x + b • res p y := by
      funext i
      simp only [res_apply,Pi.add_apply,Pi.smul_apply,map_add,map_smul]
    rw [h]
    exact h₀.convex hx hy ha hb hab
  symm x hx := by
    change res p (-x) ∈ K₀
    have h : res p (-x) = -res p x := by
      funext i
      simp only [res_apply,Pi.neg_apply,map_neg]
    rw [h]
    exact h₀.symm _ hx
  unit x hx := h₀.unit _ ((res_energy_le p x).trans hx)

variable (v : Fin d → Fin k → X m)

def projected (i : Fin d) (l : Fin k) := (p i)ᗮ.starProjection (v i l)

theorem projected_inner (x : Blocks d m) (i : Fin d) (l : Fin k) :
    ⟪projected p v i l,x i⟫ = ⟪v i l,res p x i⟫ := by
  rw [projected,res_apply,Submodule.inner_starProjection_left_eq_right]

variable (R : Fin d → Finset (Fin k) → ℝ) (K₀ : Set (Blocks d m))

theorem kernel_body (h₀ : Body K₀) (hR : ∀ i I, I.Nonempty → 1 ≤ R i I) :
    Body (good (projected p v) R (res p ⁻¹' K₀)) :=
  good_body _ _ _ (res_body p h₀) hR

theorem joint_kernel {I : Fin d → Finset (Fin k)} (hI : Prefix I)
    {x : Blocks d m} (hx : x ∈ good (projected p v) R (res p ⁻¹' K₀)) :
    ∃ y ∈ K₀, proj p y = 0 ∧
      (∀ i, ∀ l ∈ I i, ⟪v i l,proj p x i + y i⟫ = ⟪v i l,x i⟫) ∧
      (∀ i, (I i).Nonempty → ‖y i‖ ≤ R i (I i)) ∧ (∀ i, I i = ∅ → y i = 0) := by
  obtain ⟨z,hz,he,hn,hemp⟩ := joint (projected p v) R (res p ⁻¹' K₀) hI hx
  refine ⟨res p z,hz,proj_res p z,?_,fun i hi => (res_norm_le p z i).trans (hn i hi),?_⟩
  · intro i l hl
    rw [inner_add_right,← projected_inner p v z,he i l hl,projected_inner,← inner_add_right,
      res,Pi.sub_apply,add_sub_cancel]
  · intro i hi
    rw [res_apply,hemp i hi,map_zero]

/-- Pull the dilation of the signing body through the simultaneous lift.
This also covers c = 0 without a division. -/
theorem joint_kernel_smul {I : Fin d → Finset (Fin k)} (hI : Prefix I)
    {c : ℝ} (hc : 0 ≤ c) {x : Blocks d m}
    (hx : x ∈ c • good (projected p v) R (res p ⁻¹' K₀)) :
    ∃ y ∈ c • K₀, proj p y = 0 ∧
      (∀ i, ∀ l ∈ I i, ⟪v i l,proj p x i + y i⟫ = ⟪v i l,x i⟫) ∧
      (∀ i, (I i).Nonempty → ‖y i‖ ≤ c * R i (I i)) ∧ (∀ i, I i = ∅ → y i = 0) := by
  obtain ⟨z,hz,rfl⟩ := Set.mem_smul_set.mp hx
  obtain ⟨y,hy,hp,he,hn,hemp⟩ := joint_kernel p v R K₀ hI hz
  refine ⟨c • y,Set.smul_mem_smul_set hy,?_,?_,?_,?_⟩
  · rw [proj_smul,hp,smul_zero]
  · intro i l hl
    rw [proj_smul,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,← smul_add,
      real_inner_smul_right,real_inner_smul_right,he i l hl]
  · intro i hi
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hn i hi) hc
  · intro i hi
    rw [Pi.smul_apply,hemp i hi,smul_zero]

end Slicing.Paper.Lift
end
end

@[expose] public section

/-! # One deletion in a fixed preparation, §7

Write B for the pre-existing feature Gram matrix DᵀD. Since every remaining
feature row is restricted by deleting the same coordinate, B is replaced by
a principal submatrix. We compute the log determinant change using the
cofactor formula, and the residual bound by completing a square. -/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop
open Matrix Finset

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ} {B A : Mat n}

def R (B : Mat n) := (1+B)⁻¹
def J (B : Mat n) := Real.log (1+B).det
def normSq (x : Fin n → ℝ) := x ⬝ᵥ x
def energy (B : Mat n) (x : Fin n → ℝ) := x ⬝ᵥ R B *ᵥ x
def cut (B : Mat (n+1)) (i : Fin (n+1)) := B.submatrix i.succAbove i.succAbove
def omitAt (x : Fin (n+1) → ℝ) (i : Fin (n+1)) (j : Fin n) := x (i.succAbove j)

theorem psd_self (x : Fin n → ℝ) : (vecMulVec x x).PosSemidef := by
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star x

theorem positive (hb : B.PosSemidef) : (1+B).PosDef := PosDef.one.add_posSemidef hb

theorem cut_psd {D : Mat (n+1)} (hd : D.PosSemidef) (i : Fin (n+1)) :
    (cut D i).PosSemidef := hd.submatrix _

theorem normSq_nn (x : Fin n → ℝ) : 0 ≤ normSq x :=
  sum_nonneg (s := univ) fun i _ => mul_self_nonneg (x i)

theorem psd_eval (hb : B.PosSemidef) (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ B *ᵥ x := by
  simpa only [star_trivial] using hb.dotProduct_mulVec_nonneg x

theorem energy_nn (hb : B.PosSemidef) (x : Fin n → ℝ) : 0 ≤ energy B x :=
  psd_eval (positive hb).inv.posSemidef x

theorem solve (hb : B.PosSemidef) (x : Fin n → ℝ) :
    (1+B) *ᵥ (R B *ᵥ x) = x := by
  rw [R,mulVec_mulVec,Matrix.mul_nonsing_inv (1+B)
    (isUnit_iff_ne_zero.mpr (positive hb).det_pos.ne'),one_mulVec]

theorem remainder (hb : B.PosSemidef) (x z : Fin n → ℝ) :
    energy B x - (2*(x ⬝ᵥ z) - z ⬝ᵥ (1+B) *ᵥ z) =
      (R B *ᵥ x - z) ⬝ᵥ (1+B) *ᵥ (R B *ᵥ x - z) := by
  have h : R B *ᵥ x ⬝ᵥ (1+B) *ᵥ z = z ⬝ᵥ (1+B) *ᵥ (R B *ᵥ x) := by
    simpa only [star_trivial] using
      (positive hb).isHermitian.star_dotProduct_mulVec_comm (R B *ᵥ x) z
  rw [energy,mulVec_sub,solve hb,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    h,solve hb,dotProduct_comm z x,dotProduct_comm (R B *ᵥ x) x]
  ring

theorem anti (hb : B.PosSemidef) (ha : A.PosSemidef) (x : Fin n → ℝ) :
    energy (B+A) x ≤ energy B x := by
  let z := R (B+A) *ᵥ x
  have h := (remainder hb x z).trans_ge
    (psd_eval (positive hb).posSemidef (R B *ᵥ x - z))
  have h' : z ⬝ᵥ (1+B) *ᵥ z + z ⬝ᵥ A *ᵥ z = x ⬝ᵥ z := by
    rw [← dotProduct_add,← add_mulVec,add_assoc,show (1+(B+A)) *ᵥ z = x from
      solve (hb.add ha) x,dotProduct_comm]
  change x ⬝ᵥ z ≤ _
  linarith only [h,h',psd_eval ha z]

theorem energy_le (hb : B.PosSemidef) (x : Fin n → ℝ) :
    energy B x ≤ normSq x := by
  have h := anti (PosSemidef.zero : (0 : Mat n).PosSemidef) hb x
  rw [zero_add] at h
  simpa only [energy,normSq,R,add_zero,inv_one,one_mulVec] using h

theorem diag (B : Mat n) (i : Fin n) :
    energy B (Pi.single i 1) = R B i i := by
  simp [energy,single_dotProduct,mulVec_single]

theorem diag_bounds (hb : B.PosSemidef) (i : Fin n) :
    0 < R B i i ∧ R B i i ≤ 1 := by
  refine ⟨(positive hb).inv.diag_pos,?_⟩
  rw [← diag]
  exact (energy_le hb _).trans_eq (by simp [normSq])

theorem diag_anti (hb : B.PosSemidef) (ha : A.PosSemidef) (i : Fin n) :
    R (B+A) i i ≤ R B i i := by
  rw [← diag,← diag]
  exact anti hb ha _

/-- The cap for a feature c/√ρ already present in the list. -/
theorem feature_cap (hb : B.PosSemidef) (c : Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hf : (B - ρ⁻¹ • vecMulVec c c).PosSemidef) : energy B c ≤ ρ := by
  let z := R B *ᵥ c
  have h := psd_eval hf z
  have ho : z ⬝ᵥ vecMulVec c c *ᵥ z = (c ⬝ᵥ z)^2 := by
    simp only [mulVec,vecMulVec_apply,dotProduct,sq,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul,ho] at h
  have he : normSq z + z ⬝ᵥ B *ᵥ z = c ⬝ᵥ z := by
    rw [normSq,← dotProduct_add,← one_mulVec z,one_mulVec]
    have eq : z + B *ᵥ z = c := by
      simpa only [z,add_mulVec,one_mulVec] using solve hb c
    rw [eq,dotProduct_comm]
  have h₂ : ρ⁻¹ * (c ⬝ᵥ z)^2 ≤ c ⬝ᵥ z := by
    linarith only [h,he,normSq_nn z]
  rw [inv_mul_le_iff₀ hρ] at h₂
  change c ⬝ᵥ z ≤ ρ
  by_contra! h₃
  linarith only [h₂,mul_lt_mul_of_pos_right h₃ (hρ.trans h₃)]

section Delete
variable {D E : Mat (n+1)}

theorem cut_one_add (D : Mat (n+1)) (i : Fin (n+1)) :
    cut (1+D) i = 1 + cut D i := by
  ext j k
  simp [cut,one_apply]

theorem cut_add (D E : Mat (n+1)) (i : Fin (n+1)) :
    cut (D+E) i = cut D i + cut E i := rfl

private theorem insert_dot (i : Fin (n+1)) (x : Fin (n+1) → ℝ) (z : Fin n → ℝ) :
    x ⬝ᵥ (i.insertNth (α := fun _ => ℝ) 0 z) = omitAt x i ⬝ᵥ z := by
  rw [dotProduct,Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,mul_zero,zero_add]
  rfl

private theorem insert_quad (D : Mat (n+1)) (i : Fin (n+1)) (z : Fin n → ℝ) :
    let y := i.insertNth (α := fun _ => ℝ) 0 z
    y ⬝ᵥ D *ᵥ y = z ⬝ᵥ cut D i *ᵥ z := by
  intro y
  rw [dotProduct,Fin.sum_univ_succAbove _ i]
  simp only [y,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,zero_mul,zero_add]
  rw [dotProduct]
  apply sum_congr rfl
  intro j _
  rw [mulVec,insert_dot]
  rfl

/-- A principal deletion decreases each restricted quadratic form by
at least the square of the deleted residual entry. -/
theorem residual_drop (hd : D.PosSemidef) (i : Fin (n+1)) (c : Fin (n+1) → ℝ) :
    ((R D *ᵥ c) i)^2 ≤ energy D c - energy (cut D i) (omitAt c i) := by
  let z := R (cut D i) *ᵥ omitAt c i
  let y := i.insertNth (α := fun _ => ℝ) 0 z
  let t := R D *ᵥ c - y
  have h : c ⬝ᵥ y = energy (cut D i) (omitAt c i) := insert_dot i c z
  have ht : y ⬝ᵥ (1+D) *ᵥ y = energy (cut D i) (omitAt c i) := by
    rw [insert_quad,cut_one_add]
    rw [show (1+cut D i) *ᵥ z = omitAt c i from solve (cut_psd hd i) _,dotProduct_comm]
    rfl
  have hrem := remainder hd c y
  rw [h,ht,show 2*energy (cut D i) (omitAt c i) - energy (cut D i) (omitAt c i) =
    energy (cut D i) (omitAt c i) by ring] at hrem
  rw [hrem]
  have hle : (t i)^2 ≤ normSq t := by
    rw [sq]
    exact single_le_sum (f := fun j => t j * t j) (fun j _ => mul_self_nonneg _) (mem_univ i)
  have ti : t i = (R D *ᵥ c) i := by simp [t,y]
  rw [ti] at hle
  change _ ≤ t ⬝ᵥ (1+D) *ᵥ t
  rw [add_mulVec,one_mulVec,dotProduct_add]
  exact hle.trans (le_add_of_nonneg_right (psd_eval hd t))

/-- Exact cofactor identity in logarithmic form. -/
theorem cofactor (hd : D.PosSemidef) (i : Fin (n+1)) :
    J (cut D i) - J D = Real.log (R D i i) := by
  have hr : R D i i = (1 + cut D i).det / (1+D).det := by
    rw [← cut_one_add,R,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
      adjugate_fin_succ_eq_det_submatrix,← two_mul,pow_mul]
    simp [cut,div_eq_mul_inv,mul_comm]
  rw [hr,Real.log_div (positive (cut_psd hd i)).det_pos.ne' (positive hd).det_pos.ne']
  rfl

theorem full_drop (hd : D.PosSemidef) (i : Fin (n+1)) :
    1 - R D i i ≤ J D - J (cut D i) := by
  linarith only [cofactor hd i,Real.log_le_sub_one_of_pos (diag_bounds hd i).1]

/-- Subtract the two cofactor identities *before* bounding their logs.
This proves the Kᵢᵢ bound for any positive semidefinite feature increment E. -/
theorem block_drop (hd : D.PosSemidef) (he : E.PosSemidef) (i : Fin (n+1)) :
    R D i i - R (D+E) i i ≤
      (J (D+E) - J D) - (J (cut D i + cut E i) - J (cut D i)) := by
  have hn := hd.add he
  have h₁ := (diag_bounds hd i).1
  have h₂ := (diag_bounds hn i).1
  have h := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [Real.log_div h₂.ne' h₁.ne'] at h
  have hq : R D i i - R (D+E) i i ≤ 1 - R (D+E) i i/R D i i := by
    rw [show 1 - R (D+E) i i/R D i i = (R D i i - R (D+E) i i)/R D i i from by
      rw [sub_div,div_self h₁.ne']]
    exact le_div_self (sub_nonneg.mpr (diag_anti hd he i)) h₁ (diag_bounds hd i).2
  rw [← cut_add]
  linarith only [cofactor hd i,cofactor hn i,hq,h]

end Delete
end Slicing.Manuscript.MatrixDrop
end
end

@[expose] public section

/-! # Determinant change upon inserting feature rows and deleting a coordinate

Each inserted row is expressed in its own price units. All statements
hold for singular Gram matrices, including a zero pre-existing matrix.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop
open Matrix Finset
variable {n m : ℕ} {B A : Mat n}

theorem mono (hb : B.PosSemidef) (ha : A.PosSemidef) : J B ≤ J (B+A) := by
  induction n with
  | zero => simp [J,Matrix.det_isEmpty]
  | succ n ih =>
    have h := ih (cut_psd hb 0) (cut_psd ha 0)
    linarith only [h,diag_anti hb ha 0,block_drop hb ha 0]

theorem zeroJ (n : ℕ) : J (0 : Mat n) = 0 := by simp [J]

theorem J_nn (hb : B.PosSemidef) : 0 ≤ J B := by
  simpa only [zeroJ,zero_add] using mono (PosSemidef.zero : (0 : Mat n).PosSemidef) hb

theorem contract (hb : B.PosSemidef) (h : (A-B).PosSemidef) : J B ≤ J A := by
  simpa only [add_sub_cancel] using mono hb h

/-- Rank-one determinant update with the exact denominator. -/
theorem insert_one (hb : B.PosSemidef) (x : Fin n → ℝ) :
    J (B + vecMulVec x x) - J B = Real.log (1 + energy B x) := by
  have he : (1+B+vecMulVec x x).det = (1+B).det * (1 + energy B x) := by
    erw [Matrix.vecMulVec_eq (Fin 1),Matrix.det_add_mul _ _
      (isUnit_iff_ne_zero.mpr (positive hb).det_pos.ne'),det_fin_one,
      Matrix.add_apply,Matrix.one_apply_eq,Matrix.mul_assoc]
    rfl
  have hh := add_pos_of_pos_of_nonneg zero_lt_one (energy_nn hb x)
  rw [J,J,← add_assoc,he,Real.log_mul (positive hb).det_pos.ne' hh.ne']
  ring

/-- This applies each time a new feature arrives, regardless of how many
earlier rows have already been inserted. -/
theorem insert_one_le (hb : B.PosSemidef) (x : Fin n → ℝ) :
    J (B + vecMulVec x x) ≤ J B + Real.log (1 + normSq x) := by
  have h := Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (energy_nn hb x))
    (add_le_add_right (energy_le hb x) 1)
  linarith only [insert_one hb x,h]

abbrev Rows (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def gram (u : Rows m n) := uᵀ * u

def restrict (u : Rows m (n+1)) (i : Fin (n+1)) : Rows m n :=
  u.submatrix id i.succAbove

theorem gram_psd (u : Rows m n) : (gram u).PosSemidef := by
  simpa only [gram,conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self u

theorem gram_sum (u : Rows m n) : gram u = ∑ j, vecMulVec (u j) (u j) := by
  ext i k
  simp [gram,Matrix.mul_apply,Matrix.sum_apply,vecMulVec_apply]

theorem gram_restrict (u : Rows m (n+1)) (i : Fin (n+1)) :
    gram (restrict u i) = cut (gram u) i := by
  ext j k
  simp [gram,Matrix.mul_apply,restrict,cut]

theorem gram_part_psd (u : Rows m n) (s : Finset (Fin m)) :
    (∑ j ∈ s, vecMulVec (u j) (u j)).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact PosSemidef.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (psd_self _).add ih

theorem insert_rows (hb : B.PosSemidef) (u : Rows m n) :
    J (B+gram u) - J B ≤ ∑ j, Real.log (1+normSq (u j)) := by
  rw [gram_sum]
  suffices h : ∀ s : Finset (Fin m), J (B + ∑ j ∈ s, vecMulVec (u j) (u j)) - J B ≤
      ∑ j ∈ s, Real.log (1+normSq (u j)) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,add_comm (vecMulVec (u i) (u i)),← add_assoc]
    linarith only [ih,insert_one_le (hb.add (gram_part_psd u s)) (u i)]

/-- The incremental log determinant on the column space equals the
log determinant of I + A' T₋ A'ᵀ used on page 16. -/
theorem block_identity (hb : B.PosSemidef) (u : Rows m n) :
    J (B+gram u) - J B = Real.log (1 + u * R B * uᵀ).det := by
  have hdet : (1+(B+gram u)).det = (1+B).det * (1 + u * R B * uᵀ).det := by
    rw [← add_assoc,gram,Matrix.det_add_mul _ _
      (isUnit_iff_ne_zero.mpr (positive hb).det_pos.ne')]
    rfl
  have hpos := (positive (hb.add (gram_psd u))).det_pos
  rw [hdet] at hpos
  have hn := pos_of_mul_pos_right hpos (positive hb).det_pos.le
  rw [J,J,hdet,Real.log_mul (positive hb).det_pos.ne' hn.ne']
  ring

theorem block_le (hb : B.PosSemidef) (u : Rows m n) :
    Real.log (1 + u * R B * uᵀ).det ≤ ∑ j, Real.log (1+normSq (u j)) :=
  (block_identity hb u).symm.trans_le (insert_rows hb u)

theorem delete_block {D : Mat (n+1)} (hd : D.PosSemidef) (u : Rows m (n+1)) (i : Fin (n+1)) :
    R D i i - R (D+gram u) i i ≤ Real.log (1 + u * R D * uᵀ).det -
      Real.log (1 + (restrict u i) * R (cut D i) * (restrict u i)ᵀ).det := by
  rw [← block_identity hd,← block_identity (cut_psd hd i),gram_restrict]
  exact block_drop hd (gram_psd _) i

end Slicing.Manuscript.MatrixDrop
end
end

@[expose] public section

/-! # A whole preparation with fixed feature lists

The same sequence of coordinate deletions yields three simultaneous
estimates. The first uses squared residuals, the second the diagonal of
the inverse difference, and the last the full inverse diagonal deficit.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop
open Finset Matrix
variable {m n t : ℕ} {B A : Mat n}

/-- The first-stage diagonal in (38) dominates the inverse difference.
Evaluate the variational formula at the old maximizer. -/
theorem quadratic_diff (hb : B.PosSemidef) (ha : A.PosSemidef) (x : Fin n → ℝ) :
    energy B x - energy (B+A) x ≤ (R B *ᵥ x) ⬝ᵥ A *ᵥ (R B *ᵥ x) := by
  let z := R B *ᵥ x
  have h := (remainder (hb.add ha) x z).trans_ge
    (psd_eval (positive (hb.add ha)).posSemidef (R (B+A) *ᵥ x - z))
  have hz : z ⬝ᵥ (1+(B+A)) *ᵥ z = x ⬝ᵥ z + z ⬝ᵥ A *ᵥ z := by
    rw [← add_assoc,add_mulVec,dotProduct_add,show (1+B) *ᵥ z = x from solve hb x,
      dotProduct_comm z x]
  change x ⬝ᵥ z - _ ≤ z ⬝ᵥ A *ᵥ z
  linarith only [h,hz]

structure Stage (m n : ℕ) where
  base : Mat n
  rows : Rows m n
  psd : base.PosSemidef

namespace Stage

def total (u : Stage m n) := u.base + gram u.rows
def block (u : Stage m n) := J u.total - J u.base
def trace (u : Stage m n) := ∑ j, energy u.base (u.rows j)
def residual (u : Stage m n) (i : Fin n) := ∑ j, ((R u.base *ᵥ u.rows j) i)^2
def K (u : Stage m n) (i : Fin n) := R u.base i i - R u.total i i
def full (u : Stage m n) (i : Fin n) := 1 - R u.total i i

def erase (u : Stage m (n+1)) (i : Fin (n+1)) : Stage m n where
  base := cut u.base i
  rows := restrict u.rows i
  psd := cut_psd u.psd i

theorem pd (u : Stage m n) : u.total.PosSemidef := u.psd.add (gram_psd _)
theorem block_nn (u : Stage m n) : 0 ≤ u.block := sub_nonneg.mpr (mono u.psd (gram_psd _))
theorem trace_nn (u : Stage m n) : 0 ≤ u.trace :=
  sum_nonneg (s := univ) fun j _ => energy_nn u.psd (u.rows j)

theorem K_nn (u : Stage m n) (i : Fin n) : 0 ≤ u.K i :=
  sub_nonneg.mpr (diag_anti u.psd (gram_psd u.rows) i)

theorem K_le_full (u : Stage m n) (i : Fin n) : u.K i ≤ u.full i :=
  sub_le_sub (diag_bounds u.psd i).2 le_rfl

theorem K_le_residual (u : Stage m n) (i : Fin n) : u.K i ≤ u.residual i := by
  let x : Fin n → ℝ := Pi.single i 1
  let z := R u.base *ᵥ x
  have h (j) : u.rows j ⬝ᵥ z = (R u.base *ᵥ u.rows j) i := by
    have hh := (positive u.psd).inv.isHermitian.star_dotProduct_mulVec_comm (u.rows j) x
    simpa only [star_trivial,x,single_dotProduct,one_mul,z,R] using hh
  rw [K,← diag,← diag]
  apply (quadratic_diff u.psd (gram_psd u.rows) x).trans_eq
  change z ⬝ᵥ gram u.rows *ᵥ z = _
  rw [gram,← mulVec_mulVec,dotProduct_transpose_mulVec]
  unfold residual
  rw [dotProduct]
  exact sum_congr rfl fun j _ => by
    change (u.rows j ⬝ᵥ z) * (u.rows j ⬝ᵥ z) = _
    rw [h,sq]

theorem erase_total (u : Stage m (n+1)) (i : Fin (n+1)) :
    (u.erase i).total = cut u.total i := by
  change cut u.base i + gram (restrict u.rows i) = cut (u.base + gram u.rows) i
  rw [gram_restrict,cut_add]

theorem residual_le (u : Stage m (n+1)) (i : Fin (n+1)) :
    u.residual i ≤ u.trace - (u.erase i).trace := by
  rw [trace,trace,← sum_sub_distrib]
  exact sum_le_sum (s := univ) fun j _ => residual_drop u.psd i (u.rows j)

theorem K_le (u : Stage m (n+1)) (i : Fin (n+1)) :
    u.K i ≤ u.block - (u.erase i).block := by
  rw [block,block,erase_total,total,cut_add]
  exact block_drop u.psd (gram_psd u.rows) i

theorem full_le (u : Stage m (n+1)) (i : Fin (n+1)) :
    u.full i ≤ J u.total - J (u.erase i).total := by
  rw [erase_total]
  exact full_drop u.pd i

end Stage

/-- A sequence of coordinate deletions in a single preparation.
All rows, their prices and the pre-existing features are held fixed
and restricted to each successive set of surviving coordinates. -/
inductive Sweep {m : ℕ} : {n t : ℕ} → Stage m n → Stage m t → ℝ → ℝ → ℝ → Prop
  | nil {n : ℕ} (x : Stage m n) : Sweep x x 0 0 0
  | step {n t : ℕ} {x : Stage m (n+1)} {y : Stage m t} {r k f : ℝ} (i : Fin (n+1))
     (h : Sweep (x.erase i) y r k f) :
       Sweep x y (x.residual i + r) (x.K i + k) (x.full i + f)

namespace Sweep
variable {x : Stage m n} {y : Stage m t} {r k f : ℝ}

theorem telescope (h : Sweep x y r k f) : r ≤ x.trace - y.trace ∧
    k ≤ x.block - y.block ∧ f ≤ J x.total - J y.total ∧ k ≤ f ∧ k ≤ r := by
  induction h with
  | nil => simp
  | @step n t x y r k f i h ih =>
    obtain ⟨hr,hk,hf,he,he'⟩ := ih
    refine ⟨?_,?_,?_,add_le_add (x.K_le_full i) he,add_le_add (x.K_le_residual i) he'⟩
    · linarith only [hr,x.residual_le i]
    · linarith only [hk,x.K_le i]
    · linarith only [hf,x.full_le i]

theorem first (h : Sweep x y r k f) : r ≤ ∑ j, normSq (x.rows j) := by
  have he : x.trace ≤ ∑ j, normSq (x.rows j) :=
    sum_le_sum (s := univ) fun j _ => energy_le x.psd (x.rows j)
  exact h.telescope.1.trans ((sub_le_self _ y.trace_nn).trans he)

theorem logarithmic (h : Sweep x y r k f) : k ≤ ∑ j, Real.log (1+normSq (x.rows j)) :=
  h.telescope.2.1.trans ((sub_le_self _ y.block_nn).trans (insert_rows x.psd x.rows))

theorem normalized (h : Sweep x y r k f) {κ : ℝ} (hκ : 0 < κ) :
    k/κ ≤ ∑ j, Real.log (1+normSq (x.rows j))/κ := by
  simp only [div_eq_mul_inv,← sum_mul]
  exact mul_le_mul_of_nonneg_right h.logarithmic (inv_nonneg.mpr hκ.le)

end Sweep
end Slicing.Manuscript.MatrixDrop
end
end

@[expose] public section

/-! # Positive factors for the two chains in §7
The first insertion uses the identity S - T = T (AᵀA) S. This gives
a square factor on the right without a polar decomposition. -/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop
open Matrix Finset
open scoped MatrixOrder
variable {m n t : ℕ} {B A : Mat n}

/-- Positive square root with real matrix entries. -/
def root (B : Mat n) : Mat n := CFC.sqrt B

theorem root_psd (B : Mat n) : (root B).PosSemidef :=
  (CFC.sqrt_nonneg B).posSemidef

theorem real_symm (hb : B.PosSemidef) : Bᵀ = B := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hb.isHermitian.eq

@[simp] theorem root_transpose (B : Mat n) : (root B)ᵀ = root B :=
  real_symm (root_psd B)

theorem root_sq (hb : B.PosSemidef) : root B * root B = B :=
  CFC.sqrt_mul_sqrt_self B hb.nonneg

theorem root_unit (hb : B.PosDef) : IsUnit (root B).det := by
  have h : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hb.isUnit
  have h' := h.ne_zero
  rw [← root_sq hb.posSemidef,Matrix.det_mul] at h'
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul h')

theorem root_quad (hb : B.PosSemidef) (x : Fin n → ℝ) :
    normSq (root B *ᵥ x) = x ⬝ᵥ B *ᵥ x := by
  rw [normSq,← dotProduct_transpose_mulVec,root_transpose,mulVec_mulVec,root_sq hb]

theorem R_psd (hb : B.PosSemidef) : (R B).PosSemidef := (positive hb).inv.posSemidef

theorem R_left (hb : B.PosSemidef) : (1+B) * R B = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (positive hb).det_pos.ne')

theorem R_right (hb : B.PosSemidef) : R B * (1+B) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (positive hb).det_pos.ne')

theorem R_diff (hb : B.PosSemidef) (ha : A.PosSemidef) :
    (R B - R (B+A)).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    ((R_psd hb).isHermitian.sub (R_psd (hb.add ha)).isHermitian)
  intro x
  rw [star_trivial,sub_mulVec,dotProduct_sub]
  exact sub_nonneg.mpr (anti hb ha x)

theorem R_resolvent (hb : B.PosSemidef) (ha : A.PosSemidef) :
    R (B+A) * A * R B = R B - R (B+A) := by
  have h : A = 1+(B+A) - (1+B) := by abel
  calc
    _ = R (B+A) * (1+(B+A) - (1+B)) * R B := by rw [← h]
    _ = _ := by rw [mul_sub, sub_mul, R_right (hb.add ha), mul_assoc, R_left hb,
      one_mul,mul_one]

theorem root_sandwich (hb : B.PosSemidef) :
    root (R B) * (1+B) * root (R B) = 1 := by
  have hu : IsUnit (root (R B)).det := root_unit (positive hb).inv
  have he : root (R B) * (1+B) = (root (R B))⁻¹ := by
    calc
      _ = (root (R B))⁻¹ * (root (R B) * root (R B)) * (1+B) := by
        rw [← mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul]
      _ = _ := by rw [root_sq (R_psd hb),mul_assoc,R_right hb,mul_one]
  rw [he,Matrix.nonsing_inv_mul _ hu]

/-- A contraction expressed in the dual form used for multiplying rows. -/
def DualContraction (U : Mat n) := (1-U*Uᵀ).PosSemidef

theorem DualContraction.bound {U : Mat n} (h : DualContraction U) (x : Fin n → ℝ) :
    normSq (Uᵀ *ᵥ x) ≤ normSq x := by
  have hs := psd_eval h x
  rw [sub_mulVec,one_mulVec,dotProduct_sub,← mulVec_mulVec,← transpose_transpose U,
    dotProduct_transpose_mulVec,transpose_transpose] at hs
  exact sub_nonneg.mp hs

namespace Stage
variable (u : Stage m n)

def difference := R u.base - R u.total

theorem diff_psd : u.difference.PosSemidef := R_diff u.psd (gram_psd u.rows)

theorem K_eq_column (i : Fin n) :
    normSq (root u.difference *ᵥ Pi.single i 1) = u.K i := by
  rw [root_quad u.diff_psd]
  simp [difference,K,single_dotProduct,mulVec_single]

/-- The first stage uses the new inverse. Later stages use the old inverse. -/
def leftFactor (first : Bool) := root (if first then R u.total else R u.base)

def middleFactor (first : Bool) :=
  if first then root (R u.total) * root (gram u.rows)
  else (root (R u.base))⁻¹ * root u.difference

def rightFactor (first : Bool) :=
  if first then root (gram u.rows) * R u.base else root u.difference

theorem factorization (first : Bool) :
    u.leftFactor first * u.middleFactor first * u.rightFactor first = u.difference := by
  cases first
  · simp only [leftFactor,middleFactor,rightFactor,Bool.false_eq_true,ite_false]
    rw [← mul_assoc,Matrix.mul_nonsing_inv (root (R u.base)) (root_unit (positive u.psd).inv),one_mul,
      root_sq u.diff_psd]
  · simp only [leftFactor,middleFactor,rightFactor,ite_true]
    rw [← mul_assoc,← mul_assoc,root_sq (R_psd u.pd), mul_assoc (R u.total),
      root_sq (gram_psd _)]
    exact R_resolvent u.psd (gram_psd u.rows)

theorem contraction (first : Bool) : DualContraction (u.middleFactor first) := by
  cases first
  · let V := (root (R u.base))⁻¹
    have h : V * R u.base * Vᵀ = 1 := by
      have hu : IsUnit (root (R u.base)).det := root_unit (positive u.psd).inv
      calc
        _ = V * (root (R u.base) * root (R u.base)) * Vᵀ := by rw [root_sq (R_psd u.psd)]
        _ = _ := by
          unfold V
          rw [transpose_nonsing_inv,root_transpose,← mul_assoc,Matrix.nonsing_inv_mul _ hu,
            one_mul, Matrix.mul_nonsing_inv _ hu]
    have h' := (R_psd u.pd).mul_mul_conjTranspose_same V
    rw [conjTranspose_eq_transpose_of_trivial] at h'
    have he : V * u.difference * Vᵀ = 1 - V * R u.total * Vᵀ := by
      rw [difference,mul_sub,sub_mul,h]
    change (1- (V * root u.difference) * (V * root u.difference)ᵀ).PosSemidef
    rw [transpose_mul,root_transpose,← mul_assoc,mul_assoc V,root_sq u.diff_psd,
      he,sub_sub_cancel]
    exact h'
  · have h := (positive u.psd).posSemidef.mul_mul_conjTranspose_same (root (R u.total))
    rw [conjTranspose_eq_transpose_of_trivial,root_transpose] at h
    have he : 1 = root (R u.total) * (1+u.base) * root (R u.total) +
        root (R u.total) * gram u.rows * root (R u.total) := by
      rw [← add_mul,← mul_add,add_assoc]
      exact (root_sandwich u.pd).symm
    change (1- (root (R u.total) * root (gram u.rows)) *
      (root (R u.total) * root (gram u.rows))ᵀ).PosSemidef
    rw [transpose_mul,root_transpose,root_transpose,← mul_assoc,
      mul_assoc (root (R u.total)) (root (gram u.rows)),root_sq (gram_psd _), he,add_sub_cancel_right]
    exact h

theorem column (first : Bool) (i : Fin n) :
    normSq (u.rightFactor first *ᵥ Pi.single i 1) =
      if first then u.residual i else u.K i := by
  cases first
  · exact u.K_eq_column i
  · let x : Fin n → ℝ := Pi.single i 1
    let z := R u.base *ᵥ x
    have h (j) : u.rows j ⬝ᵥ z = (R u.base *ᵥ u.rows j) i := by
      have hh := (R_psd u.psd).isHermitian.star_dotProduct_mulVec_comm (u.rows j) x
      simpa only [star_trivial,x,single_dotProduct,one_mul,z] using hh
    change normSq ((root (gram u.rows) * R u.base) *ᵥ x) = u.residual i
    rw [← mulVec_mulVec,root_quad (gram_psd _),gram,← mulVec_mulVec,dotProduct_transpose_mulVec]
    unfold residual
    rw [dotProduct]
    refine sum_congr rfl fun j _ => ?_
    change (u.rows j ⬝ᵥ z) * (u.rows j ⬝ᵥ z) = _
    rw [h,sq]

theorem column_le (first : Bool) (i : Fin n) :
    u.K i ≤ normSq (u.rightFactor first *ᵥ Pi.single i 1) := by
  rw [column]
  split
  · exact u.K_le_residual i
  · exact le_rfl

theorem inserted_gram (u : Stage m n) (x : Fin n → ℝ) :
    normSq (u.rows *ᵥ (root (R u.total) *ᵥ x)) ≤ normSq x := by
  let z := root (R u.total) *ᵥ x
  have he : z ⬝ᵥ (1 + u.total) *ᵥ z = normSq x := by
    unfold z
    rw [dotProduct_comm,← dotProduct_transpose_mulVec,root_transpose,mulVec_mulVec,mulVec_mulVec,
      root_sandwich u.pd,one_mulVec]
    rfl
  have h := psd_eval (positive u.psd).posSemidef z
  rw [total,← add_assoc,add_mulVec,dotProduct_add,gram,← mulVec_mulVec,
    dotProduct_transpose_mulVec] at he
  exact (le_add_of_nonneg_left h).trans_eq he


/-- The difference from K in (45) is a positive square at the first
stage. At every subsequent stage the bound is an equality. -/
theorem projected_remainder (first : Bool) :
    let W := u.leftFactor first * u.middleFactor first
    u.difference - W * Wᵀ =
      if first then u.difference * (1+u.base) * u.difference else 0 := by
  intro W
  cases first
  · have h : W = root u.difference := by
      unfold W leftFactor middleFactor
      simp only [Bool.false_eq_true,ite_false]
      rw [← mul_assoc,Matrix.mul_nonsing_inv (root (R u.base))
        (root_unit (positive u.psd).inv),one_mul]
    rw [h,root_transpose,root_sq u.diff_psd,sub_self]
    rfl
  · have h : W = R u.total * root (gram u.rows) := by
      unfold W leftFactor middleFactor
      simp only [ite_true]
      rw [← mul_assoc,root_sq (R_psd u.pd)]
    have h₁ : R u.total * gram u.rows * R u.total =
        R u.total - R u.total * (1+u.base) * R u.total := by
      have he : gram u.rows = 1+u.total - (1+u.base) := by unfold total; abel
      rw [he,mul_sub,sub_mul,R_right u.pd,one_mul]
    rw [h,transpose_mul,root_transpose,real_symm (R_psd u.pd),← mul_assoc,
      mul_assoc (R u.total) _ (root (gram u.rows)),root_sq (gram_psd _),h₁,ite_eq_left rfl,
      difference,sub_mul,R_right u.psd,sub_mul,one_mul,mul_sub,mul_assoc _ _ (R u.base),
      R_left u.psd,mul_one]

theorem projected_bound (first : Bool) (x : Fin n → ℝ) :
    normSq ((u.leftFactor first * u.middleFactor first)ᵀ *ᵥ x) ≤
      x ⬝ᵥ u.difference *ᵥ x := by
  let W := u.leftFactor first * u.middleFactor first
  have he : (u.difference - W * Wᵀ).PosSemidef := by
    rw [show u.difference - W*Wᵀ = _ from u.projected_remainder first]
    split
    · have h := (positive u.psd).posSemidef.mul_mul_conjTranspose_same u.difference
      rwa [conjTranspose_eq_transpose_of_trivial,real_symm u.diff_psd] at h
    · exact PosSemidef.zero
  have h := psd_eval he x
  rw [sub_mulVec,dotProduct_sub,← mulVec_mulVec,← transpose_transpose W,
    dotProduct_transpose_mulVec,transpose_transpose] at h
  exact sub_nonneg.mp h

theorem map_contraction (first : Bool) (z : Fin n → ℝ) :
    normSq ((u.leftFactor first * u.middleFactor first) *ᵥ z) ≤ normSq z := by
  let W := u.leftFactor first * u.middleFactor first
  let v := W *ᵥ z
  have h := u.projected_bound first v
  rw [difference,sub_mulVec,dotProduct_sub] at h
  have h₁ : normSq (Wᵀ *ᵥ v) ≤ normSq v :=
    h.trans ((sub_le_self (energy u.base v) (energy_nn u.pd v)).trans (energy_le u.psd v))
  have h₂ := normSq_nn (Wᵀ *ᵥ v - z)
  rw [normSq,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm _ z,
    dotProduct_transpose_mulVec W z v] at h₂
  change normSq v ≤ _
  change 0 ≤ normSq (Wᵀ *ᵥ v) - normSq v - (normSq v - normSq z) at h₂
  linarith only [h₁,h₂]

end Stage
end Slicing.Manuscript.MatrixDrop
end
end

@[expose] public section

/-! # Frozen Gram estimate in §7, equation (37)

A resolvent difference replaces summation over eigenvalues. For h ≤ 2s,
the test v = (I + h D Dᵀ)⁻¹ y controls the inverse at s by completing
squares. The difference between the energies at h/2 and h then pays
for an entire block. The estimate already includes coordinate restrictions.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop
open Matrix Finset
variable {m n t : ℕ} {B A : Mat t} {s h : ℝ}

theorem gram_apply (D : Rows m n) (x : Fin n → ℝ) :
    x ⬝ᵥ gram D *ᵥ x = normSq (D *ᵥ x) := by
  rw [gram,← mulVec_mulVec,dotProduct_transpose_mulVec]
  rfl

theorem normSq_smul (x : Fin n → ℝ) (s : ℝ) :
    normSq (s • x) = s^2 * normSq x := by
  rw [normSq,normSq,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

theorem normSq_cross (x y : Fin n → ℝ) :
    2 * (x ⬝ᵥ y) ≤ normSq x + normSq y := by
  have h := normSq_nn (x-y)
  rw [normSq,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y x] at h
  unfold normSq
  linarith only [h]

def rowResolvent (D : Rows m n) (h : ℝ) := h • gram Dᵀ

def rowEnergy (D : Rows m n) (h : ℝ) (y : Fin m → ℝ) := energy (rowResolvent D h) y

theorem rowPos (D : Rows m n) (hh : 0 ≤ h) : (rowResolvent D h).PosSemidef :=
  (gram_psd _).smul hh

theorem rowEnergy_anti (D : Rows m n) {h h' : ℝ} (hh : 0 ≤ h) (h'le : h ≤ h')
    (y : Fin m → ℝ) : rowEnergy D h' y ≤ rowEnergy D h y := by
  have ha := anti (rowPos D hh) (rowPos D (sub_nonneg.mpr h'le)) y
  rw [rowResolvent,rowResolvent,← add_smul,add_sub_cancel] at ha
  exact ha

theorem rowEnergy_difference (D : Rows m n) (hh : 0 ≤ h) (y : Fin m → ℝ) :
    let v := R (rowResolvent D h) *ᵥ y
    h/2 * normSq (Dᵀ *ᵥ v) ≤ rowEnergy D (h/2) y - rowEnergy D h y := by
  intro v
  have hh' := rowPos D (show 0 ≤ h/2 by positivity)
  have hq := (remainder hh' y v).trans_ge
    (psd_eval (positive hh').posSemidef (R (rowResolvent D (h/2)) *ᵥ y - v))
  have expand (r : ℝ) :
      v ⬝ᵥ (1+rowResolvent D r) *ᵥ v = normSq v + r * normSq (Dᵀ *ᵥ v) := by
    rw [add_mulVec,one_mulVec,dotProduct_add,rowResolvent,smul_mulVec,dotProduct_smul,
      smul_eq_mul,gram_apply]
    rfl
  have he := expand h
  have hs : (1+rowResolvent D h) *ᵥ v = y := solve (rowPos D hh) y
  rw [hs,dotProduct_comm] at he
  rw [expand] at hq
  change _ ≤ energy _ y - y ⬝ᵥ v
  linarith only [he,hq]

/-- Splitting y into v and h D Dᵀ v. -/
theorem row_pair (D : Rows m n) (hh : 0 ≤ h) (y : Fin m → ℝ) (z : Fin n → ℝ) :
    let v := R (rowResolvent D h) *ᵥ y
    Dᵀ *ᵥ y ⬝ᵥ z = Dᵀ *ᵥ v ⬝ᵥ z + Dᵀ *ᵥ v ⬝ᵥ (h • (gram D *ᵥ z)) := by
  intro v
  have hs : (1+rowResolvent D h) *ᵥ v = y := solve (rowPos D hh) y
  rw [add_mulVec,one_mulVec,rowResolvent,smul_mulVec,gram,transpose_transpose,← mulVec_mulVec] at hs
  calc
    _ = Dᵀ *ᵥ (v + h • (D *ᵥ Dᵀ *ᵥ v)) ⬝ᵥ z := by rw [hs]
    _ = _ := by
      rw [mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_smul,
        gram,← mulVec_mulVec,dotProduct_comm (Dᵀ *ᵥ (D *ᵥ Dᵀ *ᵥ v)),
        dotProduct_transpose_mulVec,dotProduct_transpose_mulVec,dotProduct_comm (D *ᵥ z)]

theorem normSq_cross_scaled (x y : Fin n → ℝ) (hh : 0 ≤ h) (hs : h ≤ 2*s) :
    2 * (x ⬝ᵥ (h • y)) ≤ 4 * normSq x + s^2 * normSq y := by
  have h₁ := normSq_cross ((2:ℝ) • x) ((h/2) • y)
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,normSq_smul,normSq_smul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ h/2 by positivity) (show h/2 ≤ s by linarith only [hs]) 2)
    (normSq_nn y)
  rw [dotProduct_smul,smul_eq_mul]
  linarith only [h₁,h₂]

/-- A coordinate inclusion from any smaller face is permitted. -/
theorem frozen_energy (D : Rows m n) (E : Rows n t)
    (hE : ∀ z, normSq (E *ᵥ z) ≤ normSq z)
    (hh : 0 ≤ h) (hs : h ≤ 2*s)
    (hb : B.PosSemidef) (hB : (B - s^2 • gram (gram D * E)).PosSemidef) (y : Fin m → ℝ) :
    let v := R (rowResolvent D h) *ᵥ y
    energy B ((D * E)ᵀ *ᵥ y) ≤ 5 * normSq (Dᵀ *ᵥ v) := by
  intro v
  let x := (D * E)ᵀ *ᵥ y
  let z := R B *ᵥ x
  have he : x ⬝ᵥ z = normSq z + z ⬝ᵥ B *ᵥ z := by
    have hz : (1+B) *ᵥ z = x := solve hb x
    rw [add_mulVec,one_mulVec] at hz
    rw [← hz,dotProduct_comm,dotProduct_add]
    rfl
  have hb' := psd_eval hB z
  rw [sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul,
    gram_apply,← mulVec_mulVec] at hb'
  have ep : x ⬝ᵥ z =
      Dᵀ *ᵥ v ⬝ᵥ E *ᵥ z + Dᵀ *ᵥ v ⬝ᵥ (h • (gram D *ᵥ E *ᵥ z)) := by
    unfold x
    rw [transpose_mul,← mulVec_mulVec,dotProduct_comm,dotProduct_transpose_mulVec]
    exact row_pair D hh y _
  have t₁ := normSq_cross (Dᵀ *ᵥ v) (E *ᵥ z)
  have t₂ := normSq_cross_scaled (Dᵀ *ᵥ v) (gram D *ᵥ E *ᵥ z) hh hs
  change x ⬝ᵥ z ≤ _
  linarith only [he,hb',ep,t₁,t₂,hE z]

/-- Squared norm of a single block of the transposed operator in (37). -/
theorem frozen_block (D : Rows m n) (E : Rows n t)
    (hE : ∀ z, normSq (E *ᵥ z) ≤ normSq z)
    (hh : 0 ≤ h) (hs : h ≤ 2*s)
    (hb : B.PosSemidef) (hB : (B - s^2 • gram (gram D * E)).PosSemidef)
    (ha : A.PosSemidef) (y : Fin m → ℝ) :
    h * normSq (root (R B - R (B+A)) *ᵥ ((D * E)ᵀ *ᵥ y)) ≤
      10 * (rowEnergy D (h/2) y - rowEnergy D h y) := by
  rw [root_quad (R_diff hb ha),sub_mulVec,dotProduct_sub]
  have h₀ := sub_le_self (energy B ((D * E)ᵀ *ᵥ y)) (energy_nn (hb.add ha) ((D * E)ᵀ *ᵥ y))
  have h₁ := mul_le_mul_of_nonneg_left
    (h₀.trans (frozen_energy D E hE hh hs hb hB y)) hh
  refine h₁.trans ?_
  linarith only [rowEnergy_difference D hh y]

end Slicing.Manuscript.MatrixDrop
end
end

@[expose] public section

/-! # The frozen correction matrix, equation (37)
The dyadic progression can repeat its height at the junction of the
heavy and nonheavy runs. Two interlaced telescoping sums suffice.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop
open Matrix Finset
variable {m n t : ℕ}

theorem rowEnergy_sum (D : Rows m n) (h : ℕ → ℝ) (N : ℕ)
    (hh : ∀ j < N, 0 ≤ h j)
    (hd : ∀ j, j+2 < N → 2 * h j ≤ h (j+2)) (y : Fin m → ℝ) :
    (∑ j ∈ range N, (rowEnergy D (h j/2) y - rowEnergy D (h j) y)) ≤
      2 * normSq y := by
  let f j := if j < 2 then normSq y else rowEnergy D (h (j-2)) y
  have hle (j) (hj : j ∈ range N) : rowEnergy D (h j/2) y ≤ f j := by
    have hj' := mem_range.mp hj
    have h₀ := hh j hj'
    unfold f
    split
    · exact energy_le (rowPos D (by positivity : 0 ≤ h j/2)) y
    · have h₁ := hd (j-2) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h₁
      exact rowEnergy_anti D (hh _ (by omega)) (by linarith only [h₁]) y
  have pos (j) (hj : j ≤ N+1) : 0 ≤ f j := by
    unfold f
    split
    · exact normSq_nn y
    · exact energy_nn (rowPos D (hh _ (by omega))) _
  calc
    _ ≤ ∑ j ∈ range N, ((f j + f (j+1)) - (f (j+1) + f (j+1+1))) := by
      refine sum_le_sum fun j hj => ?_
      have he : f (j+1+1) = rowEnergy D (h j) y := by simp [f]
      linarith only [hle j hj,he]
    _ = f 0 + f 1 - (f N + f (N+1)) :=
      sum_range_sub' (fun j => f j + f (j+1)) N
    _ ≤ _ := by
      have e₀ : f 0 = normSq y := rfl
      have e₁ : f 1 = normSq y := rfl
      linarith only [e₀,e₁,pos N (by omega),pos (N+1) le_rfl]

/-- Factors for all correction blocks except the initial block.
Each base includes the frozen Gram feature at the preceding height. -/
def correctionBlock (D : Rows m n) (E : Rows n t) (B A : Mat t) (h : ℝ) :=
  Real.sqrt h • ((D * E) * root (R B - R (B + A)))

theorem block_transpose (D : Rows m n) (E : Rows n t) (B A : Mat t) {h : ℝ}
    (hh : 0 ≤ h) (y : Fin m → ℝ) :
    normSq ((correctionBlock D E B A h)ᵀ *ᵥ y) =
      h * normSq (root (R B - R (B+A)) *ᵥ ((D * E)ᵀ *ᵥ y)) := by
  rw [correctionBlock,transpose_smul,transpose_mul,root_transpose,smul_mulVec,
    ← mulVec_mulVec,normSq_smul,Real.sq_sqrt hh]

theorem eq37_dual (D : Rows m n) (E : Rows n t)
    (hE : ∀ z, normSq (E *ᵥ z) ≤ normSq z)
    (B A : ℕ → Mat t) (h s : ℕ → ℝ) (N : ℕ)
    (hh : ∀ j < N, 0 ≤ h j) (hs : ∀ j < N, h j ≤ 2 * s j)
    (hd : ∀ j, j+2 < N → 2 * h j ≤ h (j+2))
    (hB : ∀ j < N, (B j - (s j)^2 • gram (gram D * E)).PosSemidef)
    (hA : ∀ j < N, (A j).PosSemidef) (y : Fin m → ℝ) :
    (∑ j ∈ range N, normSq ((correctionBlock D E (B j) (A j) (h j))ᵀ *ᵥ y)) ≤
      20 * normSq y := by
  calc
    _ ≤ ∑ j ∈ range N, 10 * (rowEnergy D (h j/2) y - rowEnergy D (h j) y) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      have hb := (hB j hj').add ((gram_psd (gram D * E)).smul (sq_nonneg (s j)))
      rw [sub_add_cancel] at hb
      rw [block_transpose D E _ _ (hh j hj')]
      exact frozen_block D E hE (hh j hj') (hs j hj') hb (hB j hj') (hA j hj') y
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [rowEnergy_sum D h N hh hd y]

theorem blocks_of_dual (X : ℕ → Rows m t) (N : ℕ)
    (hd : ∀ y, (∑ j ∈ range N, normSq ((X j)ᵀ *ᵥ y)) ≤ 20 * normSq y)
    (x : ℕ → Fin t → ℝ) :
    normSq (∑ j ∈ range N, X j *ᵥ x j) ≤ 20 * ∑ j ∈ range N, normSq (x j) := by
  let v := ∑ j ∈ range N, X j *ᵥ x j
  have h (j : ℕ) : 40 * ((X j *ᵥ x j) ⬝ᵥ v) ≤
      normSq ((X j)ᵀ *ᵥ v) + 400 * normSq (x j) := by
    have hj := normSq_cross ((20:ℝ) • x j) ((X j)ᵀ *ᵥ v)
    rw [normSq_smul,smul_dotProduct,smul_eq_mul,dotProduct_transpose_mulVec,
      dotProduct_comm v] at hj
    linarith only [hj]
  have total := sum_le_sum (s := range N) fun j _ => h j
  rw [← mul_sum,← sum_dotProduct,sum_add_distrib,← mul_sum] at total
  change 40 * normSq v ≤ _ at total
  change normSq v ≤ _
  linarith only [total,hd v]

/-- The operator bound (37) with squared constant 20. -/
theorem eq37 (D : Rows m n) (E : Rows n t)
    (hE : ∀ z, normSq (E *ᵥ z) ≤ normSq z)
    (B A : ℕ → Mat t) (h s : ℕ → ℝ) (N : ℕ)
    (hh : ∀ j < N, 0 ≤ h j) (hs : ∀ j < N, h j ≤ 2 * s j)
    (hd : ∀ j, j+2 < N → 2 * h j ≤ h (j+2))
    (hB : ∀ j < N, (B j - (s j)^2 • gram (gram D * E)).PosSemidef)
    (hA : ∀ j < N, (A j).PosSemidef) (x : ℕ → Fin t → ℝ) :
    normSq (∑ j ∈ range N, correctionBlock D E (B j) (A j) (h j) *ᵥ x j) ≤
      20 * ∑ j ∈ range N, normSq (x j) :=
  blocks_of_dual _ _ (eq37_dual D E hE B A h s N hh hs hd hB hA) x

/-- Coordinate inclusion retained after any number of deletions. -/
def inclusion (f : Fin t ↪ Fin n) : Rows n t :=
  Matrix.of (fun i j => if i = f j then 1 else 0)

theorem inclusion_isometry (f : Fin t ↪ Fin n) (x : Fin t → ℝ) :
    normSq (inclusion f *ᵥ x) = normSq x := by
  have he : gram (inclusion f) = 1 := by
    ext i j
    simp [gram,inclusion,Matrix.mul_apply,one_apply,f.injective.eq_iff,eq_comm]
  rw [← gram_apply,he,one_mulVec]
  rfl

def frozenBase (D : Rows m n) (E : Rows n t) (C : Mat t) (s : ℝ) :=
  C + s^2 • gram (gram D * E)

/-- Equation (37) for the literal successive differences of the inverses.
The unnamed extra features C include the cumulative priced rows. -/
theorem eq37_frozen (D : Rows m n) (f : Fin t ↪ Fin n)
    (C : ℕ → Mat t) (h : ℕ → ℝ) (N : ℕ)
    (hc : ∀ j ≤ N, (C j).PosSemidef)
    (hinc : ∀ j < N, (C (j+1) - C j).PosSemidef)
    (hn : ∀ j ≤ N, 0 ≤ h j)
    (hs : ∀ j < N, h j ≤ h (j+1) ∧ h (j+1) ≤ 2 * h j)
    (hd : ∀ j, j+2 < N → 2 * h (j+1) ≤ h (j+3)) (x : ℕ → Fin t → ℝ) :
    let B j := frozenBase D (inclusion f) (C j) (h j)
    normSq (∑ j ∈ range N, Real.sqrt (h (j+1)) •
      (((D * inclusion f) * root (R (B j) - R (B (j+1)))) *ᵥ x j)) ≤
      20 * ∑ j ∈ range N, normSq (x j) := by
  intro B
  let A j := B (j+1) - B j
  have hb j (hj : j < N) :
      (B j - (h j)^2 • gram (gram D * inclusion f)).PosSemidef := by
    unfold B frozenBase
    rw [add_sub_cancel_right]
    exact hc j hj.le
  have ha j (hj : j < N) : (A j).PosSemidef := by
    have he := (hinc j hj).add ((gram_psd (gram D * inclusion f)).smul
      (sub_nonneg.mpr (pow_le_pow_left₀ (hn j hj.le) (hs j hj).1 2)))
    unfold A B frozenBase
    rw [sub_smul] at he
    rwa [add_sub_add_comm]
  have h := eq37 D (inclusion f) (fun z => (inclusion_isometry f z).le) B A
    (fun j => h (j+1)) h N (fun j hj => hn _ hj) (fun j hj => (hs j hj).2) hd hb ha x
  simpa only [correctionBlock,A,add_sub_cancel,smul_mulVec] using h

end Slicing.Manuscript.MatrixDrop
end
end

@[expose] public section

/-! # §9.1, page 23. The map on a correction block

We pad each block after the first by zero coordinates. Projecting onto
the image of the column matrix gives the zero extension on its orthogonal
complement. On the initial block the second group of coordinates records
exactly the image under the scaled row matrix. -/
noncomputable section
namespace Slicing.Paper.Correction
open Matrix Finset Slicing.Manuscript.MatrixDrop Lift
open scoped RealInnerProductSpace
variable {m n k : ℕ}

def space (B : Rows m n) : Submodule ℝ (X m) := LinearMap.range (toEuclideanLin B)

def project (B : Rows m n) : Mat m :=
  toEuclideanLin.symm (space B).starProjection.toLinearMap

theorem project_apply (B : Rows m n) (x : Fin m → ℝ) :
    WithLp.toLp 2 (project B *ᵥ x) = (space B).starProjection (WithLp.toLp 2 x) := by
  change toEuclideanLin (project B) (WithLp.toLp 2 x) = _
  rw [project,LinearEquiv.apply_symm_apply]
  rfl

theorem project_fix (B : Rows m n) (x : Fin n → ℝ) :
    project B *ᵥ (B *ᵥ x) = B *ᵥ x := by
  have hx : WithLp.toLp 2 (B *ᵥ x) ∈ space B := ⟨WithLp.toLp 2 x,rfl⟩
  exact congrArg WithLp.ofLp ((project_apply B _).trans
    (Submodule.starProjection_eq_self_iff.mpr hx))

theorem project_range (B : Rows m n) (x : Fin m → ℝ) :
    ∃ y, project B *ᵥ x = B *ᵥ y := by
  obtain ⟨y,hy⟩ := (space B).starProjection_apply_mem (WithLp.toLp 2 x)
  exact ⟨y.ofLp, congrArg WithLp.ofLp ((project_apply B x).trans hy.symm)⟩

theorem project_orth (B : Rows m n) (x : Fin m → ℝ)
    (hx : WithLp.toLp 2 x ∈ (space B)ᗮ) : project B *ᵥ x = 0 := by
  have he := project_apply B x
  rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hx,
    Submodule.coe_zero] at he
  exact congrArg WithLp.ofLp he

theorem project_le (B : Rows m n) (x : Fin m → ℝ) :
    normSq (project B *ᵥ x) ≤ normSq x := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    ((space B).norm_starProjection_apply_le (WithLp.toLp 2 x)) 2
  rw [← project_apply] at h
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  simp only [Real.norm_eq_abs,sq_abs] at h
  simpa only [
    WithLp.ofLp_toLp,normSq,dotProduct,sq] using h

variable (D : Rows k n) (P : Mat n) (h : ℝ) (first : Bool)

def b : Rows (n+k) n :=
  of fun i j => Fin.append (fun a => ((Real.sqrt h)⁻¹ • root P) a j)
    (fun a => (if first then D*P else (0 : Rows k n)) a j) i

def C : Rows n (n+k) :=
  of fun i j => project (b D P h first) (Fin.castAdd k i) j

def U : Rows n (n+k) := Real.sqrt h • (root P * C D P h first)

def front (x : Fin (n+k) → ℝ) (i : Fin n) := x (Fin.castAdd k i)
def back (x : Fin (n+k) → ℝ) (i : Fin k) := x (Fin.natAdd n i)

theorem split_sq (x : Fin (n+k) → ℝ) :
    normSq x = normSq (front x) + normSq (back x) := by
  exact Fin.sum_univ_add (fun i => x i * x i)

theorem front_b (x : Fin n → ℝ) :
    front (b D P h first *ᵥ x) = (Real.sqrt h)⁻¹ • (root P *ᵥ x) := by
  rw [← smul_mulVec]
  funext i
  simp only [front,mulVec,b,of_apply,Fin.append_left]

theorem back_b (x : Fin n → ℝ) :
    back (b D P h first *ᵥ x) = if first then D *ᵥ (P *ᵥ x) else 0 := by
  rw [mulVec_mulVec]
  cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · funext i
    simp [back,mulVec,b,Fin.append_right]
  · funext i
    simp [back,mulVec,b]

theorem C_apply (x : Fin (n+k) → ℝ) :
    C D P h first *ᵥ x = front (project (b D P h first) *ᵥ x) := rfl

theorem C_le (x : Fin (n+k) → ℝ) :
    normSq (C D P h first *ᵥ x) ≤ normSq x := by
  have hp := project_le (b D P h first) x
  rw [split_sq] at hp
  exact (le_add_of_nonneg_right (normSq_nn _)).trans hp

theorem U_apply (x : Fin (n+k) → ℝ) :
    U D P h first *ᵥ x = Real.sqrt h • (root P *ᵥ (C D P h first *ᵥ x)) := by
  rw [U,smul_mulVec,mulVec_mulVec]

theorem U_orth (x : Fin (n+k) → ℝ)
    (hx : WithLp.toLp 2 x ∈ (space (b D P h first))ᗮ) : U D P h first *ᵥ x = 0 := by
  rw [U_apply,C_apply,project_orth _ _ hx,show front (0 : Fin (n+k) → ℝ) = 0 by rfl,
    mulVec_zero,smul_zero]

variable {P h}

theorem U_b (hP : P.PosSemidef) (hh : 0 < h) (x : Fin n → ℝ) :
    U D P h first *ᵥ (b D P h first *ᵥ x) = P *ᵥ x := by
  rw [U_apply,C_apply,project_fix,front_b,mulVec_smul,mulVec_mulVec,root_sq hP,
    smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hh).ne',one_smul]

theorem U_mul_b (hP : P.PosSemidef) (hh : 0 < h) : U D P h first * b D P h first = P :=
  mulVec_injective (funext fun x => by rw [← mulVec_mulVec,U_b D first hP hh])

theorem U_b_col (hP : P.PosSemidef) (hh : 0 < h) (i : Fin n) :
    U D P h first *ᵥ (b D P h first).col i = P.col i := by
  simpa [mulVec_single] using U_b D first hP hh (Pi.single i 1)

theorem D_initial (hP : P.PosSemidef) (hh : 0 < h) (x : Fin (n+k) → ℝ) :
    D *ᵥ (U D P h true *ᵥ x) = back (project (b D P h true) *ᵥ x) := by
  obtain ⟨y,hy⟩ := project_range (b D P h true) x
  have he : U D P h true *ᵥ x = U D P h true *ᵥ (b D P h true *ᵥ y) := by
    rw [U_apply,C_apply,hy,U_apply,C_apply,project_fix]
  rw [he,U_b D true hP hh,hy,back_b,ite_eq_left rfl]

theorem D_initial_le (hP : P.PosSemidef) (hh : 0 < h) (x : Fin (n+k) → ℝ) :
    normSq (D *ᵥ (U D P h true *ᵥ x)) ≤ normSq x := by
  have hp := project_le (b D P h true) x
  rw [split_sq] at hp
  rw [D_initial D hP hh]
  exact (le_add_of_nonneg_left (normSq_nn _)).trans hp

end Slicing.Paper.Correction
end
end

@[expose] public section

/-! # §9.1, page 23. Bounds for the maps in (56) and (57)

All operator estimates are stated after squaring. In the last estimate
of (56), B is the sum of Gram matrices in the preceding inverse and A
is the matrix of previously inserted, unscaled rows. -/
noncomputable section
namespace Slicing.Paper.Correction
open Matrix Finset Slicing.Manuscript.MatrixDrop
variable {n k m : ℕ} {h ρ : ℝ} {P B : Mat n} (D : Rows k n) (first : Bool)

theorem transpose_le {X : Rows n m}
    (hx : ∀ x, normSq (X *ᵥ x) ≤ normSq x) (y : Fin n → ℝ) :
    normSq (Xᵀ *ᵥ y) ≤ normSq y := by
  have hv := normSq_cross (X *ᵥ (Xᵀ *ᵥ y)) y
  rw [dotProduct_comm,← dotProduct_transpose_mulVec] at hv
  change 2 * normSq (Xᵀ *ᵥ y) ≤ _ at hv
  linarith only [hv,hx (Xᵀ *ᵥ y)]

theorem U_dual (hP : P.PosSemidef) (hh : 0 ≤ h) (y : Fin n → ℝ) :
    normSq ((U D P h first)ᵀ *ᵥ y) ≤ h * (y ⬝ᵥ (P *ᵥ y)) := by
  rw [U,transpose_smul,transpose_mul,root_transpose,smul_mulVec,← mulVec_mulVec,
    normSq_smul,Real.sq_sqrt hh,← root_quad hP]
  exact mul_le_mul_of_nonneg_left (transpose_le (C_le D P h first) _) hh

theorem eq56_op (hP : P.PosSemidef) (hh : 0 ≤ h) (hI : (1-P).PosSemidef)
    (x : Fin (n+k) → ℝ) :
    normSq (U D P h first *ᵥ x) ≤ h * normSq x := by
  let w := C D P h first *ᵥ x
  have hv := psd_eval hI w
  rw [sub_mulVec,one_mulVec,dotProduct_sub] at hv
  rw [U_apply,normSq_smul,Real.sq_sqrt hh,root_quad hP]
  exact mul_le_mul_of_nonneg_left ((sub_nonneg.mp hv).trans (C_le D P h first x)) hh

theorem eq56_row (hP : P.PosSemidef) (hh : 0 ≤ h) (i : Fin n) (hi : P i i ≤ h) :
    normSq ((U D P h first).row i) ≤ h^2 := by
  have hu := U_dual D first hP hh (Pi.single i 1)
  have he : (Pi.single i (1:ℝ)) ⬝ᵥ (P *ᵥ Pi.single i 1) = P i i := by
    simp [single_dotProduct,mulVec_single]
  rw [he] at hu
  have hv : (U D P h first)ᵀ *ᵥ Pi.single i 1 = (U D P h first).row i := by
    simp [mulVec_single]
  rw [hv] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_left hi hh).trans_eq (sq h).symm)

theorem preceding (A : Rows m n) (hb : B.PosSemidef) (hp : (R B - P).PosSemidef)
    (hr : 0 < ρ) (ha : (ρ • B - gram A).PosSemidef) (y : Fin m → ℝ) :
    (Aᵀ *ᵥ y) ⬝ᵥ (P *ᵥ (Aᵀ *ᵥ y)) ≤ ρ * normSq y := by
  let u := Aᵀ *ᵥ y
  let z := R B *ᵥ u
  have h₁ := psd_eval hp u
  rw [sub_mulVec,dotProduct_sub] at h₁
  have h₂ := psd_eval ha z
  rw [sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul,gram_apply] at h₂
  have h₃ : z ⬝ᵥ u = normSq z + z ⬝ᵥ (B *ᵥ z) := by
    have he : (1+B) *ᵥ z = u := solve hb u
    rw [add_mulVec,one_mulVec] at he
    rw [← he,dotProduct_add]
    rfl
  have h₄ := normSq_cross (ρ • y) (A *ᵥ z)
  rw [normSq_smul,smul_dotProduct,smul_eq_mul,← dotProduct_transpose_mulVec] at h₄
  change 2*(ρ*(z ⬝ᵥ u)) ≤ _ at h₄
  refine (sub_nonneg.mp h₁).trans ?_
  change u ⬝ᵥ z ≤ _
  rw [dotProduct_comm]
  apply le_of_mul_le_mul_left _ hr
  linarith only [h₂,h₄,congrArg (fun t => ρ*t) h₃,mul_nonneg hr.le (normSq_nn z)]

theorem eq56_preceding (A : Rows m n) (hP : P.PosSemidef) (hh : 0 < h)
    (hb : B.PosSemidef) (hp : (R B - P).PosSemidef)
    (hr : 0 < ρ) (ha : (ρ • B - gram A).PosSemidef) (x : Fin (n+k) → ℝ) :
    normSq (A *ᵥ (U D P h first *ᵥ x)) ≤ ρ*h * normSq x := by
  let X := A * U D P h first
  let y := X *ᵥ x
  have hv : normSq (Xᵀ *ᵥ y) ≤ ρ*h*normSq y := by
    rw [show X = _ from (rfl : X = A * U D P h first),transpose_mul,← mulVec_mulVec]
    exact (U_dual D first hP hh.le _).trans
      ((mul_le_mul_of_nonneg_left (preceding A hb hp hr ha y) hh.le).trans_eq (by ring))
  have hs := normSq_cross ((ρ*h) • x) (Xᵀ *ᵥ y)
  rw [normSq_smul,smul_dotProduct,smul_eq_mul,dotProduct_transpose_mulVec] at hs
  change 2*(ρ*h*normSq y) ≤ _ at hs
  rw [mulVec_mulVec]
  change normSq y ≤ _
  apply le_of_mul_le_mul_left _ (mul_pos hr hh)
  linarith only [hs,hv]

theorem eq56_D (hP : P.PosSemidef) (hh : 0 < h)
    (hd : ∀ y, h * ((Dᵀ *ᵥ y) ⬝ᵥ (P *ᵥ (Dᵀ *ᵥ y))) ≤ 20 * normSq y)
    (x : Fin (n+k) → ℝ) :
    normSq (D *ᵥ (U D P h false *ᵥ x)) ≤ 20 * normSq x := by
  let X := D * U D P h false
  let y := X *ᵥ x
  have hv : normSq (Xᵀ *ᵥ y) ≤ 20 * normSq y := by
    unfold X
    rw [transpose_mul,← mulVec_mulVec]
    exact (U_dual D false hP hh.le _).trans (hd y)
  have hs := normSq_cross ((20:ℝ) • x) (Xᵀ *ᵥ y)
  rw [normSq_smul,smul_dotProduct,smul_eq_mul,dotProduct_transpose_mulVec] at hs
  change 2*(20*normSq y) ≤ _ at hs
  rw [mulVec_mulVec]
  change normSq y ≤ _
  linarith only [hs,hv]

variable {ι : Type*} (S : Finset ι) (Q : ι → Mat n) (a : ι → ℝ) (init : ι → Bool)
    (w : ι → Fin (n+k) → ℝ)

theorem eq57 (hQ : ∀ j ∈ S, (Q j).PosSemidef) (ha : ∀ j ∈ S, 0 ≤ a j)
    (hs : (1 - ∑ j ∈ S, Q j).PosSemidef) :
    normSq (∑ j ∈ S, U D (Q j) (a j) (init j) *ᵥ w j) ≤
      ∑ j ∈ S, a j * normSq (w j) := by
  let y := ∑ j ∈ S, U D (Q j) (a j) (init j) *ᵥ w j
  have hp := psd_eval hs y
  rw [sub_mulVec,one_mulVec,dotProduct_sub,Matrix.sum_mulVec,dotProduct_sum y S (fun j => Q j *ᵥ y)] at hp
  have hx (j) (hj : j ∈ S) : 2 * (y ⬝ᵥ (U D (Q j) (a j) (init j) *ᵥ w j)) ≤
      y ⬝ᵥ (Q j *ᵥ y) + a j * normSq (w j) := by
    let z := C D (Q j) (a j) (init j) *ᵥ w j
    have hz := normSq_cross (Real.sqrt (a j) • z) (root (Q j) *ᵥ y)
    rw [normSq_smul,Real.sq_sqrt (ha j hj),root_quad (hQ j hj),smul_dotProduct,
      smul_eq_mul,← root_transpose (Q j),dotProduct_transpose_mulVec] at hz
    rw [U_apply,dotProduct_smul,smul_eq_mul]
    have hc : normSq z ≤ normSq (w j) := C_le _ _ _ _ _
    change 2*(Real.sqrt (a j)*(y ⬝ᵥ root (Q j) *ᵥ z)) ≤ _
    linarith only [hz,mul_le_mul_of_nonneg_left hc (ha j hj)]
  have ht := sum_le_sum hx
  rw [← mul_sum,← dotProduct_sum,sum_add_distrib] at ht
  change 2*(y ⬝ᵥ y) ≤ _ at ht
  change y ⬝ᵥ y ≤ _
  linarith only [ht,hp]

/-- The bound on the transposed direct sum, with the first block separated
from the estimate (37) for the rest. -/
theorem eq57_D_dual (hQ : ∀ j ∈ S, (Q j).PosSemidef) (ha : ∀ j ∈ S, 0 < a j)
    (h₀ : (S.filter (fun j => init j)).card ≤ 1)
    (hd : ∀ y, (∑ j ∈ S.filter (fun j => ¬ init j),
        a j * ((Dᵀ *ᵥ y) ⬝ᵥ (Q j *ᵥ (Dᵀ *ᵥ y)))) ≤ 20 * normSq y)
    (y : Fin k → ℝ) :
    (∑ j ∈ S, normSq ((D * U D (Q j) (a j) (init j))ᵀ *ᵥ y)) ≤ 21 * normSq y := by
  rw [← sum_filter_add_sum_filter_not S (fun j => init j)]
  have h₁ : (∑ _j ∈ S.filter (fun j => init j), normSq y) ≤ normSq y := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (normSq_nn y) (by exact_mod_cast h₀)
  refine le_trans (add_le_add (le_trans ?_ h₁) (le_trans ?_ (hd y))) (by linarith)
  · refine sum_le_sum fun j hj => ?_
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    rw [he]
    apply transpose_le
    intro x
    rw [← mulVec_mulVec]
    exact D_initial_le D (hQ j hj) (ha j hj) x
  · refine sum_le_sum fun j hj => ?_
    have hj' := (mem_filter.mp hj).1
    rw [transpose_mul,← mulVec_mulVec]
    exact U_dual D _ (hQ j hj') (ha j hj').le _

theorem eq57_D (hQ : ∀ j ∈ S, (Q j).PosSemidef) (ha : ∀ j ∈ S, 0 < a j)
    (h₀ : (S.filter (fun j => init j)).card ≤ 1)
    (hd : ∀ y, (∑ j ∈ S.filter (fun j => ¬ init j),
        a j * ((Dᵀ *ᵥ y) ⬝ᵥ (Q j *ᵥ (Dᵀ *ᵥ y)))) ≤ 20 * normSq y) :
    normSq (D *ᵥ ∑ j ∈ S, U D (Q j) (a j) (init j) *ᵥ w j) ≤
      21 * ∑ j ∈ S, normSq (w j) := by
  let X j := D * U D (Q j) (a j) (init j)
  let y := ∑ j ∈ S, X j *ᵥ w j
  have hx (j) (_hj : j ∈ S) : 42 * (y ⬝ᵥ (X j *ᵥ w j)) ≤
      normSq ((X j)ᵀ *ᵥ y) + 441 * normSq (w j) := by
    have hv := normSq_cross ((21:ℝ) • w j) ((X j)ᵀ *ᵥ y)
    rw [normSq_smul,smul_dotProduct,smul_eq_mul,dotProduct_transpose_mulVec] at hv
    linarith only [hv]
  have ht := sum_le_sum hx
  rw [← mul_sum,← dotProduct_sum,sum_add_distrib,← mul_sum] at ht
  change 42*normSq y ≤ _ at ht
  rw [mulVec_sum]
  simp only [mulVec_mulVec]
  change normSq y ≤ _
  have hu : (∑ j ∈ S, normSq ((X j)ᵀ *ᵥ y)) ≤ 21 * normSq y :=
    eq57_D_dual D S Q a init hQ ha h₀ hd y
  linarith only [ht,hu]

/-- The combined first-space column after any contractive projections. -/
theorem combined_column (hQ : ∀ j ∈ S, (Q j).PosSemidef) (ha : ∀ j ∈ S, 0 < a j)
    (h₀ : (S.filter (fun j => init j)).card ≤ 1)
    (hd : ∀ y, (∑ j ∈ S.filter (fun j => ¬ init j),
        a j * ((Dᵀ *ᵥ y) ⬝ᵥ (Q j *ᵥ (Dᵀ *ᵥ y)))) ≤ 20 * normSq y)
    (i : Fin n) (proj : ι → Mat (n+k))
    (hp : ∀ j ∈ S, ∀ x, normSq (proj j *ᵥ x) ≤ normSq x) :
    normSq (∑ j ∈ S, D *ᵥ (U D (Q j) (a j) (init j) *ᵥ
      (proj j *ᵥ (b D (Q j) (a j) (init j)).col i))) ≤
        21 * ∑ j ∈ S, normSq ((b D (Q j) (a j) (init j)).col i) := by
  rw [← mulVec_sum]
  refine (eq57_D D S Q a init _ hQ ha h₀ hd).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => hp j hj _) (by norm_num)

end Slicing.Paper.Correction
end
end

@[expose] public section

/-! # §9.1. The correction estimates for the frozen matrices of §7

Indices run from 0 through N. The unscaled cumulative matrix is padded
with zero rows. The input includes the height spacing and the nesting of
the cumulative Gram matrices, leaving the inverse estimates to be proved. -/
noncomputable section
namespace Slicing.Paper.Correction
open Matrix Finset Slicing.Manuscript.MatrixDrop

structure Frozen (k m n N : ℕ) where
  D₀ : Rows k m
  incl : Fin n ↪ Fin m
  A : ℕ → Rows k n
  h : ℕ → ℝ
  ρ : ℝ
  hρ : 0 < ρ
  hp : ∀ j ≤ N, 0 < h j
  inc : ∀ j < N, h j ≤ h (j+1) ∧ h (j+1) ≤ 2 * h j
  dyad : ∀ j, j+2 < N → 2 * h (j+1) ≤ h (j+3)
  nested : ∀ j < N, (gram (A (j+1)) - gram (A j)).PosSemidef
  empty : A 0 = 0

def initial (j : ℕ) : Bool := decide (j = 0)

namespace Frozen
variable {k m n N : ℕ} (f : Frozen k m n N)

def D := f.D₀ * inclusion f.incl
def base (j : ℕ) := frozenBase f.D₀ (inclusion f.incl)
  (f.ρ⁻¹ • gram (f.A j)) (f.h j)
def prev : ℕ → Mat n
  | 0 => 0
  | j+1 => f.base j
def P (j : ℕ) := R (f.prev j) - R (f.base j)
def block (j : ℕ) := U f.D (f.P j) (f.h j) (initial j)
def columns (j : ℕ) := b f.D (f.P j) (f.h j) (initial j)
def prior : ℕ → Rows k n
  | 0 => 0
  | j+1 => f.A j

theorem base_psd (j : ℕ) : (f.base j).PosSemidef :=
  ((gram_psd _).smul (inv_nonneg.mpr f.hρ.le)).add ((gram_psd _).smul (sq_nonneg _))

theorem prev_psd (j : ℕ) : (f.prev j).PosSemidef := by
  cases j with
  | zero => exact PosSemidef.zero
  | succ j => exact f.base_psd j

theorem base_inc (j : ℕ) (hj : j < N) :
    (f.base (j+1) - f.base j).PosSemidef := by
  have hs := pow_le_pow_left₀ (f.hp j hj.le).le (f.inc j hj).1 2
  unfold base frozenBase
  rw [add_sub_add_comm,← smul_sub,← sub_smul]
  exact ((f.nested j hj).smul (inv_nonneg.mpr f.hρ.le)).add
    ((gram_psd _).smul (sub_nonneg.mpr hs))

theorem P_psd (j : ℕ) (hj : j ≤ N) : (f.P j).PosSemidef := by
  have hinc : (f.base j - f.prev j).PosSemidef := by
    cases j with
    | zero => simpa [prev] using f.base_psd 0
    | succ j => exact f.base_inc j hj
  have hs := R_diff (f.prev_psd j) hinc
  rwa [add_sub_cancel] at hs

theorem P_le (j : ℕ) : (R (f.prev j) - f.P j).PosSemidef := by
  rw [P,sub_sub_cancel]
  exact R_psd (f.base_psd j)

theorem P_le_one (j : ℕ) : (1 - f.P j).PosSemidef := by
  have hp := R_diff (B := 0) PosSemidef.zero (f.prev_psd j)
  rw [zero_add,show R (0 : Mat n) = 1 by simp [R]] at hp
  simpa only [sub_add_sub_cancel] using hp.add (f.P_le j)

theorem P_sum : (∑ j ∈ range (N+1), f.P j) = 1 - R (f.base N) := by
  have he (j) : f.P j = R (f.prev j) - R (f.prev (j+1)) := rfl
  simp_rw [he]
  rw [sum_range_sub' (fun j => R (f.prev j)),prev,prev,show R (0 : Mat n) = 1 by simp [R]]

theorem prior_bound (j : ℕ) : (f.ρ • f.prev j - gram (f.prior j)).PosSemidef := by
  cases j with
  | zero => simpa [prev,prior,gram] using (PosSemidef.zero : (0 : Mat n).PosSemidef)
  | succ j =>
    rw [prev,prior,base,frozenBase,smul_add,smul_smul,mul_inv_cancel₀ f.hρ.ne',
      one_smul,add_sub_cancel_left]
    exact ((gram_psd _).smul (sq_nonneg _)).smul f.hρ.le

theorem initial_count : ((range (N+1)).filter (fun j => initial j)).card ≤ 1 := by
  simp [initial]

theorem dual_sum (y : Fin k → ℝ) :
    (∑ j ∈ (range (N+1)).filter (fun j => ¬ initial j),
      f.h j * ((f.Dᵀ *ᵥ y) ⬝ᵥ (f.P j *ᵥ (f.Dᵀ *ᵥ y)))) ≤ 20 * normSq y := by
  let Δ (j : ℕ) := f.base (j+1) - f.base j
  have hb j (_ : j < N) :
      (f.base j - f.h j ^ 2 • gram (gram f.D₀ * inclusion f.incl)).PosSemidef := by
    rw [base,frozenBase,add_sub_cancel_right]
    exact (gram_psd _).smul (inv_nonneg.mpr f.hρ.le)
  have he := eq37_dual f.D₀ (inclusion f.incl) (fun z => (inclusion_isometry f.incl z).le)
    f.base Δ (fun j => f.h (j+1)) f.h N (fun j hj => (f.hp _ hj).le)
    (fun j hj => (f.inc j hj).2) f.dyad hb f.base_inc y
  rw [sum_filter,sum_range_succ']
  simp only [initial,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,not_false_eq_true,
    ite_true,decide_true,not_true_eq_false,ite_false,add_zero]
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun j hj => ?_
  rw [block_transpose _ _ _ _ (f.hp (j+1) (mem_range.mp hj)).le,
    show f.base j + Δ j = f.base (j+1) from add_sub_cancel _ _,
    ← root_quad (f.P_psd (j+1) (mem_range.mp hj))]
  rfl

theorem eq57 (w : ℕ → Fin (n+k) → ℝ) :
    normSq (∑ j ∈ range (N+1), f.block j *ᵥ w j) ≤
      ∑ j ∈ range (N+1), f.h j * normSq (w j) := by
  refine Correction.eq57 f.D _ f.P f.h initial w
    (fun j hj => f.P_psd j (Nat.le_of_lt_succ (mem_range.mp hj)))
    (fun j hj => (f.hp j (Nat.le_of_lt_succ (mem_range.mp hj))).le) ?_
  rw [P_sum,sub_sub_cancel]
  exact R_psd (f.base_psd _)

theorem eq57_D (w : ℕ → Fin (n+k) → ℝ) :
    normSq (f.D *ᵥ ∑ j ∈ range (N+1), f.block j *ᵥ w j) ≤
      21 * ∑ j ∈ range (N+1), normSq (w j) :=
  Correction.eq57_D f.D _ f.P f.h initial w
    (fun j hj => f.P_psd j (Nat.le_of_lt_succ (mem_range.mp hj)))
    (fun j hj => f.hp j (Nat.le_of_lt_succ (mem_range.mp hj)))
    initial_count f.dual_sum

theorem eq56_D (j : ℕ) (hj : j ≤ N) (x : Fin (n+k) → ℝ) :
    normSq (f.D *ᵥ (f.block j *ᵥ x)) ≤ 20 * normSq x := by
  by_cases he : j = 0
  · subst j
    refine (D_initial_le f.D (f.P_psd 0 hj) (f.hp 0 hj) x).trans ?_
    linarith only [normSq_nn x]
  have h₀ : initial j = false := by simp [initial,he]
  rw [block,h₀]
  refine Correction.eq56_D f.D (f.P_psd j hj) (f.hp j hj) (fun y => ?_) x
  have hm : j ∈ (range (N+1)).filter (fun l => ¬ initial l) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),by simp [h₀]⟩
  refine (single_le_sum (f := fun l =>
    f.h l * ((f.Dᵀ *ᵥ y) ⬝ᵥ (f.P l *ᵥ (f.Dᵀ *ᵥ y)))) ?_ hm).trans (f.dual_sum y)
  intro l hl
  have hle := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hl).1)
  exact mul_nonneg (f.hp _ hle).le (psd_eval (f.P_psd _ hle) _)

theorem eq56 (j : ℕ) (hj : j ≤ N) (hdiag : ∀ i, f.P j i i ≤ f.h j) :
    (∀ x, normSq (f.block j *ᵥ x) ≤ f.h j * normSq x) ∧
    (∀ i, normSq ((f.block j).row i) ≤ f.h j ^ 2) ∧
    (∀ x, normSq (f.D *ᵥ (f.block j *ᵥ x)) ≤ 20 * normSq x) ∧
    (∀ x, normSq (f.prior j *ᵥ (f.block j *ᵥ x)) ≤ f.ρ * f.h j * normSq x) :=
  ⟨eq56_op f.D _ (f.P_psd j hj) (f.hp j hj).le (f.P_le_one j),
   fun i => eq56_row f.D _ (f.P_psd j hj) (f.hp j hj).le i (hdiag i),
   f.eq56_D j hj,eq56_preceding f.D _ _ (f.P_psd j hj) (f.hp j hj)
     (f.prev_psd j) (f.P_le j) f.hρ (f.prior_bound j)⟩

theorem maps (j : ℕ) (hj : j ≤ N) : f.block j * f.columns j = f.P j :=
  U_mul_b f.D _ (f.P_psd j hj) (f.hp j hj)

theorem combined_column (i : Fin n) (proj : ℕ → Mat (n+k))
    (hp : ∀ j ≤ N, ∀ x, normSq (proj j *ᵥ x) ≤ normSq x) :
    normSq (∑ j ∈ range (N+1), f.D *ᵥ (f.block j *ᵥ
      (proj j *ᵥ (f.columns j).col i))) ≤
        21 * ∑ j ∈ range (N+1), normSq ((f.columns j).col i) :=
  Correction.combined_column f.D _ f.P f.h initial
    (fun j hj => f.P_psd j (Nat.le_of_lt_succ (mem_range.mp hj)))
    (fun j hj => f.hp j (Nat.le_of_lt_succ (mem_range.mp hj)))
    initial_count f.dual_sum i proj (fun j hj => hp j (Nat.le_of_lt_succ (mem_range.mp hj)))

end Frozen
end Slicing.Paper.Correction
end
end

@[expose] public section

/-! # §9.1. The combined column estimate from the tests in §7 -/
noncomputable section
namespace Slicing.Paper.Correction
open Matrix Finset Slicing.Manuscript.MatrixDrop
variable {m n k N : ℕ}

theorem b_energy (D : Rows k n) {P : Mat n} {h : ℝ} (first : Bool)
    (hP : P.PosSemidef) (hh : 0 < h) (x : Fin n → ℝ) :
    normSq (b D P h first *ᵥ x) = (x ⬝ᵥ (P *ᵥ x))/h +
      if first then normSq (D *ᵥ (P *ᵥ x)) else 0 := by
  rw [split_sq,front_b,back_b,normSq_smul,inv_pow,Real.sq_sqrt hh.le,
    root_quad hP,div_eq_inv_mul]
  cases first <;> simp [normSq]

theorem b_col (D : Rows k n) {P : Mat n} {h : ℝ} (first : Bool)
    (hP : P.PosSemidef) (hh : 0 < h) (i : Fin n) :
    normSq ((b D P h first).col i) = P i i/h +
      if first then normSq (D *ᵥ P.col i) else 0 := by
  simpa [single_dotProduct,mulVec_single] using b_energy D first hP hh (Pi.single i 1)

namespace Frozen
variable (f : Frozen k m n N)

/-- The three contributions from the diagonal, raw and initial-resolvent
tests to the single column constraint of page 17. -/
def test (i : Fin n) :=
  (∑ j ∈ range (N+1), f.P j i i / f.h j) +
  normSq (f.D.col i) / (1/2:ℝ)^2 +
  normSq (f.D *ᵥ (R (f.base 0)).col i) / (1/2:ℝ)^2

theorem diag_of_test (i : Fin n) (ht : f.test i ≤ 1) (j : ℕ) (hj : j ≤ N) :
    f.P j i i ≤ f.h j := by
  have hq := single_le_sum (f := fun l => f.P l i i / f.h l)
    (s := range (N+1)) (fun l hl => by
      have hle := Nat.le_of_lt_succ (mem_range.mp hl)
      exact div_nonneg (f.P_psd l hle).diag_nonneg (f.hp l hle).le)
    (mem_range.mpr (Nat.lt_succ_of_le hj))
  apply (div_le_one (f.hp j hj)).mp
  exact hq.trans ((le_add_of_nonneg_right (div_nonneg (normSq_nn _) (sq_nonneg _))).trans
    ((le_add_of_nonneg_right (div_nonneg (normSq_nn _) (sq_nonneg _))).trans ht))

theorem column_identity (i : Fin n) :
    (∑ j ∈ range (N+1), normSq ((f.columns j).col i)) =
      (∑ j ∈ range (N+1), f.P j i i / f.h j) + normSq (f.D *ᵥ (f.P 0).col i) := by
  have he (j) (hj : j ∈ range (N+1)) :
      normSq ((f.columns j).col i) = f.P j i i / f.h j +
      if j = 0 then normSq (f.D *ᵥ (f.P j).col i) else 0 := by
    have hl := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [columns,b_col f.D _ (f.P_psd _ hl) (f.hp _ hl)]
    simp [initial]
  rw [sum_congr rfl he,sum_add_distrib]
  simp

theorem initial_image (i : Fin n) :
    f.D *ᵥ (f.P 0).col i = f.D.col i - f.D *ᵥ (R (f.base 0)).col i := by
  have he : (f.P 0).col i = Pi.single i 1 - (R (f.base 0)).col i := by
    funext j
    simp [P,prev,show R (0 : Mat n) = 1 by simp [R],Matrix.col,one_apply,Pi.single_apply]
  rw [he,mulVec_sub]
  simp [mulVec_single]

theorem column_test (i : Fin n) :
    normSq (f.D.col i) + (∑ j ∈ range (N+1), normSq ((f.columns j).col i)) ≤ f.test i := by
  rw [column_identity,initial_image,test]
  let x := f.D.col i
  let y := f.D *ᵥ (R (f.base 0)).col i
  have hc : normSq (x-y) ≤ 2*normSq x + 2*normSq y := by
    have ht := normSq_nn (x+y)
    simp only [normSq,add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub] at ht ⊢
    linarith only [ht]
  unfold x y at hc
  rw [show (1/2:ℝ)^2 = 1/4 by norm_num,div_div_eq_mul_div,div_div_eq_mul_div]
  linarith only [hc,normSq_nn (f.D.col i),normSq_nn (f.D *ᵥ (R (f.base 0)).col i)]

theorem combined_test (i : Fin n) (ht : f.test i ≤ 1) (proj : ℕ → Mat (n+k))
    (hp : ∀ j ≤ N, ∀ x, normSq (proj j *ᵥ x) ≤ normSq x) :
    normSq (∑ j ∈ range (N+1), f.D *ᵥ (f.block j *ᵥ
      (proj j *ᵥ (f.columns j).col i))) ≤ 21 := by
  refine (f.combined_column i proj hp).trans ?_
  exact mul_le_of_le_one_right (by norm_num)
    ((le_add_of_nonneg_left (normSq_nn _)).trans ((f.column_test i).trans ht))

end Frozen
end Slicing.Paper.Correction
end
end

@[expose] public section

/-! # §7. The correction part of the simultaneous deletion rule

On every smaller face the matrix D₀ and hence its full Gram matrix
are retained. Only the inclusion changes. Each diagonal contribution is
charged to the difference of two log determinants. -/
noncomputable section
namespace Slicing.Paper.Correction.Frozen
open Matrix Finset Slicing.Manuscript.MatrixDrop
variable {n m k b t l : ℕ}

def face (f : Frozen k m n b) (e : Fin t ↪ Fin n) : Frozen k m t b where
  D₀ := f.D₀
  incl := e.trans f.incl
  A j := (f.A j).submatrix id e
  h := f.h
  ρ := f.ρ
  hρ := f.hρ
  hp := f.hp
  inc := f.inc
  dyad := f.dyad
  nested j hj := (f.nested j hj).submatrix e
  empty := by rw [f.empty]; rfl

theorem face_refl (f : Frozen k m n b) :
    f.face (Function.Embedding.refl _) = f := rfl

theorem face_face (f : Frozen k m n b) (e : Fin t ↪ Fin n) (e' : Fin l ↪ Fin t) :
    (f.face e).face e' = f.face (e'.trans e) := rfl

theorem face_D (f : Frozen k m n b) (e : Fin t ↪ Fin n) :
    (f.face e).D = f.D.submatrix id e := rfl

theorem face_base (f : Frozen k m n b) (e : Fin t ↪ Fin n) (j : ℕ) :
    (f.face e).base j = (f.base j).submatrix e e := rfl

theorem face_prev (f : Frozen k m n b) (e : Fin t ↪ Fin n) (j : ℕ) :
    (f.face e).prev j = (f.prev j).submatrix e e := by cases j <;> rfl

theorem increment (f : Frozen k m n b) (j : ℕ) (hj : j ≤ b) :
    (f.base j - f.prev j).PosSemidef := by
  cases j with
  | zero => simpa only [prev,sub_zero] using f.base_psd 0
  | succ i => exact f.base_inc i hj

def diagonal (f : Frozen k m n b) :=
  ∑ j ∈ range (b+1), (J (f.base j) - J (f.prev j)) / f.h j

theorem diagonal_nn (f : Frozen k m n b) : 0 ≤ f.diagonal := by
  refine sum_nonneg fun j hj => ?_
  have hh := Nat.le_of_lt_succ (mem_range.mp hj)
  exact div_nonneg (sub_nonneg.mpr (contract (f.prev_psd j) (f.increment j hh))) (f.hp _ hh).le

theorem diagonal_drop (f : Frozen k m (n+1) b) (i : Fin (n+1)) :
    (∑ j ∈ range (b+1), f.P j i i/f.h j) ≤
      f.diagonal - (f.face i.succAboveEmb).diagonal := by
  rw [diagonal,diagonal,← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  have hh := Nat.le_of_lt_succ (mem_range.mp hj)
  have hd := block_drop (f.prev_psd j) (f.increment j hh) i
  rw [← cut_add,add_sub_cancel] at hd
  rw [P,Matrix.sub_apply,face_base,face_prev,
    show (f.face i.succAboveEmb).h = f.h from rfl,← sub_div]
  exact div_le_div_of_nonneg_right hd (f.hp _ hh).le

def rawStage (f : Frozen k m n b) : Stage k n := ⟨0,f.D,PosSemidef.zero⟩
def scaledStage (f : Frozen k m n b) (j : ℕ) : Stage k n :=
  ⟨f.base j,f.D,f.base_psd j⟩
def rowStage (f : Frozen k m n b) (j : ℕ) : Stage k n :=
  ⟨f.base j,f.A j,f.base_psd j⟩

theorem residual_eq (u : Stage k n) (i : Fin n) :
    u.residual i = normSq (u.rows *ᵥ (R u.base).col i) := by
  unfold Stage.residual normSq dotProduct
  refine sum_congr rfl fun j _ => ?_
  have hh := (positive u.psd).inv.isHermitian.star_dotProduct_mulVec_comm (u.rows j)
    (Pi.single i 1)
  have he : u.rows j ⬝ᵥ (R u.base).col i = (R u.base *ᵥ u.rows j) i := by
    simpa [single_dotProduct,mulVec_single,R] using hh
  rw [sq,← he]
  rfl

theorem raw_eq (f : Frozen k m n b) (i : Fin n) :
    f.rawStage.residual i = normSq (f.D.col i) := by
  simp only [Stage.residual,rawStage,R,add_zero,inv_one,one_mulVec,normSq,dotProduct,col,transpose_apply,sq]

def testPotential (f : Frozen k m n b) :=
  f.diagonal + f.rawStage.trace / (1/2:ℝ)^2 + (f.scaledStage 0).trace / (1/2:ℝ)^2

theorem testPotential_nn (f : Frozen k m n b) : 0 ≤ f.testPotential :=
  add_nonneg (add_nonneg f.diagonal_nn (div_nonneg f.rawStage.trace_nn (sq_nonneg _)))
    (div_nonneg (f.scaledStage 0).trace_nn (sq_nonneg _))

theorem test_drop (f : Frozen k m (n+1) b) (i : Fin (n+1)) :
    f.test i ≤ f.testPotential - (f.face i.succAboveEmb).testPotential := by
  rw [test,← raw_eq,show normSq (f.D *ᵥ (R (f.base 0)).col i) =
    (f.scaledStage 0).residual i from (residual_eq (f.scaledStage 0) i).symm]
  refine (add_le_add (add_le_add (f.diagonal_drop i)
    (div_le_div_of_nonneg_right (f.rawStage.residual_le i) (sq_nonneg _)))
    (div_le_div_of_nonneg_right ((f.scaledStage 0).residual_le i) (sq_nonneg _))).trans_eq ?_
  rw [testPotential,testPotential,
    show (f.rawStage.erase i) = (f.face i.succAboveEmb).rawStage from rfl,
    show ((f.scaledStage 0).erase i) = (f.face i.succAboveEmb).scaledStage 0 from rfl]
  ring

def tests (f : Frozen k m n b) (u : ℝ) (i : Fin n) :=
  f.test i + (f.scaledStage b).residual i / (1/2:ℝ)^2 +
    ∑ j ∈ range (b+1), (f.rowStage j).residual i / u^2

def potential (f : Frozen k m n b) (u : ℝ) :=
  f.testPotential + (f.scaledStage b).trace / (1/2:ℝ)^2 +
    ∑ j ∈ range (b+1), (f.rowStage j).trace / u^2

theorem potential_nn (f : Frozen k m n b) (u : ℝ) : 0 ≤ f.potential u :=
  add_nonneg (add_nonneg f.testPotential_nn
    (div_nonneg (f.scaledStage b).trace_nn (sq_nonneg _)))
    (sum_nonneg fun j _ => div_nonneg (f.rowStage j).trace_nn (sq_nonneg _))

theorem test_le (f : Frozen k m n b) (u : ℝ) (i : Fin n) :
    f.test i ≤ f.tests u i := by
  have h (s : Stage k n) : 0 ≤ s.residual i := (residual_eq s i).symm ▸ normSq_nn _
  exact (le_add_of_nonneg_right (div_nonneg (h (f.scaledStage b)) (sq_nonneg _))).trans
    (le_add_of_nonneg_right (sum_nonneg fun j _ =>
      div_nonneg (h (f.rowStage j)) (sq_nonneg _)))

theorem tests_drop (f : Frozen k m (n+1) b) (u : ℝ) (i : Fin (n+1)) :
    f.tests u i ≤ f.potential u - (f.face i.succAboveEmb).potential u := by
  rw [tests,potential,potential,add_sub_add_comm,add_sub_add_comm,← sum_sub_distrib]
  refine add_le_add (add_le_add (f.test_drop i) ?_) (sum_le_sum ?_)
  · rw [← sub_div]
    exact div_le_div_of_nonneg_right ((f.scaledStage b).residual_le i) (sq_nonneg _)
  · intro j _
    rw [← sub_div]
    exact div_le_div_of_nonneg_right ((f.rowStage j).residual_le i) (sq_nonneg _)

end Slicing.Paper.Correction.Frozen
end
end
