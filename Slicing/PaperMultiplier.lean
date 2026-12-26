module

public import Slicing.Frame
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/-! # §5, page 9. Nonnegative multipliers in (20)

The tests can be any finite linear map on covariance matrices.
This includes simultaneous diagonal constraints pulled back through
different maps. No regularity of an optimizing covariance is needed. -/
noncomputable section
namespace Slicing.Paper
open Finset Slicing.Frame Matrix Filter Topology
variable {n d : ℕ}

namespace Multiplier
abbrev Pair (d : ℕ) := (Fin d → ℝ) × ℝ

def box (b : Fin d → ℝ) (z : ℝ) : Set (Pair d) :=
  {x | (∀ i, x.1 i < b i) ∧ z < x.2}

theorem box_open (b : Fin d → ℝ) (z : ℝ) : IsOpen (box b z) := by
  change IsOpen ({x : Pair d | ∀ i, x.1 i < b i} ∩ {x | z < x.2})
  rw [Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).comp continuous_fst) continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)

theorem box_convex (b : Fin d → ℝ) (z : ℝ) : Convex ℝ (box b z) := by
  change Convex ℝ ({x : Pair d | ∀ i, x.1 i < b i} ∩ {x | z < x.2})
  rw [Set.ofPred_forall]
  refine (convex_iInter fun i => convex_halfSpace_lt
    (f := fun x : Pair d => x.1 i) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ (b i)).inter ?_
  exact convex_halfSpace_gt (f := fun x : Pair d => x.2) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ z

def cone (A : Cov n →ₗ[ℝ] (Fin d → ℝ)) (f : Cov n →ₗ[ℝ] ℝ) : Set (Pair d) :=
  {x | ∃ X : Cov n, X.PosSemidef ∧ (A X,f X) = x}

theorem cone_convex (A : Cov n →ₗ[ℝ] (Fin d → ℝ)) (f : Cov n →ₗ[ℝ] ℝ) :
    Convex ℝ (cone A f) := by
  rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩ a b ha hb _
  refine ⟨a • X + b • Y,(hX.smul ha).add (hY.smul hb),?_⟩
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  rfl

def axis (i : Fin d) : Pair d := (Pi.single i 1,0)
def up (d : ℕ) : Pair d := (0,1)

theorem coordinates (g : StrongDual ℝ (Pair d)) (a : Fin d → ℝ) (r : ℝ) :
    g (a,r) = (∑ i, g (axis i)*a i) + r*g (up d) := by
  have he : (a,r) = (∑ i, a i • axis i) + r • up d := by
    apply Prod.ext
    · funext i
      simp [axis,up,Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
    · simp [axis,up,Prod.snd_sum]
  rw [he,map_add,map_sum,map_smul]
  simp only [map_smul,smul_eq_mul,mul_comm]

variable {b : Fin d → ℝ} {z u : ℝ} {g : StrongDual ℝ (Pair d)}

theorem boundary (hg : ∀ x ∈ box b z, g x < u) : g (b,z) ≤ u := by
  let p : ℝ → Pair d := fun t => (fun i => b i - t,z+t)
  have hp : Continuous (fun t => g (p t)) := g.continuous.comp (by unfold p; fun_prop)
  have h : Tendsto (fun t => g (p t)) (𝓝[>] 0) (𝓝 (g (b,z))) := by
    have he : p 0 = (b,z) := by simp [p]
    rw [← he]
    exact hp.continuousWithinAt
  refine le_of_tendsto h (eventually_mem_nhdsWithin.mono fun t ht => ?_)
  exact (hg _ ⟨fun i => sub_lt_self _ ht,lt_add_of_pos_right _ ht⟩).le

theorem vertical (hb : ∀ i, 0 < b i) (hz : 0 ≤ z)
    (hg : ∀ x ∈ box b z, g x < u) (hu : u ≤ 0) : 0 < -g (up d) := by
  have h := (hg ((z+1) • up d) ⟨by simpa [up] using hb,by simp [up]⟩).trans_le hu
  rw [map_smul,smul_eq_mul] at h
  exact neg_pos.mpr (neg_of_mul_neg_right h (by positivity))

theorem horizontal (hb : ∀ i, 0 < b i)
    (hg : ∀ x ∈ box b z, g x < u) (hu : u ≤ 0) (i : Fin d) : 0 ≤ g (axis i) := by
  by_contra! hn
  let p : Pair d := (0,z+1)
  have hp : g p < 0 := (hg p ⟨hb,lt_add_of_pos_right _ zero_lt_one⟩).trans_le hu
  let t := g p / g (axis i)
  have ht : 0 < t := div_pos_of_neg_of_neg hp hn
  have ht' : p - t • axis i ∈ box b z := by
    constructor
    · intro j
      by_cases he : j = i
      · subst j
        simpa [axis,p] using (neg_lt_zero.mpr ht).trans (hb i)
      · simpa [axis,p,he] using hb j
    · simp [axis,p]
  have h := (hg _ ht').trans_le hu
  rw [map_sub,map_smul,smul_eq_mul,show t*g (axis i) = g p from div_mul_cancel₀ _ hn.ne,
    sub_self] at h
  exact lt_irrefl _ h

theorem cone_nonneg {A : Cov n →ₗ[ℝ] (Fin d → ℝ)} {f : Cov n →ₗ[ℝ] ℝ}
    (hc : ∀ x ∈ cone A f, u ≤ g x) (hu : u ≤ 0) (X : Cov n) (hx : X.PosSemidef) :
    0 ≤ g (A X,f X) := by
  by_contra! hn
  let t := (u-1)/g (A X,f X)
  have ht : 0 < t := div_pos_of_neg_of_neg (by linarith only [hu]) hn
  have h := hc (t • (A X,f X)) ⟨t • X,hx.smul ht.le,by rw [map_smul,map_smul]; rfl⟩
  rw [map_smul,smul_eq_mul,show t*g (A X,f X) = u-1 from div_mul_cancel₀ _ hn.ne] at h
  linarith only [h]

end Multiplier

open Multiplier
variable (A : Cov n →ₗ[ℝ] (Fin d → ℝ)) (f : Cov n →ₗ[ℝ] ℝ) {b : Fin d → ℝ} {z : ℝ}

/-- An upper bound on the primal objective and strict feasibility of zero give
the normalized dual certificate for every positive vector of caps. -/
theorem multiplier (hb : ∀ i, 0 < b i)
    (h : ∀ X : Cov n, X.PosSemidef → (∀ i, A X i ≤ b i) → f X ≤ z) :
    ∃ μ : Fin d → ℝ, (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i*b i) ≤ z ∧
      ∀ X : Cov n, X.PosSemidef → f X ≤ ∑ i, μ i*A X i := by
  have hd : Disjoint (box b z) (cone A f) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨ha,hr⟩ ⟨X,hx,rfl⟩
    exact hr.not_ge (h X hx fun i => (ha i).le)
  obtain ⟨g,u,hg,hc⟩ := geometric_hahn_banach_open
    (box_convex b z) (box_open b z) (cone_convex A f) hd
  have hu : u ≤ 0 := by
    have hz := hc 0 ⟨0,PosSemidef.zero,by simp⟩
    rwa [map_zero] at hz
  have hz : 0 ≤ z := by
    simpa using h 0 PosSemidef.zero (fun i => by simpa using (hb i).le)
  have hv := vertical hb hz hg hu
  let μ := fun i => g (axis i) / -g (up d)
  have he (a : Fin d → ℝ) : (∑ i, μ i*a i) = (∑ i, g (axis i)*a i) / -g (up d) := by
    rw [sum_div]
    exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
  refine ⟨μ,fun i => div_nonneg (horizontal hb hg hu i) hv.le,?_,?_⟩
  · have hu' := (boundary hg).trans hu
    rw [coordinates] at hu'
    rw [he,div_le_iff₀ hv]
    linarith only [hu']
  · intro X hx
    have hX := cone_nonneg hc hu X hx
    rw [coordinates] at hX
    rw [he,le_div_iff₀ hv]
    linarith only [hX]

/-- Equality at the optimizing covariance gives the identity in (20). -/
theorem multiplier_eq {S : Cov n} (hb : ∀ i, 0 < b i)
    (hs : S.PosSemidef) (ha : ∀ i, A S i ≤ b i)
    (h : ∀ X : Cov n, X.PosSemidef → (∀ i, A X i ≤ b i) → f X ≤ f S) :
    ∃ μ : Fin d → ℝ, (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i*b i) = f S ∧
      ∀ X : Cov n, X.PosSemidef → f X ≤ ∑ i, μ i*A X i := by
  obtain ⟨μ,hμ,hc,hf⟩ := multiplier A f hb h
  refine ⟨μ,hμ,le_antisymm hc ((hf S hs).trans ?_),hf⟩
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hμ i)

end Slicing.Paper
