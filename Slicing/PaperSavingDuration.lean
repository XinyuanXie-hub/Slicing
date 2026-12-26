module

public import Slicing.PaperInitialLog
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! # §4, page 8. Integration by parts for the comparison in (19)

The one-dimensional formula uses the derivative of the standard
Gaussian density. Splitting off a coordinate gives the same identity
for the product law and for either of two independent vectors. -/
noncomputable section
namespace Slicing.Paper.Gauss
open MeasureTheory ProbabilityTheory
open Slicing.Body (law)

private theorem density_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(gaussianPDFReal 0 1 x * x)) x := by
  have hd : HasDerivAt (fun y : ℝ => -y^2/2) (-x) x := by
    convert (((hasDerivAt_id' x).pow 2).neg.div_const 2) using 1
    ring
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
  convert hd.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
  ring

private theorem density_deriv_integrable :
    Integrable (fun x : ℝ => -(gaussianPDFReal 0 1 x * x)) := by
  have h := integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
  refine (h.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg.congr (ae_of_all _ ?_)
  intro x
  simp only [Pi.neg_apply,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [show -(1/2:ℝ)*x^2 = -x^2/2 by ring]
  ring

private theorem ae_bound {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) : ∀ᵐ x ∂μ, ‖f x‖ ≤ C :=
  ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x)

theorem stein {f f' : ℝ → ℝ} {C : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (hb : ∀ x, |f x| ≤ C) (hb' : ∀ x, |f' x| ≤ C) :
    (∫ x, x * f x ∂gaussianReal 0 1) = ∫ x, f' x ∂gaussianReal 0 1 := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hρ := integrable_gaussianPDFReal 0 1
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := gaussianPDFReal 0 1) (u' := fun x => -(gaussianPDFReal 0 1 x * x))
    (v := f) (v' := f') (fun x _ => density_deriv x) (fun x _ => hd x)
    (hρ.mul_bdd hf'.aestronglyMeasurable (ae_bound hb'))
    (density_deriv_integrable.mul_bdd hf.aestronglyMeasurable (ae_bound hb))
    (hρ.mul_bdd hf.aestronglyMeasurable (ae_bound hb))
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul,h,neg_mul,integral_neg,neg_neg,mul_assoc]

variable {m : ℕ} {C : ℝ}

theorem integrable_coord (i : Fin m) :
    Integrable (fun x : Fin m → ℝ => x i) (law m) :=
  integrable_eval (μ := fun _ : Fin m => gaussianReal 0 1) IsGaussian.integrable_id

private theorem split_coord (i : Fin (m+1)) {g : (Fin (m+1) → ℝ) → ℝ}
    (hg : Integrable g (law (m+1))) :
    (∫ x, g x ∂law (m+1)) = ∫ y, ∫ t, g (i.insertNth t y) ∂gaussianReal 0 1 ∂law m := by
  have hp := MeasurePreserving.symm _
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => gaussianReal 0 1) i)
  rw [← hp.integral_comp' g]
  exact integral_prod_symm _ ((hp.integrable_comp hg.aestronglyMeasurable).mpr hg)

theorem stein_coord (i : Fin m) {f f' : (Fin m → ℝ) → ℝ} (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ x, HasDerivAt (fun t => f (Function.update x i t)) (f' x) (x i))
    (hb : ∀ x, |f x| ≤ C) (hb' : ∀ x, |f' x| ≤ C) :
    (∫ x, x i * f x ∂law m) = ∫ x, f' x ∂law m := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have h₁ := (integrable_coord i).mul_bdd hf.aestronglyMeasurable (ae_bound hb)
    have h₂ : Integrable f' (law (m+1)) :=
      Integrable.of_bound hf'.aestronglyMeasurable C (ae_bound hb')
    rw [split_coord i h₁,split_coord i h₂]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    simp only [Fin.insertNth_apply_same]
    have hc : Continuous (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y) := by
      have hu : Continuous (fun t : ℝ =>
          Function.update (i.insertNth (α := fun _ => ℝ) 0 y) i t) :=
        (continuous_update (A := fun _ => ℝ) i).comp
          ((continuous_const (y := i.insertNth (α := fun _ => ℝ) 0 y)).prodMk continuous_id)
      simpa only [Fin.update_insertNth] using hu
    exact stein (f := fun t => f (i.insertNth (α := fun _ => ℝ) t y))
      (f' := fun t => f' (i.insertNth (α := fun _ => ℝ) t y))
      (fun t => by
        simpa only [Fin.update_insertNth,Fin.insertNth_apply_same] using
          hd (i.insertNth (α := fun _ => ℝ) t y))
      (hf'.comp hc) (fun _ => hb _) (fun _ => hb' _)

variable {f f' : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}

theorem stein_fst (i : Fin m) (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ x, HasDerivAt (fun t => f (Function.update x.1 i t,x.2)) (f' x) (x.1 i))
    (hb : ∀ x, |f x| ≤ C) (hb' : ∀ x, |f' x| ≤ C) :
    (∫ x, x.1 i * f x ∂(law m).prod (law m)) = ∫ x, f' x ∂(law m).prod (law m) := by
  have h₁ := ((integrable_coord i).comp_fst (law m)).mul_bdd
    hf.aestronglyMeasurable (ae_bound hb)
  have h₂ : Integrable f' ((law m).prod (law m)) :=
    Integrable.of_bound hf'.aestronglyMeasurable C (ae_bound hb')
  rw [integral_prod_symm _ h₁,integral_prod_symm _ h₂]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact stein_coord i (f := fun x => f (x,y)) (f' := fun x => f' (x,y))
    (hf.comp (continuous_id.prodMk continuous_const))
    (hf'.comp (continuous_id.prodMk continuous_const))
    (fun x => hd (x,y)) (fun _ => hb _) (fun _ => hb' _)

theorem stein_snd (i : Fin m) (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ x, HasDerivAt (fun t => f (x.1,Function.update x.2 i t)) (f' x) (x.2 i))
    (hb : ∀ x, |f x| ≤ C) (hb' : ∀ x, |f' x| ≤ C) :
    (∫ x, x.2 i * f x ∂(law m).prod (law m)) = ∫ x, f' x ∂(law m).prod (law m) := by
  have h₁ := ((integrable_coord i).comp_snd (law m)).mul_bdd
    hf.aestronglyMeasurable (ae_bound hb)
  have h₂ : Integrable f' ((law m).prod (law m)) :=
    Integrable.of_bound hf'.aestronglyMeasurable C (ae_bound hb')
  rw [integral_prod _ h₁,integral_prod _ h₂]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact stein_coord i (f := fun x => f (y,x)) (f' := fun x => f' (y,x))
    (hf.comp (continuous_const.prodMk continuous_id))
    (hf'.comp (continuous_const.prodMk continuous_id))
    (fun x => hd (y,x)) (fun _ => hb _) (fun _ => hb' _)

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # Section 5.1. Nested time grids for continuous paths -/
noncomputable section
namespace Slicing.Paper.Motion
open scoped NNReal

def grid (n i : ℕ) : ℝ≥0 := (i:ℝ≥0)/16^n

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. Continuous extension from the nested time grids

Passing from level n to n+1 traverses at most fifteen adjacent intervals.
The resulting geometric bound is uniform on every bounded time interval.
At a fixed level, sufficiently close times are at most one cell apart.
-/
noncomputable section
namespace Slicing.Paper.Motion
open Filter Topology
open scoped NNReal

def idx (n : ℕ) (t : ℝ≥0) := ⌊t*16^n⌋₊
def left (n : ℕ) (t : ℝ≥0) := grid n (idx n t)

theorem left_tendsto (t : ℝ≥0) : Tendsto (fun n => left n t) atTop (𝓝 t) := by
  have hn (n : ℕ) : idx n t = ⌊(t : ℝ)*16^n⌋₊ := by
    change ⌊((t * 16^n : ℝ≥0) : ℝ)⌋₊ = _
    rw [NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat]
  apply NNReal.tendsto_coe.mp
  simp only [left,grid,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_pow,NNReal.coe_ofNat,hn]
  exact (tendsto_nat_floor_mul_div_atTop t.2).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 16))

private theorem grid_refine (n i : ℕ) : grid (n+1) (i*16) = grid n i := by
  rw [grid,grid,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_div_mul_right _ _ (by norm_num : (16:ℝ≥0) ≠ 0)

private theorem idx_refine (n : ℕ) (t : ℝ≥0) :
    idx n t*16 ≤ idx (n+1) t ∧ idx (n+1) t < idx n t*16 + 16 := by
  unfold idx
  rw [pow_succ,← mul_assoc]
  constructor
  · apply Nat.le_floor
    push_cast
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by norm_num)
  · apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t*16^n)) (by norm_num : (0:ℝ≥0)<16)
    simpa only [add_mul,one_mul] using h

private theorem idx_lt {K : ℕ} {t : ℝ≥0} (ht : t < K) (n : ℕ) : idx n t < K*16^n := by
  apply (Nat.floor_lt (by positivity)).mpr
  push_cast
  exact mul_lt_mul_of_pos_right ht (by positivity)

private def boundAt (f : ℝ≥0 → ℝ) (K n : ℕ) := ∀ i : ℕ, i < K*16^n →
    |f (grid n (i+1)) - f (grid n i)| ≤ (1/2:ℝ)^n

variable {f : ℝ≥0 → ℝ} {n K : ℕ}

private theorem adjacent (h : boundAt f K n) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ K*16^n) :
    dist (f (grid n i)) (f (grid n j)) ≤ ((j-i:ℕ):ℝ) * (1/2:ℝ)^n := by
  have hd {l : ℕ} (_ : i ≤ l) (hl : l < j) :
      dist (f (grid n l)) (f (grid n (l+1))) ≤ (1/2:ℝ)^n := by
    rw [dist_comm,Real.dist_eq]
    exact h l (hl.trans_le hj)
  refine (dist_le_Ico_sum_of_dist_le (f := fun l => f (grid n l)) hi
    (d := fun _ => (1/2:ℝ)^n) hd).trans_eq ?_
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]

private theorem refine_bound (h : boundAt f K (n+1)) {t : ℝ≥0} (ht : t < K) :
    dist (f (left n t)) (f (left (n+1) t)) ≤ 8*(1/2:ℝ)^n := by
  obtain ⟨hl,hu⟩ := idx_refine n t
  rw [left,left,← grid_refine n (idx n t)]
  refine (adjacent h hl (idx_lt ht _).le).trans ?_
  have hi : ((idx (n+1) t - idx n t*16:ℕ):ℝ) ≤ 16 := by
    exact_mod_cast (by omega : idx (n+1) t - idx n t*16 ≤ 16)
  refine (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (1/2:ℝ)^(n+1))).trans_eq ?_
  rw [pow_succ]
  ring


private theorem successive (h : ∀ l ≥ n, boundAt f K l) {t : ℝ≥0} (ht : t < K)
    (i : ℕ) : dist (f (left (i+n) t)) (f (left (i+1+n) t)) ≤
      (8*(1/2:ℝ)^n)*(1/2:ℝ)^i := by
  rw [show i+1+n = i+n+1 by omega]
  refine (refine_bound (h _ (by omega : n ≤ i+n+1)) ht).trans_eq ?_
  rw [pow_add]
  ring

private theorem limit_dist (h : ∀ l ≥ n, boundAt f K l) {t : ℝ≥0} (ht : t < K)
    {x : ℝ} (hx : Tendsto (fun l => f (left l t)) atTop (𝓝 x)) :
    dist (f (left n t)) x ≤ 16*(1/2:ℝ)^n := by
  have h₀ := dist_le_of_le_geometric_of_tendsto₀ (1/2) (8*(1/2:ℝ)^n)
    (f := fun i => f (left (i+n) t)) (by norm_num) (successive h ht)
    ((tendsto_add_atTop_iff_nat n).mpr hx)
  rw [Nat.zero_add] at h₀
  exact h₀.trans_eq (by ring)

private theorem idx_near (n : ℕ) (t : ℝ≥0) :
    ∀ᶠ u in 𝓝 t, idx n u ≤ idx n t+1 ∧ idx n t ≤ idx n u+1 := by
  have hm : Continuous (fun u : ℝ≥0 => u*16^n) := by fun_prop
  have h₁ : ∀ᶠ u in 𝓝 t, u*16^n < t*16^n + 1 := hm.continuousAt.tendsto.eventually_lt
    tendsto_const_nhds (lt_add_of_pos_right _ zero_lt_one)
  have h₂ : ∀ᶠ u in 𝓝 t, t*16^n < u*16^n + 1 := tendsto_const_nhds.eventually_lt
    (hm.add continuous_const).continuousAt.tendsto (lt_add_of_pos_right _ zero_lt_one)
  filter_upwards [h₁,h₂] with u hu ht
  exact ⟨(Nat.floor_mono hu.le).trans_eq (Nat.floor_add_one (by positivity)),
    (Nat.floor_mono ht.le).trans_eq (Nat.floor_add_one (by positivity))⟩

private theorem nearby_ordered (h : boundAt f K n) {u t : ℝ≥0} (ht : t < K)
    (h₁ : idx n u ≤ idx n t) (h₂ : idx n t ≤ idx n u+1) :
    dist (f (left n u)) (f (left n t)) ≤ (1/2:ℝ)^n := by
  refine (adjacent h h₁ (idx_lt ht n).le).trans (mul_le_of_le_one_left (by positivity) ?_)
  exact_mod_cast (by omega : idx n t - idx n u ≤ 1)

private theorem nearby (h : boundAt f K n) {u t : ℝ≥0} (hu : u < K) (ht : t < K)
    (hn : idx n u ≤ idx n t+1 ∧ idx n t ≤ idx n u+1) :
    dist (f (left n u)) (f (left n t)) ≤ (1/2:ℝ)^n := by
  rcases le_total (idx n u) (idx n t) with h₁|h₁
  · exact nearby_ordered h ht h₁ hn.2
  · rw [dist_comm]
    exact nearby_ordered h hu h₁ hn.1


theorem extend (f : ℝ≥0 → ℝ)
    (h : ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, i < K*16^n →
      |f (grid n (i+1)) - f (grid n i)| ≤ (1/2:ℝ)^n) :
    ∃ g : ℝ≥0 → ℝ, Continuous g ∧ ∀ t, Tendsto (fun n => f (left n t)) atTop (𝓝 (g t)) := by
  have hs (K : ℕ) : ∃ n : ℕ, ∀ l ≥ n, boundAt f K l := eventually_atTop.mp (h K)
  have hx (t : ℝ≥0) : ∃ x : ℝ, Tendsto (fun n => f (left n t)) atTop (𝓝 x) := by
    obtain ⟨K,hK⟩ := exists_nat_gt t
    obtain ⟨n,hn⟩ := hs K
    have hc := cauchySeq_of_le_geometric (1/2) (8*(1/2:ℝ)^n)
      (f := fun i => f (left (i+n) t)) (by norm_num) (successive hn hK)
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨x,(tendsto_add_atTop_iff_nat n).mp hx⟩
  let g := fun t => Classical.choose (hx t)
  have hg (t : ℝ≥0) : Tendsto (fun n => f (left n t)) atTop (𝓝 (g t)) :=
    Classical.choose_spec (hx t)
  refine ⟨g,continuous_iff_continuousAt.mpr fun t => ?_,hg⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt t
  obtain ⟨N,hN⟩ := hs K
  have hzero : Tendsto (fun n : ℕ => 33*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (33:ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  obtain ⟨n,hn,hsmall⟩ := ((eventually_ge_atTop N).and
    (hzero.eventually_lt tendsto_const_nhds hε)).exists
  have hall : ∀ l ≥ n, boundAt f K l := fun l hl => hN l (hn.trans hl)
  filter_upwards [gt_mem_nhds hK,idx_near n t] with u hu hnear
  refine (dist_triangle4_right (g u) (g t) (f (left n u)) (f (left n t))).trans_lt ?_
  rw [dist_comm (g u),dist_comm (g t)]
  exact lt_of_le_of_lt (add_le_add
    (add_le_add (limit_dist hall hu (hg u)) (limit_dist hall hK (hg t)))
    (nearby (hall n le_rfl) hu hK hnear)) (by linarith only [hsmall])


theorem left_grid {m n : ℕ} (hm : m ≤ n) (i : ℕ) :
    left n (grid m i) = grid m i := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  have he : grid (m+l) (i*16^l) = grid m i := by
    rw [grid,grid,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_div_mul_right _ _ (by positivity)
  rw [← he,left,idx]
  have hx : grid (m+l) (i*16^l) * 16^(m+l) = (↑(i*16^l:ℕ) : ℝ≥0) :=
    div_mul_cancel₀ _ (by positivity)
  rw [hx,Nat.floor_natCast]

theorem eq_grid_of_limit {g : ℝ≥0 → ℝ}
    (hg : ∀ t, Tendsto (fun n => f (left n t)) atTop (𝓝 (g t))) (m i : ℕ) :
    g (grid m i) = f (grid m i) := by
  apply tendsto_nhds_unique (hg (grid m i))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  simp [left_grid hn]

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # Section 5.1. Almost sure control of neighboring grid increments

On the grid of mesh 16⁻ⁿ the increment variance is 16⁻ⁿ. Each tail at
threshold 2⁻ⁿ is bounded by exp(−4ⁿ/2). A cubic lower bound on the
exponential makes the estimates summable even after the union bound. -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private theorem grid_gap (n i : ℕ) :
    ((nndist (grid n (i+1) : ℝ) (grid n i : ℝ)) : ℝ) = (1/16:ℝ)^n := by
  rw [coe_nndist,Real.dist_eq,grid,grid]
  simp only [NNReal.coe_div,NNReal.coe_pow,NNReal.coe_natCast,NNReal.coe_ofNat,NNReal.coe_add,NNReal.coe_one,
    Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left,div_pow,one_pow]
  rw [abs_of_nonneg (by positivity : 0 ≤ 1/(16:ℝ)^n)]

private theorem positive_tail (hB : IsPreBrownianReal B P) {s t : ℝ≥0} {n : ℕ}
    (hd : ((nndist (s:ℝ) (t:ℝ)) : ℝ) = (1/16:ℝ)^n) :
    P.real {ω | (1/2:ℝ)^n ≤ B s ω - B t ω} ≤ Real.exp (-((4:ℝ)^n/2)) := by
  let := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hm : mgf (B s - B t) P (8^n) = Real.exp (4^n/2) := by
    rw [mgf_gaussianReal (hB.hasLaw_sub s t)]
    change Real.exp (0*8^n + ((nndist (s:ℝ) (t:ℝ)):ℝ) * (8^n)^2/2) = _
    rw [hd,zero_mul,zero_add,
      ← pow_mul, Nat.mul_comm n 2,pow_mul,← mul_pow,show (1/16:ℝ)*8^2 = 4 by norm_num]
  have hp : 0 < mgf (B s - B t) P (8^n) := hm.symm ▸ Real.exp_pos _
  refine (measure_ge_le_exp_mul_mgf ((1/2:ℝ)^n) (by positivity : 0 ≤ (8:ℝ)^n)
    (mgf_pos_iff.mp hp)).trans_eq ?_
  rw [hm,← Real.exp_add,neg_mul,← mul_pow,show (8:ℝ)*(1/2) = 4 by norm_num]
  congr 1
  ring

private def badEdge (B : ℝ≥0 → Ω → ℝ) (n i : ℕ) :=
  {ω | (1/2:ℝ)^n < |B (grid n (i+1)) ω - B (grid n i) ω|}

private theorem edge_tail (hB : IsPreBrownianReal B P) (n i : ℕ) :
    P.real (badEdge B n i) ≤ 2*Real.exp (-((4:ℝ)^n/2)) := by
  let := (hB.hasLaw_eval 0).isProbabilityMeasure
  have h₁ := positive_tail hB (grid_gap n i)
  have h₂ := positive_tail hB (s := grid n i) (t := grid n (i+1)) (n := n)
    (by rw [nndist_comm]; exact grid_gap n i)
  rw [two_mul]
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  intro ω hω
  change (1/2:ℝ)^n < |B (grid n (i+1)) ω - B (grid n i) ω| at hω
  rcases lt_abs.mp hω with h|h
  · exact Or.inl h.le
  · exact Or.inr (by rw [neg_sub] at h; exact h.le)

private theorem exp_bound (n : ℕ) :
    Real.exp (-((4:ℝ)^n/2)) ≤ 48 / 64^n := by
  have h := Real.pow_div_factorial_le_exp ((4:ℝ)^n/2) (by positivity) 3
  rw [div_pow, ← pow_mul,Nat.mul_comm n 3,pow_mul,show (4:ℝ)^3 = 64 by norm_num] at h
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  norm_num [Nat.factorial] at h
  linarith only [h]

private def badGrid (B : ℝ≥0 → Ω → ℝ) (K n : ℕ) :=
  ⋃ i ∈ range (K*16^n), badEdge B n i

private theorem grid_probability (hB : IsPreBrownianReal B P) (K n : ℕ) :
    P.real (badGrid B K n) ≤ 96*K*(1/4:ℝ)^n := by
  let := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (K*16^n), 2*(48/(64:ℝ)^n) :=
      sum_le_sum fun i _ => (edge_tail hB n i).trans
        (mul_le_mul_of_nonneg_left (exp_bound n) (by norm_num))
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
        show (1/4:ℝ) = 16/64 by norm_num, div_pow]
      ring

/-- On one event of full measure, eventually every adjacent increment
on each bounded time interval is at most 2⁻ⁿ in absolute value. -/
theorem ae_grid_bound (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, i < K*16^n →
      |B (grid n (i+1)) ω - B (grid n i) ω| ≤ (1/2:ℝ)^n := by
  let := (hB.hasLaw_eval 0).isProbabilityMeasure
  apply ae_all_iff.mpr
  intro K
  have h : Summable (fun n => P.real (badGrid B K n)) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (grid_probability hB K)
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num)).mul_left _)
  have hs := h.tsum_ofReal_ne_top
  simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hs
  refine (ae_eventually_notMem hs).mono fun ω hω => ?_
  exact hω.mono fun n hn i hi => le_of_not_gt fun he =>
    hn (Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr hi,he⟩)

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. Existence of the real pre-Brownian process

On the compact space of paths with values in the extended reals, impose all the
finite-dimensional Gaussian laws as closed conditions on probability measures.
Projectivity realizes each finite subsystem. Applying EReal.toReal coordinatewise
then recovers the real-valued laws. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped NNReal

private def project (I : Finset ℝ≥0) (x : ℝ≥0 → EReal) (i : I) : EReal := x i

private theorem project_continuous (I : Finset ℝ≥0) : Continuous (project I) :=
  continuous_pi fun i => continuous_apply i.val

private def embed (I : Finset ℝ≥0) (x : I → ℝ) (i : I) : EReal := x i

private theorem embed_continuous (I : Finset ℝ≥0) : Continuous (embed I) :=
  continuous_pi fun i => continuous_coe_real_ereal.comp (continuous_apply i)

private def extendPath (J : Finset ℝ≥0) (x : J → ℝ) (t : ℝ≥0) : EReal :=
  if h : t ∈ J then (x ⟨t,h⟩ : EReal) else 0

private theorem extend_continuous (J : Finset ℝ≥0) : Continuous (extendPath J) := by
  refine continuous_pi fun t => ?_
  by_cases ht : t ∈ J
  · simp only [extendPath,dite_eq_left ht]
    exact continuous_coe_real_ereal.comp (continuous_apply (⟨t,ht⟩ : J))
  · simp only [extendPath,dite_eq_right ht]
    exact continuous_const

private theorem project_extend {I J : Finset ℝ≥0} (h : I ⊆ J) :
    project I ∘ extendPath J = embed I ∘ Finset.restrict₂ (π := fun _ => ℝ) h := by
  funext x i
  simp only [Function.comp_apply,project,extendPath,dite_eq_left (h i.prop)]
  rfl

private def marg (I : Finset ℝ≥0) : ProbabilityMeasure (I → ℝ) :=
  ⟨projectiveFamily I, inferInstance⟩

private theorem compact_marginals [MeasurableSpace (ℝ≥0 → EReal)]
    [BorelSpace (ℝ≥0 → EReal)] :
    ∃ P : ProbabilityMeasure (ℝ≥0 → EReal),
      ∀ I : Finset ℝ≥0, P.map (project I) = (marg I).map (embed I) := by
  let C (I : Finset ℝ≥0) : Set (ProbabilityMeasure (ℝ≥0 → EReal)) :=
    {P | P.map (project I) = (marg I).map (embed I)}
  have hc (I) : IsClosed (C I) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (project_continuous I)) continuous_const
  have hf (s : Finset (Finset ℝ≥0)) : (⋂ I ∈ s, C I).Nonempty := by
    let J := s.biUnion id
    refine ⟨(marg J).map (extendPath J),Set.mem_iInter.mpr fun I =>
      Set.mem_iInter.mpr fun hI => ?_⟩
    have h : I ⊆ J := Finset.subset_biUnion_of_mem id hI
    have hr := measurePreserving_restrict_projectiveFamily h
    change ((marg J).map (extendPath J)).map (project I) = (marg I).map (embed I)
    apply ProbabilityMeasure.toMeasure_injective
    change ((projectiveFamily J).map (extendPath J)).map (project I) =
      (projectiveFamily I).map (embed I)
    rw [Measure.map_map (project_continuous I).measurable (extend_continuous J).measurable,
      project_extend h,← Measure.map_map (embed_continuous I).measurable hr.measurable,hr.map_eq]
  obtain ⟨P,hP⟩ := CompactSpace.iInter_nonempty hc hf
  exact ⟨P,Set.mem_iInter.mp hP⟩

theorem pre_exists :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (B t)) ∧ IsPreBrownianReal B P := by
  let m : MeasurableSpace (ℝ≥0 → EReal) := borel _
  let _ : BorelSpace (ℝ≥0 → EReal) := ⟨rfl⟩
  obtain ⟨P,hP⟩ := compact_marginals
  let B := fun (t : ℝ≥0) (x : ℝ≥0 → EReal) => (x t).toReal
  have hm (t) : Measurable (B t) := (continuous_apply t).measurable.ereal_toReal
  refine ⟨ℝ≥0 → EReal, m, P.toMeasure, B, inferInstance, hm, ⟨fun I => ?_⟩⟩
  refine ⟨.of_eval fun i => (hm i.val).aemeasurable,?_⟩
  let f (x : I → EReal) (i : I) := (x i).toReal
  have hf : Measurable f := Measurable.of_eval fun i => (measurable_pi_apply i).ereal_toReal
  have he : f ∘ embed I = id := by
    funext x i
    exact EReal.toReal_coe _
  have hi : P.toMeasure.map (project I) = (projectiveFamily I).map (embed I) :=
    congrArg ProbabilityMeasure.toMeasure (hP I)
  change P.toMeasure.map (f ∘ project I) = projectiveFamily I
  rw [← Measure.map_map hf (project_continuous I).measurable,hi,
    Measure.map_map hf (embed_continuous I).measurable,he,Measure.map_id]

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # Section 5.1. A continuous real Brownian motion

Interpolate the pre-Brownian process on the nested time grids. Set all
paths in a single measurable exceptional set to zero. At each fixed time
the grid samples converge in probability to the original random variable,
so the continuous version has the prescribed finite-dimensional laws. -/
noncomputable section
namespace Slicing.Paper.Motion
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private theorem increment_prob (hB : IsPreBrownianReal B P) (s t : ℝ≥0)
    {ε : ℝ} (he : 0 < ε) :
    P.real {ω | ε ≤ dist (B s ω) (B t ω)} ≤ dist (s:ℝ) (t:ℝ) / ε^2 := by
  let := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hl := hB.hasLaw_sub s t
  have h := meas_ge_le_variance_div_sq (hl.hasGaussianLaw.memLp (by simp)) he
  rw [hl.integral_eq,integral_id_gaussianReal,hl.variance_eq,variance_id_gaussianReal,
    coe_nndist] at h
  have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (div_nonneg dist_nonneg (sq_nonneg _))] at hp
  simp only [measureReal_def,Real.dist_eq,Pi.sub_apply,sub_zero] at hp ⊢
  exact hp

theorem left_in_measure (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    TendstoInMeasure P (fun n => B (left n t)) atTop (B t) := by
  let := (hB.hasLaw_eval 0).isProbabilityMeasure
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε he
  have ht := NNReal.tendsto_coe.mpr (left_tendsto t)
  have hd := (ht.dist (tendsto_const_nhds (x := (t:ℝ)))).div_const (ε^2)
  rw [dist_self,zero_div] at hd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun _ => measureReal_nonneg) (fun n => increment_prob hB (left n t) t he)

theorem continuous_modification (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∃ C : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (C t)) ∧ (∀ ω, C 0 ω = 0) ∧
      (∀ ω, Continuous (fun t => C t ω)) ∧ (∀ t, B t =ᵐ[P] C t) := by
  classical
  let := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hgood := hB.eval_zero_ae_eq_zero.and (ae_grid_bound hB)
  obtain ⟨E,hs,hmE,hE⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  have paths (ω : Ω) : ∃ f : ℝ≥0 → ℝ, Continuous f ∧ f 0 = 0 ∧
      ∀ t, Tendsto (fun n => Eᶜ.indicator (B (left n t)) ω) atTop (𝓝 (f t)) := by
    by_cases hω : ω ∈ E
    · refine ⟨fun _ => 0,continuous_const,rfl,fun t => ?_⟩
      simp only [Set.indicator_of_notMem (show ω ∉ Eᶜ from fun h => h hω)]
      exact tendsto_const_nhds
    · obtain ⟨h₀,hg⟩ := not_not.mp (show ω ∉ {x | ¬ (B 0 x = 0 ∧
          ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, i < K*16^n →
            |B (grid n (i+1)) x - B (grid n i) x| ≤ (1/2:ℝ)^n)} from
          fun h => hω (hs h))
      obtain ⟨f,hf,ht⟩ := extend (fun t => B t ω) hg
      refine ⟨f,hf,?_,fun t => ?_⟩
      · simpa only [grid,Nat.cast_zero,zero_div,h₀] using eq_grid_of_limit (f := fun t => B t ω) (g := f) ht 0 0
      · simp only [Set.indicator_of_mem (show ω ∈ Eᶜ from hω)]
        exact ht t
  choose f hc h₀ ht using paths
  refine ⟨fun t ω => f ω t,?_,h₀,hc,?_⟩
  · intro t
    exact measurable_of_tendsto_metrizable
      (fun n => (hm (left n t)).indicator hmE.compl) (tendsto_pi_nhds.mpr fun ω => ht ω t)
  · intro t
    refine tendstoInMeasure_ae_unique (left_in_measure hB t)
      (tendstoInMeasure_of_tendsto_ae (fun n => (hm (left n t)).aestronglyMeasurable) ?_)
    have ha : ∀ᵐ ω ∂P, ω ∈ Eᶜ := measure_eq_zero_iff_ae_notMem.mp hE
    filter_upwards [ha] with ω hω
    simpa only [Set.indicator_of_mem hω] using ht ω t

theorem exists_brownian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (B t)) ∧ (∀ ω, B 0 ω = 0) ∧
      (∀ ω, Continuous (fun t => B t ω)) ∧ IsBrownianReal B P := by
  obtain ⟨Ω,m,P,B,hp,hm,hB⟩ := pre_exists
  obtain ⟨C,hC,h₀,hc,he⟩ := continuous_modification hB hm
  exact ⟨Ω,m,P,C,hp,hC,h₀,hc,hB.congr he,ae_of_all _ hc⟩

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. Conditional integration for deterministic Brownian increments -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ}

def past (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) (i : Set.Iic s) := B i ω

theorem past_measurable (hm : ∀ t, Measurable (B t)) (s : ℝ≥0) :
    Measurable (past B s) := .of_eval fun i => hm i.val

private theorem increment_full (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (s u : ℝ≥0) {A : Set (Set.Iic s → ℝ)} (hA : MeasurableSet A)
    (hf : Measurable f) (hi : Integrable (fun ω => f (B (s+u) ω)) P) :
    Integrable (fun t : Ω × ℝ => f (B s t.1+Real.sqrt u*t.2)) (P.prod (gaussianReal 0 1)) ∧
    Integrable (fun ω => ∫ z, f (B s ω+z) ∂gaussianReal 0 u) P ∧
      (∫ ω in past B s ⁻¹' A, f (B (s+u) ω) ∂P) =
        ∫ ω in past B s ⁻¹' A, ∫ z, f (B s ω+z) ∂gaussianReal 0 u ∂P := by
  let D (ω : Ω) := B (s+u) ω - B s ω
  let T (ω : Ω) := (past B s ω,D ω)
  let F (x : (Set.Iic s → ℝ) × ℝ) := f (x.1 ⟨s,by simp⟩ + x.2)
  have hp := past_measurable hm s
  have hd : Measurable D := (hm _).sub (hm _)
  have ht : Measurable T := hp.prodMk hd
  have hF : Measurable F := hf.comp
    (((measurable_pi_apply (⟨s,by simp⟩ : Set.Iic s)).comp measurable_fst).add measurable_snd)
  have hFT : F ∘ T = (fun ω => f (B (s+u) ω)) := by
    funext ω
    simp only [Function.comp_apply,F,T,past,D,add_sub_cancel]
  have hiD : IndepFun (past B s) D P :=
    (hB.indepFun_shift s).symm.comp measurable_id (measurable_pi_apply u)
  have hmap : P.map T = (P.map (past B s)).prod (gaussianReal 0 u) := by
    have hD : P.map D = gaussianReal 0 u := ((hB.shift s).hasLaw_eval u).map_eq
    rw [← hD]
    exact hiD.map_prod_eq_prod_map_map hp.aemeasurable hd.aemeasurable
  have hiF : Integrable F ((P.map (past B s)).prod (gaussianReal 0 u)) := by
    rw [← hmap,integrable_map_measure hF.aestronglyMeasurable ht.aemeasurable,hFT]
    exact hi
  refine ⟨?_,?_⟩
  · have hgauss : (gaussianReal 0 1).map (fun z => Real.sqrt u*z) = gaussianReal 0 u := by
      rw [gaussianReal_map_const_mul,mul_zero,mul_one]
      exact congrArg (gaussianReal 0) (NNReal.eq (Real.sq_sqrt u.coe_nonneg))
    have hmul : Measurable (fun z : ℝ => Real.sqrt u*z) := by fun_prop
    rw [← hgauss,Measure.map_prod_map _ _ hp hmul] at hiF
    exact (integrable_map_measure hF.aestronglyMeasurable (hp.prodMap hmul).aemeasurable).mp hiF
  have hif := hiF.integral_prod_left
  refine ⟨(integrable_map_measure hif.aestronglyMeasurable hp.aemeasurable).mp hif,?_⟩
  have hpre : T ⁻¹' (A ×ˢ (Set.univ : Set ℝ)) = past B s ⁻¹' A := by
    ext ω
    simp [T]
  have hset := setIntegral_map (μ := P) (hA.prod (MeasurableSet.univ (α:=ℝ)))
    hF.aestronglyMeasurable ht.aemeasurable
  rw [hpre,hmap,setIntegral_prod F hiF.integrableOn] at hset
  simp only [Measure.restrict_univ] at hset
  rw [setIntegral_map hA hif.aestronglyMeasurable hp.aemeasurable] at hset
  have hft (ω) : F (T ω) = f (B (s+u) ω) := congrFun hFT ω
  simp only [hft] at hset
  exact hset.symm

theorem increment_integrable (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (s u : ℝ≥0) (hf : Continuous f) (hi : Integrable (fun ω => f (B (s+u) ω)) P) :
    Integrable (fun t : Ω × ℝ => f (B s t.1+Real.sqrt u*t.2)) (P.prod (gaussianReal 0 1)) :=
  (increment_full hB hm s u MeasurableSet.univ hf.measurable hi).1

theorem increment_integral_of_measurable (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (s u : ℝ≥0) {A : Set (Set.Iic s → ℝ)} (hA : MeasurableSet A)
    (hf : Measurable f) (hi : Integrable (fun ω => f (B (s+u) ω)) P) :
    Integrable (fun ω => ∫ z, f (B s ω+z) ∂gaussianReal 0 u) P ∧
      (∫ ω in past B s ⁻¹' A, f (B (s+u) ω) ∂P) =
        ∫ ω in past B s ⁻¹' A, ∫ z, f (B s ω+z) ∂gaussianReal 0 u ∂P :=
  (increment_full hB hm s u hA hf hi).2

theorem increment_integral_aux (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (s u : ℝ≥0) {A : Set (Set.Iic s → ℝ)} (hA : MeasurableSet A)
    (hf : Continuous f) (hi : Integrable (fun ω => f (B (s+u) ω)) P) :
    Integrable (fun ω => ∫ z, f (B s ω+z) ∂gaussianReal 0 u) P ∧
      (∫ ω in past B s ⁻¹' A, f (B (s+u) ω) ∂P) =
        ∫ ω in past B s ⁻¹' A, ∫ z, f (B s ω+z) ∂gaussianReal 0 u ∂P :=
  (increment_full hB hm s u hA hf.measurable hi).2

theorem increment_integral_gaussian (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (s u : ℝ≥0) {A : Set (Set.Iic s → ℝ)} (hA : MeasurableSet A)
    (hf : Continuous f) (hi : Integrable (fun ω => f (B (s+u) ω)) P) :
    (∫ ω in past B s ⁻¹' A, f (B (s+u) ω) ∂P) =
      ∫ ω in past B s ⁻¹' A, ∫ z, f (B s ω+z) ∂gaussianReal 0 u ∂P :=
  (increment_integral_aux hB hm s u hA hf hi).2

theorem increment_integral (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (s u : ℝ≥0) {A : Set (Set.Iic s → ℝ)} (hA : MeasurableSet A)
    (hf : Continuous f) (hi : Integrable (fun ω => f (B (s+u) ω)) P) :
    (∫ ω in past B s ⁻¹' A, f (B (s+u) ω) ∂P) =
      ∫ ω in past B s ⁻¹' A, ∫ z, f (B s ω+Real.sqrt u*z) ∂gaussianReal 0 1 ∂P := by
  rw [increment_integral_gaussian hB hm s u hA hf hi]
  have hgauss : (gaussianReal 0 1).map (fun z => Real.sqrt u*z) = gaussianReal 0 u := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    exact congrArg (gaussianReal 0) (NNReal.eq (Real.sq_sqrt u.coe_nonneg))
  rw [← hgauss]
  exact integral_congr_ae (ae_of_all _ fun ω => integral_map (by fun_prop)
    ((hf.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable))

theorem gaussian_pow_integrable (b : ℝ) (u : ℝ≥0) (n : ℕ) :
    Integrable (fun z => z^n) (gaussianReal b u) :=
  integrable_pow_of_mem_interior_integrableExpSet (X:=id) (by simp) n

omit [IsProbabilityMeasure P] in
theorem eval_pow_integrable (hB : IsPreBrownianReal B P) (s : ℝ≥0) (n : ℕ) :
    Integrable (fun ω => (B s ω)^n) P := by
  have hL := hB.hasLaw_eval s
  apply (integrable_map_measure (g:=fun z : ℝ => z^n) (by fun_prop) hL.aemeasurable).mp
  rw [hL.map_eq]
  exact gaussian_pow_integrable _ _ _

private theorem shift_mean (hf : Continuous f) (b : ℝ) (u : ℝ≥0) :
    (∫ z, f (b+z) ∂gaussianReal 0 u) = ∫ z, f z ∂gaussianReal b u := by
  rw [← integral_map (φ:=fun z => b+z) (μ:=gaussianReal 0 u) (by fun_prop)
    hf.measurable.aestronglyMeasurable,gaussianReal_map_const_add,zero_add]

theorem increment_linear (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (s u : ℝ≥0) {A : Set (Set.Iic s → ℝ)} (hA : MeasurableSet A) :
    (∫ ω in past B s ⁻¹' A, B (s+u) ω ∂P) = ∫ ω in past B s ⁻¹' A, B s ω ∂P := by
  refine (increment_integral_gaussian hB hm s u hA (f:=id) continuous_id
    (hB.integrable_eval _)).trans ?_
  exact integral_congr_ae (ae_of_all _ fun ω =>
    (shift_mean continuous_id (B s ω) u).trans integral_id_gaussianReal)

theorem gaussian_sq (b : ℝ) (u : ℝ≥0) :
    (∫ z, z^2 ∂gaussianReal b u) = b^2 + u := by
  have h := variance_eq_sub (memLp_id_gaussianReal' (μ:=b) (v:=u) 2 (by norm_num))
  rw [variance_id_gaussianReal] at h
  simp only [Pi.pow_apply,id_eq,integral_id_gaussianReal] at h
  linarith only [h]

theorem increment_sq (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (s u : ℝ≥0) {A : Set (Set.Iic s → ℝ)} (hA : MeasurableSet A) :
    (∫ ω in past B s ⁻¹' A, (B (s+u) ω)^2 ∂P) =
      (∫ ω in past B s ⁻¹' A, (B s ω)^2 ∂P) + (u:ℝ)*P.real (past B s ⁻¹' A) := by
  have hc : Continuous (fun x : ℝ => x^2) := by fun_prop
  rw [increment_integral_gaussian hB hm s u hA hc (eval_pow_integrable hB _ 2)]
  simp_rw [shift_mean hc,gaussian_sq]
  rw [integral_add (eval_pow_integrable hB s 2).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,mul_comm]

theorem gaussian_four_ge (b : ℝ) (u : ℝ≥0) :
    b^4 ≤ ∫ z, z^4 ∂gaussianReal b u := by
  have hi : Integrable (fun z => z) (gaussianReal b u) := by
    simpa only [pow_one] using gaussian_pow_integrable b u 1
  have hk : Integrable (fun z => (4*b^3)*z) (gaussianReal b u) := hi.const_mul _
  refine le_trans ?_ (integral_mono (hk.sub (integrable_const (3*b^4)))
    (gaussian_pow_integrable b u 4) ?_)
  · simp only [Pi.sub_apply]
    rw [integral_sub hk (integrable_const _),integral_const_mul,integral_id_gaussianReal,
      integral_const,probReal_univ,one_smul]
    exact le_of_eq (by ring)
  · intro z
    change 4*b^3*z-3*b^4 ≤ z^4
    linarith only [mul_nonneg (sq_nonneg (z-b))
      (add_nonneg (sq_nonneg (z+b)) (show 0 ≤ 2*b^2 by positivity))]

theorem increment_four (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (s u : ℝ≥0) {A : Set (Set.Iic s → ℝ)} (hA : MeasurableSet A) :
    (∫ ω in past B s ⁻¹' A, (B s ω)^4 ∂P) ≤
      ∫ ω in past B s ⁻¹' A, (B (s+u) ω)^4 ∂P := by
  have hc : Continuous (fun x : ℝ => x^4) := by fun_prop
  obtain ⟨hi,he⟩ := increment_integral_aux hB hm s u hA hc (eval_pow_integrable hB _ 4)
  rw [he]
  exact integral_mono (eval_pow_integrable hB s 4).integrableOn hi.integrableOn
    (fun ω => (gaussian_four_ge (B s ω) u).trans_eq (shift_mean hc _ _).symm)

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. Sampling at a bounded time rounded up to a finite grid

At step k the sampled value changes by the time increment on {kh < τ}.
The estimate on this event bounds the sampled expectation from below.
The complementary estimate bounds it from above by the endpoint mean.
-/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Filter Topology
open scoped NNReal

section Grid
variable {Ω : Type*} (τ : Ω → ℝ≥0) {h t : ℝ≥0}

def up (h : ℝ≥0) (k : ℕ) (ω : Ω) :=
  min ((k:ℝ≥0)*h) ((⌈τ ω/h⌉₊ : ℝ≥0)*h)

@[simp] theorem up_zero (h : ℝ≥0) (ω : Ω) : up τ h 0 ω = 0 := by simp [up]

theorem up_le (h : ℝ≥0) (k : ℕ) (ω : Ω) : up τ h k ω ≤ (k:ℝ≥0)*h := min_le_left _ _

theorem up_eq (hh : 0 < h) (k : ℕ) (ω : Ω) (hlt : (k:ℝ≥0)*h < τ ω) :
    up τ h k ω = (k:ℝ≥0)*h := by
  apply min_eq_left
  exact mul_le_mul_of_nonneg_right (((lt_div_iff₀ hh).mpr hlt).le.trans
    (Nat.le_ceil _)) hh.le

theorem up_succ (hh : 0 < h) (k : ℕ) (ω : Ω) :
    up τ h (k+1) ω = if (k:ℝ≥0)*h < τ ω then ((k:ℝ≥0)+1)*h else up τ h k ω := by
  split
  next hlt =>
    have hi : k+1 ≤ ⌈τ ω/h⌉₊ := Nat.lt_ceil.mpr ((lt_div_iff₀ hh).mpr hlt)
    rw [up,min_eq_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.le),Nat.cast_succ]
  next hle =>
    have hi : ⌈τ ω/h⌉₊ ≤ k := Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr (le_of_not_gt hle))
    rw [up,up,min_eq_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hi.trans (Nat.le_succ k))) hh.le),
      min_eq_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.le)]

theorem up_mesh_le (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    up τ (t/((n:ℝ≥0)+1)) (n+1) ω ≤ t := by
  refine (up_le τ _ _ _).trans_eq ?_
  rw [Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]

theorem up_tendsto (ht : ∀ ω, τ ω ≤ t) (ω : Ω) :
    Tendsto (fun n : ℕ => up τ (t / ((n:ℝ≥0)+1)) (n+1) ω) atTop (𝓝 (τ ω)) := by
  rcases eq_or_ne t 0 with rfl|hne
  · have hτ := le_antisymm (ht ω) zero_le
    simp [up,hτ]
  have hp : 0 < t := pos_of_ne_zero hne
  have hmesh : Tendsto (fun n : ℕ => t / ((n:ℝ≥0)+1)) atTop (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
      simpa only [Function.comp_def,Nat.cast_succ] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    apply NNReal.tendsto_coe.mp
    simp only [NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_add,NNReal.coe_one,NNReal.coe_zero]
    exact tendsto_const_nhds.div_atTop ha
  have hlim := (tendsto_const_nhds (x := τ ω)).add hmesh
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro n
    refine le_min ?_ ((div_le_iff₀ (by positivity)).mp (Nat.le_ceil _))
    rw [Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]
    exact ht ω
  · intro n
    let r := t / ((n:ℝ≥0)+1)
    have hr : 0 < r := by unfold r; positivity
    refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ τ ω/r by positivity)).le hr.le).trans_eq ?_)
    rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul]


end Grid

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : Ω → ℝ≥0) (X : ℝ≥0 → Ω → ℝ) {h : ℝ≥0}

omit [MeasurableSpace Ω] in
theorem sample_succ (hh : 0 < h) (k : ℕ) :
    (fun ω => X (up τ h (k+1) ω) ω) =
    (fun ω => X (up τ h k ω) ω) +
      {ω | (k:ℝ≥0)*h < τ ω}.indicator (X (((k:ℝ≥0)+1)*h) - X ((k:ℝ≥0)*h)) := by
  funext ω
  simp only [Pi.add_apply,up_succ τ hh]
  by_cases hω : (k:ℝ≥0)*h < τ ω
  · simp only [Set.indicator,Set.mem_ofPred_eq,ite_eq_left hω,up_eq τ hh k ω hω,Pi.sub_apply]
    linarith
  · simp [Set.indicator,hω]

variable (hτ : Measurable τ) (hi : ∀ s, Integrable (X s) P)
    (hgt : ∀ s r, s ≤ r → (∫ ω in {ω | s < τ ω}, X s ω ∂P) ≤
      ∫ ω in {ω | s < τ ω}, X r ω ∂P)
    (hle : ∀ s r, s ≤ r → (∫ ω in {ω | τ ω ≤ s}, X s ω ∂P) ≤
      ∫ ω in {ω | τ ω ≤ s}, X r ω ∂P)

include hτ hi in
theorem sample_step (hh : 0 < h) (k : ℕ) (hk : Integrable (fun ω => X (up τ h k ω) ω) P) :
    Integrable (fun ω => X (up τ h (k+1) ω) ω) P ∧
    (∫ ω, X (up τ h (k+1) ω) ω ∂P) =
      (∫ ω, X (up τ h k ω) ω ∂P) +
      ((∫ ω in {ω | (k:ℝ≥0)*h < τ ω}, X (((k:ℝ≥0)+1)*h) ω ∂P) -
       (∫ ω in {ω | (k:ℝ≥0)*h < τ ω}, X ((k:ℝ≥0)*h) ω ∂P)) := by
  have hA : MeasurableSet {ω | (k:ℝ≥0)*h < τ ω} := measurableSet_lt measurable_const hτ
  have hd := ((hi (((k:ℝ≥0)+1)*h)).sub (hi ((k:ℝ≥0)*h))).indicator hA
  refine ⟨by rw [sample_succ τ X hh]; exact hk.add hd,?_⟩
  refine (congrArg (fun f : Ω → ℝ => ∫ ω, f ω ∂P) (sample_succ τ X hh k)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hk hd,integral_indicator hA]
  simp only [Pi.sub_apply]
  rw [integral_sub (hi _).integrableOn (hi _).integrableOn]


include hτ hi hgt in
theorem sample_lower (hh : 0 < h) (k : ℕ) :
    Integrable (fun ω => X (up τ h k ω) ω) P ∧
    (∫ ω, X 0 ω ∂P) ≤ (∫ ω, X (up τ h k ω) ω ∂P) := by
  induction k with
  | zero =>
    simp only [up_zero]
    exact ⟨hi _,le_rfl⟩
  | succ k ih =>
    obtain ⟨hk,he⟩ := sample_step P τ X hτ hi hh k ih.1
    refine ⟨hk,he.symm ▸ ?_⟩
    exact ih.2.trans (le_add_of_nonneg_right (sub_nonneg.mpr (hgt _ _
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le))))

include hτ hi hle in
theorem sample_upper (hh : 0 < h) (k : ℕ) :
    Integrable (fun ω => X (up τ h k ω) ω) P ∧
    (∫ ω, X (up τ h k ω) ω ∂P) ≤ (∫ ω, X ((k:ℝ≥0)*h) ω ∂P) := by
  induction k with
  | zero =>
    simp only [up_zero,Nat.cast_zero,zero_mul]
    exact ⟨hi _,le_rfl⟩
  | succ k ih =>
    obtain ⟨hk,he⟩ := sample_step P τ X hτ hi hh k ih.1
    let s := (k:ℝ≥0)*h
    let r := ((k:ℝ≥0)+1)*h
    have hA : MeasurableSet {ω | s < τ ω} := measurableSet_lt measurable_const hτ
    have hs : s ≤ r := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le
    have hc : {ω | s < τ ω}ᶜ = {ω | τ ω ≤ s} := by ext; simp
    have h₁ := integral_add_compl hA (hi s)
    have h₂ := integral_add_compl hA (hi r)
    rw [hc] at h₁ h₂
    refine ⟨hk,?_⟩
    rw [he,Nat.cast_succ]
    unfold r s at *
    linarith only [ih.2,h₁,h₂,hle _ _ hs]

include hτ hi hgt hle in
theorem sample (hh : 0 < h) (k : ℕ) :
    Integrable (fun ω => X (up τ h k ω) ω) P ∧
    (∫ ω, X 0 ω ∂P) ≤ (∫ ω, X (up τ h k ω) ω ∂P) ∧
    (∫ ω, X (up τ h k ω) ω ∂P) ≤ (∫ ω, X ((k:ℝ≥0)*h) ω ∂P) := by
  obtain ⟨hk,hl⟩ := sample_lower P τ X hτ hi hgt hh k
  exact ⟨hk,hl,(sample_upper P τ X hτ hi hle hh k).2⟩

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 10. Bounded vertical exit times

For a continuous trajectory the event of survival through s is a
measurable event of evaluations up to s. On the compact interval
the distance to the boundary has a positive minimum precisely on
survival. Countably many evaluations detect each fixed lower bound. -/
noncomputable section
namespace Slicing.Paper.Motion
open Set MeasureTheory TopologicalSpace
open scoped NNReal
variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {a m : ℝ} {s t : ℝ≥0} {ω : Ω}

/-- First exit from (0,m), stopped at the deterministic horizon t. -/
def hit (B : ℝ≥0 → Ω → ℝ) (a m : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sInf (insert t {s | a + B s ω ∉ Ioo 0 m})

theorem hit_le (B : ℝ≥0 → Ω → ℝ) (a m : ℝ) (t : ℝ≥0) (ω : Ω) :
    hit B a m t ω ≤ t :=
  csInf_le (OrderBot.bddBelow _) (mem_insert _ _)

theorem hit_le_of_outside (h : a + B s ω ∉ Ioo 0 m) (t : ℝ≥0) :
    hit B a m t ω ≤ s :=
  csInf_le (OrderBot.bddBelow _) (mem_insert_of_mem t h)

theorem before_hit (h : s < hit B a m t ω) : a + B s ω ∈ Ioo 0 m :=
  by_contra fun hn => h.not_ge (hit_le_of_outside hn t)

theorem hit_min (B : ℝ≥0 → Ω → ℝ) (a m : ℝ) (h : s ≤ t) (ω : Ω) :
    hit B a m s ω = min s (hit B a m t ω) := by
  apply le_antisymm
  · refine le_min (hit_le B a m s ω) (le_csInf (insert_nonempty _ _) ?_)
    intro u hu
    rcases mem_insert_iff.mp hu with rfl|hu
    · exact (hit_le B a m s ω).trans h
    · exact hit_le_of_outside hu s
  · refine le_csInf (insert_nonempty _ _) ?_
    intro u hu
    rcases mem_insert_iff.mp hu with rfl|hu
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hit_le_of_outside hu t)

theorem hit_outside (hc : ∀ ω, Continuous (fun s => B s ω)) (h : hit B a m t ω < t) :
    a + B (hit B a m t ω) ω ∉ Ioo 0 m := by
  have hcl : IsClosed (insert t {s | a + B s ω ∉ Ioo 0 m}) := by
    rw [← singleton_union]
    exact isClosed_singleton.union
      (isOpen_Ioo.isClosed_compl.preimage (continuous_const.add (hc ω)))
  have hm := hcl.csInf_mem (insert_nonempty _ _) (OrderBot.bddBelow _)
  exact (mem_insert_iff.mp hm).resolve_left h.ne

theorem hit_inside (h0 : ∀ ω, B 0 ω = 0) (hc : ∀ ω, Continuous (fun s => B s ω))
    (ha : 0 < a) (ham : a < m) (t : ℝ≥0) (ω : Ω) :
    a + B (hit B a m t ω) ω ∈ Icc 0 m := by
  by_cases hz : hit B a m t ω = 0
  · rw [hz,h0,add_zero]
    exact ⟨ha.le,ham.le⟩
  have hi : (Iio (hit B a m t ω)).Nonempty :=
    ⟨0,show (0 : ℝ≥0) < hit B a m t ω from lt_of_le_of_ne bot_le (Ne.symm hz)⟩
  have hcl : IsClosed {s | a + B s ω ∈ Icc 0 m} :=
    isClosed_Icc.preimage (continuous_const.add (hc ω))
  have hs : closure (Iio (hit B a m t ω)) ⊆ {s | a + B s ω ∈ Icc 0 m} :=
    closure_minimal (fun _ h => Ioo_subset_Icc_self (before_hit h)) hcl
  rw [closure_Iio' hi] at hs
  exact hs (mem_Iic.mpr le_rfl)

theorem hit_boundary (h0 : ∀ ω, B 0 ω = 0) (hc : ∀ ω, Continuous (fun s => B s ω))
    (ha : 0 < a) (ham : a < m) (h : hit B a m t ω < t) :
    a + B (hit B a m t ω) ω = 0 ∨ a + B (hit B a m t ω) ω = m := by
  obtain ⟨hl,hu⟩ := hit_inside h0 hc ha ham t ω
  by_cases he : a + B (hit B a m t ω) ω = 0
  · exact Or.inl he
  · exact Or.inr (le_antisymm hu (le_of_not_gt fun h' =>
      hit_outside hc h ⟨lt_of_le_of_ne hl (Ne.symm he),h'⟩))

theorem lt_hit_iff (hc : ∀ ω, Continuous (fun s => B s ω)) :
    s < hit B a m t ω ↔ s < t ∧ ∀ i ≤ s, a + B i ω ∈ Ioo 0 m := by
  refine ⟨fun h => ⟨h.trans_le (hit_le _ _ _ _ _),fun i hi => before_hit (hi.trans_lt h)⟩,?_⟩
  rintro ⟨hst,h⟩
  exact lt_of_not_ge fun hn => hit_outside hc (hn.trans_lt hst) (h _ hn)

private def survivalSet (a m : ℝ) (s : ℝ≥0) : Set (Iic s → ℝ) :=
  ⋃ n : ℕ, ⋂ j : ℕ, {v | 1/((n:ℝ)+1) ≤
    min (a + v (denseSeq (Iic s) j)) (m - (a + v (denseSeq (Iic s) j)))}

private theorem survival_measurable (a m : ℝ) (s : ℝ≥0) :
    MeasurableSet (survivalSet a m s) := by
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun j => ?_
  exact measurableSet_le measurable_const (by fun_prop)

private theorem survival_iff (v : Iic s → ℝ) (hv : Continuous v) :
    v ∈ survivalSet a m s ↔ ∀ i : Iic s, a + v i ∈ Ioo 0 m := by
  let f := fun i => min (a + v i) (m - (a + v i))
  have hf : Continuous f := by unfold f; fun_prop
  have hpos (i) : 0 < f i ↔ a + v i ∈ Ioo 0 m := by
    simp [f,lt_min_iff,sub_pos]
  rw [survivalSet,mem_iUnion]
  constructor
  · rintro ⟨n,h⟩ i
    have h₁ : 1/((n:ℝ)+1) ≤ f i :=
      (denseRange_denseSeq (Iic s)).induction_on
        (p := fun b => 1/((n:ℝ)+1) ≤ f b) i (isClosed_le continuous_const hf)
        (fun j => mem_iInter.mp h j)
    exact (hpos i).mp (lt_of_lt_of_le (by positivity) h₁)
  · intro h
    have hi : IsCompact (Iic s) := by rw [← Icc_bot]; exact isCompact_Icc
    let : CompactSpace (Iic s) := isCompact_iff_compactSpace.mp hi
    obtain ⟨ε,hε,he⟩ := isCompact_univ.exists_forall_le' hf.continuousOn
      (fun i _ => (hpos i).mpr (h i))
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    exact ⟨n,mem_iInter.mpr fun j => hn.le.trans (he (denseSeq (Iic s) j) (mem_univ _))⟩

/-- The event of continuing beyond s is a measurable set of just the
past evaluations, in the product sigma algebra on the whole past. -/
theorem hit_past (hc : ∀ ω, Continuous (fun t => B t ω)) (a m : ℝ) (t s : ℝ≥0) :
    ∃ A : Set (Iic s → ℝ), MeasurableSet A ∧
      {ω | s < hit B a m t ω} = (fun ω (i : Iic s) => B i ω) ⁻¹' A := by
  by_cases h : s < t
  · refine ⟨survivalSet a m s,survival_measurable a m s,?_⟩
    ext ω
    rw [mem_ofPred_eq,lt_hit_iff hc,mem_preimage,
      survival_iff (fun i : Iic s => B i ω) ((hc ω).comp continuous_subtype_val)]
    exact ⟨fun he i => he.2 i i.property,fun he => ⟨h,fun i hi => he ⟨i,hi⟩⟩⟩
  · refine ⟨∅,MeasurableSet.empty,?_⟩
    ext ω
    simp [lt_hit_iff hc,h]

theorem hit_measurable [MeasurableSpace Ω] (hc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ t, Measurable (B t)) (a m : ℝ) (t : ℝ≥0) : Measurable (hit B a m t) := by
  refine measurable_of_Ioi fun s => ?_
  obtain ⟨A,hA,he⟩ := hit_past hc a m t s
  change MeasurableSet {ω | s < hit B a m t ω}
  rw [he]
  exact (measurable_pi_iff.mpr fun i : Iic s => hB i) hA

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 10. Vertical Brownian motion with measurable coordinates -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The Brownian paths are continuous everywhere, after modification. -/
structure Driver (P : Measure Ω) where
  B : ℝ≥0 → Ω → ℝ
  meas : ∀ t, Measurable (B t)
  zero : ∀ ω, B 0 ω = 0
  cont : ∀ ω, Continuous (fun t => B t ω)
  pre : IsPreBrownianReal B P

theorem exists_driver :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ Nonempty (Driver P) := by
  obtain ⟨Ω,m,P,B,hp,hm,h₀,hc,hB⟩ := exists_brownian
  exact ⟨Ω,m,P,hp,⟨B,hm,h₀,hc,hB.toIsPreBrownianReal⟩⟩

namespace Driver
variable (b : Driver P)

def Sub (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ (s u : ℝ≥0) (A : Set (Set.Iic s → ℝ)), MeasurableSet A →
    (∫ ω in past b.B s ⁻¹' A, X s ω ∂P) ≤ ∫ ω in past b.B s ⁻¹' A, X (s+u) ω ∂P

def stop (a m : ℝ) (t : ℝ≥0) := hit b.B a m t

theorem stop_meas (a m : ℝ) (t : ℝ≥0) : Measurable (b.stop a m t) :=
  hit_measurable b.cont b.meas a m t

theorem stop_le (a m : ℝ) (t : ℝ≥0) (ω : Ω) : b.stop a m t ω ≤ t :=
  hit_le _ _ _ _ _

def rounded (a m : ℝ) (t : ℝ≥0) (n : ℕ) :=
  up (b.stop a m t) (t / ((n:ℝ≥0)+1)) (n+1)

theorem rounded_bound (a m : ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : b.rounded a m t n ω ≤ t :=
  up_mesh_le _ _ _ _

theorem rounded_tendsto (a m : ℝ) (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun n => b.rounded a m t n ω) atTop (𝓝 (b.stop a m t ω)) :=
  up_tendsto _ (b.stop_le a m t) ω

variable [IsProbabilityMeasure P]

theorem rounded_mean (a m : ℝ) {t : ℝ≥0} (ht : 0 < t) (X : ℝ≥0 → Ω → ℝ)
    (hi : ∀ s, Integrable (X s) P) (h : b.Sub X) (n : ℕ) :
    Integrable (fun ω => X (b.rounded a m t n ω) ω) P ∧
    (∫ ω, X 0 ω ∂P) ≤ (∫ ω, X (b.rounded a m t n ω) ω ∂P) ∧
    (∫ ω, X (b.rounded a m t n ω) ω ∂P) ≤ ∫ ω, X t ω ∂P := by
  have hr : t = (((n+1:ℕ):ℝ≥0))*(t/((n:ℝ≥0)+1)) := by
    rw [Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]
  suffices ∀ k : ℕ, Integrable (fun ω => X (up (b.stop a m t) (t/((n:ℝ≥0)+1)) k ω) ω) P ∧
      (∫ ω, X 0 ω ∂P) ≤ (∫ ω, X (up (b.stop a m t) (t/((n:ℝ≥0)+1)) k ω) ω ∂P) ∧
      (∫ ω, X (up (b.stop a m t) (t/((n:ℝ≥0)+1)) k ω) ω ∂P) ≤
        ∫ ω, X ((k:ℝ≥0)*(t/((n:ℝ≥0)+1))) ω ∂P by
    exact ⟨(this (n+1)).1,(this (n+1)).2.1,(this (n+1)).2.2.trans_eq
      (congrArg (fun s => ∫ ω, X s ω ∂P) hr.symm)⟩
  apply sample P _ X (b.stop_meas a m t) hi _ _ (by positivity)
  · intro s r hsr
    obtain ⟨A,hA,he⟩ := hit_past b.cont a m t s
    change {ω | s < b.stop a m t ω} = past b.B s ⁻¹' A at he
    rw [he]
    simpa only [add_tsub_cancel_of_le hsr] using h s (r-s) A hA
  · intro s r hsr
    obtain ⟨A,hA,he⟩ := hit_past b.cont a m t s
    change {ω | s < b.stop a m t ω} = past b.B s ⁻¹' A at he
    have he' : {ω | b.stop a m t ω ≤ s} = past b.B s ⁻¹' Aᶜ := by
      rw [Set.preimage_compl,← he]
      ext ω
      simp
    rw [he']
    simpa only [add_tsub_cancel_of_le hsr] using h s (r-s) Aᶜ hA.compl

theorem fourth : b.Sub (fun t ω => (b.B t ω)^4) :=
  fun s u _ hA => increment_four b.pre b.meas s u hA

end Driver
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 10. Taking limits of stopped expectations

A common second moment bound implies uniform integrability via
|X| 1_{|X|≥R} ≤ X²/R. Vitali convergence then gives the limit in L¹. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {C : ℝ}

theorem uniform_of_second (hi : ∀ n, Integrable (X n) P)
    (hi₂ : ∀ n, Integrable (fun w => X n w ^ 2) P)
    (hu : ∀ n, (∫ w, X n w ^ 2 ∂P) ≤ C) : UniformIntegrable X 1 P := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hi n).aestronglyMeasurable) ?_
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨0,fun _ => htop.symm ▸ le_top⟩
  have hp := ENNReal.toReal_pos hε.ne' htop
  let R : ℝ≥0 := ⟨(|C|+1)/ε.toReal, by positivity⟩
  have hr : 0 < (R : ℝ) := by change 0 < (|C|+1)/ε.toReal; positivity
  refine ⟨R,fun n => ?_⟩
  let s := {w | R ≤ ‖X n w‖₊}
  have hs : NullMeasurableSet s P :=
    nullMeasurableSet_le aemeasurable_const (hi n).aestronglyMeasurable.nnnorm.aemeasurable
  have h (w) : ‖s.indicator (X n) w‖ ≤ (X n w)^2/(R:ℝ) := by
    by_cases hw : w ∈ s
    · rw [Set.indicator_of_mem hw,le_div_iff₀ hr]
      have hm : (R:ℝ) ≤ ‖X n w‖ := NNReal.coe_le_coe.mpr hw
      refine (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_eq ?_
      rw [← sq, Real.norm_eq_abs,sq_abs]
    · rw [Set.indicator_of_notMem hw,norm_zero]
      exact div_nonneg (sq_nonneg _) hr.le
  have hn (w) : 0 ≤ (X n w)^2/(R:ℝ) := div_nonneg (sq_nonneg _) hr.le
  refine (eLpNorm_mono_real ((hi n).aestronglyMeasurable.indicator₀ hs) h).trans ?_
  have hi' := (hi₂ n).div_const (R:ℝ)
  rw [eLpNorm_one_eq_lintegral_enorm hi'.aestronglyMeasurable]
  simp_rw [Real.enorm_of_nonneg (hn _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn),integral_div]
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal htop)
  rw [div_le_iff₀ hr,show ε.toReal*(R:ℝ) = |C|+1 by
    exact mul_div_cancel₀ _ hp.ne']
  exact (hu n).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

theorem mean_limit (hi : ∀ n, Integrable (X n) P)
    (hi₂ : ∀ n, Integrable (fun w => X n w ^ 2) P)
    (hu : ∀ n, (∫ w, X n w ^ 2 ∂P) ≤ C)
    (ht : ∀ w, Tendsto (fun n => X n w) atTop (𝓝 (Y w))) :
    Integrable Y P ∧ Tendsto (fun n => ∫ w, X n w ∂P) atTop (𝓝 (∫ w, Y w ∂P)) := by
  have h := uniform_of_second hi hi₂ hu
  have ht' := ae_of_all P ht
  have hy := h.integrable_of_ae_tendsto ht'
  exact ⟨hy,tendsto_integral_of_L1' Y (Eventually.of_forall hi)
    (tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => (hi n).aestronglyMeasurable) (memLp_one_iff_integrable.mpr hy)
      h.unifIntegrable ht')⟩

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 10. Optional sampling before the bounded exit time

Grid approximations converge pathwise. The sampled fourth moment at each
grid size is bounded by the fourth moment at the deterministic horizon.
This gives convergence in L¹ for any process of quadratic growth. -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {X : ℝ≥0 → Ω → ℝ}

private theorem growth_sq {C t u y x : ℝ} (hc : 0 ≤ C) (_hu : 0 ≤ u)
    (hut : u ≤ t) (hx : |x| ≤ C*(1+u+y^2)) :
    x^2 ≤ 2*C^2*((1+t)^2+y^4) := by
  have hx' := hx.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hut) le_rfl) hc)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg x) hx' 2).trans ?_
  rw [mul_pow,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (1+t-y^2)]) (sq_nonneg _)

theorem optional (a m : ℝ) (t : ℝ≥0)
    (hi : ∀ s, Integrable (X s) P) (hs : b.Sub X)
    (hc : ∀ ω, Continuous (fun s => X s ω))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s ω, |X s ω| ≤ C*(1+(s:ℝ)+(b.B s ω)^2)) :
    Integrable (fun ω => X (b.stop a m t ω) ω) P ∧
      (∫ ω, X 0 ω ∂P) ≤ ∫ ω, X (b.stop a m t ω) ω ∂P := by
  rcases eq_or_ne t 0 with rfl|ht
  · have hz (ω) : b.stop a m 0 ω = 0 := le_antisymm (b.stop_le a m 0 ω) zero_le
    simp only [hz]
    exact ⟨hi _,le_rfl⟩
  have ht' : 0 < t := pos_of_ne_zero ht
  let T := b.rounded a m t
  let Y (n : ℕ) (ω : Ω) := X (T n ω) ω
  let F (n : ℕ) (ω : Ω) := (b.B (T n ω) ω)^4
  have h₁ := b.rounded_mean a m ht' _ hi hs
  have h₄ := b.rounded_mean a m ht' _ (fun s => eval_pow_integrable b.pre s 4) b.fourth
  let M := 2*C^2*((1+(t:ℝ))^2 + ∫ ω, (b.B t ω)^4 ∂P)
  have hiY (n : ℕ) : Integrable (Y n) P := (h₁ n).1
  have hsq (n : ℕ) : Integrable (fun ω => (Y n ω)^2) P ∧
      (∫ ω, (Y n ω)^2 ∂P) ≤ M := by
    have hiF : Integrable (F n) P := (h₄ n).1
    have hiG : Integrable (fun ω => 2*C^2*((1+(t:ℝ))^2 + F n ω)) P :=
      ((integrable_const _).add hiF).const_mul _
    have hg (ω : Ω) : (Y n ω)^2 ≤ 2*C^2*((1+(t:ℝ))^2 + F n ω) :=
      growth_sq hC (T n ω).coe_nonneg (NNReal.coe_le_coe.mpr (b.rounded_bound a m t n ω))
        (hb _ _)
    have hii : Integrable (fun ω => (Y n ω)^2) P :=
      hiG.mono_nonneg ((hiY n).aestronglyMeasurable.pow 2)
        (ae_of_all P (fun _ => sq_nonneg _)) (ae_of_all P hg)
    refine ⟨hii,(integral_mono hii hiG hg).trans ?_⟩
    rw [integral_const_mul,integral_add (integrable_const _) hiF,integral_const,probReal_univ,
      one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (h₄ n).2.2) (by positivity)
  have htY (ω) : Tendsto (fun n => Y n ω) atTop (𝓝 (X (b.stop a m t ω) ω)) :=
    ((hc ω).tendsto _).comp (b.rounded_tendsto a m t ω)
  obtain ⟨hi',hl⟩ := mean_limit hiY (fun n => (hsq n).1) (fun n => (hsq n).2) htY
  exact ⟨hi',ge_of_tendsto hl (Eventually.of_forall fun n => (h₁ n).2.1)⟩

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §5.1. First and second moments at the bounded stopping time -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {X : ℝ≥0 → Ω → ℝ}

/-- The two signs of a martingale give equality in bounded optional sampling. -/
theorem optional_eq (a m : ℝ) (t : ℝ≥0)
    (hi : ∀ s, Integrable (X s) P)
    (hs : ∀ (s u : ℝ≥0) (A : Set (Set.Iic s → ℝ)), MeasurableSet A →
      (∫ ω in past b.B s ⁻¹' A, X (s+u) ω ∂P) = ∫ ω in past b.B s ⁻¹' A, X s ω ∂P)
    (hc : ∀ ω, Continuous (fun s => X s ω))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s ω, |X s ω| ≤ C*(1+(s:ℝ)+(b.B s ω)^2)) :
    Integrable (fun ω => X (b.stop a m t ω) ω) P ∧
      (∫ ω, X (b.stop a m t ω) ω ∂P) = ∫ ω, X 0 ω ∂P := by
  have hsub : b.Sub X := fun s u A hA => (hs s u A hA).ge
  have hneg : b.Sub (fun s ω => -X s ω) := by
    intro s u A hA
    rw [integral_neg,integral_neg,hs s u A hA]
  obtain ⟨hi',hl⟩ := b.optional a m t hi hsub hc hC hb
  have hu := (b.optional a m t (fun s => (hi s).neg) hneg (fun ω => (hc ω).neg) hC
    (fun s ω => by simpa only [Pi.neg_apply,abs_neg] using hb s ω)).2
  simp only [Pi.neg_apply,integral_neg,neg_le_neg_iff] at hu
  exact ⟨hi',le_antisymm hu hl⟩

theorem stop_integrable (a m : ℝ) (t : ℝ≥0) :
    Integrable (fun ω => (b.stop a m t ω : ℝ)) P := by
  refine Integrable.of_bound (NNReal.continuous_coe.measurable.comp
    (b.stop_meas a m t)).aestronglyMeasurable t (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]
  exact NNReal.coe_le_coe.mpr (b.stop_le a m t ω)

private theorem first (a m : ℝ) (t : ℝ≥0) :
    Integrable (fun ω => b.B (b.stop a m t ω) ω) P ∧
      (∫ ω, b.B (b.stop a m t ω) ω ∂P) = 0 := by
  have hb (s : ℝ≥0) (ω : Ω) : |b.B s ω| ≤ 1*(1+(s:ℝ)+(b.B s ω)^2) := by
    apply abs_le.mpr
    constructor
    · linarith only [s.coe_nonneg,sq_nonneg (b.B s ω + 1/2)]
    · linarith only [s.coe_nonneg,sq_nonneg (b.B s ω - 1/2)]
  have h := b.optional_eq a m t (X:=b.B) b.pre.integrable_eval
    (fun s u _ hA => increment_linear b.pre b.meas s u hA) b.cont zero_le_one hb
  simpa only [b.zero,integral_zero] using h

theorem stop_B_integrable (a m : ℝ) (t : ℝ≥0) :
    Integrable (fun ω => b.B (b.stop a m t ω) ω) P :=
  (b.first a m t).1

theorem stop_mean (a m : ℝ) (t : ℝ≥0) :
    (∫ ω, b.B (b.stop a m t ω) ω ∂P) = 0 :=
  (b.first a m t).2

private theorem second (a m : ℝ) (t : ℝ≥0) :
    Integrable (fun ω => (b.B (b.stop a m t ω) ω)^2) P ∧
      (∫ ω, (b.B (b.stop a m t ω) ω)^2 ∂P) = ∫ ω, (b.stop a m t ω : ℝ) ∂P := by
  let Y (s : ℝ≥0) (ω : Ω) := (b.B s ω)^2-(s:ℝ)
  have hi (s) : Integrable (Y s) P :=
    (eval_pow_integrable b.pre s 2).sub (integrable_const _)
  have hs (s u : ℝ≥0) (A : Set (Set.Iic s → ℝ)) (hA : MeasurableSet A) :
      (∫ ω in past b.B s ⁻¹' A, Y (s+u) ω ∂P) = ∫ ω in past b.B s ⁻¹' A, Y s ω ∂P := by
    unfold Y
    rw [integral_sub (eval_pow_integrable b.pre (s+u) 2).integrableOn (integrable_const _),
      integral_sub (eval_pow_integrable b.pre s 2).integrableOn (integrable_const _),
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
      increment_sq b.pre b.meas s u hA,NNReal.coe_add]
    ring
  have hc (ω) : Continuous (fun s => Y s ω) :=
    ((b.cont ω).pow 2).sub NNReal.continuous_coe
  have hb (s : ℝ≥0) (ω : Ω) : |Y s ω| ≤ 1*(1+(s:ℝ)+(b.B s ω)^2) := by
    unfold Y
    apply abs_le.mpr
    constructor <;> linarith only [s.coe_nonneg,sq_nonneg (b.B s ω)]
  obtain ⟨hi',he⟩ := b.optional_eq a m t hi hs hc zero_le_one hb
  have ht := b.stop_integrable a m t
  have hi₂ : Integrable (fun ω => (b.B (b.stop a m t ω) ω)^2) P := by
    exact (hi'.add ht).congr (ae_of_all _ fun ω => sub_add_cancel _ _)
  simp only [Y,b.zero,NNReal.coe_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    sub_zero,integral_zero] at he
  rw [integral_sub hi₂ ht,sub_eq_zero] at he
  exact ⟨hi₂,he⟩

theorem stop_sq_integrable (a m : ℝ) (t : ℝ≥0) :
    Integrable (fun ω => (b.B (b.stop a m t ω) ω)^2) P :=
  (b.second a m t).1

theorem stop_sq_mean (a m : ℝ) (t : ℝ≥0) :
    (∫ ω, (b.B (b.stop a m t ω) ω)^2 ∂P) = ∫ ω, (b.stop a m t ω : ℝ) ∂P :=
  (b.second a m t).2

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §5.1. Exponential tail of the bounded vertical exit time

On each interval of length m² the final point must lie in a fixed interval
of width m. The conditional density is at most 1/(2m). -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {m : ℝ}

theorem gaussian_interval_half (x : ℝ) (hm : 0 < m) :
    (gaussianReal 0 (m.toNNReal^2)).real {z | x+z ∈ Ioo 0 m} ≤ 1/2 := by
  have hu : m.toNNReal^2 ≠ 0 := by positivity
  have he : {z | x+z ∈ Ioo 0 m} = Ioo (-x) (m-x) := by
    ext z
    simp only [mem_ofPred_eq,mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hp : 2*m ≤ Real.sqrt (2 * Real.pi * (m.toNNReal^2 : ℝ≥0)) := by
    rw [NNReal.coe_pow,Real.coe_toNNReal _ hm.le]
    have hs : (2*m)^2 ≤ 2*Real.pi*m^2 := by
      linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg m),sq_nonneg m]
    exact (Real.sqrt_sq (by positivity : 0 ≤ 2*m)).symm.trans_le (Real.sqrt_le_sqrt hs)
  have hd (z) : gaussianPDFReal 0 (m.toNNReal^2) z ≤ (2*m)⁻¹ := by
    rw [gaussianPDFReal_def]
    refine le_trans (mul_le_of_le_one_right (by positivity) ?_) (inv_anti₀ (by positivity) hp)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [he,measureReal_def,gaussianReal_apply_eq_integral 0 hu,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine (integral_mono (integrable_gaussianPDFReal _ _).integrableOn
    (integrableOn_const measure_Ioo_lt_top.ne) hd).trans ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,show m-x - -x = m by ring,max_eq_left hm.le]
  exact le_of_eq (by field_simp)

theorem survival_step (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun s => B s ω)) (a : ℝ) (hmpos : 0 < m) (t s : ℝ≥0) :
    P.real {ω | s + m.toNNReal^2 < hit B a m t ω} ≤
      P.real {ω | s < hit B a m t ω} * (1/2:ℝ) := by
  let u := m.toNNReal^2
  let W := {x : ℝ | a+x ∈ Ioo 0 m}
  let f : ℝ → ℝ := W.indicator 1
  obtain ⟨A,hA,hE⟩ := hit_past hc a m t s
  change {ω | s < hit B a m t ω} = past B s ⁻¹' A at hE
  have hW : MeasurableSet W := measurableSet_Ioo.preimage (measurable_const.add measurable_id)
  have hf : Measurable f := measurable_one.indicator hW
  have hW' := hW.preimage (hm (s+u))
  have hpre (ω) : f (B (s+u) ω) =
      (B (s+u) ⁻¹' W).indicator (1 : Ω → ℝ) ω := by
    exact (indicator_comp_right (B (s+u)) (s:=W) (g:= (1 : ℝ → ℝ)) (x:=ω)).symm
  have hi : Integrable (fun ω => f (B (s+u) ω)) P := by
    simp_rw [hpre]
    exact (integrable_const (1:ℝ)).indicator hW'
  obtain ⟨hi',hcond⟩ := increment_integral_of_measurable hB hm s u hA hf hi
  have hbound (ω) : (∫ z, f (B s ω+z) ∂gaussianReal 0 u) ≤ 1/2 := by
    let g := fun z => B s ω + z
    have he (z) : f (B s ω+z) = (g ⁻¹' W).indicator (1 : ℝ → ℝ) z :=
      (indicator_comp_right g (s:=W) (g:= (1 : ℝ → ℝ)) (x:=z)).symm
    have hs : g ⁻¹' W = {z | (a+B s ω)+z ∈ Ioo 0 m} := by
      ext z
      simp only [mem_preimage,g,W,mem_ofPred_eq,add_assoc]
    simp_rw [he]
    rw [integral_indicator_one (hW.preimage (show Measurable g by unfold g; fun_prop)),hs]
    exact gaussian_interval_half _ hmpos
  have hsub : {ω | s+u < hit B a m t ω} ⊆ B (s+u) ⁻¹' W ∩ (past B s ⁻¹' A) := by
    rw [← hE]
    intro ω hω
    exact ⟨before_hit hω,lt_of_le_of_lt (le_add_of_nonneg_right (show 0 ≤ u from bot_le)) hω⟩
  rw [hE]
  refine (measureReal_mono hsub).trans ?_
  rw [← measureReal_restrict_apply hW',← integral_indicator_one hW']
  simp_rw [← hpre]
  rw [hcond]
  exact (integral_mono hi'.integrableOn (integrable_const _) hbound).trans_eq
    (by rw [setIntegral_const,smul_eq_mul])

theorem survival (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun s => B s ω)) (a : ℝ) (hmpos : 0 < m) (t : ℝ≥0) (k : ℕ) :
    P.real {ω | (k:ℝ≥0)*m.toNNReal^2 < hit B a m t ω} ≤ (1/2:ℝ)^k := by
  induction k with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact (survival_step hB hm hc a hmpos t _).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num))

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. First exit without a finite horizon -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (b : Driver P)
    {a m : ℝ} {ω : Ω}

def exitSet (a m : ℝ) (ω : Ω) : Set ℝ≥0 := {s | a + b.B s ω ∉ Ioo 0 m}

/-- The exceptional paths that never exit are assigned time zero. -/
def duration (a m : ℝ) (ω : Ω) : ℝ≥0 :=
  if (b.exitSet a m ω).Nonempty then sInf (b.exitSet a m ω) else 0

theorem stop_min_of_exit (he : (b.exitSet a m ω).Nonempty) (t : ℝ≥0) :
    b.stop a m t ω = min t (b.duration a m ω) := by
  rw [duration, ite_eq_left he]
  apply le_antisymm
  · refine le_min (b.stop_le a m t ω) (le_csInf he ?_)
    exact fun s hs => hit_le_of_outside hs t
  · refine le_csInf (insert_nonempty _ _) ?_
    intro s hs
    rcases mem_insert_iff.mp hs with rfl | hs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (csInf_le (OrderBot.bddBelow _) hs)

theorem exit_of_lt_duration {u : ℝ≥0} (h : u < b.duration a m ω) :
    (b.exitSet a m ω).Nonempty := by
  by_contra he
  rw [duration,ite_eq_right he] at h
  exact h.not_ge bot_le

theorem duration_meas (a m : ℝ) : Measurable (b.duration a m) := by
  apply measurable_of_Ioi
  intro u
  change MeasurableSet {ω | u < b.duration a m ω}
  have heq : {ω | u < b.duration a m ω} = ⋃ n : ℕ,
      {ω | u < b.stop a m n ω} ∩ {ω | b.stop a m n ω < n} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_gt (b.duration a m ω)
      refine ⟨n,?_⟩
      rw [b.stop_min_of_exit (b.exit_of_lt_duration h),min_eq_right hn.le]
      exact ⟨h,hn⟩
    · rintro ⟨n,h₁,h₂⟩
      have he : (b.exitSet a m ω).Nonempty := ⟨_, hit_outside b.cont h₂⟩
      rw [b.stop_min_of_exit he] at h₁
      exact h₁.trans_le (min_le_right _ _)
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_lt measurable_const (b.stop_meas a m n)).inter
      (measurableSet_lt (b.stop_meas a m n) measurable_const)

variable [IsProbabilityMeasure P]

theorem exit_ae (a : ℝ) (hmpos : 0 < m) : ∀ᵐ ω ∂P, (b.exitSet a m ω).Nonempty := by
  have h (k : ℕ) : P.real {ω | ¬(b.exitSet a m ω).Nonempty} ≤ (1/2:ℝ)^k := by
    refine (measureReal_mono ?_).trans
      (Motion.survival b.pre b.meas b.cont a hmpos ((k:ℝ≥0)*m.toNNReal^2+1) k)
    intro ω hω
    apply (lt_hit_iff b.cont).mpr
    exact ⟨lt_add_of_pos_right _ zero_lt_one, fun s _ => by_contra fun hout => hω ⟨s,hout⟩⟩
  have h₀ := ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) (Eventually.of_forall h)
  rw [ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm h₀ measureReal_nonneg)

theorem stop_min_ae (a : ℝ) (hmpos : 0 < m) :
    ∀ᵐ ω ∂P, ∀ t, b.stop a m t ω = min t (b.duration a m ω) := by
  filter_upwards [b.exit_ae a hmpos] with ω hω
  exact b.stop_min_of_exit hω

theorem stop_eventually (ha : 0 < a) (ham : a < m) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, b.stop a m n ω = b.duration a m ω := by
  filter_upwards [b.stop_min_ae a (ha.trans ham)] with ω hω
  obtain ⟨n,hn⟩ := exists_nat_gt (b.duration a m ω)
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [hω,min_eq_right (hn.le.trans (Nat.cast_le.mpr hk))]

theorem duration_boundary (ha : 0 < a) (ham : a < m) :
    ∀ᵐ ω ∂P, a + b.B (b.duration a m ω) ω = 0 ∨ a + b.B (b.duration a m ω) ω = m := by
  filter_upwards [b.stop_min_ae a (ha.trans ham)] with ω hω
  have h : b.duration a m ω < b.duration a m ω + 1 := lt_add_of_pos_right _ zero_lt_one
  have he : hit b.B a m (b.duration a m ω + 1) ω = b.duration a m ω :=
    (hω _).trans (min_eq_right h.le)
  have hb := hit_boundary b.zero b.cont ha ham (he.trans_lt h)
  rwa [he] at hb

theorem duration_tail (a : ℝ) (hmpos : 0 < m) (k : ℕ) :
    P.real {ω | (k:ℝ≥0)*m.toNNReal^2 < b.duration a m ω} ≤ (1/2:ℝ)^k := by
  let s := (k:ℝ≥0)*m.toNNReal^2
  refine (measureReal_mono ?_).trans (Motion.survival b.pre b.meas b.cont a hmpos (s+1) k)
  intro ω hω
  change s < b.stop a m (s+1) ω
  rw [b.stop_min_of_exit (b.exit_of_lt_duration hω)]
  exact lt_min (lt_add_of_pos_right _ zero_lt_one) hω

theorem stop_le_duration (ha : 0 < a) (ham : a < m) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, b.stop a m t ω ≤ b.duration a m ω := by
  filter_upwards [b.stop_min_ae a (ha.trans ham)] with ω hω
  rw [hω]
  exact min_le_right _ _

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §5.1, pp. 10–11. Exit-time moments on the late event

Above the threshold kc, first count kc and then count intervals of
length c starting at kc, including the last partial interval.
The tail sum is bounded by 2c times the geometric factor at k. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Finset
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Ω → ℝ≥0} {c : ℝ≥0}

private def late (T : Ω → ℝ≥0) (c : ℝ≥0) (k : ℕ) := {ω | (k:ℝ≥0)*c < T ω}

omit [MeasurableSpace Ω] in
private theorem majorant (T : Ω → ℝ≥0) (hc : 0 < c) (k : ℕ) (ω : Ω) :
    ENNReal.ofReal ((late T c k).indicator (fun x => (T x:ℝ)) ω) ≤
      (late T c k).indicator (fun _ => ENNReal.ofReal ((k:ℝ)*c)) ω +
      ∑' j : ℕ, (late T c (k+j)).indicator (fun _ => ENNReal.ofReal (c:ℝ)) ω := by
  by_cases he : ω ∈ late T c k
  · rw [Set.indicator_of_mem he,Set.indicator_of_mem he]
    have hf : ∃ n : ℕ, T ω ≤ ((k+n:ℕ):ℝ≥0)*c := by
      obtain ⟨n,hn⟩ := Archimedean.arch (T ω) hc
      rw [nsmul_eq_mul] at hn
      exact ⟨n,hn.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left n k) hc.le)⟩
    let n := Nat.find hf
    have he' : (T ω:ℝ) ≤ (k:ℝ)*c + ∑ _j ∈ range n, (c:ℝ) := by
      have hh := NNReal.coe_le_coe.mpr (Nat.find_spec hf)
      simpa [n,add_mul,Finset.sum_const,nsmul_eq_mul] using hh
    refine (ENNReal.ofReal_le_ofReal he').trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => c.coe_nonneg)]
    refine add_le_add le_rfl (le_trans ?_ (ENNReal.sum_le_tsum (range n)))
    exact sum_le_sum fun j hj =>
      le_of_eq (Set.indicator_of_mem (show ω ∈ late T c (k+j) from
        lt_of_not_ge (Nat.find_min hf (mem_range.mp hj))) (fun _ => ENNReal.ofReal (c:ℝ))).symm
  · rw [Set.indicator_of_notMem he,ENNReal.ofReal_zero]
    exact bot_le

private theorem late_bound (hT : Measurable T) (hc : 0 < c)
    (h : ∀ k : ℕ, P.real {ω | (k:ℝ≥0)*c < T ω} ≤ (1/2:ℝ)^k) (k : ℕ) :
    (∫⁻ ω, ENNReal.ofReal ((late T c k).indicator (fun x => (T x:ℝ)) ω) ∂P) ≤
      ENNReal.ofReal (((k:ℝ)+2)*(c:ℝ)*(1/2:ℝ)^k) := by
  have hm (i : ℕ) : MeasurableSet (late T c i) := measurableSet_lt measurable_const hT
  have hp (i : ℕ) : P (late T c i) ≤ ENNReal.ofReal ((1/2:ℝ)^i) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (h i)
  refine (lintegral_mono (majorant T hc k)).trans ?_
  rw [lintegral_add_left (measurable_const.indicator (hm k)),lintegral_indicator_const (hm k),
    lintegral_tsum (fun j => (measurable_const.indicator (hm (k+j))).aemeasurable)]
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left ((c:ℝ)*(1/2:ℝ)^k)
  calc
    _ ≤ ENNReal.ofReal ((k:ℝ)*c*(1/2:ℝ)^k) +
          ∑' j : ℕ, ENNReal.ofReal ((c:ℝ)*(1/2:ℝ)^k*(1/2:ℝ)^j) := by
      apply add_le_add
      · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (k:ℝ)*c)]
        exact mul_le_mul_right (hp k) _
      · refine ENNReal.tsum_le_tsum fun j => ?_
        rw [lintegral_indicator_const (hm (k+j)),mul_assoc,
          ← pow_add,ENNReal.ofReal_mul c.coe_nonneg]
        exact mul_le_mul_right (hp (k+j)) _
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hg.summable,hg.tsum_eq,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- A geometric exit law controls both the full mean and the residual
first moment on any event of survival through kc. -/
theorem geometric_exit (hT : Measurable T) (hc : 0 < c)
    (h : ∀ k : ℕ, P.real {ω | (k:ℝ≥0)*c < T ω} ≤ (1/2:ℝ)^k) :
    Integrable (fun ω => (T ω:ℝ)) P ∧
      ∀ k : ℕ, (∫ ω in {ω | (k:ℝ≥0)*c < T ω}, (T ω:ℝ) ∂P) ≤
        ((k:ℝ)+2)*(c:ℝ)*(1/2:ℝ)^k := by
  have hm (k : ℕ) : MeasurableSet (late T c k) := measurableSet_lt measurable_const hT
  have ha (k : ℕ) : 0 ≤ᵐ[P] (late T c k).indicator (fun ω => (T ω:ℝ)) :=
    ae_of_all _ (Set.indicator_nonneg (fun _ _ => NNReal.zero_le_coe))
  have hi (k : ℕ) : Integrable ((late T c k).indicator (fun ω => (T ω:ℝ))) P :=
    ⟨(hT.coe_nnreal_real.indicator (hm k)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ha k)).mpr
        ((late_bound hT hc h k).trans_lt ENNReal.ofReal_lt_top)⟩
  constructor
  · refine (hi 0).congr (ae_of_all _ fun ω => ?_)
    by_cases he : ω ∈ late T c 0
    · exact Set.indicator_of_mem he _
    · have hz : T ω = 0 := by simpa [late] using he
      simp [Set.indicator_of_notMem he,hz]
  · intro k
    change (∫ ω in late T c k, (T ω:ℝ) ∂P) ≤ _
    rw [← integral_indicator (hm k),integral_eq_lintegral_of_nonneg_ae (ha k)
      (hi k).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (late_bound hT hc h k)

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # Section 5.1, page 10. Derivatives of the regularized planar logarithm -/
noncomputable section
namespace Slicing.Paper.Motion.Planar
variable {ε : ℝ}

def Q (ε x y : ℝ) := x^2+y^2+ε^2
def dx (ε x y : ℝ) := 2*x/Q ε x y
def dxx (ε x y : ℝ) := (2*Q ε x y - 4*x^2)/(Q ε x y)^2

theorem Q_pos (he : 0 < ε) (x y : ℝ) : 0 < Q ε x y := by unfold Q; positivity

theorem Q_symm (ε x y : ℝ) : Q ε y x = Q ε x y := by unfold Q; rw [add_comm (y^2)]

theorem dx_bound (he : 0 < ε) (x y : ℝ) : |dx ε x y| ≤ 1/ε := by
  rw [dx,abs_div,abs_of_pos (Q_pos he x y),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    div_le_div_iff₀ (Q_pos he x y) he,Q]
  have h := sq_nonneg (|x|-ε)
  rw [sub_sq,sq_abs] at h
  linarith only [h,sq_nonneg y]

theorem dxx_bound (he : 0 < ε) (x y : ℝ) : |dxx ε x y| ≤ 2/ε^2 := by
  have hp := Q_pos he x y
  have hx : x^2 ≤ Q ε x y := by unfold Q; linarith only [sq_nonneg y,sq_nonneg ε]
  have he' : ε^2 ≤ Q ε x y := le_add_of_nonneg_left (by positivity)
  have hh : |2*Q ε x y-4*x^2| ≤ 2*Q ε x y :=
    abs_le.mpr ⟨by linarith only [hx],by linarith only [sq_nonneg x]⟩
  rw [dxx,abs_div,abs_of_pos (sq_pos_of_pos hp)]
  calc
    _ ≤ 2*Q ε x y / (Q ε x y)^2 := div_le_div_of_nonneg_right hh (sq_nonneg _)
    _ = 2/Q ε x y := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos he) he'

theorem dx_deriv (he : 0 < ε) (x y σ u : ℝ) :
    HasDerivAt (fun a => dx ε (x+σ*a) y) (σ*dxx ε (x+σ*u) y) u := by
  have hu : HasDerivAt (fun a => x+σ*a) σ u := by
    simpa using ((hasDerivAt_id' u).const_mul σ).const_add x
  have hd := (((hu.fun_pow 2).add_const (y^2)).add_const (ε^2))
  refine ((hu.const_mul 2).fun_div hd (Q_pos he _ _).ne').congr_deriv ?_
  unfold dxx Q
  ring

theorem log_deriv (he : 0 < ε) (x y u v σ : ℝ) :
    HasDerivAt (fun t => Real.log (Q ε (x+t*u) (y+t*v)))
      (u*dx ε (x+σ*u) (y+σ*v) + v*dx ε (y+σ*v) (x+σ*u)) σ := by
  have hu : HasDerivAt (fun t => x+t*u) u σ := by
    simpa using ((hasDerivAt_id' σ).mul_const u).const_add x
  have hv : HasDerivAt (fun t => y+t*v) v σ := by
    simpa using ((hasDerivAt_id' σ).mul_const v).const_add y
  have hd := ((hu.fun_pow 2).fun_add (hv.fun_pow 2)).add_const (ε^2)
  refine (hd.log (Q_pos he _ _).ne').congr_deriv ?_
  rw [dx,dx,Q_symm ε (x+σ*u) (y+σ*v)]
  unfold Q
  ring

theorem laplacian (ε x y : ℝ) :
    dxx ε x y + dxx ε y x = 4*ε^2/(Q ε x y)^2 := by
  rw [dxx,dxx,Q_symm]
  unfold Q
  ring

end Slicing.Paper.Motion.Planar
end
end

@[expose] public section

/-! # Section 5.1, page 10. Gaussian mean inequality for the planar logarithm

The derivative in the Gaussian scale is the scale times the average
Laplacian. The two integrations by parts use bounded first and second
derivatives at each fixed positive regularization. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory Planar

abbrev normal := gaussianReal 0 1
abbrev plane := normal.prod normal

def rowLog (x y ε σ : ℝ) (z : ℝ × ℝ) :=
  Real.log (Q ε (x+σ*z.1) (y+σ*z.2))

private def G (x y ε σ : ℝ) (z : ℝ × ℝ) :=
  dx ε (x+σ*z.1) (y+σ*z.2)

private def H (x y ε σ : ℝ) (z : ℝ × ℝ) :=
  σ * dxx ε (x+σ*z.1) (y+σ*z.2)

private def velocity (x y ε σ : ℝ) (z : ℝ × ℝ) :=
  z.1 * G x y ε σ z + z.2 * G y x ε σ z.swap

variable (x y σ : ℝ) {ε : ℝ}

theorem rowLog_integrable (he : 0 < ε) : Integrable (rowLog x y ε σ) plane := by
  have aff (a : ℝ) : Integrable (fun u => (a+σ*u)^2) normal :=
    ((memLp_const (μ := normal) (p := 2) a).add
      ((IsGaussian.memLp_two_id (μ := normal)).const_mul σ)).integrable_sq
  have hi : Integrable (fun z : ℝ × ℝ => Q ε (x+σ*z.1) (y+σ*z.2)) plane :=
    (((aff x).comp_fst normal).add ((aff y).comp_snd normal)).add (integrable_const _)
  refine (hi.add (integrable_const |Real.log (ε^2)|)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold rowLog Q; fun_prop)
    (ae_of_all _ fun z => ?_)
  let Y := Q ε (x+σ*z.1) (y+σ*z.2)
  have hY : ε^2 ≤ Y := le_add_of_nonneg_left (by positivity)
  have hy := (sq_nonneg ε).trans hY
  change ‖Real.log Y‖ ≤ Y + |Real.log (ε^2)|
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨?_,(Real.log_le_self hy).trans (le_add_of_nonneg_right (abs_nonneg _))⟩
  linarith only [Real.log_le_log (sq_pos_of_pos he) hY,hy,neg_abs_le (Real.log (ε^2))]

private theorem Gcontinuous (he : 0 < ε) : Continuous (G x y ε σ) := by
  unfold G dx Q
  fun_prop (disch := intro z; positivity)

private theorem Hcontinuous (he : 0 < ε) : Continuous (H x y ε σ) := by
  unfold H dxx Q
  fun_prop (disch := intro z; positivity)

private theorem Hbound (he : 0 < ε) (z : ℝ × ℝ) : |H x y ε σ z| ≤ |σ| *(2/ε^2) := by
  rw [H,abs_mul]
  exact mul_le_mul_of_nonneg_left (dxx_bound he _ _) (abs_nonneg _)

private theorem log_interchange (he : 0 < ε) :
    HasDerivAt (fun u => ∫ z, rowLog x y ε u z ∂plane)
      (∫ z, velocity x y ε σ z ∂plane) σ := by
  have hid : Integrable id normal := IsGaussian.integrable_id
  have hb : Integrable (fun z : ℝ × ℝ => |z.1| *(1/ε) + |z.2| *(1/ε)) plane :=
    ((hid.comp_fst normal).abs.mul_const _).add ((hid.comp_snd normal).abs.mul_const _)
  have hc : Continuous (velocity x y ε σ) := by
    have h₁ := Gcontinuous x y σ he
    have h₂ := Gcontinuous y x σ he
    unfold velocity
    fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := rowLog x y ε) (F' := velocity x y ε)
    Filter.univ_mem (Filter.Eventually.of_forall fun u =>
      (rowLog_integrable x y u he).aestronglyMeasurable)
    (rowLog_integrable x y σ he) hc.aestronglyMeasurable ?_ hb ?_).2
  · refine ae_of_all _ fun z u _ => ?_
    rw [Real.norm_eq_abs,velocity]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (dx_bound he _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (dx_bound he _ _) (abs_nonneg _))
  · exact ae_of_all _ fun z u _ => Planar.log_deriv he x y z.1 z.2 u

private theorem first_integrable (he : 0 < ε) :
    Integrable (fun z => z.1 * G x y ε σ z) plane := by
  have hid : Integrable id normal := IsGaussian.integrable_id
  exact (hid.comp_fst normal).mul_bdd (Gcontinuous x y σ he).aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (dx_bound he _ _))

private theorem H_integrable (he : 0 < ε) : Integrable (H x y ε σ) plane :=
  Integrable.of_bound (Hcontinuous x y σ he).aestronglyMeasurable _
    (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (Hbound x y σ he z))

private theorem first_stein (he : 0 < ε) :
    (∫ z, z.1 * G x y ε σ z ∂plane) = ∫ z, H x y ε σ z ∂plane := by
  rw [integral_prod_symm _ (first_integrable x y σ he),
    integral_prod_symm _ (H_integrable x y σ he)]
  refine integral_congr_ae <| ae_of_all _ fun b => ?_
  exact Gauss.stein (f := fun a => G x y ε σ (a,b)) (f' := fun a => H x y ε σ (a,b))
    (C := max (1/ε) (|σ| *(2/ε^2)))
    (fun a => dx_deriv he x (y+σ*b) σ a)
    ((Hcontinuous x y σ he).comp (continuous_id.prodMk continuous_const))
    (fun a => (dx_bound he _ _).trans (le_max_left _ _))
    (fun a => (Hbound x y σ he (a,b)).trans (le_max_right _ _))

private theorem second_stein (he : 0 < ε) :
    (∫ z, z.2 * G y x ε σ z.swap ∂plane) = ∫ z, H y x ε σ z.swap ∂plane := by
  calc
    _ = ∫ z, z.1 * G y x ε σ z ∂plane := integral_prod_swap (fun z => z.1 * G y x ε σ z)
    _ = ∫ z, H y x ε σ z ∂plane := first_stein y x σ he
    _ = _ := (integral_prod_swap (H y x ε σ)).symm

theorem log_deriv (he : 0 < ε) :
    HasDerivAt (fun u => ∫ z, rowLog x y ε u z ∂plane)
      (∫ z, σ * (4*ε^2/(Q ε (x+σ*z.1) (y+σ*z.2))^2) ∂plane) σ := by
  refine (log_interchange x y σ he).congr_deriv ?_
  unfold velocity
  have hi : Integrable (fun z => z.2 * G y x ε σ z.swap) plane := (first_integrable y x σ he).swap
  have hh : Integrable (fun z => H y x ε σ z.swap) plane := (H_integrable y x σ he).swap
  rw [integral_add (first_integrable x y σ he) hi,
    first_stein x y σ he, second_stein x y σ he,
    ← integral_add (H_integrable x y σ he) hh]
  refine integral_congr_ae <| ae_of_all _ fun z => ?_
  simp only [H,Prod.fst_swap,Prod.snd_swap,← mul_add,laplacian]

theorem log_mean (he : 0 < ε) :
    Integrable (fun z : ℝ × ℝ => Real.log ((x+σ*z.1)^2+(y+σ*z.2)^2+ε^2)) plane ∧
      Real.log (x^2+y^2+ε^2) ≤
        ∫ z, Real.log ((x+σ*z.1)^2+(y+σ*z.2)^2+ε^2) ∂plane := by
  refine ⟨rowLog_integrable x y σ he, ?_⟩
  let f (u : ℝ) := ∫ z, rowLog x y ε u z ∂plane
  let f' (u : ℝ) := ∫ z, u * (4*ε^2/(Q ε (x+u*z.1) (y+u*z.2))^2) ∂plane
  have hd : ∀ u, HasDerivAt f (f' u) u := fun u => log_deriv x y u he
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have h0 : f 0 = Real.log (x^2+y^2+ε^2) := by simp [f,rowLog,Q]
  rw [← h0]
  change f 0 ≤ f σ
  rcases le_total 0 σ with h|h
  · have hmono : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f')
        (convex_Ici 0) hc.continuousOn (fun u _ => (hd u).hasDerivWithinAt) ?_
      rw [interior_Ici]
      intro u hu
      exact integral_nonneg fun z => mul_nonneg (Set.mem_Ioi.mp hu).le (by positivity)
    exact hmono (Set.mem_Ici.mpr le_rfl) h h
  · have hmono : AntitoneOn f (Set.Iic 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f')
        (convex_Iic 0) hc.continuousOn (fun u _ => (hd u).hasDerivWithinAt) ?_
      rw [interior_Iic]
      intro u hu
      exact integral_nonpos fun z =>
        mul_nonpos_of_nonpos_of_nonneg (Set.mem_Iio.mp hu).le (by positivity)
    exact hmono h (Set.mem_Iic.mpr le_rfl) h

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 10. Integrating out the independent horizontal increment -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

def heat (x σ ε : ℝ) (t : ℝ≥0) (y : ℝ) :=
  ∫ z : ℝ, Real.log ((x+σ*Real.sqrt t*z)^2 + (σ*y)^2 + ε^2) ∂gaussianReal 0 1

@[simp] theorem heat_zero (x σ ε y : ℝ) :
    heat x σ ε 0 y = Real.log (x^2 + (σ*y)^2 + ε^2) := by
  simp [heat]

private def growth (x σ ε : ℝ) : ℝ :=
  (1 + |Real.log (ε^2)| + 2*x^2 + ε^2) + 2*σ^2

private theorem growth_pos (x σ ε : ℝ) : 0 < growth x σ ε := by
  unfold growth
  positivity

private theorem log_growth (x σ : ℝ) {ε : ℝ} (he : 0 < ε) (t : ℝ≥0) (y z : ℝ) :
    |Real.log ((x+σ*Real.sqrt t*z)^2 + (σ*y)^2 + ε^2)| ≤
      growth x σ ε * (1+(t:ℝ)+y^2) * (1+z^2) := by
  have h1 : 1 ≤ (1+(t:ℝ)+y^2) * (1+z^2) :=
    one_le_mul_of_one_le_of_one_le
      (by linarith only [t.coe_nonneg, sq_nonneg y]) (by linarith only [sq_nonneg z])
  have ht : (t:ℝ)*z^2+y^2 ≤ (1+(t:ℝ)+y^2) * (1+z^2) := by
    linarith only [t.coe_nonneg, sq_nonneg z, mul_nonneg (sq_nonneg y) (sq_nonneg z)]
  have hm : (1 + |Real.log (ε^2)| + 2*x^2 + ε^2) + 2*σ^2*((t:ℝ)*z^2+y^2) ≤
      growth x σ ε * (1+(t:ℝ)+y^2) * (1+z^2) := by
    unfold growth
    rw [mul_assoc _ (1+(t:ℝ)+y^2), add_mul _ (2*σ^2)]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h1)
      (mul_le_mul_of_nonneg_left ht (by positivity))
  refine le_trans (abs_le.mpr ⟨?_, ?_⟩) hm
  · refine le_trans ?_ (Real.log_le_log (sq_pos_of_pos he) (le_add_of_nonneg_left (by positivity)))
    linarith only [neg_le_abs (Real.log (ε^2)), sq_nonneg x, sq_nonneg ε,
      show 0 ≤ 2*σ^2*((t:ℝ)*z^2+y^2) by positivity]
  · refine le_trans (Real.log_le_sub_one_of_pos (by positivity)) ?_
    have hx : (x+σ*Real.sqrt t*z)^2 ≤ 2*x^2 + 2*(σ*Real.sqrt t*z)^2 := by
      linarith only [sq_nonneg (x-σ*Real.sqrt t*z)]
    rw [mul_pow, mul_pow, Real.sq_sqrt t.coe_nonneg] at hx
    linarith only [hx, abs_nonneg (Real.log (ε^2)), mul_nonneg (sq_nonneg σ) (sq_nonneg y)]

private theorem integrable_growth :
    Integrable (fun z : ℝ => 1 + z^2) (gaussianReal 0 1) :=
  (integrable_const (1:ℝ)).add (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_sq

theorem heat_integrable (x σ : ℝ) {ε : ℝ} (he : 0 < ε) (t : ℝ≥0) (y : ℝ) :
    Integrable (fun z : ℝ => Real.log ((x+σ*Real.sqrt t*z)^2 + (σ*y)^2 + ε^2))
      (gaussianReal 0 1) := by
  refine (integrable_growth.const_mul (growth x σ ε * (1+(t:ℝ)+y^2))).mono'
    ((Continuous.log (by fun_prop) (fun _ => by positivity)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact log_growth x σ he t y z

theorem heat_continuous (x σ : ℝ) {ε : ℝ} (he : 0 < ε) :
    Continuous (fun z : ℝ≥0 × ℝ => heat x σ ε z.1 z.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let A := fun q : ℝ≥0 × ℝ => 1+(q.1:ℝ)+q.2^2
  have hA : Continuous A := by unfold A; fun_prop
  unfold heat
  refine continuousAt_of_dominated
    (F := fun q : ℝ≥0 × ℝ => fun z : ℝ =>
      Real.log ((x+σ*Real.sqrt q.1*z)^2 + (σ*q.2)^2 + ε^2))
    (Filter.Eventually.of_forall fun q => (heat_integrable x σ he q.1 q.2).aestronglyMeasurable)
    ?_ (integrable_growth.const_mul (growth x σ ε * (A p + 1))) (ae_of_all _ fun z => ?_)
  · have hmem : ∀ᶠ q in 𝓝 p, A q < A p + 1 :=
      hA.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
    refine hmem.mono fun q hq => ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs]
    exact (log_growth x σ he q.1 q.2 z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq.le (growth_pos x σ ε).le) (by positivity))
  · exact (Continuous.log (by fun_prop) (fun _ => by positivity)).continuousAt

theorem heat_bound (x σ : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ≥0) (y : ℝ), |heat x σ ε t y| ≤ C*(1+(t:ℝ)+y^2) := by
  have hG : (∫ z : ℝ, 1 + z^2 ∂gaussianReal 0 1) = 2 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
    have hs : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) :=
      (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_sq
    rw [integral_add (integrable_const (1:ℝ)) hs, hv]
    norm_num
  refine ⟨growth x σ ε * 2, mul_pos (growth_pos _ _ _) (by norm_num), fun t y => ?_⟩
  unfold heat
  refine abs_integral_le_integral_abs.trans ((integral_mono (heat_integrable x σ he t y).abs
    (integrable_growth.const_mul (growth x σ ε * (1+(t:ℝ)+y^2)))
    (fun z => log_growth x σ he t y z)).trans ?_)
  rw [integral_const_mul, hG]
  exact (mul_right_comm _ _ _).le

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # Section 5.1, page 10. The horizontal Gaussian integral along the vertical motion

First average over the independent planar increment of duration u.
The sum of the two horizontal increments has variance t+u and is
independent of the vertical increment. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem scale_normal (t : ℝ≥0) :
    MeasurePreserving (fun z => Real.sqrt t*z) normal (gaussianReal 0 t) := by
  refine ⟨by fun_prop, ?_⟩
  rw [normal,gaussianReal_map_const_mul,mul_zero,mul_one]
  exact congrArg (gaussianReal 0) (NNReal.eq (Real.sq_sqrt t.coe_nonneg))

private theorem horizontal_add (t u : ℝ≥0) :
    MeasurePreserving (fun z : ℝ × ℝ => Real.sqrt t*z.1+Real.sqrt u*z.2) plane
      (gaussianReal 0 (t+u)) := by
  have h : MeasurePreserving (fun z : ℝ × ℝ => z.1+z.2)
      ((gaussianReal 0 t).prod (gaussianReal 0 u)) (gaussianReal 0 (t+u)) := by
    refine ⟨by fun_prop,?_⟩
    simpa only [zero_add,Measure.conv] using
      (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := t) (v₂ := u))
  exact h.comp ((scale_normal t).prod (scale_normal u))

private theorem horizontal_sum (t u : ℝ≥0) :
    MeasurePreserving (fun z : ℝ × ℝ × ℝ => (Real.sqrt t*z.1+Real.sqrt u*z.2.1,z.2.2))
      (normal.prod plane) ((gaussianReal 0 (t+u)).prod normal) :=
  ((horizontal_add t u).prod (MeasurePreserving.id normal)).comp
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc normal normal normal))

private def kernel (x σ ε y : ℝ) (u : ℝ≥0) (z : ℝ × ℝ) :=
  Real.log ((x+σ*z.1)^2 + (σ*y+σ*Real.sqrt u*z.2)^2 + ε^2)

private theorem kernel_integrable (x σ : ℝ) {ε : ℝ} (he : 0 < ε) (t u : ℝ≥0) (y : ℝ) :
    Integrable (kernel x σ ε y u) ((gaussianReal 0 (t+u)).prod normal) := by
  have aff (a b : ℝ) (v : ℝ≥0) :
      Integrable (fun z => (a+b*z)^2) (gaussianReal 0 v) :=
    ((memLp_const (μ := gaussianReal 0 v) (p := 2) a).add
      ((IsGaussian.memLp_two_id (μ := gaussianReal 0 v)).const_mul b)).integrable_sq
  let Y (z : ℝ × ℝ) := (x+σ*z.1)^2 + (σ*y+σ*Real.sqrt u*z.2)^2 + ε^2
  have hi : Integrable Y ((gaussianReal 0 (t+u)).prod normal) :=
    (((aff x σ (t+u)).comp_fst normal).add
      ((aff (σ*y) (σ*Real.sqrt u) 1).comp_snd _)).add (integrable_const _)
  refine (hi.add (integrable_const |Real.log (ε^2)|)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold kernel; fun_prop)
    (ae_of_all _ fun z => ?_)
  have hY : ε^2 ≤ Y z := le_add_of_nonneg_left (by positivity)
  have hy := (sq_nonneg ε).trans hY
  change ‖Real.log (Y z)‖ ≤ Y z + |Real.log (ε^2)|
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨?_,(Real.log_le_self hy).trans (le_add_of_nonneg_right (abs_nonneg _))⟩
  linarith only [Real.log_le_log (sq_pos_of_pos he) hY,hy,neg_abs_le (Real.log (ε^2))]

private theorem kernel_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ × ℝ} {t u : ℝ≥0}
    (hp : MeasurePreserving f P ((gaussianReal 0 (t+u)).prod normal)) (x σ ε y : ℝ) :
    (∫ z, kernel x σ ε y u (f z) ∂P) =
      ∫ z, kernel x σ ε y u z ∂(gaussianReal 0 (t+u)).prod normal := by
  have h : Measurable (kernel x σ ε y u) := by unfold kernel; fun_prop
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable h.aestronglyMeasurable]

theorem heat_mean (x σ : ℝ) {ε : ℝ} (he : 0 < ε) (t u : ℝ≥0) (y : ℝ) :
    heat x σ ε t y ≤ ∫ z, heat x σ ε (t+u) (y+Real.sqrt u*z) ∂gaussianReal 0 1 := by
  let F (z : ℝ × ℝ × ℝ) := kernel x σ ε y u (Real.sqrt t*z.1+Real.sqrt u*z.2.1,z.2.2)
  let G (z : ℝ × ℝ) := kernel x σ ε y u (Real.sqrt (t+u)*z.1,z.2)
  have hi := kernel_integrable x σ he t u y
  have hp := (scale_normal (t+u)).prod (MeasurePreserving.id normal)
  have hF : Integrable F (normal.prod plane) :=
    (horizontal_sum t u).integrable_comp_of_integrable hi
  have hG : Integrable G plane := hp.integrable_comp_of_integrable hi
  calc
    _ ≤ ∫ a, ∫ z, F (a,z) ∂plane ∂normal := by
      refine integral_mono (heat_integrable x σ he t y) hF.integral_prod_left (fun a => ?_)
      refine (log_mean (x+σ*Real.sqrt t*a) (σ*y) (σ*Real.sqrt u) he).2.trans_eq ?_
      refine integral_congr_ae <| ae_of_all _ fun z => ?_
      simp only [F,kernel,mul_add,← mul_assoc,add_assoc]
    _ = ∫ z, F z ∂normal.prod plane := (integral_prod F hF).symm
    _ = ∫ z, kernel x σ ε y u z ∂(gaussianReal 0 (t+u)).prod normal :=
      kernel_integral (horizontal_sum t u) x σ ε y
    _ = ∫ z, G z ∂plane := (kernel_integral hp x σ ε y).symm
    _ = ∫ b, ∫ a, G (a,b) ∂normal ∂normal := integral_prod_symm G hG
    _ = _ := by
      refine integral_congr_ae <| ae_of_all _ fun b => ?_
      refine integral_congr_ae <| ae_of_all _ fun a => ?_
      simp only [G,kernel,mul_add,← mul_assoc,NNReal.coe_add]

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 10. The logarithm at a bounded vertical exit time -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (b : Driver P)

theorem heat_path (x σ a : ℝ) {ε : ℝ} (he : 0 < ε) (ω : Ω) :
    Continuous (fun t => heat x σ ε t (a + b.B t ω)) :=
  (heat_continuous x σ he).comp
    (continuous_id.prodMk (continuous_const.add (b.cont ω)))

theorem heat_growth (x σ a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ≥0) ω,
      |heat x σ ε t (a + b.B t ω)| ≤ C*(1+(t:ℝ)+(b.B t ω)^2) := by
  obtain ⟨K,hK,hb⟩ := heat_bound x σ he
  refine ⟨K*(2+2*a^2),by positivity,fun t ω => (hb _ _).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  linarith only [sq_nonneg (a-b.B t ω), t.coe_nonneg, mul_nonneg (sq_nonneg a) t.coe_nonneg,
    mul_nonneg (sq_nonneg a) (sq_nonneg (b.B t ω))]

variable [IsProbabilityMeasure P]

private theorem heat_shift (x σ a : ℝ) {ε : ℝ} (he : 0 < ε) (t : ℝ≥0) :
    Continuous (fun z => heat x σ ε t (a+z)) :=
  (heat_continuous x σ he).comp
    (continuous_const.prodMk (continuous_const.add continuous_id))

theorem heat_eval_integrable (x σ a : ℝ) {ε : ℝ} (he : 0 < ε) (t : ℝ≥0) :
    Integrable (fun ω => heat x σ ε t (a + b.B t ω)) P := by
  obtain ⟨C,_,hb⟩ := b.heat_growth x σ a he
  have hg : Integrable (fun ω => C*(1+(t:ℝ)+(b.B t ω)^2)) P :=
    ((integrable_const _).add (eval_pow_integrable b.pre t 2)).const_mul _
  refine hg.mono' (((heat_shift x σ a he t).measurable.comp (b.meas t)).aestronglyMeasurable)
    (ae_of_all P fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact hb t ω

theorem heat_sub (x σ a : ℝ) {ε : ℝ} (he : 0 < ε) :
    b.Sub (fun t ω => heat x σ ε t (a + b.B t ω)) := by
  intro s u A hA
  have hc := heat_shift x σ a he (s+u)
  have hi := b.heat_eval_integrable x σ a he (s+u)
  have hi' := increment_integrable b.pre b.meas s u hc hi
  rw [increment_integral b.pre b.meas s u hA hc hi]
  refine integral_mono (b.heat_eval_integrable x σ a he s).integrableOn
    hi'.integral_prod_left.integrableOn (fun ω => ?_)
  simpa only [add_assoc] using heat_mean x σ he s u (a + b.B s ω)

theorem heat_stop (x σ a m : ℝ) {ε : ℝ} (he : 0 < ε) (t : ℝ≥0) :
    Integrable (fun ω => heat x σ ε (b.stop a m t ω) (a + b.B (b.stop a m t ω) ω)) P ∧
    Real.log (x^2 + (σ*a)^2 + ε^2) ≤
      ∫ ω, heat x σ ε (b.stop a m t ω) (a + b.B (b.stop a m t ω) ω) ∂P := by
  obtain ⟨C,hC,hb⟩ := b.heat_growth x σ a he
  have h := b.optional a m t (b.heat_eval_integrable x σ a he)
    (b.heat_sub x σ a he) (b.heat_path x σ a he) hC.le hb
  simpa only [b.zero,add_zero,heat_zero,integral_const,probReal_univ,one_smul] using h

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §5.1, page 10. Removing the truncation in optional sampling -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {a m : ℝ}

def endpoint (b : Driver P) (a m : ℝ) (ω : Ω) : ℝ :=
  a + b.B (b.duration a m ω) ω

omit [IsProbabilityMeasure P] in
theorem endpoint_meas (a m : ℝ) : Measurable (b.endpoint a m) :=
  measurable_const.add ((measurable_uncurry_of_continuous_of_measurable b.cont b.meas).comp
    ((b.duration_meas a m).prodMk measurable_id))

theorem duration_integrable (a : ℝ) (hm : 0 < m) :
    Integrable (fun ω => (b.duration a m ω : ℝ)) P :=
  (geometric_exit (b.duration_meas a m)
    (pow_pos (Real.toNNReal_pos.mpr hm) 2) (b.duration_tail a hm)).1

theorem limit (ha : 0 < a) (ham : a < m) (F : ℝ≥0 → Ω → ℝ)
    (hi : ∀ t, Integrable (fun ω => F (b.stop a m t ω) ω) P)
    {G : Ω → ℝ} (hg : Integrable G P)
    (hb : ∀ t, ∀ᵐ ω ∂P, |F (b.stop a m t ω) ω| ≤ G ω) :
    Integrable (fun ω => F (b.duration a m ω) ω) P ∧
    Tendsto (fun n : ℕ => ∫ ω, F (b.stop a m n ω) ω ∂P) atTop
      (𝓝 (∫ ω, F (b.duration a m ω) ω ∂P)) := by
  let X (n : ℕ) (ω : Ω) := F (b.stop a m n ω) ω
  have hm (n : ℕ) : AEStronglyMeasurable (X n) P := (hi n).aestronglyMeasurable
  have hd (n : ℕ) : ∀ᵐ ω ∂P, ‖X n ω‖ ≤ G ω := by
    simpa only [X,Real.norm_eq_abs] using hb n
  have ht : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (F (b.duration a m ω) ω)) := by
    filter_upwards [b.stop_eventually ha ham] with ω hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with n hn
    simp only [X,hn]
  refine ⟨?_,tendsto_integral_of_dominated_convergence G hm hg hd ht⟩
  apply hg.mono' (aestronglyMeasurable_of_tendsto_ae _ hm ht)
  filter_upwards [ae_all_iff.mpr hd,ht] with ω hw hω
  exact le_of_tendsto hω.norm (Eventually.of_forall hw)

omit [IsProbabilityMeasure P] in
theorem stop_abs (ha : 0 < a) (ham : a < m) (t : ℝ≥0) (ω : Ω) :
    |b.B (b.stop a m t ω) ω| ≤ m := by
  obtain ⟨hl,hu⟩ := hit_inside b.zero b.cont ha ham t ω
  unfold stop
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem exit_first (ha : 0 < a) (ham : a < m) :
    Integrable (fun ω => b.B (b.duration a m ω) ω) P ∧
    (∫ ω, b.B (b.duration a m ω) ω ∂P) = 0 := by
  obtain ⟨hi,ht⟩ := b.limit ha ham b.B (b.stop_B_integrable a m) (integrable_const m)
    (fun t => ae_of_all P (b.stop_abs ha ham t))
  simp_rw [b.stop_mean] at ht
  exact ⟨hi,tendsto_nhds_unique ht tendsto_const_nhds⟩

theorem exit_second (ha : 0 < a) (ham : a < m) :
    Integrable (fun ω => (b.B (b.duration a m ω) ω)^2) P ∧
    (∫ ω, (b.B (b.duration a m ω) ω)^2 ∂P) = ∫ ω, (b.duration a m ω:ℝ) ∂P := by
  obtain ⟨hi,ht⟩ := b.limit ha ham (fun t ω => (b.B t ω)^2)
    (b.stop_sq_integrable a m) (integrable_const (m^2)) (fun t => ae_of_all P fun ω => by
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (b.stop_abs ha ham _ _) _)
  have hh := b.limit ha ham (fun t _ => (t:ℝ)) (b.stop_integrable a m)
    (b.duration_integrable a (ha.trans ham)) (fun t => by
      filter_upwards [b.stop_le_duration ha ham t] with ω hω
      rwa [abs_of_nonneg NNReal.zero_le_coe,NNReal.coe_le_coe])
  simp_rw [b.stop_sq_mean] at ht
  exact ⟨hi,tendsto_nhds_unique ht hh.2⟩

theorem duration_mean (ha : 0 < a) (ham : a < m) :
    (∫ ω, (b.duration a m ω:ℝ) ∂P) = a*(m-a) := by
  obtain ⟨hi,he⟩ := b.exit_first ha ham
  have h : (fun ω => (b.B (b.duration a m ω) ω)^2) =ᵐ[P]
      fun ω => (m-2*a)*b.B (b.duration a m ω) ω + a*(m-a) := by
    filter_upwards [b.duration_boundary ha ham] with ω hw
    rcases hw with h|h <;> linarith only [congrArg (fun v : ℝ => v^2) h,
      congrArg (fun v : ℝ => m*v) h]
  rw [← (b.exit_second ha ham).2,integral_congr_ae h,
    integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,he,
    integral_const,probReal_univ,one_smul,mul_zero,zero_add]

theorem upper_prob (ha : 0 < a) (ham : a < m) :
    P.real {ω | b.endpoint a m ω = m} = a / m := by
  obtain ⟨hi,he⟩ := b.exit_first ha ham
  have hm := ha.trans ham
  let A := {ω | b.endpoint a m ω = m}
  have hA : MeasurableSet A := measurableSet_eq_fun (b.endpoint_meas a m) measurable_const
  have h : b.endpoint a m =ᵐ[P] A.indicator (fun _ => m) := by
    filter_upwards [b.duration_boundary ha ham] with ω hw
    rcases hw with h|h
    · rw [Set.indicator_of_notMem (show ω ∉ A from fun heq => hm.ne (h.symm.trans heq))]
      exact h
    · rw [Set.indicator_of_mem (show ω ∈ A from h)]
      exact h
  have hu := integral_congr_ae h
  rw [integral_indicator hA,setIntegral_const,smul_eq_mul] at hu
  unfold endpoint at hu
  rw [integral_add (integrable_const _) hi,he,integral_const,probReal_univ,one_smul,add_zero] at hu
  exact (eq_div_iff hm.ne').mpr hu.symm

theorem heat_exit_shift (ha : 0 < a) (ham : a < m) (x σ l : ℝ) {ε : ℝ} (he : 0 < ε) :
    Integrable (fun ω => heat x σ ε (b.duration a m ω) (l + b.endpoint a m ω)) P ∧
    Real.log (x^2+(σ*(l+a))^2+ε^2) ≤
      ∫ ω, heat x σ ε (b.duration a m ω) (l + b.endpoint a m ω) ∂P := by
  obtain ⟨C,hC,hb⟩ := b.heat_growth x σ (l+a) he
  have hs (t : ℝ≥0) := b.optional a m t (b.heat_eval_integrable x σ (l+a) he)
    (b.heat_sub x σ (l+a) he) (b.heat_path x σ (l+a) he) hC.le hb
  have hi := b.duration_integrable a (ha.trans ham)
  have hh := b.limit ha ham (fun t ω => heat x σ ε t (l+a+b.B t ω))
    (fun t => (hs t).1)
    ((((integrable_const 1).add hi).add (integrable_const (m^2))).const_mul C)
    (fun t => by
      filter_upwards [b.stop_le_duration ha ham t] with ω hw
      refine (hb _ ω).trans (mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add le_rfl (NNReal.coe_le_coe.mpr hw)) ?_) hC.le)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (b.stop_abs ha ham t ω) 2)
  simp only [endpoint,← add_assoc]
  exact ⟨hh.1,ge_of_tendsto hh.2 (Eventually.of_forall fun n => by
    simpa only [b.zero,add_zero,heat_zero,integral_const,probReal_univ,one_smul] using
      (hs n).2)⟩

theorem heat_exit (ha : 0 < a) (ham : a < m) (x σ : ℝ) {ε : ℝ} (he : 0 < ε) :
    Integrable (fun ω => heat x σ ε (b.duration a m ω) (b.endpoint a m ω)) P ∧
    Real.log (x^2+(σ*a)^2+ε^2) ≤
      ∫ ω, heat x σ ε (b.duration a m ω) (b.endpoint a m ω) ∂P := by
  simpa only [zero_add] using b.heat_exit_shift ha ham x σ 0 he

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. Exponential martingale of the vertical Brownian coordinate

Optional sampling gives the Laplace transform needed for the strip law. -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {a m : ℝ}

def expB (θ : ℝ) (t : ℝ≥0) (ω : Ω) :=
  Real.exp (θ*b.B t ω - (t:ℝ)*θ^2/2)

theorem expB_integrable (θ : ℝ) (t : ℝ≥0) : Integrable (b.expB θ t) P := by
  have hi : Integrable (fun ω => Real.exp (θ*b.B t ω)) P := by
    rw [← mgf_pos_iff,mgf_gaussianReal (b.pre.hasLaw_eval t)]
    exact Real.exp_pos _
  unfold expB
  simpa only [Real.exp_sub] using hi.div_const (Real.exp ((t:ℝ)*θ^2/2))

theorem expB_sub (θ : ℝ) : b.Sub (b.expB θ) := by
  intro s u A hA
  let f (z : ℝ) := Real.exp (θ*z - ((s+u:ℝ≥0):ℝ)*θ^2/2)
  have hf : Continuous f := by unfold f; fun_prop
  have he := increment_integral_gaussian b.pre b.meas s u hA hf (b.expB_integrable θ (s+u))
  refine le_of_eq (he.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))).symm
  have hg : (∫ z, Real.exp (θ*z) ∂gaussianReal 0 u) = Real.exp ((u:ℝ)*θ^2/2) := by
    simpa only [mgf,zero_mul,zero_add] using
      congrFun (mgf_fun_id_gaussianReal (μ:=0) (v:=u)) θ
  have hm (z : ℝ) : f (b.B s ω + z) =
      Real.exp (θ*b.B s ω - ((s+u:ℝ≥0):ℝ)*θ^2/2) * Real.exp (θ*z) := by
    rw [← Real.exp_add]
    unfold f
    congr 1
    ring
  simp_rw [hm]
  rw [integral_const_mul,hg,← Real.exp_add,NNReal.coe_add,expB]
  congr 1
  ring

omit [IsProbabilityMeasure P] in
theorem expB_mean (θ : ℝ) (t : ℝ≥0) : (∫ ω, b.expB θ t ω ∂P) = 1 := by
  have hg := mgf_gaussianReal (b.pre.hasLaw_eval t) θ
  simp only [mgf,zero_mul,zero_add] at hg
  simp only [expB,Real.exp_sub,integral_div,hg,div_self (Real.exp_pos _).ne']

theorem expB_stop (θ a m : ℝ) (t : ℝ≥0) :
    Integrable (fun ω => b.expB θ (b.stop a m t ω) ω) P ∧
      (∫ ω, b.expB θ (b.stop a m t ω) ω ∂P) = 1 := by
  rcases eq_or_ne t 0 with rfl|ht
  · have hz (ω) : b.stop a m 0 ω = 0 := le_antisymm (b.stop_le a m 0 ω) zero_le
    simp only [hz]
    exact ⟨b.expB_integrable θ _,b.expB_mean θ _⟩
  let X (n : ℕ) (ω : Ω) := b.expB θ (b.rounded a m t n ω) ω
  let Y (n : ℕ) (ω : Ω) := b.expB (2*θ) (b.rounded a m t n ω) ω
  have hu (q : ℝ) (n : ℕ) := b.rounded_mean a m (pos_of_ne_zero ht) _
    (b.expB_integrable q) (b.expB_sub q) n
  have hx (n : ℕ) : Integrable (X n) P := (hu θ n).1
  have hy (n : ℕ) : Integrable (Y n) P := (hu (2*θ) n).1
  have hb (n : ℕ) (ω : Ω) : X n ω ^ 2 ≤ Real.exp ((t:ℝ)*θ^2)*Y n ω := by
    unfold X Y expB
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (b.rounded_bound a m t n ω)) (sq_nonneg θ)]
  have hx' (n : ℕ) : Integrable (fun ω => X n ω ^ 2) P :=
    ((hy n).const_mul _).mono_nonneg ((hx n).aemeasurable.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ (hb n))
  have hc (n : ℕ) : (∫ ω, X n ω ^ 2 ∂P) ≤ Real.exp ((t:ℝ)*θ^2) := by
    refine (integral_mono (hx' n) ((hy n).const_mul _) (hb n)).trans ?_
    rw [integral_const_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      ((hu (2*θ) n).2.2.trans_eq (b.expB_mean _ _))
  have hl (ω : Ω) : Continuous (fun v => b.expB θ v ω) := by
    have := b.cont ω
    unfold expB
    fun_prop
  obtain ⟨hi,hlim⟩ := mean_limit hx hx' hc
    (Y:=fun ω => b.expB θ (b.stop a m t ω) ω)
    (fun ω => ((hl ω).tendsto _).comp (b.rounded_tendsto a m t ω))
  have he (n) : (∫ ω, X n ω ∂P) = 1 := le_antisymm
    ((hu θ n).2.2.trans_eq (b.expB_mean _ _))
    ((b.expB_mean θ 0).symm.trans_le (hu θ n).2.1)
  simp_rw [he] at hlim
  exact ⟨hi,tendsto_nhds_unique hlim tendsto_const_nhds⟩

theorem expB_exit (θ : ℝ) (ha : 0 < a) (ham : a < m) :
    Integrable (fun ω => b.expB θ (b.duration a m ω) ω) P ∧
      (∫ ω, b.expB θ (b.duration a m ω) ω ∂P) = 1 := by
  obtain ⟨hi,ht⟩ := b.limit ha ham (b.expB θ) (fun t => (b.expB_stop θ a m t).1)
    (integrable_const (Real.exp (|θ| * m))) (fun t => ae_of_all _ fun ω => by
      rw [expB,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
      refine (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (b.stop_abs ha ham t ω) (abs_nonneg _))
  simp_rw [fun t => (b.expB_stop θ a m t).2] at ht
  exact ⟨hi,tendsto_nhds_unique ht tendsto_const_nhds⟩

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. The lower-exit Laplace transform in a strip -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

def sinhRate (q x : ℝ) := if q = 0 then x else Real.sinh (q*x)

theorem sinhRate_pos {q x : ℝ} (hq : 0 ≤ q) (hx : 0 < x) : 0 < sinhRate q x := by
  unfold sinhRate
  split
  · exact hx
  next he => exact Real.sinh_pos_iff.mpr (mul_pos (lt_of_le_of_ne hq (Ne.symm he)) hx)

namespace Driver
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {a m θ : ℝ}

theorem lower_prob (ha : 0 < a) (ham : a < m) :
    P.real {ω | b.endpoint a m ω = 0} = (m-a)/m := by
  have hm := ha.trans ham
  have hu : {ω | b.endpoint a m ω = 0} =ᵐ[P] {ω | b.endpoint a m ω = m}ᶜ := by
    filter_upwards [b.duration_boundary ha ham] with ω hx
    change b.endpoint a m ω = 0 ∨ b.endpoint a m ω = m at hx
    apply propext
    change b.endpoint a m ω = 0 ↔ b.endpoint a m ω ≠ m
    rcases hx with h|h
    · simp [h, hm.ne]
    simp [h,hm.ne']
  rw [measureReal_congr hu,probReal_compl_eq_one_sub (measurableSet_eq_fun
    (b.endpoint_meas a m) measurable_const), b.upper_prob ha ham,sub_div,div_self hm.ne']

theorem laplace_lower (ha : 0 < a) (ham : a < m) (hθ : 0 ≤ θ) :
    (∫ ω in {ω | b.endpoint a m ω = 0}, Real.exp (- (b.duration a m ω:ℝ)*θ^2/2) ∂P) =
      sinhRate θ (m-a)/sinhRate θ m := by
  have hm := ha.trans ham
  rcases eq_or_ne θ 0 with rfl|hn
  · simpa [sinhRate,setIntegral_const] using b.lower_prob ha ham
  let E (ω : Ω) := Real.exp (- (b.duration a m ω:ℝ)*θ^2/2)
  let A := {ω | b.endpoint a m ω = 0}
  have hA : MeasurableSet A := measurableSet_eq_fun (b.endpoint_meas a m) measurable_const
  let X (t : ℝ) (ω : Ω) := Real.exp (t*(m-a))*b.expB (-t) (b.duration a m ω) ω
  have hX (t : ℝ) : Integrable (X t) P := (b.expB_exit (-t) ha ham).1.const_mul _
  have hi (t : ℝ) : (∫ ω, X t ω ∂P) = Real.exp (t*(m-a)) := by
    unfold X
    rw [integral_const_mul,(b.expB_exit (-t) ha ham).2,mul_one]
  have he (ω : Ω) : X θ ω - X (-θ) ω =
      Real.sinh (θ*(m-b.endpoint a m ω)) * 2 * E ω := by
    unfold X expB E endpoint
    rw [Real.sinh_eq,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sub_mul]
    simp only [← Real.exp_add]
    congr 2 <;> ring
  have hv : (fun ω => X θ ω - X (-θ) ω) =ᵐ[P] fun ω =>
      (Real.sinh (θ*m)*2) * (A.indicator E ω) := by
    filter_upwards [b.duration_boundary ha ham] with ω hx
    change b.endpoint a m ω = 0 ∨ b.endpoint a m ω = m at hx
    rw [he]
    rcases hx with h|h
    · rw [h,sub_zero,Set.indicator_of_mem (show ω ∈ A from h)]
    have hz : ω ∉ A := fun hw => hm.ne' (h.symm.trans hw)
    simp [h,Set.indicator_of_notMem hz]
  have hI := integral_congr_ae hv
  rw [integral_sub (hX _) (hX _),hi,hi,integral_const_mul,integral_indicator hA] at hI
  rw [eq_div_iff (sinhRate_pos hθ hm).ne']
  change (∫ ω in A, E ω ∂P) * _ = _
  simp only [sinhRate,hn,ite_false,Real.sinh_eq,neg_mul] at hI ⊢
  linarith only [hI]

end Driver
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. The vertical lifetime truncated at the horizontal scale

For a strip of width q the mean duration is a(q-a). If the process
hits the upper edge of that strip first, the remaining contribution to
the truncated duration is at most q² times the upper exit probability. -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory Set
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {a m q : ℝ}

omit [IsProbabilityMeasure P] in
theorem duration_le_of_lower {ω : Ω} (h : b.endpoint a q ω = 0) :
    b.duration a m ω ≤ b.duration a q ω := by
  have he : b.duration a q ω ∈ b.exitSet a m ω := fun hx => h.not_gt hx.1
  rw [duration,ite_eq_left (show (b.exitSet a m ω).Nonempty from ⟨_,he⟩)]
  exact csInf_le (OrderBot.bddBelow _) he

theorem truncated_le (ha : 0 < a) (ham : a < m) (hq : 0 < q) :
    (∫ ω, min (b.duration a m ω:ℝ) (q^2) ∂P) ≤ 2*a*q := by
  have hd := b.duration_integrable a (ha.trans ham)
  have hi : Integrable (fun ω => min (b.duration a m ω:ℝ) (q^2)) P := by
    have := b.duration_meas a m
    exact hd.mono_nonneg (by fun_prop) (ae_of_all _ fun _ => le_min (NNReal.coe_nonneg _) (sq_nonneg _)) (ae_of_all _ fun _ => min_le_left _ _)
  rcases le_or_gt q a with h|h
  · refine (integral_mono hi (integrable_const (q^2)) (fun _ => min_le_right _ _)).trans ?_
    rw [integral_const,probReal_univ,one_smul]
    linarith only [mul_le_mul_of_nonneg_right h hq.le,sq_nonneg q]
  let A := {ω | b.endpoint a q ω = q}
  have hA : MeasurableSet A := measurableSet_eq_fun (b.endpoint_meas _ _) measurable_const
  have hp : P.real A = a/q := b.upper_prob ha h
  have hD := b.duration_integrable a hq
  have hu := (integrable_const (μ:=P) (q^2)).indicator hA
  refine (integral_mono_ae hi (hD.add hu) ?_).trans ?_
  · filter_upwards [b.duration_boundary ha h] with ω hω
    change b.endpoint a q ω = 0 ∨ b.endpoint a q ω = q at hω
    simp only [Pi.add_apply]
    rcases hω with hl|hr
    · have hz : ω ∉ A := fun ht => hq.ne (hl.symm.trans ht)
      rw [indicator_of_notMem hz,add_zero]
      exact (min_le_left _ _).trans (NNReal.coe_le_coe.mpr (b.duration_le_of_lower hl))
    rw [indicator_of_mem (show ω ∈ A from hr)]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left (NNReal.coe_nonneg _))
  simp only [Pi.add_apply]
  rw [integral_add hD hu,b.duration_mean ha h,integral_indicator_const _ hA,hp,smul_eq_mul,
    show a/q*q^2 = a*q by field_simp]
  linarith only [sq_nonneg a]

end Slicing.Paper.Motion.Driver
end
end
