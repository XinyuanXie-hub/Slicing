module

public import Slicing.PaperJumpMean
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! # §5.1. Applying the optimizer multipliers to the clipped free block -/
noncomputable section
namespace Slicing.Paper.Height.Input.Optimal
open MeasureTheory Finset Matrix Slicing.Frame Clip Motion
variable {α : Type} [MeasurableSpace α] {P : Measure α}
    {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S A : Cov n} {β δ : ℝ} (h : x.Optimal S)
include h

theorem trace_free (ha : feasible x.slack A) (hb : 0 ≤ β)
    (he : x.base+A+β • vecMulVec x.d x.d = S) :
    x.price*A.trace ≤ ∑ i, x.rho S i := by
  have hd (i : Fin n) : 0 ≤ x.slack i := (ha.1.diag_nonneg).trans (ha.2 i)
  have h₀ : feasible x.slack 0 := ⟨PosSemidef.zero,fun i => hd i⟩
  have hl : 0 ≤ x.limit := by
    unfold limit
    split
    · exact div_nonneg x.hc.le (sq_nonneg _)
    · exact le_rfl
  have hm : x.base ∈ x.region := by
    simpa only [region,add_zero] using block_mem x.base h₀ x.d hl
  have hf := support_segment (u := s.d.v) (ω := x.price) (T := x.base) x.offset_pos h.psd
    (fun _ h₁ h₂ => h.max _ (block_segment h.mem hm h₁ h₂))
  have hr : 0 ≤ pairing s.d.v x.offset S x.base :=
    sum_nonneg fun i _ => div_nonneg (quad_nn x.base_psd _) (h.l2_pos i).le
  have hh : (vecMulVec x.d x.d).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star x.d
  have ht : x.base.trace+A.trace ≤ S.trace := by
    rw [← he,trace_add,trace_add]
    exact le_add_of_nonneg_right (hh.smul hb).trace_nonneg
  change _ ≤ pairing s.d.v x.offset S S
  linarith only [hf,hr,mul_le_mul_of_nonneg_left ht x.price_pos.le]

theorem free_error (ha : feasible x.slack A) (hb : 0 ≤ β)
    (he : x.base+A+β • vecMulVec x.d x.d = S)
    {e : α → Fin n → ℝ} (hme : Measurable e) (hδ : 0 ≤ δ)
    (hi : ∀ i, Integrable (fun ω => (e ω i)^2) P)
    (hs : ∀ ω i, i ∉ w.F₀ → e ω i = 0)
    (hz : ∀ i, (∫ ω, (e ω i)^2 ∂P) ≤ δ*A i i) :
    let H := fun ω => ∑ i, (s.d.v i ⬝ᵥ e ω)^2/x.l2 S i
    Integrable H P ∧ (∫ ω, H ω ∂P) ≤ 2*δ*(∑ i, x.rho S i) := by
  intro H
  obtain ⟨ψ,hψ,hsum,hf⟩ := h.multipliers
  obtain ⟨ic,hc⟩ := Covariance.weighted_moment (Z := e) (d := fun i => A i i)
    (r := fun _ => x.price) (fun _ => x.price_pos.le) hi hz
  obtain ⟨ip,hp⟩ := Covariance.weighted_moment (Z := e) (d := x.slack) hψ hi
    (fun i => (hz i).trans (mul_le_mul_of_nonneg_left (ha.2 i) hδ))
  have hh (ω) := hf (e ω) (hs ω)
  simp only [mul_sum] at hh
  have hm : Measurable H := by unfold H dotProduct; fun_prop
  have ih : Integrable H P := (ic.add ip).mono' hm.aestronglyMeasurable (ae_of_all P fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ H ω from
      sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (h.l2_pos i).le)]
    exact hh ω)
  refine ⟨ih,(integral_mono ih (ic.add ip) hh).trans ?_⟩
  rw [integral_add' ic ip]
  rw [← mul_sum] at hc
  have ht := h.trace_free ha hb he
  change x.price*(∑ i, A i i) ≤ ∑ i, x.rho S i at ht
  change (∑ i, ψ i*x.slack i) ≤ ∑ i, x.rho S i at hsum
  exact (add_le_add (hc.trans (mul_le_mul_of_nonneg_left ht hδ))
    (hp.trans (mul_le_mul_of_nonneg_left hsum hδ))).trans_eq (by ring)

end Slicing.Paper.Height.Input.Optimal
end
end

@[expose] public section

/-! # §5.1. A free covariance and the three scalar directions at the maximizer -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix Slicing.Frame Clip Motion
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {x : Input w} {S : Cov n}

def singleFactor (u : Fin n → ℝ) (c : ℝ) : Rows n 1 :=
  fun i _ => Real.sqrt c * u i

def last (c : ℝ) (t : ℕ) : Fin (t+1) → ℝ :=
  Fin.append (0 : Fin t → ℝ) (fun _ : Fin 1 => Real.sqrt c)

def extend (v : Fin t → ℝ) : Fin (t+1) → ℝ := Fin.append v (0 : Fin 1 → ℝ)

private theorem line_cov (u : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    cov (singleFactor u c) = c • vecMulVec u u := by
  ext i j
  simp only [cov,singleFactor,of_apply,Fin.sum_univ_one,Matrix.smul_apply,
    smul_eq_mul,vecMulVec_apply]
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hc]

private theorem ext_sq (v : Fin t → ℝ) :
    (∑ i, extend v i*extend v i) = ∑ i, v i*v i := by
  simp [extend,Fin.sum_univ_add]

private theorem last_sq (t : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ i, last c t i*last c t i) = c := by
  simp [last,Fin.sum_univ_add,← sq,Real.sq_sqrt hc]

private theorem ext_gauss (v : Fin t → ℝ) (z : Fin (t+1) → ℝ) :
    gaussian (extend v) z = gaussian v (splitLeft t 1 z) := by
  simp [gaussian,extend,Fin.sum_univ_add,splitLeft]

private theorem ext_cov (V : Rows n t) : cov (extend ∘ V) = cov V := by
  ext i j
  simp [cov,extend,Fin.sum_univ_add]

private theorem line_vec (u : Fin n → ℝ) (c : ℝ) (z : Fin (t+1) → ℝ) :
    vector (singleFactor u c) (splitRight t 1 z) = gaussian (last c t) z • u := by
  ext i
  simp [vector,singleFactor,gaussian,splitRight,last,Fin.sum_univ_add]
  ring

structure Blocks (x : Input w) (S : Cov n) (U : Rows n t) where
  A : Rows n t
  a : Fin t → ℝ
  b : Fin t → ℝ
  e : Fin t → ℝ
  β : ℝ
  hb : β ∈ Set.Icc 0 x.limit
  free : feasible x.slack (cov A)
  sum : x.base+cov A+β • vecMulVec x.d x.d = S
  whole : cov U = S
  sa : (∑ i, a i*a i) = x.θ
  sb : (∑ i, b i*b i) = x.θ
  se : (∑ i, e i*e i) = β
  split : ∀ z, vector U z = vector A z + gaussian a z • w.Dstar +
    gaussian b z • x.Y + gaussian e z • x.d

theorem Optimal.blocks (h : x.Optimal S) :
    ∃ U : Rows n (n+1+1+1), Nonempty (x.Blocks S U) := by
  obtain ⟨⟨A,β⟩,⟨hA,hβ⟩,hs⟩ := h.mem
  change β ∈ Set.Icc 0 x.limit at hβ
  change x.base+A+β • vecMulVec x.d x.d = S at hs
  change feasible x.slack A at hA
  obtain ⟨V,hV⟩ := factor hA.1
  have hv : cov V = A := by
    rw [← hV]
    ext i j
    simp [Frame.gram,cov,Matrix.mul_apply]
  let U₁ := combine V (singleFactor w.Dstar x.θ)
  let U₂ := combine U₁ (singleFactor x.Y x.θ)
  let U₃ := combine U₂ (singleFactor x.d β)
  refine ⟨U₃,⟨⟨extend ∘ (extend ∘ (extend ∘ V)),extend (extend (last x.θ n)),
    extend (last x.θ (n+1)),last β (n+1+1),β,hβ,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · simpa only [ext_cov,hv] using hA
  · simpa only [ext_cov,hv] using hs
  · simp only [U₃,U₂,U₁,cov_combine,line_cov _ x.hθ,line_cov _ hβ.1,hv]
    rw [← hs,base,smul_add]
    abel
  · rw [ext_sq,ext_sq,last_sq _ x.hθ]
  · rw [ext_sq,last_sq _ x.hθ]
  · exact last_sq _ hβ.1
  · intro z
    simp only [U₃,U₂,U₁,vector_combine,line_vec]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,vector,Function.comp_apply,ext_gauss]

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. Coordinate and scalar parts of the clipping error -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion Motion.Tracks
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}

def weightedSq (x : Input w) (S : Cov n) (Z : Fin n → ℝ) :=
  ∑ i, (s.d.v i ⬝ᵥ Z)^2/x.l2 S i

namespace Blocks
variable (b : x.Blocks S U)

def rawClip (z : Fin t → ℝ) :=
  (fun i => Tracks.limit (s.d.r/12) (vector b.A z i)) +
    Tracks.limit (1/32) (gaussian b.a z) • w.Dstar +
    Tracks.limit (1/32) (gaussian b.b z) • x.Y +
    Tracks.limit (1/32) (gaussian b.e z) • x.d

def freeErr (z : Fin t → ℝ) (i : Fin n) :=
  Tracks.limit (s.d.r/12) (vector b.A z i) - vector b.A z i
def scalarErr (u z : Fin t → ℝ) :=
  Tracks.limit (1/32) (gaussian u z) - gaussian u z

theorem rawClip_cont : Continuous b.rawClip := by
  unfold rawClip Tracks.limit vector gaussian
  fun_prop

theorem rawClip_odd (z : Fin t → ℝ) : b.rawClip (-z) = -b.rawClip z := by
  have hg (v : Fin t → ℝ) : gaussian v (-z) = -gaussian v z := by
    simp [gaussian,mul_neg,sum_neg_distrib]
  have hr : 0 ≤ s.d.r/12 := div_nonneg s.d.r_nn (by norm_num)
  funext i
  simp only [rawClip,vector,hg,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,
    limit_neg hr,limit_neg (by norm_num : (0:ℝ) ≤ 1/32)]
  ring

theorem free_zero (z : Fin t → ℝ) {i : Fin n} (hi : i ∉ w.F₀) :
    vector b.A z i = 0 := by
  have hv : ∑ l, (b.A i l)^2 ≤ 0 := by
    simpa only [cov,of_apply,← sq,slack,ite_eq_right hi] using b.free.2 i
  have he := sum_eq_zero_iff_of_nonneg (fun (j : Fin t) _ => sq_nonneg (b.A i j))
    |>.mp (le_antisymm hv (sum_nonneg fun _ _ => sq_nonneg _))
  unfold vector gaussian
  exact sum_eq_zero fun j hj => by rw [sq_eq_zero_iff.mp (he j hj),zero_mul]

theorem free_support (z : Fin t → ℝ) (i : Fin n) (hi : i ∉ w.F₀) :
    b.freeErr z i = 0 := by
  have hr := div_nonneg s.d.r_nn (by norm_num : (0:ℝ) ≤ 12)
  simp [freeErr,b.free_zero z hi,Tracks.limit,min_eq_right hr,max_eq_right (neg_nonpos.mpr hr)]

theorem scattering (z : Fin t → ℝ) :
    b.rawClip z - vector U z =
      b.freeErr z + scalarErr b.a z • w.Dstar + scalarErr b.b z • x.Y +
        scalarErr b.e z • x.d := by
  rw [b.split]
  funext i
  simp only [rawClip,freeErr,scalarErr,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem free_diag (i : Fin n) : cov b.A i i ≤ S i i := by
  have hq : (vecMulVec x.d x.d).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star x.d
  conv_rhs => rw [← b.sum,Matrix.add_apply,Matrix.add_apply]
  exact (le_add_of_nonneg_left x.base_psd.diag_nonneg).trans
    (le_add_of_nonneg_right (hq.smul b.hb.1).diag_nonneg)

theorem project (v : Fin n → ℝ) : x.θ*(v ⬝ᵥ w.Dstar)^2 +
    x.θ*(v ⬝ᵥ x.Y)^2 + b.β*(v ⬝ᵥ x.d)^2 ≤ quad S v := by
  have h (u : Fin n → ℝ) : quad (vecMulVec u u) v = (v ⬝ᵥ u)^2 := by
    rw [quad,vecMulVec_mulVec,dotProduct_smul,dotProduct_comm u v,sq]
    rfl
  conv_rhs => rw [← b.sum,base]
  have h₁ (A B : Cov n) : quad (A+B) v = quad A v + quad B v := by
    rw [quad,Matrix.add_mulVec,dotProduct_add]; rfl
  have h₂ (a : ℝ) (A : Cov n) : quad (a • A) v = a * quad A v := by
    simp only [quad,smul_mulVec,dotProduct_smul,smul_eq_mul]
  simp only [h₁,h₂,h]
  linarith only [quad_nn b.free.1 v]

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. The combined normalized error of the four clipped terms -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion Motion.Tracks
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}

theorem weightedSq_nn (h : x.Optimal S) (z : Fin n → ℝ) :
    0 ≤ x.weightedSq S z := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (h.l2_pos i).le

namespace Blocks
variable (b : x.Blocks S U)

theorem project_sum (h : x.Optimal S) :
    x.θ*x.weightedSq S w.Dstar + x.θ*x.weightedSq S x.Y + b.β*x.weightedSq S x.d ≤
      ∑ i, x.rho S i := by
  simp only [weightedSq,mul_sum,← sum_add_distrib,← mul_div_assoc,← add_div]
  exact sum_le_sum fun i _ => div_le_div_of_nonneg_right (b.project _) (h.l2_pos i).le

private theorem cauchy (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b-c-d)]

theorem pointwise (h : x.Optimal S) (z : Fin t → ℝ) :
    x.weightedSq S (b.rawClip z - vector U z) ≤
      4*(x.weightedSq S (b.freeErr z) +
         scalarErr b.a z ^ 2*x.weightedSq S w.Dstar +
         scalarErr b.b z ^ 2*x.weightedSq S x.Y +
         scalarErr b.e z ^ 2*x.weightedSq S x.d) := by
  rw [b.scattering]
  simp only [weightedSq,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (h.l2_pos i).le
  simpa only [mul_pow] using cauchy
    (s.d.v i ⬝ᵥ b.freeErr z) (scalarErr b.a z * (s.d.v i ⬝ᵥ w.Dstar))
    (scalarErr b.b z * (s.d.v i ⬝ᵥ x.Y)) (scalarErr b.e z * (s.d.v i ⬝ᵥ x.d))

variable {p : Params s.data} {K L : ℝ}

theorem scalar_mean (i : Fin n) (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    {v : Fin t → ℝ} {q : ℝ} (hv : (∑ i, v i*v i) = q)
    (hL : 100 ≤ L)
    (hq : 1000*(30*Real.log L)*Real.sqrt q ≤ 1/32) :
    Integrable (fun ω => scalarErr v (ξ ω) ^ 2) μ ∧
    (∫ ω, scalarErr v (ξ ω)^2 ∂μ) ≤ (L⁻¹)^250*q := by
  have hm : 3/2 ≤ x.height := le_trans (by norm_num) x.height_bounds.1
  rw [← hv] at hq ⊢
  exact ht.coordinate_clip (fun _ => v) i hm x.height_bounds.2.le hL hq

theorem free_mean (h : x.Optimal S) (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (sc : p.Scale K L) :
    Integrable (fun ω => x.weightedSq S (b.freeErr (ξ ω))) μ ∧
    (∫ ω, x.weightedSq S (b.freeErr (ξ ω)) ∂μ) ≤ 2*(L⁻¹)^250*(∑ i, x.rho S i) := by
  have hm : 3/2 ≤ x.height := le_trans (by norm_num) x.height_bounds.1
  have hc (i) := ht.coordinate_clip b.A i hm x.height_bounds.2.le sc.scale_ge
    (sc.coordinate ((b.free_diag i).trans (h.diag i)))
  have he : Measurable (fun ω => b.freeErr (ξ ω)) := by
    have := ht.meas
    unfold freeErr Tracks.limit vector gaussian
    fun_prop
  exact h.free_error b.free b.hb.1 b.sum he (by positivity)
    (fun i => (hc i).1) (fun ω => b.free_support (ξ ω)) (fun i => (hc i).2)

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. Joint clipping of the original four terms with the adaptive history -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion Motion.Tracks
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}
    {p : Params s.data} {K L : ℝ} (b : x.Blocks S U)

theorem mean (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (v : Fin n → ℝ) :
    (∫ ω, v ⬝ᵥ b.rawClip (ξ ω) ∂μ) = 0 ∧
    (∫ ω, v ⬝ᵥ (b.rawClip (ξ ω) - a.base x.origin ω) ∂μ) = 0 := by
  have h := b.rawClip_cont.measurable.comp ht.meas
  have hg : Measurable (fun ω => v ⬝ᵥ b.rawClip (ξ ω)) := by
    unfold Function.comp at h
    unfold dotProduct
    fun_prop
  constructor
  · exact ht.odd_mean hg fun ω => by rw [ht.neg,b.rawClip_odd,dotProduct_neg]
  · simp only [ht.eq]
    refine ht.odd_mean ?_ fun ω => ?_
    · have hm := ht.meas
      have hf := b.rawClip_cont
      unfold dotProduct vector gaussian
      fun_prop
    · have he : vector U (-ξ ω) = -vector U (ξ ω) := by
        ext i
        simp [vector,gaussian,mul_neg,sum_neg_distrib]
      rw [ht.neg,b.rawClip_odd,he,dotProduct_sub,dotProduct_sub,dotProduct_neg,dotProduct_neg]
      ring

set_option maxHeartbeats 600000 in
theorem raw_error (i : Fin n) (h : x.Optimal S)
    (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (sc : p.Scale K L) (hθ : x.θ = p.θ) (hc : x.c = p.c) :
    let H := fun ω => x.weightedSq S (b.rawClip (ξ ω) - a.base x.origin ω)
    Integrable H μ ∧ (∫ ω, H ω ∂μ) ≤ 12*(L⁻¹)^250*(∑ l, x.rho S l) := by
  have ht₁ : 1000*(30*Real.log L)*Real.sqrt x.θ ≤ 1/32 := by rw [hθ]; exact sc.theta
  have ht₂ : 1000*(30*Real.log L)*Real.sqrt b.β ≤ 1/32 :=
    sc.beta (by simpa only [Input.limit,hc] using b.hb.2)
  obtain ⟨h₀,g₀⟩ := b.free_mean h ht sc
  obtain ⟨h₁,g₁⟩ := scalar_mean i ht b.sa sc.scale_ge ht₁
  obtain ⟨h₂,g₂⟩ := scalar_mean i ht b.sb sc.scale_ge ht₁
  obtain ⟨h₃,g₃⟩ := scalar_mean i ht b.se sc.scale_ge ht₂
  have f₁ := h₁.mul_const (x.weightedSq S w.Dstar)
  have f₂ := h₂.mul_const (x.weightedSq S x.Y)
  have f₃ := h₃.mul_const (x.weightedSq S x.d)
  have hi := (((h₀.add f₁).add f₂).add f₃).const_mul 4
  dsimp only
  simp only [ht.eq]
  have hm : Measurable (fun ω => x.weightedSq S (b.rawClip (ξ ω) - vector U (ξ ω))) := by
    have hf := b.rawClip_cont
    have hx := ht.meas
    unfold weightedSq dotProduct vector gaussian
    fun_prop
  have ih := hi.mono' hm.aestronglyMeasurable (ae_of_all μ fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (weightedSq_nn h _)]
    exact b.pointwise h (ξ ω))
  refine ⟨ih,(integral_mono ih hi (fun ω => b.pointwise h (ξ ω))).trans ?_⟩
  rw [integral_const_mul,integral_add' ((h₀.add f₁).add f₂) f₃,
    integral_add' (h₀.add f₁) f₂,integral_add' h₀ f₁,
    integral_mul_const,integral_mul_const,integral_mul_const]
  have hl := sc.scale_ge
  linarith only [g₀,mul_le_mul_of_nonneg_right g₁ (weightedSq_nn h w.Dstar),
    mul_le_mul_of_nonneg_right g₂ (weightedSq_nn h x.Y),
    mul_le_mul_of_nonneg_right g₃ (weightedSq_nn h x.d),
    mul_le_mul_of_nonneg_left (b.project_sum h) (show 0 ≤ (L⁻¹)^250 by positivity)]

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. Terminal vector after phase one smoothing -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α} {G : Ω → Fin n → ℝ}
    {p : Params s.data} {K R : ℝ} (b : x.Blocks S U)


def smPoint (ξ : α → Fin t → ℝ) (G : Ω → Fin n → ℝ) (R : ℝ) (z : α × (ℝ × ℝ) × Ω) :=
  x.origin + (1+(R⁻¹)^120*xi z.2.1.1) • b.rawClip (ξ z.1) +
    ((R⁻¹)^120*((3+xi z.2.1.2)/4)) • G z.2.2

theorem smPoint_meas (hξ : Measurable ξ) (hG : Measurable G) :
    Measurable (b.smPoint ξ G R) := by
  have hm := xi_continuous.measurable
  have hr := b.rawClip_cont.measurable
  unfold smPoint
  fun_prop

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. Clipping the additional motion on the free coordinates -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Finset Matrix Slicing.Frame Clip
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {N n t r k j : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
    {F : Finset (Fin n)} {m : ℝ} {a : History α n r}

private theorem scale {L p r : ℝ} (hl : 100 ≤ L) (hp : 0 < p)
    (hr : L^200 ≤ 9*p*r) :
    1000*(30*L)*Real.sqrt (2*L^10/p^2) ≤ r/L^20 := by
  have hl1 : 1 ≤ L := by linarith
  have hlp : 0 < L := by linarith
  have he : Real.sqrt (2*L^10/p^2) ≤ 2*L^5/p := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),div_pow,mul_pow,← pow_mul]
    gcongr
    norm_num
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1000*(30*L))).trans ?_
  have h₁ : (540000:ℝ) ≤ L^3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 3)
  have h₂ := pow_le_pow_right₀ hl1 (by norm_num : (29:ℕ) ≤ 200)
  field_simp
  linarith only [hr,h₂,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ L^26 by positivity)]

def History.error (a : History α n r) (μ : Measure α) (d : LogData n k) (ω : α) (i : Fin n) :=
  centeredError μ (d.r/d.L^20) (fun z => a.Z z i) ω

namespace Trip

theorem error_bound (ht : Trip d U D F m μ a 0 j) (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (i : Fin n) (ω : α) : |a.Z ω i + a.error μ d ω i| ≤ 2*(d.r/d.L^20) :=
  centeredError_abs (div_nonneg d.r_nn (pow_nonneg (zero_le_one.trans d.L_ge) _))
    (ht.extra_int i hm hm').2.1 (ht.extra_mean i hm hm') ω

theorem error_off (ht : Trip d U D F m μ a 0 j)
    (ω : α) (i : Fin n) (hi : i ∉ F) : a.error μ d ω i = 0 := by
  have hR := div_nonneg d.r_nn (pow_nonneg (zero_le_one.trans d.L_ge) 20)
  simp [History.error,centeredError,truncError,ht.extra_zero i hi,
    Tracks.limit,min_eq_right hR,max_eq_right (neg_nonpos.mpr hR)]

theorem error_moment (ht : Trip d U D F m μ a 0 j) (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (hj : (j:ℝ) ≤ d.L) (hL : 100 ≤ d.L) (hn : 100 ≤ (N:ℝ))
    (hlog : d.L = Real.log (N:ℝ)) (hr : d.L^200 ≤ 9*d.p*d.r) (i : Fin n) :
    let e := fun ω => a.error μ d ω i
    Integrable e μ ∧ (∫ ω, e ω ∂μ) = 0 ∧
    Integrable (fun ω => e ω ^ 2) μ ∧
    (∫ ω, e ω ^ 2 ∂μ) ≤ ((N:ℝ)⁻¹)^250*(∫ ω, a.Z ω i ^ 2 ∂μ) := by
  have hp := d.p_pos
  have hl := zero_lt_one.trans_le d.L_ge
  have hq : 0 < 2*d.L^10/d.p^2 := by positivity
  have hy : ∀ᵐ ω ∂μ, 0 ≤ a.y ω ∧ a.y ω ≤ 2 := by
    filter_upwards [ht.base_boundary] with ω hw
    rcases hw with he|he <;> rw [he] <;> constructor <;> linarith
  have h₀ := ht.extra_tilt (Pi.single i 1) hm hm' hq
  simp only [quad,single_one_dotProduct,mulVec_single_one,Matrix.col_apply] at h₀
  have hw : 1000*(30*Real.log (N:ℝ))*Real.sqrt (2*d.L^10/d.p^2) ≤ d.r/d.L^20 := by
    rw [← hlog]
    exact scale hL hp hr
  obtain ⟨hi,hz⟩ := h₀.relative_error hy hq (fun ω => ht.extra_rate i ω hj) hn hw
  obtain ⟨he,he₀,he₂,he'⟩ := centeredError_properties h₀.mx hi
  exact ⟨he,he₀,he₂,he'.trans hz⟩

end Trip
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1 (27). The lower-exit inequality and clipped test -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
open scoped Classical
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}


omit [MeasurableSpace α] in
theorem lower (a : History α n r) (U : Rows n t) (Z : α → Fin n → ℝ)
    (hZ : ∀ ω, ‖Z ω‖ ≤ s.d.r) (ω : α) (hy : a.y ω = 0) :
    s.d.Fx (Z ω) (atExit a U ω) ≤
      w.Astar + s.d.A (Z ω) + 3/2*s.d.a*s.d.p*(∑ i,(Z ω i)^2) +
      s.data.P (Z ω) + (s.Phi (s.x+Z ω) + s.Pi (s.x+Z ω)) := by
  rw [atExit,hy,zero_pow (by decide : (2:ℕ) ≠ 0),zero_smul]
  have hh := w.maximal (Z ω) (hZ ω)
  change s.d.Fx (Z ω) 0 - s.d.A (Z ω) - 3/2*s.d.a*s.d.p*(∑ i,(Z ω i)^2) -
    s.data.P (Z ω) - s.Phi (s.x+Z ω) - s.Pi (s.x+Z ω) ≤ w.Astar at hh
  linarith only [hh]

namespace Blocks
variable (b : x.Blocks S U)

def atPoint (μ : Measure α) (a : History α n r) (ξ : α → Fin t → ℝ) (ω : α) :=
  x.origin + (b.rawClip (ξ ω) + (a.Z ω + a.error μ s.d ω))

theorem atPoint_meas (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j)
    (hξ : Measurable ξ) : Measurable (b.atPoint μ a ξ) := by
  have hz : Measurable a.Z := Measurable.of_eval fun i =>
    (ht.extra_int i (by linarith only [x.height_bounds.1]) x.height_bounds.2.le).1
  have he : Measurable (a.error μ s.d) := by
    apply Measurable.of_eval
    intro i
    unfold History.error centeredError truncError Tracks.limit
    fun_prop
  exact measurable_const.add ((b.rawClip_cont.measurable.comp hξ).add (hz.add he))

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §11. A jump decreases the strip test by at most a multiple of the gain

The cutoff starts at 3/4 and vanishes as soon as the standard deviation
doubles. The scaled monotonicity of the Gaussian density allows a direct
finite-difference argument, without differentiating a moving kernel. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Slicing.Frame Clip
variable {R S S' U U' B y : ℝ}

def cutoff (R S : ℝ) := max 0 (1-S/(4*R))

theorem cutoff_nn (R S : ℝ) : 0 ≤ cutoff R S := le_max_left _ _

theorem cutoff_le (hr : 0 < R) (hs : 0 ≤ S) : cutoff R S ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

theorem cutoff_start (hr : 0 < R) : cutoff R R = 3/4 := by
  rw [cutoff,show R/(4*R) = 1/4 by field_simp]
  norm_num

theorem cutoff_end (hr : 0 < R) (hs : 4*R ≤ S) : cutoff R S = 0 :=
  max_eq_left (sub_nonpos.mpr ((le_div_iff₀ (by positivity)).mpr (by rwa [one_mul])))

theorem cutoff_drop (hr : 0 < R) (hs : 0 ≤ S) (ht : S ≤ S') :
    S' * (cutoff R S - cutoff R S') ≤ S'-S := by
  rcases le_total (4*R) S with h|h
  · rw [cutoff_end hr h,cutoff_end hr (h.trans ht),sub_self,mul_zero]
    exact sub_nonneg.mpr ht
  have hh : cutoff R S = 1-S/(4*R) :=
    max_eq_right (sub_nonneg.mpr (div_le_one_of_le₀ h (by positivity)))
  rw [hh]
  rcases le_total (4*R) S' with h'|h'
  · rw [cutoff_end hr h']
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h' hs]
  rw [cutoff,max_eq_right (sub_nonneg.mpr (div_le_one_of_le₀ h' (by positivity)))]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr ht)]

theorem product_drop (hr : 0 < R) (hs : 0 ≤ S) (ht : S ≤ S')
    (hu : 0 ≤ U) (hm : S*U ≤ S'*U') :
    S' * (cutoff R S * U - cutoff R S' * U') ≤ 2*(S'-S)*U := by
  have h₁ := mul_le_mul_of_nonneg_right (cutoff_drop hr hs ht) hu
  have h₂ := mul_le_mul_of_nonneg_left hm (cutoff_nn R S')
  have h₃ := mul_le_mul_of_nonneg_right (cutoff_le hr (hs.trans ht))
    (mul_nonneg (sub_nonneg.mpr ht) hu)
  linarith only [h₁,h₂,h₃]

theorem scalar_jump (hr : 0 < R) (hs : 0 < S) (ht : S ≤ S')
    (hu : 0 ≤ U) (hm : S*U ≤ S'*U') (hb : 0 < B) (hy : y^2*S ≤ B)
    (hw : U*B ≤ 770*y^2*S) :
    cutoff R S * U - cutoff R S' * U' ≤
      1540*Real.log (1+y^2*(S'-S)/B) := by
  have hs' := hs.trans_le ht
  have ha := sub_nonneg.mpr ht
  let A := y^2*(S'-S)
  have hn : 0 ≤ A := mul_nonneg (sq_nonneg _) ha
  have h₀ : A/(B+A) ≤ Real.log (1+A/B) := by
    refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1+A/B))
    rw [one_add_div hb.ne',inv_div]
    field_simp
    ring
  have hz : U*(B+A) ≤ 770*y^2*S' := by
    apply le_of_mul_le_mul_right _ hb
    have h₁ := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ B+A)
    have h₂ := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 770*y^2*(S'-S))
    unfold A at h₁ ⊢
    linarith only [h₁,h₂]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 1540))
  apply le_of_mul_le_mul_left _ hs'
  refine (product_drop hr hs.le ht hu hm).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  unfold A at hz ⊢
  linarith only [mul_le_mul_of_nonneg_left hz ha]

namespace Driver
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {n r r' : ℕ} (V : Rows n r) (V' : Rows n r')
  (v : Fin n → ℝ) {a m w : ℝ}

theorem ball_jump (ha : 0 < a) (ham : a < m) (hw : 0 < w) (hr : 0 < R)
    (hs : 0 < S) (ht : S ≤ S') (hy : a ≤ y)
    (hS : quad (cov V) v = S) (hS' : quad (cov V') v = S')
    (hw' : w ≤ y*Real.sqrt S) {e : ℝ} (he : e^2 ≤ y^2*S) (x : ℝ) :
    cutoff R S * b.ball V v a m w x - cutoff R S' * b.ball V' v a m w x ≤
      1540*Real.log (1+y^2*(S'-S)/(x^2+y^2*S+e^2)) := by
  have hs' := hs.trans_le ht
  have hyp := ha.trans_le hy
  have hσ := Real.sqrt_pos.mpr hs
  have hσ' := Real.sqrt_pos.mpr hs'
  have hu := Real.sqrt_le_sqrt ht
  have he₁ := hS.trans (Real.sq_sqrt hs.le).symm
  have he₂ := hS'.trans (Real.sq_sqrt hs'.le).symm
  have hm := b.ball_mono V V' v hσ hu he₁ he₂ a m w x
  have hv := mul_le_mul hu hm (mul_nonneg hσ.le (show 0 ≤ b.ball V v a m w x from
    measureReal_nonneg)) hσ'.le
  rw [← mul_assoc,← mul_assoc,Real.mul_self_sqrt hs.le,Real.mul_self_sqrt hs'.le] at hv
  apply scalar_jump hr hs ht measureReal_nonneg hv (by positivity)
    (le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))
  have hh := b.ball_weight V v ha ham hw hσ he₁ hy hw'
    (show e^2 ≤ y^2*Real.sqrt S ^ 2 by rwa [Real.sq_sqrt hs.le]) x
  rwa [Real.sq_sqrt hs.le] at hh

end Driver
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. Selecting rows at the first hit of a prescribed height

Multiplying the two threshold inequalities by the squared row unit
removes the normalization from both tests. -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset Matrix MeasureTheory Slicing.Frame Clip
open scoped Classical
variable {α : Type} {n k r t : ℕ} {F : Finset (Fin n)} {h : ℝ}
  {d : LogData n k} {U : Rows n t}

structure Selection (d : LogData n k) (U : Rows n t) (F : Finset (Fin n)) (h : ℝ) where
  S : Finset (Fin k)
  dir : Fin k → Fin n → ℝ
  unit : ∀ j ∈ S, ∑ i, (dir j i)^2 = 1
  support : ∀ j ∈ S, ∀ i ∉ F, dir j i = 0
  column : ∀ i, (∑ j ∈ S, (dir j i)^2) ≤ 2*d.L^6/d.p
  eps : ∀ j ∈ S, d.ε^2 ≤ h^2*quad (cov U) (d.v j)
  size : ∀ j ∈ S, 2048*d.p*h*quad (cov U) (d.v j) ≤ (d.v j ⬝ᵥ dir j)^2
  hh : 0 < h

namespace Selection
variable (c : Selection d U F h)

def make (I : Finset (Fin k)) (hi : I ⊆ c.S) : Jump n F d.p d.L h where
  count := I.card
  v j := c.dir (I.orderEmbOfFin rfl j)
  unit j := c.unit _ (hi (I.orderEmbOfFin_mem rfl j))
  support j := c.support _ (hi (I.orderEmbOfFin_mem rfl j))
  diagonal i := by
    have hu := (sum_le_sum_of_subset_of_nonneg hi (f:=fun j => (c.dir j i)^2)
      (fun _ _ _ => sq_nonneg _)).trans (c.column i)
    have he := sum_map univ (I.orderEmbOfFin rfl).toEmbedding (fun j => (c.dir j i)^2)
    rw [map_orderEmbOfFin_univ] at he
    exact he.symm.trans_le hu

def jump (I : Finset (Fin k)) : Jump n F d.p d.L h :=
  if hi : I ⊆ c.S ∧ I.Nonempty then c.make I hi.1 else Jump.empty F d.L h d.p_pos

@[simp] theorem jump_empty : c.jump ∅ = Jump.empty F d.L h d.p_pos := by simp [jump]

theorem count {I : Finset (Fin k)} (hi : I ⊆ c.S) : (c.jump I).count = I.card := by
  rcases eq_empty_or_nonempty I with rfl|hu
  · simp
  rw [jump,dite_eq_left ⟨hi,hu⟩]
  rfl

theorem rate {I : Finset (Fin k)} (hi : I ⊆ c.S) (v : Fin n → ℝ) :
    quad (c.jump I).rate v = (∑ j ∈ I, (v ⬝ᵥ c.dir j)^2)/(d.p*h) := by
  rcases eq_empty_or_nonempty I with rfl|hu
  · simp [quad]
  rw [jump,dite_eq_left ⟨hi,hu⟩,Jump.rate_quad]
  have he := sum_map univ (I.orderEmbOfFin rfl).toEmbedding (fun j => (v ⬝ᵥ c.dir j)^2)
  rw [map_orderEmbOfFin_univ] at he
  exact congrArg (fun x => x/(d.p*h)) he.symm

def select (a : History α n r) (ω : α) :=
  c.S.filter fun j => a.y ω = h ∧
    (d.ell j + d.v j ⬝ᵥ a.X ω)^2 ≤ h^2*quad (cov U) (d.v j) ∧
    quad (cov U + cov (a.V ω)) (d.v j) ≤ 4*quad (cov U) (d.v j)

theorem sub (a : History α n r) (ω : α) : c.select a ω ⊆ c.S := filter_subset _ _

variable [MeasurableSpace α] (a : History α n r)
  (hy : Measurable a.y) (hx : Measurable a.X) (hv : Measurable a.V)

include hy hx hv in
theorem select_meas : Measurable (c.select a) := by
  refine measurable_finset_iff.mpr fun j => measurableSet_setOfPred.mp ?_
  simp only [select,mem_filter]
  have hm : Measurable (fun ω => cov U + cov (a.V ω)) :=
    Matrix.measurable_iff.mpr fun _ _ => measurable_const.add (meas_cov hv).eval_matrix
  have hs : Measurable (fun ω => d.ell j + d.v j ⬝ᵥ a.X ω) := by
    unfold dotProduct
    exact measurable_const.add (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul hx.eval)
  have hi : MeasurableSet { _ω : α | j ∈ c.S } := by by_cases h : j ∈ c.S <;> simp [h]
  exact hi.inter ((measurableSet_eq_fun hy measurable_const).inter
    ((measurableSet_le (hs.pow_const 2) measurable_const).inter
      (measurableSet_le (meas_quad _ hm) measurable_const)))

def menu (c : Selection d U F h) (a : History α n r) (hy : Measurable a.y)
    (hx : Measurable a.X) (hv : Measurable a.V) : Menu α n F d.p d.L h where
  J ω := c.jump (c.select a ω)
  finite := (Set.finite_range c.jump).subset (Set.range_comp_subset_range (c.select a) c.jump)
  meas j := (c.select_meas a hy hx hv) (Set.toFinite (c.jump ⁻¹' {j})).measurableSet
  hp := d.p_pos
  hh := c.hh

theorem missed : a.Missed (c.menu a hy hx hv) := by
  intro ω hn
  have he : c.select a ω = ∅ := eq_empty_of_forall_notMem fun _ hj => hn (mem_filter.mp hj).2.1
  change c.jump (c.select a ω) = _
  rw [he,c.jump_empty]

end Selection
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. The deterministic part of (66) for actual covariance insertions -/
noncomputable section
namespace Slicing.Paper.Motion.Selection
open Finset Matrix MeasureTheory Slicing.Frame Clip
variable {α Ω : Type} {n k r t : ℕ} {F : Finset (Fin n)} {h : ℝ}
  {d : LogData n k} {U : Rows n t} (c : Selection d U F h) (a : History α n r)

theorem gain_five (ω : α) {j : Fin k} (hj : j ∈ c.select a ω) :
    5 ≤ d.gain (a.X ω) h (cov U + cov (a.V ω)) (c.jump (c.select a ω)).rate j := by
  obtain ⟨hs,_,hx,hv⟩ := mem_filter.mp hj
  have hh := c.hh
  have hp := d.p_pos
  have he := d.eps_pos
  have hu := quad_nn (factor_psd U) (d.v j)
  have hq := (factor_psd U).add (factor_psd (a.V ω))
  have hn := quad_nn hq (d.v j)
  have h₁ := (c.size j hs).trans (single_le_sum (f:=fun i => (d.v j ⬝ᵥ c.dir i)^2)
    (fun _ _ => sq_nonneg _) hj)
  have h₂ : 2048 * quad (cov U) (d.v j) ≤ quad (c.jump (c.select a ω)).rate (d.v j) := by
    rw [c.rate (c.sub a ω),le_div_iff₀ (mul_pos hp hh)]
    exact (le_of_eq (by ring)).trans h₁
  rw [d.gain_log _ _ hq ((c.jump _).rate_psd hp hh)]
  have h₃ : Real.exp 5 ≤ 243 := by
    rw [show (5:ℝ) = (5:ℕ) * (1:ℝ) by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9] :
      Real.exp 1 ≤ 3) 5).trans_eq (by norm_num)
  have h₄ := quad_nn ((c.jump (c.select a ω)).rate_psd hp hh) (d.v j)
  rw [← Real.exp_le_exp,Real.exp_log (by positivity),← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_right h₃ 1) (by positivity : 0 ≤ (d.ell j + d.v j ⬝ᵥ a.X ω)^2 + h^2*quad (cov U + cov (a.V ω)) (d.v j) + d.ε^2)).trans ?_
  linarith only [hx,c.eps j hs,mul_le_mul_of_nonneg_left hv (sq_nonneg h),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg h),mul_nonneg (sq_nonneg h) hu]

variable [MeasurableSpace α] (hy : Measurable a.y) (hx : Measurable a.X) (hv : Measurable a.V)

theorem count_gain (ω : α) :
    5 * ((c.menu a hy hx hv).J ω).count ≤ a.gainAt d U (c.menu a hy hx hv) ω := by
  let J := c.jump (c.select a ω)
  let f (j : Fin k) := d.gain (a.X ω) h (cov U + cov (a.V ω)) J.rate j
  have hg : (∑ _ ∈ c.select a ω, (5:ℝ)) ≤ ∑ j ∈ c.select a ω, f j :=
    sum_le_sum fun _ hj => c.gain_five a ω hj
  rw [sum_const,nsmul_eq_mul,mul_comm] at hg
  change 5 * (c.jump (c.select a ω)).count ≤ ∑ j, f j
  rw [c.count (c.sub a ω)]
  exact hg.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
    d.gain_nn _ _ ((factor_psd U).add (factor_psd (a.V ω))) (J.rate_psd d.p_pos c.hh) j)

theorem insert_five (hprev : ∀ ω, 5*a.N ω ≤ a.G ω) (ω : α) :
    let b := a.insert d U (c.menu a hy hx hv)
    5*b.N ω ≤ b.G ω := by
  dsimp only [History.insert]
  rw [mul_add]
  exact add_le_add (hprev ω) (c.count_gain a hy hx hv ω)

end Slicing.Paper.Motion.Selection
end
end

@[expose] public section

/-! # §11. The strip test transported by the actual Gaussian process -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
variable {Ω α : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n r s : ℕ} {l h y m R : ℝ}

def window (w x : ℝ) := if |x| ≤ w then (1:ℝ) else 0

theorem window_meas (w : ℝ) : Measurable (window w) :=
  Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
    measurable_const measurable_const

theorem window_bounds (w x : ℝ) : 0 ≤ window w x ∧ |window w x| ≤ 1 := by
  unfold window;split <;> norm_num

namespace Driver
variable (b : Driver P) (V : Rows n r) (v : Fin n → ℝ)

omit [IsProbabilityMeasure P] in
theorem strip_ball (hlh : l < h) (w x m : ℝ) :
    b.strip V v (window w) l h m x = b.ball V v (h-l) (m-l) w x := by
  let A := {z : ℝ | |x+z| ≤ w}
  have ha : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  rw [strip,ite_eq_right hlh.ne']
  change (∫ z, A.indicator (fun _ => (1:ℝ)) z ∂b.rowLaw V v (h-l) (m-l)) = _
  rw [integral_indicator_const _ ha,smul_eq_mul,mul_one]
  rfl

def watch (R l h m y x : ℝ) :=
  if y = h then cutoff R (quad (cov V) v) *
    b.strip V v (window (l * Real.sqrt R)) l h m x else 0

theorem watch_bounds (hR : 0 < R) (hlh : l ≤ h) (m y x : ℝ) :
    0 ≤ b.watch V v R l h m y x ∧ b.watch V v R l h m y x ≤ 1 := by
  unfold watch
  split
  · have hh : 0 ≤ b.strip V v (window (l * Real.sqrt R)) l h m x ∧
        b.strip V v (window (l * Real.sqrt R)) l h m x ≤ 1 := by
      rcases hlh.eq_or_lt with rfl|hlh
      · rw [b.strip_lower]
        exact ⟨(window_bounds _ _).1,(le_abs_self _).trans (window_bounds _ _).2⟩
      rw [b.strip_ball V v hlh]
      exact ⟨measureReal_nonneg,b.ball_le_one V v _ _ _ _⟩
    exact ⟨mul_nonneg (cutoff_nn _ _) hh.1, (mul_le_of_le_one_left hh.1
      (cutoff_le hR (quad_nn (factor_psd V) v))).trans hh.2⟩
  norm_num

theorem watch_next (hlh : l ≤ h) (hhy : h < y) (hym : y < m)
    {z : ℝ} (hz : z = y ∨ z = m) (R x : ℝ) (X : Fin n → ℝ) :
    (∫ e, b.watch V v R l h m (b.nextY h y m z e.1)
      (x+v ⬝ᵥ b.nextX V h y m z X e) ∂P.prod (law r)) =
        b.watch V v R l y m z (x+v ⬝ᵥ X) := by
  let w := l * Real.sqrt R
  have hp := b.strip_next V v (window_meas w) (fun x => (window_bounds w x).2)
    hlh hhy hym hz x X
  simp only [watch,← mul_ite_zero]
  rw [integral_const_mul]
  exact congrArg (cutoff R (quad (cov V) v) * ·) hp

variable [MeasurableSpace α] {W : α → Rows n r} {Y X : α → ℝ}

theorem watch_meas (hW : Measurable W) (hY : Measurable Y) (hX : Measurable X)
    (R : ℝ) (hlh : l ≤ h) (m : ℝ) :
    Measurable (fun ω => b.watch (W ω) v R l h m (Y ω) (X ω)) := by
  apply Measurable.ite (measurableSet_eq_fun hY measurable_const) _ measurable_const
  refine Measurable.mul ?_ ?_
  · exact measurable_const.max (measurable_const.sub
      ((meas_quad _ (meas_cov hW)).div_const _))
  rcases hlh.eq_or_lt with rfl|hlh
  · simp only [strip_lower]
    exact (window_meas _).comp hX
  simp_rw [b.strip_integral _ _ (window_meas _) hlh]
  let g (z : α × Ω × (Fin r → ℝ)) :=
    if b.endpoint (h-l) (m-l) z.2.1 = 0 then
      window (l*Real.sqrt R) (X z.1 + v ⬝ᵥ b.displacement (W z.1) (h-l) (m-l) z.2) else 0
  have hg : Measurable g := by
    have hu : Measurable (fun z : α × Ω × (Fin r → ℝ) =>
        b.displacement (W z.1) (h-l) (m-l) z.2) :=
      b.meas_displacement _ _ (hW.comp measurable_fst) measurable_snd
    refine Measurable.ite (measurableSet_eq_fun
      ((b.endpoint_meas _ _).comp measurable_snd.fst) measurable_const)
      ((window_meas _).comp ?_) measurable_const
    exact (hX.comp measurable_fst).add (Finset.measurable_fun_sum _ fun _ _ =>
      measurable_const.mul hu.eval)
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

end Driver
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. The actual experiment with successive row selections -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset Matrix MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {l h m : ℝ}

structure Run (d : LogData n k) (U : Rows n t) (D : Fin n → ℝ) (F : Finset (Fin n)) (m h : ℝ) where
  α : Type
  [meas : MeasurableSpace α]
  μ : Measure α
  [prob : IsProbabilityMeasure μ]
  r : ℕ
  j : ℕ
  a : History α n r
  trip : Trip d U D F m μ a h j
  my : Measurable a.y
  mX : Measurable a.X
  mV : Measurable a.V
  boundary : ∀ᵐ ω ∂μ, a.y ω = h ∨ a.y ω = m
  iG : Integrable a.G μ
  iN : Integrable a.N μ
  five : ∀ ω, 5*a.N ω ≤ a.G ω
  counts : ∀ ω, 0 ≤ a.N ω

attribute [instance] Run.meas Run.prob

namespace Run
variable (q : Run d U D F m h)

def start (d : LogData n k) (U : Rows n t) (D : Fin n → ℝ) (F : Finset (Fin n)) (m : ℝ) :
    Run d U D F m 1 where
  α := Unit
  μ := Measure.dirac ()
  r := 0
  j := 0
  a := History.start D
  trip := .start
  my := measurable_const
  mX := measurable_const
  mV := measurable_const
  boundary := ae_of_all _ fun _ => Or.inl rfl
  iG := integrable_const _
  iN := integrable_const _
  five _ := by simp [History.start]
  counts _ := le_rfl

def advance (b : Driver P) (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) : Run d U D F m l where
  α := q.α × Ω × (Fin (t+q.r) → ℝ)
  μ := q.μ.prod (P.prod (law (t+q.r)))
  r := q.r
  j := q.j
  a := q.a.across U b l h m
  trip := q.trip.across b hl hlh hhm
  my := b.meas_nextY _ _ _ (q.my.comp measurable_fst) measurable_snd.fst
  mX := b.meas_nextX _ _ _ ((meas_combine (measurable_const (a:=U)) q.mV).comp measurable_fst)
    (q.my.comp measurable_fst) (q.mX.comp measurable_fst) measurable_snd
  mV := q.mV.comp measurable_fst
  boundary := b.across_mean_boundary (r:=t+q.r) hlh hhm q.my q.boundary
  iG := q.iG.comp_fst _
  iN := q.iN.comp_fst _
  five z := q.five z.1
  counts z := q.counts z.1

def menu (c : Selection d U F h) := c.menu q.a q.my q.mX q.mV

def mark (c : Selection d U F h) (hh : 1/d.L^3 ≤ h) (hu : h ≤ 1/2) :
    Run d U D F m h where
  α := q.α
  μ := q.μ
  r := q.r+n
  j := q.j+1
  a := q.a.insert d U (q.menu c)
  trip := q.trip.insert _ (c.missed _ _ _ _) hh hu
  my := q.my
  mX := q.mX
  mV := meas_combine q.mV (q.menu c).factor_meas
  boundary := q.boundary
  iG := q.iG.add (q.a.gain_integrable d U (q.menu c) q.mX q.mV)
  iN := q.iN.add ((q.menu c).integrable_apply _ (fun J => (J.count:ℝ)))
  five := c.insert_five _ _ _ _ q.five
  counts ω := add_nonneg (q.counts ω) (Nat.cast_nonneg _)

def gain := ∫ ω, q.a.G ω ∂q.μ

@[simp] theorem start_gain : (start d U D F m).gain = 0 := by
  change (∫ _ : Unit, (0:ℝ) ∂Measure.dirac ()) = 0
  exact integral_zero _ _

@[simp] theorem advance_gain (b : Driver P) (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) :
    (q.advance b hl hlh hhm).gain = q.gain := by
  change (∫ z, q.a.G z.1 ∂q.μ.prod (P.prod (law (t+q.r)))) = _
  rw [integral_fun_fst,probReal_univ,one_smul]
  rfl

theorem mark_gain (c : Selection d U F h) (hh : 1/d.L^3 ≤ h) (hu : h ≤ 1/2) :
    (q.mark c hh hu).gain = q.gain + ∫ ω, q.a.gainAt d U (q.menu c) ω ∂q.μ := by
  exact integral_add q.iG (q.a.gain_integrable (μ:=q.μ) d U (q.menu c) q.mX q.mV)

end Run
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. Conditional expectation of a row test up to its selection -/
noncomputable section
namespace Slicing.Paper.Motion.Run
open Finset Matrix MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {l h m y : ℝ} {j : Fin k}
  (q : Run d U D F m y) (b : Driver P)

def probe (l : ℝ) (j : Fin k) (ω : q.α) : ℝ :=
  b.watch (combine U (q.a.V ω)) (d.v j) (quad (cov U) (d.v j)) l y m
    (q.a.y ω) (d.ell j + d.v j ⬝ᵥ q.a.X ω)

def value (l : ℝ) (j : Fin k) := ∫ ω, q.probe b l j ω ∂q.μ

theorem base_pos (he : d.ε^2 ≤ l^2 * quad (cov U) (d.v j)) : 0 < quad (cov U) (d.v j) := by
  by_contra! hn
  exact (sq_pos_of_pos d.eps_pos).not_ge (he.trans
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn))

theorem probe_integrable (hly : l ≤ y) (he : d.ε^2 ≤ l^2 * quad (cov U) (d.v j)) :
    Integrable (q.probe b l j) q.μ := by
  have hm : Measurable (q.probe b l j) := by
    refine b.watch_meas _ (meas_combine measurable_const q.mV) q.my ?_ _ hly _
    exact measurable_const.add (Finset.measurable_fun_sum _ fun _ _ =>
      measurable_const.mul q.mX.eval)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  obtain ⟨ha,hb⟩ := b.watch_bounds (combine U (q.a.V ω)) (d.v j) (base_pos he) hly m
    (q.a.y ω) (d.ell j + d.v j ⬝ᵥ q.a.X ω)
  exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg ha).trans_le hb)

theorem value_advance (hh : 0 ≤ h) (hhy : h < y) (hym : y < m) (hlh : l ≤ h)
    (he : d.ε^2 ≤ l^2 * quad (cov U) (d.v j)) :
    (q.advance b hh hhy hym).value b l j = q.value b l j := by
  have hi := (q.advance b hh hhy hym).probe_integrable b hlh he
  let f : q.α × Ω × (Fin (t+q.r) → ℝ) → ℝ := (q.advance b hh hhy hym).probe b l j
  change (∫ z, f z ∂q.μ.prod (P.prod (law (t+q.r)))) = _
  rw [integral_prod f hi]
  apply integral_congr_ae
  filter_upwards [q.boundary] with ω hω
  exact b.watch_next (combine U (q.a.V ω)) (d.v j) hlh hhy hym hω
    (quad (cov U) (d.v j)) (d.ell j) (q.a.X ω)

theorem probe_due (c : Selection d U F y) (hj : j ∈ c.S) (ω : q.α) :
    q.probe b y j ω ≤ if j ∈ c.select q.a ω then 1 else 0 := by
  have hr := base_pos (c.eps j hj)
  by_cases he : j ∈ c.select q.a ω
  · rw [ite_eq_left he]
    exact (b.watch_bounds _ _ hr le_rfl _ _ _).2
  rw [ite_eq_right he]
  simp only [probe,Driver.watch,Driver.strip_lower,cov_combine,window]
  split
  next hy =>
    split
    next hx =>
      have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs,mul_pow,Real.sq_sqrt hr.le] at hs
      have ht : 4*quad (cov U) (d.v j) ≤ quad (cov U + cov (q.a.V ω)) (d.v j) :=
        le_of_not_ge fun ht => he (mem_filter.mpr ⟨hj,hy,hs,ht⟩)
      rw [cutoff_end hr ht,zero_mul]
    rw [mul_zero]
  exact le_rfl

theorem probe_mark (c : Selection d U F y) (hh : 1/d.L^3 ≤ y) (hu : y ≤ 1/2)
    (hym : y < m) (hl : 0 < l) (hly : l < y)
    (he : d.ε^2 ≤ l^2 * quad (cov U) (d.v j)) (ω : q.α) :
    q.probe b l j ω - (q.mark c hh hu).probe b l j ω ≤
      1540*d.gain (q.a.X ω) y (cov U + cov (q.a.V ω)) ((q.menu c).J ω).rate j := by
  let J := (q.menu c).J ω
  let Q := cov U + cov (q.a.V ω)
  let Q' := Q + J.rate
  have hq := (factor_psd U).add (factor_psd (q.a.V ω))
  have hr := J.rate_psd d.p_pos c.hh
  have h₁ : quad Q (d.v j) = quad (cov U) (d.v j) + quad (cov (q.a.V ω)) (d.v j) := by
    simp [quad,Q,add_mulVec,dotProduct_add]
  have h₂ : quad Q' (d.v j) = quad Q (d.v j) + quad J.rate (d.v j) := by
    simp [quad,Q',add_mulVec,dotProduct_add]
  have hs : quad (cov U) (d.v j) ≤ quad Q (d.v j) := by
    rw [h₁]
    exact le_add_of_nonneg_right (quad_nn (factor_psd (q.a.V ω)) _)
  have ht : quad Q (d.v j) ≤ quad Q' (d.v j) := by
    rw [h₂];exact le_add_of_nonneg_right (quad_nn hr _)
  have hbase := base_pos he
  have hy := c.hh
  let t := l * Real.sqrt (quad (cov U) (d.v j))
  have htp : 0 < t := mul_pos hl (Real.sqrt_pos.mpr hbase)
  have hv : t ≤ y*Real.sqrt (quad Q (d.v j)) :=
    mul_le_mul hly.le (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _) hy.le
  have hcap : d.ε^2 ≤ y^2*quad Q (d.v j) :=
    he.trans (mul_le_mul (pow_le_pow_left₀ hl.le hly.le _) hs hbase.le (sq_nonneg _))
  by_cases hhit : q.a.y ω = y
  · let V := combine U (q.a.V ω)
    let V' := combine U ((q.a.insert d U (q.menu c)).V ω)
    have hv' : cov V' = Q' := by
      simp only [V',History.insert,cov_combine,Menu.cov_factor,Q',Q,J,add_assoc]
    have hb := b.ball_jump V V' (d.v j) (sub_pos.mpr hly) (sub_lt_sub_right hym l)
      htp hbase (hbase.trans_le hs) ht (sub_le_self y hl.le)
      (congrArg (quad · (d.v j)) (cov_combine U (q.a.V ω)))
      (congrArg (quad · (d.v j)) hv') hv hcap (d.ell j + d.v j ⬝ᵥ q.a.X ω)
    let R := quad (cov U) (d.v j)
    let x := d.ell j + d.v j ⬝ᵥ q.a.X ω
    change b.watch V (d.v j) R l y m (q.a.y ω) x -
      b.watch V' (d.v j) R l y m (q.a.y ω) x ≤ _
    rw [Driver.watch,Driver.watch,ite_eq_left hhit,ite_eq_left hhit,
      b.strip_ball V _ hly,b.strip_ball V' _ hly,hv',show cov V = Q from cov_combine _ _,
      d.gain_log _ _ hq hr]
    rw [h₂,add_sub_cancel_left] at hb
    rw [h₂]
    exact hb
  · have hnn : 0 ≤ 1540*d.gain (q.a.X ω) y Q J.rate j :=
      mul_nonneg (by norm_num) (d.gain_nn _ _ hq hr _)
    simpa [probe,Driver.watch,mark,History.insert,hhit,Q,J] using hnn

end Slicing.Paper.Motion.Run
end
end

@[expose] public section

/-! # §11. Accounting for a selection and all rows assigned to lower heights -/
noncomputable section
namespace Slicing.Paper.Motion.Run
open Finset Matrix MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {m y : ℝ} {j : Fin k}
  (q : Run d U D F m y) (b : Driver P)

theorem sum_due (c : Selection d U F y) (ω : q.α) :
    (∑ j ∈ c.S, q.probe b y j ω) ≤ q.a.gainAt d U (q.menu c) ω := by
  have h₁ := sum_le_sum fun j hj => q.probe_due b c hj ω
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (c.sub q.a ω),sum_const,nsmul_eq_mul,
    mul_one] at h₁
  have h₂ := c.count_gain q.a q.my q.mX q.mV ω
  change 5 * (c.jump (c.select q.a ω)).count ≤ q.a.gainAt d U (q.menu c) ω at h₂
  rw [c.count (c.sub q.a ω)] at h₂
  exact h₁.trans ((le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 5)).trans h₂)

variable (c : Selection d U F y) (hh : 1/d.L^3 ≤ y) (hu : y ≤ 1/2) (hym : y < m)
  (A : Finset (Fin k)) (H : Fin k → ℝ) (hl : ∀ j ∈ A, 0 < H j)
  (hlt : ∀ j ∈ A, H j < y) (he : ∀ j ∈ A, d.ε^2 ≤ (H j)^2 * quad (cov U) (d.v j))

include hym hl hlt he

theorem sum_lower (ω : q.α) :
    (∑ j ∈ A, q.probe b (H j) j ω) - (∑ j ∈ A, (q.mark c hh hu).probe b (H j) j ω) ≤
      1540*q.a.gainAt d U (q.menu c) ω := by
  let J := (q.menu c).J ω
  let f (j : Fin k) := d.gain (q.a.X ω) y (cov U + cov (q.a.V ω)) J.rate j
  have hn (j) : 0 ≤ f j :=
    d.gain_nn _ _ ((factor_psd U).add (factor_psd (q.a.V ω))) (J.rate_psd d.p_pos c.hh) j
  rw [← sum_sub_distrib]
  have hs := sum_le_sum_of_subset_of_nonneg (subset_univ A) (f:=f) (fun i _ _ => hn i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 1540))
  rw [mul_sum]
  exact sum_le_sum fun j hj => q.probe_mark b c hh hu hym (hl j hj) (hlt j hj) (he j hj) ω

theorem batch :
    (∑ j ∈ c.S, q.value b y j) + (∑ j ∈ A, q.value b (H j) j) ≤
      (∑ j ∈ A, (q.mark c hh hu).value b (H j) j) +
        1541*((q.mark c hh hu).gain - q.gain) := by
  let g := q.a.gainAt d U (q.menu c)
  let u (j : Fin k) := q.probe b y j
  let w (j : Fin k) := q.probe b (H j) j
  let w' (j : Fin k) (ω : q.α) := (q.mark c hh hu).probe b (H j) j ω
  have ig : Integrable g q.μ := q.a.gain_integrable d U (q.menu c) q.mX q.mV
  have iu (j) (hj : j ∈ c.S) : Integrable (u j) q.μ :=
    q.probe_integrable b le_rfl (c.eps j hj)
  have iw (j) (hj : j ∈ A) : Integrable (w j) q.μ :=
    q.probe_integrable b (hlt j hj).le (he j hj)
  have iw' (j) (hj : j ∈ A) : Integrable (w' j) q.μ :=
    (q.mark c hh hu).probe_integrable b (hlt j hj).le (he j hj)
  have h₁ := integral_mono (integrable_finsetSum _ iu) ig (q.sum_due b c)
  have h₂ := integral_mono ((integrable_finsetSum _ iw).sub
    (integrable_finsetSum _ iw')) (ig.const_mul 1540)
    (q.sum_lower b c hh hu hym A H hl hlt he)
  simp only [Pi.sub_apply,Finset.sum_apply] at h₁ h₂
  rw [integral_finsetSum _ iu] at h₁
  rw [integral_sub (integrable_finsetSum _ iw) (integrable_finsetSum _ iw'),
    integral_finsetSum _ iw,integral_finsetSum _ iw',integral_const_mul] at h₂
  rw [q.mark_gain c hh hu,add_sub_cancel_left]
  change (∑ j ∈ c.S, ∫ ω, u j ω ∂q.μ) + (∑ j ∈ A, ∫ ω, w j ω ∂q.μ) ≤
    (∑ j ∈ A, ∫ ω, w' j ω ∂q.μ) + 1541*(∫ ω, g ω ∂q.μ)
  linarith only [h₁,h₂]

end Slicing.Paper.Motion.Run
end
end

@[expose] public section

/-! # §11. Scheduling disjoint row lists in order of decreasing height -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset Matrix MeasureTheory Slicing.Frame Clip
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {m y : ℝ}

structure Targets (d : LogData n k) (U : Rows n t) (F : Finset (Fin n)) where
  S : Finset (Fin k)
  H : Fin k → ℝ
  dir : Fin k → Fin n → ℝ
  unit : ∀ j ∈ S, ∑ i, (dir j i)^2 = 1
  support : ∀ j ∈ S, ∀ i ∉ F, dir j i = 0
  column : ∀ h i, (∑ j ∈ S with H j = h, (dir j i)^2) ≤ 2*d.L^6/d.p
  eps : ∀ j ∈ S, d.ε^2 ≤ (H j)^2*quad (cov U) (d.v j)
  size : ∀ j ∈ S, 2048*d.p*H j*quad (cov U) (d.v j) ≤ (d.v j ⬝ᵥ dir j)^2
  minimum : ∀ j ∈ S, 1/d.L^3 ≤ H j
  maximum : ∀ j ∈ S, H j ≤ 1/2

namespace Run

def Final (q : Run d U D F m 0) (b : Driver P) : Prop :=
  ∃ y, ∃ q₀ : Run d U D F m y, 1/d.L^3 ≤ y ∧
    ∃ (hy : 0 < y) (hym : y < m), q = q₀.advance b le_rfl hy hym

inductive Generated (b : Driver P) : {y : ℝ} → Run d U D F m y → Prop
  | start : Generated b (Run.start d U D F m)
  | advance {y l : ℝ} {q : Run d U D F m y} (hq : Generated b q)
      (hl : 0 ≤ l) (hly : l < y) (hym : y < m) :
      Generated b (q.advance b hl hly hym)
  | mark {y : ℝ} {q : Run d U D F m y} (hq : Generated b q) (c : Selection d U F y)
      (hh : 1/d.L^3 ≤ y) (hu : y ≤ 1/2) : Generated b (q.mark c hh hu)

end Run

namespace Targets
variable (p : Targets d U F) (b : Driver P)

theorem positive (j) (hj : j ∈ p.S) : 0 < p.H j :=
  lt_of_lt_of_le (by have := zero_lt_one.trans_le d.L_ge;positivity) (p.minimum j hj)

def group {A : Finset (Fin k)} (ha : A ⊆ p.S) {h : ℝ} (hh : 0 < h) :
    Selection d U F h where
  S := A.filter fun j => p.H j = h
  dir := p.dir
  unit j hj := p.unit j (ha (mem_filter.mp hj).1)
  support j hj := p.support j (ha (mem_filter.mp hj).1)
  column i := (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ha)
    (fun _ _ _ => sq_nonneg _)).trans (p.column h i)
  eps j hj := (mem_filter.mp hj).2 ▸ p.eps j (ha (mem_filter.mp hj).1)
  size j hj := (mem_filter.mp hj).2 ▸ p.size j (ha (mem_filter.mp hj).1)
  hh := hh

def due (q : Run d U D F m y) (A : Finset (Fin k)) :=
  ∑ j ∈ A, q.value b (p.H j) j

theorem execute (q : Run d U D F m y) (A : Finset (Fin k))
    (hq : Run.Generated b q) (hmin : 1/d.L^3 ≤ y)
    (hy : 0 < y) (hm : y < m) (ha : A ⊆ p.S) (hu : ∀ j ∈ A, p.H j < y) :
    ∃ q' : Run d U D F m 0, q'.j ≤ q.j + (A.image p.H).card ∧
      p.due b q A + 1541*q.gain ≤ 1541*q'.gain ∧ Run.Generated b q' ∧ q'.Final b := by
  induction A using Finset.strongInductionOn generalizing y with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|hne
    · exact ⟨q.advance b le_rfl hy hm,by simp [Run.advance],by simp [due],
        hq.advance le_rfl hy hm,y,q,hmin,hy,hm,rfl⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image A p.H hne
    let h := p.H i
    have hh := p.positive i (ha hi)
    have ht := hu i hi
    have h₁ := p.minimum i (ha hi)
    have h₂ := p.maximum i (ha hi)
    let c := p.group ha hh
    let R := A \ c.S
    have hc : c.S ⊆ A := filter_subset _ _
    have hi' : i ∈ c.S := mem_filter.mpr ⟨hi,rfl⟩
    have hr : R ⊂ A := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hi)).2 hi'⟩
    have hl (j) (hj : j ∈ R) : p.H j < h :=
      lt_of_le_of_ne (hmax _ (hr.1 hj)) (fun he =>
        (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hr.1 hj,he⟩))
    have hc' : R.image p.H ⊂ A.image p.H := by
      refine ⟨image_mono p.H hr.1,fun hs => ?_⟩
      obtain ⟨j,hj,he⟩ := mem_image.mp (hs (mem_image_of_mem p.H hi))
      exact (hl j hj).ne he
    let q₁ := q.advance b hh.le ht hm
    let q₂ := q₁.mark c h₁ h₂
    obtain ⟨q',hj',hg,hgen,hfin⟩ := ih R hr q₂
      ((hq.advance hh.le ht hm).mark c h₁ h₂) h₁ hh (ht.trans hm) (hr.1.trans ha) hl
    have hcnt := card_lt_card hc'
    refine ⟨q',?_,?_,hgen,hfin⟩
    · change q'.j ≤ q.j+1+(R.image p.H).card at hj'
      omega
    have hk : p.due b q A = p.due b q₁ A := by
      apply sum_congr rfl
      intro j hj
      exact (q.value_advance b hh.le ht hm (hmax j hj) (p.eps j (ha hj))).symm
    have he : p.due b q₁ A =
        p.due b q₁ R + (∑ j ∈ c.S, q₁.value b h j) := by
      unfold due
      rw [← sum_sdiff hc]
      exact congrArg (_ + ·) (sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2])
    have hb : (∑ j ∈ c.S, q₁.value b h j) + p.due b q₁ R ≤ p.due b q₂ R +
        1541*(q₂.gain - q₁.gain) :=
      q₁.batch b c h₁ h₂ (ht.trans hm) R p.H (fun j hj => p.positive j (ha (hr.1 hj)))
        hl (fun j hj => p.eps j (ha (hr.1 hj)))
    have hz : q₁.gain = q.gain := q.advance_gain b hh.le ht hm
    rw [hk,he]
    linarith only [hz,hb,hg]


theorem initial (D : Fin n → ℝ) (m : ℝ) {j : Fin k} (hj : j ∈ p.S) :
    (Run.start d U D F m).value b (p.H j) j =
      3/4*b.ball U (d.v j) (1-p.H j) (m-p.H j)
        (p.H j*Real.sqrt (quad (cov U) (d.v j))) (d.ell j+d.v j ⬝ᵥ D) := by
  have hh := (p.maximum j hj).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have hp := Run.base_pos (p.eps j hj)
  let V := combine U (0 : Rows n 0)
  have hz : cov V = cov U := by
    rw [show V = combine U (0 : Rows n 0) from rfl,cov_combine,
      show cov (0 : Rows n 0) = 0 by ext; simp [cov],add_zero]
  have he : V = U := by
    funext i j
    obtain ⟨j,rfl⟩ : ∃ j' : Fin t, Fin.castAdd 0 j' = j := ⟨j,rfl⟩
    exact Fin.append_left (U i) ((0 : Rows n 0) i) j
  let x := d.ell j + d.v j ⬝ᵥ D
  let R := quad (cov U) (d.v j)
  change (∫ _ : Unit, b.watch V (d.v j) R (p.H j) 1 m 1 x ∂Measure.dirac ()) = _
  rw [integral_const,probReal_univ,one_smul,Driver.watch,ite_eq_left rfl,hz,cutoff_start hp,
    b.strip_ball _ _ hh,he]

theorem terminal (D : Fin n → ℝ) (hm : 1 < m) :
    ∃ q : Run d U D F m 0, q.j ≤ (p.S.image p.H).card ∧
      (∑ j ∈ p.S, b.ball U (d.v j) (1-p.H j) (m-p.H j)
        (p.H j*Real.sqrt (quad (cov U) (d.v j))) (d.ell j+d.v j ⬝ᵥ D)) ≤
      2100*q.gain ∧ Run.Generated b q ∧ q.Final b := by
  obtain ⟨q,hj,hg,hgen,hfin⟩ := p.execute b (Run.start d U D F m) p.S .start
    (div_le_self zero_le_one (one_le_pow₀ d.L_ge)) zero_lt_one hm
    (Subset.refl _) (fun j hj => (p.maximum j hj).trans_lt (by norm_num))
  refine ⟨q,by simpa [Run.start] using hj,?_,hgen,hfin⟩
  rw [due,Run.start_gain,mul_zero,add_zero] at hg
  rw [sum_congr rfl (fun j hj => p.initial b D m hj),← mul_sum] at hg
  have hn : 0 ≤ q.gain := integral_nonneg fun ω => (mul_nonneg (by norm_num : (0:ℝ) ≤ 5)
    (q.counts ω)).trans (q.five ω)
  linarith only [hg,hn]

end Targets
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. The initial run without any selections -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α} {G : Ω → Fin n → ℝ}
    {p : Params s.data} {K R : ℝ} (b : x.Blocks S U)


theorem atPoint_zero (μ : Measure α) (ξ : α → Fin t → ℝ) (hz : ∀ ω, a.Z ω = 0) (ω) :
    b.atPoint μ a ξ ω = x.origin + b.rawClip (ξ ω) := by
  have hr := div_nonneg s.d.r_nn (pow_nonneg (zero_le_one.trans s.d.L_ge) 20)
  have he : a.error μ s.d ω = 0 := by
    ext i
    simp [History.error,centeredError,truncError,hz,
      Tracks.limit,min_eq_right hr,max_eq_right (neg_nonpos.mpr hr)]
  rw [atPoint,hz,he,add_zero,add_zero]

variable (x : Input w) (U : Rows n t) (d : Driver μ)

def firstRun : Run s.d U x.origin w.F₀ x.height 0 :=
  (Run.start s.d U x.origin w.F₀ x.height).advance d le_rfl zero_lt_one
    (by linarith only [x.height_bounds.1])

theorem first_zero (ω : (firstRun x U d).α) : (firstRun x U d).a.Z ω = 0 := by
  have hz (g : Fin t → ℝ) : vector (0 : Rows n t) g = 0 := by ext; simp [vector,gaussian]
  have hv (g : Fin 0 → ℝ) : vector (0 : Rows n 0) g = 0 := by ext; simp [vector,gaussian]
  simp [firstRun,Run.advance,Run.start,History.start,History.across,
    Driver.nextX,Driver.displacement,horizontal,vector_combine,hz,hv]

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. Centered moments of the perturbation after smoothing -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory
variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
  {P : Measure α} [IsProbabilityMeasure P] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {w e : α → ℝ} {W : Ω → ℝ} {δ : ℝ}

private theorem xi_zero : (∫ x, xi x ∂unif) = 0 := by
  apply eq_zero_of_neg_eq
  have he := integral_map (μ := unif) unif_neg.measurable.aemeasurable
    (f := xi) xi_continuous.aestronglyMeasurable
  rw [unif_neg.map_eq] at he
  simpa only [xi_neg,integral_neg] using he.symm

def smErr (w e : α → ℝ) (W : Ω → ℝ) (δ : ℝ) (z : α × (ℝ × ℝ) × Ω) :=
  e z.1 + δ*xi z.2.1.1*(w z.1+e z.1) + δ*((3+xi z.2.1.2)/4)*W z.2.2

theorem weight_le (y : ℝ) : |(3+xi y)/4| ≤ 1 := by
  obtain ⟨ha,hb⟩ := abs_le.mp (xi_bound y)
  exact abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩

private theorem smErr_sq {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (w e W x y : ℝ) :
    (e+δ*xi x*(w+e)+δ*((3+xi y)/4)*W)^2 ≤ 10*e^2 + 10*δ^2*(w^2+W^2) := by
  let a := δ*xi x*(w+e)
  let b := δ*((3+xi y)/4)*W
  have h₁ : a^2 ≤ δ^2*(w+e)^2 := by
    unfold a
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
      (by rw [←sq_abs];exact pow_le_one₀ (abs_nonneg _) (xi_bound _))) (sq_nonneg _)
  have h₂ : b^2 ≤ δ^2*W^2 := by
    unfold b
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
      (by rw [←sq_abs];exact pow_le_one₀ (abs_nonneg _) (weight_le _))) (sq_nonneg _)
  change (e+a+b)^2 ≤ _
  linarith only [h₁,h₂,sq_nonneg (e-a),sq_nonneg (e-b),sq_nonneg (a-b),sq_nonneg e,
    mul_nonneg (sq_nonneg δ) (sq_nonneg (w-e)),mul_nonneg (sq_nonneg δ) (sq_nonneg w),
    mul_nonneg (sq_nonneg δ) (sq_nonneg W),
    mul_le_mul_of_nonneg_right (pow_le_one₀ hδ hδ' (n:=2)) (sq_nonneg e)]

set_option maxHeartbeats 900000 in
theorem smErr_moment (hw : Measurable w) (hw₂ : Integrable (fun a => (w a)^2) P)
    (he : Integrable e P) (he₂ : Integrable (fun a => (e a)^2) P)
    (he₀ : (∫ a, e a ∂P) = 0) (hW : Measurable W) (hW₂ : Integrable (fun a => (W a)^2) Q)
    (hW₀ : (∫ a, W a ∂Q) = 0) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    let ν := P.prod ((unif.prod unif).prod Q)
    let f := smErr w e W δ
    Integrable f ν ∧ Integrable (fun z => (f z)^2) ν ∧
      (∫ z, f z ∂ν) = 0 ∧ (∫ z, (f z)^2 ∂ν) ≤
      10*(∫ a, (e a)^2 ∂P) + 10*δ^2*((∫ a, (w a)^2 ∂P)+(∫ a, (W a)^2 ∂Q)) := by
  intro ν f
  let V := (unif.prod unif).prod Q
  have hw₁ := ((memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr hw₂).integrable
    (by norm_num)
  have hW₁ := ((memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mpr hW₂).integrable
    (by norm_num)
  have hξ := xi_continuous.measurable
  have h₁ : Integrable (fun y : (ℝ × ℝ) × Ω => δ * xi y.1.1) V := by
    have h : Integrable xi unif := Integrable.of_bound hξ.aestronglyMeasurable 1
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact xi_bound _)
    exact ((h.comp_fst _).comp_fst _).const_mul _
  have h₂ : Integrable (fun y : ℝ × ℝ => δ*((3+xi y.2)/4)) (unif.prod unif) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) δ (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hδ]
    exact mul_le_of_le_one_right hδ (weight_le _)
  have h₃ := (hw₁.add he).mul_prod h₁
  have h₄ := h₂.mul_prod hW₁
  have h₅ := (he.comp_fst V).add h₃
  have h₆ := h₄.comp_snd P
  have hf : Integrable f ν := by
    exact (h₅.add h₆).congr (ae_of_all _ fun z => by simp [f,smErr]; ring)
  have h₇ := he₂.comp_fst V
  have h₈ := hw₂.comp_fst V
  have h₉ := (hW₂.comp_snd (unif.prod unif)).comp_snd P
  have ht := (h₇.const_mul 10).add ((h₈.add h₉).const_mul (10*δ^2))
  have hi : Integrable (fun z => (f z)^2) ν := by
    refine ht.mono' (hf.aemeasurable.pow_const _).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact smErr_sq hδ hδ' _ _ _ _ _
  refine ⟨hf,hi,?_,(integral_mono hi ht (fun z => smErr_sq hδ hδ' _ _ _ _ _)).trans_eq ?_⟩
  · have hx : (∫ y : (ℝ × ℝ) × Ω, δ*xi y.1.1 ∂V) = 0 := by
      rw [integral_const_mul,integral_fun_fst (fun y : ℝ × ℝ => xi y.1),integral_fun_fst xi,xi_zero]
      simp
    simp only [f,smErr,mul_comm (δ*xi _) (_+_)]
    rw [integral_add (f := fun z : α × (ℝ × ℝ) × Ω => e z.1+(w z.1+e z.1)*(δ*xi z.2.1.1)) h₅ h₆,
      integral_add (g:=fun z : α × (ℝ × ℝ) × Ω => (w z.1+e z.1)*(δ*xi z.2.1.1)) (he.comp_fst V) h₃,
      integral_fun_fst e,integral_prod_mul (fun a => w a+e a) (fun y : (ℝ × ℝ) × Ω => δ*xi y.1.1),integral_fun_snd
        (fun z : (ℝ × ℝ) × Ω => δ*((3+xi z.1.2)/4)*W z.2),integral_prod_mul (fun z : ℝ × ℝ => δ*((3+xi z.2)/4)) W,he₀,hW₀,hx]
    simp
  · rw [integral_add' (h₇.const_mul _) ((h₈.add h₉).const_mul _),integral_const_mul,
      integral_const_mul,integral_add' h₈ h₉,
      integral_fun_fst (fun z => e z^2),integral_fun_fst (fun z => w z^2),
      integral_fun_snd (fun z : (ℝ × ℝ) × Ω => W z.2^2),integral_fun_snd (fun z => W z^2)]
    simp

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5.1 (27). Feasibility of every terminal point -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
open scoped Classical
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}

namespace Blocks
variable (b : x.Blocks S U)

def mainScalar (z : Fin t → ℝ) :=
  Tracks.limit (1/32) (gaussian b.a z) + Tracks.limit (1/32) (gaussian b.e z)
def sideScalar (z : Fin t → ℝ) :=
  Tracks.limit (1/32) (gaussian b.b z) + Tracks.limit (1/32) (gaussian b.e z)

theorem scalar_abs (z : Fin t → ℝ) :
    |b.mainScalar z| ≤ 1/16 ∧ |b.sideScalar z| ≤ 1/16 := by
  have hs (u v : ℝ) : |Tracks.limit (1/32) u + Tracks.limit (1/32) v| ≤ 1/16 :=
    (abs_add_le _ _).trans ((add_le_add (Tracks.limit_abs (by norm_num) _)
      (Tracks.limit_abs (by norm_num) _)).trans_eq (by norm_num))
  exact ⟨hs _ _,hs _ _⟩

theorem atPoint_off (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j)
    (ξ : α → Fin t → ℝ) (ω : α) {i : Fin n} (hi : i ∉ w.F₀) :
    b.atPoint μ a ξ ω i =
      (1+b.mainScalar (ξ ω))*w.Dstar i + (1+b.sideScalar (ξ ω))*x.Y i := by
  have hr : 0 ≤ s.d.r/12 := by exact div_nonneg s.d.r_nn (by norm_num)
  have hz : Tracks.limit (s.d.r/12) (vector b.A (ξ ω) i) = 0 := by
    rw [b.free_zero _ hi,Tracks.limit,min_eq_right hr,max_eq_right (neg_nonpos.mpr hr)]
  simp only [atPoint,origin,Pi.add_apply,rawClip,Pi.smul_apply,smul_eq_mul,hz,
    ht.extra_zero i hi,ht.error_off ω i hi,Input.d,ite_eq_right hi,x.hD₀ i hi,
    mainScalar,sideScalar]
  ring

theorem scale (hL : 100 ≤ s.d.L) :
    s.d.r/s.d.L^10 ≤ s.d.r/1000 ∧ 2*(s.d.r/s.d.L^20) ≤ s.d.r/1000 := by
  have hl : 10000 ≤ s.d.L^2 := by linarith only [pow_le_pow_left₀ (by norm_num) hL 2]
  have hs : 1000 ≤ s.d.L^10 := (by linarith only [hl] : 1000 ≤ s.d.L^2).trans
    (pow_le_pow_right₀ s.d.L_ge (by decide))
  have ht : 2000 ≤ s.d.L^20 := (by linarith only [hl] : 2000 ≤ s.d.L^2).trans
    (pow_le_pow_right₀ s.d.L_ge (by decide))
  exact ⟨div_le_div_of_nonneg_left s.d.r_nn (by norm_num) hs,
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left s.d.r_nn (by norm_num) ht)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)⟩

theorem atPoint_free (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j)
    (hY : ∀ i, |x.Y i| ≤ s.d.r/s.d.L^10) (hL : 100 ≤ s.d.L)
    (ξ : α → Fin t → ℝ) (ω : α) {i : Fin n} (hi : i ∈ w.F₀) :
    |b.atPoint μ a ξ ω i| ≤ 3*s.d.r/4 := by
  have hd : |w.Dstar i| ≤ s.d.r/8 :=
    le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hr := s.d.r_nn
  have hds : |x.D i| ≤ 52/100*s.d.r := x.hD i
  have hy := (hY i).trans (scale hL).1
  have he := (ht.error_bound (by linarith only [x.height_bounds.1]) x.height_bounds.2.le i ω).trans
    (scale hL).2
  have hf := Tracks.limit_abs (div_nonneg hr (by norm_num : (0:ℝ) ≤ 12))
    (vector b.A (ξ ω) i)
  have hA := mul_le_mul (Tracks.limit_abs (by norm_num : (0:ℝ) ≤ 1/32) (gaussian b.a (ξ ω)))
    hd (abs_nonneg _) (by norm_num)
  have hB := mul_le_mul (Tracks.limit_abs (by norm_num : (0:ℝ) ≤ 1/32) (gaussian b.b (ξ ω)))
    hy (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hA hB
  simp only [atPoint,origin,Pi.add_apply,rawClip,Pi.smul_apply,smul_eq_mul,
    Input.d,ite_eq_left hi,mul_zero,add_zero]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add hd ((abs_add_le _ _).trans (add_le_add hds hy))))
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hf hA)) hB))
      he))).trans ?_)
  linarith only [hr]

theorem radius (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j)
    (hY : ∀ i, |x.Y i| ≤ s.d.r/s.d.L^10) (hL : 100 ≤ s.d.L) (ω : α) :
    ‖b.atPoint μ a ξ ω‖ ≤ max (3*s.d.r/4)
      ((1+b.mainScalar (ξ ω))*‖w.Dstar‖+2*(s.d.r/s.d.L^10)) := by
  have hr := s.d.r_nn
  apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (by positivity))).mpr
  intro i
  rw [Real.norm_eq_abs]
  by_cases hi : i ∈ w.F₀
  · exact le_max_of_le_left (b.atPoint_free ht hY hL ξ ω hi)
  rw [b.atPoint_off ht ξ ω hi]
  obtain ⟨ha,hb⟩ := b.scalar_abs (ξ ω)
  have hd : |w.Dstar i| ≤ ‖w.Dstar‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm w.Dstar i
  have ha' : 0 ≤ 1+b.mainScalar (ξ ω) := by linarith only [(abs_le.mp ha).1]
  have hb' : |1+b.sideScalar (ξ ω)| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith only [hb]
  refine le_max_of_le_right ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg ha']
  exact add_le_add (mul_le_mul_of_nonneg_left hd ha')
    (mul_le_mul hb' (hY i) (abs_nonneg _) (by norm_num))

theorem box (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j)
    (h22 : w.Eq22) (hY : ∀ i, |x.Y i| ≤ s.d.r/s.d.L^10) (hL : 100 ≤ s.d.L) (ω : α) :
    ‖b.atPoint μ a ξ ω‖ ≤ s.d.r := by
  have hr := s.d.r_nn
  have hd : ‖w.Dstar‖ ≤ 7*s.d.r/8 := h22.2.2
  have ha : 1+b.mainScalar (ξ ω) ≤ 17/16 := by
    linarith only [(abs_le.mp (b.scalar_abs (ξ ω)).1).2]
  exact (b.radius ht hY hL ω).trans (max_le (by linarith only [hr])
    (by linarith only [mul_le_mul ha hd (norm_nonneg _) (by norm_num),(scale hL).1,hr]))

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. Exact upper trace of all the selected extra motions -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Finset Slicing.Frame Clip
open Slicing.Body (law)
variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {n t r k j : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
    {F : Finset (Fin n)} {h m l : ℝ} {a : History α n r}

def History.traceY (a : History α n r) (ω : α) := a.y ω*(cov (a.V ω)).trace

namespace Trip

private structure TraceState (a : History α n r) (μ : Measure α) (p : ℝ) : Prop where
  mV : Measurable a.V
  iN : Integrable a.N μ
  iY : Integrable a.traceY μ
  eq : (∫ ω, a.traceY ω ∂μ) = (∫ ω, a.N ω ∂μ)/p

private theorem TraceState.across (hs : TraceState a μ d.p) (ha : Trip d U D F m μ a h j)
    (b : Driver P) (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) :
    TraceState (a.across U b l h m) (μ.prod (P.prod (law (t+r)))) d.p := by
  have hy := ha.base_y_meas
  have hb := ha.base_boundary
  have ht : Measurable (fun z : α × Ω × (Fin (t+r) → ℝ) => (cov (a.V z.1)).trace) := by
    have hv := meas_cov (hs.mV.comp (measurable_fst (β := Ω × (Fin (t+r) → ℝ))))
    exact Finset.measurable_fun_sum _ fun i _ => hv.eval_matrix
  have hm := (b.meas_nextY l h m (hy.comp measurable_fst) measurable_snd.fst).mul ht
  have h1 := hl.trans (hlh.le.trans hhm.le)
  have ho : ∀ᵐ z ∂μ.prod (P.prod (law (t+r))), 0 ≤ (a.across U b l h m).traceY z := by
    filter_upwards [b.across_mean_boundary (r := t+r) hlh hhm hy hb] with z hz
    exact mul_nonneg (hz.elim (fun e => hl.trans_eq e.symm) (fun e => h1.trans_eq e.symm))
      (factor_psd (a.V z.1)).trace_nonneg
  have hh := tower_eq hm ho hs.iY
  have he := hh (by
    filter_upwards [hb] with ω hw
    rcases hw with hw|hw
    · simp only [Pi.mul_apply,Function.comp_apply,History.traceY,hw,Driver.nextY,ite_true]
      refine ⟨((b.height_integrable hlh hhm).comp_fst (law (t+r))).mul_const _,?_⟩
      rw [integral_mul_const,integral_fun_fst (fun z => l+b.endpoint (h-l) (m-l) z),
        probReal_univ,one_smul,b.height_mean hlh hhm]
    · simp only [Pi.mul_apply,Function.comp_apply,History.traceY,hw,Driver.nextY,ite_eq_right hhm.ne',integrable_const,
        integral_const,probReal_univ,one_smul,and_self])
  refine ⟨hs.mV.comp measurable_fst,hs.iN.comp_fst _,he.1,?_⟩
  simp only [History.across,integral_fun_fst a.N,probReal_univ,one_smul]
  exact he.2.trans hs.eq

private theorem TraceState.insert (hs : TraceState a μ d.p)
    (U : Rows n t) (M : Menu α n F d.p d.L h) (miss : a.Missed M) :
    TraceState (a.insert d U M) μ d.p := by
  have hi := M.integrable_apply μ (fun J => (J.count : ℝ))
  have hp := d.p_pos
  have hh := M.hh
  have he : (a.insert d U M).traceY = fun ω => a.traceY ω + (M.J ω).count/d.p := by
    funext ω
    simp only [History.traceY,History.insert,cov_combine,M.cov_factor,trace_add,
      mul_add,Jump.rate_trace]
    by_cases hx : a.y ω = h
    · rw [hx]; field_simp
    · simp [miss ω hx]
  refine ⟨meas_combine hs.mV M.factor_meas,hs.iN.add hi,?_,?_⟩
  · rw [he]; exact hs.iY.add (hi.div_const _)
  · rw [he,integral_add hs.iY (hi.div_const _),integral_div,hs.eq,← add_div]
    simp only [History.insert]
    rw [integral_add hs.iN hi]

private theorem traceState (ha : Trip d U D F m μ a h j) :
    TraceState a μ d.p := by
  induction ha with
  | start =>
    have hz : cov (0 : Rows n 0) = 0 := by ext; simp [cov]
    refine ⟨measurable_const,integrable_const _,?_,?_⟩ <;> simp [History.traceY,History.start,hz]
  | across old b hl hlh hhm ih => exact ih.across old b hl hlh hhm
  | insert _ M miss _ _ ih => exact ih.insert U M miss

theorem upper_trace (ha : Trip d U D F m μ a 0 j) :
    Integrable (fun ω => (a.y ω)^2*(cov (a.V ω)).trace) μ ∧
    (∫ ω, (a.y ω)^2*(cov (a.V ω)).trace ∂μ) = m*(∫ ω, a.N ω ∂μ)/d.p := by
  have he : (fun ω => (a.y ω)^2*(cov (a.V ω)).trace) =ᵐ[μ] fun ω => m*a.traceY ω := by
    filter_upwards [ha.base_boundary] with ω hw
    rcases hw with hh|hh <;> simp only [History.traceY,hh] <;> ring
  refine ⟨(ha.traceState.iY.const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,ha.traceState.eq,mul_div_assoc]
end Trip
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. A second-moment bound for any fixed list of linear forms on the jumps -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Finset Slicing.Frame Clip
open Slicing.Body (law)
variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {n t r k j f : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
    {F : Finset (Fin n)} {h m l C A : ℝ} {a : History α n r} {v : Rows f n}

def History.mass (a : History α n r) (v : Rows f n) (m : ℝ) (ω : α) :=
  weighted v (fun _ => 1) m (a.y ω) (a.Z ω) (cov (a.V ω))

namespace Trip

private structure Moment (a : History α n r) (μ : Measure α) (v : Rows f n)
    (m : ℝ) (j : ℕ) (C A : ℝ) : Prop where
  mv : Measurable a.V
  mz : Measurable a.Z
  iN : Integrable a.N μ
  im : Integrable (a.mass v m) μ
  le : (∫ ω, a.mass v m ω ∂μ) ≤ C*(∫ ω, a.N ω ∂μ)+j*A

private theorem Moment.across (hs : Moment a μ v m j C A) (ha : Trip d U D F m μ a h j)
    (b : Driver P) (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) :
    Moment (a.across U b l h m) (μ.prod (P.prod (law (t+r)))) v m j C A := by
  have hv : Measurable (fun ω => combine (0 : Rows n t) (a.V ω)) :=
    meas_combine measurable_const hs.mv
  have he := b.across_weighted v (fun _ => 1) (fun _ => zero_lt_one)
    hl hlh hhm ha.base_y_meas hv hs.mz ha.base_boundary
    (by simp only [cov_zero_left]; exact hs.im)
  simp only [cov_zero_left] at he
  refine ⟨hs.mv.comp measurable_fst,b.meas_nextX l h m (hv.comp measurable_fst)
    (ha.base_y_meas.comp measurable_fst) (hs.mz.comp measurable_fst) measurable_snd,
    hs.iN.comp_fst _,he.1,?_⟩
  simp only [History.across,integral_fun_fst a.N,probReal_univ,one_smul]
  exact he.2.trans_le hs.le

private theorem Moment.insert (hs : Moment a μ v m j C A)
    (U : Rows n t) (M : Menu α n F d.p d.L h) (miss : a.Missed M)
    (hc : ∀ J : Jump n F d.p d.L h, (h*(m-h)+h/m)*(∑ i, quad J.rate (v i)) ≤
      C*J.count+A) :
    Moment (a.insert d U M) μ v m (j+1) C A := by
  let g := fun J : Jump n F d.p d.L h => (h*(m-h)+h/m)*(∑ i, quad J.rate (v i))
  have hg := M.integrable_apply μ g
  have hi := M.integrable_apply μ (fun J => (J.count:ℝ))
  have hh := integral_mono hg ((hi.const_mul C).add (integrable_const A)) (fun ω => hc (M.J ω))
  rw [integral_add' (hi.const_mul C) (integrable_const _),integral_const_mul C,integral_const,
    probReal_univ,one_smul] at hh
  have he : (a.insert d U M).mass v m = fun ω => a.mass v m ω + g (M.J ω) := by
    funext ω
    simp only [History.mass,History.insert,cov_combine,M.cov_factor,g]
    by_cases hy : a.y ω = h
    · simp only [hy,weighted_jump,div_one]
    · simp [miss ω hy,quad]
  refine ⟨meas_combine hs.mv M.factor_meas,hs.mz,hs.iN.add hi,?_,?_⟩
  · rw [he]; exact hs.im.add hg
  · rw [he,integral_add hs.im hg]
    simp only [History.insert]
    rw [integral_add hs.iN hi,Nat.cast_add,Nat.cast_one]
    exact (add_le_add hs.le hh).trans_eq (by ring)

private theorem moment (ha : Trip d U D F m μ a h j)
    (hc : ∀ y, 1/d.L^3 ≤ y → y ≤ 1/2 → ∀ J : Jump n F d.p d.L y,
      (y*(m-y)+y/m)*(∑ i, quad J.rate (v i)) ≤ C*J.count+A) :
    Moment a μ v m j C A := by
  induction ha with
  | start =>
    have hz : cov (0 : Rows n 0) = 0 := by ext; simp [cov]
    refine ⟨measurable_const,measurable_const,integrable_const _,?_,?_⟩ <;>
      simp [History.mass,History.start,weighted_split,hz,quad]
  | across old b hl hlh hhm ih => exact ih.across old b hl hlh hhm
  | insert _ M miss hh half ih => exact ih.insert U M miss (hc _ hh half)

theorem mass_le (ha : Trip d U D F m μ a 0 j) (hm : 0 < m)
    (hc : ∀ y, 1/d.L^3 ≤ y → y ≤ 1/2 → ∀ J : Jump n F d.p d.L y,
      (y*(m-y)+y/m)*(∑ i, quad J.rate (v i)) ≤ C*J.count+A) :
    (∫ ω, ∑ i, (v i ⬝ᵥ a.Z ω)^2 ∂μ) ≤ C*(∫ ω, a.N ω ∂μ)+j*A := by
  have hs := ha.moment hc
  have he : ∀ᵐ ω ∂μ, (∑ i, (v i ⬝ᵥ a.Z ω)^2) ≤ a.mass v m ω := by
    filter_upwards [ha.base_boundary] with ω hw
    rw [History.mass,weighted_terminal _ _ _ _ _ _ hm hw]
    simp only [div_one]
    refine le_add_of_nonneg_right ?_
    split
    · exact sum_nonneg fun i _ => quad_nn (factor_psd _) _
    · exact le_rfl
  have hi : Integrable (fun ω => ∑ i, (v i ⬝ᵥ a.Z ω)^2) μ := by
    have := hs.mz
    exact hs.im.mono_nonneg (by unfold dotProduct; fun_prop)
      (ae_of_all _ fun ω => sum_nonneg fun _ _ => sq_nonneg _) he
  exact (integral_mono_ae hi hs.im he).trans hs.le

end Trip
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. Expected squared norm and diagonal bounds for the jump noise -/
noncomputable section
namespace Slicing.Paper.Motion.Trip
open MeasureTheory Matrix Finset Slicing.Frame Clip
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {n t r k j : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
    {F : Finset (Fin n)} {m : ℝ} {a : History α n r}

private theorem factor_le {y : ℝ} (hm : 3/2 ≤ m) (hm' : m ≤ 2) (hy : 0 ≤ y) :
    y*(m-y)+y/m ≤ 3*y := by
  linarith only [div_le_self hy (by linarith only [hm] : 1 ≤ m),
    mul_le_mul_of_nonneg_left hm' hy,sq_nonneg y]

theorem extra_energy (ha : Trip d U D F m μ a 0 j) (hm : 3/2 ≤ m) (hm' : m ≤ 2) :
    (∑ i, ∫ ω, a.Z ω i ^ 2 ∂μ) ≤ 3/d.p*(∫ ω, a.N ω ∂μ) := by
  have hp := d.p_pos
  have hl := zero_lt_one.trans_le d.L_ge
  have h₀ : 0 < m := by linarith
  have h : ∀ y, 1/d.L^3 ≤ y → y ≤ 1/2 → ∀ J : Jump n F d.p d.L y,
      (y*(m-y)+y/m)*(∑ i, J.rate i i) ≤ (3/d.p)*J.count+0 := by
    intro y hy _ J
    have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
    change _*J.rate.trace ≤ _
    rw [J.rate_trace,add_zero]
    exact (mul_le_mul_of_nonneg_right (factor_le hm hm' hy'.le)
      (by positivity : (0:ℝ) ≤ J.count/(d.p*y))).trans_eq (by field_simp)
  have hb := ha.mass_le h₀ (C := 3/d.p) (A := 0) (v := fun i => Pi.single i 1)
    (by simpa only [quad,single_one_dotProduct,mulVec_single_one,Matrix.col_apply] using h)
  simp only [single_one_dotProduct,mul_zero,add_zero] at hb
  rw [integral_finsetSum _ (fun i _ => (ha.extra_int i hm hm').2.2)] at hb
  exact hb

theorem extra_diag (ha : Trip d U D F m μ a 0 j) (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (hj : (j:ℝ) ≤ d.L) (i : Fin n) :
    (∫ ω, a.Z ω i ^ 2 ∂μ) ≤ 4*d.L^10/d.p^2 := by
  have hp := d.p_pos
  have hl := zero_lt_one.trans_le d.L_ge
  have h₀ : 0 < m := by linarith
  have h : ∀ y, 1/d.L^3 ≤ y → y ≤ 1/2 → ∀ J : Jump n F d.p d.L y,
      (y*(m-y)+y/m)*J.rate i i ≤ 4*d.L^9/d.p^2 := by
    intro y hy hy' J
    have h₁ : 0 < y := lt_of_lt_of_le (by positivity) hy
    have hj' : y*(m-y)+y/m ≤ 2 := (factor_le hm hm' h₁.le).trans (by linarith)
    exact (mul_le_mul hj' (J.rate_diag hp d.L_ge hy i)
      (J.rate_psd hp h₁).diag_nonneg (by norm_num)).trans_eq (by ring)
  have hb := ha.mass_le h₀ (C := 0) (A := 4*d.L^9/d.p^2) (v := fun _ : Fin 1 => Pi.single i 1)
    (by simpa only [quad,single_one_dotProduct,mulVec_single_one,Matrix.col_apply,zero_mul,
      zero_add,Fin.sum_univ_one] using h)
  simp only [single_one_dotProduct,zero_mul,zero_add,Fin.sum_univ_one] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_right hj (by positivity :
    0 ≤ 4*d.L^9/d.p^2)).trans_eq (by ring))

end Slicing.Paper.Motion.Trip
end
end

@[expose] public section

/-! # §5.1 (27). Centering and variance of the clipped extra motion -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
open scoped Classical
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}

namespace Blocks

private theorem variance {R : ℝ} (hR : 0 ≤ R) {X : α → ℝ}
    (hx : Measurable X) (hi : Integrable X μ) (hi₂ : Integrable (fun ω => X ω ^ 2) μ)
    (he : (∫ ω, X ω ∂μ) = 0) :
    let f := fun ω => X ω + centeredError μ R X ω
    Integrable f μ ∧ (∫ ω, f ω ∂μ) = 0 ∧ Integrable (fun ω => f ω ^ 2) μ ∧
      (∫ ω, f ω ^ 2 ∂μ) ≤ ∫ ω, X ω ^ 2 ∂μ := by
  let Y := fun ω => Tracks.limit R (X ω)
  let c := ∫ ω, Y ω ∂μ
  have hy : Measurable Y := by unfold Y Tracks.limit; fun_prop
  have hi' : Integrable Y μ := Integrable.of_bound hy.aestronglyMeasurable R
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact Tracks.limit_abs hR _)
  have hj : Integrable (fun ω => (Y ω)^2) μ :=
    hi₂.mono_nonneg (hy.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => Tracks.limit_square hR _)
  have h₁ (ω) : X ω + centeredError μ R X ω = Y ω - c := by
    change X ω + (Y ω - X ω - ∫ u, Y u - X u ∂μ) = _
    rw [integral_sub hi' hi,he,sub_zero]
    unfold c
    ring
  dsimp only
  simp_rw [h₁]
  have h₂ (ω) : (Y ω - c)^2 = (Y ω)^2 - 2*c*Y ω + c^2 := by ring
  simp_rw [h₂]
  have hsub : Integrable (fun ω => (Y ω)^2 - 2*c*Y ω) μ := hj.sub (hi'.const_mul _)
  refine ⟨hi'.sub (integrable_const _),?_,hsub.add (integrable_const _),?_⟩
  · rw [integral_sub hi' (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  rw [integral_add hsub (integrable_const _),integral_sub hj (hi'.const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  have h₃ := integral_mono hj hi₂ (fun _ => Tracks.limit_square hR _)
  change (∫ ω, (Y ω)^2 ∂μ) - 2*c*c + c^2 ≤ _
  linarith only [h₃,sq_nonneg c]

theorem jump_center (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j) (i : Fin n) :
    let f := fun ω => a.Z ω i + a.error μ s.d ω i
    Integrable f μ ∧ (∫ ω, f ω ∂μ) = 0 ∧ Integrable (fun ω => f ω ^ 2) μ ∧
      (∫ ω, f ω ^ 2 ∂μ) ≤ ∫ ω, a.Z ω i ^ 2 ∂μ := by
  have hm : 3/2 ≤ x.height := by linarith only [x.height_bounds.1]
  obtain ⟨hx,hi,hi₂⟩ := ht.extra_int i hm x.height_bounds.2.le
  exact variance (R:=s.d.r/s.d.L^20)
    (div_nonneg s.d.r_nn (pow_nonneg (zero_le_one.trans s.d.L_ge) _)) hx hi hi₂
      (ht.extra_mean i hm x.height_bounds.2.le)

variable (b : x.Blocks S U)

theorem raw_int (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J) (i : Fin n) :
    Integrable (fun ω => b.rawClip (ξ ω) i) μ := by
  have hm : Measurable (fun ω => b.rawClip (ξ ω) i) :=
    (measurable_pi_apply i).comp (b.rawClip_cont.measurable.comp ht.meas)
  let B := s.d.r/12 + 1/32*|w.Dstar i| + 1/32*|x.Y i| + 1/32*|x.d i|
  refine Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun ω => ?_)
  have hr := s.d.r_nn
  have hv (u : Fin t → ℝ) (v : ℝ) :
      |Tracks.limit (1/32) (gaussian u (ξ ω))*v| ≤ 1/32*|v| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Tracks.limit_abs (by norm_num) _) (abs_nonneg _)
  rw [Real.norm_eq_abs]
  simp only [rawClip,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (Tracks.limit_abs (by positivity) _) (hv _ _))) (hv _ _)))
    (hv _ _))

theorem center (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J) (i : Fin n) :
    (∫ ω, b.atPoint μ a ξ ω i - x.origin i ∂μ) = 0 := by
  obtain ⟨hi,he,_⟩ := jump_center ht.trip i
  have h := (b.mean ht (Pi.single i 1)).1
  simp only [single_one_dotProduct] at h
  simp only [atPoint,Pi.add_apply,add_sub_cancel_left]
  rw [integral_add (b.raw_int ht i) hi,h,he,add_zero]

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1 (27). Energy of the terminal test after clipping and centering -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
open scoped Classical
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}

namespace Blocks
variable {p : Params s.data} {K L' : ℝ} (b : x.Blocks S U)

private theorem cauchy4 (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b-c-d)]

theorem coordinate_error (i : Fin n) (h : x.Optimal S)
    (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (sc : p.Scale K L') (hθ : x.θ = p.θ) (hc : x.c = p.c ∨ s.finalRange = false) :
    let e := fun ω => b.rawClip (ξ ω) i - vector U (ξ ω) i
    Integrable (fun ω => e ω ^ 2) μ ∧ (∫ ω, e ω ^ 2 ∂μ) ≤ 4*(L'⁻¹)^250*S i i := by
  have ht₁ : 1000*(30*Real.log L')*Real.sqrt x.θ ≤ 1/32 := by rw [hθ]; exact sc.theta
  have ht₂ : 1000*(30*Real.log L')*Real.sqrt b.β ≤ 1/32 :=
    sc.beta (by
      rcases hc with hc|hf
      · simpa only [Input.limit,hc] using b.hb.2
      · have hf' : s.data.finalRange = false := hf
        simpa only [Input.limit,hf',Bool.false_eq_true,ite_false] using b.hb.2)
  have hm : 3/2 ≤ x.height := le_trans (by norm_num) x.height_bounds.1
  obtain ⟨h₀,g₀⟩ := ht.coordinate_clip b.A i hm x.height_bounds.2.le sc.scale_ge
    (sc.coordinate ((b.free_diag i).trans (h.diag i)))
  obtain ⟨h₁,g₁⟩ := scalar_mean i ht b.sa sc.scale_ge ht₁
  obtain ⟨h₂,g₂⟩ := scalar_mean i ht b.sb sc.scale_ge ht₁
  obtain ⟨h₃,g₃⟩ := scalar_mean i ht b.se sc.scale_ge ht₂
  have f₁ := h₁.mul_const (w.Dstar i ^ 2)
  have f₂ := h₂.mul_const (x.Y i ^ 2)
  have f₃ := h₃.mul_const (x.d i ^ 2)
  have hi := (((h₀.add f₁).add f₂).add f₃).const_mul 4
  have hw (ω : α) : (b.rawClip (ξ ω) i - vector U (ξ ω) i)^2 ≤
      4*(b.freeErr (ξ ω) i ^ 2 + scalarErr b.a (ξ ω)^2 * (w.Dstar i)^2 +
        scalarErr b.b (ξ ω)^2 * (x.Y i)^2 + scalarErr b.e (ξ ω)^2 * (x.d i)^2) := by
    rw [← Pi.sub_apply,b.scattering]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simpa only [mul_pow] using cauchy4 (b.freeErr (ξ ω) i)
      (scalarErr b.a (ξ ω)*w.Dstar i) (scalarErr b.b (ξ ω)*x.Y i) (scalarErr b.e (ξ ω)*x.d i)
  intro e
  have hf := b.rawClip_cont
  have hx := ht.meas
  have he : Measurable (fun ω => e ω ^ 2) := by
    unfold e vector gaussian
    fun_prop
  have ih := hi.mono_nonneg he.aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ hw)
  refine ⟨ih,(integral_mono ih hi hw).trans ?_⟩
  rw [integral_const_mul,integral_add' ((h₀.add f₁).add f₂) f₃,
    integral_add' (h₀.add f₁) f₂,integral_add' h₀ f₁,
    integral_mul_const,integral_mul_const,integral_mul_const]
  conv_rhs => rw [← b.sum]
  simp only [base,Matrix.add_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
  linarith only [g₀,mul_le_mul_of_nonneg_right g₁ (sq_nonneg (w.Dstar i)),
    mul_le_mul_of_nonneg_right g₂ (sq_nonneg (x.Y i)),
    mul_le_mul_of_nonneg_right g₃ (sq_nonneg (x.d i))]

theorem coordinate_energy (i : Fin n) (h : x.Optimal S)
    (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (sc : p.Scale K L') (hθ : x.θ = p.θ) (hc : x.c = p.c) :
    let f := fun ω => (b.atPoint μ a ξ ω i - x.origin i)^2
    Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤
      3/2*(x.height-1)*S i i + 10*(∫ ω, (a.Z ω i)^2 ∂μ) := by
  obtain ⟨h₀,g₀⟩ := ht.linear U i
  obtain ⟨h₁,g₁⟩ := b.coordinate_error i h ht sc hθ (.inl hc)
  obtain ⟨_,_,h₂,g₂⟩ := jump_center ht.trip i
  have hi := ((h₀.const_mul (5/4)).add (h₁.const_mul 10)).add (h₂.const_mul 10)
  have hp (ω : α) : (b.atPoint μ a ξ ω i - x.origin i)^2 ≤
      5/4*(vector U (ξ ω) i)^2 + 10*(b.rawClip (ξ ω) i - vector U (ξ ω) i)^2 +
      10*(a.Z ω i + a.error μ s.d ω i)^2 := by
    simp only [atPoint,Pi.add_apply,add_sub_cancel_left]
    let u := vector U (ξ ω) i
    let v := b.rawClip (ξ ω) i - u
    let y := a.Z ω i + a.error μ s.d ω i
    linarith only [sq_nonneg (u/2-2*(v+y)),sq_nonneg (v-y)]
  intro f
  have hf : Measurable f := by
    have hz := b.atPoint_meas ht.trip ht.meas
    unfold f
    fun_prop
  have ih := hi.mono_nonneg hf.aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ hp)
  refine ⟨ih,(integral_mono ih hi hp).trans ?_⟩
  rw [integral_add' ((h₀.const_mul (5/4)).add (h₁.const_mul 10)) (h₂.const_mul 10),
    integral_add' (h₀.const_mul (5/4)) (h₁.const_mul 10),integral_const_mul,
    integral_const_mul,integral_const_mul,g₀,b.whole]
  have he : (L'⁻¹)^250 ≤ 1/10000 := by
    rw [inv_pow,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by linarith only [pow_le_pow_left₀ (by norm_num) sc.scale_ge 2] : 10000 ≤ L'^2)
        (pow_le_pow_right₀ (by linarith only [sc.scale_ge]) (by decide)))
  have hh : 0 ≤ S i i := by rw [← b.whole]; exact (factor_psd U).diag_nonneg
  linarith only [g₁,g₂,hh,mul_le_mul_of_nonneg_right he hh,
    mul_le_mul_of_nonneg_right x.height_bounds.1 hh]

theorem energy (h : x.Optimal S)
    (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (sc : p.Scale K L') (hθ : x.θ = p.θ) (hc : x.c = p.c) :
    (∫ ω, ∑ i, (b.atPoint μ a ξ ω i - x.origin i)^2 ∂μ) ≤
      3/2*(x.height-1)*S.trace + 40/s.d.p*(∫ ω, a.N ω ∂μ) := by
  have hw (i) := b.coordinate_energy i h ht sc hθ hc
  rw [integral_finsetSum _ (fun i _ => (hw i).1)]
  refine (sum_le_sum fun i _ => (hw i).2).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h₁ := ht.trip.extra_energy (by linarith only [x.height_bounds.1]) x.height_bounds.2.le
  have h₂ : 0 ≤ (∫ ω, a.N ω ∂μ) := integral_nonneg ht.trip.count_nonneg
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 10)).trans ?_)
  rw [← mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) s.d.p_pos.le) h₂

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. Integrability and the scalar exponential moment on the actual motion -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
open scoped Classical
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}


theorem box_integrable {Z : α → Fin n → ℝ} {R : ℝ} (hm : Measurable Z)
    (hz : ∀ ω, ‖Z ω‖ ≤ R) (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) :
    Integrable (fun ω => f (Z ω)) μ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.of_bound (hf.measurable.comp hm).aestronglyMeasurable C
    (ae_of_all _ fun ω => hC _ ?_)
  simpa [Metric.mem_closedBall] using hz ω

theorem scores_integrable {Z : α → Fin n → ℝ} (hm : Measurable Z)
    (hz : ∀ ω, ‖Z ω‖ ≤ s.d.r) :
    Integrable (fun ω => s.Phi (s.x+Z ω)+s.Pi (s.x+Z ω)) μ :=
  box_integrable hm hz (fun y => s.Phi (s.x+y)+s.Pi (s.x+y))
    ((s.continuous_Phi.add s.continuous_Pi).comp (continuous_const.add continuous_id))

theorem radial_integrable {Z : α → Fin n → ℝ} (hm : Measurable Z)
    (hz : ∀ ω, ‖Z ω‖ ≤ s.d.r) :
    Integrable (fun ω => s.data.P (Z ω)) μ :=
  box_integrable hm hz s.data.P (s.data.continuous_P s.T_pos.le)

namespace Blocks
variable (b : x.Blocks S U)

theorem lower_mass (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j) :
    μ.real {ω | a.y ω = 0} ≤ 1/2 := by
  let A := {ω | a.y ω = 0}
  have hA : MeasurableSet A := measurableSet_eq_fun ht.base_y_meas measurable_const
  have he : (A.indicator (fun _ => (1:ℝ))) ≤ᵐ[μ] fun ω => 1 - a.y ω/2 := by
    filter_upwards [ht.base_boundary] with ω hω
    by_cases h : a.y ω = 0
    · rw [Set.indicator_of_mem (show ω ∈ A from h),h]
      norm_num
    · rw [Set.indicator_of_notMem (show ω ∉ A from h)]
      linarith only [hω.resolve_left h,x.height_bounds.2]
  have hi := ht.base_height.1.div_const 2
  have h := integral_mono_ae ((integrable_const _).indicator hA) ((integrable_const _).sub hi) he
  rw [integral_indicator_const _ hA,smul_eq_mul,mul_one,integral_sub' (integrable_const _) hi,
    integral_const,probReal_univ,one_smul,integral_div,ht.base_height.2] at h
  exact h.trans_eq (by norm_num)

theorem scalar_square (i : Fin n) (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    {v : Fin t → ℝ} {q : ℝ} (hv : (∑ l, v l*v l) = q) :
    Integrable (fun ω => (gaussian v (ξ ω))^2) μ ∧
      (∫ ω, (gaussian v (ξ ω))^2 ∂μ) = (x.height-1)*q := by
  simpa only [vector,cov,of_apply,hv] using ht.linear (fun _ => v) i

theorem scalar_cosh (i : Fin n) (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    {v : Fin t → ℝ} {q : ℝ} (hq : 0 < q) (hv : (∑ l, v l*v l) ≤ q) :
    let H := fun ω => Real.cosh (gaussian v (ξ ω)/(4*Real.sqrt q))
    Integrable H μ ∧ (∫ ω, H ω ∂μ) ≤ 3 := by
  obtain ⟨c,hc,hy,he⟩ := ht.realize (fun _ => v)
  have hh := hc.base_tilted (Pi.single i 1) (by linarith only [x.height_bounds.1])
    x.height_bounds.2.le hq
  have hm : ∀ᵐ ω ∂μ, 0 ≤ c.y ω ∧ c.y ω ≤ 2 := by
    filter_upwards [hc.base_boundary] with ω hw
    rcases hw with h|h <;> rw [h] <;> constructor <;> linarith only [x.height_bounds.1,x.height_bounds.2]
  have h := hh.cosh hm
  simp only [he,single_one_dotProduct,quad,mulVec_single_one,Matrix.col_apply,
    cov,of_apply,hv,Set.ofPred_true,Set.indicator_univ,vector] at h
  have hs := scalar_square i ht (v:=v) rfl
  rw [hs.2] at h
  have h1 := mul_le_of_le_one_left (sum_nonneg (s:=univ)
    (fun l _ => mul_self_nonneg (v l))) (by linarith only [x.height_bounds.2] : x.height-1 ≤ 1)
  have h2 := (div_le_iff₀ hq).mpr (mul_le_mul_of_nonneg_left (h1.trans hv)
    (by norm_num : (0:ℝ) ≤ 2))
  intro H
  have ha : Integrable H μ := by
    exact (h.1.add (integrable_const (1:ℝ))).congr (ae_of_all _ fun ω => sub_add_cancel _ _)
  refine ⟨ha,?_⟩
  have hh' := h.2.trans h2
  rw [integral_sub ha (integrable_const _),integral_const,probReal_univ,one_smul] at hh'
  linarith only [hh']

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. The exact mixed terms at both exits -/
noncomputable section
namespace Slicing.Paper.Height.Input
open scoped Classical
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}
    {p : Params s.data} {K : ℝ}

variable {Z : α → Fin n → ℝ} {R : ℝ}

theorem linear_mean (hm : Measurable Z) (hz : ∀ ω, ‖Z ω‖ ≤ R)
    (hc : ∀ i, (∫ ω, Z ω i - x.origin i ∂μ) = 0)
    (A : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    (∫ ω, A (Z ω) ∂μ) = A x.origin := by
  have hi := Integrable.of_bound hm.aestronglyMeasurable R (ae_of_all μ hz)
  have he : (∫ ω, Z ω ∂μ) = x.origin := by
    ext i
    let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    change L (∫ ω, Z ω ∂μ) = _
    rw [← L.integral_comp_comm hi]
    have hi' := box_integrable (μ:=μ) hm hz (fun z => z i) (continuous_apply i)
    have h := hc i
    rw [integral_sub hi' (integrable_const _),integral_const,probReal_univ,one_smul] at h
    exact sub_eq_zero.mp h
  exact (A.toContinuousLinearMap.integral_comp_comm hi).trans (congrArg A he)

def sqNorm (D : Fin n → ℝ) := ∑ i, (D i)^2

theorem sqNorm_add (D H : Fin n → ℝ) :
    sqNorm (D+H) = sqNorm D + 2*(D ⬝ᵥ H) + sqNorm H := by
  simp only [sqNorm,dotProduct,Pi.add_apply,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem sq_mean (hm : Measurable Z) (hz : ∀ ω, ‖Z ω‖ ≤ R)
    (hc : ∀ i, (∫ ω, Z ω i - x.origin i ∂μ) = 0)
    (D : Fin n → ℝ) :
    (∫ ω, sqNorm (Z ω - D) ∂μ) =
      sqNorm (x.origin - D) + (∫ ω, sqNorm (Z ω - x.origin) ∂μ) := by
  have hi (V : Fin n → ℝ) (i : Fin n) (_ : i ∈ univ) :
      Integrable (fun ω => (Z ω i - V i)^2) μ :=
    box_integrable hm hz (fun z => (z i - V i)^2) (by fun_prop)
  simp only [sqNorm,Pi.sub_apply,integral_finsetSum _ (hi _),← sum_add_distrib]
  refine sum_congr rfl fun i hi' => ?_
  let c := x.origin i - D i
  let u := fun ω => Z ω i - x.origin i
  have hu : Integrable u μ :=
    box_integrable hm hz (fun z => z i - x.origin i) (by fun_prop)
  have he : (fun ω => (Z ω i - D i)^2) =
      fun ω => c^2+2*c*u ω+(u ω)^2 := by
    funext ω
    unfold c u
    ring
  have hj : Integrable (fun ω => c^2+2*c*u ω) μ := (integrable_const _).add (hu.const_mul _)
  have hu2 : Integrable (fun ω => (u ω)^2) μ := hi x.origin i hi'
  rw [he, integral_add hj hu2,
    integral_add (integrable_const _) (hu.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,show (∫ ω, u ω ∂μ) = 0 from hc i,mul_zero,add_zero]

theorem top_quad (D Z : Fin n → ℝ) :
    sqNorm D/20 ≤ sqNorm Z + sqNorm (Z-D)/19 := by
  simp only [sqNorm,Pi.sub_apply,Finset.sum_div,← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith only [sq_nonneg (20*Z i - D i)]

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. Row means and mean square clipping errors before smoothing -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α} {G : Ω → Fin n → ℝ}
    {p : Params s.data} {K R : ℝ} (b : x.Blocks S U)


theorem smoothing_norm (hG : x.Smoothing S Q G) (ω : Ω) : ‖G ω‖ ≤ s.d.r := by
  rw [pi_norm_le_iff_of_nonneg s.d.r_nn]
  intro i
  rw [Real.norm_eq_abs]
  exact hG.bound ω i

theorem smoothing_coordinate (hG : x.Smoothing S Q G) (i : Fin n) :
    (∫ ω, G ω i ∂Q) = 0 := by
  have hi := Integrable.of_bound hG.meas.aestronglyMeasurable s.d.r
    (ae_of_all Q (smoothing_norm hG))
  let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact (L.integral_comp_comm hi).trans (by rw [hG.mean,map_zero])

theorem smoothing_row (hG : x.Smoothing S Q G) (i : Fin k) :
    Measurable (x.W S G i) ∧ Integrable (fun ω => (x.W S G i ω)^2) Q ∧
    (∫ ω, x.W S G i ω ∂Q) = 0 := by
  have hm := hG.meas
  refine ⟨by unfold W dotProduct;fun_prop,
    box_integrable hm (smoothing_norm hG)
      (fun z => ((s.d.v i ⬝ᵥ z)/Real.sqrt (x.l2 S i))^2)
      (by unfold dotProduct;fun_prop),?_⟩
  unfold W dotProduct
  rw [integral_div,integral_finsetSum _ (fun j _ =>
    (box_integrable hm (smoothing_norm hG) _ (continuous_apply j)).const_mul _)]
  simp [integral_const_mul,smoothing_coordinate hG]

def rowErr (a : History α n r) (ξ : α → Fin t → ℝ) (i : Fin k) (ω : α) :=
  scaledRow s.d (x.l2 S) i ⬝ᵥ (b.rawClip (ξ ω) - a.base x.origin ω)

set_option maxHeartbeats 800000 in
theorem row_error (i₀ : Fin n) (h : x.Optimal S)
    (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (sc : p.Scale K R) (hθ : x.θ = p.θ) (hc : x.c = p.c) :
    (∀ i, Integrable (b.rowErr a ξ i) μ ∧
      Integrable (fun ω => (b.rowErr a ξ i ω)^2) μ ∧ (∫ ω, b.rowErr a ξ i ω ∂μ) = 0) ∧
    (∑ i, ∫ ω, (b.rowErr a ξ i ω)^2 ∂μ) ≤ 12*(R⁻¹)^250*(∑ i, x.rho S i) := by
  obtain ⟨h₀,h₁⟩ := b.raw_error i₀ h ht sc hθ hc
  let f := b.rowErr a ξ
  have hf (ω : α) : x.weightedSq S (b.rawClip (ξ ω)-a.base x.origin ω) =
      ∑ i, (f i ω)^2 := by
    simp only [weightedSq,f,rowErr,Trip.scaled_dot h.l2_pos]
  have hi : Integrable (fun ω => ∑ i, (f i ω)^2) μ := h₀.congr (ae_of_all _ hf)
  have hm (i) : Measurable (f i) := by
    have := ht.meas
    have := ht.trip.base_meas
    have := b.rawClip_cont.measurable
    unfold f rowErr dotProduct
    fun_prop
  have hj (i) : Integrable (fun ω => (f i ω)^2) μ :=
    hi.mono' ((hm i).pow_const _).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact single_le_sum (f:=fun i => (f i ω)^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  refine ⟨fun i => ⟨?_,hj i,(b.mean ht _).2⟩,?_⟩
  · exact ((memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mpr
      (hj i)).integrable (by norm_num)
  rw [integral_congr_ae (ae_of_all _ hf),integral_finsetSum _ (fun i _ => hj i)] at h₁
  exact h₁

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. Phase one terminal rates and small events -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α} {G : Ω → Fin n → ℝ}
    {p : Params s.data} {K R : ℝ} (b : x.Blocks S U)


variable (d : Driver μ)


theorem first_valid (h : x.Optimal S) :
    (firstRun x U d).a.Valid (firstRun x U d).μ s.d U x.origin (x.l2 S) x.height 0 0 := by
  have hs := History.start_valid s.d U (Measure.dirac ()) x.origin (x.l2 S) x.height
  exact hs.across d le_rfl zero_lt_one (by linarith only [x.height_bounds.1])
    x.height_bounds.2.le h.l2_pos

theorem first_cov (ω : (firstRun x U d).α) : cov ((firstRun x U d).a.V ω) = 0 := by
  change cov (0 : Rows n 0) = 0
  ext
  simp [cov]

include b in
theorem first_rate (h : x.Optimal S) (i : Fin k) (ω : (firstRun x U d).α) :
    x.rate S (firstRun x U d).a U i ω = ((firstRun x U d).a.y ω)^2 * x.rho S i := by
  rw [rate,History.variance,first_cov d,add_zero,Trip.scaled_quad h.l2_pos,b.whole]
  rfl

include b in
theorem first_moment (h : x.Optimal S) (i : Fin k) :
    Integrable (fun ω => (x.movement S (firstRun x U d).a i ω)^2) (firstRun x U d).μ ∧
    (∫ ω, (x.movement S (firstRun x U d).a i ω)^2 ∂(firstRun x U d).μ) = (x.height-1)*x.rho S i := by
  have hu := (firstRun x U d).trip.base_terminal (scaledRow s.d (x.l2 S) i)
  rw [Trip.scaled_quad h.l2_pos,b.whole] at hu
  simp only [History.base,first_zero,sub_zero] at hu
  exact hu

include b in
set_option maxHeartbeats 650000 in
theorem first_rare (h : x.Optimal S) (i : Fin k) {u : ℝ}
    (hu : 0 < u) (hu' : u < 1/32) :
    (firstRun x U d).μ.real (Clip.rare (x.center S i) (x.floorSq S i) u
      (x.movement S (firstRun x U d).a i) (x.rate S (firstRun x U d).a U i)) ≤ 10^9*u*x.rho S i := by
  let q₀ := Run.start s.d U x.origin w.F₀ x.height
  let v := scaledRow s.d (x.l2 S) i
  have h₀ : (∫ ω, q₀.a.variance U v ω ∂q₀.μ) = x.rho S i := by
    have hz : cov (0 : Rows n 0) = 0 := by ext; simp [cov]
    have he (ω : q₀.α) : q₀.a.variance U v ω = x.rho S i := by
      change quad (cov U + cov (0 : Rows n 0)) v = _
      rw [hz,add_zero,show v = scaledRow s.d (x.l2 S) i from rfl,Trip.scaled_quad h.l2_pos,b.whole]; rfl
    simp_rw [he]
    rw [integral_const,probReal_univ,one_smul]
  have h₁ : (∫ ω, (q₀.a.projection x.origin v ω)^2 ∂q₀.μ) = 0 := by
    simp [q₀,History.projection,Run.start,History.start]
    exact integral_zero _ _
  have hr := q₀.trip.small_ball d v
    (by linarith only [x.height_bounds.1]) x.height_bounds.2.le zero_lt_one
    (by linarith only [x.height_bounds.1]) (h.floor_pos i).le
    (h.normalized b.whole i).ge hu hu'
  refine hr.trans ?_
  rw [h₀,h₁]
  change _ + _ + 8388608*u^2*(∫ ω, (x.movement S (firstRun x U d).a i ω)^2 ∂(firstRun x U d).μ) ≤ _
  rw [(b.first_moment d h i).2]
  have hr₀ : 0 ≤ x.rho S i := div_nonneg (quad_nn h.psd _) (h.l2_pos i).le
  have hu₂ : u^2 ≤ u := pow_le_of_le_one hu.le (by linarith) (by norm_num)
  linarith only [mul_nonneg hu.le hr₀,mul_le_mul_of_nonneg_right hu₂ hr₀,
    mul_le_mul_of_nonneg_right x.height_bounds.2.le (mul_nonneg (sq_nonneg u) hr₀)]

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. Good paths in the phase-one logarithm estimate -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory
variable {R b d q c s δ w e : ℝ}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure α} {Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {W : Ω → ℝ}

def earlyTail (s c A : ℝ) := max 0 (Real.log (s^2/(A+c)))

theorem earlyTail_nn (s c A : ℝ) : 0 ≤ earlyTail s c A := le_max_left _ _

theorem earlyTail_le {A : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hc : 0 ≤ c) (hA : 0 < A) :
    earlyTail s c A ≤ max (-Real.log A) 0 := by
  refine max_le (le_max_right _ _) (le_trans ?_ (le_max_left _ _))
  rw [←Real.log_inv,←one_div]
  exact Real.log_le_log (by positivity) (div_le_div₀ zero_le_one (pow_le_one₀ hs.le hs')
    hA (le_add_of_nonneg_right hc))

theorem earlyTail_zero (hs : 0 < s) (hd : 0 < d) (hc : 0 ≤ c)
    (hδ : 0 < δ) (h : 16*s^2 ≤ (b+w)^2+d+c) (he : |e|+δ*|w+e| ≤ s)
    {g} (hW : |δ*W g| ≤ s) (y : ℝ × ℝ) :
    earlyTail s c (smoothA W b d δ (w+e) (y,g)) = 0 := by
  let v := e+δ*xi y.1*(w+e)+δ*((3+xi y.2)/4)*W g
  have hv : |v| ≤ 2*s := by
    have h₁ : |δ*xi y.1*(w+e)| ≤ δ*|w+e| := by
      rw [abs_mul,abs_mul,abs_of_pos hδ]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ.le (xi_bound _)) (abs_nonneg _)
    have h₂ : |δ*((3+xi y.2)/4)*W g| ≤ s := by
      rw [mul_right_comm,abs_mul]
      obtain ⟨h₁,h₂⟩ := abs_le.mp (xi_bound y.2)
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩)).trans hW
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h₂).trans
      (by linarith only [he,h₁]))
  have hv₂ := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hv₂
  have h₃ : s^2 ≤ smoothA W b d δ (w+e) (y,g) + c := by
    have ha : smoothA W b d δ (w+e) (y,g) = (b+w+v)^2 + d := by
      unfold smoothA v
      dsimp
      ring
    rw [ha]
    linarith only [h,hv₂,hd,hc,sq_nonneg (b+w+2*v),sq_nonneg s]
  exact max_eq_left (Real.log_nonpos (div_nonneg (sq_nonneg _) (by linarith only [h₃,sq_nonneg s]))
    ((div_le_one ((sq_pos_of_pos hs).trans_le h₃)).mpr h₃))

theorem earlyTail_large (hs : 100 ≤ R) (hd : 0 < d) (hc : 0 ≤ c)
    {g} (hl : (R⁻¹)^30 ≤ |(R⁻¹)^120*W g|) :
    (∫ y, earlyTail ((R⁻¹)^30) c (smoothA W b d ((R⁻¹)^120) w (y,g))
      ∂unif.prod unif) ≤ 2288*R := by
  let δ := (R⁻¹)^120
  let A (y : ℝ × ℝ) := smoothA W b d δ w (y,g)
  have hr : 0 < R := by linarith only [hs]
  have hm : Measurable A := by
    have := xi_continuous.measurable
    unfold A smoothA
    dsimp
    fun_prop
  have ha (y) : 0 < A y := by unfold A smoothA; positivity
  have he : (R⁻¹)^120 ≤ |δ*W g| :=
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith only [hs]))
      (by norm_num : (30:ℕ) ≤ 120)).trans hl
  have h₁ : δ/4 ≤ |δ*W g/4| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact div_le_div_of_nonneg_right he (by norm_num)
  have hp : 0 < |δ*W g/4| := lt_of_lt_of_le (by unfold δ;positivity) h₁
  have hi (u : ℝ) (hu : 0 < u) :
      (unif.prod unif).real {y | A y ≤ u^2} ≤ 512*u/δ := by
    refine Lift.prod_section_bound (measurableSet_le hm measurable_const)
      (by unfold δ; positivity) fun x => ?_
    let t := b+(1+δ*xi x)*w+3*δ*W g/4
    refine le_trans (measureReal_mono ?_) ((unif_interval _ (-t) _ hp hu.le).trans ?_)
    · intro y hy
      change (b+(1+δ*xi x)*w+δ*((3+xi y)/4)*W g)^2+d ≤ u^2 at hy
      change |δ*W g/4*xi y- -t| ≤ u
      rw [show δ*W g/4*xi y- -t = b+(1+δ*xi x)*w+δ*((3+xi y)/4)*W g by unfold t; ring]
      exact (sq_le_sq₀ (abs_nonneg _) hu.le).mp (by rw [sq_abs];linarith only [hy,hd])
    · have hδ : 0 < δ := by unfold δ; positivity
      rw [div_le_div_iff₀ hp hδ]
      linarith only [mul_le_mul_of_nonneg_left h₁ hu.le,mul_pos hu hδ]
  obtain ⟨hj,hk⟩ := neg_log_scale hm (fun y => (ha y).le) (by linarith only [hs] : 2 ≤ R) hi
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => earlyTail_nn _ _ _) hj
    (ae_of_all _ fun y => earlyTail_le (by positivity)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith only [hs]))) hc
        (ha y))).trans (hk.trans (mul_le_mul_of_nonneg_left (Real.log_le_self hr.le) (by norm_num)))

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5.1. Integrating good and rare paths under the independent smoothing law -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory
variable {R b d q c s δ w e : ℝ}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure α} {Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {W : Ω → ℝ}

theorem earlyTail_int (hs : 0 < s) (hs' : s ≤ 1) (hc : 0 ≤ c)
    {A : Ω → ℝ} (hm : Measurable A) (ha : ∀ z, 0 < A z)
    (hi : Integrable (fun z => max (-Real.log (A z)) 0) Q) :
    Integrable (fun z => earlyTail s c (A z)) Q := by
  refine hi.mono' (Measurable.aestronglyMeasurable (by unfold earlyTail; fun_prop))
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (earlyTail_nn _ _ _)]
  exact earlyTail_le hs hs' hc (ha z)

theorem earlyTail_good (hs : 100 ≤ R) (hd : 0 < d) (hc : 0 ≤ c)
    (h : 16*((R⁻¹)^30)^2 ≤ (b+w)^2+d+c)
    (he : |e|+(R⁻¹)^120*|w+e| ≤ (R⁻¹)^30)
    (hW₂ : Integrable (fun g => (W g)^2) Q)
    (hi : Integrable (fun z => earlyTail ((R⁻¹)^30) c (smoothA W b d ((R⁻¹)^120) (w+e) z))
      ((unif.prod unif).prod Q)) :
    (∫ z, earlyTail ((R⁻¹)^30) c (smoothA W b d ((R⁻¹)^120) (w+e) z)
      ∂(unif.prod unif).prod Q) ≤
      2288*R/((R⁻¹)^30)^2*((R⁻¹)^120)^2*(∫ g, (W g)^2 ∂Q) := by
  have hr : 0 < R := by linarith only [hs]
  rw [integral_prod_symm _ hi,←integral_const_mul]
  refine integral_mono hi.integral_prod_right (hW₂.const_mul _) fun g => ?_
  rcases le_or_gt |(R⁻¹)^120*W g| ((R⁻¹)^30) with h₁|h₁
  · simp_rw [earlyTail_zero (by positivity) hd hc (by positivity) h he h₁]
    rw [integral_zero]
    positivity
  refine (earlyTail_large hs hd hc h₁.le).trans ?_
  have h₂ := pow_le_pow_left₀ (by positivity) h₁.le 2
  rw [sq_abs,mul_pow] at h₂
  rw [mul_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

private theorem early_error_sq (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (w e : ℝ) :
    (|e|+δ*|w+e|)^2 ≤ 6*e^2 + 4*δ^2*w^2 := by
  have h₁ : (|e|+δ*|w+e|)^2 ≤ 2*|e|^2 + 2*δ^2*|w+e|^2 := by
    linarith only [sq_nonneg (|e|-δ*|w+e|)]
  rw [sq_abs,sq_abs] at h₁
  linarith only [h₁,mul_nonneg (sq_nonneg δ) (sq_nonneg (w-e)),
    mul_le_mul_of_nonneg_right (pow_le_one₀ hδ hδ' (n:=2)) (sq_nonneg e)]

set_option maxHeartbeats 700000 in
theorem earlyTail_path (hs : 100 ≤ R) (hb : b^2+d+q = 1) (hd : 0 < d)
    (hq : 0 ≤ q) (hc : 0 ≤ c) (hW : Measurable W)
    (hW₂ : Integrable (fun g => (W g)^2) Q)
    (hint : 0 < q → ∀ c u : ℝ, 0 < u → Q.real {g | |W g-c| ≤ u*Real.sqrt q} ≤ 64*u)
    (w e : ℝ) :
    (∫ z, earlyTail ((R⁻¹)^30) c (smoothA W b d ((R⁻¹)^120) (w+e) z)
      ∂(unif.prod unif).prod Q) ≤
      2288*R*(if (b+w)^2+d+c < 16*((R⁻¹)^30)^2 then 1 else 0) +
        (2288*R/((R⁻¹)^30)^2)*(6*e^2+4*((R⁻¹)^120)^2*(w^2+(∫ g, (W g)^2 ∂Q))) := by
  have hr : 0 < R := by linarith only [hs]
  have hs₀ : 0 < (R⁻¹)^30 := by positivity
  have hi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hs])
  have hs₁ := pow_le_one₀ (by positivity) hi (n:=30)
  have hq₂ : 0 ≤ ∫ g, (W g)^2 ∂Q := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hj,hk⟩ := smooth_log (w+e) hW hb hd.le hq (by linarith only [hs] : 2 ≤ R) hint
  have hp (z) : 0 < smoothA W b d ((R⁻¹)^120) (w+e) z := by unfold smoothA;positivity
  have hti := earlyTail_int hs₀ hs₁ hc (smoothA_measurable hW _ _ _ _) hp hj
  have hbound := (integral_mono hti hj (fun z =>
    earlyTail_le hs₀ hs₁ hc (hp z))).trans (hk.trans
      (mul_le_mul_of_nonneg_left (Real.log_le_self hr.le) (by norm_num : (0:ℝ) ≤ 2288)))
  split
  · rw [mul_one]
    exact hbound.trans (le_add_of_nonneg_right (by positivity))
  next h =>
    rw [mul_zero,zero_add]
    rcases le_or_gt (|e|+(R⁻¹)^120*|w+e|) ((R⁻¹)^30) with he|he
    · refine (earlyTail_good hs hd hc (le_of_not_gt h) he hW₂ hti).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [sq_nonneg e,mul_nonneg (sq_nonneg ((R⁻¹)^120)) hq₂,
        mul_nonneg (sq_nonneg ((R⁻¹)^120)) (sq_nonneg w)]
    refine hbound.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₁ := (pow_le_pow_left₀ hs₀.le he.le 2).trans
      (early_error_sq (by positivity) (pow_le_one₀ (by positivity) hi) w e)
    linarith only [h₁,mul_nonneg (sq_nonneg ((R⁻¹)^120)) hq₂]

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5.1. The joint smoothing error on both sets of paths -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory
variable {R b d q c s δ w e : ℝ}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure α} {Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {W : Ω → ℝ}

def earlyLoss (b d : ℝ) (w e c : α → ℝ) (W : Ω → ℝ) (R : ℝ)
    (z : α × (ℝ × ℝ) × Ω) :=
  Real.log ((b+w z.1)^2+(d+c z.1)) -
    Real.log (smoothA W b d ((R⁻¹)^120) (w z.1+e z.1) z.2 + c z.1)

set_option maxHeartbeats 800000 in
theorem earlyTail_bound (hs : 100 ≤ R) (hb : b^2+d+q = 1) (hd : 0 < d)
    (hq : 0 ≤ q) {w e c : α → ℝ} (hc : ∀ a, 0 ≤ c a)
    (hw : Measurable w) (hm : Measurable c) (hw₂ : Integrable (fun a => (w a)^2) P)
    (he₂ : Integrable (fun a => (e a)^2) P)
    (hW : Measurable W) (hW₂ : Integrable (fun g => (W g)^2) Q)
    (hint : 0 < q → ∀ c u : ℝ, 0 < u → Q.real {g | |W g-c| ≤ u*Real.sqrt q} ≤ 64*u)
    {D : α × (ℝ × ℝ) × Ω → ℝ} (hD : Integrable D (P.prod ((unif.prod unif).prod Q)))
    (hD' : ∀ z, D z ≤ earlyTail ((R⁻¹)^30) (c z.1)
      (smoothA W b d ((R⁻¹)^120) (w z.1+e z.1) z.2)) :
    (∫ z, D z ∂P.prod ((unif.prod unif).prod Q)) ≤
      2288*R*P.real (rare b d ((R⁻¹)^30) w c) +
        (2288*R/((R⁻¹)^30)^2)*(6*(∫ a, (e a)^2 ∂P) +
          4*((R⁻¹)^120)^2*((∫ a, (w a)^2 ∂P)+(∫ g, (W g)^2 ∂Q))) := by
  let A := rare b d ((R⁻¹)^30) w c
  have hA : MeasurableSet A :=
    measurableSet_lt (by fun_prop : Measurable fun a => (b+w a)^2+d+c a) measurable_const
  have h₁ := ((integrable_const (μ:=P) (1:ℝ)).indicator hA).const_mul (2288*R)
  have h₂ := he₂.const_mul (6:ℝ)
  have h₃ := hw₂.add (integrable_const (∫ g, (W g)^2 ∂Q))
  have h₄ := h₃.const_mul (4*((R⁻¹)^120)^2)
  have h₅ := (h₂.add h₄).const_mul (2288*R/((R⁻¹)^30)^2)
  rw [integral_prod _ hD]
  refine (integral_mono_ae hD.integral_prod_left (h₁.add h₅) ?_).trans_eq ?_
  · filter_upwards [hD.prod_right_ae] with a ha
    have hr : 0 < R := by linarith only [hs]
    have hp (z) : 0 < smoothA W b d ((R⁻¹)^120) (w a+e a) z := by unfold smoothA;positivity
    have hi := (smooth_log (w a+e a) hW hb hd.le hq (by linarith only [hs] : 2 ≤ R) hint).1
    have hj := earlyTail_int (by positivity : 0 < (R⁻¹)^30)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith only [hs]))) (hc a)
      (smoothA_measurable hW _ _ _ _) hp hi
    refine (integral_mono ha hj (fun y => hD' (a,y))).trans ?_
    simpa only [Pi.add_apply,Set.indicator,A,rare,Set.mem_ofPred_eq] using
      earlyTail_path hs hb hd hq (hc a) hW hW₂ hint (w a) (e a)
  · rw [integral_add' h₁ h₅,integral_const_mul,integral_indicator hA,
      setIntegral_const,smul_eq_mul,mul_one,integral_const_mul,
      integral_add' h₂ h₄,integral_const_mul,integral_const_mul,
      integral_add' hw₂ (integrable_const _),integral_const,probReal_univ,one_smul]

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5.1. Combining the three powers in the phase-one loss -/
noncomputable section
namespace Slicing.Paper.Clip

private theorem inverse_bound {R : ℝ} (hs : 100 ≤ R) (n : ℕ) (hn : 24 ≤ n) :
    100000/R^n ≤ (1/R^20)/3 := by
  have hr : 0 < R := by linarith only [hs]
  rw [div_le_div_iff₀ (by positivity) (by norm_num),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have hp := pow_le_pow_right₀ (by linarith only [hs] : 1 ≤ R) hn
  linarith only [hp,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) hs 4) (by positivity : 0 ≤ R^20),
    show 0 ≤ R^20 by positivity]

set_option maxHeartbeats 1200000 in
theorem early_arithmetic {R A q C E W P F : ℝ}
    (hs : 100 ≤ R) (ha : 0 ≤ A) (hq : 0 ≤ q) (hc : 0 ≤ C) (he : 0 ≤ E)
    (hw : 0 ≤ W) (hp : 0 ≤ P)
    (hf : F ≤ 10*E + 10*((R⁻¹)^120)^2*(A+W)) :
    (R⁻¹)^95/((R⁻¹)^30)^2*(A+q+C) + (5/(R⁻¹)^95/((R⁻¹)^30)^2)*F +
      (2288*R*P + (2288*R/((R⁻¹)^30)^2)*(6*E+4*((R⁻¹)^120)^2*(A+W))) ≤
      (A+q+C+W)/R^20 + R^170*E + 10000*R*P := by
  have hr : 0 < R := by linarith only [hs]
  refine le_trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hf (by positivity))) le_rfl) ?_
  rw [show (R⁻¹)^95/((R⁻¹)^30)^2 = 1/R^35 by field_simp,
    show 5/(R⁻¹)^95/((R⁻¹)^30)^2 = 5*R^155 by field_simp,
    show 2288*R/((R⁻¹)^30)^2 = 2288*R^61 by field_simp]
  have h₁ : 5*R^155*(10*E+10*((R⁻¹)^120)^2*(A+W)) =
      50*R^155*E + (50/R^85)*(A+W) := by field_simp;ring
  have h₂ : 2288*R^61*(6*E+4*((R⁻¹)^120)^2*(A+W)) =
      13728*R^61*E + (9152/R^179)*(A+W) := by field_simp;ring
  rw [h₁,h₂]
  have hi : 1/R^35 ≤ 1/R^20/3 :=
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans
      (inverse_bound hs _ (by decide))
  have hj : 50/R^85 ≤ 1/R^20/3 :=
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans
      (inverse_bound hs _ (by decide))
  have hk : 9152/R^179 ≤ 1/R^20/3 :=
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans
      (inverse_bound hs _ (by decide))
  have hm : 50*R^155 + 13728*R^61 ≤ R^170 := by
    have h1 : 1 ≤ R := by linarith only [hs]
    linarith only [pow_le_pow_right₀ h1 (by decide : (61:ℕ) ≤ 155),
      pow_le_pow_right₀ h1 (by decide : (158:ℕ) ≤ 170),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hs 3) (by positivity : 0 ≤ R^155),
      show 0 ≤ R^155 by positivity]
  rw [div_eq_mul_one_div (A+q+C+W)]
  linarith only [mul_le_mul_of_nonneg_right hm he,mul_nonneg hr.le hp,
    mul_le_mul_of_nonneg_right hi (show 0 ≤ A+q+C by positivity),
    mul_le_mul_of_nonneg_right hj (add_nonneg ha hw),
    mul_le_mul_of_nonneg_right hk (add_nonneg ha hw),show 0 ≤ (1/R^20)*(2*(q+C)+W) by positivity]

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5.1. The terminal logarithm after phase-one clipping and smoothing -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory
variable {R b d q c s δ w e : ℝ}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure α} {Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {W : Ω → ℝ}

set_option maxHeartbeats 1600000 in
theorem early_mean_loss (hs : 100 ≤ R)
    (hb : b^2+d+q = 1) (hd : 0 < d) (hq : 0 ≤ q)
    {w c e : α → ℝ} (hc : ∀ a, 0 ≤ c a)
    (hw : Measurable w) (hm : Measurable c) (hw₂ : Integrable (fun a => (w a)^2) P)
    (he : Integrable e P) (he₂ : Integrable (fun a => (e a)^2) P)
    (hi : Integrable c P) (he₀ : (∫ a, e a ∂P) = 0)
    (hW : Measurable W) (hW₂ : Integrable (fun g => (W g)^2) Q)
    (hW₀ : (∫ g, W g ∂Q) = 0)
    (hint : 0 < q → ∀ c u : ℝ, 0 < u → Q.real {g | |W g-c| ≤ u*Real.sqrt q} ≤ 64*u)
    (hl : Integrable (earlyLoss b d w e c W R) (P.prod ((unif.prod unif).prod Q))) :
    (∫ z, earlyLoss b d w e c W R z ∂P.prod ((unif.prod unif).prod Q)) ≤
      ((∫ a, (w a)^2 ∂P)+q+(∫ a, c a ∂P)+(∫ g, (W g)^2 ∂Q))/R^20 +
        R^170*(∫ a, (e a)^2 ∂P) + 10000*R*P.real (rare b d ((R⁻¹)^30) w c) := by
  have hr : 0 < R := by linarith only [hs]
  have hi₁ : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hs])
  let s := (R⁻¹)^30
  let δ := (R⁻¹)^95
  let κ := (R⁻¹)^120
  let V := (unif.prod unif).prod Q
  let f := smErr w e W κ
  have hs₀ : 0 < s := by unfold s; positivity
  have hδ₀ : 0 < δ := by unfold δ; positivity
  obtain ⟨hf,hf₂,hf₀,hf'⟩ := smErr_moment hw hw₂ he he₂ he₀ hW hW₂ hW₀
    (by unfold κ; positivity : 0 ≤ κ) (pow_le_one₀ (by positivity) hi₁)
  have h₁ := hf.const_mul (-2*b)
  have h₂ := ((((hw₂.add (integrable_const q)).add hi).const_mul (δ/s^2)).comp_fst V)
  have h₃ := hf₂.const_mul (5/δ/s^2)
  have h₄ := (h₁.add h₂).add h₃
  have h₅ := hl.sub h₄
  have hj := earlyTail_bound hs hb hd hq hc hw hm hw₂ he₂ hW hW₂ hint h₅ (by
    intro z
    have hx : smoothA W b d κ (w z.1+e z.1) z.2 + c z.1 =
        (b+w z.1+f z)^2+(d+c z.1) := by
      unfold smoothA f smErr
      ring
    have ht := log_move hs₀ (pow_le_one₀ (by positivity) hi₁) hb hd hq (hc z.1) hδ₀
      (pow_le_one₀ (by positivity) hi₁) (w z.1) (f z)
    simp only [Pi.sub_apply,Pi.add_apply,earlyLoss,earlyTail,κ] at hx ⊢
    rw [hx]
    change Real.log _ - Real.log _ - (-2*b*f z+δ/s^2*((w z.1)^2+q+c z.1) +
      5/δ/s^2*(f z)^2) ≤ max 0 (Real.log (s^2/_))
    rw [sub_le_iff_le_add']
    exact ht.trans_eq (by ring))

  rw [integral_sub' hl h₄,integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂,
    integral_const_mul,hf₀,mul_zero,zero_add,integral_const_mul] at hj
  rw [integral_const_mul,integral_fun_fst (((fun a => (w a)^2) + (fun _ => q)) + c),
    probReal_univ,one_smul,integral_add' (hw₂.add (integrable_const q)) hi,
    integral_add' hw₂ (integrable_const q),integral_const,probReal_univ,one_smul] at hj
  exact (sub_le_iff_le_add'.mp hj).trans (early_arithmetic hs
    (integral_nonneg fun _ => sq_nonneg _) hq (integral_nonneg hc)
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    measureReal_nonneg hf')

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5.1. Integrable logarithmic comparison after the two extra uniforms -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory
variable {R b d : ℝ}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure α} {Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {W : Ω → ℝ} {w c e : α → ℝ}

theorem early_loss_int (hs : 100 ≤ R) (hd : 0 < d)
    (hc : ∀ a, 0 ≤ c a)
    (hw : Measurable w) (hw₂ : Integrable (fun a => (w a)^2) P)
    (he : Integrable e P) (he₂ : Integrable (fun a => (e a)^2) P)
    (hi : Integrable c P) (he₀ : (∫ a, e a ∂P) = 0)
    (hW : Measurable W) (hW₂ : Integrable (fun g => (W g)^2) Q)
    (hW₀ : (∫ g, W g ∂Q) = 0) (b : ℝ) :
    Integrable (earlyLoss b d w e c W R) (P.prod ((unif.prod unif).prod Q)) := by
  let V := (unif.prod unif).prod Q
  have hr : 0 < R := by linarith only [hs]
  have ht : (R⁻¹)^120 ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by linarith only [hs]))
  obtain ⟨h₁,h₂,_⟩ := smErr_moment hw hw₂ he he₂ he₀ hW hW₂ hW₀ (by positivity) ht
  have il := loss_int b hd (fun z : α × (ℝ × ℝ) × Ω => hc z.1) (hi.comp_fst V)
    (hw.comp measurable_fst) (hw₂.comp_fst V) h₁ h₂
  refine il.congr (ae_of_all _ (fun z => ?_))
  unfold loss earlyLoss smoothA smErr
  simp only [Function.comp_apply]
  congr 2
  ring

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5.1. Comparison of a normalized row through clipping and smoothing -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α} {G : Ω → Fin n → ℝ}
    {p : Params s.data} {K R : ℝ} (b : x.Blocks S U)


def smLoss (a : History α n r) (ξ : α → Fin t → ℝ) (G : Ω → Fin n → ℝ) (R : ℝ) (i : Fin k) :=
  Clip.earlyLoss (x.center S i) (x.floorSq S i) (x.movement S a i) (b.rowErr a ξ i)
    (x.rate S a U i) (x.W S G i) R

theorem sm_identity (h : x.Optimal S) (hz : ∀ ω, a.Z ω = 0)
    (ξ : α → Fin t → ℝ) (G : Ω → Fin n → ℝ) (R : ℝ) (z : α × (ℝ × ℝ) × Ω) :
    a.score s.d U z.1 - s.d.Fx (b.smPoint ξ G R z) (atExit a U z.1) =
      ∑ i, b.smLoss a ξ G R i z := by
  let Z : α → Fin n → ℝ := fun _ => b.smPoint ξ G R z
  rw [show b.smPoint ξ G R z = Z z.1 from rfl,h.score_diff a U Z]
  refine sum_congr rfl fun i _ => ?_
  unfold smLoss Clip.loss Clip.earlyLoss smoothA
  congr 2
  simp only [Z,smPoint,movement,change,History.projection,rowErr,History.base,hz,sub_zero,
    dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul]
  simp only [W,scaledRow,smul_dotProduct,smul_eq_mul]
  ring

variable (d : Driver μ)

include b in
set_option maxHeartbeats 1000000 in
theorem sm_row (h : x.Optimal S) {ξ : (firstRun x U d).α → Fin t → ℝ}
    (hG : x.Smoothing S Q G) (hR : 100 ≤ R) (i : Fin k)
    (he : Integrable (b.rowErr (firstRun x U d).a ξ i) (firstRun x U d).μ ∧
      Integrable (fun ω => (b.rowErr (firstRun x U d).a ξ i ω)^2) (firstRun x U d).μ ∧
      (∫ ω, b.rowErr (firstRun x U d).a ξ i ω ∂(firstRun x U d).μ) = 0) :
    let ν := (firstRun x U d).μ.prod ((unif.prod unif).prod Q)
    Integrable (b.smLoss (firstRun x U d).a ξ G R i) ν ∧
    (∫ z, b.smLoss (firstRun x U d).a ξ G R i z ∂ν) ≤
      (6*x.rho S i+(∫ g, (x.W S G i g)^2 ∂Q))/R^20 +
      R^170*(∫ ω, (b.rowErr (firstRun x U d).a ξ i ω)^2 ∂(firstRun x U d).μ) +
      10000*R*(10^9*(R⁻¹)^30*x.rho S i) := by
  intro ν
  have hr : 0 < R := by linarith only [hR]
  have hq : 0 ≤ x.rho S i := div_nonneg (quad_nn h.psd _) (h.l2_pos i).le
  have hn := h.normalized b.whole i
  rw [Trip.scaled_quad h.l2_pos,b.whole] at hn
  change (x.center S i)^2 + x.floorSq S i + x.rho S i = 1 at hn
  have hd := h.floor_pos i
  have hc := x.rate_nn S (firstRun x U d).a U i
  have hw : Measurable (x.movement S (firstRun x U d).a i) := by
    have := (firstRun x U d).mX
    unfold movement History.projection dotProduct
    fun_prop
  have hm : Measurable (x.rate S (firstRun x U d).a U i) := by
    have he := funext (b.first_rate d h i)
    rw [he]
    exact ((firstRun x U d).my.pow_const 2).mul_const _
  have hu : ∀ᵐ ω ∂(firstRun x U d).μ, x.rate S (firstRun x U d).a U i ω ≤ 4*x.rho S i := by
    filter_upwards [(firstRun x U d).boundary] with ω hω
    rw [b.first_rate d h i]
    refine mul_le_mul_of_nonneg_right ?_ hq
    rcases hω with h'|h' <;> rw [h']
    · norm_num
    · nlinarith only [x.height_bounds.1,x.height_bounds.2]
  have hi : Integrable (x.rate S (firstRun x U d).a U i) (firstRun x U d).μ :=
    (integrable_const _).mono_nonneg hm.aestronglyMeasurable (ae_of_all _ hc) hu
  have ht : (∫ ω, x.rate S (firstRun x U d).a U i ω ∂(firstRun x U d).μ) ≤ 4*x.rho S i :=
    (integral_mono_ae hi (integrable_const _) hu).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])
  obtain ⟨hw₂,hw'⟩ := b.first_moment d h i
  obtain ⟨hW,hW₂,hW₀⟩ := smoothing_row hG i
  have il := early_loss_int hR hd hc hw hw₂ he.1 he.2.1 hi he.2.2 hW hW₂ hW₀ (x.center S i)
  have hl := early_mean_loss hR hn hd hq hc hw hm hw₂ he.1 he.2.1 hi he.2.2 hW hW₂ hW₀
    (hG.interval i) il
  have he' : (R⁻¹)^30 < 1/32 := by
    rw [inv_pow,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num)
      ((by linarith only [hR] : 32 < R).trans_le
        (le_self_pow₀ (by linarith only [hR]) (by norm_num)))
  refine ⟨il,hl.trans (add_le_add (add_le_add ?_ le_rfl)
    (mul_le_mul_of_nonneg_left (b.first_rare d h i (by positivity) he') (by positivity)))⟩
  exact div_le_div_of_nonneg_right (add_le_add
    (by linarith only [hw',ht,mul_le_mul_of_nonneg_right x.height_bounds.2.le hq]) le_rfl)
    (by positivity)

end Slicing.Paper.Height.Input.Blocks
end
end
