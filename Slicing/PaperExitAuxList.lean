module

public import Slicing.PaperPhaseOneRowLoss
public import Slicing.PaperOutgoingPayThreshold

@[expose] public section

/-! # §5.1. Normalized excess of the radial argument at the terminal point -/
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

theorem cut_upper (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j)
    (hY : ∀ i, |x.Y i| ≤ s.d.r/s.d.L^10) (hL : 100 ≤ s.d.L)
    (hr : 0 < s.d.r) (ω : α) :
    max (‖b.atPoint μ a ξ ω‖/s.d.r-3/4) 0 ≤
      max (‖w.Dstar‖/s.d.r-3/4+‖w.Dstar‖/s.d.r*b.mainScalar (ξ ω)+2/s.d.L^10) 0 := by
  apply max_le _ (le_max_right _ _)
  rcases le_max_iff.mp (b.radius (ξ:=ξ) ht hY hL ω) with h|h
  · refine le_max_of_le_right (sub_nonpos.mpr ((div_le_iff₀ hr).mpr ?_))
    linarith only [h]
  apply le_max_of_le_left
  have hl := zero_lt_one.trans_le s.d.L_ge
  exact (sub_le_sub (div_le_div_of_nonneg_right h hr.le) le_rfl).trans_eq (by field_simp; ring)

theorem cut_sum (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j)
    (hY : ∀ i, |x.Y i| ≤ s.d.r/s.d.L^10) (hL : 100 ≤ s.d.L)
    (hr : 0 < s.d.r) (ω : α) :
    max (‖b.atPoint μ a ξ ω‖/s.d.r-3/4) 0 ≤ max (‖w.Dstar‖/s.d.r-3/4) 0 +
      (max (b.mainScalar (ξ ω)) 0+2/s.d.L^10) := by
  have hd : ‖w.Dstar‖/s.d.r ≤ 1 := (div_le_one hr).mpr w.feasible
  have hv := le_max_right (b.mainScalar (ξ ω)) 0
  have hb := le_max_right (‖w.Dstar‖/s.d.r-3/4) 0
  refine (b.cut_upper ht hY hL hr ω).trans (max_le ?_ (by positivity))
  rw [← add_assoc]
  exact add_le_add (add_le_add (le_max_left _ _) ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans
      (mul_le_of_le_one_left hv hd))) le_rfl

theorem radial_nonneg (s : MaxInput N n k ι) (Z : Fin n → ℝ) :
    0 ≤ s.data.P Z := by
  have hb : 0 ≤ s.data.B := s.q.bn
  unfold MoveData.P
  split <;> positivity

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. Mean-zero scalar perturbation in the quadratic range -/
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

private theorem cut_square {z d u t : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hh : z ≤ max (d-3/4+d*u+2*t) 0) :
    z^2 ≤ (max (d-3/4) 0)^2 + (2*max (d-3/4) 0*d)*u + 2*u^2 + 12*t := by
  let B := max (d-3/4) 0
  have hB : B ≤ 1 := max_le (by linarith) zero_le_one
  have h₁ : z ≤ |B+d*u+2*t| := hh.trans
    (max_le ((add_le_add_left (add_le_add_left (le_max_left _ _) _) _).trans
      (le_abs_self _)) (abs_nonneg _))
  have h₂ := pow_le_pow_left₀ hz h₁ 2
  rw [sq_abs] at h₂
  change z^2 ≤ B^2 + (2*B*d)*u + 2*u^2 + 12*t
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hd' 2) (sq_nonneg u)
  linarith only [h₂,hu,sq_nonneg (d*u-2*t),mul_le_mul_of_nonneg_right hB ht,
    mul_le_mul_of_nonneg_right ht' ht]

theorem main_before (hfinal : s.data.finalRange = false) (z : Fin t → ℝ) :
    b.mainScalar z = Tracks.limit (1/32) (gaussian b.a z) := by
  have hb : b.β ≤ 0 := by simpa only [Input.limit,hfinal,Bool.false_eq_true,ite_false] using b.hb.2
  have hzero := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (b.e i))).mp
    (b.se.trans (le_antisymm hb b.hb.1))
  have he (i) : b.e i = 0 := by simpa using hzero i (mem_univ _)
  simp [mainScalar,gaussian,he,Tracks.limit]

theorem main_mean (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J) :
    Integrable (fun ω => b.mainScalar (ξ ω)) μ ∧ (∫ ω, b.mainScalar (ξ ω) ∂μ) = 0 := by
  have hx := ht.meas
  have hm : Measurable (fun ω => b.mainScalar (ξ ω)) := by
    unfold mainScalar Tracks.limit gaussian
    fun_prop
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable (1/16) (ae_of_all _ fun ω => ?_),
    ht.odd_mean hm ?_⟩
  · rw [Real.norm_eq_abs]
    exact (b.scalar_abs _).1
  intro ω
  have hg v : gaussian v (ξ (J ω)) = -gaussian v (ξ ω) := by
    simp [ht.neg,gaussian,mul_neg,sum_neg_distrib]
  simp only [mainScalar,hg,Tracks.limit_neg (by norm_num : (0:ℝ) ≤ 1/32)]
  ring

theorem before_pointwise (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j)
    (hY : ∀ i, |x.Y i| ≤ s.d.r/s.d.L^10) (hL : 100 ≤ s.d.L)
    (hr : 0 < s.d.r) (hfinal : s.data.finalRange = false) (ω : α) :
    let d := ‖w.Dstar‖/s.d.r
    s.data.P (b.atPoint μ a ξ ω) ≤
      s.data.P w.Dstar + (256*s.q.B*(2*max (d-3/4) 0*d))*b.mainScalar (ξ ω) +
      (512*s.q.B)*(gaussian b.a (ξ ω))^2 + 3072*s.q.B*(1/s.d.L^10) := by
  intro d
  have hh : d ≤ 1 := (div_le_one hr).mpr w.feasible
  have hl := zero_lt_one.trans_le s.d.L_ge
  have hm := b.cut_upper (ξ:=ξ) ht hY hL hr ω
  rw [show (2:ℝ)/s.d.L^10 = 2*(1/s.d.L^10) by ring] at hm
  have h₀ := cut_square (le_max_right _ _) (div_nonneg (norm_nonneg _) hr.le) hh
    (by positivity) (div_le_self zero_le_one (one_le_pow₀ s.d.L_ge)) hm
  have h₁ : b.mainScalar (ξ ω)^2 ≤ (gaussian b.a (ξ ω))^2 := by
    rw [b.main_before hfinal]
    exact Tracks.limit_square (by norm_num) _
  rw [MoveData.P,MoveData.P,ite_eq_right (by simp [hfinal]),ite_eq_right (by simp [hfinal])]
  change 256*s.q.B*max (‖b.atPoint μ a ξ ω‖/s.d.r-3/4) 0 ^ 2 ≤
    256*s.q.B*max (‖w.Dstar‖/s.d.r-3/4) 0 ^ 2 + _ + _ + _
  unfold d
  linarith only [mul_le_mul_of_nonneg_left h₀ s.q.bn,mul_le_mul_of_nonneg_left h₁ s.q.bn]

theorem before_mean (i : Fin n)
    (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (h22 : w.Eq22) (hY : ∀ i, |x.Y i| ≤ s.d.r/s.d.L^10) (hL : 100 ≤ s.d.L)
    (hr : 0 < s.d.r) (hfinal : s.data.finalRange = false) :
    (∫ ω in {ω | a.y ω = 0}, s.data.P (b.atPoint μ a ξ ω) ∂μ) ≤
      s.data.P w.Dstar + 512*s.q.B*x.θ + 3072*s.q.B*(1/s.d.L^10) := by
  have hi := radial_integrable (μ:=μ) (b.atPoint_meas ht.trip ht.meas)
    (b.box ht.trip h22 hY hL)
  obtain ⟨hj,hm⟩ := b.main_mean ht
  obtain ⟨hg,he⟩ := scalar_square i ht b.sa
  let d := ‖w.Dstar‖/s.d.r
  let A := 256*s.q.B*(2*max (d-3/4) 0*d)
  let B := 3072*s.q.B*(1/s.d.L^10)
  have h₁ : Integrable (fun ω => s.data.P w.Dstar + A*b.mainScalar (ξ ω)) μ :=
    (integrable_const _).add (hj.const_mul A)
  have h₂ : Integrable (fun ω => s.data.P w.Dstar + A*b.mainScalar (ξ ω) +
      (512*s.q.B)*(gaussian b.a (ξ ω))^2) μ := h₁.add (hg.const_mul _)
  have h₃ : Integrable (fun ω => s.data.P w.Dstar + A*b.mainScalar (ξ ω) +
      (512*s.q.B)*(gaussian b.a (ξ ω))^2 + B) μ := h₂.add (integrable_const _)
  refine (setIntegral_le_integral hi (ae_of_all _ fun _ => radial_nonneg s _)).trans
    ((integral_mono hi h₃ (b.before_pointwise ht.trip hY hL hr hfinal)).trans ?_)
  rw [integral_add h₂ (integrable_const _),integral_add h₁ (hg.const_mul _),
    integral_add (integrable_const _) (hj.const_mul _),integral_const_mul,integral_const_mul,
    he,hm,mul_zero,add_zero,integral_const,integral_const,probReal_univ,one_smul,one_smul]
  have hb := s.q.bn
  have hn : 0 ≤ x.θ := x.hθ
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hn (by linarith only [x.height_bounds.2])) (by positivity))) le_rfl

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. Weighted clipping estimate for all additional motions -/
noncomputable section
namespace Slicing.Paper.Height.Input.Optimal
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r}

private theorem diag_bound {p L Γ E B : ℝ} (hp : 0 < p) (hl : 1 ≤ L)
    (hg : L^200 ≤ Γ) (he : 0 ≤ E) (hf : E*(Γ/(2*p)^2) ≤ 3*L^2*B) :
    E*(4*L^10/p^2) ≤ 48*B := by
  have h := zero_lt_one.trans_le hl
  have hh := (pow_le_pow_right₀ hl (by norm_num : (12:ℕ) ≤ 200)).trans hg
  have hc := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh
    (sq_nonneg (2*p))) he).trans hf
  apply le_of_mul_le_mul_left _ (by positivity : 0 < L^2)
  calc
    _ = 16*(E*(L^12/(2*p)^2)) := by field_simp <;> ring
    _ ≤ 16*(3*L^2*B) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 950000 in
theorem jump_error (h : x.Optimal S) {C : ℝ} (hr : s.q.Rows s.rows s.c₁ C 1)
    (he : (s.d.E.card:ℝ) ≤ s.q.B) (h22 : w.Eq22)
    (ha : 1/s.d.L ≤ s.d.a) (hC : 1+4*C ≤ s.d.L)
    (hL : 100 ≤ s.d.L) (hΓ : s.d.L^200 ≤ s.d.Γ)
    (hj : (j:ℝ) ≤ s.d.L) (hn : 100 ≤ (N:ℝ)) (hl : s.d.L = Real.log (N:ℝ))
    (hΛ : s.d.L^200 ≤ 9*s.d.p*s.d.r)
    (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j) :
    let H := fun ω => x.weightedSq S (a.error μ s.d ω)
    Integrable H μ ∧ (∫ ω, H ω ∂μ) ≤
      48*((N:ℝ)⁻¹)^250*(s.B' (x.D+x.Y) S + (∫ ω, a.N ω ∂μ)) := by
  intro H
  have hm : 3/2 ≤ x.height := le_trans (by norm_num) x.height_bounds.1
  have hm' := x.height_bounds.2.le
  have hi (i) := (ht.error_moment hm hm' hj hL hn hl hΛ i).2.2.1
  have hc (i) := (ht.error_moment hm hm' hj hL hn hl hΛ i).2.2.2
  have hp := s.d.p_pos
  have hz := ht.extra_energy hm hm'
  let δ := ((N:ℝ)⁻¹)^250
  have hd : 0 ≤ δ := by unfold δ; positivity
  have h₁ : (∫ ω, ∑ i, a.error μ s.d ω i ^ 2 ∂μ) ≤ δ*(3/s.d.p*(∫ ω, a.N ω ∂μ)) := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz hd)
    rw [mul_sum]
    exact sum_le_sum fun i _ => hc i
  have hi₁ := (integrable_finsetSum _ (fun i (_ : i ∈ univ) => hi i)).const_mul (2*s.d.p)
  have hh₁ : 2*s.d.p*(∫ ω, ∑ i, a.error μ s.d ω i ^ 2 ∂μ) ≤ 6*δ*(∫ ω, a.N ω ∂μ) :=
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*s.d.p)).trans_eq (by field_simp; ring)
  obtain ⟨ψ,hψ,hs,hf⟩ := h.free_frame
  have hψ' : 0 ≤ ∑ i, ψ i := sum_nonneg fun i _ => hψ i
  have hdg := diag_bound hp s.d.L_ge hΓ hψ' (hs.trans (h.rho_late hr he h22 ha hC))
  obtain ⟨hi₂,hh₂⟩ := Covariance.weighted_moment (Z := a.error μ s.d)
    (d := fun _ => 4*s.d.L^10/s.d.p^2) (δ := δ) hψ hi
    (fun i => (hc i).trans (mul_le_mul_of_nonneg_left (ht.extra_diag hm hm' hj i) hd))
  rw [← sum_mul] at hh₂
  have hv (ω) := hf (a.error μ s.d ω) (ht.error_off ω)
  have hh : Measurable H := by
    have hZ (i) := (ht.extra_int i hm hm').1
    have hE (i) : Measurable (fun ω => a.error μ s.d ω i) := by
      unfold History.error centeredError truncError Tracks.limit
      exact (measurable_const.max (measurable_const.min (hZ i)) |>.sub (hZ i)).sub measurable_const
    unfold H weightedSq dotProduct
    fun_prop
  have hI : Integrable H μ := (hi₁.add hi₂).mono_nonneg hh.aestronglyMeasurable
    (ae_of_all μ (fun ω => weightedSq_nn h _)) (ae_of_all μ hv)
  refine ⟨hI,(integral_mono hI (hi₁.add hi₂) hv).trans ?_⟩
  rw [integral_add' hi₁ hi₂,integral_const_mul]
  have hh₃ := hh₂.trans (mul_le_mul_of_nonneg_left hdg hd)
  have hn₀ : 0 ≤ (∫ ω, a.N ω ∂μ) := integral_nonneg ht.count_nonneg
  change _ ≤ 48*δ*_
  linarith only [hh₁,hh₃,mul_nonneg hd hn₀]

end Slicing.Paper.Height.Input.Optimal
end
end

@[expose] public section

/-! # §5.1. Both clipping errors in the same terminal history -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}
    {p : Params s.data} {K : ℝ} (b : x.Blocks S U)

theorem diff (μ : Measure α) (a : History α n r) (ξ : α → Fin t → ℝ) (ω : α) :
    b.atPoint μ a ξ ω - a.X ω =
      (b.rawClip (ξ ω) - a.base x.origin ω) + a.error μ s.d ω := by
  unfold atPoint History.base
  abel

private theorem projection_int (h : x.Optimal S) (V : α → Fin n → ℝ)
    (hm : Measurable V) (hi : Integrable (fun ω => x.weightedSq S (V ω)) μ)
    (i : Fin k) :
    MemLp (fun ω => scaledRow s.d (x.l2 S) i ⬝ᵥ V ω) 2 μ := by
  have hmi : Measurable (fun ω => scaledRow s.d (x.l2 S) i ⬝ᵥ V ω) := by
    unfold dotProduct
    fun_prop
  apply (memLp_two_iff_integrable_sq hmi.aestronglyMeasurable).mpr
  refine hi.mono_nonneg (hmi.pow_const 2).aestronglyMeasurable
    (ae_of_all μ fun ω => sq_nonneg _) (ae_of_all μ fun ω => ?_)
  rw [Trip.scaled_dot h.l2_pos]
  exact single_le_sum (f := fun l => (s.d.v l ⬝ᵥ V ω)^2/x.l2 S l)
    (fun l _ => div_nonneg (sq_nonneg _) (h.l2_pos l).le) (mem_univ i)

theorem paired (h : x.Optimal S) (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (he : ∀ i, Integrable (fun ω => a.error μ s.d ω i) μ ∧
      (∫ ω, a.error μ s.d ω i ∂μ) = 0)
    (hi : Integrable (fun ω => x.weightedSq S (b.rawClip (ξ ω) - a.base x.origin ω)) μ)
    (hi' : Integrable (fun ω => x.weightedSq S (a.error μ s.d ω)) μ) (i : Fin k) :
    let f := x.change S a (b.atPoint μ a ξ) i
    Integrable f μ ∧ Integrable (fun ω => (f ω)^2) μ ∧ (∫ ω, f ω ∂μ) = 0 := by
  dsimp only
  unfold change
  simp_rw [b.diff,dotProduct_add]
  have hm : Measurable (fun ω => b.rawClip (ξ ω) - a.base x.origin ω) := by
    simp only [ht.eq]
    have hm := ht.meas
    have hc := b.rawClip_cont
    unfold vector gaussian
    fun_prop
  have hz : Measurable a.Z := Measurable.of_eval fun i =>
    (ht.trip.extra_int i (by linarith only [x.height_bounds.1]) x.height_bounds.2.le).1
  have hm' : Measurable (a.error μ s.d) := by
    apply Measurable.of_eval
    intro l
    unfold History.error centeredError truncError Tracks.limit
    fun_prop
  have h₁ := projection_int h _ hm hi i
  have h₂ := projection_int h _ hm' hi' i
  have h₃ := h₁.add h₂
  refine ⟨h₃.integrable (by norm_num),h₃.integrable_sq,?_⟩
  rw [integral_add (h₁.integrable (by norm_num)) (h₂.integrable (by norm_num)),
    (b.mean ht _).2,zero_add]
  unfold dotProduct
  rw [integral_finsetSum _ (fun l _ => (he l).1.const_mul _)]
  exact sum_eq_zero fun l _ => by rw [integral_const_mul,(he l).2,mul_zero]

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. Normalized second moment in phase two -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}
    {p : Params s.data} {K : ℝ} (b : x.Blocks S U)

private theorem powers {A L M : ℝ} (ha : 0 ≤ A) (hl : 100 ≤ L) (hm : L ≤ M) :
    2*(12*(L⁻¹)^250*(3*L^2*A)+48*(M⁻¹)^250*A) ≤ A/L^190 := by
  have h : 1 ≤ L := by linarith only [hl]
  have hp : 0 < L := zero_lt_one.trans_le h
  have hm₀ := hp.trans_le hm
  have h₁ : (M⁻¹)^250 ≤ (L⁻¹)^250 := by gcongr
  have h₂ : 168 ≤ L^58 := le_trans
    (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 2))
    (pow_le_pow_right₀ h (by norm_num))
  refine le_trans (b := 2*(12*(L⁻¹)^250*(3*L^2*A)+48*(L⁻¹)^250*A)) (by gcongr) ?_
  rw [inv_pow]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sq_nonneg L) ha),
    mul_le_mul_of_nonneg_right (one_le_pow₀ h (n := 2)) ha]

theorem sq_pair (h : x.Optimal S) (μ : Measure α) (a : History α n r) (ξ : α → Fin t → ℝ)
    (ω : α) :
    (∑ i, (x.change S a (b.atPoint μ a ξ) i ω)^2) ≤
      2*(x.weightedSq S (b.rawClip (ξ ω) - a.base x.origin ω) +
      x.weightedSq S (a.error μ s.d ω)) := by
  simp only [change,b.diff,weightedSq,← sum_add_distrib,mul_sum,← Trip.scaled_dot h.l2_pos]
  refine sum_le_sum fun i _ => ?_
  rw [dotProduct_add]
  linarith only [sq_nonneg (scaledRow s.d (x.l2 S) i ⬝ᵥ
    (b.rawClip (ξ ω) - a.base x.origin ω) - scaledRow s.d (x.l2 S) i ⬝ᵥ a.error μ s.d ω)]

set_option maxHeartbeats 950000 in
theorem clip_sq (i₀ : Fin n) (h : x.Optimal S)
    {C : ℝ} (hr : s.q.Rows s.rows s.c₁ C 1) (he : (s.d.E.card:ℝ) ≤ s.q.B)
    (h22 : w.Eq22) (ha : 1/s.d.L ≤ s.d.a) (hC : 1+4*C ≤ s.d.L)
    (sc : p.Scale K s.d.L) (hθ : x.θ = p.θ) (hc : x.c = p.c)
    (hΓ : s.d.L^200 ≤ s.d.Γ) (hj : (j:ℝ) ≤ s.d.L)
    (hn : 100 ≤ (N:ℝ)) (hl : s.d.L = Real.log (N:ℝ))
    (hΛ : s.d.L^200 ≤ 9*s.d.p*s.d.r)
    (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J) :
    let f := x.change S a (b.atPoint μ a ξ)
    (∀ i, Integrable (f i) μ ∧ Integrable (fun ω => (f i ω)^2) μ ∧
      (∫ ω, f i ω ∂μ) = 0) ∧
    (∑ i, ∫ ω, (f i ω)^2 ∂μ) ≤
      (s.B' (x.D+x.Y) S + (∫ ω, a.N ω ∂μ))/s.d.L^190 := by
  intro f
  have hL := sc.scale_ge
  have hm : 3/2 ≤ x.height := by linarith only [x.height_bounds.1]
  have hm' := x.height_bounds.2.le
  obtain ⟨h₁,g₁⟩ := b.raw_error i₀ h ht sc hθ hc
  obtain ⟨h₂,g₂⟩ := h.jump_error hr he h22 ha hC hL hΓ hj hn hl hΛ ht.trip
  have ho (i) := ht.trip.error_moment hm hm' hj hL hn hl hΛ i
  have hi := b.paired h ht (fun i => ⟨(ho i).1,(ho i).2.1⟩) h₁ h₂
  refine ⟨hi,?_⟩
  have hn₀ : 0 ≤ (∫ ω, a.N ω ∂μ) := integral_nonneg ht.trip.count_nonneg
  have hn₁ : s.d.L ≤ (N:ℝ) := by
    rw [hl]
    linarith only [Real.log_le_sub_one_of_pos (by linarith only [hn] : 0 < (N:ℝ))]
  have hB := s.q.bn.trans h.B'_ge
  have hp := zero_lt_one.trans_le s.d.L_ge
  have hR := (h.rho_late hr he h22 ha hC).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn₀) (by positivity))
  have hs := fun i (_ : i ∈ univ) => (hi i).2.1
  rw [← integral_finsetSum _ hs]
  refine (integral_mono (integrable_finsetSum _ hs) ((h₁.add h₂).const_mul 2)
    (b.sq_pair h μ a ξ)).trans ?_
  rw [integral_const_mul,integral_add' h₁ h₂]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (g₁.trans (mul_le_mul_of_nonneg_left hR (by positivity))) g₂)
    (by norm_num : (0:ℝ) ≤ 2)).trans (powers (add_nonneg hB hn₀) hL hn₁)

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. A uniform logarithmic floor for the actual clipped point -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}
    {p : Params s.data} {K : ℝ} (b : x.Blocks S U)

private theorem cauchy {v z : Fin n → ℝ} (hv : (∑ i, v i^2) ≤ 1) :
    (v ⬝ᵥ z)^2 ≤ ∑ i, z i^2 :=
  (sum_mul_sq_le_sq_mul_sq _ v z).trans (mul_le_of_le_one_left
    (sum_nonneg fun _ _ => sq_nonneg _) hv)

theorem unit_quad (h : x.Optimal S) (sc : p.Scale K s.d.L) (hr : s.d.r ≤ 1)
    {v : Fin n → ℝ} (hv : (∑ i, v i^2) ≤ 1) : quad S v ≤ (n:ℝ) := by
  have hd (i) : S i i ≤ 1 := by
    have h₀ : 0 < s.d.L := zero_lt_one.trans_le s.d.L_ge
    have h₁ : 1/2 ≤ Real.log s.d.L := by
      have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr h₀)
      rw [Real.log_inv] at h₂
      have h₃ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
        (show 2 ≤ s.d.L by linarith only [sc.scale_ge])
      rw [one_div s.d.L] at h₃
      linarith only [h₂,h₃]
    have h₃ := sc.coordinate (h.diag i)
    rw [show s.data.d.r = s.d.r from rfl] at h₃
    have h₄ : Real.sqrt (S i i) ≤ 1 := by
      linarith only [hr,h₃,mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (S i i)),
        Real.sqrt_nonneg (S i i)]
    simpa only [Real.sq_sqrt (h.psd.diag_nonneg (i:=i)),one_pow] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h₄ 2
  obtain ⟨V,hV⟩ := factor h.psd
  rw [← hV,gram_quad]
  calc
    _ ≤ ∑ l, ∑ i, V i l^2 := sum_le_sum fun l _ => cauchy (z:=fun i => V i l) hv
    _ = ∑ i, S i i := by rw [sum_comm]; simp only [← hV,gram_diag]
    _ ≤ ∑ _ : Fin n, (1:ℝ) := sum_le_sum fun i _ => hd i
    _ = _ := by simp

theorem score_bound (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j)
    (h22 : w.Eq22) (hY : ∀ i, |x.Y i| ≤ s.d.r/s.d.L^10)
    (hL : 100 ≤ s.d.L) (hr : s.d.r ≤ 1) (ω : α) {v : Fin n → ℝ}
    (hv : (∑ i, v i^2) ≤ 1) :
    (v ⬝ᵥ (b.atPoint μ a ξ ω - x.origin))^2 ≤ (n:ℝ)*16 := by
  refine (cauchy hv).trans ?_
  refine le_trans (b := ∑ _ : Fin n, (16:ℝ)) ?_ (by simp)
  apply sum_le_sum
  intro i _
  have h₁ : |b.atPoint μ a ξ ω i| ≤ s.d.r := by
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm (b.atPoint μ a ξ ω) i).trans (b.box ht h22 hY hL ω)
  have h₂ : |x.origin i| ≤ 3*s.d.r := by
    simp only [origin,Pi.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add (x.dstar_bound i)
      ((abs_add_le _ _).trans (add_le_add (x.D_bound i) (x.hY i)))).trans ?_)
    change s.d.r + (s.d.r+s.d.r) ≤ _
    linarith
  have h₃ : |b.atPoint μ a ξ ω i - x.origin i| ≤ 4 :=
    (abs_sub _ _).trans (by linarith only [h₁,h₂,hr])
  simpa only [Pi.sub_apply,sq_abs,show (4:ℝ)^2 = 16 by norm_num] using
    pow_le_pow_left₀ (abs_nonneg _) h₃ 2

theorem log_floor {M L ε : ℝ} (hn : 100 ≤ M) (hl : L = Real.log M) (he : ε = 1/M^10) :
    0 ≤ Real.log (6*(M^2)^2/ε^2) ∧ Real.log (6*(M^2)^2/ε^2) ≤ 30*L := by
  have hm : 0 < M := by linarith
  rw [he,hl,Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num)
    (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,one_div,Real.log_inv,Real.log_pow]
  have h₀ := Real.log_nonneg (show (1:ℝ) ≤ 6 by norm_num)
  have h₁ := Real.log_le_log (by norm_num : (0:ℝ)<6) (by linarith only [hn] : 6 ≤ M)
  norm_num
  constructor <;> linarith only [h₀,h₁]

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. Clipping at the last height with all estimates on the same path -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}
    {p : Params s.data} {K : ℝ}

structure LateClip (x : Input w) (p : Params s.data) (K : ℝ) (j : ℕ) : Prop where
  nz : Nonempty (Fin n)
  rows : ∃ C, s.q.Rows s.rows s.c₁ C 1 ∧ 1+4*C ≤ s.d.L
  card : (s.d.E.card:ℝ) ≤ s.q.B
  eq22 : w.Eq22
  a : 1/s.d.L ≤ s.d.a
  sc : p.Scale K s.d.L
  theta : x.θ = p.θ
  c : x.c = p.c
  gamma : s.d.L^200 ≤ s.d.Γ
  steps : (j:ℝ) ≤ s.d.L
  size : 100 ≤ (N:ℝ)
  log : s.d.L = Real.log (N:ℝ)
  lambda : s.d.L^200 ≤ 9*s.d.p*s.d.r
  rad : s.d.r ≤ 1
  Y : ∀ i, |x.Y i| ≤ s.d.r/s.d.L^10
  dim : n ≤ N
  unit : ∀ i, (∑ l, s.d.v i l^2) ≤ 1
  eps : s.d.ε = 1/(N:ℝ)^10

namespace Blocks
variable (b : x.Blocks S U) (h : x.Optimal S) (c : LateClip x p K j)
include h c

theorem clipped (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J) :
    x.Clipped S a μ (b.atPoint μ a ξ) ((N:ℝ)^2) ∧
    (∑ i, ∫ ω, (x.change S a (b.atPoint μ a ξ) i ω)^2 ∂μ) ≤
      (s.B' (x.D+x.Y) S + (∫ ω, a.N ω ∂μ))/s.d.L^190 := by
  obtain ⟨C,hr,hC⟩ := c.rows
  obtain ⟨i₀⟩ := c.nz
  obtain ⟨h₀,h₁⟩ := b.clip_sq i₀ h hr c.card c.eq22 c.a hC c.sc c.theta c.c c.gamma
    c.steps c.size c.log c.lambda ht
  have hn : (n:ℝ)*16 ≤ ((N:ℝ)^2)^2 := by
    have h₂ : (n:ℝ) ≤ N := by exact_mod_cast c.dim
    have h₃ : 1 ≤ (N:ℝ) := by linarith only [c.size]
    refine (mul_le_mul h₂ (by linarith only [c.size] : 16 ≤ (N:ℝ))
      (by norm_num) (by positivity)).trans ?_
    rw [← sq]
    exact le_self_pow₀ (one_le_pow₀ h₃) (by norm_num)
  refine ⟨⟨fun i => ae_of_all μ fun ω =>
      (b.score_bound ht.trip c.eq22 c.Y c.sc.scale_ge c.rad ω (c.unit i)).trans hn,
    fun i => (unit_quad h c.sc c.rad (c.unit i)).trans
      ((le_mul_of_one_le_right (by positivity) (by norm_num : (1:ℝ) ≤ 16)).trans hn),
    fun i => (h₀ i).1,fun i => (h₀ i).2.1,fun i => (h₀ i).2.2⟩,h₁⟩

open Slicing.Body (law)
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1200000 in
theorem terminal {y : ℝ} (ht : Trip s.d U x.origin w.F₀ x.height μ a y j)
    (d : Driver P) (hy : 1/s.d.L^3 ≤ y) (hym : y < x.height) :
    let ν := μ.prod (P.prod (law (t+r)))
    let a' := a.across U d 0 y x.height
    ∀ ξ' J', Tracks s.d U x.origin w.F₀ x.height ν a' 0 j ξ' J' →
      let Z := b.atPoint ν a' ξ'
      Integrable (fun ω => s.d.Fx (Z ω) (atExit a' U ω)) ν ∧
      s.d.Fx x.origin S + (∫ ω, a'.G ω ∂ν) ≤
        (∫ ω, s.d.Fx (Z ω) (atExit a' U ω) ∂ν) +
        (s.B' (x.D+x.Y) S + (∫ ω, a'.N ω ∂ν))/s.d.L^9 := by
  intro ν a' ξ' J' ht' Z
  obtain ⟨C,hr,hC⟩ := c.rows
  obtain ⟨hf,hf'⟩ := log_floor c.size c.log c.eps
  obtain ⟨hi,hj⟩ := b.clipped h c ht'
  have he : (∫ ω, a'.N ω ∂ν) = ∫ ω, a.N ω ∂μ := by
    simp only [a',ν,History.across,integral_fun_fst a.N,probReal_univ,one_smul]
  rw [he] at hj ⊢
  exact h.clip_late hr c.card c.eq22 c.a hC c.sc.scale_ge c.gamma b.whole c.steps
    ht d hy hym hf hf' Z hi hj

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. The expected trace at exit, including every inserted covariance -/
noncomputable section
namespace Slicing.Paper.Height.Input
open scoped Classical
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}
    {p : Params s.data} {K : ℝ}

theorem exit_trace (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j)
    (hU : cov U = S) :
    Integrable (fun ω => (atExit a U ω).trace) μ ∧
    s.d.p*(∫ ω, (atExit a U ω).trace ∂μ) =
      x.height*s.d.p*S.trace + x.height*(∫ ω, a.N ω ∂μ) := by
  obtain ⟨hi,he⟩ := ht.base_height
  obtain ⟨hj,hj'⟩ := ht.upper_trace
  have hf : (fun ω => (atExit a U ω).trace) =ᵐ[μ]
      fun ω => x.height*S.trace*a.y ω + (a.y ω)^2*(cov (a.V ω)).trace := by
    filter_upwards [ht.base_boundary] with ω hω
    rw [atExit,hU,trace_smul,smul_eq_mul,trace_add]
    rcases hω with h|h <;> rw [h] <;> ring
  refine ⟨((hi.const_mul _).add hj).congr hf.symm,?_⟩
  rw [integral_congr_ae hf,integral_add (hi.const_mul _) hj,integral_const_mul,he,hj',
    mul_add,mul_div_cancel₀ _ s.d.p_pos.ne']
  ring

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. Both endpoint inequalities with the actual gap retained -/
noncomputable section
namespace Slicing.Paper.Height.Input
open scoped Classical
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}
    {p : Params s.data} {K : ℝ}

def commonExit (w : Move s.data) (Z : Fin n → ℝ) (T : Cov n) :=
  w.Astar + s.d.A Z + 3/2*s.d.a*s.d.p*sqNorm Z +
    1/38*s.d.a*s.d.p*sqNorm (Z-w.Dstar) + s.d.p*T.trace

def bottom (s : MaxInput N n k ι) (Z : Fin n → ℝ) :=
  s.data.P Z + (s.Phi (s.x+Z) + s.Pi (s.x+Z))

def top (w : Move s.data) (γ : ℝ) (Z : Fin n → ℝ) (T : Cov n) :=
  (γ - s.d.a*w.E/40) - s.d.gap Z T

theorem both_exits {Z : α → Fin n → ℝ} {γ : ℝ}
    (h : x.Optimal S) (c : LateClip x p K j) (hU : cov U = S)
    (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j)
    (h23 : w.Eq23 γ s.d.gap) (hz : ∀ ω, ‖Z ω‖ ≤ s.d.r) :
    ∀ᵐ ω ∂μ, s.d.Fx (Z ω) (atExit a U ω) ≤
      commonExit w (Z ω) (atExit a U ω) +
        {z | a.y z = 0}.indicator (fun z => bottom s (Z z)) ω +
        {z | a.y z = x.height}.indicator (fun z => top w γ (Z z) (atExit a U z)) ω := by
  have hm : 0 < x.height := lt_of_lt_of_le (by norm_num) x.height_bounds.1
  have hap : 0 ≤ s.d.a*s.d.p := mul_nonneg x.ha.le s.d.p_pos.le
  filter_upwards [ht.base_boundary] with ω hω
  rcases hω with hy|hy
  · have he := lower (w:=w) a U Z hz ω hy
    have h₀ : (atExit a U ω).trace = 0 := by simp [atExit,hy]
    have hh : a.y ω ≠ x.height := by rw [hy]; exact hm.ne
    rw [Set.indicator_of_mem (show ω ∈ {z | a.y z = 0} from hy),
      Set.indicator_of_notMem (show ω ∉ {z | a.y z = x.height} from hh)]
    rw [commonExit,bottom,h₀,sqNorm,sqNorm]
    linarith only [he,mul_nonneg hap
      (sum_nonneg (s:=univ) (fun i _ => sq_nonneg ((Z ω-w.Dstar) i)))]
  · have hc : s.d.allowed (Z ω) (atExit a U ω) := by
      rw [atExit,hy]
      obtain ⟨y,lists,hy',hJ,_⟩ := ht.rates ω
      rw [hU,← hJ]
      exact ⟨hz ω,h.jump_caps lists hy' c.steps c.gamma c.a c.sc.scale_ge⟩
    have he := h23 (Z ω) (atExit a U ω) hc
    have hh : a.y ω ≠ 0 := by rw [hy]; exact hm.ne'
    rw [Set.indicator_of_notMem (show ω ∉ {z | a.y z = 0} from hh),
      Set.indicator_of_mem (show ω ∈ {z | a.y z = x.height} from hy)]
    rw [commonExit,top,Move.E]
    have hq := mul_le_mul_of_nonneg_left (top_quad w.Dstar (Z ω)) hap
    simp only [show s.data.d.a = s.d.a from rfl,show s.data.d.p = s.d.p from rfl,
      show s.data.d.A = s.d.A from rfl,show s.data.d.Fx = s.d.Fx from rfl,sqNorm] at he hq ⊢
    linarith only [he,hq]

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. Integrate the common linear, quadratic and trace terms -/
noncomputable section
namespace Slicing.Paper.Height.Input
open scoped Classical
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}
    {p : Params s.data} {K : ℝ}

variable {Z : α → Fin n → ℝ}

theorem exit_common (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j)
    (hU : cov U = S)
    (hm : Measurable Z) (hz : ∀ ω, ‖Z ω‖ ≤ s.d.r)
    (hc : ∀ i, (∫ ω, Z ω i - x.origin i ∂μ) = 0)
    (hf : Integrable (fun ω => s.d.Fx (Z ω) (atExit a U ω)) μ) :
    Integrable (fun ω => s.d.gap (Z ω) (atExit a U ω)) μ ∧
    Integrable (fun ω => commonExit w (Z ω) (atExit a U ω)) μ ∧
    (∫ ω, commonExit w (Z ω) (atExit a U ω) ∂μ) =
      s.d.Fx w.Dstar 0 + w.Az (x.D+x.Y) +
      (3/2+1/38)*s.d.a*s.d.p*(sqNorm (x.D+x.Y)+(∫ ω, sqNorm (Z ω-x.origin) ∂μ)) +
      x.height*s.d.p*S.trace + x.height*(∫ ω, a.N ω ∂μ) -
      s.data.P w.Dstar - s.Phi w.z - s.Pi w.z := by
  have ha : Integrable (fun ω => s.d.A (Z ω)) μ :=
    box_integrable hm hz s.d.A s.d.A.continuous_of_finiteDimensional
  have hq : Integrable (fun ω => sqNorm (Z ω)) μ :=
    box_integrable hm hz sqNorm (by unfold sqNorm; fun_prop)
  have hd : Integrable (fun ω => sqNorm (Z ω-w.Dstar)) μ :=
    box_integrable hm hz (fun z => sqNorm (z-w.Dstar)) (by unfold sqNorm; fun_prop)
  obtain ⟨it,et⟩ := exit_trace ht hU
  have iq := hq.const_mul (3/2*s.d.a*s.d.p)
  have id' := hd.const_mul (1/38*s.d.a*s.d.p)
  have ia := (integrable_const w.Astar).add ha
  have ip := it.const_mul s.d.p
  refine ⟨(((((integrable_const s.d.Fxbase).add ha).add
    (hq.const_mul (s.d.a*s.d.p))).add ip).add (integrable_const s.d.beta)).sub hf,
    ((ia.add iq).add id').add ip,?_⟩
  have h₁ := sq_mean hm hz hc 0
  simp only [sub_zero] at h₁
  have h₂ := sq_mean hm hz hc w.Dstar
  have h₃ : x.origin - w.Dstar = x.D+x.Y := by rw [origin,add_sub_cancel_left]
  rw [h₃] at h₂
  unfold commonExit
  have ie := integral_add' ((ia.add iq).add id') ip
  rw [integral_add' (ia.add iq) id',
    integral_add' ia iq,integral_add' (integrable_const w.Astar) ha,
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,integral_const_mul,
    linear_mean hm hz hc s.d.A,h₁,h₂,et] at ie
  simp only [Pi.add_apply] at ie
  rw [ie]
  have hx : sqNorm x.origin = sqNorm w.Dstar + 2*(w.Dstar ⬝ᵥ (x.D+x.Y)) + sqNorm (x.D+x.Y) := sqNorm_add _ _
  rw [hx,show s.d.A x.origin = s.d.A w.Dstar + s.d.A (x.D+x.Y) from map_add _ _ _]
  have he : w.Astar = s.d.Fx w.Dstar 0 - s.d.A w.Dstar -
      3/2*s.d.a*s.d.p*sqNorm w.Dstar - s.data.P w.Dstar - s.Phi w.z - s.Pi w.z := rfl
  have he' : w.Az (x.D+x.Y) = s.d.A (x.D+x.Y) +
      3*s.d.a*s.d.p*(w.Dstar ⬝ᵥ (x.D+x.Y)) := rfl
  rw [he,he']
  ring

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §11. Gaussian boundary data for the jump estimate (70)

Their heat extension is explicit. After mixing over the lifetime,
the extension still has the exact strip semigroup property. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal

namespace Bump

def datum (w x : ℝ) := Real.exp (-(x^2)/(2*w^2))
def kernel (w x Q : ℝ) := w/Real.sqrt Q*Real.exp (-(x^2)/(2*Q))

variable {w x : ℝ}

theorem datum_bounds (w x : ℝ) : 0 < datum w x ∧ datum w x ≤ 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))⟩

theorem datum_meas (w : ℝ) : Measurable (datum w) := by unfold datum; fun_prop

theorem kernel_bounds (hw : 0 < w) (x : ℝ) {Q : ℝ} (h : w^2 ≤ Q) :
    0 ≤ kernel w x Q ∧ kernel w x Q ≤ 1 := by
  have hq := (sq_pos_of_pos hw).trans_le h
  unfold kernel
  exact ⟨by positivity,(mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans
      ((div_le_one (by positivity)).mpr (Real.le_sqrt_of_sq_le h))⟩

private theorem tilt (hw : 0 < w) (x : ℝ) {q : ℝ≥0} (hq : 0 < (q:ℝ)) (z : ℝ) :
    gaussianPDFReal 0 q z * datum w (x+z) =
    kernel w x (w^2+q) * gaussianPDFReal (-x*q/(w^2+q)) ((q:ℝ)*w^2/(w^2+q)).toNNReal z := by
  have he : -(z^2)/(2*(q:ℝ)) + -((x+z)^2)/(2*w^2) =
      -(x^2)/(2*(w^2+q)) + -((z - -x*q/(w^2+q))^2)/(2*(q*w^2/(w^2+q))) := by
    field_simp
    ring
  have ht : Real.sqrt (2*Real.pi*((q:ℝ)*w^2/(w^2+q))) =
      Real.sqrt (2*Real.pi*q)*w/Real.sqrt (w^2+q) := by
    rw [← mul_div_assoc,← mul_assoc,Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity),Real.sqrt_sq hw.le]
  simp only [gaussianPDFReal,sub_zero,datum,kernel,Real.coe_toNNReal ((q:ℝ)*w^2/(w^2+q)) (by positivity)]
  rw [mul_assoc,← Real.exp_add,he,Real.exp_add,ht]
  field_simp

theorem integral (hw : 0 < w) (x : ℝ) (q : ℝ≥0) :
    (∫ z : ℝ, datum w (x+z) ∂gaussianReal 0 q) = kernel w x (w^2+q) := by
  rcases eq_or_ne q 0 with rfl|hne
  · simp [kernel,Real.sqrt_sq hw.le,datum,hw.ne']
  have hq := NNReal.coe_pos.mpr (pos_of_ne_zero hne)
  have hv := (Real.toNNReal_pos.mpr (show 0 < (q:ℝ)*w^2/(w^2+q) by positivity)).ne'
  rw [integral_gaussianReal_eq_integral_smul hne]
  simp_rw [smul_eq_mul,tilt hw x hq,integral_const_mul,integral_gaussianPDFReal_eq_one _ hv,mul_one]

end Bump
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. The exact extension of a Gaussian boundary function -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip Bump
open Slicing.Body (law)
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {w x q r a y m z δ σ τ : ℝ}

def bump (y m w x R : ℝ) :=
  ∫ ω in {ω | b.endpoint y m ω = 0}, kernel w x (w^2+(b.duration y m ω:ℝ)*R) ∂P

theorem bump_int (hw : 0 < w) (hr : 0 ≤ r) (y m x : ℝ) :
    Integrable (fun ω => kernel w x (w^2+(b.duration y m ω:ℝ)*r)) P := by
  have ht := b.duration_meas y m
  have hm : Measurable (fun ω => kernel w x (w^2+(b.duration y m ω:ℝ)*r)) := by
    unfold kernel;fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all P fun ω => ?_)
  have hb := kernel_bounds hw x (le_add_of_nonneg_right
    (mul_nonneg (b.duration y m ω).coe_nonneg hr) : w^2 ≤ _)
  rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
  exact hb.2

theorem bump_bounds (hw : 0 < w) (hr : 0 ≤ r) (y m x : ℝ) :
    0 ≤ b.bump y m w x r ∧ b.bump y m w x r ≤ 1 := by
  have hb (ω : Ω) := kernel_bounds hw x (le_add_of_nonneg_right
    (mul_nonneg (b.duration y m ω).coe_nonneg hr) : w^2 ≤ _)
  refine ⟨integral_nonneg fun ω => (hb ω).1,?_⟩
  refine (integral_mono (b.bump_int hw hr y m x).integrableOn
    (integrable_const (1:ℝ)) (fun ω => (hb ω).2)).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_one]
  exact measureReal_le_one

variable {n t : ℕ} (V : Rows n t) (v : Fin n → ℝ)

theorem strip_bump (hw : 0 < w) (hy : 0 < y) (m x : ℝ) :
    b.strip V v (datum w) 0 y m x = b.bump y m w x (quad (cov V) v) := by
  let A := {ω | b.endpoint y m ω = 0}
  let Q := P.restrict A
  have hr := quad_nn (factor_psd V) v
  have hm : Measurable (fun z => datum w (x + v ⬝ᵥ b.displacement V y m z)) :=
    (datum_meas _).comp (measurable_const.add (b.displacement_dot_meas V v _ _))
  have hi : Integrable (fun z => datum w (x + v ⬝ᵥ b.displacement V y m z)) (Q.prod (law t)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_pos (datum_bounds _ _).1]
      exact (datum_bounds _ _).2)
  have hg : Measurable (fun t : ℝ => datum w (x+t)) := (datum_meas _).comp (by fun_prop)
  rw [strip,ite_eq_right hy.ne',sub_zero,sub_zero,rowLaw,
    integral_map (b.displacement_dot_meas V v _ _).aemeasurable
      hg.aestronglyMeasurable,
    integral_prod _ hi]
  refine integral_congr_ae (ae_of_all Q fun ω => ?_)
  let u := b.duration y m ω
  have hm' : Measurable (fun g => v ⬝ᵥ horizontal V u g) := by
    simp only [horizontal_dot,gaussian];fun_prop
  have he := Bump.integral hw x (u*(quad (cov V) v).toNNReal)
  rw [← horizontal_law V v,integral_map hm'.aemeasurable
      hg.aestronglyMeasurable,
    NNReal.coe_mul,Real.coe_toNNReal _ hr] at he
  exact he

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. The four bounds for an individual width used in both penalties -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {w x q r a y m z δ σ τ : ℝ}

structure Steps (x y R δ : ℝ) (U V : ℝ → ℝ) : Prop where
  bounds : ∀ {w}, 0 < w → 0 ≤ U w ∧ U w ≤ 1 ∧ 0 ≤ V w ∧ V w ≤ 1
  down : ∀ {w}, 0 < w → |x| ≤ w → V w - U w ≤ 0
  lower : ∀ {w}, 0 < w → |x| ≤ w → y*Real.sqrt R ≤ w → 1/100 ≤ U w
  far : ∀ {w}, 0 < w → 0 < |x| → V w - U w ≤ 48*w*y*δ/|x|^3
  center : ∀ {w}, 0 < w → 0 < |x| → V w - U w ≤ 48*w*y*Real.sqrt δ/x^2
  rate : ∀ {w}, 0 < w → 0 < R → V w - U w ≤ 2*w*y^2*δ/(y*Real.sqrt R)^3
  upper : ∀ {w}, 0 < w → 0 < R → V w ≤ 2*w/(y*Real.sqrt R)

  updated : ∀ {w}, 0 < w → 0 < R+δ → V w ≤ 2*w/(y*Real.sqrt (R+δ))

def phi (w : ℝ) (k : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range (k+1), ((2:ℝ)^i)⁻¹ * datum (2^i*w) x

end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11. One-sided estimates for heat extensions at a rate increase -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {w x q r a y m z δ σ τ : ℝ}

def slope (w x q : ℝ) :=
  kernel w x q * (x^2-q)/(2*q^2)

theorem slope_deriv (w x : ℝ) (hq : 0 < q) :
    HasDerivAt (kernel w x) (slope w x q) q := by
  have h := ((hasDerivAt_const q w).div (Real.hasDerivAt_sqrt hq.ne') (by positivity)).mul
    (((hasDerivAt_const q (-(x^2))).div ((hasDerivAt_id' q).const_mul 2)
      (by positivity)).exp)
  convert h using 1 <;> try rfl
  simp only [slope,kernel,Pi.div_apply]
  field_simp
  rw [Real.sq_sqrt hq.le]
  ring

private theorem slope0 (hw : 0 < w) (hq : 0 < q) (x : ℝ) :
    slope w x q ≤ w/(Real.sqrt q*q) := by
  have h₀ := Real.add_one_le_exp (x^2/(2*q))
  rw [slope,kernel,neg_div,Real.exp_neg]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₀ hq.le,
    show q*(x^2/(2*q)) = x^2/2 by field_simp,hq]

private theorem slope1 (hw : 0 < w) (hq : 0 < q) (hx : 0 < |x|) :
    slope w x q ≤ 24*w/|x|^3 := by
  rcases le_total (x^2) q with hx'|hx'
  · exact le_trans (show slope w x q ≤ 0 from div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ kernel w x q by unfold kernel;positivity)
        (sub_nonpos.mpr hx')) (by positivity)) (by positivity)
  have ha := Real.pow_div_factorial_le_exp (x^2/(2*q)) (by positivity) 3
  have hv : |x|^6 ≤ 48 * Real.exp (x^2/(2*q)) * q^3 := by
    rw [show |x|^6 = x^6 by rw [show (6:ℕ) = 2*3 by norm_num,pow_mul,sq_abs,pow_mul]]
    norm_num at ha
    field_simp at ha
    linarith only [ha]
  have hu : Real.sqrt q ≤ |x| := Real.sqrt_le_iff.mpr ⟨hx.le,by rwa [sq_abs]⟩
  have hh : |x|^5 * Real.sqrt q ≤ |x|^6 :=
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ |x|^5)).trans_eq (by ring)
  rw [slope,kernel,neg_div,Real.exp_neg]
  field_simp
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hq)
  have h₂ := hh.trans hv
  rw [← sq_abs x] at *
  nlinarith only [h₂,mul_nonneg (show 0 ≤ q*|x|^3 by positivity) (Real.sqrt_nonneg q),
    congrArg (fun z => z*48*Real.exp (|x|^2/(2*q))*q^2) (Real.sq_sqrt hq.le)]

theorem heat_slope (hw : 0 < w) (hq : 0 < q) (hr : q ≤ r) (hx : 0 < |x|) :
    kernel w x r - kernel w x q ≤ w/(Real.sqrt q*q)*(r-q) ∧
    kernel w x r - kernel w x q ≤ 24*w/|x|^3*(r-q) := by
  rcases hr.eq_or_lt with rfl|hr
  · simp
  have hf : ContinuousOn (kernel w x) (Set.Icc q r) := fun z hz =>
    (slope_deriv w x (hq.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (kernel w x) (slope w x) hr hf
    (fun z hz => slope_deriv w x (hq.trans hz.1))
  rw [eq_div_iff (sub_pos.mpr hr).ne'] at he
  have hz' := hq.trans hz.1
  rw [← he]
  refine ⟨mul_le_mul_of_nonneg_right ((slope0 hw hz' x).trans ?_) (sub_nonneg.mpr hr.le),
    mul_le_mul_of_nonneg_right (slope1 hw hz' hx) (sub_nonneg.mpr hr.le)⟩
  have hh := hz.1.le
  gcongr

theorem kernel_le (hw : 0 < w) (hq : 0 < q) (hx : 0 < |x|) :
    kernel w x q ≤ 2*w/|x| := by
  have h₀ := Real.add_one_le_exp (x^2/(2*q))
  rw [kernel,neg_div,Real.exp_neg]
  field_simp
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hq)
  have he : q*(x^2/(2*q)) = x^2/2 := by field_simp
  have ha := sq_nonneg (|x|-Real.sqrt q)
  rw [sub_sq,sq_abs,Real.sq_sqrt hq.le] at ha
  linarith only [ha,hq,he,sq_nonneg x,mul_le_mul_of_nonneg_left h₀ hq.le,
    congrArg (fun z => z*Real.exp (x^2/(2*q))) (Real.sq_sqrt hq.le)]

end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11. Single-width jump estimates before averaging the vertical lifetime -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {w x q r a y m z δ σ τ : ℝ}

theorem down (hw : 0 < w) (hq : 0 < q) (hr : q ≤ r) (hx : x^2 ≤ q) :
    kernel w x r - kernel w x q ≤ 0 := by
  rcases hr.eq_or_lt with rfl|hr
  · simp
  have hf : ContinuousOn (kernel w x) (Set.Icc q r) := fun z hz =>
    (slope_deriv w x (hq.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (kernel w x) (slope w x) hr hf
    (fun z hz => slope_deriv w x (hq.trans hz.1))
  rw [eq_div_iff (sub_pos.mpr hr).ne'] at he
  have hz' := hq.trans hz.1
  rw [← he]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ kernel w x z by unfold kernel;positivity)
      (sub_nonpos.mpr (hx.trans hz.1.le))) (by positivity)) (sub_nonneg.mpr hr.le)

theorem delta_x (hw : 0 < w) (ht : 0 ≤ τ) (hr : 0 ≤ r) (hd : 0 ≤ δ)
    (hx : 0 < |x|) :
    kernel w x (w^2+τ*(r+δ)) - kernel w x (w^2+τ*r) ≤
      24*w*δ/|x|^3 * τ := by
  have ha : w^2+τ*r ≤ w^2+τ*(r+δ) := by gcongr; exact le_add_of_nonneg_right hd
  exact (heat_slope hw (by positivity) ha hx).2.trans_eq (by ring)

theorem delta_cut (hw : 0 < w) (ht : 0 ≤ τ) (hr : 0 ≤ r) (hd : 0 < δ)
    (hx : 0 < |x|) :
    kernel w x (w^2+τ*(r+δ^2)) - kernel w x (w^2+τ*r) ≤
      24*w*δ^2/|x|^3 * min τ ((|x|/δ)^2) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min (delta_x hw ht hr (sq_nonneg _) hx) ?_
  have hc : 0 ≤ kernel w x (w^2+τ*r) := by unfold kernel; positivity
  refine (sub_le_self _ hc).trans ((kernel_le hw (by positivity) hx).trans ?_)
  field_simp
  norm_num

theorem delta_rate (hw : 0 < w) (ht : 0 ≤ τ) (hσ : 0 < σ) (hd : 0 ≤ δ) (x : ℝ) :
    kernel w x (w^2+τ*(σ^2+δ)) - kernel w x (w^2+τ*σ^2) ≤
      w*δ/σ^3 * (Real.sqrt τ)⁻¹ := by
  rcases ht.eq_or_lt with h|ht
  · simp [← h]
  have ha : w^2+τ*σ^2 ≤ w^2+τ*(σ^2+δ) := by gcongr; exact le_add_of_nonneg_right hd
  rcases le_or_gt (x^2) (w^2+τ*σ^2) with hx|hx
  · exact (down hw (by positivity) ha hx).trans (by positivity)
  have hz : 0 < |x| := abs_pos.mpr (sq_pos_iff.mp (lt_trans (by positivity) hx))
  have hQ : τ*σ^2 ≤ w^2+τ*σ^2 := le_add_of_nonneg_left (sq_nonneg _)
  refine (heat_slope hw (by positivity) ha hz).1.trans ?_
  rw [show w^2+τ*(σ^2+δ) - (w^2+τ*σ^2) = τ*δ by ring]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hw.le (by positivity) (mul_le_mul
      (Real.sqrt_le_sqrt hQ) hQ (by positivity) (by positivity)))
      (show 0 ≤ τ*δ by positivity)).trans_eq ?_
  rw [Real.sqrt_mul ht.le,Real.sqrt_sq hσ.le]
  field_simp

end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11. Uniform lower bound for the strip value at a comparable width -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip Bump
open Slicing.Body (law)
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {w x q r a y m z δ σ τ : ℝ}

theorem trunc_int (hy : 0 < y) (hm : y < m) (q : ℝ) :
    Integrable (fun ω => min (b.duration y m ω:ℝ) (q^2)) P := by
  have := b.duration_meas y m
  exact (b.duration_integrable y (hy.trans hm)).mono_nonneg (by fun_prop)
    (ae_of_all _ fun _ => le_min (NNReal.coe_nonneg _) (sq_nonneg _)) (ae_of_all _ fun _ => min_le_left _ _)

private theorem at_scale (hw : 0 < w) (hy : 0 < y) (ht : 0 ≤ τ) (hr : 0 ≤ r)
    (hx : |x| ≤ w) (hs : y*Real.sqrt r ≤ w) :
    (8*y)^2 ≤ 27*(8*y)^2*kernel w x (w^2+τ*r) + min τ ((8*y)^2) := by
  have hk := kernel_bounds hw x (le_add_of_nonneg_right (mul_nonneg ht hr) : w^2 ≤ _)
  rcases le_total ((8*y)^2) τ with hu|hu
  · rw [min_eq_right hu]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) hk.1)
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hx'
  have hs' := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow,Real.sq_sqrt hr] at hs'
  have hb : Real.sqrt (w^2+τ*r) ≤ 9*w := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right hu hr,hs',sq_nonneg w]⟩
  have he : 1/3 ≤ Real.exp (-(x^2)/(2*(w^2+τ*r))) := by
    have h : 1/3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg,one_div]
      exact inv_anti₀ (Real.exp_pos _) (by linarith only [Real.exp_one_lt_d9])
    refine h.trans (Real.exp_le_exp.mpr ?_)
    rw [le_div_iff₀ (by positivity)]
    linarith only [hx',sq_nonneg w,mul_nonneg ht hr]
  have hh : 1/9 ≤ w/Real.sqrt (w^2+τ*r) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hb])
  have hu₀ : 1/27 ≤ kernel w x (w^2+τ*r) :=
    (show (1:ℝ)/27 = 1/9*(1/3) by norm_num).le.trans (mul_le_mul hh he (by norm_num) (by positivity))
  rw [min_eq_left hu]
  linarith only [ht,mul_le_mul_of_nonneg_left hu₀ (sq_nonneg (8*y))]

theorem bump_lower (hw : 0 < w) (hy : 0 < y) (hu : y ≤ 1/2) (hm : 3/2 ≤ m)
    (hr : 0 ≤ r) (hx : |x| ≤ w) (hs : y*Real.sqrt r ≤ w) :
    1/100 ≤ b.bump y m w x r := by
  have hym : y < m := by linarith
  let A := {ω | b.endpoint y m ω = 0}
  let t (ω : Ω) := min (b.duration y m ω:ℝ) ((8*y)^2)
  have hi : Integrable t P := b.trunc_int hy hym _
  have hb : (∫ ω in A, t ω ∂P) ≤ 2*y*(8*y) :=
    (setIntegral_le_integral hi (ae_of_all _ fun _ => le_min (NNReal.coe_nonneg _) (sq_nonneg _))).trans
      (b.truncated_le hy hym (by positivity))
  have hk := ((b.bump_int hw hr y m x).integrableOn (s:=A)).const_mul (27*(8*y)^2)
  have ha := integral_mono (integrable_const ((8*y)^2)) (hk.add hi.integrableOn)
    (fun ω => at_scale hw hy (NNReal.coe_nonneg _) hr hx hs)
  rw [setIntegral_const,smul_eq_mul,integral_add' hk hi.integrableOn,integral_const_mul] at ha
  have hp : 2/3 ≤ P.real A := by
    rw [show P.real A = _ from b.lower_prob hy hym]
    rw [le_div_iff₀ (hy.trans hym)]
    linarith only [hu,hm]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hy)
  unfold bump
  unfold A t at *
  linarith only [hb,ha,mul_le_mul_of_nonneg_right hp (sq_nonneg (8*y)),sq_nonneg y]

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. Integrating the single-width change over the lifetime -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip Bump
open Slicing.Body (law)
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {w x q r a y m z δ σ τ : ℝ}

private theorem change (hw : 0 < w) (hr : 0 ≤ r) (hd : 0 ≤ δ)
    {g : Ω → ℝ} (hi : Integrable g P) (hn : ∀ ω, 0 ≤ g ω)
    (hh : ∀ ω, kernel w x (w^2+(b.duration y m ω:ℝ)*(r+δ)) -
      kernel w x (w^2+(b.duration y m ω:ℝ)*r) ≤ g ω) :
    b.bump y m w x (r+δ) - b.bump y m w x r ≤ ∫ ω, g ω ∂P := by
  have h₁ := b.bump_int hw (add_nonneg hr hd) y m x
  have h₂ := b.bump_int hw hr y m x
  rw [bump,bump,← integral_sub h₁.integrableOn h₂.integrableOn]
  exact (integral_mono (h₁.integrableOn.sub h₂.integrableOn) hi.integrableOn hh).trans
    (setIntegral_le_integral hi (ae_of_all _ hn))

theorem bump_down (hw : 0 < w) (hr : 0 ≤ r) (hd : 0 ≤ δ)
    (hx : |x| ≤ w) (y m : ℝ) :
    b.bump y m w x (r+δ) - b.bump y m w x r ≤ 0 := by
  refine (b.change hw hr hd (integrable_const (0:ℝ)) (fun _ => le_rfl) ?_).trans (by simp)
  intro ω
  have ht := (b.duration y m ω).coe_nonneg
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hx'
  exact down hw (by positivity) (by gcongr; exact le_add_of_nonneg_right hd)
    (hx'.trans (le_add_of_nonneg_right (by positivity)))

theorem bump_far_change (hw : 0 < w) (hr : 0 ≤ r) (hd : 0 ≤ δ)
    (hx : 0 < |x|) (hy : 0 < y) (hym : y < m) (hm : m ≤ 2) :
    b.bump y m w x (r+δ) - b.bump y m w x r ≤ 48*w*y*δ/|x|^3 := by
  have hp : 0 ≤ 24*w*δ/|x|^3 := by positivity
  refine (b.change hw hr hd ((b.duration_integrable y (hy.trans hym)).const_mul (24*w*δ/|x|^3))
    (fun ω => mul_nonneg hp (NNReal.coe_nonneg _))
    (fun ω => delta_x hw (NNReal.coe_nonneg _) hr hd hx)).trans ?_
  rw [integral_const_mul,b.duration_mean hy hym]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by linarith only [hy,hm] : m-y ≤ 2) hy.le) hp).trans_eq (by ring)

theorem bump_center_change (hw : 0 < w) (hr : 0 ≤ r) (hd : 0 ≤ δ)
    (hx : 0 < |x|) (hy : 0 < y) (hym : y < m) :
    b.bump y m w x (r+δ) - b.bump y m w x r ≤ 48*w*y*Real.sqrt δ/x^2 := by
  rcases hd.eq_or_lt with he|hd
  · simp [← he]
  let u := Real.sqrt δ
  have hu : 0 < u := by unfold u;positivity
  have he : δ = u^2 := (Real.sq_sqrt hd.le).symm
  have h₁ : 0 ≤ 24*w*u^2/|x|^3 := by positivity
  rw [he,Real.sqrt_sq hu.le]
  refine (b.change hw hr (sq_nonneg _)
    ((b.trunc_int hy hym (|x|/u)).const_mul (24*w*u^2/|x|^3))
    (fun ω => mul_nonneg h₁ (le_min (NNReal.coe_nonneg _) (sq_nonneg _)))
    (fun ω => delta_cut hw (NNReal.coe_nonneg _) hr hu hx)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (b.truncated_le hy hym
    (div_pos hx hu)) h₁).trans_eq ?_
  rw [← sq_abs x]
  field_simp
  <;> ring

theorem bump_rate_change (hw : 0 < w) (hr : 0 < r) (hd : 0 ≤ δ)
    (hy : 0 < y) (hym : y < m) (x : ℝ) :
    b.bump y m w x (r+δ) - b.bump y m w x r ≤ 2*w*y^2*δ/(y*Real.sqrt r)^3 := by
  let σ := Real.sqrt r
  have hσ := Real.sqrt_pos.mpr hr
  have h₁ := b.bump_int hw (add_nonneg hr.le hd) y m x
  have h₂ := b.bump_int hw hr.le y m x
  obtain ⟨hi,he⟩ := b.lower_inv_sqrt_sharp hy hym
  have hp : 0 ≤ w*δ/σ^3 := by unfold σ; positivity
  rw [bump,bump,← integral_sub h₁.integrableOn h₂.integrableOn]
  refine (integral_mono (h₁.integrableOn.sub h₂.integrableOn)
    (hi.const_mul (w*δ/σ^3)) (fun ω => ?_)).trans ?_
  · have hh := delta_rate hw (b.duration y m ω).coe_nonneg hσ hd x
    rw [Real.sq_sqrt hr.le] at hh
    exact hh
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left he hp).trans_eq (by unfold σ; field_simp)

theorem bump_scale (hw : 0 < w) (hr : 0 < r) (hd : 0 ≤ δ)
    (hy : 0 < y) (hym : y < m) (x : ℝ) :
    b.bump y m w x (r+δ) ≤ 2*w/(y*Real.sqrt r) := by
  have hi := b.bump_int hw (add_nonneg hr.le hd) y m x
  obtain ⟨hj,he⟩ := b.lower_inv_sqrt_sharp hy hym
  have hk := Real.sqrt_pos.mpr hr
  have hm : MeasurableSet {ω | b.endpoint y m ω = 0} := measurableSet_eq_fun
    (b.endpoint_meas _ _) measurable_const
  refine (integral_mono_ae hi.integrableOn (hj.const_mul (w/Real.sqrt r)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hm] with ω hω
    have ht := NNReal.coe_pos.mpr (pos_of_ne_zero (b.duration_ne_zero_of_lower hy hω))
    unfold kernel
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans ?_
    · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hh : (b.duration y m ω:ℝ)*r ≤ w^2 + (b.duration y m ω:ℝ)*(r+δ) :=
      le_add_of_nonneg_of_le (sq_nonneg _) (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hd) ht.le)
    refine (div_le_div_of_nonneg_left hw.le (by positivity) (Real.sqrt_le_sqrt hh)).trans_eq ?_
    rw [Real.sqrt_mul ht.le]
    ring
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ w/Real.sqrt r)).trans_eq (by ring)

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. All single-width estimates on one strip -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip Bump
open Slicing.Body (law)
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {w x q r a y m z δ σ τ : ℝ}

theorem bump_steps (hy : 0 < y) (hu : y ≤ 1/2) (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (x : ℝ) :
    Steps x y r δ (fun w => b.bump y m w x r) (fun w => b.bump y m w x (r+δ)) := by
  have hym : y < m := by linarith
  exact ⟨fun hw => ⟨(b.bump_bounds hw hr y m x).1,(b.bump_bounds hw hr y m x).2,
      b.bump_bounds hw (add_nonneg hr hd) y m x⟩,
    fun hw hx => b.bump_down hw hr hd hx _ _,
    fun hw hx hu' => b.bump_lower hw hy hu hm hr hx hu',
    fun hw hx => b.bump_far_change hw hr hd hx hy hym hm',
    fun hw hx => b.bump_center_change hw hr hd hx hy hym,
    fun hw hr' => b.bump_rate_change hw hr' hd hy hym _,
    fun hw hr' => b.bump_scale hw hr' hd hy hym _,
    fun hw hr' => by simpa only [add_zero] using b.bump_scale hw hr' le_rfl hy hym x⟩

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. Nonnegative finite combinations of Gaussian boundary data -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {w x q r a y m z δ σ τ : ℝ}

inductive Mix : ((ℝ → ℝ) → ℝ) → Prop
  | zero : Mix (fun _ => 0)
  | one {w : ℝ} (hw : 0 < w) : Mix (fun f => f w)
  | add {u v : (ℝ → ℝ) → ℝ} (hu : Mix u) (hv : Mix v) : Mix (fun f => u f + v f)
  | mul {u : (ℝ → ℝ) → ℝ} {c : ℝ} (hc : 0 ≤ c) (hu : Mix u) : Mix (fun f => c*u f)

theorem Mix.sum {ι : Type*} (I : Finset ι) {p : (ℝ → ℝ) → ι → ℝ}
    (hp : ∀ i ∈ I, Mix (fun f => p f i)) : Mix (fun f => ∑ i ∈ I, p f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact .zero
  | @insert i I h ih =>
    simp only [Finset.sum_insert h]
    exact (hp _ (Finset.mem_insert_self _ _)).add (ih (fun j hj => hp _ (Finset.mem_insert_of_mem hj)))

def datumMix (u : (ℝ → ℝ) → ℝ) (x : ℝ) := u (fun w => datum w x)

def Control (u : (ℝ → ℝ) → ℝ) (T ε A C : ℝ) : Prop :=
  ∀ {x y R δ : ℝ} {U V : ℝ → ℝ}, 0 < y → y ≤ 1/2 → 0 ≤ R → 0 ≤ δ →
    Steps x y R δ U V →
    u V ≤ (1+1/T)*u U + A*Real.log (1+y^2*δ/(x^2+y^2*R+ε)) + C*y*δ

end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11. Finite nonnegative mixtures retain the exact strip identity -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {w x q r a y m z δ σ τ : ℝ}

variable {u : (ℝ → ℝ) → ℝ}

theorem Mix.nn (h : Mix u) {f : ℝ → ℝ} (hf : ∀ w, 0 < w → 0 ≤ f w) : 0 ≤ u f := by
  induction h with
  | zero => exact le_rfl
  | one hw => exact hf _ hw
  | add _ _ h₁ h₂ => exact add_nonneg h₁ h₂
  | mul hc _ h₁ => exact mul_nonneg hc h₁

theorem Mix.le (h : Mix u) {f g : ℝ → ℝ} (hf : ∀ w, 0 < w → f w ≤ g w) : u f ≤ u g := by
  induction h with
  | zero => exact le_rfl
  | one hw => exact hf _ hw
  | add _ _ h₁ h₂ => exact add_le_add h₁ h₂
  | mul hc _ h₁ => exact mul_le_mul_of_nonneg_left h₁ hc

theorem Mix.meas {α : Type} [MeasurableSpace α] (h : Mix u) {f : α → ℝ → ℝ}
    (hf : ∀ w, 0 < w → Measurable (fun ω => f ω w)) : Measurable (fun ω => u (f ω)) := by
  induction h with
  | zero => exact measurable_const
  | one hw => exact hf _ hw
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul hc _ h₁ => exact measurable_const.mul h₁

theorem Mix.datum_meas (h : Mix u) : Measurable (datumMix u) :=
  h.meas (f:=fun x w => datum w x) fun w _ => Bump.datum_meas w

theorem Mix.datum_le (h : Mix u) (x : ℝ) : |datumMix u x| ≤ u (fun _ => 1) := by
  rw [datumMix,abs_of_nonneg (h.nn fun w _ => (datum_bounds w x).1.le)]
  exact h.le fun w _ => (datum_bounds w x).2

theorem Mix.integral {α : Type} [MeasurableSpace α] (h : Mix u) {f : α → ℝ → ℝ}
    {μ : Measure α} (hf : ∀ w, 0 < w → Integrable (fun ω => f ω w) μ) :
    Integrable (fun ω => u (f ω)) μ ∧ (∫ ω, u (f ω) ∂μ) = u (fun w => ∫ ω, f ω w ∂μ) := by
  induction h with
  | zero => exact ⟨integrable_zero _ _ _,integral_zero _ _⟩
  | one hw => exact ⟨hf _ hw,rfl⟩
  | add _ _ h₁ h₂ =>
    exact ⟨h₁.1.add h₂.1, (integral_add h₁.1 h₂.1).trans (congrArg₂ (· + ·) h₁.2 h₂.2)⟩
  | mul hc _ h₁ =>
    exact ⟨h₁.1.const_mul _, by rw [integral_const_mul,h₁.2]⟩

end Slicing.Paper.Motion.Bump

namespace Slicing.Paper.Motion.Driver
open MeasureTheory Matrix Slicing.Frame Clip Bump
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {u : (ℝ → ℝ) → ℝ} {n r : ℕ}
    (V : Rows n r) (v : Fin n → ℝ) {y : ℝ}

theorem strip_mix (hu : Mix u) (hy : 0 < y) (m x : ℝ) :
    b.strip V v (datumMix u) 0 y m x =
    u (fun w => b.bump y m w x (quad (cov V) v)) := by
  let Q := b.rowLaw V v (y-0) (m-0)
  let f (t w : ℝ) := datum w (x+t)
  have hi (w : ℝ) (_ : 0 < w) : Integrable (fun t => f t w) Q := by
    have hm : Measurable (fun t => f t w) := (datum_meas w).comp (by fun_prop)
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_of_pos (datum_bounds _ _).1]; exact (datum_bounds _ _).2)
  have he (w) (hw : 0 < w) : (∫ t, f t w ∂Q) = b.bump y m w x (quad (cov V) v) := by
    rw [← b.strip_bump V v hw hy,strip,ite_eq_right hy.ne']
  rw [strip,ite_eq_right hy.ne']
  exact (hu.integral hi).2.trans (le_antisymm (hu.le fun w hw => (he w hw).le)
    (hu.le fun w hw => (he w hw).ge))

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. Normalized row tests on the adaptive experiment -/
noncomputable section
namespace Slicing.Paper.Motion.Run
open Finset Matrix MeasureTheory Slicing.Frame Clip Bump
open Slicing.Body (law)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {l h m y : ℝ} {j : Fin k} {u : (ℝ → ℝ) → ℝ}
  {c : Fin k → ℝ} {A C T : ℝ}
  (q : Run d U D F m y) (b : Driver P)

def scaledScore (d : LogData n k) (c : Fin k → ℝ) (j : Fin k) (Z : Fin n → ℝ) :=
  (d.ell j + d.v j ⬝ᵥ Z)/Real.sqrt (c j)

theorem scaledScore_eq (d : LogData n k) (c : Fin k → ℝ) (j : Fin k) (Z : Fin n → ℝ) :
    scaledScore d c j Z = d.ell j/Real.sqrt (c j) + scaledRow d c j ⬝ᵥ Z := by
  simp only [scaledScore,scaledRow,smul_dotProduct,smul_eq_mul]
  ring

def payout (u : (ℝ → ℝ) → ℝ) (c : Fin k → ℝ) (j : Fin k) (ω : q.α) :=
  if q.a.y ω = y then
    b.strip (combine U (q.a.V ω)) (scaledRow d c j) (datumMix u) 0 y m
      (scaledScore d c j (q.a.X ω)) else 0

def expected (u : (ℝ → ℝ) → ℝ) (c : Fin k → ℝ) (j : Fin k) :=
  ∫ ω, q.payout b u c j ω ∂q.μ

theorem payout_meas (hu : Mix u) (hy : 0 ≤ y) (c : Fin k → ℝ) (j : Fin k) :
    Measurable (q.payout b u c j) := by
  have hV := meas_combine (measurable_const (a:=U)) q.mV
  have hX : Measurable (fun ω => scaledScore d c j (q.a.X ω)) := by
    have := q.mX
    unfold scaledScore dotProduct
    fun_prop
  refine Measurable.ite (measurableSet_eq_fun q.my measurable_const) ?_ measurable_const
  rcases hy.eq_or_lt with rfl|hy
  · simp only [Driver.strip_lower]
    exact hu.datum_meas.comp hX
  simp_rw [b.strip_mix _ _ hu hy]
  refine hu.meas (f:=fun ω w => b.bump y m w (scaledScore d c j (q.a.X ω))
    (quad (cov (combine U (q.a.V ω))) (scaledRow d c j))) (fun w _ => ?_)
  let g (z : q.α × Ω) := kernel w (scaledScore d c j (q.a.X z.1))
    (w^2+(b.duration y m z.2:ℝ)*quad (cov (combine U (q.a.V z.1))) (scaledRow d c j))
  have hg : Measurable g := by
    have ht := b.duration_meas y m
    have hv := meas_quad (scaledRow d c j) (meas_cov hV)
    have hQ := measurable_const (a := w^2) |>.add
      ((NNReal.continuous_coe.measurable.comp (ht.comp (measurable_snd (α := q.α)))).mul
        (hv.comp measurable_fst))
    exact (measurable_const.div hQ.sqrt).mul
      (((((hX.comp measurable_fst).pow_const 2).neg).div (measurable_const.mul hQ)).exp)
  exact (hg.stronglyMeasurable.integral_prod_right'
    (ν:=P.restrict {ω | b.endpoint y m ω = 0})).measurable

theorem payout_int (hu : Mix u) (hy : 0 ≤ y) (c : Fin k → ℝ) (j : Fin k) :
    Integrable (q.payout b u c j) q.μ := by
  refine Integrable.of_bound (q.payout_meas b hu hy c j).aestronglyMeasurable
    (u (fun _ => 1)) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,payout];split
  · rcases hy.eq_or_lt with rfl|hy
    · rw [Driver.strip_lower]
      exact hu.datum_le _
    rw [b.strip_mix _ _ hu hy]
    have hr := quad_nn (factor_psd (combine U (q.a.V ω))) (scaledRow d c j)
    rw [abs_of_nonneg (hu.nn (fun w hw => (b.bump_bounds hw hr y m _).1))]
    exact hu.le fun w hw => (b.bump_bounds hw hr y m _).2
  rw [abs_zero]
  exact hu.nn fun _ _ => zero_le_one

theorem expected_advance (hu : Mix u) (hh : 0 ≤ h) (hhy : h < y) (hym : y < m)
    (c : Fin k → ℝ) (j : Fin k) :
    (q.advance b hh hhy hym).expected b u c j = q.expected b u c j := by
  have hi := (q.advance b hh hhy hym).payout_int b hu hh c j
  let f : q.α × Ω × (Fin (t+q.r) → ℝ) → ℝ := (q.advance b hh hhy hym).payout b u c j
  change (∫ z, f z ∂q.μ.prod (P.prod (law (t+q.r)))) = _
  rw [integral_prod f hi]
  apply integral_congr_ae
  filter_upwards [q.boundary] with ω hω
  have he := b.strip_next (combine U (q.a.V ω)) (scaledRow d c j)
    hu.datum_meas hu.datum_le hh hhy hym hω (d.ell j/Real.sqrt (c j)) (q.a.X ω)
  simp only [f,payout,advance,History.across,scaledScore_eq]
  exact he

end Slicing.Paper.Motion.Run
end
end

@[expose] public section

/-! # §5.1. The final radial power and its deterministic exponential majorant -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Motion

def varianceCap (t : ℝ) : ℝ := (1/(10^6*t))^2

private theorem exp_compress {x : ℝ} (_hx : 0 ≤ x) :
    Real.exp x ≤ 1+Real.exp (128*x)/128 := by
  have he := one_add_mul_le_pow (show -2 ≤ Real.exp x - 1 by linarith only [Real.exp_pos x]) 128
  rw [show 1+(Real.exp x-1) = Real.exp x by ring,← Real.exp_nat_mul] at he
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he]

private theorem exp_to_cosh (x : ℝ) : Real.exp |x| ≤ 2*Real.cosh x := by
  rw [← Real.cosh_abs x,Real.cosh_eq]
  linarith only [Real.exp_pos (-|x|)]

private theorem clipped_le (x : ℝ) : Tracks.limit (1/32) x ≤ |x| := by
  rw [Tracks.limit]
  exact max_le ((by norm_num : -((1:ℝ)/32) ≤ 0).trans (abs_nonneg _))
    ((min_le_right _ _).trans (le_abs_self _))

theorem exp_upper {t l : ℝ} (ht : 100 ≤ t) (hl : 100 ≤ l) (htl : t ≤ l)
    (x y : ℝ) :
    Real.exp (320*t*(max (Tracks.limit (1/32) x + Tracks.limit (1/32) y) 0 + 2/l^10)) ≤
      1 + (Real.cosh (x/(4*Real.sqrt (varianceCap t))) +
           Real.cosh (y/(4*Real.sqrt (varianceCap t))) + 2)/64 := by
  have htp : 0 < t := by linarith
  have hlp : 0 < l := by linarith
  have hll : l^4 ≤ l^10 := pow_le_pow_right₀ (by linarith) (by decide)
  have hh : 245760 ≤ l^3 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hl 3]
  have hsmall : 245760*t*(1/l^10) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact (mul_le_mul hh htl htp.le (by positivity)).trans ((show l^3*l = l^4 by ring).trans_le hll)
  let X := x/(4*Real.sqrt (varianceCap t))
  let Y := y/(4*Real.sqrt (varianceCap t))
  have hx (x : ℝ) : |x/(4*Real.sqrt (varianceCap t))| = 250000*t*|x| := by
    rw [varianceCap,Real.sqrt_sq (by positivity),abs_div,abs_of_pos (by positivity : 0 < 4*(1/(10^6*t)))]
    field_simp
    ring
  have hu : max (Tracks.limit (1/32) x + Tracks.limit (1/32) y) 0 ≤ |x|+|y| :=
    max_le (add_le_add (clipped_le _) (clipped_le _)) (by positivity)
  let H := max (Tracks.limit (1/32) x + Tracks.limit (1/32) y) 0 + 2/l^10
  have ha : 0 ≤ H := add_nonneg (le_max_right _ _) (by positivity)
  have hb : 128*(320*t*H) ≤ max |X| (max |Y| 1) := by
    change _ ≤ max |x/(4*Real.sqrt (varianceCap t))| (max |y/(4*Real.sqrt (varianceCap t))| 1)
    rw [hx,hx]
    let M := max (250000*t*|x|) (max (250000*t*|y|) 1)
    have h₁ : 250000*t*|x| ≤ M := le_max_left _ _
    have h₂ : 250000*t*|y| ≤ M := le_max_of_le_right (le_max_left _ _)
    have h₃ : 1 ≤ M := le_max_of_le_right (le_max_right _ _)
    change 128*(320*t*H) ≤ M
    unfold H
    rw [div_eq_mul_inv 2]
    rw [div_eq_mul_inv 1] at hsmall
    linarith only [h₁,h₂,h₃,hsmall,mul_le_mul_of_nonneg_left hu htp.le,
      mul_nonneg htp.le (abs_nonneg x),mul_nonneg htp.le (abs_nonneg y)]
  have hx' := Real.one_le_cosh X
  have hy' := Real.one_le_cosh Y
  have he : Real.exp (128*(320*t*H)) ≤ 2*(Real.cosh X+Real.cosh Y+2) := by
    refine (Real.exp_le_exp.mpr hb).trans ?_
    rcases le_total |X| (max |Y| 1) with h|h
    · rw [max_eq_right h]
      rcases le_total |Y| 1 with h|h
      · rw [max_eq_right h]
        linarith only [Real.exp_one_lt_d9,hx',hy']
      rw [max_eq_left h]
      linarith only [exp_to_cosh Y,hx']
    rw [max_eq_left h]
    linarith only [exp_to_cosh X,hy']
  exact (exp_compress (by positivity : 0 ≤ 320*t*H)).trans
    ((add_le_add_right (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 128)) 1).trans_eq
      (by unfold X Y; ring))


theorem major_power {l t b c h : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (he : t = Real.log l)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) (hu : c ≤ b+h) :
    (8*c)^(20*t) ≤ ((8*b)^(20*t)+1/l^6)*Real.exp (320*t*h) := by
  have hsmall : (1/2:ℝ)^(20*t) ≤ 1/l^6 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<1/2),one_div (2:ℝ),
      Real.log_inv,← Real.exp_log (by positivity : 0 < 1/l^6),
      Real.log_div (by norm_num) (by positivity),Real.log_one,Real.log_pow,← he,Real.exp_le_exp]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le ht,ht]
  have h₀ : 0 ≤ max (8*b) (1/2) := le_max_of_le_left (by positivity)
  have h₁ : 8*c ≤ max (8*b) (1/2)*(1+16*h) := by
    have h₂ := mul_le_mul_of_nonneg_right (le_max_right (8*b) (1/2)) hh
    linarith only [hu,le_max_left (8*b) (1/2),h₂]
  have h₂ : max (8*b) (1/2)^(20*t) ≤ (8*b)^(20*t)+1/l^6 := by
    rcases le_total (8*b) (1/2) with h|h
    · rw [max_eq_right h]
      exact hsmall.trans (le_add_of_nonneg_left (by positivity))
    rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  have h₃ : (1+16*h)^(20*t) ≤ Real.exp (320*t*h) := by
    refine (Real.rpow_le_rpow (by positivity : 0 ≤ 1+16*h)
      ((add_comm _ _).le.trans (Real.add_one_le_exp _)) (by positivity : 0 ≤ 20*t)).trans_eq ?_
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    ring
  refine (Real.rpow_le_rpow (by positivity : 0 ≤ 8*c) h₁ (by positivity : 0 ≤ 20*t)).trans ?_
  rw [Real.mul_rpow h₀ (by positivity)]
  exact mul_le_mul h₂ h₃ (by positivity) (by positivity)

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. The lower-exit radial penalty in the final range -/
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

private theorem lower_integral {A B : α → ℝ} {H : ℝ} {E : Set α}
    (hi : Integrable A μ) (hj : Integrable B μ) (hn : 0 ≤ H)
    (hb : ∀ ω, 0 ≤ B ω) (hx : ∀ ω, A ω ≤ H*(1+B ω))
    (he : μ.real E ≤ 1/2) (hm : (∫ ω, B ω ∂μ) ≤ 1/4) :
    (∫ ω in E, A ω ∂μ) ≤ 3/4*H := by
  have hj' : Integrable B (μ.restrict E) := hj.integrableOn
  have ha : Integrable (fun ω => H*(1+B ω)) (μ.restrict E) :=
    ((integrable_const _).add hj').const_mul _
  refine (integral_mono (μ:=μ.restrict E) hi.integrableOn ha hx).trans ?_
  rw [integral_const_mul,integral_add (integrable_const _) hj',setIntegral_const,smul_eq_mul,mul_one]
  have hh : (∫ ω in E, B ω ∂μ) ≤ 1/4 :=
    (setIntegral_le_integral hj (ae_of_all _ hb)).trans hm
  rw [mul_comm (3/4:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [he,hh]) hn

def expTerm (z : Fin t → ℝ) :=
  (Real.cosh (gaussian b.a z/(4*Real.sqrt (varianceCap s.d.T))) +
   Real.cosh (gaussian b.e z/(4*Real.sqrt (varianceCap s.d.T))) + 2)/64

theorem expTerm_mean (i : Fin n)
    (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (hθ : x.θ ≤ varianceCap s.d.T) (hβ : b.β ≤ varianceCap s.d.T) :
    Integrable (fun ω => b.expTerm (ξ ω)) μ ∧
      (∫ ω, b.expTerm (ξ ω) ∂μ) ≤ 1/4 := by
  have hp := s.T_pos
  have hq : 0 < varianceCap s.d.T := by unfold varianceCap; positivity
  obtain ⟨ha,ha'⟩ := scalar_cosh i ht hq (b.sa.trans_le hθ)
  obtain ⟨he,he'⟩ := scalar_cosh i ht hq (b.se.trans_le hβ)
  refine ⟨((ha.add he).add (integrable_const _)).div_const _,?_⟩
  unfold expTerm
  have hi : Integrable (fun ω => Real.cosh (gaussian b.a (ξ ω)/(4*Real.sqrt (varianceCap s.d.T))) +
      Real.cosh (gaussian b.e (ξ ω)/(4*Real.sqrt (varianceCap s.d.T)))) μ := ha.add he
  rw [integral_div,integral_add hi (integrable_const _),
    integral_add ha he,integral_const,probReal_univ,one_smul]
  linarith only [ha',he']

theorem final_pointwise (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j)
    (hY : ∀ i, |x.Y i| ≤ s.d.r/s.d.L^10) (hL : 100 ≤ s.d.L)
    (hr : 0 < s.d.r) (hfinal : s.data.finalRange = true) (ω : α) :
    s.data.P (b.atPoint μ a ξ ω) ≤
      (s.data.P w.Dstar + s.q.B*(1/s.d.L^6))*(1+b.expTerm (ξ ω)) := by
  have he : s.d.T = Real.log s.d.L := by rw [s.hT,s.hL]; rfl
  have htp := s.T_pos
  have hl := zero_lt_one.trans_le s.d.L_ge
  have htl : s.d.T ≤ s.d.L :=
    he.trans_le ((Real.log_le_sub_one_of_pos hl).trans (sub_le_self _ zero_le_one))
  have hpow := major_power hl htp.le he (le_max_right _ _) (le_max_right _ _)
    (add_nonneg (le_max_right _ _) (by positivity)) (b.cut_sum (ξ:=ξ) ht hY hL hr ω)
  have he' := exp_upper (show 100 ≤ s.d.T from x.ht) hL htl
    (gaussian b.a (ξ ω)) (gaussian b.e (ξ ω))
  rw [MoveData.P,MoveData.P,ite_eq_left hfinal,ite_eq_left hfinal]
  change s.q.B * (8 * max (‖b.atPoint μ a ξ ω‖/s.d.r-3/4) 0)^(20*s.d.T) ≤
    (s.q.B * (8 * max (‖w.Dstar‖/s.d.r-3/4) 0)^(20*s.d.T) + s.q.B*(1/s.d.L^6))*
    (1+b.expTerm (ξ ω))
  rw [← mul_add,mul_assoc]
  refine mul_le_mul_of_nonneg_left (hpow.trans ?_) s.q.bn
  exact mul_le_mul_of_nonneg_left he' (by positivity)

theorem final_mean (i : Fin n)
    (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (h22 : w.Eq22) (hY : ∀ i, |x.Y i| ≤ s.d.r/s.d.L^10) (hL : 100 ≤ s.d.L)
    (hr : 0 < s.d.r) (hfinal : s.data.finalRange = true)
    (hθ : x.θ ≤ varianceCap s.d.T) (hβ : b.β ≤ varianceCap s.d.T) :
    (∫ ω in {ω | a.y ω = 0}, s.data.P (b.atPoint μ a ξ ω) ∂μ) ≤
      3/4*(s.data.P w.Dstar + s.q.B*(1/s.d.L^6)) := by
  have hi := radial_integrable (μ:=μ) (b.atPoint_meas ht.trip ht.meas)
    (b.box ht.trip h22 hY hL)
  obtain ⟨hj,hm⟩ := b.expTerm_mean i ht hθ hβ
  have hl := zero_lt_one.trans_le s.d.L_ge
  have hb := s.q.bn
  have hp := radial_nonneg s w.Dstar
  refine lower_integral hi hj (by positivity) ?_
    (b.final_pointwise ht.trip hY hL hr hfinal) (lower_mass ht.trip) hm
  intro ω
  unfold expTerm
  exact div_nonneg (by
    linarith only [Real.one_le_cosh (gaussian b.a (ξ ω)/(4*Real.sqrt (varianceCap s.d.T))),
      Real.one_le_cosh (gaussian b.e (ξ ω)/(4*Real.sqrt (varianceCap s.d.T)))]) (by norm_num)

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1 (27). Radial term for the clipped history on the lower exit -/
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

theorem scalar_variances (sc : p.Scale K L') (hθ : x.θ = p.θ) (hc : x.c = p.c) :
    x.θ ≤ varianceCap s.d.T ∧ b.β ≤ varianceCap s.d.T := by
  have ht := s.T_pos
  have hr := p.hR
  have hk := sc.logK_nn
  have ha : 10^8 * Real.sqrt p.cR ≤ 1 := le_trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
      (by linarith only [hk])) (Real.sqrt_nonneg p.cR)) sc.small
  have he : p.cR ≤ (1/(10^6:ℝ))^2 := by
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg p.cR)
      (show Real.sqrt p.cR ≤ 1/(10^6:ℝ) by linarith only [ha]) 2
    rwa [Real.sq_sqrt hr.le] at hs
  have hm : p.cR / s.d.T^2 ≤ varianceCap s.d.T := by
    unfold varianceCap
    exact (div_le_div_of_nonneg_right he (sq_nonneg s.d.T)).trans_eq (by ring)
  constructor
  · rw [hθ,Params.θ]
    change p.α*s.d.a/(s.d.T*p.drad)^2 ≤ _
    have hlu : s.d.a ≤ 1 := p.ha'.trans (by norm_num)
    exact (div_le_div₀ hr.le ((mul_le_of_le_one_right p.hα.le hlu).trans
      (by linarith only [hr,p.hα'])) (sq_pos_of_pos ht)
        (pow_le_pow_left₀ ht.le (le_mul_of_one_le_right ht.le p.hd) 2)).trans hm
  · refine b.hb.2.trans ?_
    rw [Input.limit,hc]
    split
    · exact (div_le_div_of_nonneg_right (by linarith only [p.hc',hr] : p.c ≤ p.cR)
        (sq_nonneg _)).trans hm
    unfold varianceCap
    positivity

theorem radial (i : Fin n)
    (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (h22 : w.Eq22) (hY : ∀ i, |x.Y i| ≤ s.d.r/s.d.L^10) (hL : 100 ≤ s.d.L)
    (sc : p.Scale K L') (hθ : x.θ = p.θ) (hc : x.c = p.c) :
    (∫ ω in {ω | a.y ω = 0}, s.data.P (b.atPoint μ a ξ ω) ∂μ) ≤
      s.data.P w.Dstar - w.Pstar/4 + 4096*s.q.B*(x.θ + 1/s.d.L^6) := by
  have hr : 0 < s.d.r := by
    change 0 < s.data.d.r
    rw [p.hr]
    have := p.hΛ
    have := p.drad_pos
    have := s.data.d.p_pos
    positivity
  have hb := s.q.bn
  have hn : 0 ≤ x.θ := x.hθ
  have hs := mul_nonneg hb hn
  have he := mul_nonneg hb (div_nonneg zero_le_one (pow_nonneg (zero_le_one.trans s.d.L_ge) 6))
  rw [Move.Pstar]
  cases hf : s.data.finalRange
  · simp only [Bool.false_eq_true,ite_false]
    have hu := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
      (pow_pos (zero_lt_one.trans_le s.d.L_ge) 6)
      (pow_le_pow_right₀ s.d.L_ge (by decide : (6:ℕ) ≤ 10))) hb
    linarith only [b.before_mean i ht h22 hY hL hr hf,hu,hs,he]
  rw [ite_eq_left rfl]
  obtain ⟨h₁,h₂⟩ := b.scalar_variances sc hθ hc
  linarith only [b.final_mean i ht h22 hY hL hr hf h₁ h₂,hs,he]

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. Integrating the two distinct exit events -/
noncomputable section
namespace Slicing.Paper.Height.Input
open scoped Classical
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}
    {p : Params s.data} {K : ℝ}

private theorem integrate_exits {f g P V H : α → ℝ} {A B : Set α} {d : ℝ}
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hf : Integrable f μ) (hg : Integrable g μ) (hp : Integrable P μ)
    (hv : Integrable V μ) (hh : Integrable H μ)
    (he : ∀ᵐ ω ∂μ, f ω ≤ g ω + A.indicator (fun z => P z + V z) ω +
      B.indicator (fun z => d - H z) ω) :
    (∫ ω, f ω ∂μ) ≤ (∫ ω, g ω ∂μ) + ((∫ ω in A, P ω ∂μ) + (∫ ω in A, V ω ∂μ)) +
      (μ.real B*d - (∫ ω in B, H ω ∂μ)) := by
  have hi : Integrable (A.indicator (fun z => P z + V z)) μ := (hp.add hv).indicator ha
  have hj : Integrable (B.indicator (fun z => d - H z)) μ :=
    ((integrable_const _).sub hh).indicator hb
  refine (integral_mono_ae hf ((hg.add hi).add hj) he).trans_eq ?_
  rw [integral_add' (hg.add hi) hj,integral_add' hg hi,integral_indicator ha,
    integral_indicator hb,integral_add hp.integrableOn hv.integrableOn,
    integral_sub (integrable_const _) hh.integrableOn,setIntegral_const,smul_eq_mul]

variable {Z : α → Fin n → ℝ}

def lowerScores (s : MaxInput N n k ι) (a : History α n r) (μ : Measure α)
    (Z : α → Fin n → ℝ) :=
  ∫ ω in {z | a.y z = 0}, s.Phi (s.x+Z ω) + s.Pi (s.x+Z ω) ∂μ

def upperGap (x : Input w) (a : History α n r) (U : Rows n t) (μ : Measure α)
    (Z : α → Fin n → ℝ) :=
  ∫ ω in {z | a.y z = x.height}, s.d.gap (Z ω) (atExit a U ω) ∂μ

set_option maxHeartbeats 1600000 in
theorem integrate27 {γ : ℝ} (h : x.Optimal S) (c : LateClip x p K j)
    (hU : cov U = S) (ht : Trip s.d U x.origin w.F₀ x.height μ a 0 j)
    (h23 : w.Eq23 γ s.d.gap) (hm : Measurable Z) (hz : ∀ ω, ‖Z ω‖ ≤ s.d.r)
    (hc : ∀ i, (∫ ω, Z ω i - x.origin i ∂μ) = 0)
    (hw : (∫ ω, sqNorm (Z ω-x.origin) ∂μ) ≤
      3/2*(x.height-1)*S.trace + 40/s.d.p*(∫ ω, a.N ω ∂μ))
    (hr : (∫ ω in {ω | a.y ω = 0}, s.data.P (Z ω) ∂μ) ≤
      s.data.P w.Dstar - w.Pstar/4 + 4096*s.q.B*(x.θ + 1/s.d.L^6))
    (hf : Integrable (fun ω => s.d.Fx (Z ω) (atExit a U ω)) μ)
    (hclip : s.d.Fx x.origin S + (∫ ω, a.G ω ∂μ) ≤
      (∫ ω, s.d.Fx (Z ω) (atExit a U ω) ∂μ) +
        (s.B' (x.D+x.Y) S + (∫ ω, a.N ω ∂μ))/s.d.L^9) :
    x.ExitEstimate (x.exitZ S γ (∫ ω, a.N ω ∂μ) (∫ ω, a.G ω ∂μ)
      (lowerScores s a μ Z) (x.upperGap a U μ Z) - ∑ i, f₀ (x.quotient S i)) := by
  obtain ⟨C,hrows,hC⟩ := c.rows
  obtain ⟨hg,hi,he⟩ := exit_common ht hU hm hz hc hf
  have hup := (h.eq26 hrows c.card c.eq22 c.a hC c.sc.scale_ge c.gamma hU c.steps ht).1
  have ha : MeasurableSet {ω | a.y ω = 0} :=
    measurableSet_eq_fun ht.base_y_meas measurable_const
  have hb : MeasurableSet {ω | a.y ω = x.height} :=
    measurableSet_eq_fun ht.base_y_meas measurable_const
  have ht' := integrate_exits (d:=γ-s.d.a*w.E/40) ha hb hf hi
    (radial_integrable hm hz) (scores_integrable hm hz) hg (both_exits h c hU ht h23 hz)
  rw [he,hup,show 1/x.height*(γ-s.d.a*w.E/40) =
      γ/x.height - s.d.a*w.E/(40*x.height) by ring] at ht'
  apply h.subtract_exit c.sc.scale_ge (integral_nonneg ht.count_nonneg) hw
  unfold lowerScores upperGap
  unfold origin at hclip
  unfold sqNorm at ht' ⊢
  linarith only [hclip,ht',hr]

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1 (27). Phase two on the adaptive experiment of §11 -/
noncomputable section
namespace Slicing.Paper.Height.Input
open scoped Classical
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}
    {p : Params s.data} {K : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℝ} {d : Driver P}

namespace Blocks
variable (b : x.Blocks S U) (q : Run s.d U x.origin w.F₀ x.height 0)

def output (ξ : q.α → Fin t → ℝ) :=
  b.atPoint q.μ q.a ξ

def loss27 (γ : ℝ) (ξ : q.α → Fin t → ℝ) :=
  x.exitZ S γ (∫ ω, q.a.N ω ∂q.μ) q.gain
    (lowerScores s q.a q.μ (b.output q ξ)) (x.upperGap q.a U q.μ (b.output q ξ)) -
    ∑ i, f₀ (x.quotient S i)

set_option maxHeartbeats 1500000 in
theorem eq27 (h : x.Optimal S) (c : LateClip x p K q.j) (h23 : w.Eq23 γ s.d.gap)
    (hf : q.Final d) {ξ : q.α → Fin t → ℝ} {J : q.α → q.α}
    (ht : Tracks s.d U x.origin w.F₀ x.height q.μ q.a 0 q.j ξ J) :
    x.ExitEstimate (b.loss27 q γ ξ) := by
  obtain ⟨i₀⟩ := c.nz
  have hm := b.atPoint_meas ht.trip ht.meas
  have hz := b.box (ξ:=ξ) ht.trip c.eq22 c.Y c.sc.scale_ge
  have hw := b.energy h ht c.sc c.theta c.c
  have hr := b.radial i₀ ht c.eq22 c.Y c.sc.scale_ge c.sc c.theta c.c
  refine integrate27 h c b.whole ht.trip h23 hm hz (b.center ht) hw hr ?_ ?_
  · obtain ⟨y,q₀,hy,h₀,hym,rfl⟩ := hf
    exact (b.terminal h c q₀.trip d hy hym ξ J ht).1
  · obtain ⟨y,q₀,hy,h₀,hym,rfl⟩ := hf
    exact (b.terminal h c q₀.trip d hy hym ξ J ht).2

theorem eq27_exists (h : x.Optimal S) (c : LateClip x p K q.j)
    (h23 : w.Eq23 γ s.d.gap) (hf : q.Final d) :
    ∃ ξ J, Tracks s.d U x.origin w.F₀ x.height q.μ q.a 0 q.j ξ J ∧
      x.ExitEstimate (b.loss27 q γ ξ) := by
  obtain ⟨ξ,J,ht⟩ := q.trip.tracks
  exact ⟨ξ,J,ht,b.eq27 q h c h23 hf ht⟩

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §11 (67). The normalized second moment on any selected rows -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open scoped Classical
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r}
    {p : Params s.data} {K : ℝ}

variable (b : x.Blocks S U) (q : Run s.d U x.origin w.F₀ x.height 0)
    {C : ℝ} {ξ : q.α → Fin t → ℝ} {J : q.α → q.α}

private theorem moment_ineq {L W B G C : ℝ} {j : ℕ}
    (hl : 1 ≤ L) (hw : 0 ≤ W) (hb : 0 ≤ B) (hg : 0 ≤ G)
    (hc : 0 ≤ C) (hj : (j:ℝ) ≤ L) :
    2*(4*((1+C+3*C*1)*(W+B)) + 2*(6*G+j*(B/L^150)) + (B+G)/L^190) ≤
      (32+32*C)*(W+B+G) := by
  have hp := zero_lt_one.trans_le hl
  have h₁ : (j:ℝ)*(B/L^150) ≤ B :=
    (mul_le_mul_of_nonneg_right (hj.trans (le_self_pow₀ hl (by norm_num : (150:ℕ) ≠ 0)))
      (by positivity)).trans_eq (by field_simp)
  linarith only [h₁,div_le_self (add_nonneg hb hg) (one_le_pow₀ hl (n:=190)),hw,hb,hg,
    mul_nonneg hc hg]

set_option maxHeartbeats 1000000 in
theorem score_moment (h : x.Optimal S) (c : LateClip x p K q.j)
    (hr : s.q.Rows s.rows s.c₁ C 1)
    (ht : Tracks s.d U x.origin w.F₀ x.height q.μ q.a 0 q.j ξ J)
    (I : Finset (Fin k)) :
    (∑ i ∈ I, ∫ ω, ((s.d.ell i + s.d.v i ⬝ᵥ b.output q ξ ω)/Real.sqrt (x.l2 S i) -
      (s.d.ell i + s.d.v i ⬝ᵥ x.origin)/Real.sqrt (x.l2 S i))^2 ∂q.μ) ≤
      (32+32*C)*(w.E + s.B' (x.D+x.Y) S + (∫ ω, q.a.N ω ∂q.μ)) := by
  have hm : 3/2 ≤ x.height := by linarith only [x.height_bounds.1]
  have hw := q.trip.moment_sum hm x.height_bounds.2.le le_rfl (by linarith only [hm]) h.l2_pos
  rw [b.whole] at hw
  obtain ⟨C',hr',hC⟩ := c.rows
  have hv := h.trip_valid hr' c.card c.eq22 c.a hC c.sc.scale_ge c.gamma q.trip
  obtain ⟨hz,hs⟩ := b.clipped h c ht
  let Z := b.output q ξ
  let u := x.movement S q.a
  let e := x.change S q.a Z
  have heq (i) (ω) : (s.d.ell i+s.d.v i ⬝ᵥ Z ω)/Real.sqrt (x.l2 S i) -
      (s.d.ell i+s.d.v i ⬝ᵥ x.origin)/Real.sqrt (x.l2 S i) = u i ω + e i ω := by
    simp only [u,e,movement,change,History.projection,scaledRow,smul_dotProduct,
      smul_eq_mul,dotProduct_sub]
    ring
  have hi (i) : Integrable (fun ω => (u i ω)^2) q.μ :=
    (q.trip.tilted (scaledRow s.d (x.l2 S) i) hm x.height_bounds.2.le zero_lt_one).ix
  have hj (i) : Integrable (fun ω => (e i ω)^2) q.μ := hz.square i
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _)) ?_
  have hm' : Measurable Z := b.atPoint_meas q.trip ht.meas
  have hb : ∀ ω, ‖Z ω‖ ≤ s.d.r := b.box q.trip c.eq22 c.Y c.sc.scale_ge
  refine le_trans (b := ∑ i, 2*((∫ ω, (u i ω)^2 ∂q.μ)+(∫ ω, (e i ω)^2 ∂q.μ)))
    (sum_le_sum fun i _ => ?_) ?_
  · rw [← integral_add (hi i) (hj i),← integral_const_mul]
    have hI := box_integrable (μ:=q.μ) hm' hb
      (fun z => ((s.d.ell i+s.d.v i ⬝ᵥ z)/Real.sqrt (x.l2 S i) -
      (s.d.ell i+s.d.v i ⬝ᵥ x.origin)/Real.sqrt (x.l2 S i))^2) (by unfold dotProduct; fun_prop)
    apply integral_mono hI (((hi i).add (hj i)).const_mul 2)
    intro ω
    simp only [Pi.add_apply,heq]
    linarith only [sq_nonneg (u i ω - e i ω)]
  rw [← mul_sum,sum_add_distrib]
  have h₁ := h.rho_bound hr zero_le_one c.card
  have h₂ := moment_ineq s.d.L_ge w.energy_nn (s.q.bn.trans h.B'_ge)
    (integral_nonneg (μ:=q.μ) q.counts) hr.constants.2.le c.steps
  refine le_trans ?_ h₂
  exact mul_le_mul_of_nonneg_left (add_le_add (hw.trans
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
      (mul_le_mul_of_nonneg_left hv.energy (by norm_num)))) hs) (by norm_num)

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §11. Expected gain from the full prescribed list (66) -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Slicing.Frame Clip ProbabilityTheory Finset
open Slicing.Body (law)
open scoped NNReal Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {m h x : ℝ}

theorem Driver.prescribed_start (b : Driver P) (V : Rows n t) (v : Fin n → ℝ)
    (hR : 0 < quad (cov V) v) (hx : x^2 ≤ 10^10*quad (cov V) v)
    (hh : 0 < h) (hh' : h ≤ 1/2) (hm : 3/2 ≤ m) (hm' : m ≤ 2) :
    (startFactor/8)*h ≤ b.ball V v (1-h) (m-h) (h*Real.sqrt (quad (cov V) v)) x := by
  let a := 1-h
  let M := m-h
  let w := h*Real.sqrt (quad (cov V) v)
  let G (ω : Ω) := (law t).real {g | |x + v ⬝ᵥ horizontal V (b.duration a M ω) g| ≤ w}
  let A := {ω | b.endpoint a M ω = 0}
  rw [b.ball_integral]
  have hi : Integrable G P := b.ball_integrable V v _ _ _ _ _
  have hp := b.typical_prob (a:=a) (m:=M) (by unfold a;linarith only [hh'])
    (by unfold a;linarith only [hh]) (by unfold a M;linarith only [hm])
    (by unfold M;linarith only [hm',hh])
  have hsub : b.typical a M ⊆ A := fun _ hω => hω.1
  have hx' (ω : Ω) (hω : ω ∈ b.typical a M) : startFactor*h ≤ G ω := by
    have he := prescribed_density hR hx hh hh' hω.2.1 hω.2.2
    have hs : MeasurableSet {z : ℝ | |x+z| ≤ w} := measurableSet_le (by fun_prop) measurable_const
    rw [← horizontal_law V v,measureReal_def,Measure.map_apply _ hs] at he
    · exact he
    simp only [horizontal_dot,gaussian]
    fun_prop
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_mono hsub le_rfl)
    (ae_of_all _ (fun _ => measureReal_nonneg)) hi.integrableOn)
  refine le_trans ?_ (integral_mono_ae (integrable_const (startFactor*h)) hi.integrableOn
    ((ae_restrict_mem (b.typical_meas a M)).mono hx'))
  rw [setIntegral_const,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hp (mul_pos startFactor_pos hh).le]

theorem Targets.eq66 (p : Targets d U F) (b : Driver P) (D : Fin n → ℝ)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) :
    ∃ q : Run d U D F m 0, q.j ≤ (p.S.image p.H).card ∧
      (∑ j ∈ p.S, b.ball U (d.v j) (1-p.H j) (m-p.H j)
        (p.H j*Real.sqrt (quad (cov U) (d.v j))) (d.ell j+d.v j ⬝ᵥ D)) ≤
      2100*q.gain ∧
      (∀ A ⊆ p.S, (∀ j ∈ A, (d.ell j+d.v j ⬝ᵥ D)^2 ≤ 10^10*quad (cov U) (d.v j)) →
        startFactor / (8 * 2100) * ∑ j ∈ A, p.H j ≤ q.gain) ∧ Run.Generated b q ∧ q.Final b := by
  obtain ⟨q,hj,hg,hgen,hfin⟩ := p.terminal b D (m:=m) (by linarith only [hm])
  refine ⟨q,hj,hg,?_,hgen,hfin⟩
  intro A ha hx
  have hl := sum_le_sum_of_subset_of_nonneg (f:=fun j =>
    b.ball U (d.v j) (1-p.H j) (m-p.H j)
      (p.H j*Real.sqrt (quad (cov U) (d.v j))) (d.ell j+d.v j ⬝ᵥ D))
    ha (fun _ _ _ => measureReal_nonneg)
  have he := (sum_le_sum (s:=A) (fun j hj =>
      b.prescribed_start U (d.v j) (Run.base_pos (p.eps j (ha hj))) (hx j hj)
        (p.positive j (ha hj)) (p.maximum j (ha hj)) hm hm')).trans (hl.trans hg)
  rw [← mul_sum] at he
  linarith only [he]

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. Merging the prescribed and auxiliary lists -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Slicing.Frame Clip Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {m h x : ℝ}

structure Listed (d : LogData n k) (F : Finset (Fin n)) where
  S : Finset (Fin k)
  H : Fin k → ℝ
  dir : Fin k → Fin n → ℝ
  unit : ∀ j ∈ S, ∑ i, (dir j i)^2 = 1
  support : ∀ j ∈ S, ∀ i ∉ F, dir j i = 0
  column : ∀ h i, (∑ j ∈ S with H j = h, (dir j i)^2) ≤ d.L^6/d.p
  minimum : ∀ j ∈ S, 1/d.L^3 ≤ H j
  maximum : ∀ j ∈ S, H j ≤ 1/2

namespace Listed
variable (p q : Listed d F)

def sqLength (d : LogData n k) (U : Rows n t) (D : Fin n → ℝ) (j : Fin k) :=
  (d.ell j+d.v j ⬝ᵥ D)^2 + d.ε^2 + quad (cov U) (d.v j)

def Ready (U : Rows n t) : Prop :=
  ∀ j ∈ p.S, d.ε^2 ≤ (p.H j)^2*quad (cov U) (d.v j) ∧
    2048*d.p*p.H j*quad (cov U) (d.v j) ≤ (d.v j ⬝ᵥ p.dir j)^2

def Prescribed (U : Rows n t) (D : Fin n → ℝ) : Prop :=
  ∀ j ∈ p.S, (d.ell j+d.v j ⬝ᵥ D)^2 ≤ 10^10*quad (cov U) (d.v j) ∧
    10^12*d.p*p.H j*sqLength d U D j ≤ (d.v j ⬝ᵥ p.dir j)^2 ∧
    d.ε^2*d.L^8 ≤ sqLength d U D j

def Auxiliary (U : Rows n t) (D : Fin n → ℝ) : Prop :=
  ∀ j ∈ p.S, sqLength d U D j ≤ d.L^2*quad (cov U) (d.v j) ∧
    2^20*d.p*p.H j*sqLength d U D j ≤ 1 ∧ 1/2 ≤ (d.v j ⬝ᵥ p.dir j)^2 ∧
    d.ε^2*d.L^8 ≤ sqLength d U D j

theorem positive (j) (hj : j ∈ p.S) : 0 < p.H j :=
  lt_of_lt_of_le (by have := zero_lt_one.trans_le d.L_ge;positivity) (p.minimum j hj)

private theorem eps {j} (hj : j ∈ p.S)
    (h : d.ε^2*d.L^8 ≤ d.L^2 * quad (cov U) (d.v j)) :
    d.ε^2 ≤ (p.H j)^2 * quad (cov U) (d.v j) := by
  have hl := zero_lt_one.trans_le d.L_ge
  have hs : 0 ≤ quad (cov U) (d.v j) := by
    by_contra! hneg
    exact (not_le.mpr (mul_neg_of_pos_of_neg (by positivity) hneg))
      (le_trans (by positivity) h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (p.minimum j hj) 2) hs)
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,← pow_mul,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < d.L^2 by positivity)
  convert h using 1
  ring

theorem prescribed_ready (hl : 10^6 ≤ d.L) (hp : p.Prescribed U D) : p.Ready U := by
  intro j hj
  obtain ⟨hx,hs,he⟩ := hp j hj
  have hL := pow_le_pow_left₀ (by norm_num) hl 2
  have hL' := le_self_pow₀ d.L_ge (by norm_num : (8:ℕ) ≠ 0)
  have hε := mul_le_mul_of_nonneg_left (hl.trans hL') (sq_nonneg d.ε)
  let R := quad (cov U) (d.v j)
  have hr : 0 ≤ R := by unfold R;linarith only [hx,sq_nonneg (d.ell j+d.v j ⬝ᵥ D)]
  have hr' : sqLength d U D j ≤ d.L^2*R := by
    have hu := mul_le_mul_of_nonneg_right hL hr
    unfold sqLength at *
    unfold R at *
    linarith only [hu,hx,he,hε,hr]
  refine ⟨p.eps hj (he.trans hr'),le_trans ?_ hs⟩
  have h : 0 ≤ d.p*p.H j := (mul_pos d.p_pos (p.positive j hj)).le
  have hz : R ≤ sqLength d U D j := le_add_of_nonneg_left (by positivity)
  have hv := mul_le_mul_of_nonneg_left hz h
  unfold R at *
  linarith only [hv,mul_nonneg h hr]

theorem auxiliary_ready (hq : q.Auxiliary U D) : q.Ready U := by
  intro j hj
  obtain ⟨hx,hs,ha,he⟩ := hq j hj
  refine ⟨q.eps hj (he.trans hx),le_trans ?_ ha⟩
  have h : 0 ≤ d.p*q.H j := (mul_pos d.p_pos (q.positive j hj)).le
  have hz : quad (cov U) (d.v j) ≤ sqLength d U D j := le_add_of_nonneg_left (by positivity)
  linarith only [hs,mul_le_mul_of_nonneg_left hz h]

end Listed
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. Retaining only the larger height for a row on both lists -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Slicing.Frame Clip Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {m h x : ℝ}

namespace Listed
variable (p q : Listed d F)


def prefer (j : Fin k) : Prop := j ∈ p.S ∧ (j ∉ q.S ∨ q.H j ≤ p.H j)

def heights (j : Fin k) := if p.prefer q j then p.H j else q.H j
def directions (j : Fin k) := if p.prefer q j then p.dir j else q.dir j

theorem from_left (j) (hj : j ∈ p.S) : p.H j ≤ p.heights q j := by
  unfold heights
  split
  · exact le_rfl
  next h => exact le_of_not_ge fun e => h ⟨hj,Or.inr e⟩

theorem from_right (j) (hj : j ∈ q.S) : q.H j ≤ p.heights q j := by
  unfold heights
  split
  next h => exact h.2.resolve_left (not_not.mpr hj)
  exact le_rfl

theorem right {j} (hj : j ∈ p.S ∪ q.S) (h : ¬ p.prefer q j) : j ∈ q.S := by
  by_contra he
  exact h ⟨(mem_union.mp hj).resolve_right he,Or.inl he⟩

theorem total_column (h : ℝ) (i : Fin n) :
    (∑ j ∈ p.S ∪ q.S with p.heights q j = h, (p.directions q j i)^2) ≤
      2*d.L^6/d.p := by
  let A := (p.S ∪ q.S).filter fun j => p.heights q j = h
  let I := A.filter (p.prefer q)
  let J := A.filter fun j => ¬ p.prefer q j
  have hI : I ⊆ p.S.filter fun j => p.H j = h := by
    intro j hj
    obtain ⟨hy,hj⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj.1,by simpa only [heights,ite_eq_left hj] using (mem_filter.mp hy).2⟩
  have hJ : J ⊆ q.S.filter fun j => q.H j = h := by
    intro j hj
    obtain ⟨hy,hj⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨p.right q (mem_filter.mp hy).1 hj,by
      simpa only [heights,ite_eq_right hj] using (mem_filter.mp hy).2⟩
  rw [← sum_filter_add_sum_filter_not A (p.prefer q)]
  have hp : (∑ j ∈ I, (p.directions q j i)^2) ≤ d.L^6/d.p := by
    refine le_trans ?_ (p.column h i)
    rw [sum_congr rfl (g:=fun j => (p.dir j i)^2) (fun j hj => by
      simp only [directions,ite_eq_left (mem_filter.mp hj).2])]
    exact sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => sq_nonneg _)
  have hq : (∑ j ∈ J, (p.directions q j i)^2) ≤ d.L^6/d.p := by
    refine le_trans ?_ (q.column h i)
    rw [sum_congr rfl (g:=fun j => (q.dir j i)^2) (fun j hj => by
      simp only [directions,ite_eq_right (mem_filter.mp hj).2])]
    exact sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => sq_nonneg _)
  exact (add_le_add hp hq).trans_eq (by ring)

def targets (hp : p.Ready U) (hq : q.Ready U) : Targets d U F where
  S := p.S ∪ q.S
  H := p.heights q
  dir := p.directions q
  unit j hj := by
    by_cases h : p.prefer q j
    · simpa only [directions,ite_eq_left h] using p.unit j h.1
    · simpa only [directions,ite_eq_right h] using q.unit j (p.right q hj h)
  support j hj i hi := by
    by_cases h : p.prefer q j
    · simpa only [directions,ite_eq_left h] using p.support j h.1 i hi
    · simpa only [directions,ite_eq_right h] using q.support j (p.right q hj h) i hi
  column := p.total_column q
  eps j hj := by
    by_cases h : p.prefer q j
    · simpa only [heights,ite_eq_left h] using (hp j h.1).1
    · simpa only [heights,ite_eq_right h] using (hq j (p.right q hj h)).1
  size j hj := by
    by_cases h : p.prefer q j
    · simpa only [heights,directions,ite_eq_left h] using (hp j h.1).2
    · simpa only [heights,directions,ite_eq_right h] using (hq j (p.right q hj h)).2
  minimum j hj := by
    by_cases h : p.prefer q j
    · simpa only [heights,ite_eq_left h] using p.minimum j h.1
    · simpa only [heights,ite_eq_right h] using q.minimum j (p.right q hj h)
  maximum j hj := by
    by_cases h : p.prefer q j
    · simpa only [heights,ite_eq_left h] using p.maximum j h.1
    · simpa only [heights,ite_eq_right h] using q.maximum j (p.right q hj h)

end Listed
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. Expected prescribed gain and auxiliary mass on a single adaptive run -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Slicing.Frame Clip Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {m h x : ℝ}

namespace Listed
variable (p q : Listed d F)


theorem height_image :
    (p.S ∪ q.S).image (p.heights q) ⊆ p.S.image p.H ∪ q.S.image q.H := by
  intro h hh
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
  by_cases h : p.prefer q j
  · rw [heights,ite_eq_left h]
    exact mem_union_left _ (mem_image_of_mem _ h.1)
  · rw [heights,ite_eq_right h]
    exact mem_union_right _ (mem_image_of_mem _ (p.right q hj h))

def auxMass (b : Driver P) (U : Rows n t) (D : Fin n → ℝ) (m : ℝ) :=
  ∑ j ∈ q.S, b.ball U (d.v j) (1-p.heights q j) (m-p.heights q j)
    (p.heights q j*Real.sqrt (quad (cov U) (d.v j))) (d.ell j+d.v j ⬝ᵥ D)

theorem together (b : Driver P) (hl : 10^6 ≤ d.L)
    (hp : p.Prescribed U D) (hq : q.Auxiliary U D)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) :
    ∃ r : Run d U D F m 0,
      r.j ≤ (p.S.image p.H ∪ q.S.image q.H).card ∧
      p.auxMass q b U D m ≤ 2100*r.gain ∧
      startFactor / (8 * 2100) * ∑ j ∈ p.S, p.H j ≤ r.gain ∧
      Run.Generated b r ∧ r.Final b := by
  let u := p.targets q (p.prescribed_ready hl hp) (q.auxiliary_ready hq)
  obtain ⟨r,hj,hb,ha,hg,hf⟩ := u.eq66 b D hm hm'
  have h₁ : p.S ⊆ u.S := subset_union_left
  have h₂ : q.S ⊆ u.S := subset_union_right
  refine ⟨r,hj.trans (card_le_card (p.height_image q)),?_,?_,hg,hf⟩
  · exact (sum_le_sum_of_subset_of_nonneg (f:=fun j =>
      b.ball U (d.v j) (1-u.H j) (m-u.H j)
        (u.H j*Real.sqrt (quad (cov U) (d.v j))) (d.ell j+d.v j ⬝ᵥ D))
      h₂ (fun _ _ _ => measureReal_nonneg)).trans hb
  · refine le_trans ?_ (ha _ h₁ (fun j hj => (hp j hj).1))
    exact mul_le_mul_of_nonneg_left (sum_le_sum (p.from_left q))
      (div_nonneg startFactor_pos.le (by norm_num))

end Listed
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. Dyadic widths for lower-exit Φ -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Real
variable {L T ν : ℝ}

def width₀ (L ν : ℝ) := max (2/L^20) (Real.sqrt (ν/L))
def lastWidth (L T ν : ℝ) := ⌊logb 2 ((1/(50*Real.sqrt T))/width₀ L ν)⌋₊

theorem width₀_pos (hl : 0 < L) (ν : ℝ) : 0 < width₀ L ν :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem width₀_sq (hl : 0 < L) (hν : 0 ≤ ν) :
    (width₀ L ν)^2 = max ((2/L^20)^2) (ν/L) := by
  rw [← Real.sq_sqrt (div_nonneg hν hl.le)]
  unfold width₀
  rcases le_total (2/L^20) (√(ν/L)) with h|h
  · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ (by positivity) h 2)]
  · rw [max_eq_left h,max_eq_left (pow_le_pow_left₀ (by positivity) h 2)]

theorem width_power {u : ℝ} (hu : 1 ≤ u) :
    (2:ℝ)^⌊logb 2 u⌋₊ ≤ u ∧ u < 2*2^⌊logb 2 u⌋₊ := by
  have hu' := zero_lt_one.trans_le hu
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hl : 0 ≤ logb 2 u := div_nonneg (log_nonneg hu) h₂.le
  rw [← pow_succ',← log_le_log_iff (by positivity) hu',← log_lt_log_iff hu' (by positivity),
    log_pow,log_pow,Nat.cast_succ]
  exact ⟨(le_div_iff₀ h₂).mp (Nat.floor_le hl),
    (div_lt_iff₀ h₂).mp (Nat.lt_floor_add_one (logb 2 u))⟩

theorem width_range (ht : 100 ≤ T) (hpow : T^4 ≤ L) (hν : ν ≤ 1) :
    1/(100*√T) < 2^lastWidth L T ν * width₀ L ν ∧
      2^lastWidth L T ν * width₀ L ν ≤ 1/(50*√T) := by
  have ht₀ : 0 < T := by linarith only [ht]
  have ht₁ : 1 ≤ T := by linarith only [ht]
  have hl := (pow_pos ht₀ 4).trans_le hpow
  have hl₁ : 1 ≤ L := (one_le_pow₀ ht₁).trans hpow
  have hw := width₀_pos hl ν
  have hu : width₀ L ν ≤ 1/(50*√T) := by
    apply max_le
    · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      have h₁ : √T ≤ T := Real.sqrt_le_iff.mpr ⟨ht₀.le, le_self_pow₀ ht₁ (by norm_num)⟩
      linarith only [mul_le_mul_of_nonneg_right ht ht₀.le,h₁,
        (pow_le_pow_right₀ ht₁ (by norm_num : (2:ℕ) ≤ 4)).trans hpow,
        le_self_pow₀ hl₁ (by norm_num : (20:ℕ) ≠ 0)]
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [div_pow,mul_pow,Real.sq_sqrt ht₀.le,one_pow]
    refine (div_le_div_of_nonneg_right hν hl.le).trans (one_div_le_one_div_of_le (by positivity) ?_)
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht 3) ht₀.le,hpow,ht₀]
  obtain ⟨h₁,h₂⟩ := width_power ((one_le_div hw).mpr hu)
  rw [div_lt_iff₀ hw] at h₂
  refine ⟨?_,(le_div_iff₀ hw).mp h₁⟩
  unfold lastWidth
  rw [show 1/(100*√T) = 1/(50*√T)/2 by ring]
  linarith only [h₂]

theorem width_count (ht : 100 ≤ T) (hpow : T^4 ≤ L) (hν : ν ≤ 1) (hT : T = log L) :
    ((lastWidth L T ν + 1:ℕ):ℝ) ≤ 40*T := by
  have ht₀ : 0 < T := by linarith only [ht]
  have hl := (pow_pos ht₀ 4).trans_le hpow
  have h₀ : 1 ≤ 50*√T := by
    have hs : 1 ≤ √T := Real.le_sqrt_of_sq_le (by linarith only [ht])
    linarith only [hs]
  have hb : 2^lastWidth L T ν ≤ L^20 := by
    have h := (mul_le_mul_of_nonneg_left (show 2/L^20 ≤ width₀ L ν from le_max_left _ _)
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (lastWidth L T ν))).trans
        ((width_range ht hpow hν).2.trans (div_le_self zero_le_one h₀))
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h
    linarith only [h,show 0 < L^20 by positivity]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,← hT] at hb
  push_cast at hb ⊢
  linarith only [hb,ht,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (lastWidth L T ν))]

end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11. Dyadic auxiliary heights for (66) and (67) -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Real Finset
variable {L T ν : ℝ}

def auxIndex (ν : ℝ) := ⌊logb 2 (2^20/ν)⌋₊
def auxHeight (ν : ℝ) : ℝ := 1/(2*2^auxIndex ν)

theorem auxHeight_pair (hp : 0 < ν) (hu : ν ≤ 1) :
    ν ≤ 2^21*auxHeight ν ∧ 2^20*auxHeight ν ≤ ν := by
  have h := width_power (u:=2^20/ν) ((one_le_div hp).mpr (by linarith only [hu]))
  change 2^auxIndex ν ≤ 2^20/ν ∧ 2^20/ν < 2*2^auxIndex ν at h
  unfold auxHeight
  constructor
  · have hb := (le_div_iff₀ hp).mp h.1
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hb]
  · have hb := (div_lt_iff₀ hp).mp h.2
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hb]

theorem auxHeight_bounds (hl : 10^6 ≤ L) (hν : 1/L ≤ ν) (hu : ν ≤ 1) :
    1/L^3 ≤ auxHeight ν ∧ auxHeight ν ≤ 1/2 := by
  have hl₀ : 0 < L := by linarith only [hl]
  have hp : 0 < ν := (by positivity : 0 < 1/L).trans_le hν
  obtain ⟨hb,hc⟩ := auxHeight_pair hp hu
  refine ⟨?_,by linarith only [hu,hc]⟩
  have h : 2^21*(1/L^3) ≤ 1/L := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hl₀]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 2) hl₀.le,hl₀]
  linarith only [h,hν,hb]

theorem auxIndex_bound (ht : 100 ≤ T) (hT : T = log L) (hl : 0 < L)
    (hν : 1/L ≤ ν) (hu : ν ≤ 1) : ((auxIndex ν + 1:ℕ):ℝ) ≤ 3*T := by
  have hp : 0 < ν := (by positivity : 0 < 1/L).trans_le hν
  have hb : 2^auxIndex ν ≤ 2^20*L := by
    refine (width_power ((one_le_div hp).mpr (show ν ≤ 2^20 by linarith only [hu]))).1.trans ?_
    rw [div_le_iff₀ hp]
    have h := (div_le_iff₀ hl).mp hν
    linarith only [h]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,
    log_mul (by positivity) hl.ne',log_pow,← hT] at hb
  push_cast at hb ⊢
  linarith only [ht,hb,log_two_lt_d9,
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (auxIndex ν))]

theorem auxHeight_card {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (ht : 100 ≤ T) (hT : T = log L) (hl : 0 < L)
    (hf : ∀ j ∈ S, 1/L ≤ f j ∧ f j ≤ 1) :
    ((S.image (fun j => auxHeight (f j))).card:ℝ) ≤ 3*T := by
  classical
  have hs : S.image (fun j => auxHeight (f j)) ⊆
      (range ⌊3*T⌋₊).image (fun i => (1:ℝ)/(2*2^i)) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨auxIndex (f j),mem_range.mpr ?_,rfl⟩
    exact Nat.le_floor (auxIndex_bound ht hT hl (hf j hj).1 (hf j hj).2)
  have hb := (card_le_card hs).trans card_image_le
  rw [card_range] at hb
  exact (Nat.cast_le.mpr hb).trans (Nat.floor_le (by linarith only [ht]))

end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11 (67). Pointwise scalar estimates for the terminal score -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset
variable {ν d z L τ w x : ℝ}

theorem sqrt_bound (hl : 0 < L) (ht : 0 ≤ τ) {s : ℝ} (hs : 0 ≤ s) :
    ϕ L τ s ≤ τ * Real.sqrt (s/L) ∧ ϕ L τ s ≤ τ*s := by
  have ha := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hs hl
    (le_add_of_nonneg_right hs))
  have hb : Real.sqrt (L*s/(1+L*s)) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one))
  have hc : Real.sqrt (L*s/(1+L*s)) ≤ Real.sqrt (L*s) :=
    Real.sqrt_le_sqrt (div_le_self (by positivity) (by linarith only [mul_nonneg hl.le hs]))
  have hd := mul_le_of_le_one_right
    (by positivity : 0 ≤ τ*Real.sqrt (s/(L+s))*Real.sqrt (L*s/(1+L*s)))
    (χ_bounds (L^(9/4:ℝ)*s)).2
  constructor
  · exact hd.trans ((mul_le_of_le_one_right (by positivity) hb).trans
      (mul_le_mul_of_nonneg_left ha ht))
  refine (hd.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha ht) hc
    (by positivity) (by positivity))).trans_eq ?_
  rw [mul_assoc,← Real.sqrt_mul (by positivity),
    show s/L*(L*s) = s^2 by field_simp,Real.sqrt_sq hs]

def keep (L ν : ℝ) := if L^(-5/2:ℝ) ≤ ν then ν else 0

theorem keep_nn (L : ℝ) (hν : 0 ≤ ν) : 0 ≤ keep L ν := by
  unfold keep
  split <;> positivity

theorem cutoff (hl : 10^8 ≤ L) (ht : 0 ≤ τ) (hν : 0 ≤ ν)
    (hd : 0 < d) (hz : 1/5 ≤ |z|) :
    ϕ L τ (ν/(z^2+d)) ≤ 25*τ*keep L ν := by
  have hl₀ : 0 < L := by linarith
  have h₁ : 1/25 ≤ z^2+d := by
    have h₂ := pow_le_pow_left₀ (by norm_num) hz 2
    rw [sq_abs] at h₂
    linarith only [h₂,hd]
  unfold keep
  split
  · refine (sqrt_bound hl₀ ht (by positivity : 0 ≤ ν/(z^2+d))).2.trans ?_
    have h₂ : ν/(z^2+d) ≤ ν*25 :=
      (div_le_div_of_nonneg_left hν (by norm_num) h₁).trans_eq (by ring)
    linarith only [mul_le_mul_of_nonneg_left h₂ ht]
  rename_i h
  have he : L^(-1/4:ℝ) ≤ 1/50 := by
    rw [show (-1/4:ℝ) = -(1/4:ℝ) by norm_num,Real.rpow_neg hl₀.le,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast hl₀.le]
    norm_num
    linarith only [hl]
  have hχ : L^(9/4:ℝ)*(ν/(z^2+d)) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h₂ := mul_le_mul_of_nonneg_left (not_le.mp h).le
      (by positivity : 0 ≤ L^(9/4:ℝ))
    rw [← Real.rpow_add hl₀,show (9/4:ℝ)+ -5/2 = -1/4 by norm_num] at h₂
    linarith only [h₂,h₁,he]
  rw [ϕ,χ_zero hχ,mul_zero,mul_zero]

theorem decay (hl : 0 < L) (ht : 0 ≤ τ) (hν : 0 ≤ ν) (hd : 0 < d)
    (hw : Real.sqrt (ν/L) ≤ w) :
    ϕ L τ (ν/(z^2+d)) * |z| ≤ τ*w := by
  refine (mul_le_mul_of_nonneg_right
    (sqrt_bound hl ht (by positivity : 0 ≤ ν/(z^2+d))).1 (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hw) ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),sq_abs,Real.sq_sqrt (by positivity)]
  field_simp
  linarith only [mul_nonneg hd.le hν]

end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11. Dyadic Gaussian majorization in the terminal strip -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset
variable {ν d z L τ w x : ℝ} {k : ℕ}

theorem phi_nonneg (w : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ phi w k x :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (datum_bounds _ _).1.le

theorem phi_at (hw : 0 < w) {i : ℕ} (hi : i ≤ k) (hx : |x| ≤ 2^i*w) :
    ((2:ℝ)^i)⁻¹/2 ≤ phi w k x := by
  have ht : 0 < (2:ℝ)^i*w := by positivity
  have hd : 1/2 ≤ datum (2^i*w) x := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at h
    apply le_trans _ (Real.add_one_le_exp _)
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    linarith only [h]
  refine le_trans ?_ (single_le_sum
    (f:=fun l => ((2:ℝ)^l)⁻¹ * datum (2^l*w) x)
    (fun _ _ => mul_nonneg (by positivity) (datum_bounds _ _).1.le)
    (mem_range.mpr (Nat.lt_succ_of_le hi)))
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem phi_inside (hl : 0 < L) (ht : 0 ≤ τ) (hν : 0 ≤ ν) (hd : 0 < d)
    (hw : 0 < w) (hw' : Real.sqrt (ν/L) ≤ w)
    (he : |z-x| ≤ w/2) (hx : |x| ≤ 2^k*w) :
    ϕ L τ (ν/(z^2+d)) ≤ 8*τ*phi w k x := by
  have h : ∃ i : ℕ, |x| ≤ 2^i*w := ⟨k,hx⟩
  have hb := phi_at hw (Nat.find_min' h hx) (Nat.find_spec h)
  cases hi : Nat.find h with
  | zero =>
    rw [hi,pow_zero,inv_one] at hb
    exact (ϕ_bounds hl ht (by positivity : 0 ≤ ν/(z^2+d))).2.trans
      (by linarith only [mul_le_mul_of_nonneg_left hb ht,ht])
  | succ i =>
    have h₀ : i < Nat.find h := by omega
    have hv : 2^i*w < |x| := lt_of_not_ge (Nat.find_min h h₀)
    have hz : 2^(i+1)*w ≤ 4*|z| := by
      have hh := abs_sub z (z-x)
      rw [sub_sub_cancel] at hh
      rw [pow_succ]
      linarith only [hv,hh,he,le_mul_of_one_le_left hw.le
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i))]
    rw [hi] at hb
    have ha := (ϕ_bounds hl ht (by positivity : 0 ≤ ν/(z^2+d))).1
    have ht' := decay (z:=z) hl ht hν hd hw'
    have h₁ : ϕ L τ (ν/(z^2+d)) ≤ 4*τ*((2:ℝ)^(i+1))⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      apply le_of_mul_le_mul_right _ hw
      linarith only [mul_le_mul_of_nonneg_left hz ha,ht']
    linarith only [h₁,mul_le_mul_of_nonneg_left hb ht]

end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11. Terminal Φ outside the largest width -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset
variable {ν d z L τ w x x₀ ρ T : ℝ} {k : ℕ}

theorem width (hl : 1 ≤ L) (ht : 1 ≤ T) (hν : 0 ≤ ν)
    (hw : w ≤ max (2/L^20) (Real.sqrt (ν/L))) :
    Real.sqrt T*w ≤ keep L ν + 2*(T/L) := by
  have hL := zero_lt_one.trans_le hl
  have hT := zero_lt_one.trans_le ht
  have ht' : Real.sqrt T ≤ T := Real.sqrt_le_iff.mpr ⟨hT.le,le_self_pow₀ ht (by norm_num)⟩
  have hn := keep_nn L hν
  rcases le_max_iff.mp hw with hw'|hw'
  · refine le_trans (mul_le_mul_of_nonneg_left
      (hw'.trans (div_le_div_of_nonneg_left (by norm_num) hL
        (le_self_pow₀ hl (by norm_num : (20:ℕ) ≠ 0)))) (Real.sqrt_nonneg T)) ?_
    exact le_trans (mul_le_mul_of_nonneg_right ht' (by positivity)) (by
      rw [show T*(2/L) = 2*(T/L) by ring]; exact le_add_of_nonneg_left hn)
  refine (mul_le_mul_of_nonneg_left hw' (Real.sqrt_nonneg T)).trans ?_
  unfold keep
  split
  · rw [← Real.sqrt_mul hT.le]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [show T*(ν/L) = ν*(T/L) by ring]
    linarith only [sq_nonneg (ν-2*(T/L)),mul_nonneg hν (div_nonneg hT.le hL.le)]
  rename_i hh
  have h₁ : ν ≤ 1/L := (not_le.mp hh).le.trans (by
    rw [one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
  have h₂ : Real.sqrt (ν/L) ≤ 1/L := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact (div_le_div_of_nonneg_right h₁ hL.le).trans_eq (by ring)
  refine (mul_le_mul ht' h₂ (by positivity) hT.le).trans ?_
  rw [zero_add,mul_one_div]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem outside (hl : 1 ≤ L) (ht : 1 ≤ T) (ht' : 0 ≤ τ) (hν : 0 ≤ ν)
    (hd : 0 < d) (hd' : d ≤ 1/100) (hρ : 0 ≤ ρ)
    (h₀ : x₀^2+ρ+d = 1) (hz : |z| ≤ 1/5)
    (hw : w = max (2/L^20) (Real.sqrt (ν/L)))
    (hh : 1/(100*Real.sqrt T) ≤ 2^k*w) (hx : 2^k*w ≤ |x|) (he : |z-x| ≤ w/2) :
    ϕ L τ (ν/(z^2+d)) ≤ 4000*τ*(keep L ν + T/L*(ρ+(z-x₀)^2)) := by
  have hL := zero_lt_one.trans_le hl
  have hT := zero_lt_one.trans_le ht
  have hp : 0 < w := hw.symm ▸ lt_max_of_lt_left (by positivity)
  have hv := abs_sub z (z-x)
  rw [sub_sub_cancel] at hv
  have hf : 1/(100*Real.sqrt T) ≤ 2*|z| := by
    have h₁ := le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k))
    linarith only [h₁,hv,he,hx,hh]
  rw [div_le_iff₀ (by positivity)] at hf
  have ha := decay (z:=z) hL ht' hν hd (show Real.sqrt (ν/L) ≤ w by rw [hw]; exact le_max_right _ _)
  have hb := (ϕ_bounds hL ht' (by positivity : 0 ≤ ν/(z^2+d))).1
  have hc : 1 ≤ 10*(ρ+(z-x₀)^2) := by
    have hz' := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at hz'
    linarith only [h₀,hd',hz',sq_nonneg (x₀-2*z),hρ]
  have h₁ : ϕ L τ (ν/(z^2+d)) ≤ 200*τ*(Real.sqrt T*w) := by
    linarith only [mul_le_mul_of_nonneg_left hf hb,mul_le_mul_of_nonneg_left ha
      (Real.sqrt_nonneg T)]
  refine (h₁.trans (mul_le_mul_of_nonneg_left (width hl ht hν hw.le) (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ τ*(T/L)),
    mul_nonneg ht' (keep_nn L hν)]

end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11 (67). Terminal Φ at the raw and clipped scores -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset
variable {ν d z L τ w x x₀ ρ T : ℝ} {k : ℕ}

theorem terminal_phi (hl : 10^8 ≤ L) (ht : 1 ≤ T) (ht' : 0 ≤ τ) (hν : 0 ≤ ν)
    (hd : 0 < d) (hd' : d ≤ 1/100) (hρ : 0 ≤ ρ)
    (h₀ : x₀^2+ρ+d = 1) (hw : w = max (2/L^20) (Real.sqrt (ν/L)))
    (hh : 1/(100*Real.sqrt T) ≤ 2^k*w) :
    ϕ L τ (ν/(z^2+d)) ≤ 10^6*τ*((if L^(-5/2:ℝ) ≤ ν then ν else 0)
      + L^40*(z-x)^2 + phi w k x + T/L*(ρ+(z-x₀)^2)) := by
  have hL : 1 ≤ L := by linarith only [hl]
  have hL' := zero_lt_one.trans_le hL
  have hT := zero_lt_one.trans_le ht
  have h₁ := mul_nonneg ht' (keep_nn L hν)
  have h₂ : 0 ≤ τ*(L^40*(z-x)^2) := by positivity
  have h₃ := mul_nonneg ht' (phi_nonneg w k x)
  have h₄ : 0 ≤ τ*(T/L*(ρ+(z-x₀)^2)) := by positivity
  unfold keep at h₁
  rcases le_total (1/5) |z| with hz|hz
  · have h := cutoff hl ht' hν hd hz
    unfold keep at h
    linarith only [h,h₁,h₂,h₃,h₄]
  have hw₁ : 2/L^20 ≤ w := by rw [hw]; exact le_max_left _ _
  have hw₂ : Real.sqrt (ν/L) ≤ w := by rw [hw]; exact le_max_right _ _
  have hw₀ : 0 < w := lt_of_lt_of_le (by positivity) hw₁
  rcases le_total |z-x| (w/2) with he|he
  · rcases le_total |x| (2^k*w) with hx|hx
    · linarith only [phi_inside hL' ht' hν hd hw₀ hw₂ he hx,h₁,h₂,h₃,h₄]
    · have h := outside hL ht ht' hν hd hd' hρ h₀ hz hw hh hx he
      unfold keep at h
      linarith only [h,h₁,h₂,h₃,h₄]
  have hg : 1/L^20 ≤ |z-x| := by
    rw [show 1/L^20 = (2/L^20)/2 by ring]
    exact (div_le_div_of_nonneg_right hw₁ (by norm_num)).trans he
  have h := pow_le_pow_left₀ (by positivity) hg 2
  rw [sq_abs,div_pow,one_pow,← pow_mul,div_le_iff₀ (by positivity),mul_comm] at h
  have h' : 1 ≤ L^40*(z-x)^2 := h
  have hs := (ϕ_bounds hL' ht' (by positivity : 0 ≤ ν/(z^2+d))).2
  linarith only [mul_le_mul_of_nonneg_left h' ht',hs,h₁,h₂,h₃,h₄]

end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11. Terminal Φ on the normalized rows of a chosen test -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}

def smallNu := s.d.frozenI.filter fun i => x.nu i < 1

def startWidth (i : Fin k) := Bump.width₀ s.d.L (x.nu i)
def lastIndex (i : Fin k) := Bump.lastWidth s.d.L s.d.T (x.nu i)
def terminalScore (Z : Fin n → ℝ) (i : Fin k) :=
  scaledScore s.d (x.input.l2 x.U) i Z

theorem origin_score (i : Fin k) :
    x.terminalScore x.input.origin i = x.input.center x.U i := by
  simp only [terminalScore,scaledScore,origin,center,Height.Input.μ,w.g_eq,
    show s.data.d.ell = s.d.ell from rfl,show s.data.d.v = s.d.v from rfl,dotProduct_add,add_assoc]

theorem phi_arg (i : Fin k) (Z : Fin n → ℝ) :
    1/(s.d.p*((s.d.ell i + s.d.v i ⬝ᵥ Z)^2+s.d.ε^2)) =
      x.nu i/((x.terminalScore Z i)^2+x.input.floorSq x.U i) := by
  have hp := s.d.p_pos
  have hd := s.d.eps_pos
  have hi : 0 < x.input.l2 x.U i := x.optimal.l2_pos i
  rw [terminalScore,scaledScore,div_pow,Real.sq_sqrt hi.le,floorSq,← add_div,nu]
  field_simp

theorem phi_row {i : Fin k} (Z X : Fin n → ℝ) (hi : x.nu i < 1)
    (hp : s.d.p*s.d.ε^2 ≤ 1/100) (hl : 10^8 ≤ s.d.L) (ht : s.d.T^4 ≤ s.d.L) :
    phiSummand s.d.L s.d.p s.d.ε s.τ (s.d.ell i + s.d.v i ⬝ᵥ Z) ≤
      10^6*s.τ*((if s.d.L^(-5/2:ℝ) ≤ x.nu i then x.nu i else 0) +
        s.d.L^40*(x.terminalScore Z i - x.terminalScore X i)^2 +
        Bump.phi (x.startWidth i) (x.lastIndex i) (x.terminalScore X i) +
        s.d.T/s.d.L*(x.input.rho x.U i +
          (x.terminalScore Z i - x.terminalScore x.input.origin i)^2)) := by
  have hT : 100 ≤ s.d.T := by rw [s.hT]; exact s.q.ht
  have hρ : 0 ≤ x.input.rho x.U i := div_nonneg (quad_nn x.optimal.psd _) (x.optimal.l2_pos i).le
  have he := x.optimal.floor_pos i
  have hc : x.input.floorSq x.U i ≤ 1/100 := by
    have hk : x.input.floorSq x.U i = (s.d.p*s.d.ε^2)*x.nu i := by
      have := s.d.p_pos
      have := x.optimal.l2_pos i
      rw [floorSq,nu]
      field_simp
    rw [hk]
    exact (mul_le_of_le_one_right (mul_nonneg s.d.p_pos.le (sq_nonneg _)) hi.le).trans hp
  have hnorm : (x.input.center x.U i)^2 + x.input.rho x.U i + x.input.floorSq x.U i = 1 := by
    have hj : 0 < x.input.l2 x.U i := x.optimal.l2_pos i
    rw [center,rho,floorSq,div_pow,Real.sq_sqrt hj.le,add_right_comm,← add_div,← add_div]
    exact div_self hj.ne'
  rw [phiSummand,x.phi_arg,x.origin_score]
  exact Bump.terminal_phi hl (by linarith only [hT]) s.ht (x.nu_nn i) he hc hρ hnorm
    rfl (Bump.width_range hT ht hi.le).1.le

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11. Column and norm estimates for the auxiliary projections -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Frame Slicing.Manuscript
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}

namespace MaxInput

def AuxColumn (s : MaxInput N n k ι) :=
  ∀ i, 2*s.d.p*(∑ j ∈ s.d.frozenI, s.d.v j i^2) ≤ s.d.L^6

theorem auxColumn {C d W : ℝ} (hr : s.q.Rows s.rows s.c₁ C d)
    (hW : W^2 ≤ 1) (hcol : s.rows.columns s.q.ordinary W)
    (hc : 2 ≤ s.d.L*s.c₁^2) : s.AuxColumn := by
  intro i
  have hp := s.d.p_pos
  have hL := zero_lt_one.trans_le s.d.L_ge
  have hJ : s.d.frozenI ⊆ s.q.ordinary := by rw [s.frozenI_eq]; exact filter_subset _ _
  have h₁ := (sum_le_sum_of_subset_of_nonneg hJ (f:=fun j => (s.rows.c j i)^2)
    (fun _ _ _ => sq_nonneg _)).trans ((hcol i).trans hW)
  have h₂ (j) (hj : j ∈ s.d.frozenI) :
      2*s.d.p*(s.d.v j i)^2 ≤ s.d.L^6*(s.rows.c j i)^2 := by
    have ht : 0 < s.target j := (hr.ordinary_target (hJ hj)).1
    have hg : s.c₁*s.target j ≤ |s.d.ell j| := (hr.ordinary_target (hJ hj)).2
    have he := ((s.d.mem_frozenI j).mp hj).2
    have hcp := hr.constants.1
    have hg₂ := pow_le_pow_left₀ (by positivity) hg 2
    rw [sq_abs,mul_pow] at hg₂
    have hs : 2*s.d.p*(s.target j)^2 ≤ s.d.L^6 := by
      calc
        _ ≤ s.d.L*s.c₁^2*s.d.p*(s.target j)^2 := by gcongr
        _ = s.d.L*(s.d.p*(s.c₁^2*(s.target j)^2)) := by ring
        _ ≤ s.d.L*(s.d.p*(s.d.ell j)^2) := by gcongr
        _ ≤ s.d.L*s.d.L^5 := by gcongr
        _ = _ := by ring
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
    change _ = 2*s.d.p*(s.target j)^2*(s.d.v j i/s.target j)^2
    rw [mul_assoc (2*s.d.p),←mul_pow,mul_div_cancel₀ _ ht.ne']
  rw [mul_sum]
  refine (sum_le_sum h₂).trans ?_
  rw [←mul_sum]
  exact mul_le_of_le_one_right (by positivity) h₁

theorem AuxColumn.lost (h : s.AuxColumn) (P : Height.Params s.data)
    (hl : 10^6 ≤ s.d.L) (hΛ : s.d.L^200 ≤ 9*s.d.p*s.d.r)
    (hn : ∀ j, ∑ i, (s.d.v j i)^2 = 1) {S : Finset (Fin k)} (hs : S ⊆ s.d.frozenI)
    (hlost : ∀ j ∈ S, (∑ i ∈ w.F₀, (s.d.v j i)^2) < 1/2) :
    (S.card:ℝ) ≤ w.E/s.d.L := by
  have hp := s.d.p_pos
  have hL := zero_lt_one.trans_le s.d.L_ge
  have h₀ : (w.J₀.card:ℝ) ≤ 5184*s.d.p*w.E/(P.drad*s.d.Λ)^2 := w.J₀_count P.hr
  have h₁ : s.d.L^200 ≤ P.drad*s.d.Λ := by
    have hr : s.d.r = P.drad*s.d.Λ/(9*s.d.p) := P.hr
    rw [hr,mul_div_cancel₀ _ (by positivity)] at hΛ
    exact hΛ
  have h₂ : 5184*s.d.L^7 ≤ (P.drad*s.d.Λ)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h₁ 2)
    rw [← pow_mul]
    calc
      _ ≤ s.d.L*s.d.L^7 := mul_le_mul_of_nonneg_right (by linarith only [hl]) (by positivity)
      _ = s.d.L^8 := by ring
      _ ≤ _ := pow_le_pow_right₀ s.d.L_ge (by norm_num)
  have he := w.energy_nn
  have h₃ : (w.J₀.card:ℝ)*s.d.L^6 ≤ s.d.p*(w.E/s.d.L) := by
    refine (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans ?_
    have hpp := (pow_pos hL 200).trans_le h₁
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← mul_div_assoc,
      div_mul_eq_mul_div, le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg hp.le he)]
  have h₄ (i) : 2*s.d.p*(∑ j ∈ S, s.d.v j i^2) ≤ s.d.L^6 :=
    le_trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)) (by positivity)) (h i)
  have h₅ := sum_le_sum (s:=w.J₀) (fun i _ => h₄ i)
  rw [← mul_sum,sum_comm,sum_const,nsmul_eq_mul] at h₅
  have hj (j) (hj : j ∈ S) : 1/2 ≤ ∑ i ∈ w.J₀, (s.d.v j i)^2 := by
    have hx := sum_sdiff (f:=fun i => (s.d.v j i)^2) (subset_univ w.J₀)
    change (∑ i ∈ w.F₀, (s.d.v j i)^2) + _ = _ at hx
    linarith only [hn j,hx,hlost j hj]
  have hm := (mul_le_mul_of_nonneg_left (sum_le_sum hj)
    (show 0 ≤ 2*s.d.p by positivity)).trans (h₅.trans h₃)
  rw [sum_const,nsmul_eq_mul] at hm
  exact le_of_mul_le_mul_left (by linarith only [hm]) hp

end MaxInput
end Slicing.Paper
end
end

@[expose] public section

/-! # §11. Normalized projection on the initial free coordinates -/
noncomputable section
namespace Slicing.Manuscript
open Finset Matrix
variable {n : ℕ} {v : Fin n → ℝ} {J : Finset (Fin n)}

theorem onFace_dot (h : 1/2 ≤ ∑ i ∈ univ \ J, v i ^ 2) :
    1/2 ≤ (v ⬝ᵥ onFace v J)^2 := by
  have hp : 0 < massFree v J := Real.sqrt_pos.mpr (by linarith only [h])
  have he : (v ⬝ᵥ onFace v J) = ∑ i ∈ univ \ J, v i^2 / massFree v J := by
    unfold dotProduct
    rw [← sum_filter_of_ne (p := fun i => i ∉ J) (by
      intro i _ h
      by_contra hh
      simp [onFace,hh] at h)]
    rw [← sdiff_eq_filter]
    exact sum_congr rfl fun i hi => by simp [onFace,(mem_sdiff.mp hi).2,sq,mul_div_assoc]
  have hs : massFree v J ^ 2 = ∑ i ∈ univ \ J, v i ^ 2 := Real.sq_sqrt (by positivity)
  rw [he,←sum_div,←hs,sq (massFree v J),mul_div_cancel_right₀ _ hp.ne',hs]
  exact h

theorem onFace_coordinate (h : 1/2 ≤ ∑ i ∈ univ \ J, v i ^ 2) (i : Fin n) :
    onFace v J i ^ 2 ≤ 2*v i^2 := by
  unfold onFace
  split
  · simp [sq_nonneg]
  have hs : massFree v J ^ 2 = ∑ i ∈ univ \ J, v i ^ 2 := Real.sq_sqrt (by positivity)
  rw [div_pow,hs,div_le_iff₀ (by linarith only [h])]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (v i))]

end Slicing.Manuscript
end
end

@[expose] public section

/-! # §11. The auxiliary list for (66) and (67) -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Bump Height.Input Slicing.Manuscript
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def auxRows := x.smallNu.filter fun j => 1/s.d.L < x.nu j ∧ x.nu j < 1/s.d.T ∧
  1/s.d.L^2 < x.input.rho x.U j ∧ 1/2 ≤ ∑ i ∈ w.F₀, (s.d.v j i)^2

theorem auxRows_sub : x.auxRows ⊆ x.smallNu := filter_subset _ _

theorem auxRows_nu (j) (hj : j ∈ x.auxRows) : 1/s.d.L ≤ x.nu j ∧ x.nu j ≤ 1 :=
  ⟨(mem_filter.mp hj).2.1.le,(mem_filter.mp (x.auxRows_sub hj)).2.le⟩

theorem auxRows_mass (j) (hj : j ∈ x.auxRows) : 1/2 ≤ ∑ i ∈ w.F₀, (s.d.v j i)^2 :=
  (mem_filter.mp hj).2.2.2.2

def auxList (hl : 10^6 ≤ s.d.L) (hc : s.AuxColumn) : Listed s.d w.F₀ where
  S := x.auxRows
  H j := auxHeight (x.nu j)
  dir j := onFace (s.d.v j) w.J₀
  unit j hj := onFace_unit (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (x.auxRows_mass j hj)))
  support j hj i hi := by
    have he : i ∈ w.J₀ := by
      by_contra he
      exact hi (mem_sdiff.mpr ⟨mem_univ _,he⟩)
    exact ite_eq_left he
  column H i := by
    have hsub : x.auxRows.filter (fun j => auxHeight (x.nu j) = H) ⊆ s.d.frozenI :=
      (filter_subset _ _).trans (x.auxRows_sub.trans (filter_subset _ _))
    refine (sum_le_sum (fun j hj =>
      onFace_coordinate (x.auxRows_mass j (mem_filter.mp hj).1) i)).trans ?_
    rw [←mul_sum,le_div_iff₀ s.d.p_pos]
    refine le_trans ?_ (hc i)
    have ht := sum_le_sum_of_subset_of_nonneg hsub
      (f:=fun j => s.d.v j i ^ 2) (fun _ _ _ => sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left ht s.d.p_pos.le]
  minimum j hj := (auxHeight_bounds hl (x.auxRows_nu j hj).1 (x.auxRows_nu j hj).2).1
  maximum j hj := (auxHeight_bounds hl (x.auxRows_nu j hj).1 (x.auxRows_nu j hj).2).2

variable {hl : 10^6 ≤ s.d.L} {hc : s.AuxColumn}

theorem auxList_card (hl : 10^6 ≤ s.d.L) (hc : s.AuxColumn) :
    (((x.auxList hl hc).S.image (x.auxList hl hc).H).card:ℝ) ≤ 3*s.d.T :=
  auxHeight_card x.auxRows x.nu (by rw [s.hT]; exact s.q.ht) (by rw [s.hT,s.hL]; rfl)
    (zero_lt_one.trans_le s.d.L_ge) x.auxRows_nu

theorem auxList_length (hU : cov U = x.U) (j) :
    Listed.sqLength s.d U x.input.origin j = x.input.l2 x.U j := by
  simp only [Listed.sqLength,hU,l2,offset,origin,Height.Input.μ,w.g_eq,
    show s.data.d.ell = s.d.ell from rfl, show s.data.d.v = s.d.v from rfl,
    show s.data.d.ε = s.d.ε from rfl,dotProduct_add,add_assoc]

theorem auxList_eps (he : s.d.p*s.d.ε^2*s.d.L^8 ≤ 1) {j} (hj : x.nu j < 1) :
    s.d.ε^2*s.d.L^8 ≤ x.input.l2 x.U j := by
  have hp := s.d.p_pos
  have hj' : 0 < x.input.l2 x.U j := x.optimal.l2_pos j
  rw [nu,inv_eq_one_div,div_lt_iff₀ (by positivity),one_mul] at hj
  exact le_of_mul_le_mul_left (by rw [←mul_assoc];exact he.trans hj.le) hp

theorem auxList_ready (hU : cov U = x.U) (he : s.d.p*s.d.ε^2*s.d.L^8 ≤ 1) :
    (x.auxList hl hc).Auxiliary U x.input.origin := by
  intro j hj
  rw [x.auxList_length hU,hU]
  have hp := s.d.p_pos
  have hj' : 0 < x.input.l2 x.U j := x.optimal.l2_pos j
  have hL := zero_lt_one.trans_le s.d.L_ge
  have hν : 0 < x.nu j := by unfold nu; positivity
  have hu := (mem_filter.mp (x.auxRows_sub hj)).2
  refine ⟨?_,?_,onFace_dot (x.auxRows_mass j hj),x.auxList_eps he hu⟩
  · have hρ := (mem_filter.mp (show j ∈ x.auxRows from hj)).2.2.2.1
    rw [rho,div_lt_div_iff₀ (by positivity) hj',one_mul,mul_comm _ (s.d.L^2)] at hρ
    exact hρ.le
  · have ha := (auxHeight_pair hν hu.le).2
    rw [nu,inv_eq_one_div,le_div_iff₀ (by positivity)] at ha
    change 2^20*s.d.p*auxHeight (x.nu j)*x.input.l2 x.U j ≤ 1
    rw [nu, inv_eq_one_div]
    linarith only [ha]

end Slicing.Paper.Signing.Chosen
end
end
