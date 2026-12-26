module

public import Slicing.PaperFiber
public import Slicing.PaperMotionNear

@[expose] public section

/-! # §5, p. 9. Two independent uniform multipliers after clipping

The second uniform variable is (3 + ξ)/4, uniform on [1/2,1].
The small interval is estimated conditionally on the two other variables.
No assumption on the law of W is needed at ρ = 0. -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory

private theorem section_first {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (X × Y)} {c : ℝ} (hs : MeasurableSet S) (hc : 0 ≤ c)
    (h : ∀ y, μ.real {x | (x,y) ∈ S} ≤ c) : (μ.prod ν).real S ≤ c := by
  rw [← Measure.prod_swap,map_measureReal_apply measurable_swap hs]
  exact Lift.prod_section_bound (measurable_swap hs) hc h

variable {b d ρ δ u w : ℝ}

private theorem extract_score {r : ℝ} (hd : 0 ≤ d) (hu : 0 < u)
    (h : r^2+d ≤ u^2) : |r| ≤ u := by
  exact (sq_le_sq₀ (abs_nonneg _) hu.le).mp (by rw [sq_abs]; linarith only [hd,h])

private theorem xi_range (y : ℝ) :
    1/2 ≤ (3+xi y)/4 ∧ (3+xi y)/4 ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (xi_bound y)
  constructor <;> linarith only [h₁,h₂]

private theorem multiplier_interval (q : ℝ) (hw : 1/4 ≤ |w|) (hd : 0 ≤ d)
    (hδ : 0 < δ) (hu : 0 < u) :
    unif.real {x | (b+(1+δ*xi x)*w+q)^2+d ≤ u^2} ≤ 512*u/δ := by
  have ha : δ/4 ≤ |δ*w| := by
    rw [abs_mul,abs_of_pos hδ]
    linarith only [mul_le_mul_of_nonneg_left hw hδ.le]
  have hp : 0 < |δ*w| := (by positivity : 0 < δ/4).trans_le ha
  refine le_trans (measureReal_mono ?_) ((unif_interval _ (-(b+w+q)) u hp hu.le).trans ?_)
  · intro x hx
    change |δ*w*xi x - (-(b+w+q))| ≤ u
    rw [show δ*w*xi x - (-(b+w+q)) = b+(1+δ*xi x)*w+q by ring]
    exact extract_score hd hu hx
  · rw [div_le_div_iff₀ hp hδ]
    linarith only [mul_le_mul_of_nonneg_left ha hu.le,mul_pos hu hδ]

private theorem noise_interval (q : ℝ) (hw : |w| < 1/4) (hb : 2/3 ≤ |b|) (hd : 0 ≤ d)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hu : 0 < u) (hu' : u < 1/16) (x : ℝ) :
    unif.real {y | (b+(1+δ*xi x)*w+δ*((3+xi y)/4)*q)^2+d ≤ u^2} ≤ 512*u/δ := by
  by_cases hq : 1/4 ≤ |δ*q|
  · have ha : 1/16 ≤ |δ*q/4| := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
      linarith only [hq]
    have hp : 0 < |δ*q/4| := (by norm_num : (0:ℝ) < 1/16).trans_le ha
    let a := b+(1+δ*xi x)*w+3*δ*q/4
    refine le_trans (measureReal_mono ?_) ((unif_interval _ (-a) u hp hu.le).trans ?_)
    · intro y hy
      change |δ*q/4*xi y - (-a)| ≤ u
      rw [show δ*q/4*xi y - (-a) = b+(1+δ*xi x)*w+δ*((3+xi y)/4)*q by unfold a; ring]
      exact extract_score hd hu hy
    · rw [div_le_div_iff₀ hp hδ]
      linarith only [mul_le_mul_of_nonneg_left ha hu.le,
        mul_le_mul_of_nonneg_left hδ' hu.le,hu]
  · have hx : |(1+δ*xi x)*w| ≤ 5/16 := by
      have hm : |1+δ*xi x| ≤ 5/4 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one,abs_mul,abs_of_pos hδ]
        linarith only [mul_le_of_le_one_right hδ.le (xi_bound x),hδ']
      rw [abs_mul]
      exact (mul_le_mul hm hw.le (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have he : {y | (b+(1+δ*xi x)*w+δ*((3+xi y)/4)*q)^2+d ≤ u^2} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      let p := δ*((3+xi y)/4)*q
      have hp : |p| ≤ 1/4 := by
        obtain ⟨h₁,h₂⟩ := xi_range y
        rw [show p = (δ*q)*((3+xi y)/4) by unfold p; ring,abs_mul,
          abs_of_nonneg (by linarith only [h₁] : 0 ≤ (3+xi y)/4)]
        exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans (le_of_not_ge hq)
      have hv : |b+(1+δ*xi x)*w+p| ≤ u := extract_score hd hu hy
      have h₁ := abs_le.mp hx
      have h₂ := abs_le.mp hp
      have h₃ := abs_le.mp hv
      rcases le_abs.mp hb with h|h <;> linarith only [h,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hu']
    rw [he,measureReal_empty]
    positivity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ}

private theorem rho_interval (a y : ℝ) (hd : 0 ≤ d) (hr : 0 ≤ ρ) (hr' : 1/4 ≤ ρ)
    (hδ : 0 < δ) (h : 0 < ρ → ∀ b' v : ℝ, 0 < v →
      P.real {g | |W g-b'| ≤ v*Real.sqrt ρ} ≤ 64*v) (hu : 0 < u) :
    P.real {g | (a+δ*((3+xi y)/4)*W g)^2+d ≤ u^2} ≤ 512*u/δ := by
  let c := δ*((3+xi y)/4)
  have hρ : 1/2 ≤ Real.sqrt ρ := by
    rw [Real.le_sqrt (by norm_num) hr]
    linarith only [hr']
  have hc : δ/2 ≤ c := by
    unfold c
    linarith only [mul_le_mul_of_nonneg_left (xi_range y).1 hδ.le]
  have hp : 0 < c := (half_pos hδ).trans_le hc
  have hv := h ((by norm_num : (0:ℝ) < 1/4).trans_le hr') (-a/c)
    (4*u/δ) (by positivity)
  refine le_trans (measureReal_mono ?_) (hv.trans ?_)
  · intro g hg
    change |W g - -a/c| ≤ 4*u/δ*Real.sqrt ρ
    rw [show W g - -a/c = (a+c*W g)/c by field_simp; ring,abs_div,abs_of_pos hp]
    have hx : |a+c*W g| ≤ u := extract_score hd hu hg
    refine (div_le_div_of_nonneg_right hx hp.le).trans ?_
    calc
      _ ≤ u/(δ/2) := div_le_div_of_nonneg_left hu.le (half_pos hδ) hc
      _ = 4*u/δ*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hρ (by positivity)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hu]) hδ.le

theorem smooth_interval (w : ℝ) (hW : Measurable W)
    (he : b^2+d+ρ = 1) (hd : 0 ≤ d) (hr : 0 ≤ ρ) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (h : 0 < ρ → ∀ b' u : ℝ, 0 < u → P.real {g | |W g-b'| ≤ u*Real.sqrt ρ} ≤ 64*u)
    (hu : 0 < u) :
    ((unif.prod unif).prod P).real
      {z | (b+(1+δ*xi z.1.1)*w+δ*((3+xi z.1.2)/4)*W z.2)^2+d ≤ u^2} ≤
        512*u/δ := by
  let S := {z : (ℝ × ℝ) × Ω |
    (b+(1+δ*xi z.1.1)*w+δ*((3+xi z.1.2)/4)*W z.2)^2+d ≤ u^2}
  have hm : MeasurableSet S := by
    have hξ := xi_continuous.measurable
    exact measurableSet_le (by fun_prop) measurable_const
  have hc : 0 ≤ 512*u/δ := by positivity
  change ((unif.prod unif).prod P).real S ≤ _
  rcases le_or_gt (1/16) u with ht | ht
  · exact measureReal_le_one.trans ((le_div_iff₀ hδ).mpr (by linarith only [ht,hδ']))
  rcases le_or_gt (1/4) d with ha | ha
  · have hem : S = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun z hz => ?_
      let t := b+(1+δ*xi z.1.1)*w+δ*((3+xi z.1.2)/4)*W z.2
      change t^2+d ≤ u^2 at hz
      linarith only [ha,hz,sq_nonneg t,
        pow_le_pow_left₀ hu.le ht.le 2]
    rw [hem,measureReal_empty]
    exact hc
  rcases le_or_gt (1/4) ρ with hρ | hρ
  · exact Lift.prod_section_bound hm hc fun z =>
      rho_interval (b+(1+δ*xi z.1)*w) z.2 hd hr hρ hδ h hu
  refine section_first hm hc fun g => ?_
  have hs : MeasurableSet {v | (v,g) ∈ S} := (measurable_id.prodMk measurable_const) hm
  rcases le_or_gt (1/4) |w| with hw | hw
  · exact section_first hs hc fun y => multiplier_interval (δ*((3+xi y)/4)*W g) hw hd hδ hu
  have hb : 2/3 ≤ |b| := by
    rw [← sq_le_sq₀ (by norm_num) (abs_nonneg b),sq_abs]
    linarith only [he,ha,hρ]
  exact Lift.prod_section_bound hs hc fun x => noise_interval (W g) hw hb hd hδ hδ' hu ht x

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, page 9. Smoothing after clipping

At scale δ, the positive part of log δ − (log A)/2 has an exponential
tail. Multiplying its expectation by two and adding −2 log δ bounds
the negative part of log A.
-/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : Ω → ℝ} {δ L : ℝ}

theorem neg_log_interval (hA : Measurable A) (ha : ∀ z, 0 ≤ A z)
    (hd : 0 < δ) (hd1 : δ ≤ 1)
    (h : ∀ u : ℝ, 0 < u → P.real {z | A z ≤ u^2} ≤ 512*u/δ) :
    Integrable (fun z => max (-Real.log (A z)) 0) P ∧
    (∫ z, max (-Real.log (A z)) 0 ∂P) ≤ 1024 - 2*Real.log δ := by
  let X := fun z => max (Real.log δ - Real.log (A z)/2) 0
  have hm : Measurable X := by unfold X; fun_prop
  have ht (t : ℝ) (hp : 0 < t) : P.real {z | t < X z} ≤ 512*Real.exp (-t) := by
    refine (measureReal_mono ?_).trans ((h (Real.exp (-t)*δ) (by positivity)).trans_eq ?_)
    · intro z hz
      change A z ≤ (Real.exp (-t)*δ)^2
      rcases (ha z).eq_or_lt with h₀|h₁
      · rw [← h₀]
        positivity
      have hl := (lt_max_iff.mp hz).resolve_right hp.not_gt
      calc
        A z = Real.exp (Real.log (A z)) := (Real.exp_log h₁).symm
        _ ≤ Real.exp ((-t + Real.log δ) + (-t + Real.log δ)) :=
          Real.exp_le_exp.mpr (by linarith only [hl])
        _ = _ := by rw [Real.exp_add,Real.exp_add,Real.exp_log hd,sq]
    · rw [← mul_assoc, mul_div_cancel_right₀ _ hd.ne']
  obtain ⟨hi,he⟩ := exp_tail_mean hm (fun _ => le_max_right _ _) (by norm_num : (0:ℝ) ≤ 512) ht
  have hl (z : Ω) : max (-Real.log (A z)) 0 ≤ 2*X z - 2*Real.log δ := by
    have h₁ : Real.log δ - Real.log (A z)/2 ≤ X z := le_max_left _ _
    have h₂ : 0 ≤ X z := le_max_right _ _
    exact max_le (by linarith only [h₁]) (by linarith only [h₂,Real.log_nonpos hd.le hd1])
  have hd' := (hi.const_mul 2).sub (integrable_const (μ := P) (2*Real.log δ))
  have hf : Integrable (fun z => max (-Real.log (A z)) 0) P := by
    refine hd'.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact hl z
  refine ⟨hf,(integral_mono hf hd' hl).trans ?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  linarith only [he]


theorem smooth_scale (hL : 2 ≤ L) : 0 < (L⁻¹)^120 ∧ (L⁻¹)^120 ≤ 1/4 := by
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hi : L⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hL
  refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) hi _).trans ?_⟩
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (by norm_num : (2:ℕ) ≤ 120)
  exact hp.trans (by norm_num)

theorem neg_log_scale (hA : Measurable A) (ha : ∀ z, 0 ≤ A z) (hL : 2 ≤ L)
    (h : ∀ u : ℝ, 0 < u → P.real {z | A z ≤ u^2} ≤ 512*u/(L⁻¹)^120) :
    Integrable (fun z => max (-Real.log (A z)) 0) P ∧
    (∫ z, max (-Real.log (A z)) 0 ∂P) ≤ 2288 * Real.log L := by
  obtain ⟨hd,hq⟩ := smooth_scale hL
  obtain ⟨hi,he⟩ := neg_log_interval hA ha hd (hq.trans (by norm_num)) h
  refine ⟨hi,he.trans ?_⟩
  have hl := (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)).trans
    (Real.log_le_log (by norm_num) hL)
  rw [Real.log_pow,Real.log_inv]
  norm_num at hl ⊢
  linarith only [hl]


/-- The squared score after the two independent uniform multipliers.
The original clipped score enters only through the scalar w. -/
def smoothA (W : Ω → ℝ) (b d δ w : ℝ) (z : (ℝ × ℝ) × Ω) :=
  (b + (1+δ*xi z.1.1)*w + δ*((3+xi z.1.2)/4)*W z.2)^2 + d

theorem smoothA_measurable {W : Ω → ℝ} (hW : Measurable W) (b d δ w : ℝ) :
    Measurable (smoothA W b d δ w) := by
  have hm := xi_continuous.measurable
  unfold smoothA
  fun_prop

private theorem product_nonneg {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ}
    [IsFiniteMeasure Q] {f : Θ × Ω → ℝ} {C : ℝ} (hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (h : ∀ y, Integrable (fun z => f (y,z)) P ∧ (∫ z, f (y,z) ∂P) ≤ C) :
    Integrable f (Q.prod P) ∧ (∫ x, f x ∂Q.prod P) ≤ Q.real Set.univ * C := by
  have hi : Integrable f (Q.prod P) := by
    have hm' : AEStronglyMeasurable f (Q.prod P) := hm.aestronglyMeasurable
    refine (integrable_prod_iff hm').mpr ⟨ae_of_all _ fun y => (h y).1,
      Integrable.of_bound hm'.norm.integral_prod_right' C (ae_of_all _ fun y => ?_)⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
    exact (h y).2
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  exact (integral_mono hi.integral_prod_left (integrable_const C) (fun y => (h y).2)).trans_eq
    (by rw [integral_const,smul_eq_mul])


variable {W : Ω → ℝ} {b d ρ : ℝ}

theorem smooth_log_delta (w : ℝ) (hW : Measurable W)
    (he : b^2 + d + ρ = 1) (hd : 0 ≤ d) (hr : 0 ≤ ρ) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (h : 0 < ρ → ∀ c u : ℝ, 0 < u → P.real {g | |W g-c| ≤ u*Real.sqrt ρ} ≤ 64*u) :
    Integrable (fun z => max (-Real.log (smoothA W b d δ w z)) 0) ((unif.prod unif).prod P) ∧
    (∫ z, max (-Real.log (smoothA W b d δ w z)) 0 ∂(unif.prod unif).prod P) ≤
      1024 - 2*Real.log δ :=
  neg_log_interval (smoothA_measurable hW _ _ _ _) (fun _ => add_nonneg (sq_nonneg _) hd)
    hδ (hδ'.trans (by norm_num)) (fun _ hu => smooth_interval w hW he hd hr hδ hδ' h hu)

theorem smooth_log (w : ℝ) (hW : Measurable W)
    (he : b^2 + d + ρ = 1) (hd : 0 ≤ d) (hr : 0 ≤ ρ) (hL : 2 ≤ L)
    (h : 0 < ρ → ∀ c u : ℝ, 0 < u → P.real {g | |W g-c| ≤ u*Real.sqrt ρ} ≤ 64*u) :
    Integrable (fun z => max (-Real.log (smoothA W b d ((L⁻¹)^120) w z)) 0)
      ((unif.prod unif).prod P) ∧
    (∫ z, max (-Real.log (smoothA W b d ((L⁻¹)^120) w z)) 0 ∂(unif.prod unif).prod P) ≤
      2288 * Real.log L := by
  obtain ⟨hδ,hδ'⟩ := smooth_scale hL
  exact neg_log_scale (smoothA_measurable hW _ _ _ _) (fun _ => add_nonneg (sq_nonneg _) hd)
    hL (fun _ hu => smooth_interval w hW he hd hr hδ hδ' h hu)

/-- Independence allows the original experiment to be restricted to an
arbitrary event. Its probability multiplies the bound on the integral. -/
theorem smooth_log_independent {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ)
    [IsFiniteMeasure Q] {w : Θ → ℝ} (hw : Measurable w) (hW : Measurable W)
    (he : b^2 + d + ρ = 1) (hd : 0 ≤ d) (hr : 0 ≤ ρ) (hL : 2 ≤ L)
    (h : 0 < ρ → ∀ c u : ℝ, 0 < u → P.real {g | |W g-c| ≤ u*Real.sqrt ρ} ≤ 64*u) :
    let f := fun z : Θ × (ℝ × ℝ) × Ω =>
      max (-Real.log (smoothA W b d ((L⁻¹)^120) (w z.1) z.2)) 0
    let μ := Q.prod ((unif.prod unif).prod P)
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤ Q.real Set.univ * (2288 * Real.log L) := by
  intro f μ
  have hm : Measurable f := by
    have hx := xi_continuous.measurable
    unfold f smoothA
    fun_prop
  exact product_nonneg hm (fun _ => le_max_right _ _)
    (fun y => smooth_log (w y) hW he hd hr hL h)

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5.1, page 11. The original horizontal motion through adaptive jumps

Subtracting the extra motion from the full displacement cancels the
right block of the common Gaussian sample. The remaining covariance
rate is the original one at every step. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Finset Slicing.Frame Clip
open Slicing.Body (law)
variable {α Ω : Type} {n k r t : ℕ}

def History.base (a : History α n r) (D : Fin n → ℝ) (ω : α) :=
  a.X ω - D - a.Z ω

theorem cov_right_zero (U : Rows n t) (r : ℕ) :
    cov (combine U (0 : Rows n r)) = cov U := by
  have hz : cov (0 : Rows n r) = 0 := by ext; simp [cov]
  rw [cov_combine,hz,add_zero]

theorem History.base_across [MeasurableSpace Ω] {P : Measure Ω} (a : History α n r)
    (U : Rows n t) (b : Driver P) (l h m : ℝ) (D : Fin n → ℝ)
    (z : α × Ω × (Fin (t+r) → ℝ)) :
    (a.across U b l h m).base D z =
      b.nextX (combine U (0 : Rows n r)) l h m (a.y z.1) (a.base D z.1) z.2 := by
  simp only [base,across,Driver.nextX]
  split
  · have hz (k : ℕ) (g : Fin k → ℝ) : vector (0 : Rows n k) g = 0 := by
      ext
      simp [vector,gaussian]
    simp only [Driver.displacement,horizontal,vector_combine,hz,zero_add,add_zero,smul_add]
    funext i
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  · rfl

namespace Trip
variable {d : LogData n k} {U : Rows n t} {D v : Fin n → ℝ} {F : Finset (Fin n)}
  {m h l : ℝ} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {a : History α n r} {j : ℕ}

private structure BaseMoment (a : History α n r) (μ : Measure α) (U : Rows n t)
    (D v : Fin n → ℝ) (m h : ℝ) : Prop where
  my : Measurable a.y
  mb : Measurable (a.base D)
  boundary : ∀ᵐ ω ∂μ, a.y ω = h ∨ a.y ω = m
  iy : Integrable a.y μ
  height : (∫ ω, a.y ω ∂μ) = 1
  ip : Integrable (fun ω => potential m (a.y ω) (v ⬝ᵥ a.base D ω) (quad (cov U) v)) μ
  mean : (∫ ω, potential m (a.y ω) (v ⬝ᵥ a.base D ω) (quad (cov U) v) ∂μ) =
    (1*(m-1)+1/m)*quad (cov U) v

private theorem BaseMoment.across (ha : BaseMoment a μ U D v m h) [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (b : Driver P)
    (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) :
    BaseMoment (a.across U b l h m) (μ.prod (P.prod (law (t+r)))) U D v m l := by
  let V := fun _ : α => combine U (0 : Rows n r)
  have hV : Measurable V := measurable_const
  have he (y : ℝ) (X : Fin n → ℝ) (Q : Cov n) :
      weighted (fun _ : Fin 1 => v) (fun _ => 1) m y X Q =
        potential m y (v ⬝ᵥ X) (quad Q v) := by simp [weighted]
  have hp := b.across_weighted (fun _ : Fin 1 => v) (fun _ => 1)
    (fun _ => zero_lt_one) hl hlh hhm ha.my hV ha.mb ha.boundary
    (by simp only [V,cov_right_zero,he]; exact ha.ip)
  simp only [V,cov_right_zero,he] at hp
  have hy := b.across_height (r:=t+r) hl hlh hhm ha.my ha.boundary
  have hb : (a.across U b l h m).base D =
      fun z => b.nextX (V z.1) l h m (a.y z.1) (a.base D z.1) z.2 :=
    funext (a.base_across U b l h m D)
  refine ⟨b.meas_nextY l h m (ha.my.comp measurable_fst) measurable_snd.fst,?_,
    b.across_mean_boundary (r:=t+r) hlh hhm ha.my ha.boundary,
    hy.1,hy.2.trans ha.height,?_,?_⟩
  · rw [hb]
    exact b.meas_nextX l h m (hV.comp measurable_fst) (ha.my.comp measurable_fst)
      (ha.mb.comp measurable_fst) measurable_snd
  · rw [hb]
    exact hp.1
  · rw [hb]
    exact hp.2.trans ha.mean

private theorem baseMoment (ha : Trip d U D F m μ a h j) (v : Fin n → ℝ) :
    BaseMoment a μ U D v m h := by
  induction ha with
  | start =>
    refine ⟨measurable_const,by change Measurable (fun _ : Unit => D - D - (0 : Fin n → ℝ)); exact measurable_const,ae_of_all _ (fun _ => Or.inl rfl),
      integrable_const _,?_,?_,?_⟩
    all_goals simp [History.start,History.base,potential]
  | across _ b hl hlh hhm ih => exact ih.across b hl hlh hhm
  | insert _ _ _ _ _ ih =>
    exact ⟨ih.my,ih.mb,ih.boundary,ih.iy,ih.height,ih.ip,ih.mean⟩

theorem base_meas (ha : Trip d U D F m μ a h j) :
    Measurable (a.base D) := (ha.baseMoment 0).mb

theorem base_y_meas (ha : Trip d U D F m μ a h j) :
    Measurable a.y := (ha.baseMoment 0).my

theorem base_boundary (ha : Trip d U D F m μ a h j) :
    ∀ᵐ ω ∂μ, a.y ω = h ∨ a.y ω = m := (ha.baseMoment 0).boundary

theorem base_height (ha : Trip d U D F m μ a h j) :
    Integrable a.y μ ∧ (∫ ω, a.y ω ∂μ) = 1 :=
  ⟨(ha.baseMoment 0).iy,(ha.baseMoment 0).height⟩

theorem base_potential (ha : Trip d U D F m μ a h j) (v : Fin n → ℝ) :
    Integrable (fun ω => (v ⬝ᵥ a.base D ω)^2 +
      (a.y ω*(m-a.y ω)+a.y ω/m)*quad (cov U) v) μ ∧
    (∫ ω, (v ⬝ᵥ a.base D ω)^2 + (a.y ω*(m-a.y ω)+a.y ω/m)*quad (cov U) v ∂μ) =
      (1*(m-1)+1/m)*quad (cov U) v :=
  ⟨(ha.baseMoment v).ip,(ha.baseMoment v).mean⟩

theorem base_terminal (ha : Trip d U D F m μ a 0 j) (v : Fin n → ℝ) :
    Integrable (fun ω => (v ⬝ᵥ a.base D ω)^2) μ ∧
      (∫ ω, (v ⬝ᵥ a.base D ω)^2 ∂μ) = (m-1)*quad (cov U) v := by
  obtain ⟨hi,hmean⟩ := ha.base_potential v
  have he : (fun ω => (v ⬝ᵥ a.base D ω)^2 +
        (a.y ω*(m-a.y ω)+a.y ω/m)*quad (cov U) v) =ᵐ[μ]
      (fun ω => (v ⬝ᵥ a.base D ω)^2 + a.y ω/m*quad (cov U) v) := by
    filter_upwards [ha.base_boundary] with ω hω
    rcases hω with hω|hω <;> simp [hω]
  have hy := (ha.base_height.1.div_const m).mul_const (quad (cov U) v)
  have hv : Integrable (fun ω => (v ⬝ᵥ a.base D ω)^2) μ :=
    ((hi.congr he).sub hy).congr (ae_of_all _ fun ω => add_sub_cancel_right _ _)
  rw [integral_congr_ae he,integral_add hv hy,integral_mul_const,integral_div,ha.base_height.2]
    at hmean
  exact ⟨hv,by linarith only [hmean]⟩

end Trip
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. The clipping error of the original motion through adaptive jumps

Unlike the additional covariance, the rate of the original motion stays
fixed. Thus the tilted estimate applies at the row's own rate, including
for histories in which subsequent extra factors depend on the past. -/
noncomputable section
namespace Slicing.Paper.Motion.Trip
open MeasureTheory Matrix Finset Slicing.Frame Clip
open Slicing.Body (law)
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {n t r k j : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
    {F : Finset (Fin n)} {l h m q L R : ℝ} {a : History α n r}

theorem height_le_one (ha : Trip d U D F m μ a h j) : h ≤ 1 := by
  induction ha with
  | start => exact le_rfl
  | across _ _ _ hlh _ ih => exact hlh.le.trans ih
  | insert _ _ _ _ _ ih => exact ih

private theorem base_tilt_across (ha : Trip d U D F m μ a h j) (v : Fin n → ℝ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) (hq : 0 < q)
    (ht : Tilted μ a.y (fun ω => v ⬝ᵥ a.base D ω) (fun _ => quad (cov U) v) q) :
    Tilted (μ.prod (P.prod (law (t+r)))) (a.across U b l h m).y
      (fun z => v ⬝ᵥ (a.across U b l h m).base D z) (fun _ => quad (cov U) v) q := by
  have hg : 1/2 ≤ m-l := by linarith only [ha.height_le_one,hlh,hm]
  let V := combine U (0 : Rows n r)
  have hh := ht.across b (V:=fun _ => V) v measurable_const
    (fun _ => by rw [show cov V = cov U from cov_right_zero _ _]) ha.base_y_meas
    ha.base_boundary hl hlh hhm hm' hg hq
  have he (z : α × Ω × (Fin (t+r) → ℝ)) :
      v ⬝ᵥ (a.across U b l h m).base D z =
        b.stepZ V v l h m (a.y z.1) (v ⬝ᵥ a.base D z.1) z.2 := by
    rw [a.base_across]
    unfold Driver.stepZ Driver.nextX V
    split
    · exact dotProduct_add _ _ _
    · rfl
  simp_rw [he]
  exact hh

theorem base_tilted (ha : Trip d U D F m μ a h j) (v : Fin n → ℝ)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) (hq : 0 < q) :
    Tilted μ a.y (fun ω => v ⬝ᵥ a.base D ω) (fun _ => quad (cov U) v) q := by
  induction ha with
  | start =>
    simp only [History.start,History.base,sub_self,dotProduct_zero]
    refine ⟨measurable_const,measurable_const,integrable_const _,integrable_const _,
      integrable_const _,?_⟩
    simp [tilt]
  | across old b hl hlh hhm ih => exact old.base_tilt_across v b hl hlh hhm hm hm' hq ih
  | insert _ _ _ _ _ ih => exact ih

theorem base_clip (ha : Trip d U D F m μ a 0 j) (v : Fin n → ℝ)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) (hL : 100 ≤ L)
    (hR : 1000*(30*Real.log L)*Real.sqrt (quad (cov U) v) ≤ R) :
    Integrable (fun ω => (max (-R) (min R (v ⬝ᵥ a.base D ω)) - v ⬝ᵥ a.base D ω)^2) μ ∧
    (∫ ω, (max (-R) (min R (v ⬝ᵥ a.base D ω)) - v ⬝ᵥ a.base D ω)^2 ∂μ) ≤
      (L⁻¹)^250*quad (cov U) v := by
  obtain ⟨hi,he⟩ := ha.base_terminal v
  rcases (quad_nn (factor_psd U) v).eq_or_lt with hz|hq
  · simp only [← hz,Real.sqrt_zero,mul_zero] at he hR ⊢
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp he
    have h0 : 0 ≤ R := hR
    have hc : (fun ω => (max (-R) (min R (v ⬝ᵥ a.base D ω)) - v ⬝ᵥ a.base D ω)^2)
        =ᵐ[μ] fun _ => (0:ℝ) := by
      filter_upwards [hae] with ω hω
      have hx : v ⬝ᵥ a.base D ω = 0 := sq_eq_zero_iff.mp hω
      simp [hx,min_eq_right h0,max_eq_right (neg_nonpos.mpr h0)]
    exact ⟨(integrable_const _).congr hc.symm,le_of_eq ((integral_congr_ae hc).trans (integral_zero _ _))⟩
  have ht := ha.base_tilted v hm hm' hq
  have hy : ∀ᵐ ω ∂μ, 0 ≤ a.y ω ∧ a.y ω ≤ 2 := by
    filter_upwards [ha.base_boundary] with ω hω
    rcases hω with hω|hω <;> constructor <;> linarith only [hω,hm,hm']
  have hb := ht.cosh hy
  simp only [le_refl,Set.ofPred_true,Set.indicator_univ] at hb
  refine cosh_clipping_error ht.mx hq hb.1 (hb.2.trans ?_) hL hR
  rw [he,div_le_iff₀ hq]
  linarith only [mul_le_mul_of_nonneg_right hm' hq.le]

end Slicing.Paper.Motion.Trip
end
end

@[expose] public section

/-! # Scalar clipping comparison from §5.1
Continue the logarithm by its tangent below the squared threshold.
An algebraic identity gives a uniform Lipschitz estimate for the slope
after substituting the squared score. -/
noncomputable section
namespace Slicing.Exit
variable {s d : ℝ}

def tangentLog (s v : ℝ) :=
  if s^2 ≤ v then Real.log v else Real.log (s^2) + (v-s^2)/s^2

def tangentSlope (s d x : ℝ) := 2*x / max (s^2) (x^2+d)

private theorem log_tangent {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    Real.log v ≤ Real.log t + (v-t)/t := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv ht)
  rw [Real.log_div hv.ne' ht.ne',← div_self ht.ne',← sub_div] at h
  linarith only [h]

theorem tangentLog_bounds (hs : 0 < s) {v : ℝ} (hv : 0 < v) :
    Real.log v ≤ tangentLog s v ∧
    tangentLog s v ≤ Real.log v + max 0 (Real.log (s^2/v)) := by
  rw [tangentLog,Real.log_div (pow_ne_zero 2 hs.ne') hv.ne']
  split
  · exact ⟨le_rfl,le_add_of_nonneg_right (le_max_left _ _)⟩
  next h =>
    refine ⟨log_tangent hv (by positivity),?_⟩
    have h' := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h)) (sq_nonneg s)
    linarith only [h',le_max_right (0:ℝ) (Real.log (s^2)-Real.log v)]

private theorem tangent_upper (hs : 0 < s) (v t : ℝ) (ht : s^2 ≤ t) :
    tangentLog s v ≤ Real.log t + (v-t)/t := by
  have ht' := (sq_pos_of_pos hs).trans_le ht
  rw [tangentLog]
  split
  next h => exact log_tangent ((sq_pos_of_pos hs).trans_le h) ht'
  next h =>
    have e := (div_le_div_iff₀ (sq_pos_of_pos hs) ht').mpr
      (mul_le_mul_of_nonpos_left ht (sub_nonpos.mpr (le_of_not_ge h)))
    rw [show v-t=(s^2-t)+(v-s^2) by ring,add_div]
    exact add_le_add (log_tangent (sq_pos_of_pos hs) ht') e |>.trans_eq (by ring)

theorem tangentLog_increment (hs : 0 < s) (v w : ℝ) :
    tangentLog s v - tangentLog s w ≤ (v-w) / max (s^2) w := by
  have h := tangent_upper hs v _ (le_max_left (s^2) w)
  conv_lhs => rhs; unfold tangentLog
  split
  next hw =>
    rw [max_eq_right hw] at h ⊢
    linarith only [h]
  next hw =>
    rw [max_eq_left (le_of_not_ge hw)] at h ⊢
    rw [show v-w = (v-s^2)-(w-s^2) by ring, sub_div (v-s^2) (w-s^2)]
    linarith only [h]

private theorem slope_right (hs : 0 < s) (hd : 0 ≤ d) (x y : ℝ)
    (h : max (s^2) (y^2+d) ≤ max (s^2) (x^2+d)) :
    |tangentSlope s d x - tangentSlope s d y| ≤ 2/s^2 * |x-y| := by
  let A := max (s^2) (x^2+d)
  let B := max (s^2) (y^2+d)
  have ha : s^2 ≤ A := le_max_left _ _
  have hb : s^2 ≤ B := le_max_left _ _
  have hap := (sq_pos_of_pos hs).trans_le ha
  have hbp := (sq_pos_of_pos hs).trans_le hb
  have hc : 0 ≤ (A-B)*(x^2*(A+B) - 2*A*x*y) := by
    rcases h.eq_or_lt with hh|hh
    · rw [show A=B from hh.symm,sub_self,zero_mul]
    have hx : A = x^2+d := max_eq_right (by
      have : s^2 < max (s^2) (x^2+d) := hb.trans_lt hh
      exact (lt_max_iff.mp this).resolve_left (lt_irrefl _) |>.le)
    have hy : y^2+d ≤ B := le_max_right _ _
    have hf : y^2 ≤ x^2 := by linarith only [hy,hx,show B < A from hh]
    have hg : A*y^2 ≤ B*x^2 := by
      rw [hx]
      nlinarith only [mul_le_mul_of_nonneg_right hy (sq_nonneg x),
        mul_le_mul_of_nonneg_right hf hd]
    exact mul_nonneg (sub_nonneg.mpr h)
      (by nlinarith only [hg,mul_nonneg hap.le (sq_nonneg (x-y))])
  have hu : |x*B-y*A| ≤ A*|x-y| := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs]
    linarith only [hc]
  change |2*x/A - 2*y/B| ≤ _
  rw [div_sub_div _ _ hap.ne' hbp.ne',show 2*x*B-A*(2*y) = 2*(x*B-y*A) by ring,
    abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (mul_pos hap hbp)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
    (mul_pos hap hbp).le).trans ?_
  rw [show 2*(A*|x-y|)/(A*B) = 2/B*|x-y| by field_simp]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hs) hb) (abs_nonneg _)

theorem tangentSlope_lip (hs : 0 < s) (hd : 0 ≤ d) (x y : ℝ) :
    |tangentSlope s d x - tangentSlope s d y| ≤ 2/s^2 * |x-y| := by
  rcases le_total (max (s^2) (y^2+d)) (max (s^2) (x^2+d)) with h|h
  · exact slope_right hs hd x y h
  rw [abs_sub_comm,abs_sub_comm x y]
  exact slope_right hs hd y x h

private theorem tangent_step (hs : 0 < s) (d x e : ℝ) :
    tangentLog s ((x+e)^2+d) - tangentLog s (x^2+d) ≤
      tangentSlope s d x * e + 1/s^2 * e^2 := by
  refine (tangentLog_increment hs _ _).trans ?_
  unfold tangentSlope
  rw [show (x+e)^2+d-(x^2+d) = 2*x*e+e^2 by ring,add_div,← div_mul_eq_mul_div]
  apply add_le_add le_rfl
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hs) (le_max_left _ _)

/-- The absolute Taylor remainder for K(x) = H(x²+d) is at most
3 e²/s², uniformly across both junctions of the tangent extension. -/
theorem tangent_taylor (hs : 0 < s) (hd : 0 ≤ d) (x e : ℝ) :
    |tangentLog s ((x+e)^2+d) - tangentLog s (x^2+d) - tangentSlope s d x * e| ≤
      3/s^2 * e^2 := by
  rw [abs_le]
  constructor
  · have h := tangent_step hs d (x+e) (-e)
    rw [add_neg_cancel_right,neg_sq] at h
    have he : -(2/s^2 * e^2) ≤ (tangentSlope s d (x+e) - tangentSlope s d x)*e := by
      apply (abs_le.mp _).1
      rw [abs_mul,← sq_abs e, sq |e|, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by
        simpa only [add_sub_cancel_left] using tangentSlope_lip hs hd (x+e) x) (abs_nonneg e)
    rw [show (3:ℝ)/s^2 = 1/s^2 + 2/s^2 by ring]
    linarith only [he,h]
  · have h : (1:ℝ)/s^2 ≤ 3/s^2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg e),tangent_step hs d x e]

private theorem base_slope {ρ b : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hb : |b| ≤ 1) (hρ : b^2+d = 1+ρ) :
    |tangentSlope s d b - 2*b| ≤ 2/s^2 * |ρ| := by
  let A := max (s^2) (b^2+d)
  have hlo : s^2 ≤ A := le_max_left _ _
  have ha := (sq_pos_of_pos hs).trans_le hlo
  have h : |1-A| ≤ |ρ| := by
    apply abs_le.mpr
    have h₁ : A ≤ 1 + |ρ| := max_le (by nlinarith [abs_nonneg ρ]) (by
      rw [hρ]; exact add_le_add le_rfl (le_abs_self _))
    have h₂ : 1 + ρ ≤ A := hρ ▸ le_max_right _ _
    constructor <;> linarith only [h₁,h₂,neg_le_abs ρ]
  change |2*b/A - 2*b| ≤ _
  rw [show 2*b/A - 2*b = 2*b*(1-A)/A by field_simp,abs_div,abs_mul,abs_mul,
    abs_of_pos ha,abs_of_pos (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * |b| * |1-A|) (sq_pos_of_pos hs) hlo).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul
    (by linarith only [hb]) h (abs_nonneg _) (by norm_num)) (sq_nonneg _)

/-- The logarithms before and after clipping. The affine term disappears
after averaging centered errors. Only the output score needs a tail bound. -/
theorem tangent_loss {b w e ρ : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hd : 0 ≤ d)
    (hb : |b| ≤ 1) (hρ : b^2+d = 1+ρ)
    (hi : 0 < (b+w)^2+d) (ho : 0 < (b+w+e)^2+d) :
    Real.log ((b+w)^2+d) - Real.log ((b+w+e)^2+d) ≤
      -2*b*e + 3/s^2 * (|w| + |e| + |ρ|) * |e| +
        max 0 (Real.log (s^2/((b+w+e)^2+d))) := by
  have h : |tangentSlope s d (b+w) - 2*b| ≤ 2/s^2 * (|w| + |ρ|) := by
    rw [mul_add]
    apply (abs_sub_le _ (tangentSlope s d b) _).trans
    exact add_le_add (by simpa only [add_sub_cancel_left] using tangentSlope_lip hs hd (b+w) b)
      (base_slope hs hs' hb hρ)
  have h₁ : -(2/s^2 * (|w| + |ρ|) * |e|) ≤ (tangentSlope s d (b+w) - 2*b)*e := by
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have h₂ := (abs_le.mp (tangent_taylor hs hd (b+w) e)).1
  have h₃ : 2/s^2 * (|w| + |ρ|) * |e| ≤ 3/s^2 * (|w| + |ρ|) * |e| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)) (by positivity)) (abs_nonneg _)
  rw [← sq_abs e] at h₂
  linarith only [(tangentLog_bounds hs hi).1,(tangentLog_bounds hs ho).2,h₁,h₂,h₃]

end Slicing.Exit
end
end

@[expose] public section

/-! # §5.1, page 12. The logarithmic error with an adaptive terminal rate

The coefficient of the linear error is deterministic. The remaining
quadratic estimate only requires the first moment of each variance.
-/
noncomputable section
namespace Slicing.Paper.Clip
open Slicing.Exit

variable {s b q d c δ : ℝ}

private theorem base (hs : 0 < s) (hs' : s ≤ 1)
    (hb : b^2+d+q = 1) (hd : 0 ≤ d) (hq : 0 ≤ q) (hc : 0 ≤ c) :
    |tangentSlope s (d+c) b - 2*b| ≤ 2/s^2 * Real.sqrt (q+c) := by
  have hn : 0 ≤ q+c := by positivity
  have hbb : |b| ≤ 1 := abs_le_of_sq_le_sq (by linarith only [hb,hd,hq]) zero_le_one
  let A := max (s^2) (b^2+(d+c))
  have hlo : s^2 ≤ A := le_max_left _ _
  have ha := (sq_pos_of_pos hs).trans_le hlo
  have h1 := pow_le_one₀ hs.le hs' (n := 2)
  have h2 : |1-A|/A ≤ Real.sqrt (q+c)/s^2 := by
    rcases le_total (q+c) 1 with h|h
    · have hh : q+c ≤ Real.sqrt (q+c) := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [Real.sq_sqrt hn]
        nlinarith only [hn,h]
      have he : |1-A| ≤ q+c := by
        have h₁ : A ≤ 1+q+c := max_le (by linarith) (by linarith)
        have h₂ : b^2+(d+c) ≤ A := le_max_right _ _
        rw [abs_le]
        constructor <;> linarith
      exact (div_le_div_of_nonneg_right (he.trans hh) ha.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hlo)
    · have h3 : 1 ≤ Real.sqrt (q+c) := Real.one_le_sqrt.mpr h
      rcases le_total A 1 with h'|h'
      · have he : |1-A| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr h')]; linarith
        exact (div_le_div_of_nonneg_right (he.trans h3) ha.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hlo)
      · have he : |1-A| ≤ A := by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h')]; linarith
        exact ((div_le_one ha).mpr he).trans ((one_le_div (by positivity)).mpr (h1.trans h3))
  change |2*b/A - 2*b| ≤ _
  rw [show 2*b/A - 2*b = 2*b*((1-A)/A) by field_simp,
    abs_mul,abs_div,abs_of_pos ha]
  have h3 : |2*b| ≤ 2 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  exact (mul_le_mul h3 h2 (by positivity) (by norm_num)).trans_eq (by ring)

private theorem young (hδ : 0 < δ) (x e : ℝ) :
    2*x*e ≤ δ*x^2 + e^2/δ := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hδ]
  linarith only [sq_nonneg (δ*x-e)]

set_option maxHeartbeats 500000 in
theorem log_move (hs : 0 < s) (hs' : s ≤ 1)
    (hb : b^2+d+q = 1) (hd : 0 < d) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (w e : ℝ) :
    Real.log ((b+w)^2+(d+c)) - Real.log ((b+w+e)^2+(d+c)) ≤
      -2*b*e + (δ*(w^2+q+c) + 5*e^2/δ)/s^2 +
        max 0 (Real.log (s^2/((b+w+e)^2+(d+c)))) := by
  have hi : 0 < (b+w)^2+(d+c) := by positivity
  have ho : 0 < (b+w+e)^2+(d+c) := by positivity
  have hdc : 0 ≤ d+c := by positivity
  have h : |tangentSlope s (d+c) (b+w) - 2*b| ≤ 2/s^2 * (|w| + Real.sqrt (q+c)) := by
    rw [mul_add]
    apply (abs_sub_le _ (tangentSlope s (d+c) b) _).trans
    exact add_le_add (by simpa only [add_sub_cancel_left] using tangentSlope_lip hs hdc (b+w) b)
      (base hs hs' hb hd.le hq hc)
  have h₁ : -(2/s^2 * (|w| + Real.sqrt (q+c)) * |e|) ≤
      (tangentSlope s (d+c) (b+w) - 2*b)*e := by
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have h₂ := (abs_le.mp (tangent_taylor hs hdc (b+w) e)).1
  have h₃ : 2/s^2 * (|w| + Real.sqrt (q+c)) * |e| + 3/s^2*e^2 ≤
      (δ*(w^2+q+c) + 5*e^2/δ)/s^2 := by
    rw [le_div_iff₀ (by positivity)]
    have h₄ := young hδ |w| |e|
    have h₅ := young hδ (Real.sqrt (q+c)) |e|
    rw [sq_abs,sq_abs] at h₄
    rw [Real.sq_sqrt (by positivity),sq_abs] at h₅
    have h₆ := le_div_self (sq_nonneg e) hδ hδ'
    rw [show 2/s^2 * (|w| + Real.sqrt (q+c)) * |e| + 3/s^2*e^2 =
      (2 * (|w| + Real.sqrt (q+c)) * |e| + 3*e^2)/s^2 by ring,
      div_mul_cancel₀ _ (by positivity)]
    rw [mul_div_assoc (5:ℝ)]
    linarith only [h₄,h₅,h₆]
  linarith only [(tangentLog_bounds hs hi).1,(tangentLog_bounds hs ho).2,h₁,h₂,h₃]

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5.1, page 12. Lower small-ball probability for the actual last transition -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Finset Slicing.Frame Clip
open Slicing.Body (law)
variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {n r t k : ℕ}

private theorem sections {E : Set (α × Ω)} (he : MeasurableSet E) :
    Integrable (fun x => P.real (Prod.mk x ⁻¹' E)) μ ∧
    (μ.prod P).real E = ∫ x, P.real (Prod.mk x ⁻¹' E) ∂μ := by
  let f := E.indicator (fun _ => (1:ℝ))
  have hi : Integrable f (μ.prod P) := (integrable_const _).indicator he
  have eh (x : α) : P.real (Prod.mk x ⁻¹' E) = ∫ y, f (x,y) ∂P := by
    have hm : MeasurableSet (Prod.mk x ⁻¹' E) := he.preimage (by fun_prop)
    change P.real (Prod.mk x ⁻¹' E) = ∫ y, (Prod.mk x ⁻¹' E).indicator (fun _ => (1:ℝ)) y ∂P
    rw [integral_indicator_const _ hm,smul_eq_mul,mul_one]
  simp_rw [eh]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod f hi]
  unfold f
  rw [integral_indicator_const _ he,smul_eq_mul,mul_one]

namespace Trip
variable {d : LogData n k} {D : Fin n → ℝ} {U : Rows n t}
    {F : Finset (Fin n)} {m h : ℝ} {j : ℕ} {a : History α n r}

set_option maxHeartbeats 550000 in
theorem lower_interval (ha : Trip d U D F m μ a h j) (b : Driver P) (v : Fin n → ℝ)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) (hh : 0 < h) (hhm : h < m)
    {z ε : ℝ} (hz : ∀ ω, a.variance U v ω ≤ 1/4 → 3/4 ≤ |z|)
    (he : 0 < ε) (he' : ε < 1/32) :
    (μ.prod (P.prod (law (t+r)))).real {w | a.y w.1 = h ∧
      (a.across U b 0 h m).y w = 0 ∧
      |z + (a.across U b 0 h m).projection D v w| ≤ 4*ε} ≤
    (10^8*ε+8*(16*ε/h))*(∫ ω, a.variance U v ω ∂μ) +
      1048576*(16*ε/h)*(∫ ω, (a.projection D v ω)^2 ∂μ) := by
  let a' := a.across U b 0 h m
  have ha' := ha.across b le_rfl hh hhm
  have hx := (ha'.tilted v hm hm' zero_lt_one).mx
  let E := {w : α × (Ω × (Fin (t+r) → ℝ)) | a.y w.1 = h ∧
    a'.y w = 0 ∧ |z + a'.projection D v w| ≤ 4*ε}
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun (ha.base_y_meas.comp measurable_fst) measurable_const).inter
      ((measurableSet_eq_fun ha'.base_y_meas measurable_const).inter
        (measurableSet_le ((measurable_const.add hx).abs) measurable_const))
  let ν := P.prod (law (t+r))
  obtain ⟨hp,eq⟩ := sections (μ := μ) (P := ν) hE
  have hs (ω : α) : Prod.mk ω ⁻¹' E ⊆
      {w | b.endpoint h m w.1 = 0 ∧
        |z+a.projection D v ω + v ⬝ᵥ b.displacement (combine U (a.V ω)) h m w| ≤ 4*ε} := by
    rintro w ⟨hy,h₁,h₂⟩
    change a.y ω = h at hy
    simp only [a',History.across,History.projection,Driver.nextX,Driver.nextY,hy,
      ite_true,sub_zero,zero_add] at h₁ h₂
    refine ⟨h₁,?_⟩
    rw [add_sub_right_comm,dotProduct_add,← add_assoc] at h₂
    exact h₂
  change (μ.prod ν).real E ≤ _
  rw [eq]
  refine ha.integrate_lower v hm hm' hp (fun _ => measureReal_nonneg)
    (fun _ => measureReal_le_one) (by positivity) (by positivity) ?_ ?_
  · intro ω
    have hr : 0 ≤ a.variance U v ω :=
      quad_nn ((factor_psd U).add (factor_psd (a.V ω))) _
    rcases hr.eq_or_lt with hr|hr
    · rw [← hr,Real.sqrt_zero,mul_zero]
      positivity
    have hr' : 0 < quad (cov (combine U (a.V ω))) v := by rw [cov_combine]; exact hr
    have hu := (measureReal_mono (μ := ν) (hs ω)).trans
      (b.lower_density _ v _ hr' hh hhm he)
    rw [cov_combine] at hu
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hr)).mp
    exact hu.trans_eq (by rw [History.variance]; ring)
  · intro ω hr hx
    have hy : 1/4 ≤ |z + a.projection D v ω| := by
      have hi := abs_sub_le z (-(a.projection D v ω)) 0
      rw [sub_zero,sub_neg_eq_add,sub_zero,abs_neg] at hi
      linarith only [hz ω hr,hi,hx]
    have hs' : Prod.mk ω ⁻¹' E ⊆
        {w | |z+a.projection D v ω + v ⬝ᵥ b.displacement (combine U (a.V ω)) h m w| ≤ 4*ε} :=
      fun _ hw => (hs ω hw).2
    have hu := (measureReal_mono (μ := ν) hs').trans
      (b.lower_far _ v hh hhm hm' he he' hy)
    rw [cov_combine] at hu
    exact hu

end Trip
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, pages 11–12. The two exits in the normalized small-ball inequality -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Finset Slicing.Frame Clip
open Slicing.Body (law)
variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {n r t k : ℕ}

def History.small (a : History α n r) (U : Rows n t) (D v : Fin n → ℝ) (z δ ε : ℝ) :=
  {ω | (z+a.projection D v ω)^2 + δ + (a.y ω)^2*a.variance U v ω < 16*ε^2}

namespace Trip
variable {d : LogData n k} {D : Fin n → ℝ} {U : Rows n t}
    {F : Finset (Fin n)} {m h : ℝ} {j : ℕ} {a : History α n r}

private theorem scalar {x y z R δ ε : ℝ} (he : 0 < ε) (he' : ε < 1/32)
    (hr : 0 ≤ R) (hd : 0 ≤ δ) (hz : 1 ≤ z^2 + δ + R)
    (hs : (z+x)^2 + δ + y^2*R < 16*ε^2) :
    |z+x| ≤ 4*ε ∧ (1 ≤ y → R ≤ (4*ε)^2 ∧ 1/2 ≤ |x|) := by
  have hh := mul_nonneg (sq_nonneg y) hr
  have hx : |z+x| ≤ 4*ε := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [hs,hh,hd]
  refine ⟨hx,fun hy => ?_⟩
  have hr' := le_mul_of_one_le_left hr (one_le_pow₀ hy (n := 2))
  have hh' := pow_le_pow_left₀ he.le he'.le 2
  refine ⟨by linarith only [hs,hr',hd,sq_nonneg (z+x)],?_⟩
  have hz' : 3/4 ≤ |z| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    linarith only [hs,hr',hh',hz,sq_nonneg (z+x)]
  have hi := abs_sub_le z (-x) 0
  rw [sub_zero,sub_neg_eq_add,sub_zero,abs_neg] at hi
  linarith only [hx,hz',he',hi]

set_option maxHeartbeats 650000 in
theorem small_ball (ha : Trip d U D F m μ a h j) (b : Driver P) (v : Fin n → ℝ)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) (hh : 0 < h) (hhm : h < m)
    {z δ ε : ℝ} (hd : 0 ≤ δ) (hz : 1 ≤ z^2 + δ + quad (cov U) v)
    (he : 0 < ε) (he' : ε < 1/32) :
    let ν := μ.prod (P.prod (law (t+r)))
    let a' := a.across U b 0 h m
    ν.real (a'.small U D v z δ ε) ≤
      (10^8*ε+8*(16*ε/h))*(∫ ω, a.variance U v ω ∂μ) +
      1048576*(16*ε/h)*(∫ ω, (a.projection D v ω)^2 ∂μ) +
      8388608*ε^2*(∫ ω, (a'.projection D v ω)^2 ∂ν) := by
  intro ν a'
  have ha' := ha.across b le_rfl hh hhm
  have hm₀ : 0 < m := by linarith
  have hR (ω) : 1 ≤ z^2 + δ + a.variance U v ω := by
    have ht := quad_nn (factor_psd (a.V ω)) v
    unfold History.variance quad
    rw [Matrix.add_mulVec,dotProduct_add]
    exact hz.trans (by rw [← add_assoc]; exact le_add_of_nonneg_right ht)
  have hn (ω) : 0 ≤ a'.variance U v ω :=
    quad_nn ((factor_psd U).add (factor_psd (a'.V ω))) _
  by_cases hs : δ < 16*ε^2
  · have hz' (ω) (hw : a.variance U v ω ≤ 1/4) : 3/4 ≤ |z| := by
      apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [sq_abs]
      linarith only [hw,hR ω,hs,pow_le_pow_left₀ he.le he'.le 2]
    have hl := ha.lower_interval b v hm hm' hh hhm hz' he he'
    have hu := ha'.rare_prob v hm hm' (4*ε) (by positivity)
    let E := {w : α × (Ω × (Fin (t+r) → ℝ)) | a.y w.1 = h ∧ a'.y w = 0 ∧
      |z + a'.projection D v w| ≤ 4*ε}
    let A := rare (a'.projection D v) (a'.variance U v) (4*ε)
    have hf : ∀ᵐ ω ∂ν, a.y ω.1 = h ∨ a.y ω.1 = m :=
      Measure.quasiMeasurePreserving_fst.ae ha.base_boundary
    have hsub : a'.small U D v z δ ε ≤ᵐ[ν] E ∪ A := by
      filter_upwards [hf,ha'.base_boundary] with ω h₁ h₂
      intro hs'
      have hw := scalar (x := a'.projection D v ω) (y := a'.y ω)
        he he' (hn ω) hd (hR ω.1) hs'
      rcases h₂ with h₂|h₂
      · left
        refine ⟨?_,h₂,hw.1⟩
        rcases h₁ with h₁|h₁
        · exact h₁
        · simp [History.across,Driver.nextY,h₁,hhm.ne',hm₀.ne'] at h₂
      · right
        apply hw.2
        change a'.y ω = m at h₂
        linarith only [h₂,hm]
    have hle : ν.real (a'.small U D v z δ ε) ≤ ν.real (E ∪ A) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    refine (hle.trans (measureReal_union_le E A)).trans (add_le_add hl ?_)
    exact hu.trans_eq (by ring)
  · have heq : a'.small U D v z δ ε = ∅ := by
      ext ω
      simp only [History.small,Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
      linarith only [hs,sq_nonneg (z+a'.projection D v ω),
        mul_nonneg (sq_nonneg (a'.y ω)) (hn ω)]
    rw [heq,measureReal_empty]
    have hp : 0 ≤ ∫ ω, a.variance U v ω ∂μ :=
      integral_nonneg fun ω => quad_nn ((factor_psd U).add (factor_psd (a.V ω))) _
    have hx : 0 ≤ ∫ ω, (a.projection D v ω)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hx' : 0 ≤ ∫ ω, (a'.projection D v ω)^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    positivity

end Trip
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 11. Covariance accumulated through the jumps

At each insertion the extra second moment increases by the new rate
times h(m-h)+h/m. The height restriction makes this coefficient at least
1/(2L³). Between insertions the rate stays fixed while the extra second
moment is preserved in expectation.
-/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Finset Slicing.Frame Clip
open Slicing.Body (law)
variable {α : Type} {n k t r : ℕ}

def History.rateSum (a : History α n r) (d : LogData n k) (c : Fin k → ℝ) (ω : α) :=
  ∑ i, quad (cov (a.V ω)) (d.v i)/c i

namespace Trip
variable {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ} {F : Finset (Fin n)}
    {m h l : ℝ} {c : Fin k → ℝ} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {a : History α n r} {j : ℕ}

private structure Control (a : History α n r) (μ : Measure α) (d : LogData n k)
    (c : Fin k → ℝ) (m h : ℝ) : Prop where
  my : Measurable a.y
  mZ : Measurable a.Z
  mV : Measurable a.V
  boundary : ∀ᵐ ω ∂μ, a.y ω = h ∨ a.y ω = m
  iZ : Integrable (a.extra d c m) μ
  iR : Integrable (a.rateSum d c) μ
  bound : (∫ ω, a.rateSum d c ω ∂μ) ≤ 2*d.L^3*(∫ ω, a.extra d c m ω ∂μ)

private theorem Control.across (ha : Control a μ d c m h) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (U : Rows n t) (b : Driver P)
    (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) (hc : ∀ i, 0 < c i) :
    Control (a.across U b l h m) (μ.prod (P.prod (law (t+r)))) d c m l := by
  have hZ : Measurable (fun ω => combine (0 : Rows n t) (a.V ω)) :=
    meas_combine measurable_const ha.mV
  have hp := b.across_weighted d.v c hc hl hlh hhm ha.my hZ ha.mZ ha.boundary
    (by simp only [cov_zero_left]; exact ha.iZ)
  simp only [cov_zero_left] at hp
  refine ⟨b.meas_nextY l h m (ha.my.comp measurable_fst) measurable_snd.fst,
    b.meas_nextX l h m (hZ.comp measurable_fst) (ha.my.comp measurable_fst)
      (ha.mZ.comp measurable_fst) measurable_snd,ha.mV.comp measurable_fst,
    b.across_mean_boundary (r := t+r) hlh hhm ha.my ha.boundary,hp.1,ha.iR.comp_fst _,?_⟩
  change (∫ z, a.rateSum d c z.1 ∂μ.prod (P.prod (law (t+r)))) ≤ _
  rw [integral_fun_fst (a.rateSum d c),probReal_univ,one_smul]
  exact ha.bound.trans_eq (congrArg (fun x => 2*d.L^3*x) hp.2.symm)

private theorem flux_bound (M : Menu α n F d.p d.L h) (hm : 1 < m) (hm' : m ≤ 2)
    (hh : 1/d.L^3 ≤ h) (half : h ≤ 1/2) (hc : ∀ i, 0 < c i) (ω : α) :
    (∑ i, quad (M.J ω).rate (d.v i)/c i) ≤ 2*d.L^3*History.flux d M c m ω := by
  have hL := zero_lt_one.trans_le d.L_ge
  have h₁ : 1 ≤ h*d.L^3 := (div_le_iff₀ (by positivity)).mp hh
  have h₂ : h/2 ≤ h/m := div_le_div_of_nonneg_left M.hh.le (zero_lt_one.trans hm) hm'
  have h₃ : h/2 ≤ h*(m-h)+h/m := h₂.trans (le_add_of_nonneg_left
    (mul_nonneg M.hh.le (sub_nonneg.mpr (by linarith only [half,hm]))))
  have h₄ : 1 ≤ 2*d.L^3*(h*(m-h)+h/m) :=
    h₁.trans (by rw [show h*d.L^3 = 2*d.L^3*(h/2) by ring]
                 exact mul_le_mul_of_nonneg_left h₃ (by positivity))
  rw [History.flux,← mul_assoc]
  exact le_mul_of_one_le_left (sum_nonneg fun i _ =>
    div_nonneg (quad_nn ((M.J ω).rate_psd M.hp M.hh) _) (hc i).le) h₄

private theorem Control.insert (ha : Control a μ d c m h) (U : Rows n t)
    (M : Menu α n F d.p d.L h) (miss : a.Missed M) (hm : 1 < m) (hm' : m ≤ 2)
    (hh : 1/d.L^3 ≤ h) (half : h ≤ 1/2) (hc : ∀ i, 0 < c i) :
    Control (a.insert d U M) μ d c m h := by
  have he : (a.insert d U M).rateSum d c = fun ω =>
      a.rateSum d c ω + ∑ i, quad (M.J ω).rate (d.v i)/c i := by
    funext ω
    simp only [History.rateSum,History.insert,cov_combine,M.cov_factor,quad,add_mulVec,
      dotProduct_add,add_div,sum_add_distrib]
  have hi := M.integrable_apply μ (fun J => ∑ i, quad J.rate (d.v i)/c i)
  have hf := History.flux_integrable (μ := μ) d M c m
  have hb := integral_mono hi (hf.const_mul (2*d.L^3)) (flux_bound M hm hm' hh half hc)
  rw [integral_const_mul] at hb
  refine ⟨ha.my,ha.mZ,meas_combine ha.mV M.factor_meas,ha.boundary,?_,?_,?_⟩
  · rw [a.extra_insert d U M c miss]
    exact ha.iZ.add hf
  · rw [he]
    exact ha.iR.add hi
  · rw [he,a.extra_insert d U M c miss,integral_add ha.iR hi,integral_add ha.iZ hf,mul_add]
    exact add_le_add ha.bound hb

private theorem control (ha : Trip d U D F m μ a h j)
    (hm : 1 < m) (hm' : m ≤ 2) (hc : ∀ i, 0 < c i) :
    Control a μ d c m h := by
  induction ha with
  | start =>
    have hz : cov (0 : Rows n 0) = 0 := by ext; simp [cov]
    refine ⟨measurable_const,measurable_const,measurable_const,
      ae_of_all _ (fun _ => Or.inl rfl),?_,?_,?_⟩
    all_goals simp [History.start,History.extra,History.rateSum,weighted_split,hz,quad]
  | across _ b hl hlh hhm ih => exact ih.across U b hl hlh hhm hc
  | insert _ M miss hh half ih => exact ih.insert U M miss hm hm' hh half hc

theorem rho (ha : Trip d U D F m μ a h j)
    (hm : 1 < m) (hm' : m ≤ 2) (hc : ∀ i, 0 < c i) :
    Integrable (fun ω => ∑ i, quad (cov (a.V ω)) (d.v i)/c i) μ ∧
    (∫ ω, ∑ i, quad (cov (a.V ω)) (d.v i)/c i ∂μ) ≤ 2*d.L^3*(∫ ω, a.extra d c m ω ∂μ) := by
  have H := ha.control hm hm' hc
  exact ⟨H.iR,H.bound⟩

theorem extra_integrable (ha : Trip d U D F m μ a h j)
    (hm : 1 < m) (hm' : m ≤ 2) (hc : ∀ i, 0 < c i) :
    Integrable (a.extra d c m) μ :=
  (ha.control hm hm' hc).iZ

end Trip

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. Summing the second moments on the rows of the optimizer -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset Matrix MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)
variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {n r t k : ℕ}

def scaledRow (d : LogData n k) (c : Fin k → ℝ) (j : Fin k) :=
  (Real.sqrt (c j))⁻¹ • d.v j

namespace Trip
variable {d : LogData n k} {D : Fin n → ℝ} {U : Rows n t}
    {F : Finset (Fin n)} {m h : ℝ} {j : ℕ} {a : History α n r}
    {c : Fin k → ℝ}

theorem scaled_quad (hc : ∀ j, 0 < c j) (Q : Cov n) (v : Fin k) :
    quad Q (scaledRow d c v) = quad Q (d.v v)/c v := by
  rw [scaledRow,quad,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,quad,← mul_assoc,← sq,inv_pow,Real.sq_sqrt (hc v).le]
  ring

theorem scaled_dot (hc : ∀ j, 0 < c j) (Z : Fin n → ℝ) (v : Fin k) :
    (scaledRow d c v ⬝ᵥ Z)^2 = (d.v v ⬝ᵥ Z)^2/c v := by
  rw [scaledRow,smul_dotProduct,smul_eq_mul,mul_pow,inv_pow,Real.sq_sqrt (hc v).le]
  ring

theorem variance_sum (ha : Trip d U D F m μ a h j) (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (hc : ∀ j, 0 < c j) :
    (∑ i, ∫ ω, a.variance U (scaledRow d c i) ω ∂μ) ≤
      (∑ i, quad (cov U) (d.v i)/c i) +
      2*d.L^3*(∫ ω, a.extra d c m ω ∂μ) := by
  rw [← integral_finsetSum _ (fun i _ => (ha.tilted (scaledRow d c i) hm hm' zero_lt_one).ir)]
  have eq (ω) : (∑ i, a.variance U (scaledRow d c i) ω) =
      (∑ i, quad (cov U) (d.v i)/c i) + ∑ i, quad (cov (a.V ω)) (d.v i)/c i := by
    simp only [History.variance,scaled_quad hc]
    simp only [quad,Matrix.add_mulVec,dotProduct_add,
      add_div,sum_add_distrib]
  obtain ⟨hi,hb⟩ := ha.rho (by linarith only [hm]) hm' hc
  simp_rw [eq]
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl hb

theorem moment_sum (ha : Trip d U D F m μ a h j) (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (hh : 0 ≤ h) (hh' : h ≤ m) (hc : ∀ j, 0 < c j) :
    (∑ i, ∫ ω, (a.projection D (scaledRow d c i) ω)^2 ∂μ) ≤
      4*(∑ i, quad (cov U) (d.v i)/c i) + 2*(∫ ω, a.extra d c m ω ∂μ) := by
  let b := scaledRow d c
  let H := fun i ω => (b i ⬝ᵥ a.base D ω)^2 +
    (a.y ω*(m-a.y ω)+a.y ω/m)*quad (cov U) (b i)
  have hi (i) (_ : i ∈ (univ : Finset (Fin k))) : Integrable (H i) μ :=
    (ha.base_potential (b i)).1
  have hx (i) (_ : i ∈ (univ : Finset (Fin k))) :
      Integrable (fun ω => (a.projection D (b i) ω)^2) μ :=
    (ha.tilted (b i) hm hm' zero_lt_one).ix
  have hz := ha.extra_integrable (by linarith only [hm]) hm' hc
  have hp : ∀ᵐ ω ∂μ, (∑ i, (a.projection D (b i) ω)^2) ≤
      2*(∑ i, H i ω) + 2*a.extra d c m ω := by
    filter_upwards [ha.base_boundary] with ω hw
    have hy : 0 ≤ a.y ω ∧ a.y ω ≤ m := by
      rcases hw with h'|h' <;> rw [h'] <;> constructor <;> linarith
    have hm₀ := hh.trans hh'
    have hw' := add_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))
      (div_nonneg hy.1 hm₀)
    rw [History.extra,weighted,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have ht : a.projection D (b i) ω = b i ⬝ᵥ a.base D ω + b i ⬝ᵥ a.Z ω := by
      rw [← dotProduct_add,History.base,sub_add_cancel]
      rfl
    rw [ht,potential,add_div,← scaled_dot hc]
    unfold H
    linarith only [mul_nonneg hw' (quad_nn (factor_psd U) (b i)),
      div_nonneg (mul_nonneg hw' (quad_nn (factor_psd (a.V ω)) (d.v i))) (hc i).le,
      sq_nonneg (b i ⬝ᵥ a.base D ω - b i ⬝ᵥ a.Z ω)]
  have h₁ := integrable_finsetSum _ hi
  have h₂ := integral_mono_ae (integrable_finsetSum _ hx)
    ((h₁.const_mul 2).add (hz.const_mul 2)) hp
  simp only [Pi.add_apply] at h₂
  rw [integral_finsetSum _ hx,integral_add (h₁.const_mul 2) (hz.const_mul 2),
    integral_const_mul,integral_const_mul,integral_finsetSum _ hi] at h₂
  refine h₂.trans (add_le_add ?_ le_rfl)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h₃ : 1/m ≤ 1 := div_le_self zero_le_one (by linarith only [hm])
  unfold H
  rw [(ha.base_potential (b i)).2]
  have hn : 0 ≤ quad (cov U) (b i) := quad_nn (factor_psd U) _
  rw [← scaled_quad hc]
  linarith only [mul_le_mul_of_nonneg_right h₃ hn, mul_le_mul_of_nonneg_right hm' hn]

end Trip
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. Terminal estimates for a history on the two boundary heights -/
noncomputable section
namespace Slicing.Paper.Motion.History
open MeasureTheory Finset Matrix Slicing.Frame Clip
variable {α : Type} {n k r t : ℕ}

/-- The upper boundary retains the covariance contribution of the extra motion. -/
def terminalMoment (a : History α n r) (d : LogData n k) (c : Fin k → ℝ) (m : ℝ) (ω : α) :=
  (∑ j, (d.v j ⬝ᵥ a.Z ω)^2 / c j) +
    if a.y ω = m then ∑ j, quad (cov (a.V ω)) (d.v j) / c j else 0

namespace Valid
variable [MeasurableSpace α] {μ : Measure α} {a : History α n r} {d : LogData n k}
    {U : Rows n t} {D : Fin n → ℝ} {c : Fin k → ℝ} {m e : ℝ}
    (ha : a.Valid μ d U D c m 0 e)
include ha

theorem terminal_upper (hm : 0 < m) :
    μ.real {ω | a.y ω = m} = 1/m := by
  let A := {ω | a.y ω = m}
  have hA : MeasurableSet A := measurableSet_eq_fun ha.my measurable_const
  have he : a.y =ᵐ[μ] A.indicator (fun _ => m) := by
    filter_upwards [ha.boundary] with ω hω
    rcases hω with h|h
    · rw [Set.indicator_of_notMem (show ω ∉ A from fun h' => hm.ne (h.symm.trans h'))]
      exact h
    · rw [Set.indicator_of_mem (show ω ∈ A from h)]
      exact h
  have h := ha.height
  rw [integral_congr_ae he,integral_indicator_const m hA,smul_eq_mul] at h
  exact (eq_div_iff hm.ne').mpr h

theorem terminal_eq (hm : 0 < m) :
    a.extra d c m =ᵐ[μ] a.terminalMoment d c m := by
  filter_upwards [ha.boundary] with ω hω
  exact weighted_terminal d.v c m (a.y ω) (a.Z ω) (cov (a.V ω)) hm hω

theorem terminal_integrable (hm : 0 < m) : Integrable (a.terminalMoment d c m) μ :=
  ha.iZ.congr (ha.terminal_eq hm)

theorem terminal (hm : 0 < m) :
    μ.real {ω | a.y ω = m} = 1/m ∧
    d.Fx D (cov U) + (∫ ω, a.G ω ∂μ) ≤ (∫ ω, a.score d U ω ∂μ) ∧
    (∫ ω, a.terminalMoment d c m ω ∂μ) ≤ 6*(∫ ω, a.N ω ∂μ) + e := by
  refine ⟨ha.terminal_upper hm,ha.compare,?_⟩
  rw [← integral_congr_ae (ha.terminal_eq hm)]
  exact ha.energy

end Valid

end Slicing.Paper.Motion.History
end
end

@[expose] public section

/-! # §5.1, page 11. Equation (26) for the stopped adaptive history -/
noncomputable section
namespace Slicing.Paper.Height.Input.Optimal
open MeasureTheory Matrix Finset Slicing.Frame Clip Motion
variable {N n k r t j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} (h : x.Optimal S) {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r}

private theorem remainder_bound {L B : ℝ} (hl : 1 ≤ L) (hb : 0 ≤ B)
    (hj : (j:ℝ) ≤ L) : (j:ℝ)*(B/L^150) ≤ B/L^100 := by
  have hp := zero_lt_one.trans_le hl
  calc
    _ ≤ L * (B/L^150) := mul_le_mul_of_nonneg_right hj (by positivity)
    _ = B/L^149 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hb (by positivity)
      (pow_le_pow_right₀ hl (by norm_num))

include h

theorem trip_valid {C y : ℝ} (hr : s.q.Rows s.rows s.c₁ C 1)
    (he : (s.d.E.card:ℝ) ≤ s.q.B) (h22 : w.Eq22)
    (ha : 1/s.d.L ≤ s.d.a) (hC : 1+4*C ≤ s.d.L)
    (hL : 100 ≤ s.d.L) (hΓ : s.d.L^200 ≤ s.d.Γ)
    (ht : Trip s.d U (w.Dstar+(x.D+x.Y)) w.F₀ x.height μ a y j) :
    a.Valid μ s.d U (w.Dstar+(x.D+x.Y)) (x.l2 S) x.height y
      (j*(s.B' (x.D+x.Y) S/s.d.L^150)) :=
  ht.valid x.height_bounds.2.le h.l2_pos
    (fun _ hy _ _ J => h.jump_frame J hy hr he h22 ha hC hL hΓ)

/-- At exit the same history gives the expected log gain, the upper
probability and the weighted estimate for all the extra displacements. -/
theorem eq26 {C : ℝ} (hr : s.q.Rows s.rows s.c₁ C 1)
    (he : (s.d.E.card:ℝ) ≤ s.q.B) (h22 : w.Eq22)
    (ha : 1/s.d.L ≤ s.d.a) (hC : 1+4*C ≤ s.d.L)
    (hL : 100 ≤ s.d.L) (hΓ : s.d.L^200 ≤ s.d.Γ)
    (hU : cov U = S) (hj : (j:ℝ) ≤ s.d.L)
    (ht : Trip s.d U (w.Dstar+(x.D+x.Y)) w.F₀ x.height μ a 0 j) :
    μ.real {ω | a.y ω = x.height} = 1/x.height ∧
    s.d.Fx (w.Dstar+(x.D+x.Y)) S + (∫ ω, a.G ω ∂μ) ≤ (∫ ω, a.score s.d U ω ∂μ) ∧
    Integrable (a.terminalMoment s.d (x.l2 S) x.height) μ ∧
    (∫ ω, a.terminalMoment s.d (x.l2 S) x.height ω ∂μ) ≤
      6*(∫ ω, a.N ω ∂μ) + s.B' (x.D+x.Y) S/s.d.L^100 := by
  have hv := h.trip_valid hr he h22 ha hC hL hΓ ht
  have hm : 0 < x.height := lt_of_lt_of_le (by norm_num) x.height_bounds.1
  obtain ⟨hp,hg,hz⟩ := hv.terminal hm
  rw [hU] at hg
  exact ⟨hp,hg,hv.terminal_integrable hm,hz.trans (add_le_add le_rfl
    (remainder_bound s.d.L_ge (s.q.bn.trans h.B'_ge) hj))⟩

end Slicing.Paper.Height.Input.Optimal
end
end

@[expose] public section

/-! # §5.1. The small-ball sum with changing covariances -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset Matrix MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)

private theorem combine_small {ε h L R A V X Y : ℝ} (hL : 1 ≤ L)
    (hh : 1/L^3 ≤ h) (he : 0 < ε) (he' : ε < 1/32)
    (hr : 0 ≤ R) (ha : 0 ≤ A)
    (hv : V ≤ R + 2*L^3*A) (hx : X ≤ 4*R+2*A) (hy : Y ≤ 4*R+2*A) :
    (10^8*ε+8*(16*ε/h))*V + 1048576*(16*ε/h)*X + 8388608*ε^2*Y ≤
      10^10*ε*L^6*(R+A) := by
  have hl := zero_lt_one.trans_le hL
  have ht : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hu : 16*ε/h ≤ 16*ε*L^3 := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hh).trans ?_
    exact le_of_eq (by field_simp)
  have h₃ := one_le_pow₀ hL (n := 3)
  have h₁ : 10^8*ε+8*(16*ε/h) ≤ 100000128*ε*L^3 := by
    linarith only [hu,mul_le_mul_of_nonneg_left h₃ he.le]
  have h₂ : 8388608*ε^2 ≤ 8388608*ε*L^3 := by
    linarith only [he,mul_le_mul_of_nonneg_left h₃ he.le,mul_le_mul_of_nonneg_left he'.le he.le]
  have hv' : V ≤ 2*L^3*(R+A) := by
    linarith only [hv,mul_le_mul_of_nonneg_left h₃ hr,hr]
  have hx' : X ≤ 4*L^3*(R+A) := by
    linarith only [hx,mul_le_mul_of_nonneg_left h₃ (add_nonneg hr ha),ha]
  have hy' : Y ≤ 4*L^3*(R+A) := by
    linarith only [hy,mul_le_mul_of_nonneg_left h₃ (add_nonneg hr ha),ha]
  have mul {v x b d : ℝ} (hv : v ≤ b) (hx : x ≤ d) (hp : 0 ≤ v) (hd : 0 ≤ d) :
      v*x ≤ b*d := (mul_le_mul_of_nonneg_left hx hp).trans (mul_le_mul_of_nonneg_right hv hd)
  have hV := mul h₁ hv' (by positivity) (by positivity)
  have hX := mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1048576)) hx'
    (by positivity) (by positivity)
  have hY := mul h₂ hy' (by positivity) (by positivity)
  linarith only [hV,hX,hY,show 0 ≤ ε*L^6*(R+A) by positivity]

variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {n r t k : ℕ}

namespace Trip

variable {d : LogData n k} {D : Fin n → ℝ} {U : Rows n t}
    {F : Finset (Fin n)} {m h ε : ℝ} {j : ℕ} {a : History α n r}
    {c : Fin k → ℝ}

theorem small_sum (ha : Trip d U D F m μ a h j) (b : Driver P)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) (hL : 1/d.L^3 ≤ h) (hhm : h < m)
    {z δ : Fin k → ℝ} (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 ≤ δ i)
    (hz : ∀ i, 1 ≤ (z i)^2+δ i+quad (cov U) (scaledRow d c i))
    (he : 0 < ε) (he' : ε < 1/32) {A : ℝ} (hA : 0 ≤ A)
    (h₀ : (∫ ω, a.extra d c m ω ∂μ) ≤ A)
    (h₁ : (∫ ω, (a.across U b 0 h m).extra d c m ω ∂μ.prod (P.prod (law (t+r)))) ≤ A) :
    let ν := μ.prod (P.prod (law (t+r)))
    let a' := a.across U b 0 h m
    (∑ i, ν.real (a'.small U D (scaledRow d c i) (z i) (δ i) ε)) ≤
      10^10*ε*d.L^6*((∑ i, quad (cov U) (d.v i)/c i)+A) := by
  intro ν a'
  have hl := zero_lt_one.trans_le d.L_ge
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hL
  have ha' := ha.across b le_rfl hh hhm
  refine le_trans (sum_le_sum (s := univ) fun i _ =>
    ha.small_ball b (scaledRow d c i) hm hm' hh hhm (hd i) (hz i) he he') ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  refine combine_small d.L_ge hL he he'
    (sum_nonneg (fun i _ => div_nonneg (quad_nn (factor_psd U) _) (hc i).le)) hA ?_ ?_ ?_
  · exact (ha.variance_sum hm hm' hc).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h₀ (by positivity)))
  · exact (ha.moment_sum hm hm' hh.le hhm.le hc).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₀ (by norm_num)))
  · exact (ha'.moment_sum hm hm' le_rfl (hh.trans hhm).le hc).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by norm_num)))

end Trip
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 11. From coordinate clipping errors to normalized row errors

Use the free-block multipliers on each error vector. The price term is
controlled by testing the maximizer against the reserved covariance alone,
and the diagonal term by the multiplier inequality (20). -/
noncomputable section
namespace Slicing.Paper.Height.Input.Optimal
open Finset Matrix MeasureTheory Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {x : Input w} {S A : Cov n} {β δ : ℝ} (h : x.Optimal S)
include h

theorem price_trace (hβ : 0 ≤ β) (hS : S = x.base + A + β • vecMulVec x.d x.d) :
    x.price*A.trace ≤ ∑ j, quad S (s.d.v j)/x.l2 S j := by
  have hz : feasible x.slack 0 := by
    refine ⟨PosSemidef.zero,fun i => ?_⟩
    exact (x.free_psd.diag_nonneg (i:=i)).trans (x.free_feasible.2 i)
  have hb : x.base ∈ x.region := by
    simpa only [region,add_zero] using block_mem x.base hz x.d x.limit_nn
  have hs := support_segment (u:=s.d.v) (ω:=x.price) (T:=x.base)
    x.offset_pos h.psd (h.segment hb)
  have hp : 0 ≤ pairing s.d.v x.offset S x.base :=
    sum_nonneg fun j _ => div_nonneg (quad_nn x.base_psd _) (h.l2_pos j).le
  have ht : x.base.trace + A.trace ≤ S.trace := by
    have hq : (vecMulVec x.d x.d).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star x.d
    rw [hS,trace_add,trace_add]
    exact le_add_of_nonneg_right (hq.smul hβ).trace_nonneg
  change x.price*A.trace ≤ pairing s.d.v x.offset S S
  linarith only [hs,hp,mul_le_mul_of_nonneg_left ht x.price_pos.le]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Ω → Fin n → ℝ}

theorem frame_error (hδ : 0 ≤ δ) (hA : feasible x.slack A)
    (ht : x.price*A.trace ≤ ∑ j, quad S (s.d.v j)/x.l2 S j)
    (hm : Measurable E) (hs : ∀ᵐ ω ∂P, ∀ i ∉ w.F₀, E ω i = 0)
    (hi : ∀ i, Integrable (fun ω => (E ω i)^2) P)
    (he : ∀ i, (∫ ω, (E ω i)^2 ∂P) ≤ δ*A i i) :
    Integrable (fun ω => ∑ j, (s.d.v j ⬝ᵥ E ω)^2/x.l2 S j) P ∧
      (∫ ω, ∑ j, (s.d.v j ⬝ᵥ E ω)^2/x.l2 S j ∂P) ≤
        2*δ*(∑ j, quad S (s.d.v j)/x.l2 S j) := by
  obtain ⟨ψ,hψ,hprice,hframe⟩ := h.multipliers
  let f (ω : Ω) := ∑ j, (s.d.v j ⬝ᵥ E ω)^2/x.l2 S j
  let g (i : Fin n) (ω : Ω) := (x.price+ψ i)*(E ω i)^2
  have hgi (i) (_ : i ∈ univ) : Integrable (g i) P :=
    (hi i).const_mul (x.price+ψ i)
  have hg := integrable_finsetSum _ hgi
  have hf : Measurable f := by unfold f dotProduct; fun_prop
  have hfnn (ω) : 0 ≤ f ω :=
    sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (h.l2_pos j).le
  have hfg : ∀ᵐ ω ∂P, f ω ≤ ∑ i, g i ω := by
    filter_upwards [hs] with ω hω
    simp only [g,add_mul,sum_add_distrib,← mul_sum]
    exact hframe (E ω) hω
  have hfi : Integrable f P :=
    hg.mono_nonneg hf.aestronglyMeasurable (ae_of_all _ hfnn) hfg
  refine ⟨hfi,(integral_mono_ae hfi hg hfg).trans ?_⟩
  rw [integral_finsetSum _ hgi]
  have hψA : (∑ i, ψ i*A i i) ≤ ∑ i, ψ i*x.slack i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hA.2 i) (hψ i)
  calc
    _ ≤ ∑ i, (x.price+ψ i)*(δ*A i i) := by
      refine sum_le_sum fun i _ => ?_
      rw [show (∫ ω, g i ω ∂P) = (x.price+ψ i)*(∫ ω, (E ω i)^2 ∂P) from
        integral_const_mul _ _]
      exact mul_le_mul_of_nonneg_left (he i) (add_nonneg x.price_pos.le (hψ i))
    _ = δ*(x.price*A.trace + ∑ i, ψ i*A i i) := by
      simp only [Matrix.trace,diag_apply,Finset.mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ δ*((∑ j, quad S (s.d.v j)/x.l2 S j) + ∑ j, quad S (s.d.v j)/x.l2 S j) :=
      mul_le_mul_of_nonneg_left (add_le_add ht (hψA.trans hprice)) hδ
    _ = _ := by ring

/-- The diagonal comparison itself forces the error to vanish off the free block. -/
theorem frame_error_block (hδ : 0 ≤ δ) (hA : feasible x.slack A) (hβ : 0 ≤ β)
    (hS : S = x.base + A + β • vecMulVec x.d x.d) (hm : Measurable E)
    (hi : ∀ i, Integrable (fun ω => (E ω i)^2) P)
    (he : ∀ i, (∫ ω, (E ω i)^2 ∂P) ≤ δ*A i i) :
    Integrable (fun ω => ∑ j, (s.d.v j ⬝ᵥ E ω)^2/x.l2 S j) P ∧
      (∫ ω, ∑ j, (s.d.v j ⬝ᵥ E ω)^2/x.l2 S j ∂P) ≤
        2*δ*(∑ j, quad S (s.d.v j)/x.l2 S j) := by
  refine h.frame_error hδ hA (h.price_trace hβ hS) hm ?_ hi he
  refine ae_all_iff.mpr fun i => ?_
  by_cases hF : i ∈ w.F₀
  · exact ae_of_all _ fun _ hno => (hno hF).elim
  have hz : A i i ≤ 0 := by simpa only [slack,ite_eq_right hF] using hA.2 i
  have hi0 : (∫ ω, (E ω i)^2 ∂P) = 0 :=
    le_antisymm ((he i).trans (mul_nonpos_of_nonneg_of_nonpos hδ hz))
      (integral_nonneg fun _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hi i)).mp hi0
  filter_upwards [hae] with ω hω
  exact fun _ => sq_eq_zero_iff.mp hω

end Slicing.Paper.Height.Input.Optimal
end
end

@[expose] public section

/-! # §5.1, page 11. The sum of normalized second moments for the smoothing vector

Apply the free-coordinate frame bound to the Lemma 2 vector and compare
the scalar smoothing term to its rank-one part in the optimizer. -/
noncomputable section
namespace Slicing.Paper.Height.Input.Optimal
open Finset Matrix MeasureTheory Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {x : Input w} {S A : Cov n}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Fin n → ℝ}

private theorem scalar_bound (hY : x.Y = 0) (hS : S = x.base + A)
    (hA : A.PosSemidef) (v : Fin n → ℝ) (t : ℝ) :
    (v ⬝ᵥ (Clip.xi t • (Real.sqrt x.θ • w.Dstar)))^2 ≤ quad S v := by
  have hs : (Clip.xi t)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Clip.xi_bound t)
  have he : quad S v = x.θ*(v ⬝ᵥ w.Dstar)^2 + quad A v := by
    rw [hS,base,hY,zero_vecMulVec,add_zero,← outer_quad]
    simp only [quad,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  rw [he,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_pow,mul_pow,
    Real.sq_sqrt x.hθ]
  exact (mul_le_of_le_one_left (mul_nonneg x.hθ (sq_nonneg _)) hs).trans
    (le_add_of_nonneg_right (quad_nn hA _))

theorem smooth_moment (h : x.Optimal S) (hY : x.Y = 0) (hS : S = x.base + A)
    (hA : feasible x.slack A) (hZ : Clip.Good A P Z) :
    Integrable (fun a => ∑ j, (s.d.v j ⬝ᵥ
      (Z a.1 + Clip.xi a.2 • (Real.sqrt x.θ • w.Dstar)))^2 / x.l2 S j) (P.prod Clip.unif) ∧
    (∫ a, ∑ j, (s.d.v j ⬝ᵥ (Z a.1 + Clip.xi a.2 • (Real.sqrt x.θ • w.Dstar)))^2 /
      x.l2 S j ∂P.prod Clip.unif) ≤ 10*(∑ j, quad S (s.d.v j)/x.l2 S j) := by
  let f (z : Ω) := ∑ j, (s.d.v j ⬝ᵥ Z z)^2 / x.l2 S j
  let R := ∑ j, quad S (s.d.v j)/x.l2 S j
  let G (a : Ω × ℝ) := Z a.1 + Clip.xi a.2 • (Real.sqrt x.θ • w.Dstar)
  let g (a : Ω × ℝ) := ∑ j, (s.d.v j ⬝ᵥ G a)^2/x.l2 S j
  have hi (i) : Integrable (fun z => (Z z i)^2) P :=
    Clip.bounded_sq_integrable ((measurable_pi_apply i).comp hZ.meas) (fun z => hZ.bound z i) _
  have hs : S = x.base + A + (0:ℝ) • vecMulVec x.d x.d := by simpa using hS
  have hf : Integrable f P ∧ (∫ z, f z ∂P) ≤ 2*2*R :=
    h.frame_error_block (by norm_num : (0:ℝ) ≤ 2) hA le_rfl hs hZ.meas hi hZ.moment
  have hfi : Integrable (fun a : Ω × ℝ => f a.1) (P.prod Clip.unif) := hf.1.comp_fst _
  have hgi : Integrable (fun a : Ω × ℝ => 2*f a.1+2*R) (P.prod Clip.unif) :=
    (hfi.const_mul _).add (integrable_const _)
  have hgm : Measurable g := by
    have hm := hZ.meas
    have hx := Clip.xi_continuous.measurable
    have hG : Measurable G := by unfold G; fun_prop
    unfold g dotProduct
    fun_prop
  have hgnn (a) : 0 ≤ g a :=
    sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (h.l2_pos j).le
  have hle (a : Ω × ℝ) : g a ≤ 2*f a.1+2*R := by
    simp only [g,f,R,G,mul_sum,← sum_add_distrib,← mul_div_assoc,← add_div,dotProduct_add]
    refine sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (h.l2_pos j).le
    have hv := scalar_bound hY hS hA.1 (s.d.v j) a.2
    linarith only [hv,sq_nonneg (s.d.v j ⬝ᵥ Z a.1 -
      s.d.v j ⬝ᵥ (Clip.xi a.2 • (Real.sqrt x.θ • w.Dstar)))]
  have hg : Integrable g (P.prod Clip.unif) :=
    hgi.mono_nonneg hgm.aestronglyMeasurable (ae_of_all _ hgnn) (ae_of_all _ hle)
  refine ⟨hg,(integral_mono hg hgi hle).trans ?_⟩
  rw [integral_add (hfi.const_mul _) (integrable_const _),integral_const_mul,
    integral_fun_fst f,integral_const,probReal_univ,probReal_univ,one_smul,one_smul]
  change _ ≤ 10*R
  linarith only [hf.2]

end Slicing.Paper.Height.Input.Optimal
end
end

@[expose] public section

/-! # Section 5.1, page 11. Small intervals for the smoothing noise

Condition on the summand with smaller directional variance. For the other
summand, use either the interval estimate in Lemma 2 or the uniform density.
This also covers a zero variance in either individual direction. -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory Matrix Slicing.Frame
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {A : Cov n} {Z : Ω → Fin n → ℝ}

theorem Good.add_uniform_interval (h : Good A P Z) (hA : A.PosSemidef)
    (v w : Fin n → ℝ) (hw : 0 < quad (A + vecMulVec v v) w)
    (b u : ℝ) (hu : 0 < u) :
    (P.prod unif).real {a | |(w ⬝ᵥ (Z a.1 + xi a.2 • v)) - b| ≤
      u * Real.sqrt (quad (A + vecMulVec v v) w)} ≤ 64*u := by
  let q := quad (A + vecMulVec v v) w
  have he : q = quad A w + (w ⬝ᵥ v)^2 := by
    unfold q quad
    rw [add_mulVec,dotProduct_add,vecMulVec_mulVec,dotProduct_smul,
      dotProduct_comm v w,sq]
    rfl
  have hq : 0 < q := hw
  have h₀ := quad_nn hA w
  have hm : MeasurableSet {a : Ω × ℝ | |(w ⬝ᵥ (Z a.1 + xi a.2 • v)) - b| ≤
      u * Real.sqrt q} := by
    have hz := h.meas
    have hx := xi_continuous.measurable
    apply measurableSet_le _ measurable_const
    unfold dotProduct
    fun_prop
  have hc : 0 ≤ 64*u := by positivity
  rcases le_total ((w ⬝ᵥ v)^2) (quad A w) with hv|hv
  · have ha : 0 < quad A w := by linarith only [he,hq,hv]
    have hs : Real.sqrt q ≤ 2*Real.sqrt (quad A w) := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),mul_pow,
        Real.sq_sqrt hq.le,Real.sq_sqrt ha.le]
      linarith only [he,hv,h₀]
    rw [← Measure.prod_swap,map_measureReal_apply measurable_swap hm]
    refine Lift.prod_section_bound (measurable_swap hm) hc fun x => ?_
    refine (measureReal_mono ?_).trans
      ((h.interval w ha (b - xi x*(w ⬝ᵥ v)) (2*u) (by positivity)).trans_eq (by ring))
    intro z hz
    change |(w ⬝ᵥ (Z z + xi x • v)) - b| ≤ u * Real.sqrt q at hz
    change |w ⬝ᵥ Z z - (b - xi x*(w ⬝ᵥ v))| ≤ 2*u * Real.sqrt (quad A w)
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul,show ∀ a c : ℝ, a+c-b = a-(b-c) by
      intros; ring] at hz
    exact hz.trans ((mul_le_mul_of_nonneg_left hs hu.le).trans_eq (by ring))
  · have ha : 0 < |w ⬝ᵥ v| := by
      rw [abs_pos]
      intro hz
      rw [hz,zero_pow (by decide)] at he hv
      linarith only [he,hq,hv]
    have hs : Real.sqrt q ≤ 2*|w ⬝ᵥ v| := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),mul_pow,
        Real.sq_sqrt hq.le,sq_abs]
      linarith only [he,hv,h₀]
    refine Lift.prod_section_bound hm hc fun z => ?_
    refine (measureReal_mono ?_).trans
      ((unif_interval _ (b - w ⬝ᵥ Z z) (u * Real.sqrt q) ha (by positivity)).trans ?_)
    · intro x hx
      change |(w ⬝ᵥ (Z z + xi x • v)) - b| ≤ u * Real.sqrt q at hx
      change |(w ⬝ᵥ v)*xi x - (b - w ⬝ᵥ Z z)| ≤ u * Real.sqrt q
      rw [dotProduct_add,dotProduct_smul,smul_eq_mul] at hx
      rw [show (w ⬝ᵥ v)*xi x - (b - w ⬝ᵥ Z z) = w ⬝ᵥ Z z + xi x*(w ⬝ᵥ v) - b by ring]
      exact hx
    · rw [div_le_iff₀ ha]
      linarith only [mul_le_mul_of_nonneg_left hs hu.le,mul_pos hu ha]

theorem Good.add_uniform_normalized (h : Good A P Z) (hA : A.PosSemidef)
    (v w : Fin n → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hρ : 0 < quad (A + vecMulVec v v) w / ℓ^2) (b u : ℝ) (hu : 0 < u) :
    (P.prod unif).real {a | |(w ⬝ᵥ (Z a.1 + xi a.2 • v))/ℓ - b| ≤
      u * Real.sqrt (quad (A + vecMulVec v v) w / ℓ^2)} ≤ 64*u := by
  have hw := (div_pos_iff_of_pos_right (sq_pos_of_pos hℓ)).mp hρ
  refine (measureReal_mono ?_).trans (h.add_uniform_interval hA v w hw (ℓ*b) u hu)
  intro a ha
  let x := w ⬝ᵥ (Z a.1 + xi a.2 • v)
  change |x/ℓ - b| ≤ u * Real.sqrt (quad (A + vecMulVec v v) w / ℓ^2) at ha
  rw [div_sub' hℓ.ne',abs_div,abs_of_pos hℓ,Real.sqrt_div hw.le,
    Real.sqrt_sq hℓ.le,← mul_div_assoc] at ha
  exact (div_le_div_iff_of_pos_right hℓ).mp ha

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5.1, page 11. Smoothing by an independent uniform along one direction -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory Matrix Finset Slicing.Frame
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Cov n} {Z : Ω → Fin n → ℝ}

def smoothNoise (Z : Ω → Fin n → ℝ) (v : Fin n → ℝ) (a : Ω × ℝ) :=
  Z a.1 + xi a.2 • v

namespace Good
variable (h : Good A P Z)
include h

theorem smooth_meas (v : Fin n → ℝ) : Measurable (smoothNoise Z v) := by
  have hm := h.meas
  have hx := xi_continuous.measurable
  unfold smoothNoise
  fun_prop

theorem smooth_symm (v : Fin n → ℝ) :
    (P.prod unif).map (fun a => -smoothNoise Z v a) = (P.prod unif).map (smoothNoise Z v) := by
  let F : (Fin n → ℝ) × ℝ → Fin n → ℝ := fun z => z.1 + xi z.2 • v
  have hx := xi_continuous.measurable
  have hf : Measurable F := by unfold F; fun_prop
  have hn : Measurable (fun x => -Z x) := h.meas.neg
  have he : (fun a => -smoothNoise Z v a) = F ∘ Prod.map (fun x => -Z x) (fun t : ℝ => -t) := by
    funext a
    simp [F,smoothNoise,xi_neg,add_comm]
  rw [he,← Measure.map_map hf (hn.prodMap unif_neg.measurable),
    ← Measure.map_prod_map P unif hn unif_neg.measurable,h.symm,unif_neg.map_eq]
  change _ = (P.prod unif).map (F ∘ Prod.map Z id)
  rw [← Measure.map_map hf (h.meas.prodMap measurable_id),
    ← Measure.map_prod_map P unif h.meas measurable_id,Measure.map_id]

private theorem smooth_triangle (v : Fin n → ℝ) (a : Ω × ℝ) (i : Fin n) :
    |smoothNoise Z v a i| ≤ 8*Real.sqrt (A i i) + |v i| := by
  simp only [smoothNoise,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add (h.bound a.1 i) ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (xi_bound a.2)

theorem smooth_bound (hA : A.PosSemidef) (v : Fin n → ℝ) (a : Ω × ℝ) (i : Fin n) :
    |smoothNoise Z v a i| ≤ 9*Real.sqrt ((A + vecMulVec v v) i i) := by
  simp only [Matrix.add_apply,vecMulVec_apply,← sq]
  have h₁ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := A i i) (sq_nonneg (v i)))
  have h₂ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (a := (v i)^2)
    (show 0 ≤ A i i from hA.diag_nonneg))
  rw [Real.sqrt_sq_eq_abs] at h₂
  linarith only [h.smooth_triangle v a i,h₁,h₂]

theorem smooth_mean (v : Fin n → ℝ) : (∫ a, smoothNoise Z v a ∂P.prod unif) = 0 := by
  have hm := h.smooth_meas v
  have he := congrArg (fun μ => ∫ x : Fin n → ℝ, x ∂μ) (h.smooth_symm v)
  rw [integral_map (φ := fun a => -smoothNoise Z v a) hm.neg.aemeasurable (by fun_prop),
    integral_map hm.aemeasurable (by fun_prop),integral_neg] at he
  ext i
  exact eq_zero_of_neg_eq (congrFun he i)

variable [IsProbabilityMeasure P]

theorem smooth_integrable (v : Fin n → ℝ) : Integrable (smoothNoise Z v) (P.prod unif) := by
  have hm := h.smooth_meas v
  refine integrable_pi_iff.mpr fun i => Integrable.of_bound (by fun_prop)
    (8*Real.sqrt (A i i) + |v i|) (ae_of_all _ fun a => ?_)
  rw [Real.norm_eq_abs]
  exact h.smooth_triangle v a i

theorem smooth_sq_integrable (v : Fin n → ℝ) (i : Fin n) :
    Integrable (fun a => (smoothNoise Z v a i)^2) (P.prod unif) := by
  have hm := h.smooth_meas v
  exact bounded_sq_integrable (by fun_prop) (fun a => h.smooth_triangle v a i) _

omit h in
private theorem xi_zero : (∫ x, xi x ∂unif) = 0 := by
  apply eq_zero_of_neg_eq
  have he := integral_map (μ := unif) unif_neg.measurable.aemeasurable
    (f := xi) xi_continuous.aestronglyMeasurable
  rw [unif_neg.map_eq] at he
  simpa only [xi_neg,integral_neg] using he.symm

/-- Independence and the zero mean of the uniform eliminate the mixed term. -/
theorem smooth_moment (_hA : A.PosSemidef) (v : Fin n → ℝ) (i : Fin n) :
    (∫ a, (smoothNoise Z v a i)^2 ∂P.prod unif) ≤ 2 * (A + vecMulVec v v) i i := by
  have hm := h.meas
  have hi : Integrable (fun x => Z x i) P := Integrable.of_bound (by fun_prop)
    (8 * Real.sqrt (A i i)) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h.bound x i)
  have hx : Integrable xi unif := Integrable.of_bound xi_continuous.aestronglyMeasurable
    1 (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact xi_bound x)
  have hmixed := ((hi.const_mul (2 * v i)).mul_prod hx)
  have hs : Integrable (fun a : Ω × ℝ => (Z a.1 i)^2) (P.prod unif) :=
    bounded_sq_integrable (by fun_prop) (fun a : Ω × ℝ => h.bound a.1 i) _
  calc
    _ ≤ ∫ a, (Z a.1 i)^2 + (2*v i*Z a.1 i) * xi a.2 + (v i)^2 ∂P.prod unif := by
      refine integral_mono (h.smooth_sq_integrable v i)
        ((hs.add hmixed).add (integrable_const _)) (fun a => ?_)
      simp only [smoothNoise,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      have hxi : (xi a.2)^2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (xi_bound a.2)
      linarith only [mul_le_mul_of_nonneg_right hxi (sq_nonneg (v i))]
    _ ≤ _ := by
      rw [integral_add (f := fun a : Ω × ℝ => (Z a.1 i)^2 + 2*v i*Z a.1 i * xi a.2)
        (hs.add hmixed) (integrable_const _),integral_add hs hmixed,
        integral_fun_fst (fun x => (Z x i)^2),integral_prod_mul (fun x => 2*v i*Z x i) xi,
        xi_zero,integral_const,probReal_univ,probReal_univ,one_smul,one_smul,
        Matrix.add_apply,vecMulVec_apply]
      linarith only [h.moment i,sq_nonneg (v i)]

theorem smooth_trace (hA : A.PosSemidef) (v : Fin n → ℝ) :
    (∫ a, ∑ i, (smoothNoise Z v a i)^2 ∂P.prod unif) ≤ 2 * (A + vecMulVec v v).trace := by
  rw [integral_finsetSum _ (fun i _ => h.smooth_sq_integrable v i),Matrix.trace,mul_sum]
  exact sum_le_sum fun i _ => h.smooth_moment hA v i

end Good
end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5.1. The phase-one smoothing law for the optimizing covariance -/
noncomputable section
namespace Slicing.Paper.Height.Input
open MeasureTheory Finset Matrix Slicing.Frame Clip
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {K R : ℝ}

theorem Optimal.diag (h : x.Optimal S) (i : Fin n) : S i i ≤ s.d.Γ/s.d.p^2 := by
  have hh : 1 ≤ x.height := by linarith only [x.height_bounds.1]
  have ha : 0 < s.d.a := x.ha
  have hg : 0 < s.d.Γ := x.hΓ
  have hp := s.d.p_pos
  refine (h.upper i).trans ?_
  change (1-s.d.a)*s.d.Γ/(x.height*s.d.p)^2 ≤ _
  rw [mul_pow]
  refine (div_le_div_of_nonneg_right (mul_le_of_le_one_left hg.le
    (sub_le_self 1 ha.le)) (by positivity : 0 ≤ x.height^2*s.d.p^2)).trans ?_
  exact div_le_div_of_nonneg_left hg.le (by positivity)
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hh))

def W (x : Input w) (S : Cov n) {Ω : Type} (G : Ω → Fin n → ℝ) (j : Fin k) (a : Ω) :=
  (s.d.v j ⬝ᵥ G a)/Real.sqrt (x.l2 S j)

def rho (x : Input w) (S : Cov n) (j : Fin k) := quad S (s.d.v j)/x.l2 S j

structure Smoothing (x : Input w) (S : Cov n) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Ω → Fin n → ℝ) : Prop where
  meas : Measurable G
  symm : P.map (fun z => -G z) = P.map G
  mean : (∫ z, G z ∂P) = 0
  bound : ∀ z i, |G z i| ≤ s.d.r
  trace : (∫ z, ∑ i, (G z i)^2 ∂P) ≤ 2*S.trace
  moment : (∫ z, ∑ j, (x.W S G j z)^2 ∂P) ≤ 10*(∑ j, x.rho S j)
  interval : ∀ j, 0 < x.rho S j → ∀ b u, 0 < u →
    P.real {z | |x.W S G j z - b| ≤ u*Real.sqrt (x.rho S j)} ≤ 64*u

theorem Optimal.smoothing (h : x.Optimal S)
    (hf : s.data.finalRange = false) (hy : x.Y = 0)
    {p : Params s.data} (sc : p.Scale K R) :
    ∃ G : Samples n × ℝ → Fin n → ℝ, x.Smoothing S ((samples n).prod unif) G := by
  obtain ⟨⟨A,β⟩,⟨hA,hβ⟩,hs⟩ := h.mem
  change β ∈ Set.Icc 0 x.limit at hβ
  have hb : β = 0 := le_antisymm (by simpa [limit,hf] using hβ.2) hβ.1
  change x.base + A + β • vecMulVec x.d x.d = S at hs
  rw [hb,zero_smul,add_zero] at hs
  let v := Real.sqrt x.θ • w.Dstar
  have hv : A + vecMulVec v v = S := by
    rw [← hs,add_comm A]
    congr 1
    ext i j
    simp only [base,hy,zero_vecMulVec,add_zero,v,vecMulVec_apply,
      Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt x.hθ]
  obtain ⟨Z,hZ⟩ := lemma_two hA.1
  refine ⟨smoothNoise Z v,hZ.smooth_meas v,hZ.smooth_symm v,hZ.smooth_mean v,
    ?_,(hZ.smooth_trace hA.1 v).trans_eq (by rw [hv]),?_,?_⟩
  · intro z i
    refine (hZ.smooth_bound hA.1 v z i).trans ?_
    rw [hv]
    have ht : 1 ≤ Real.log R := by
      have hl := Real.log_le_log (show (0:ℝ) < 2^2 by norm_num)
        ((by norm_num : (2:ℝ)^2 ≤ 100).trans sc.scale_ge)
      rw [Real.log_pow,Nat.cast_ofNat] at hl
      linarith only [hl,Real.log_two_gt_d9]
    have hs' : 1000*(30*Real.log R)*Real.sqrt (S i i) ≤ s.d.r/12 :=
      sc.coordinate (h.diag i)
    linarith only [hs',mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg (S i i)),
      Real.sqrt_nonneg (S i i)]
  · simp only [W,div_pow,Real.sq_sqrt (h.l2_pos _).le]
    exact (h.smooth_moment hy hs.symm hA hZ).2
  · intro j hr b u hu
    have hl := Real.sqrt_pos.mpr (h.l2_pos j)
    have hp : 0 < quad (A + vecMulVec v v) (s.d.v j) / (Real.sqrt (x.l2 S j))^2 := by
      rw [hv,Real.sq_sqrt (h.l2_pos j).le]
      exact hr
    have h₁ := hZ.add_uniform_normalized hA.1 v (s.d.v j) hl hp b u hu
    rw [hv,Real.sq_sqrt (h.l2_pos j).le] at h₁
    exact h₁

theorem Smoothing.log_loss {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Fin n → ℝ}
    (hG : x.Smoothing S P G) (h : x.Optimal S)
    (j : Fin k) (Q : Measure Ψ) [IsFiniteMeasure Q]
    {z : Ψ → ℝ} (hz : Measurable z) (hR : 2 ≤ R) :
    let f := fun a : Ψ × (ℝ × ℝ) × Ω =>
      max (-Real.log (smoothA (x.W S G j) (x.μ j/Real.sqrt (x.l2 S j))
        (s.d.ε^2/x.l2 S j) ((R⁻¹)^120) (z a.1) a.2)) 0
    let ν := Q.prod ((unif.prod unif).prod P)
    Integrable f ν ∧ (∫ a, f a ∂ν) ≤ Q.real Set.univ * (2288 * Real.log R) := by
  have hl := h.l2_pos j
  have hw : Measurable (x.W S G j) := by
    have := hG.meas
    unfold W dotProduct
    fun_prop
  refine smooth_log_independent Q hz hw ?_ (div_nonneg (sq_nonneg _) hl.le)
    (div_nonneg (quad_nn h.psd _) hl.le) hR (hG.interval j)
  rw [div_pow,Real.sq_sqrt hl.le,← add_div,← add_div]
  exact div_self hl.ne'

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. The normalized estimate on the rows of the maximizing covariance -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Clip
theorem Trip.count_nonneg {n k r t : ℕ} {d : LogData n k} {U : Rows n t}
    {D : Fin n → ℝ} {F : Finset (Fin n)} {m : ℝ} {j : ℕ} {y : ℝ}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} (ht : Trip d U D F m μ a y j) (ω : α) : 0 ≤ a.N ω := by
  induction ht with
  | start => exact le_rfl
  | across _ _ _ _ _ ih => exact ih ω.1
  | insert _ _ _ _ _ ih => exact add_nonneg (ih ω) (Nat.cast_nonneg _)
end Slicing.Paper.Motion

namespace Slicing.Paper.Height.Input
open MeasureTheory Matrix Finset Slicing.Frame Clip Motion
open Slicing.Body (law)
variable {N n k r t j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : History α n r}

def center (x : Input w) (S : Cov n) (i : Fin k) := x.μ i / Real.sqrt (x.l2 S i)
def floorSq (x : Input w) (S : Cov n) (i : Fin k) := s.d.ε^2 / x.l2 S i

namespace Optimal
variable (h : x.Optimal S)
include h

theorem normalized (hU : cov U = S) (i : Fin k) :
    (x.center S i)^2 + x.floorSq S i +
      quad (cov U) (scaledRow s.d (x.l2 S) i) = 1 := by
  have hi := h.l2_pos i
  rw [Trip.scaled_quad h.l2_pos,hU,center,floorSq,div_pow,Real.sq_sqrt hi.le,
      ← add_div,← add_div]
  exact div_self hi.ne'

omit h in
private theorem combine {B A L ε R : ℝ} (hl : 1 ≤ L)
    (hb : 0 ≤ B) (ha : 0 ≤ A) (he : 0 ≤ ε) (hj : (j:ℝ) ≤ L)
    (hr : R ≤ 3*L^2*B) :
    10^10*ε*L^6*(R+(6*A+j*(B/L^150))) ≤ 10^11*ε*L^8*(B+A) := by
  have hl' := zero_lt_one.trans_le hl
  have h1 : (j:ℝ)*(B/L^150) ≤ B := by
    refine (mul_le_mul_of_nonneg_right
      (hj.trans (le_self_pow₀ hl (by norm_num : (150:ℕ) ≠ 0))) (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  have ht : R+(6*A+j*(B/L^150)) ≤ 10*L^2*(B+A) := by
    have hl2 := one_le_pow₀ hl (n := 2)
    linarith only [h1,hr,ha,hb,mul_le_mul_of_nonneg_right hl2 hb,mul_le_mul_of_nonneg_right hl2 ha]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 10^10*ε*L^6)).trans (by ring_nf; exact le_rfl)

set_option maxHeartbeats 500000 in
theorem small_sum_late {C y ε : ℝ} (hr : s.q.Rows s.rows s.c₁ C 1)
    (he : (s.d.E.card:ℝ) ≤ s.q.B) (h22 : w.Eq22)
    (ha : 1/s.d.L ≤ s.d.a) (hC : 1+4*C ≤ s.d.L)
    (hL : 100 ≤ s.d.L) (hΓ : s.d.L^200 ≤ s.d.Γ)
    (hU : cov U = S) (hj : (j:ℝ) ≤ s.d.L)
    (ht : Trip s.d U (w.Dstar+(x.D+x.Y)) w.F₀ x.height μ a y j)
    (b : Driver P) (hy : 1/s.d.L^3 ≤ y) (hym : y < x.height)
    (hε : 0 < ε) (hε' : ε < 1/32) :
    let ν := μ.prod (P.prod (law (t+r)))
    let a' := a.across U b 0 y x.height
    (∑ i, ν.real (a'.small U (w.Dstar+(x.D+x.Y)) (scaledRow s.d (x.l2 S) i)
      (x.center S i) (x.floorSq S i) ε)) ≤
      10^11*ε*s.d.L^8*(s.B' (x.D+x.Y) S+(∫ ω, a.N ω ∂μ)) := by
  intro ν a'
  have hl := zero_lt_one.trans_le s.d.L_ge
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hv := h.trip_valid hr he h22 ha hC hL hΓ ht
  have ht' := ht.across b le_rfl hy' hym
  have hv' := h.trip_valid hr he h22 ha hC hL hΓ ht'
  have hr' := h.rho_late hr he h22 ha hC
  have hN : 0 ≤ (∫ ω, a.N ω ∂μ) := integral_nonneg ht.count_nonneg
  have hB := s.q.bn.trans h.B'_ge
  have hA : 0 ≤ 6*(∫ ω, a.N ω ∂μ) + j*(s.B' (x.D+x.Y) S/s.d.L^150) := by positivity
  have hh : 3/2 ≤ x.height := le_trans (by norm_num) x.height_bounds.1
  have ht₁ := hv'.energy
  simp only [History.across,integral_fun_fst a.N,probReal_univ,one_smul] at ht₁
  refine (ht.small_sum b hh x.height_bounds.2.le hy hym
    (z := x.center S) (δ := x.floorSq S) h.l2_pos
    (fun i => div_nonneg (sq_nonneg _) (h.l2_pos i).le)
    (fun i => (h.normalized hU i).ge) hε hε' hA hv.energy ht₁).trans ?_
  rw [hU]
  exact combine s.d.L_ge hB hN hε.le hj hr'

end Optimal
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. The terminal logarithm in phase two -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory
variable {s b q d c δ F w e : ℝ}

theorem floor_of_norm {σ B μ R v D : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    (hσ : 0 < σ) (hD : 0 < D) (hD' : D = μ^2+σ^2+R)
    (hv : v^2 ≤ B^2) (hR : R ≤ B^2) (hc : 0 ≤ c)
    (ht : ((μ+v)^2+σ^2)/D + c < s^2) :
    Real.log (s^2 / (((μ+v)^2+σ^2)/D+c)) ≤ Real.log (6*B^2/σ^2) := by
  have h1 : ((μ+v)^2+σ^2)/D < 1/4 := by
    linarith only [ht,hc,pow_le_pow_left₀ hs.le hs' 2]
  have h2 : D ≤ 6*B^2 := by
    linarith only [hD', (div_lt_iff₀ hD).mp h1,hv,hR,sq_nonneg (μ+2*v),sq_nonneg σ]
  have h3 : σ^2/D ≤ ((μ+v)^2+σ^2)/D+c :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) hD.le).trans
      (le_add_of_nonneg_right hc)
  apply Real.log_le_log (by positivity)
  refine (div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) h3).trans ?_
  rw [div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left hD.le
    (pow_le_one₀ hs.le (by linarith))).trans h2) (sq_nonneg _)

theorem tail_of_floor (hs : 0 < s) (hd : 0 < d) (hc : 0 ≤ c) (hF : 0 ≤ F)
    (ht : (b+w+e)^2+(d+c) < s^2 →
      Real.log (s^2/((b+w+e)^2+(d+c))) ≤ F) :
    max 0 (Real.log (s^2/((b+w+e)^2+(d+c)))) ≤
      F*((if (b+w)^2+d+c < 16*s^2 then 1 else 0) + e^2/s^2) := by
  have h : 0 < (b+w+e)^2+(d+c) := by positivity
  have h₀ : 0 ≤ (if (b+w)^2+d+c < 16*s^2 then (1:ℝ) else 0) := by split <;> norm_num
  apply max_le (by positivity)
  rcases lt_or_ge ((b+w+e)^2+(d+c)) (s^2) with hv|hv
  · refine (ht hv).trans (le_mul_of_one_le_right hF ?_)
    split
    · exact le_add_of_nonneg_right (by positivity)
    · next h1 =>
      rw [zero_add,one_le_div (by positivity)]
      linarith only [hv,h1,hd,hc,sq_nonneg (b+w+2*e),sq_nonneg s]
  · exact (Real.log_nonpos (by positivity) ((div_le_one h).mpr hv)).trans (by positivity)

variable {α : Type} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]

def rare (b d s : ℝ) (w c : α → ℝ) := {ω | (b+w ω)^2+d+c ω < 16*s^2}

def loss (b d : ℝ) (w e c : α → ℝ) (ω : α) :=
  Real.log ((b+w ω)^2+(d+c ω)) - Real.log ((b+w ω+e ω)^2+(d+c ω))

set_option maxHeartbeats 700000 in
theorem mean_loss (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hb : b^2+d+q = 1) (hd : 0 < d) (hq : 0 ≤ q) (hF : 0 ≤ F)
    {w c e : α → ℝ} (hc : ∀ ω, 0 ≤ c ω)
    (hw : Measurable w) (hm : Measurable c) (hw₂ : Integrable (fun ω => (w ω)^2) P)
    (he : Integrable e P) (he₂ : Integrable (fun ω => (e ω)^2) P)
    (hi : Integrable c P) (he₀ : (∫ ω, e ω ∂P) = 0)
    (hl : Integrable (loss b d w e c) P)
    (ht : ∀ᵐ ω ∂P, (b+w ω+e ω)^2+(d+c ω) < s^2 →
      Real.log (s^2/((b+w ω+e ω)^2+(d+c ω))) ≤ F) :
    (∫ ω, loss b d w e c ω ∂P) ≤
      δ/s^2*((∫ ω, (w ω)^2 ∂P)+q+(∫ ω, c ω ∂P)) +
      (5/δ+F)/s^2*(∫ ω, (e ω)^2 ∂P) + F*P.real (rare b d s w c) := by
  let A := rare b d s w c
  have hA : MeasurableSet A :=
    measurableSet_lt (by fun_prop : Measurable fun ω => (b+w ω)^2+d+c ω) measurable_const
  have h₁ := he.const_mul (-2*b)
  have h₂ := ((hw₂.add (integrable_const q)).add hi).const_mul (δ/s^2)
  have h₃ := he₂.const_mul ((5/δ+F)/s^2)
  have h₄ := ((integrable_const (μ := P) (1:ℝ)).indicator hA).const_mul F
  refine (integral_mono_ae hl (((h₁.add h₂).add h₃).add h₄) ?_).trans ?_
  swap
  · rw [integral_add' ((h₁.add h₂).add h₃) h₄,integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂]
    simp only [integral_const_mul,he₀,mul_zero,zero_add]
    rw [integral_add' (hw₂.add (integrable_const q)) hi,integral_add' hw₂ (integrable_const q),
        integral_const,probReal_univ,one_smul,integral_indicator hA,setIntegral_const,smul_eq_mul,mul_one]
  · filter_upwards [ht] with ω hω
    simp only [Pi.add_apply,loss,Set.indicator,A,rare,Set.mem_ofPred_eq]
    refine (log_move hs hs' hb hd hq (hc ω) hδ hδ' (w ω) (e ω)).trans ?_
    refine (add_le_add le_rfl (tail_of_floor hs hd (hc ω) hF hω)).trans ?_
    exact le_of_eq (by ring)

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5.1. Integrability and scaling of the two logarithms at the exits -/
noncomputable section
namespace Slicing.Paper
open MeasureTheory Finset Matrix Slicing.Frame Clip Motion
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {N n k r t j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {a : History α n r} {U : Rows n t}

namespace Clip

theorem log_int {d : ℝ} (hd : 0 < d) {c z : α → ℝ}
    (hc : ∀ ω, 0 ≤ c ω) (hi : Integrable c μ) (hz : MemLp z 2 μ) :
    Integrable (fun ω => Real.log ((z ω)^2+(d+c ω))) μ := by
  have hu := hz.integrable_sq.add ((integrable_const d).add hi)
  refine (hu.add (integrable_const |Real.log d|)).mono' hu.aemeasurable.log.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  let y := (z ω)^2+(d+c ω)
  have h : d ≤ y := (le_add_of_nonneg_right (hc ω)).trans (le_add_of_nonneg_left (sq_nonneg _))
  change ‖Real.log y‖ ≤ y + |Real.log d|
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨?_,(Real.log_le_self (hd.le.trans h)).trans
    (le_add_of_nonneg_right (abs_nonneg _))⟩
  linarith only [Real.log_le_log hd h,hd,h,neg_abs_le (Real.log d)]

theorem loss_int {d : ℝ} (b : ℝ) (hd : 0 < d) {c z e : α → ℝ}
    (hc : ∀ ω, 0 ≤ c ω) (hi : Integrable c μ)
    (hz : Measurable z) (hz₂ : Integrable (fun ω => (z ω)^2) μ)
    (he : Integrable e μ) (he₂ : Integrable (fun ω => (e ω)^2) μ) :
    Integrable (loss b d z e c) μ := by
  have hb := (memLp_const b (μ := μ) (p := 2)).add
    ((memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mpr hz₂)
  exact (log_int hd hc hi hb).sub (log_int hd hc hi
    (hb.add ((memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr he₂)))
end Clip

namespace Height.Input
variable {x : Input w} {S : Cov n}

def origin (x : Input w) := w.Dstar+(x.D+x.Y)
def movement (x : Input w) (S : Cov n) (a : History α n r) (i : Fin k) :=
  a.projection x.origin (scaledRow s.d (x.l2 S) i)
def rate (x : Input w) (S : Cov n) (a : History α n r) (U : Rows n t)
    (i : Fin k) (ω : α) :=
  (a.y ω)^2*a.variance U (scaledRow s.d (x.l2 S) i) ω
def change (x : Input w) (S : Cov n) (a : History α n r) (Z : α → Fin n → ℝ)
    (i : Fin k) (ω : α) :=
  scaledRow s.d (x.l2 S) i ⬝ᵥ (Z ω - a.X ω)

theorem center_add (x : Input w) (S : Cov n) (i : Fin k) (X : Fin n → ℝ) :
    x.center S i + scaledRow s.d (x.l2 S) i ⬝ᵥ (X-x.origin) =
      (s.d.ell i + s.d.v i ⬝ᵥ X)/Real.sqrt (x.l2 S i) := by
  rw [center,Input.μ,w.g_eq,scaledRow,smul_dotProduct,smul_eq_mul,
    origin,dotProduct_sub,dotProduct_add,dotProduct_add,dotProduct_add]
  ring!

omit [MeasurableSpace α] in
theorem center_change (x : Input w) (S : Cov n) (i : Fin k)
    (a : History α n r) (Z : α → Fin n → ℝ) (ω : α) :
    x.center S i + x.movement S a i ω + x.change S a Z i ω =
      (s.d.ell i + s.d.v i ⬝ᵥ Z ω)/Real.sqrt (x.l2 S i) := by
  rw [movement,History.projection,change,add_assoc,← dotProduct_add,add_comm (a.X ω - _),
      sub_add_sub_cancel,center_add]

omit [MeasurableSpace α] in
theorem rate_nn (x : Input w) (S : Cov n) (a : History α n r) (U : Rows n t)
    (i : Fin k) (ω : α) : 0 ≤ x.rate S a U i ω :=
  mul_nonneg (sq_nonneg _) (quad_nn ((factor_psd U).add (factor_psd _)) _)

end Height.Input
end Slicing.Paper
end
end

@[expose] public section

/-! # §5.1. From the normalized logarithms back to the common objective -/
noncomputable section
namespace Slicing.Paper.Height.Input
open MeasureTheory Finset Matrix Slicing.Frame Clip Motion
variable {α : Type} {N n k r t j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {a : History α n r} {U : Rows n t} {x : Input w} {S : Cov n}

def atExit (a : History α n r) (U : Rows n t) (ω : α) :=
  (a.y ω)^2 • (cov U + cov (a.V ω))

namespace Optimal
variable (h : x.Optimal S)
include h

theorem log_scaled (i : Fin k) (X : Fin n → ℝ) (ω : α) :
    Real.log (((s.d.ell i + s.d.v i ⬝ᵥ X)/Real.sqrt (x.l2 S i))^2 +
        (x.floorSq S i + x.rate S a U i ω)) =
      Real.log ((s.d.ell i + s.d.v i ⬝ᵥ X)^2 +
        quad (atExit a U ω) (s.d.v i) + s.d.ε^2) - Real.log (x.l2 S i) := by
  have hi := h.l2_pos i
  have hh := s.d.eps_pos
  have hn := quad_nn ((factor_psd U).add (factor_psd (a.V ω))) (s.d.v i)
  rw [div_pow, Real.sq_sqrt hi.le, floorSq, rate, History.variance,
    Trip.scaled_quad h.l2_pos, ← mul_div_assoc, ← add_div, ← add_div]
  have he : quad (atExit a U ω) (s.d.v i) =
      (a.y ω)^2*quad (cov U + cov (a.V ω)) (s.d.v i) := by
    simp only [atExit,quad,smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [he,Real.log_div (by positivity) hi.ne', add_comm (s.d.ε^2), ← add_assoc]

theorem score_diff (a : History α n r) (U : Rows n t) (Z : α → Fin n → ℝ) (ω : α) :
    a.score s.d U ω - s.d.Fx (Z ω) (atExit a U ω) =
      ∑ i, Clip.loss (x.center S i) (x.floorSq S i) (x.movement S a i)
        (x.change S a Z i) (x.rate S a U i) ω := by
  unfold History.score LogData.Fx
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Clip.loss,x.center_change,movement,History.projection,x.center_add,
    h.log_scaled,h.log_scaled,sub_sub_sub_cancel_right]
  rfl

theorem floor_pos (i : Fin k) : 0 < x.floorSq S i :=
  div_pos (sq_pos_of_pos s.d.eps_pos) (h.l2_pos i)

theorem floor_bound (a : History α n r) (U : Rows n t) (Z : α → Fin n → ℝ) (ω : α)
    (i : Fin k) {B u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/2)
    (hZ : (s.d.v i ⬝ᵥ (Z ω - x.origin))^2 ≤ B^2) (hQ : quad S (s.d.v i) ≤ B^2) :
    let R := (x.center S i + x.movement S a i ω + x.change S a Z i ω)^2 +
      (x.floorSq S i + x.rate S a U i ω)
    R < u^2 → Real.log (u^2/R) ≤ Real.log (6*B^2/s.d.ε^2) := by
  have hi := h.l2_pos i
  have he : s.d.ell i + s.d.v i ⬝ᵥ Z ω = x.μ i + s.d.v i ⬝ᵥ (Z ω - x.origin) := by
    rw [Input.μ,w.g_eq,origin,dotProduct_sub,dotProduct_add,dotProduct_add,dotProduct_add]
    ring!
  dsimp only
  rw [x.center_change,he,div_pow,Real.sq_sqrt hi.le,floorSq,← add_assoc,← add_div]
  exact floor_of_norm hu hu' s.d.eps_pos hi rfl hZ hQ (x.rate_nn S a U i ω)
end Optimal
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1, page 12. Phase two with the actual rate of the terminal history -/
noncomputable section
namespace Slicing.Paper.Height.Input
open MeasureTheory Finset Matrix Slicing.Frame Clip Motion
variable {α : Type} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {N n k r t j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {a : History α n r} {U : Rows n t} {x : Input w} {S : Cov n}
    {Z : α → Fin n → ℝ} {B u δ : ℝ}

structure Clipped (x : Input w) (S : Cov n) (a : History α n r)
    (P : Measure α) (Z : α → Fin n → ℝ) (B : ℝ) : Prop where
  bounded : ∀ i, ∀ᵐ ω ∂P, (s.d.v i ⬝ᵥ (Z ω - x.origin))^2 ≤ B^2
  quad_le : ∀ i, quad S (s.d.v i) ≤ B^2
  int : ∀ i, Integrable (x.change S a Z i) P
  square : ∀ i, Integrable (fun ω => (x.change S a Z i ω)^2) P
  centered : ∀ i, (∫ ω, x.change S a Z i ω ∂P) = 0

def logDiff (x : Input w) (S : Cov n) (a : History α n r) (U : Rows n t)
    (Z : α → Fin n → ℝ) (i : Fin k) :=
  Clip.loss (x.center S i) (x.floorSq S i) (x.movement S a i)
    (x.change S a Z i) (x.rate S a U i)

namespace Optimal
variable (h : x.Optimal S)
include h

set_option maxHeartbeats 650000 in
theorem row_loss (ht : Trip s.d U x.origin w.F₀ x.height P a 0 j)
    (my : Measurable a.y) (hU : cov U = S) (hz : x.Clipped S a P Z B)
    (hu : 0 < u) (hu' : u ≤ 1/2) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hF : 0 ≤ Real.log (6*B^2/s.d.ε^2)) (i : Fin k) :
    let v := scaledRow s.d (x.l2 S) i
    let F := Real.log (6*B^2/s.d.ε^2)
    Integrable (x.logDiff S a U Z i) P ∧
    (∫ ω, x.logDiff S a U Z i ω ∂P) ≤
      δ/u^2*((∫ ω, (x.movement S a i ω)^2 ∂P)+x.rho S i+
        4*(∫ ω, a.variance U v ω ∂P)) +
      (5/δ+F)/u^2*(∫ ω, (x.change S a Z i ω)^2 ∂P) +
      F*P.real (a.small U x.origin v (x.center S i) (x.floorSq S i) u) := by
  intro v F
  have hm : 3/2 ≤ x.height := le_trans (by norm_num) x.height_bounds.1
  have ha := ht.tilted v hm x.height_bounds.2.le zero_lt_one
  have mc : Measurable (x.rate S a U i) := (my.pow_const 2).mul ha.mr
  have hc := x.rate_nn S a U i
  have hc' : ∀ᵐ ω ∂P, x.rate S a U i ω ≤ 4*a.variance U v ω := by
    filter_upwards [ht.base_boundary] with ω hw
    have hy : (a.y ω)^2 ≤ 4 := by
      rcases hw with hy|hy
      · rw [hy]; norm_num
      · rw [hy]
        nlinarith only [x.height_bounds.2,hm]
    exact mul_le_mul_of_nonneg_right hy
      (quad_nn ((factor_psd U).add (factor_psd (a.V ω))) v)
  have ic := (ha.ir.const_mul 4).mono' mc.aestronglyMeasurable (by
    filter_upwards [hc'] with ω hw
    rwa [Real.norm_eq_abs,abs_of_nonneg (hc ω)])
  have ht₁ := integral_mono_ae ic (ha.ir.const_mul 4) hc'
  rw [integral_const_mul] at ht₁
  have hl : Integrable (x.logDiff S a U Z i) P :=
    loss_int _ (h.floor_pos i) hc ic ha.mx ha.ix (hz.int i) (hz.square i)
  have hb := h.normalized hU i
  rw [Trip.scaled_quad h.l2_pos,hU] at hb
  have hq : 0 ≤ x.rho S i := div_nonneg (quad_nn h.psd _) (h.l2_pos i).le
  refine ⟨hl, (mean_loss hu (hu'.trans (by norm_num)) hd hd' hb (h.floor_pos i) hq hF hc
    ha.mx mc ha.ix (hz.int i) (hz.square i) ic (hz.centered i) hl ?_).trans ?_⟩
  · filter_upwards [hz.bounded i] with ω hw
    exact h.floor_bound a U Z ω i hu hu' hw (hz.quad_le i)
  · exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht₁) (by positivity)) le_rfl) le_rfl
end Optimal
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. Expected change of the total logarithm -/
noncomputable section
namespace Slicing.Paper.Height.Input.Optimal
open MeasureTheory Finset Matrix Slicing.Frame Clip Motion
variable {α : Type} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {N n k r t j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {a : History α n r} {U : Rows n t} {x : Input w} {S : Cov n}
    {Z : α → Fin n → ℝ} {B u δ : ℝ} (h : x.Optimal S)
include h

set_option maxHeartbeats 800000 in
theorem sum_loss (ht : Trip s.d U x.origin w.F₀ x.height P a 0 j)
    (my : Measurable a.y) (hU : cov U = S) (hz : x.Clipped S a P Z B)
    (hu : 0 < u) (hu' : u ≤ 1/2) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hF : 0 ≤ Real.log (6*B^2/s.d.ε^2)) :
    let F := Real.log (6*B^2/s.d.ε^2)
    let f := fun ω => a.score s.d U ω - s.d.Fx (Z ω) (atExit a U ω)
    Integrable f P ∧
    (∫ ω, f ω ∂P) ≤
      δ/u^2*(9*(∑ i, x.rho S i) + (2+8*s.d.L^3)*(∫ ω, a.extra s.d (x.l2 S) x.height ω ∂P)) +
      (5/δ+F)/u^2*(∑ i, ∫ ω, (x.change S a Z i ω)^2 ∂P) +
      F*∑ i, P.real (a.small U x.origin (scaledRow s.d (x.l2 S) i)
        (x.center S i) (x.floorSq S i) u) := by
  intro F f
  have hr := h.row_loss ht my hU hz hu hu' hd hd' hF
  have hf : f = fun ω => ∑ i, x.logDiff S a U Z i ω :=
    funext (h.score_diff a U Z)
  rw [hf]
  have hi (i : Fin k) (_ : i ∈ (univ : Finset (Fin k))) := (hr i).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  refine (sum_le_sum (s := univ) fun i _ => (hr i).2).trans ?_
  simp only [sum_add_distrib,← mul_sum]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl) le_rfl
  have hm : 3/2 ≤ x.height := le_trans (by norm_num) x.height_bounds.1
  have hw := ht.moment_sum hm x.height_bounds.2.le le_rfl (by linarith only [hm]) h.l2_pos
  have hv := ht.variance_sum hm x.height_bounds.2.le h.l2_pos
  rw [hU] at hw hv
  unfold movement rho
  linarith only [hw,hv]

end Slicing.Paper.Height.Input.Optimal
end
end

@[expose] public section

/-! # §5.1. The powers in the phase-two comparison -/
noncomputable section
namespace Slicing.Paper.Clip

private theorem sizes {L A R E : ℝ} (hl : 100 ≤ L)
    (hA : 0 ≤ A) (hr : R ≤ 3*L^2*A) (he : E ≤ 7*A) :
    9*R + (2+8*L^3)*E ≤ 100*L^3*A := by
  have hl1 : 1 ≤ L := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (one_le_pow₀ hl1 (n := 3)) hA
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl1 (by norm_num : (2:ℕ) ≤ 3)) hA
  linarith only [hr,h₁,h₂,hA,he,mul_le_mul_of_nonneg_left he (show 0 ≤ L^3 by positivity)]

set_option maxHeartbeats 650000 in
theorem phase_two {L A R E F X Y : ℝ} (hl : 100 ≤ L)
    (hA : 0 ≤ A) (hr : R ≤ 3*L^2*A) (he : E ≤ 7*A) (hf : 0 ≤ F) (hf' : F ≤ 30*L)
    (hx : X ≤ A/L^190) (hy : Y ≤ 10^11*(1/L^30)*L^8*A) :
    (1/L^95)/(1/L^30)^2*(9*R+(2+8*L^3)*E) +
      (5/(1/L^95)+F)/(1/L^30)^2*X + F*Y ≤ A/L^9 := by
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hF : 5/(1/L^95)+F ≤ 35*L^95 := by
    rw [one_div,div_inv_eq_mul]
    linarith only [hf',le_self_pow₀ h1 (by norm_num : (95:ℕ) ≠ 0)]
  have hX := mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ (5/(1/L^95)+F)/(1/L^30)^2)
  have h₂ := hX.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hF (sq_nonneg (1/L^30))) (by positivity))
  have h₃ := (mul_le_mul_of_nonneg_left hy hf).trans
    (mul_le_mul_of_nonneg_right hf' (by positivity))
  have h₄ := mul_le_mul_of_nonneg_left (sizes hl hA hr he)
    (by positivity : 0 ≤ (1/L^95)/(1/L^30)^2)
  refine (add_le_add (add_le_add h₄ h₂) h₃).trans ?_
  rw [show (1/L^95)/(1/L^30)^2*(100*L^3*A) = 100*A/L^32 by field_simp,
      show 35*L^95/(1/L^30)^2*(A/L^190) = 35*A/L^35 by field_simp,
      show 30*L*(10^11*(1/L^30)*L^8*A) = 3000000000000*A/L^21 by field_simp; ring]
  have h₅ := div_le_div_of_nonneg_left hA (by positivity)
    (pow_le_pow_right₀ h1 (by norm_num : (21:ℕ) ≤ 32))
  have h₆ := div_le_div_of_nonneg_left hA (by positivity)
    (pow_le_pow_right₀ h1 (by norm_num : (21:ℕ) ≤ 35))
  have h₇ : 4000000000000*(A/L^21) ≤ A/L^9 := by
    have hi : (4000000000000:ℝ) ≤ L^12 := le_trans (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hl 12)
    exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ A/L^21)).trans_eq
      (by field_simp)
  rw [mul_div_assoc,mul_div_assoc,mul_div_assoc]
  linarith only [h₅,h₆,h₇,show 0 ≤ A/L^21 by positivity]

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5.1. The phase-two error L⁻⁹(B' + E N) in the exit comparison -/
noncomputable section
namespace Slicing.Paper.Height.Input.Optimal
open MeasureTheory Finset Matrix Slicing.Frame Clip Motion
open Slicing.Body (law)
variable {N n k r t j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : History α n r}

private theorem extra_bound {N B L : ℝ} (hN : 0 ≤ N) (hb : 0 ≤ B)
    (hl : 100 ≤ L) (hj : (j:ℝ) ≤ L) :
    6*N+j*(B/L^150) ≤ 7*(B+N) := by
  have hp : 1 ≤ L := by linarith
  have h1 : (j:ℝ)*(B/L^150) ≤ B := by
    refine (mul_le_mul_of_nonneg_right
      (hj.trans (le_self_pow₀ hp (by norm_num : (150:ℕ) ≠ 0))) (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  linarith

set_option maxHeartbeats 900000 in
theorem clip_late (h : x.Optimal S) {C y B : ℝ} (hr : s.q.Rows s.rows s.c₁ C 1)
    (he : (s.d.E.card:ℝ) ≤ s.q.B) (h22 : w.Eq22)
    (ha : 1/s.d.L ≤ s.d.a) (hC : 1+4*C ≤ s.d.L)
    (hL : 100 ≤ s.d.L) (hΓ : s.d.L^200 ≤ s.d.Γ)
    (hU : cov U = S) (hj : (j:ℝ) ≤ s.d.L)
    (ht : Trip s.d U x.origin w.F₀ x.height μ a y j)
    (b : Driver P) (hy : 1/s.d.L^3 ≤ y) (hym : y < x.height)
    (hF : 0 ≤ Real.log (6*B^2/s.d.ε^2)) (hF' : Real.log (6*B^2/s.d.ε^2) ≤ 30*s.d.L) :
    let ν := μ.prod (P.prod (law (t+r)))
    let a' := a.across U b 0 y x.height
    let A := s.B' (x.D+x.Y) S+(∫ ω, a.N ω ∂μ)
    ∀ Z, x.Clipped S a' ν Z B →
      (∑ i, ∫ ω, (x.change S a' Z i ω)^2 ∂ν) ≤ A/s.d.L^190 →
      Integrable (fun ω => s.d.Fx (Z ω) (atExit a' U ω)) ν ∧
      s.d.Fx x.origin S + (∫ ω, a'.G ω ∂ν) ≤
        (∫ ω, s.d.Fx (Z ω) (atExit a' U ω) ∂ν) + A/s.d.L^9 := by
  intro ν a' A Z hz hz'
  have hl := zero_lt_one.trans_le s.d.L_ge
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  have ht' := ht.across b le_rfl hy' hym
  have hv := h.trip_valid hr he h22 ha hC hL hΓ ht'
  have hN : 0 ≤ (∫ ω, a.N ω ∂μ) := integral_nonneg ht.count_nonneg
  have hB := s.q.bn.trans h.B'_ge
  have hA := add_nonneg hB hN
  have hu : 1/s.d.L^30 < 1/32 :=
    one_div_lt_one_div_of_lt (by norm_num) (by
      linarith only [hL,le_self_pow₀ s.d.L_ge (by norm_num : (30:ℕ) ≠ 0)])
  have hd : 1/s.d.L^95 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ s.d.L_ge)
  have hc := h.small_sum_late hr he h22 ha hC hL hΓ hU hj ht b hy hym (by positivity) hu
  have hE := hv.energy
  simp only [History.across,integral_fun_fst a.N,probReal_univ,one_smul] at hE
  have hk := hE.trans (extra_bound hN hB hL hj)
  have hR := (h.rho_late hr he h22 ha hC).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN) (by positivity))
  obtain ⟨hi,hte⟩ := h.sum_loss ht' hv.my hU hz (by positivity)
    (hu.le.trans (by norm_num)) (by positivity) hd hF
  have hdiff := hte.trans (phase_two hL hA hR hk hF hF' hz' hc)
  have hout : Integrable (fun ω => s.d.Fx (Z ω) (atExit a' U ω)) ν := by
    have hsub : Integrable (fun ω => a'.score s.d U ω - (a'.score s.d U ω - s.d.Fx (Z ω) (atExit a' U ω))) ν := hv.iF.sub hi
    simpa only [sub_sub_cancel] using hsub
  refine ⟨hout,?_⟩
  have hcmp := hv.compare
  rw [hU] at hcmp
  rw [integral_sub hv.iF hout] at hdiff
  exact hcmp.trans (sub_le_iff_le_add'.mp hdiff)
end Slicing.Paper.Height.Input.Optimal
end
end

@[expose] public section

/-! # §5.1. The original Gaussian coordinates through every change of rate

All factors of the original covariance use the same samples. Changing
those factors leaves the height process and the realized jump lists unchanged.
-/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Finset Slicing.Frame Clip
open Slicing.Body (law)
variable {α Ω : Type} {n k r t j : ℕ} [MeasurableSpace Ω]
  {P : Measure Ω} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {m h l : ℝ} {a : History α n r}

def Driver.latent (b : Driver P) (l h m y : ℝ) (z : Fin t → ℝ)
    (e : Ω × (Fin (t+r) → ℝ)) :=
  if y = h then z + Real.sqrt (b.duration (h-l) (m-l) e.1) • splitLeft t r e.2 else z

theorem base_latent (b : Driver P) (l : ℝ) {ξ : α → Fin t → ℝ}
    (hx : ∀ ω, a.base D ω = vector U (ξ ω)) (z : α × Ω × (Fin (t+r) → ℝ)) :
    (a.across U b l h m).base D z =
      vector U (b.latent l h m (a.y z.1) (ξ z.1) z.2) := by
  rw [a.base_across,hx]
  unfold Driver.nextX Driver.latent
  split
  · simp only [Driver.displacement,horizontal,vector_combine]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,vector,gaussian,
      mul_add,sum_add_distrib,mul_sum,Pi.zero_apply,zero_mul,sum_const_zero,add_zero]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  · rfl

open ProbabilityTheory
variable [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem law_neg (t : ℕ) :
    MeasurePreserving (fun x : Fin t → ℝ => -x) (law t) (law t) := by
  refine measurePreserving_pi _ _ (f := fun (_ : Fin t) (x : ℝ) => -x) ?_
  exact fun _ => ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩

structure Tracks (d : LogData n k) (U : Rows n t) (D : Fin n → ℝ) (F : Finset (Fin n))
    (m : ℝ) (μ : Measure α) [IsProbabilityMeasure μ] (a : History α n r)
    (h : ℝ) (j : ℕ) (ξ : α → Fin t → ℝ) (J : α → α) : Prop where
  trip : Trip d U D F m μ a h j
  meas : Measurable ξ
  preserving : MeasurePreserving J μ μ
  height : ∀ ω, a.y (J ω) = a.y ω
  neg : ∀ ω, ξ (J ω) = -ξ ω
  eq : ∀ ω, a.base D ω = vector U (ξ ω)
  realize : ∀ V : Rows n t, ∃ b : History α n r, Trip d V D F m μ b h j ∧
    b.y = a.y ∧ ∀ ω, b.base D ω = vector V (ξ ω)

namespace Tracks
variable {ξ : α → Fin t → ℝ} {J : α → α}

theorem across (ht : Tracks d U D F m μ a h j ξ J) [IsProbabilityMeasure P]
    (b : Driver P) (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) :
    Tracks d U D F m (μ.prod (P.prod (law (t+r)))) (a.across U b l h m) l j
      (fun z => b.latent l h m (a.y z.1) (ξ z.1) z.2)
      (Prod.map J (Prod.map id (fun g => -g))) := by
  refine ⟨ht.trip.across b hl hlh hhm, ?_,
    ht.preserving.prod ((MeasurePreserving.id _).prod (law_neg _)),?_,?_,base_latent b l ht.eq,?_⟩
  · have hy := ht.trip.base_y_meas
    have hx := ht.meas
    have hs := (splitLeft_preserving t r).measurable
    have hd := b.duration_meas (h-l) (m-l)
    unfold Driver.latent
    refine Measurable.ite (measurableSet_eq_fun (hy.comp measurable_fst) measurable_const) ?_
      (ht.meas.comp measurable_fst)
    fun_prop
  · intro z
    simp only [History.across,Prod.map_fst,Prod.map_snd,ht.height,id_eq]
  · intro z
    simp only [Driver.latent,Prod.map_fst,Prod.map_snd,ht.height,ht.neg,id_eq]
    split
    · rw [show splitLeft t r (-z.2.2) = -splitLeft t r z.2.2 from rfl,smul_neg,neg_add]
    · rfl
  · intro V
    obtain ⟨c,hc,hy,hb⟩ := ht.realize V
    refine ⟨_,hc.across b hl hlh hhm,?_,?_⟩
    · simp only [History.across,hy]
    · intro z
      rw [base_latent b l hb,hy]

end Tracks

theorem Trip.tracks (ha : Trip d U D F m μ a h j) :
    ∃ ξ J, Tracks d U D F m μ a h j ξ J := by
  induction ha with
  | start =>
    refine ⟨fun _ => 0,id,.start,measurable_const,MeasurePreserving.id _,fun _ => rfl,
      by simp,?_,?_⟩
    · intro ω
      ext i
      simp [History.base,History.start,vector,gaussian]
    · intro V
      refine ⟨_,.start,rfl,?_⟩
      intro ω
      ext i
      simp [History.base,History.start,vector,gaussian]
  | across _ b hl hlh hhm ih =>
    obtain ⟨ξ,J,ht⟩ := ih
    exact ⟨_,_,ht.across b hl hlh hhm⟩
  | insert _ M miss hh half ih =>
    obtain ⟨ξ,J,ht⟩ := ih
    refine ⟨ξ,J,ht.trip.insert M miss hh half,ht.meas,ht.preserving,ht.height,ht.neg,ht.eq,?_⟩
    intro V
    obtain ⟨c,hc,hy,hb⟩ := ht.realize V
    have hm : c.Missed M := fun ω hω => miss ω (by rwa [← hy])
    exact ⟨_,hc.insert M hm hh half,hy,hb⟩
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. Centering and clipping on the original Gaussian coordinates -/
noncomputable section
namespace Slicing.Paper.Motion.Tracks
open MeasureTheory Matrix Finset Slicing.Frame Clip
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {n k r t j : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {m h R L : ℝ} {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}

theorem odd_mean (ht : Tracks d U D F m μ a h j ξ J)
    {g : α → ℝ} (hg : Measurable g) (ho : ∀ ω, g (J ω) = -g ω) :
    (∫ ω, g ω ∂μ) = 0 := by
  have he : (∫ ω, g ω ∂μ) = ∫ ω, g (J ω) ∂μ := by
    conv_lhs => rw [← ht.preserving.map_eq]
    exact integral_map ht.preserving.measurable.aemeasurable hg.aestronglyMeasurable
  simp only [ho,integral_neg] at he
  linarith

def limit (R x : ℝ) := max (-R) (min R x)

theorem limit_abs (hR : 0 ≤ R) (x : ℝ) : |limit R x| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hR) (min_le_left _ _)⟩

theorem limit_neg (hR : 0 ≤ R) (x : ℝ) : limit R (-x) = -limit R x := by
  unfold limit
  cases le_total x R <;> cases le_total (-R) x <;> grind

theorem limit_square (hR : 0 ≤ R) (x : ℝ) : limit R x ^ 2 ≤ x^2 := by
  rw [← sq_abs,← sq_abs x]
  apply pow_le_pow_left₀ (abs_nonneg _)
  by_cases hx : |x| ≤ R
  · obtain ⟨hl,hu⟩ := abs_le.mp hx
    rw [limit,min_eq_right hu,max_eq_right hl]
  · exact (limit_abs hR x).trans (le_of_not_ge hx)

theorem linear (ht : Tracks d U D F m μ a 0 j ξ J) (V : Rows n t) (i : Fin n) :
    Integrable (fun ω => vector V (ξ ω) i ^ 2) μ ∧
    (∫ ω, vector V (ξ ω) i ^ 2 ∂μ) = (m-1)*cov V i i := by
  obtain ⟨b,hb,_,he⟩ := ht.realize V
  simpa only [he,quad,single_one_dotProduct,mulVec_single_one,Matrix.col_apply] using
    hb.base_terminal (Pi.single i 1)

theorem coordinate_clip (ht : Tracks d U D F m μ a 0 j ξ J) (V : Rows n t) (i : Fin n)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) (hL : 100 ≤ L)
    (hR : 1000*(30*Real.log L)*Real.sqrt (cov V i i) ≤ R) :
    let e := fun ω => limit R (vector V (ξ ω) i) - vector V (ξ ω) i
    Integrable (fun ω => (e ω)^2) μ ∧
      (∫ ω, (e ω)^2 ∂μ) ≤ (L⁻¹)^250*cov V i i := by
  obtain ⟨b,hb,_,he⟩ := ht.realize V
  have hr : 1000*(30*Real.log L)*Real.sqrt (quad (cov V) (Pi.single i 1)) ≤ R := by
    simpa only [quad,single_one_dotProduct,mulVec_single_one,Matrix.col_apply] using hR
  simpa only [limit,he,quad,single_one_dotProduct,mulVec_single_one,Matrix.col_apply] using
    hb.base_clip (Pi.single i 1) hm hm' hL hr

theorem centered (ht : Tracks d U D F m μ a h j ξ J) (V : Rows n t) (i : Fin n)
    (hR : 0 ≤ R) :
    (∫ ω, limit R (vector V (ξ ω) i) - vector V (ξ ω) i ∂μ) = 0 := by
  refine ht.odd_mean ?_ (fun ω => ?_)
  · have hξ := ht.meas
    unfold limit vector gaussian
    fun_prop
  · have he : vector V (ξ (J ω)) i = -vector V (ξ ω) i := by
      simp [ht.neg,vector,gaussian,mul_neg,sum_neg_distrib]
    rw [he,limit_neg hR]
    ring

end Slicing.Paper.Motion.Tracks
end
end

@[expose] public section

/-! # Section 5.1, page 11. The diagonal bound along every history

The list of actual jumps is recovered at each sample point. An
insertion appends its rate and its number of selected vectors. A
transition across heights leaves these quantities unchanged. -/
noncomputable section
namespace Slicing.Paper.Motion.Trip
open MeasureTheory Matrix Finset Slicing.Frame Clip
variable {n k t r j : ℕ} {d : LogData n k} {U : Rows n t}
    {D : Fin n → ℝ} {F : Finset (Fin n)} {m h : ℝ}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r}

theorem rates (ht : Trip d U D F m μ a h j) (ω : α) :
    ∃ y : Fin j → ℝ, ∃ J : ∀ i, Jump n F d.p d.L (y i),
      (∀ i, 1/d.L^3 ≤ y i) ∧
      (∑ i, (J i).rate) = cov (a.V ω) ∧ (∑ i, ((J i).count:ℝ)) = a.N ω := by
  induction ht with
  | start =>
    refine ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,?_,?_⟩
    · ext i l
      simp [History.start,cov]
    · simp [History.start]
  | across _ _ _ _ _ ih => exact ih ω.1
  | @insert α _ μ _ r j a h old M miss hh half ih =>
    obtain ⟨y,J,hy,hJ,hN⟩ := ih ω
    let L : Fin (j+1) → (Σ z : ℝ, Jump n F d.p d.L z) :=
      Fin.cons ⟨h,M.J ω⟩ (fun i => ⟨y i,J i⟩)
    refine ⟨fun i => (L i).1,fun i => (L i).2,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [L,Fin.cons_zero] using hh
      | succ i => simpa only [L,Fin.cons_succ] using hy i
    · rw [Fin.sum_univ_succ]
      change (M.J ω).rate + (∑ i, (J i).rate) = _
      simp only [hJ,History.insert,cov_combine,M.cov_factor]
      exact add_comm _ _
    · rw [Fin.sum_univ_succ]
      change ((M.J ω).count:ℝ) + (∑ i, ((J i).count:ℝ)) = _
      simp only [hN,History.insert]
      exact add_comm _ _

variable {q : MoveData n k} {w : Move q} {x : Height.Input w} {S : Cov n}

theorem jump_caps (ht : Trip q.d U D w.F₀ x.height μ a h j)
    (hopt : x.Optimal S) (hU : cov U = S) (hj : (j:ℝ) ≤ q.d.L)
    (hΓ : q.d.L^200 ≤ q.d.Γ) (ha : 1/q.d.L ≤ q.d.a) (hL : 100 ≤ q.d.L) (ω : α) :
    (x.height^2 • (cov U + cov (a.V ω))).PosSemidef ∧
      ∀ i, (x.height^2 • (cov U + cov (a.V ω))) i i ≤ q.d.Γ/q.d.p^2 := by
  obtain ⟨y,J,hy,hJ,_⟩ := ht.rates ω
  rw [hU,← hJ]
  exact hopt.jump_caps J hy hj hΓ ha hL

theorem jump_allowed (ht : Trip q.d U D w.F₀ x.height μ a h j)
    (hopt : x.Optimal S) (hU : cov U = S) (hj : (j:ℝ) ≤ q.d.L)
    (hΓ : q.d.L^200 ≤ q.d.Γ) (ha : 1/q.d.L ≤ q.d.a) (hL : 100 ≤ q.d.L) (ω : α)
    {Y : Fin n → ℝ} (hY : ‖Y‖ ≤ q.d.r) :
    q.d.allowed Y (x.height^2 • (cov U + cov (a.V ω))) :=
  ⟨hY,ht.jump_caps hopt hU hj hΓ ha hL ω⟩

end Slicing.Paper.Motion.Trip
end
end

@[expose] public section

/-! # §5.1. The accumulated extra motion as a history with zero original rate -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Finset Slicing.Frame Clip

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {n t r k j : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
    {F : Finset (Fin n)} {h m q : ℝ} {a : History α n r}

namespace Trip

theorem extra_only (ha : Trip d U D F m μ a h j) :
    ∃ b : History α n r, Trip d (0 : Rows n t) 0 F m μ b h j ∧
      b.y = a.y ∧ b.X = a.Z ∧ b.V = a.V := by
  induction ha with
  | start => exact ⟨_,.start,rfl,rfl,rfl⟩
  | across _ B hl hlh hhm ih =>
    obtain ⟨c,hc,hy,hx,hv⟩ := ih
    refine ⟨_,hc.across B hl hlh hhm,?_,?_,?_⟩ <;>
      simp only [History.across,hy,hx,hv]
  | insert _ M miss hh half ih =>
    obtain ⟨c,hc,hy,hx,hv⟩ := ih
    have hm : c.Missed M := fun ω hω => miss ω (by rwa [← hy])
    refine ⟨_,hc.insert M hm hh half,hy,hx,?_⟩
    simp only [History.insert,hv]

theorem extra_tilt (ha : Trip d U D F m μ a h j) (v : Fin n → ℝ)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) (hq : 0 < q) :
    Tilted μ a.y (fun ω => v ⬝ᵥ a.Z ω) (fun ω => quad (cov (a.V ω)) v) q := by
  obtain ⟨b,hb,hy,hx,hv⟩ := ha.extra_only
  have hz : cov (0 : Rows n t) = 0 := by ext; simp [cov]
  have H := hb.tilted v hm hm' hq
  change Tilted μ b.y (fun ω => v ⬝ᵥ (b.X ω - 0)) (fun ω => quad (cov (0 : Rows n t) + cov (b.V ω)) v) q at H
  simpa only [hy,hx,hv,sub_zero,hz,zero_add] using H

theorem extra_rate (ha : Trip d U D F m μ a h j) (i : Fin n) (ω : α)
    (hj : (j:ℝ) ≤ d.L) :
    cov (a.V ω) i i ≤ 2*d.L^10/d.p^2 := by
  obtain ⟨y,J,hy,hs,_⟩ := ha.rates ω
  rw [← hs,Matrix.sum_apply]
  have hp := d.p_pos
  have hl := zero_lt_one.trans_le d.L_ge
  refine (sum_le_sum fun l _ => (J l).rate_diag hp d.L_ge (hy l) i).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 2*d.L^9/d.p^2)).trans_eq
    (by ring)

theorem extra_zero (ha : Trip d U D F m μ a h j) (i : Fin n) (hi : i ∉ F)
    (ω : α) : a.Z ω i = 0 := by
  induction ha with
  | start => rfl
  | insert _ _ _ _ _ ih => exact ih ω
  | @across α Ω _ _ μ P _ _ r j a h l old B hl hlh hhm ih =>
    obtain ⟨y,J,hy,hs,_⟩ := old.rates ω.1
    have hz : ∑ z, (a.V ω.1 i z)^2 = 0 := by
      rw [show (∑ z, (a.V ω.1 i z)^2) = cov (a.V ω.1) i i from
        by simp only [cov,of_apply,sq],← hs,Matrix.sum_apply]
      exact sum_eq_zero fun z _ => (J z).rate_off i hi i
    have hh := (sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (a.V ω.1 i z))).mp hz
    have hz' (z) : a.V ω.1 i z = 0 := sq_eq_zero_iff.mp (hh z (mem_univ _))
    simp only [History.across,Driver.nextX]
    split
    · simp [Driver.displacement,horizontal,vector_zero_left,vector,gaussian,hz',ih]
    · exact ih ω.1

end Trip
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. Clipping and recentering the total additional motion

The tilted test with zero original rate estimates the sum directly.
Only the extra displacement is changed at the terminal point. The
preceding jump lists and all the logarithmic gains are kept fixed.
-/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Finset Matrix Slicing.Frame Clip

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m L Q R : ℝ}

def truncError (R : ℝ) (X : α → ℝ) (ω : α) := Tracks.limit R (X ω) - X ω

theorem Tilted.relative_error {X y V : α → ℝ} (h : Tilted μ y X V Q)
    (hy : ∀ᵐ ω ∂μ, 0 ≤ y ω ∧ y ω ≤ 2) (hq : 0 < Q) (hv : ∀ ω, V ω ≤ Q)
    (hL : 100 ≤ L) (hR : 1000*(30*Real.log L)*Real.sqrt Q ≤ R) :
    Integrable (fun ω => truncError R X ω ^ 2) μ ∧
      (∫ ω, truncError R X ω ^ 2 ∂μ) ≤ (L⁻¹)^250*(∫ ω, X ω ^ 2 ∂μ) := by
  have hp : 0 < L := by linarith
  have hc := h.cosh hy
  have hs : {ω | V ω ≤ Q} = Set.univ := Set.eq_univ_of_forall hv
  simp only [hs,Set.indicator_univ] at hc
  have hl := hc.1.const_mul ((L⁻¹)^250*Q/2)
  have hpt (ω) := cosh_clipping_pointwise hq hL hR (X ω)
  have hi : Integrable (fun ω => truncError R X ω ^ 2) μ := by
    apply hl.mono_nonneg _ (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hpt)
    have := h.mx
    fun_prop
  refine ⟨hi,(integral_mono hi hl hpt).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hc.2 (by positivity :
    0 ≤ (L⁻¹)^250*Q/2)).trans_eq (by field_simp)

def centeredError (μ : Measure α) (R : ℝ) (X : α → ℝ) (ω : α) :=
  truncError R X ω - ∫ u, truncError R X u ∂μ

theorem centeredError_properties {X : α → ℝ} (hx : Measurable X)
    (hi : Integrable (fun ω => truncError R X ω ^ 2) μ) :
    Integrable (centeredError μ R X) μ ∧
    (∫ ω, centeredError μ R X ω ∂μ) = 0 ∧
    Integrable (fun ω => centeredError μ R X ω ^ 2) μ ∧
    (∫ ω, centeredError μ R X ω ^ 2 ∂μ) ≤ ∫ ω, truncError R X ω ^ 2 ∂μ := by
  have hm : Measurable (truncError R X) := by
    unfold truncError Tracks.limit
    fun_prop
  have h₀ := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  have h₁ := h₀.integrable (by norm_num)
  let A := ∫ u, truncError R X u ∂μ
  refine ⟨h₁.sub (integrable_const A),?_,(h₀.sub (memLp_const A)).integrable_sq,?_⟩
  · simp only [centeredError]
    rw [integral_sub h₁ (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  · have he (ω) : centeredError μ R X ω ^ 2 =
        truncError R X ω ^ 2 - (2*A)*truncError R X ω + A^2 := by
      change (truncError R X ω - A)^2 = _
      ring
    simp_rw [he]
    have hi₁ : Integrable (fun ω => truncError R X ω ^ 2 - (2*A)*truncError R X ω) μ := hi.sub (h₁.const_mul _)
    rw [integral_add hi₁ (integrable_const _),
      integral_sub hi (h₁.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul]
    change _ - 2*A*A + A^2 ≤ _
    linarith only [sq_nonneg A]

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. The exact first moment of the additional motions -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Finset Matrix Slicing.Frame Clip
open Slicing.Body (law)
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {n t r k j : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
    {F : Finset (Fin n)} {h m q : ℝ} {a : History α n r}
namespace Trip

theorem extra_int (ha : Trip d U D F m μ a h j) (i : Fin n) (hm : 3/2 ≤ m) (hm' : m ≤ 2) :
    Measurable (fun ω => a.Z ω i) ∧ Integrable (fun ω => a.Z ω i) μ ∧
      Integrable (fun ω => a.Z ω i^2) μ := by
  have ht := ha.extra_tilt (Pi.single i 1) hm hm' zero_lt_one
  have hx := ht.mx
  have hi := ht.ix
  simp only [single_one_dotProduct] at hx hi
  exact ⟨hx,((memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mpr hi).integrable
    (by norm_num),hi⟩

theorem extra_mean (ha : Trip d U D F m μ a h j) (i : Fin n) (hm : 3/2 ≤ m) (hm' : m ≤ 2) :
    (∫ ω, a.Z ω i ∂μ) = 0 := by
  induction ha with
  | start => simp [History.start]
  | insert _ _ _ _ _ ih => exact ih
  | @across α Ω _ _ μ P _ _ r j a h l old b hl hlh hhm ih =>
    have hi := ((old.across b hl hlh hhm).extra_int i hm hm').2.1
    rw [integral_prod _ hi,← ih]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    let V := combine (0 : Rows n t) (a.V ω)
    by_cases hy : a.y ω = h
    · have hx := b.displacement_integrable V (Pi.single i 1) (sub_pos.mpr hlh)
        (sub_lt_sub_right hhm l)
      have hg := b.displacement_mean V (Pi.single i 1) (sub_pos.mpr hlh)
        (sub_lt_sub_right hhm l)
      simp only [single_one_dotProduct] at hx hg
      simp only [History.across,Driver.nextX,ite_eq_left hy,Pi.add_apply]
      rw [integral_add (integrable_const _) hx,integral_const,probReal_univ,one_smul,hg,add_zero]
    · simp only [History.across,Driver.nextX,ite_eq_right hy,integral_const,probReal_univ,one_smul]

end Trip

theorem centeredError_abs {R : ℝ} {X : α → ℝ} (hR : 0 ≤ R)
    (hi : Integrable X μ) (hx : (∫ ω, X ω ∂μ) = 0) (ω : α) :
    |X ω + centeredError μ R X ω| ≤ 2*R := by
  have hm := hi.aemeasurable
  have hc : Integrable (fun z => Tracks.limit R (X z)) μ :=
    (integrable_const R).mono' (by unfold Tracks.limit; fun_prop)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact Tracks.limit_abs hR _)
  have h₀ : |∫ z, Tracks.limit R (X z) ∂μ| ≤ R := by
    refine abs_integral_le_integral_abs.trans ?_
    exact (integral_mono hc.abs (integrable_const _) (fun z => Tracks.limit_abs hR _)).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])
  unfold centeredError truncError
  rw [integral_sub hc hi,hx,sub_zero]
  rw [show ∀ a b c : ℝ, a+(b-a-c) = b-c by intros; ring]
  exact (abs_sub _ _).trans ((add_le_add (Tracks.limit_abs hR _) h₀).trans_eq (by ring))
end Slicing.Paper.Motion
end
end
