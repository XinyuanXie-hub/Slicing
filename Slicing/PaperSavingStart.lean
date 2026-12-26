module

public import Slicing.PaperAllowance
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Slicing.PaperSavingDuration
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-! # Section 5, page 9. The clipped trial at a baseline optimizer

The trial uses the same Gaussian coordinates in every row. Symmetry
removes the linear functional, and a union bound controls the event
on which this trial differs from the original Gaussian vector. -/
noncomputable section
namespace Slicing.Paper.Clip
open Finset Matrix MeasureTheory ProbabilityTheory Slicing.Frame
open Slicing.Body (law)
variable {n m : ℕ} {r L : ℝ}

def trial (r : ℝ) (V : Rows n m) (g : Fin m → ℝ) (i : Fin n) :=
  max (-(r/8)) (min (r/8) (gaussian (V i) g))

theorem trial_continuous (r : ℝ) (V : Rows n m) : Continuous (trial r V) := by
  unfold trial gaussian
  fun_prop

variable (V : Rows n m)

theorem trial_bound (hr : 0 ≤ r) (g : Fin m → ℝ) (i : Fin n) :
    |trial r V g i| ≤ r/8 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [hr]) (min_le_left _ _)⟩

theorem trial_norm (hr : 0 ≤ r) (g : Fin m → ℝ) :
    ‖trial r V g‖ ≤ r/8 :=
  (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r/8)).mpr fun i =>
    (Real.norm_eq_abs _).trans_le (trial_bound V hr g i)

theorem trial_abs (hr : 0 ≤ r) (g : Fin m → ℝ) (i : Fin n) :
    |trial r V g i| ≤ |gaussian (V i) g| := by
  have h := abs_nonneg (gaussian (V i) g)
  refine abs_le.mpr ⟨?_,max_le (by linarith only [hr,h])
    ((min_le_right _ _).trans (le_abs_self _))⟩
  exact le_max_of_le_right (le_min (by linarith only [hr,h]) (neg_abs_le _))

private theorem odd_cut {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    max (-b) (min b (-x)) = -max (-b) (min b x) := by
  rcases le_total x (-b) with h|h
  · rw [min_eq_left (by linarith),max_eq_right (by linarith),min_eq_right (by linarith),
      max_eq_left h,neg_neg]
  rcases le_total x b with hx|hx
  · rw [min_eq_right (by linarith),max_eq_right (by linarith),min_eq_right hx,max_eq_right h]
  · rw [min_eq_right (by linarith),max_eq_left (by linarith),min_eq_left hx,
      max_eq_right (by linarith)]

theorem trial_neg (hr : 0 ≤ r) (g : Fin m → ℝ) : trial r V (-g) = -trial r V g := by
  funext i
  have hg : gaussian (V i) (-g) = -gaussian (V i) g := by
    simp [gaussian,mul_neg,sum_neg_distrib]
  simp only [trial,hg,Pi.neg_apply]
  exact odd_cut (by positivity) _

private theorem sample_neg (m : ℕ) :
    MeasurePreserving (fun x : Fin m → ℝ => -x) (law m) (law m) := by
  refine measurePreserving_pi _ _ (f := fun (_ : Fin m) (x : ℝ) => -x) ?_
  exact fun _ => ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩

theorem trial_symmetric (hr : 0 ≤ r) :
    (law m).map (fun g => -trial r V g) = (law m).map (trial r V) := by
  have h : (fun g => -trial r V g) = trial r V ∘ (fun g => -g) :=
    funext fun g => (trial_neg V hr g).symm
  rw [h,← Measure.map_map (trial_continuous r V).measurable (sample_neg m).measurable,
    (sample_neg m).map_eq]

theorem trial_sq_integrable (hr : 0 ≤ r) (i : Fin n) :
    Integrable (fun g => (trial r V g i)^2) (law m) :=
  bounded_sq_integrable ((measurable_pi_apply i).comp (trial_continuous _ _).measurable)
    (fun g => trial_bound V hr g i) _

theorem trial_moment (hr : 0 ≤ r) (i : Fin n) :
    (∫ g, (trial r V g i)^2 ∂law m) ≤ ∑ l, (V i l)^2 :=
  (integral_mono (trial_sq_integrable V hr i) (gaussian_sq_integrable (V i))
    (fun g => sq_le_sq.mpr (trial_abs V hr g i))).trans_eq (gaussian_sq_mean (V i))

private theorem one_tail (v : Fin m → ℝ) (hr : 0 < r) (hL : 1 ≤ L)
    (hv : (∑ l, v l^2) ≤ r^2/L^12) :
    (law m).real {g | r/8 ≤ gaussian v g} ≤ Real.exp (-L^12/128) := by
  let a := L^12/(8*r)
  have hl := zero_lt_one.trans_le hL
  have ha : 0 ≤ a := by unfold a; positivity
  refine (gaussian_tail v (r/8) ha).trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ -a*(r/8) + (r^2/L^12)*a^2/2 :=
      add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) (by norm_num)) _
    _ = _ := by unfold a; field_simp; ring

theorem trial_row_tail (hr : 0 < r) (hL : 1 ≤ L) (i : Fin n)
    (hv : (∑ l, V i l^2) ≤ r^2/L^12) :
    (law m).real {g | trial r V g i ≠ vector V g i} ≤ 2*Real.exp (-L^12/128) := by
  have hh : (∑ l, (-V i) l^2) ≤ r^2/L^12 := by simpa using hv
  have h : {g | trial r V g i ≠ vector V g i} ⊆
      {g | r/8 ≤ gaussian (V i) g} ∪ {g | r/8 ≤ gaussian (-V i) g} := by
    intro g hg
    have he : gaussian (-V i) g = -gaussian (V i) g := by
      simp [gaussian,neg_mul,sum_neg_distrib]
    rcases le_total (r/8) (gaussian (V i) g) with h|h
    · exact Or.inl h
    rcases le_total (r/8) (gaussian (-V i) g) with h'|h'
    · exact Or.inr h'
    exact (hg (by rw [trial,min_eq_right h,max_eq_right (by linarith only [he,h']),vector])).elim
  rw [two_mul]
  exact (measureReal_mono h).trans ((measureReal_union_le _ _).trans
    (add_le_add (one_tail _ hr hL hv) (one_tail _ hr hL hh)))

theorem trial_tail (hr : 0 < r) (hL : 1 ≤ L)
    (hv : ∀ i, (∑ l, V i l^2) ≤ r^2/L^12) :
    (law m).real {g | trial r V g ≠ vector V g} ≤ 2*n*Real.exp (-L^12/128) := by
  let E (i : Fin n) := {g | trial r V g i ≠ vector V g i}
  have hs : {g | trial r V g ≠ vector V g} ⊆ ⋃ i ∈ univ, E i := by
    intro g hg
    by_contra he
    exact hg (funext fun i => by
      by_contra hi
      exact he (Set.mem_iUnion₂.mpr ⟨i,mem_univ _,hi⟩))
  calc
    _ ≤ ∑ i, (law m).real (E i) := (measureReal_mono hs (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ E)
    _ ≤ ∑ _i : Fin n, 2*Real.exp (-L^12/128) :=
      sum_le_sum fun i _ => trial_row_tail V hr hL i (hv i)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; ring

theorem trial_linear_mean (hr : 0 ≤ r) (A : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    (∫ g, A (trial r V g) ∂law m) = 0 := by
  have hc := A.continuous_of_finiteDimensional.comp (trial_continuous r V)
  have he : (∫ g, A (trial r V g) ∂law m) =
      ∫ g, A (trial r V (-g)) ∂law m := by
    conv_lhs => rw [← (sample_neg m).map_eq]
    exact integral_map (sample_neg m).measurable.aemeasurable hc.aestronglyMeasurable
  simp only [trial_neg V hr,map_neg,integral_neg] at he
  linarith only [he]

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # Section 5, page 9. Shifted Gaussian small balls at the baseline

Write D = s² + ε² + V for the full scale. On the small interval
|s+x| ≤ t√D with ε² ≤ t² D we have D ≤ 4x² + 2V. Bounding the density
on that interval retains a factor V/D even when the shift is large. -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory ProbabilityTheory Finset Real
open Slicing.Body (law)
variable {m : ℕ} {D V t ε : ℝ}

private theorem density_away (hD : 0 < D) (hV : 0 < V) {x : ℝ}
    (hx : D ≤ 4*x^2 + 2*V) :
    ‖gaussianPDFReal 0 V.toNNReal x‖ ≤ 96*V/(D*√D) := by
  let r := x^2/(4*V)
  have hr : 0 ≤ r := by unfold r; positivity
  have h₁ : D ≤ 16*V*Real.exp r := by
    have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp r) hV.le
    rw [mul_add,mul_one,show V*r = x^2/4 by unfold r; field_simp] at ha
    linarith only [ha,hx,hV]
  have h₂ : √D ≤ 6 * √(2*Real.pi*V) * Real.exp r := by
    refine (Real.sqrt_le_iff).mpr ⟨by positivity, h₁.trans ?_⟩
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
    · linarith only [hV,mul_le_mul_of_nonneg_right Real.pi_gt_three.le hV.le]
    · rw [sq]
      exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp hr)
  have hp := mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity)
  rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),gaussianPDFReal,
    Real.coe_toNNReal _ hV.le,sub_zero,
    show -x^2/(2*V) = -(r+r) by unfold r; field_simp; ring,
    Real.exp_neg,Real.exp_add,← mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hp.trans_eq (by ring)

private theorem small_interval (s : ℝ) (hV : 0 < V) (hD : 0 < D)
    (h : D = s^2 + ε^2 + V) (he : ε^2 ≤ t^2*D) (ht : 0 < t) (ht' : t ≤ 1/4) :
    (gaussianReal 0 V.toNNReal).real (Set.Icc (-s - t*√D) (-s + t*√D)) ≤ 192*t*V/D := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc (-s - t*√D) (-s + t*√D)) :
      ‖gaussianPDFReal 0 V.toNNReal x‖ ≤ 96*V/(D*√D) := by
    have hl : |s+x| ≤ t*√D :=
      abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hD.le] at hsq
    have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le ht' 2) hD.le
    apply density_away hD hV
    linarith only [h,he,hsq,hu,sq_nonneg (s+2*x),hD]
  rw [measureReal_def,gaussianReal_apply_eq_integral _ (Real.toNNReal_pos.mpr hV).ne',
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
  refine le_trans (Real.le_norm_self _) ?_
  refine (norm_setIntegral_le_of_norm_le_const
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hd).trans_eq ?_
  rw [Real.volume_real_Icc,show -s + t*√D - (-s - t*√D) = 2*t*√D by ring,
    max_eq_left (by positivity)]
  field_simp
  ring

theorem baseline_small (s : ℝ) {ε : ℝ} (he : 0 < ε) (v : Fin m → ℝ)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4) :
    (law m).real {g | (s+gaussian v g)^2 + ε^2 ≤ t^2 * (s^2+ε^2+(∑ i, v i^2))} ≤
      192*t*(∑ i, v i^2)/(s^2+ε^2+(∑ i, v i^2)) := by
  let V := ∑ i, v i^2
  let D := s^2+ε^2+V
  let E := {g | (s+gaussian v g)^2 + ε^2 ≤ t^2 * D}
  have hV : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 < D := by unfold D; positivity
  change (law m).real E ≤ 192*t*V/D
  rcases E.eq_empty_or_nonempty with h|⟨g,hg⟩
  · rw [h,measureReal_empty]
    positivity
  change (s+gaussian v g)^2 + ε^2 ≤ t^2 * D at hg
  have hε : ε^2 ≤ t^2*D := (le_add_of_nonneg_left (sq_nonneg _)).trans hg
  have hv : 0 < V := by
    by_contra! hz
    have hvz (i) : v i = 0 := by
      have h := single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
      exact eq_zero_of_pow_eq_zero (le_antisymm (h.trans hz) (sq_nonneg _))
    have hg0 : gaussian v g = 0 := by simp [gaussian,hvz]
    rw [hg0,add_zero,show s^2 + ε^2 = D by unfold D; rw [le_antisymm hz hV,add_zero]] at hg
    have hlt : t^2 < 1 := (pow_le_pow_left₀ ht.le ht' 2).trans_lt (by norm_num)
    exact (mul_lt_of_lt_one_left hD hlt).not_ge hg
  have hm : MeasurePreserving (gaussian v) (law m) (gaussianReal 0 V.toNNReal) :=
    ⟨(show Continuous (gaussian v) by unfold gaussian; fun_prop).measurable,gaussian_law v⟩
  refine le_trans ?_ (small_interval s hv hD rfl hε ht ht')
  rw [← hm.measureReal_preimage measurableSet_Icc.nullMeasurableSet]
  refine measureReal_mono ?_
  intro y hy
  have hsq : (s+gaussian v y)^2 ≤ (t*√D)^2 := by
    rw [mul_pow,Real.sq_sqrt hD.le]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hy
  have hl := sq_le_sq.mp hsq
  rw [abs_of_nonneg (show 0 ≤ t*√D by positivity)] at hl
  obtain ⟨h₁,h₂⟩ := abs_le.mp hl
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem baseline_small_total (s : ℝ) {ε : ℝ} (he : 0 < ε) (v : Fin m → ℝ)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4) :
    (law m).real {g | (s+gaussian v g)^2 + ε^2 ≤ t^2 * (s^2+ε^2+(∑ i, v i^2))} ≤
      192*t := by
  refine (baseline_small s he v ht ht').trans ((div_le_iff₀ (by positivity)).mpr ?_)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem baseline_small_shift (s : ℝ) {ε : ℝ} (he : 0 < ε) (v : Fin m → ℝ)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4) :
    (law m).real {g | (s+gaussian v g)^2 + ε^2 ≤ t^2 * (s^2+ε^2)} ≤
      192*t*(∑ i, v i^2)/(s^2+ε^2) := by
  have h : s^2+ε^2 ≤ s^2+ε^2+(∑ i, v i^2) := le_add_of_nonneg_right (by positivity)
  refine le_trans (measureReal_mono ?_) ((baseline_small s he v ht ht').trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) h))
  exact fun g hg => le_trans hg (mul_le_mul_of_nonneg_left h (sq_nonneg _))

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, page 9. The logarithmic decrease from a small-ball bound

The layer-cake formula for t + t² controls both moments by the same
integral. The event at height t uses radius exp(-t/2)/4. -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory Real
open scoped ENNReal

variable {Ω : Type*}

def logDrop (A : Ω → ℝ) (B : ℝ) (x : Ω) :=
  max (Real.log (B/16) - Real.log (A x)) 0

theorem logDrop_nonneg (A : Ω → ℝ) (B : ℝ) (x : Ω) : 0 ≤ logDrop A B x := le_max_right _ _

variable [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → ℝ) {B C : ℝ}

theorem logDrop_measurable (hm : Measurable A) (B : ℝ) : Measurable (logDrop A B) :=
  (measurable_const.sub hm.log).max measurable_const

theorem logDrop_tail (ha : ∀ x, 0 < A x) (hb : 0 < B)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1/4 → P.real {x | A x ≤ t^2*B} ≤ C*t)
    (t : ℝ) (ht : 0 ≤ t) :
    P.real {x | t < logDrop A B x} ≤ C*(Real.exp (-t/2)/4) := by
  have he : Real.exp (-t/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht])
  apply le_trans _ (h _ (by positivity) (by linarith only [he]))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  have hx' := (lt_max_iff.mp (show t < logDrop A B x from hx)).resolve_right ht.not_gt
  change A x ≤ (Real.exp (-t/2)/4)^2*B
  calc
    _ = Real.exp (Real.log (A x)) := (Real.exp_log (ha x)).symm
    _ ≤ Real.exp ((-t/2 + -t/2) + Real.log (B/16)) :=
      Real.exp_le_exp.mpr (by linarith only [hx'])
    _ = _ := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log (by positivity)]
      ring

private theorem primitive (u : ℝ) : (∫ t in (0:ℝ)..u, 1 + 2*t) = u + u^2 := by
  have hh : IntervalIntegrable (fun t : ℝ => 2*t) volume 0 u :=
    (by fun_prop : Continuous (fun t : ℝ => 2*t)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hh,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,smul_eq_mul]
  ring

private theorem drop_majorant (hc : 0 ≤ C) (t : ℝ) (ht : 0 ≤ t) :
    C*(Real.exp (-t/2)/4) * (1+2*t) ≤ (9*C/4)*Real.exp ((-1/4)*t) := by
  have h : 1 + 2*t ≤ 9*Real.exp (t/4) := by
    linarith only [ht,Real.add_one_le_exp (t/4)]
  calc
    _ ≤ C*(Real.exp (-t/2)/4) * (9*Real.exp (t/4)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (9*C/4)*(Real.exp (-t/2)*Real.exp (t/4)) := by ring
    _ = _ := by rw [← Real.exp_add,show -t/2 + t/4 = (-1/4)*t by ring]

theorem logDrop_moments (hm : Measurable A) (ha : ∀ x, 0 < A x) (hb : 0 < B) (hc : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1/4 → P.real {x | A x ≤ t^2*B} ≤ C*t) :
    Integrable (fun x => logDrop A B x + logDrop A B x ^ 2) P ∧
    (∫ x, logDrop A B x + logDrop A B x ^ 2 ∂P) ≤ 9*C := by
  let D := logDrop A B
  let f : Ω → ℝ := fun x => D x + D x^2
  let g : ℝ → ℝ := fun t => (9*C/4)*Real.exp ((-1/4)*t)
  have hd : Measurable D := logDrop_measurable A hm B
  have hf : Measurable f := hd.add (hd.pow_const _)
  have hn : 0 ≤ᵐ[P] D := ae_of_all _ (logDrop_nonneg A B)
  have hp : 0 ≤ᵐ[P] f :=
    ae_of_all _ (fun x => add_nonneg (logDrop_nonneg A B x) (sq_nonneg _))
  have hi : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1/4:ℝ) < 0) 0).const_mul _
  have he : (∫ t in Set.Ioi (0:ℝ), g t) = 9*C := by
    unfold g
    rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-1/4:ℝ) < 0)]
    norm_num
  have hh := lintegral_comp_eq_lintegral_meas_lt_mul (g := fun t => 1+2*t)
    P hn hd.aemeasurable (fun t _ => (by fun_prop : Continuous (fun t : ℝ => 1+2*t)).intervalIntegrable _ _)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      have ht' : 0 < t := ht
      positivity)
  simp_rw [primitive] at hh
  have hu : (∫⁻ x, ENNReal.ofReal (f x) ∂P) ≤ ENNReal.ofReal (9*C) := by
    rw [← he,ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ (fun t => by unfold g; positivity))]
    apply hh.trans_le
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    have ht' : 0 < t := ht
    have htail := logDrop_tail P A ha hb h t ht'.le
    have hreal := (mul_le_mul_of_nonneg_right htail
      (by positivity : 0 ≤ 1+2*t)).trans (drop_majorant hc t ht'.le)
    have hnn := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul measureReal_nonneg,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at hnn
    exact hnn
  have hfi : Integrable f P := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hp).mpr (hu.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hp] at hu
  exact ⟨hfi,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hu⟩

theorem baseline_tail (hm : Measurable A) (ha : ∀ x, 0 < A x) (hb : 0 < B) (hc : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1/4 → P.real {x | A x ≤ t^2*B} ≤ C*t) :
    Integrable (logDrop A B) P ∧ Integrable (fun x => logDrop A B x ^ 2) P ∧
      (∫ x, logDrop A B x ∂P) ≤ 100*C ∧ (∫ x, logDrop A B x ^ 2 ∂P) ≤ 100*C := by
  obtain ⟨hi,he⟩ := logDrop_moments P A hm ha hb hc h
  have hd := logDrop_measurable A hm B
  have h₁ : Integrable (logDrop A B) P := by
    refine hi.mono' hd.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (logDrop_nonneg A B x)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h₂ : Integrable (fun x => logDrop A B x ^ 2) P := by
    refine hi.mono' (hd.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_left (logDrop_nonneg A B x)
  refine ⟨h₁,h₂,?_,?_⟩
  · exact (integral_mono h₁ hi (fun x => le_add_of_nonneg_right (sq_nonneg _))).trans
      (he.trans (by linarith only [hc]))
  · exact (integral_mono h₂ hi (fun x => le_add_of_nonneg_left (logDrop_nonneg A B x))).trans
      (he.trans (by linarith only [hc]))

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, p. 9. Pointwise estimates for the Gaussian baseline

Replace the ratio of regularized absolute scores by its maximum with 1/4.
The discarded part of the logarithm is exactly the positive part in the
two estimates below. -/
noncomputable section
namespace Slicing.Paper.Clip

private theorem log_quarter {z : ℝ} (hz : 1/4 ≤ z) :
    z^2 - 1 - 9*(z-1)^2 ≤ 2*Real.log z ∧
    (2*Real.log z)^2 ≤ 64*(z-1)^2 := by
  have hp : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have hu := Real.log_le_sub_one_of_pos hp
  have hi : z⁻¹ ≤ 4 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith
  have hid : 1-z⁻¹ = z-1-z⁻¹*(z-1)^2 := by field_simp; ring
  constructor
  · linarith only [hl,hid,mul_le_mul_of_nonneg_right hi (sq_nonneg (z-1))]
  · have hs : |Real.log z| ≤ 4*|z-1| := by
      refine abs_le.mpr ⟨?_,?_⟩
      · have he : |1-z⁻¹| ≤ 4*|z-1| := by
          rw [show 1-z⁻¹ = z⁻¹*(z-1) by field_simp,abs_mul,abs_of_pos (inv_pos.mpr hp)]
          exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
        exact (abs_le.mp he).1.trans hl
      · linarith only [hu,le_abs_self (z-1),abs_nonneg (z-1)]
    have hq := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs,mul_pow,sq_abs] at hq
    linarith only [hq]

private theorem quarter_exact {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    Real.log A - Real.log B + max (Real.log (B/16) - Real.log A) 0 =
      2*Real.log (max (1/4) (Real.sqrt (A/B))) := by
  have hp := div_pos ha hb
  have he : Real.log A - Real.log B = 2 * Real.log (Real.sqrt (A/B)) := by
    rw [← Real.log_div ha.ne' hb.ne',Real.log_sqrt hp.le]
    ring
  have hf : Real.log (B/16) - Real.log B = 2 * Real.log (1/4) := by
    rw [← Real.log_div (by positivity) hb.ne',
      show B/16/B = (1/4:ℝ)^2 by field_simp; norm_num,Real.log_pow]
    norm_num
  rcases le_total (1/4) (Real.sqrt (A/B)) with h|h
  · have hl := Real.log_le_log (by norm_num : (0:ℝ) < 1/4) h
    rw [max_eq_right (by linarith only [he,hf,hl] : Real.log (B/16)-Real.log A ≤ 0),
      add_zero,max_eq_right h,he]
  · have hl := Real.log_le_log (Real.sqrt_pos.mpr hp) h
    rw [max_eq_left (by linarith only [he,hf,hl] : 0 ≤ Real.log (B/16)-Real.log A),
      max_eq_left h]
    linarith only [hf]

private theorem quarter_dist (s ε x : ℝ) (he : 0 < ε) :
    (max (1/4) (Real.sqrt (((s+x)^2+ε^2)/(s^2+ε^2))) - 1)^2 ≤ x^2/(s^2+ε^2) := by
  let A := (s+x)^2+ε^2
  let B := s^2+ε^2
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  let y := Real.sqrt (A/B)
  have hl : (B+s*x)/B ≤ y := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,div_le_div_iff₀ (by positivity) hb]
    have hid : (B+s*x)^2 ≤ A*B := by unfold A B; linarith only [sq_nonneg (ε*x)]
    exact (mul_le_mul_of_nonneg_right hid hb.le).trans_eq (by ring)
  have hy : y^2 = A/B := Real.sq_sqrt (div_pos ha hb).le
  have hd : (y-1)^2 ≤ x^2/B := by
    have hid : A/B + 1 - 2*((B+s*x)/B) = x^2/B := by
      field_simp
      unfold A B
      ring
    linarith only [hl,hy,hid]
  refine le_trans ?_ hd
  change (max (1/4) y - 1)^2 ≤ _
  rcases le_total (1/4) y with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h]
    linarith only [h,sq_nonneg (y-1/4)]

theorem baseline_lower (s ε x : ℝ) (he : 0 < ε) :
    2*s*x/(s^2+ε^2) - 256*x^2/(s^2+ε^2) -
      max (Real.log ((s^2+ε^2)/16) - Real.log ((s+x)^2+ε^2)) 0 ≤
      Real.log ((s+x)^2+ε^2) - Real.log (s^2+ε^2) := by
  let A := (s+x)^2+ε^2
  let B := s^2+ε^2
  let z := max (1/4) (Real.sqrt (A/B))
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hz : A/B ≤ z^2 :=
    (Real.sq_sqrt (div_pos ha hb).le).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _)
  have hd : (z-1)^2 ≤ x^2/B := quarter_dist s ε x he
  have hl := (log_quarter (show 1/4 ≤ z from le_max_left _ _)).1
  have hlin : 2*s*x/B = A/B - 1 - x^2/B := by
    field_simp
    unfold A B
    ring
  change 2*s*x/B - 256*x^2/B - max (Real.log (B/16) - Real.log A) 0 ≤
    Real.log A - Real.log B
  rw [sub_le_iff_le_add,quarter_exact ha hb,hlin,mul_div_assoc]
  change A/B - 1 - x^2/B - 256*(x^2/B) ≤ 2*Real.log z
  linarith only [hz,hd,hl,show 0 ≤ x^2/B by positivity]

theorem baseline_square (s ε x : ℝ) (he : 0 < ε) :
    (Real.log ((s+x)^2+ε^2) - Real.log (s^2+ε^2))^2 ≤
      256*x^2/(s^2+ε^2) +
      256*(max (Real.log ((s^2+ε^2)/16) - Real.log ((s+x)^2+ε^2)) 0)^2 := by
  let A := (s+x)^2+ε^2
  let B := s^2+ε^2
  let z := max (1/4) (Real.sqrt (A/B))
  let R := Real.log A - Real.log B
  let D := max (Real.log (B/16) - Real.log A) 0
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hd : (z-1)^2 ≤ x^2/B := quarter_dist s ε x he
  have hq := (log_quarter (show 1/4 ≤ z from le_max_left _ _)).2
  have hrd : R+D = 2*Real.log z := quarter_exact ha hb
  rw [← hrd] at hq
  change R^2 ≤ 256*x^2/B + 256*D^2
  rw [mul_div_assoc]
  linarith only [hd,hq,sq_nonneg (R+2*D),sq_nonneg D,show 0 ≤ x^2/B by positivity]

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, page 9. Expectations of the regularized Gaussian logarithm

Use the total scale for the first lower bound. At the initial score
scale, integrate the lower Taylor bound after subtracting the linear
term, whose expectation is zero. The same tail estimate gives the
second moment of the change of logarithm.
-/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory ProbabilityTheory Finset
open Slicing.Body (law)
variable {m : ℕ}

theorem gaussian_mean_zero (v : Fin m → ℝ) : (∫ g, gaussian v g ∂law m) = 0 := by
  have hm : Measurable (gaussian v) := by unfold gaussian; fun_prop
  have h := integral_map (μ := law m) hm.aemeasurable (f := fun x : ℝ => x) (by fun_prop)
  rw [gaussian_law,integral_id_gaussianReal] at h
  exact h.symm

theorem shifted_sq_integrable (s ε : ℝ) (v : Fin m → ℝ) :
    Integrable (fun g => (s + gaussian v g)^2 + ε^2) (law m) := by
  have hi : MemLp (fun g => s + gaussian v g) 2 (law m) :=
    (memLp_const s).add (gaussian_memLp v)
  exact hi.integrable_sq.add (integrable_const _)

private theorem total_lower {A : (Fin m → ℝ) → ℝ} {W : ℝ} (hm : Measurable A)
    (hi : Integrable A (law m)) (ha : ∀ g, 0 < A g) (hw : 0 < W)
    (ht : ∀ t : ℝ, 0 < t → t ≤ 1/4 → (law m).real {g | A g ≤ t^2*W} ≤ 192*t) :
    Integrable (fun g => Real.log (A g)) (law m) ∧
      Real.log W - 384 ≤ ∫ g, Real.log (A g) ∂law m := by
  have h (t : ℝ) (hp : 0 < t) : (law m).real {g | A g ≤ t^2*W} ≤ 192*t := by
    rcases le_or_gt t (1/4) with hl|hl
    · exact ht t hp hl
    · exact measureReal_le_one.trans (by linarith only [hl])
  simpa only [show (2:ℝ)*192 = 384 by norm_num] using
    small_log_of_tail hm hi (fun g => (ha g).le) hw (by norm_num : (0:ℝ) ≤ 192) h

variable {A D : (Fin m → ℝ) → ℝ} {B : ℝ}


private theorem shift_lower (s : ℝ) (v : Fin m → ℝ)
    (hi : Integrable (fun g => Real.log (A g)) (law m))
    (hd : Integrable D (law m))
    (hd' : (∫ g, D g ∂law m) ≤ 100*(192*(∑ i, v i^2)/B))
    (hl : ∀ g, 2*s*gaussian v g/B - 256*(gaussian v g)^2/B - D g ≤
        Real.log (A g) - Real.log B) :
    Real.log B - 19456*(∑ i, v i^2)/B ≤ ∫ g, Real.log (A g) ∂law m := by
  have hi₁ : Integrable (fun g => 2*s*gaussian v g/B) (law m) :=
    (((gaussian_memLp v).integrable (by norm_num)).const_mul _).div_const _
  have hi₂ : Integrable (fun g => 256*(gaussian v g)^2/B) (law m) :=
    ((gaussian_sq_integrable v).const_mul _).div_const _
  have h := integral_mono ((hi₁.sub hi₂).sub hd) (hi.sub (integrable_const (Real.log B))) hl
  simp only [Pi.sub_apply] at h
  rw [integral_sub (f := fun g => 2*s*gaussian v g/B - 256*(gaussian v g)^2/B) (hi₁.sub hi₂) hd,integral_sub hi₁ hi₂,
    integral_sub hi (integrable_const _),integral_div,integral_div,integral_const_mul,
    integral_const_mul,gaussian_mean_zero,gaussian_sq_mean,integral_const,probReal_univ,one_smul] at h
  simp only [div_eq_mul_inv] at h hd' ⊢
  linarith only [h,hd']

private theorem shift_square (v : Fin m → ℝ) (hb : 0 < B) (hm : Measurable A)
    (hd : Integrable (fun g => D g^2) (law m))
    (hd' : (∫ g, D g^2 ∂law m) ≤ 100*(192*(∑ i, v i^2)/B))
    (hl : ∀ g, (Real.log (A g) - Real.log B)^2 ≤
        256*(gaussian v g)^2/B + 256*D g^2) :
    Integrable (fun g => (Real.log (A g) - Real.log B)^2) (law m) ∧
    (∫ g, (Real.log (A g) - Real.log B)^2 ∂law m) ≤ 5000000*(∑ i, v i^2)/B := by
  have hi : Integrable (fun g => 256*(gaussian v g)^2/B) (law m) :=
    ((gaussian_sq_integrable v).const_mul _).div_const _
  have hq : Integrable (fun g => (Real.log (A g) - Real.log B)^2) (law m) := by
    refine (hi.add (hd.const_mul 256)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hl g
  refine ⟨hq,(integral_mono hq (hi.add (hd.const_mul 256)) hl).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi (hd.const_mul _),integral_div,integral_const_mul,
    integral_const_mul,gaussian_sq_mean]
  have hn : 0 ≤ (∑ i, v i^2)/B := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hb.le
  simp only [div_eq_mul_inv] at hd' hn ⊢
  linarith only [hd',hn]


/-- Both lower bounds on page 9, followed by the squared logarithmic
change needed to bound the contribution of the cutoff. -/
theorem baseline_gaussian (s : ℝ) (v : Fin m → ℝ) {ε : ℝ} (he : 0 < ε) :
    let V := ∑ i, v i ^ 2
    let B := s^2+ε^2
    let A := fun g => (s+gaussian v g)^2+ε^2
    Integrable (fun g => Real.log (A g)) (law m) ∧
    Integrable (fun g => (Real.log (A g)-Real.log B)^2) (law m) ∧
    Real.log (B+V) - 384 ≤ (∫ g, Real.log (A g) ∂law m) ∧
    Real.log B - 19456*V/B ≤ (∫ g, Real.log (A g) ∂law m) ∧
    (∫ g, (Real.log (A g)-Real.log B)^2 ∂law m) ≤ 5000000*V/B := by
  intro V B A
  have hv : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 < B := by unfold B; positivity
  have hm : Measurable A := by unfold A gaussian; fun_prop
  have ha (g) : 0 < A g := by unfold A; positivity
  have ht (t : ℝ) (h₁ : 0 < t) (h₂ : t ≤ 1/4) :
      (law m).real {g | A g ≤ t^2*B} ≤ 192*V/B*t :=
    (baseline_small_shift s he v h₁ h₂).trans_eq (by unfold V B; ring)
  obtain ⟨hi,h₁⟩ := total_lower hm (shifted_sq_integrable s ε v) ha
    (add_pos_of_pos_of_nonneg hb hv) (fun _ => baseline_small_total s he v)
  obtain ⟨hd,hd₂,hd',hd₂'⟩ := baseline_tail (law m) A hm ha hb
    (by positivity : 0 ≤ 192*V/B) ht
  obtain ⟨hi₂,hsq⟩ := shift_square v hb hm hd₂ hd₂'
    (fun g => baseline_square s ε (gaussian v g) he)
  exact ⟨hi,hi₂,h₁,shift_lower s v hi hd hd' (fun g =>
    baseline_lower s ε (gaussian v g) he),hsq⟩

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, p. 9. Clipping the baseline displacement

The logarithms are compared pointwise, before integration. The two
scores may be arbitrarily dependent. Only the difference needs a
second moment and a bound on the probability of being nonzero. -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory
variable {ε M₀ : ℝ}

private theorem log_shift_upper (s x : ℝ) (he : 0 < ε) :
    Real.log ((s+x)^2 + ε^2) - Real.log (s^2 + ε^2) ≤ Real.log (2 + 2*x^2/ε^2) := by
  have h : (s+x)^2 + ε^2 ≤ (2 + 2*x^2/ε^2)*(s^2 + ε^2) := by
    have heq := div_mul_cancel₀ (2*x^2) (pow_ne_zero 2 he.ne')
    have hn : 0 ≤ 2*x^2/ε^2*s^2 := by positivity
    linarith only [heq,hn,sq_nonneg (s-x),sq_nonneg ε]
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity)] at hl
  exact sub_le_iff_le_add.mpr hl

theorem log_shift (s x : ℝ) (he : 0 < ε) :
    |Real.log ((s+x)^2 + ε^2) - Real.log (s^2 + ε^2)| ≤ Real.log (2 + 2*x^2/ε^2) := by
  refine abs_sub_le_iff.mpr ⟨log_shift_upper s x he,?_⟩
  simpa only [add_neg_cancel_right,neg_sq] using log_shift_upper (s+x) (-x) he

theorem log_shift_tangent (s x : ℝ) (he : 0 < ε) (h₀ : 0 < M₀) :
    |Real.log ((s+x)^2 + ε^2) - Real.log (s^2 + ε^2)| ≤
      Real.log (2 + 2*M₀/ε^2) + x^2/M₀ := by
  have h : 2 + 2*x^2/ε^2 ≤ (2 + 2*M₀/ε^2)*(1+x^2/M₀) := by
    have h₁ : 2*M₀/ε^2 * (x^2/M₀) = 2*x^2/ε^2 := by field_simp
    linarith only [h₁,(by positivity : 0 ≤ 2*M₀/ε^2),(by positivity : 0 ≤ x^2/M₀)]
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity)] at hl
  have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+x^2/M₀)
  exact (log_shift s x he).trans (hl.trans (add_le_add le_rfl (by linarith only [hu])))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {s x : Ω → ℝ} {M δ : ℝ}

theorem mean_log_shift (he : 0 < ε) (h₀ : 0 < M₀) (hs : Measurable s) (hx : Measurable x)
    (hi : Integrable (fun g => (x g)^2) P) (hm : (∫ g, (x g)^2 ∂P) ≤ M)
    (hd : P.real {g | x g ≠ 0} ≤ δ) :
    Integrable (fun g => |Real.log ((s g+x g)^2 + ε^2) - Real.log ((s g)^2 + ε^2)|) P ∧
    (∫ g, |Real.log ((s g+x g)^2 + ε^2) - Real.log ((s g)^2 + ε^2)| ∂P) ≤
      δ * Real.log (2 + 2*M₀/ε^2) + M/M₀ := by
  let E := {g | x g ≠ 0}
  let K := Real.log (2 + 2*M₀/ε^2)
  let D := fun g => |Real.log ((s g+x g)^2 + ε^2) - Real.log ((s g)^2 + ε^2)|
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun hx (measurable_const (a := (0:ℝ)))).compl
  have hK : 0 ≤ K := Real.log_nonneg
    ((by norm_num : (1:ℝ) ≤ 2).trans (le_add_of_nonneg_right (by positivity)))
  have hD : Measurable D := by unfold D; fun_prop
  have hb (g) : D g ≤ E.indicator (fun _ => K) g + (x g)^2/M₀ := by
    by_cases hg : x g = 0
    · simp [D,E,hg]
    · rw [Set.indicator_of_mem (show g ∈ E from hg)]
      exact log_shift_tangent _ _ he h₀
  have hi₁ := (integrable_const (μ := P) K).indicator hE
  have hi₂ := hi.div_const M₀
  have hi₃ : Integrable D P := by
    refine (hi₁.add hi₂).mono' hD.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ D g from abs_nonneg _)]
    exact hb g
  refine ⟨hi₃,(integral_mono hi₃ (hi₁.add hi₂) hb).trans ?_⟩
  simp only [Pi.add_apply,integral_add hi₁ hi₂,integral_indicator_const K hE,
    smul_eq_mul,integral_div]
  exact add_le_add (mul_le_mul_of_nonneg_right hd hK) (div_le_div_of_nonneg_right hm h₀.le)

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # Section 5, page 9. Clipping error on a baseline row

For a unit row the squared change of its score is bounded pointwise by
the squared norm of the original Gaussian vector. The expected value
of this norm squared is the trace of the baseline covariance. -/
noncomputable section
namespace Slicing.Paper.Clip
open Finset Matrix MeasureTheory Slicing.Frame
open Slicing.Body (law)
variable {n m : ℕ} {r ε M₀ δ : ℝ} (V : Rows n m) (v : Fin n → ℝ)

theorem vector_dot (g : Fin m → ℝ) :
    v ⬝ᵥ vector V g = gaussian (fun j => ∑ i, v i*V i j) g := by
  simp only [vector,gaussian,dotProduct,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

theorem vector_energy :
    Integrable (fun g => ∑ i, (vector V g i)^2) (law m) ∧
    (∫ g, ∑ i, (vector V g i)^2 ∂law m) = (cov V).trace := by
  have hi (i : Fin n) (_ : i ∈ univ) :
      Integrable (fun g => (vector V g i)^2) (law m) := gaussian_sq_integrable (V i)
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,Matrix.trace]
  exact sum_congr rfl fun i _ =>
    (gaussian_sq_mean (V i)).trans (by simp only [cov,Matrix.diag_apply,Matrix.of_apply,sq])

theorem trial_diff_abs (hr : 0 ≤ r) (g : Fin m → ℝ) (i : Fin n) :
    |trial r V g i - vector V g i| ≤ |vector V g i| := by
  unfold vector trial
  let x := gaussian (V i) g
  change |max (-(r/8)) (min (r/8) x) - x| ≤ |x|
  rcases le_total x (-(r/8)) with h|h
  · rw [min_eq_right (by linarith only [hr,h]), max_eq_left h,
      abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonpos (by linarith only [hr,h])]
    linarith only [hr]
  rcases le_total x (r/8) with hx|hx
  · rw [min_eq_right hx, max_eq_right h, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_left hx, max_eq_right (by linarith only [hr]),
      abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonneg (by linarith only [hr,hx])]
    linarith only [hr]

def trialDelta (r : ℝ) (g : Fin m → ℝ) := v ⬝ᵥ trial r V g - v ⬝ᵥ vector V g

theorem trialDelta_continuous (r : ℝ) : Continuous (trialDelta V v r) := by
  have ht := trial_continuous r V
  have hg := vector_continuous V
  unfold trialDelta dotProduct
  fun_prop

theorem trialDelta_sq (hr : 0 ≤ r) (hv : (∑ i, v i^2) ≤ 1) (g : Fin m → ℝ) :
    (trialDelta V v r g)^2 ≤ ∑ i, (vector V g i)^2 := by
  rw [trialDelta,← dotProduct_sub]
  refine (sum_mul_sq_le_sq_mul_sq _ v (trial r V g - vector V g)).trans ?_
  refine (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) hv).trans ?_
  exact sum_le_sum fun i _ => sq_le_sq.mpr (trial_diff_abs V hr g i)

theorem trialDelta_moment (hr : 0 ≤ r) (hv : (∑ i, v i^2) ≤ 1) :
    Integrable (fun g => (trialDelta V v r g)^2) (law m) ∧
    (∫ g, (trialDelta V v r g)^2 ∂law m) ≤ (cov V).trace := by
  have hh := trialDelta_sq V v hr hv
  obtain ⟨hi,he⟩ := vector_energy V
  have hd : Integrable (fun g => (trialDelta V v r g)^2) (law m) := by
    refine hi.mono' ((trialDelta_continuous V v r).pow 2).aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hh g
  exact ⟨hd,(integral_mono hd hi hh).trans_eq he⟩

theorem trial_log_projection (s : ℝ) (hr : 0 < r) (he : 0 < ε) (h₀ : 0 < M₀)
    (hv : (∑ i, v i^2) ≤ 1) (hd : (law m).real {g | trial r V g ≠ vector V g} ≤ δ) :
    Integrable (fun g => |Real.log ((s + v ⬝ᵥ trial r V g)^2 + ε^2) -
        Real.log ((s + gaussian (fun j => ∑ i, v i * V i j) g)^2 + ε^2)|) (law m) ∧
    (∫ g, |Real.log ((s + v ⬝ᵥ trial r V g)^2 + ε^2) -
        Real.log ((s + gaussian (fun j => ∑ i, v i * V i j) g)^2 + ε^2)| ∂law m) ≤
      δ * Real.log (2 + 2*M₀/ε^2) + (cov V).trace/M₀ := by
  have hm : Measurable (fun g => s + v ⬝ᵥ vector V g) := by
    have := vector_continuous V
    unfold dotProduct
    fun_prop
  have hδ : (law m).real {g | trialDelta V v r g ≠ 0} ≤ δ := by
    refine le_trans (measureReal_mono ?_) hd
    intro g hg heq
    exact hg (by rw [trialDelta,heq,sub_self])
  obtain ⟨hi,ht⟩ := trialDelta_moment V v hr.le hv
  have h := mean_log_shift he h₀ hm (trialDelta_continuous V v r).measurable hi ht hδ
  have heq (g : Fin m → ℝ) :
      s + v ⬝ᵥ vector V g + trialDelta V v r g = s + v ⬝ᵥ trial r V g := by
    unfold trialDelta
    ring
  simp only [heq] at h
  simp only [vector_dot V v] at h
  exact h

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §4, (19). The smooth maximum and its derivatives

The gradient of the smooth maximum is a probability vector. Its Hessian
contracts against a covariance matrix using only the variances of increments.
-/
noncomputable section
namespace Slicing.Paper.Gauss
open Finset
variable {k m n : ℕ}

theorem index_nonempty (hk : 0 < k) : (univ : Finset (Fin k)).Nonempty :=
  ⟨⟨0,hk⟩,mem_univ _⟩

def maximum (hk : 0 < k) (x : Fin k → ℝ) := univ.sup' (index_nonempty hk) x
def partitionSum (β : ℝ) (x : Fin k → ℝ) := ∑ i, Real.exp (β*x i)
def logSum (β : ℝ) (x : Fin k → ℝ) := Real.log (partitionSum β x)/β
def prob (β : ℝ) (x : Fin k → ℝ) (i : Fin k) := Real.exp (β*x i) / partitionSum β x
def avg (β : ℝ) (x h : Fin k → ℝ) := ∑ i, prob β x i * h i

theorem le_maximum (hk : 0 < k) (x : Fin k → ℝ) (i : Fin k) : x i ≤ maximum hk x :=
  le_sup' x (mem_univ _)

theorem exists_maximum (hk : 0 < k) (x : Fin k → ℝ) : ∃ i, maximum hk x = x i := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_sup' (index_nonempty hk) x
  exact ⟨i,h⟩

theorem abs_maximum_le (hk : 0 < k) (x : Fin k → ℝ) : |maximum hk x| ≤ ‖x‖ := by
  obtain ⟨i,h⟩ := exists_maximum hk x
  rw [h,← Real.norm_eq_abs]
  exact norm_le_pi_norm _ _

theorem partitionSum_pos (hk : 0 < k) (β : ℝ) (x : Fin k → ℝ) :
    0 < partitionSum β x := sum_pos (fun _ _ => Real.exp_pos _) (index_nonempty hk)

theorem prob_pos (hk : 0 < k) (β : ℝ) (x : Fin k → ℝ) (i : Fin k) :
    0 < prob β x i := div_pos (Real.exp_pos _) (partitionSum_pos hk β x)

theorem sum_prob (hk : 0 < k) (β : ℝ) (x : Fin k → ℝ) : ∑ i, prob β x i = 1 := by
  unfold prob
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self (partitionSum_pos hk β x).ne'

theorem prob_le_one (hk : 0 < k) (β : ℝ) (x : Fin k → ℝ) (i : Fin k) :
    prob β x i ≤ 1 := (single_le_sum (f := prob β x)
      (fun j _ => (prob_pos hk β x j).le) (mem_univ i)).trans_eq (sum_prob hk β x)

theorem norm_prob_le (hk : 0 < k) (β : ℝ) (x : Fin k → ℝ) (i : Fin k) :
    ‖prob β x i‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_pos (prob_pos hk β x i)]
  exact prob_le_one hk β x i

theorem abs_avg_le (hk : 0 < k) (β : ℝ) (x h : Fin k → ℝ) :
    |avg β x h| ≤ ∑ i, |h i| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_pos (prob_pos hk β x i)]
  exact mul_le_of_le_one_left (abs_nonneg _) (prob_le_one hk β x i)

theorem norm_avg_le (hk : 0 < k) (β : ℝ) (x h : Fin k → ℝ) :
    ‖avg β x h‖ ≤ ‖h‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, prob β x i * ‖h‖ := sum_le_sum fun i _ => by
      rw [norm_mul,Real.norm_eq_abs (prob β x i),abs_of_pos (prob_pos hk β x i)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (prob_pos hk β x i).le
    _ = _ := by rw [← sum_mul,sum_prob hk,one_mul]


theorem continuous_maximum (hk : 0 < k) : Continuous (maximum hk) :=
  Continuous.finset_sup'_apply (f := fun i (x : Fin k → ℝ) => x i) (index_nonempty hk)
    fun i _ => continuous_apply i

theorem continuous_partitionSum (β : ℝ) : Continuous (partitionSum (k:=k) β) := by
  unfold partitionSum
  fun_prop

theorem continuous_logSum (β : ℝ) : Continuous (logSum (k:=k) β) := by
  by_cases hk : 0 < k
  · exact ((continuous_partitionSum β).log fun x => (partitionSum_pos hk β x).ne').div_const _
  · have hz : k = 0 := Nat.eq_zero_of_not_pos hk
    subst k
    rw [show (@logSum 0 β) = (fun _ => 0) by funext x; simp [logSum,partitionSum]]
    exact continuous_const

theorem continuous_prob (β : ℝ) (i : Fin k) : Continuous (fun x => prob β x i) := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  unfold prob
  exact Continuous.div (by fun_prop) (continuous_partitionSum β)
    fun x => (partitionSum_pos hk β x).ne'

theorem continuous_avg (β : ℝ) : Continuous
    (fun z : (Fin k → ℝ) × (Fin k → ℝ) => avg β z.1 z.2) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_prob β i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

variable {β : ℝ}

theorem maximum_le_logSum (hk : 0 < k) (hb : 0 < β) (x : Fin k → ℝ) :
    maximum hk x ≤ logSum β x := by
  obtain ⟨i,hi⟩ := exists_maximum hk x
  have h : Real.exp (β*x i) ≤ partitionSum β x :=
    single_le_sum (f := fun j => Real.exp (β*x j)) (fun _ _ => (Real.exp_pos _).le) (mem_univ i)
  rw [hi,logSum,le_div_iff₀ hb,mul_comm,← Real.log_exp (β*x i)]
  exact Real.log_le_log (Real.exp_pos _) h

theorem logSum_le (hk : 0 < k) (hb : 0 < β) (x : Fin k → ℝ) :
    logSum β x ≤ maximum hk x + Real.log k / β := by
  have h : partitionSum β x ≤ k * Real.exp (β*maximum hk x) := by
    simpa [partitionSum,nsmul_eq_mul] using sum_le_card_nsmul univ
      (fun i => Real.exp (β*x i)) (Real.exp (β*maximum hk x))
      (fun i _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_maximum hk x i) hb.le))
  have hc := Real.log_le_log (partitionSum_pos hk β x) h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at hc
  rw [logSum,div_le_iff₀ hb,add_mul,div_mul_cancel₀ _ hb.ne',add_comm,mul_comm (maximum hk x)]
  exact hc


variable {u : ℝ → Fin k → ℝ} {h : Fin k → ℝ} {t : ℝ}

theorem hasDerivAt_partitionSum (hk : 0 < k) (β : ℝ)
    (hx : ∀ i, HasDerivAt (fun s => u s i) (h i) t) :
    HasDerivAt (fun s => partitionSum β (u s))
      (partitionSum β (u t) * β * avg β (u t) h) t := by
  have hd := HasDerivAt.fun_sum (u := univ) (fun i _ => ((hx i).const_mul β).exp)
  apply hd.congr_deriv
  rw [avg,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [prob]
  have hp := partitionSum_pos hk β (u t)
  field_simp

theorem hasDerivAt_logSum (hk : 0 < k) (hb : 0 < β)
    (hx : ∀ i, HasDerivAt (fun s => u s i) (h i) t) :
    HasDerivAt (fun s => logSum β (u s)) (avg β (u t) h) t := by
  have hp := partitionSum_pos hk β (u t)
  apply (((hasDerivAt_partitionSum hk β hx).log hp.ne').div_const β).congr_deriv
  field_simp

theorem hasDerivAt_prob (hk : 0 < k) (_hb : 0 < β)
    (hx : ∀ i, HasDerivAt (fun s => u s i) (h i) t) (i : Fin k) :
    HasDerivAt (fun s => prob β (u s) i)
      (β * prob β (u t) i * (h i - avg β (u t) h)) t := by
  have hp := partitionSum_pos hk β (u t)
  apply (((hx i).const_mul β).exp.fun_div (hasDerivAt_partitionSum hk β hx) hp.ne').congr_deriv
  rw [prob]
  field_simp

private theorem line_component (x h : Fin k → ℝ) (t : ℝ) (i : Fin k) :
    HasDerivAt (fun s : ℝ => (x + s • h) i) (h i) t := by
  simpa only [one_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using
    ((hasDerivAt_id' t).mul_const (h i)).const_add (x i)

theorem hasDerivAt_logSum_line (hk : 0 < k) (hb : 0 < β) (x h : Fin k → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => logSum β (x + s • h)) (avg β (x + t • h) h) t :=
  hasDerivAt_logSum hk hb (u := fun s => x + s • h) (line_component x h t)

theorem hasDerivAt_prob_line (hk : 0 < k) (hb : 0 < β) (x h : Fin k → ℝ) (t : ℝ) (i : Fin k) :
    HasDerivAt (fun s : ℝ => prob β (x + s • h) i)
      (β * prob β (x + t • h) i * (h i - avg β (x + t • h) h)) t :=
  hasDerivAt_prob hk hb (u := fun s => x + s • h) (line_component x h t) i

theorem prob_deriv_bound (hk : 0 < k) (hb : 0 < β) (x h : Fin k → ℝ) (i : Fin k) :
    ‖β * prob β x i * (h i - avg β x h)‖ ≤ 2 * β * ‖h‖ := by
  rw [norm_mul,norm_mul,Real.norm_eq_abs β,abs_of_pos hb]
  have h₁ := mul_le_of_le_one_right hb.le (norm_prob_le hk β x i)
  have h₂ := (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm h i) (norm_avg_le hk β x h))
  exact (mul_le_mul h₁ h₂ (norm_nonneg _) hb.le).trans_eq (by ring)


/-- Symmetrizing the Hessian contraction removes the common variance. -/
theorem diag_sub (hk : 0 < k) (β : ℝ) (x : Fin k → ℝ) (M : Fin k → Fin k → ℝ) :
    (∑ i, prob β x i * (M i i - avg β x (M i))) =
      1/2 * ∑ i, ∑ j, prob β x i * prob β x j * (M i i + M j j - M i j - M j i) := by
  let f := fun i j => prob β x i * prob β x j * (M i i - M i j)
  have h (i : Fin k) : prob β x i * (M i i - avg β x (M i)) = ∑ j, f i j := by
    calc
      _ = prob β x i * ((∑ j, prob β x j) * M i i - avg β x (M i)) := by
        rw [sum_prob hk,one_mul]
      _ = _ := by
        rw [sum_mul,avg,← sum_sub_distrib,mul_sum]
        exact sum_congr rfl fun j _ => by dsimp [f]; ring
  have he (i j : Fin k) :
      prob β x i * prob β x j * (M i i + M j j - M i j - M j i) = f i j + f j i := by
    dsimp [f]
    ring
  simp_rw [h,he,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  ring

theorem covariance_sum (hk : 0 < k) (β : ℝ) (x : Fin k → ℝ) (A : Fin k → Fin m → ℝ) :
    (∑ i, prob β x i * ((∑ l, A i l * A i l) - avg β x (fun j => ∑ l, A i l * A j l))) =
      1/2 * ∑ i, ∑ j, prob β x i * prob β x j * (∑ l, (A i l - A j l)^2) := by
  refine (diag_sub hk β x (fun i j => ∑ l, A i l * A j l)).trans ?_
  refine congrArg (fun z : ℝ => 1/2*z) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  refine congrArg (prob β x i * prob β x j * ·) ?_
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun l _ => by ring


/-- The Hessian of logSum, indexed by the probability being differentiated
and the coordinate in which its derivative is taken. -/
def hessian (β : ℝ) (x : Fin k → ℝ) (i j : Fin k) :=
  β * prob β x i * ((if j = i then 1 else 0) - prob β x j)

theorem hasDerivAt_prob_coordinate (hk : 0 < k) (hb : 0 < β)
    (x : Fin k → ℝ) (i j : Fin k) :
    HasDerivAt (fun t : ℝ => prob β (x + t • (fun l => if j = l then (1:ℝ) else 0)) i)
      (hessian β x i j) 0 := by
  simpa [avg,hessian,mul_ite] using hasDerivAt_prob_line hk hb x
    (fun l => if j = l then 1 else 0) 0 i

theorem hessian_contract (hk : 0 < k) (β : ℝ) (x : Fin k → ℝ) (M : Fin k → Fin k → ℝ) :
    (∑ i, ∑ j, hessian β x i j * M i j) =
      β/2 * ∑ i, ∑ j, prob β x i * prob β x j * (M i i + M j j - M i j - M j i) := by
  have h (i : Fin k) : (∑ j, hessian β x i j * M i j) =
      β * (prob β x i * (M i i - avg β x (M i))) := by
    simp only [hessian,mul_assoc,sub_mul,← mul_sum,sum_sub_distrib]
    rw [avg]
    simp [ite_mul]
  simp_rw [h]
  rw [← mul_sum,diag_sub hk]
  ring

def increment (M : Fin k → Fin k → ℝ) (i j : Fin k) := M i i + M j j - M i j - M j i

/-- The factor β/4 in the derivative of the Gaussian interpolation. -/
theorem hessian_difference (hk : 0 < k) (β : ℝ) (x : Fin k → ℝ)
    (C D : Fin k → Fin k → ℝ) :
    1/2 * (∑ i, ∑ j, hessian β x i j * (C i j - D i j)) =
      β/4 * ∑ i, ∑ j, prob β x i * prob β x j * (increment C i j - increment D i j) := by
  rw [hessian_contract hk β x (fun i j => C i j - D i j),← mul_assoc,
    show (1:ℝ)/2 * (β/2) = β/4 by ring]
  refine congrArg (fun z : ℝ => β/4*z) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  unfold increment
  ring

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # Section 4, page 8. Differentiation of the Gaussian interpolation

Continuity up to each endpoint is proved separately. For the derivative at
an interior point t the interval (t/2,(1+t)/2) keeps both inverse square
roots uniformly bounded by constants depending only on that point. -/
noncomputable section
namespace Slicing.Paper.Gauss
open Finset Real MeasureTheory
open scoped Topology
variable {k m : ℕ} {β : ℝ}
  (A B : Fin k → Fin m → ℝ)

theorem mix_derivative {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (z : Samples m) (i : Fin k) :
    HasDerivAt (fun u => mix A B u z i) (velocity A B t z i) t := by
  have ha := (Real.hasDerivAt_sqrt ht.1.ne').mul_const (process A z.1 i)
  have hd : HasDerivAt (fun u : ℝ => 1-u) (-1) t := (hasDerivAt_id' t).const_sub _
  have hb := (hd.sqrt (sub_pos.mpr ht.2).ne').mul_const (process B z.2 i)
  simpa only [mix,velocity,neg_div,neg_mul,sub_eq_add_neg] using! ha.add hb

theorem continuous_mix_parameter (z : Samples m) :
    Continuous (fun t => mix A B t z) := by
  unfold mix
  fun_prop

private def major (a b : ℝ) (z : Samples m) :=
  a * ‖process A z.1‖ + b * ‖process B z.2‖

private theorem major_integrable (a b : ℝ) :
    Integrable (major A B a b) (jointLaw m) := by
  have ha : Integrable (fun z => process A z.1) (jointLaw m) :=
    integrable_pi_iff.mpr (integrable_process_fst A)
  have hb : Integrable (fun z => process B z.2) (jointLaw m) :=
    integrable_pi_iff.mpr (integrable_process_snd B)
  exact (ha.norm.const_mul a).add (hb.norm.const_mul b)

private theorem mix_major {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (z : Samples m) :
    ‖mix A B t z‖ ≤ major A B 1 1 z := by
  change ‖√t • process A z.1 + √(1-t) • process B z.2‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (sqrt_nonneg _)]
  exact add_le_add (mul_le_mul_of_nonneg_right (sqrt_le_one.mpr ht.2) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (sqrt_le_one.mpr (sub_le_self _ ht.1)) (norm_nonneg _))

private theorem velocity_major {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hat : a ≤ t) (hbt : b ≤ 1-t) (z : Samples m) :
    ‖velocity A B t z‖ ≤ major A B (1/(2*√a)) (1/(2*√b)) z := by
  change ‖(1/(2*√t)) • process A z.1 - (1/(2*√(1-t))) • process B z.2‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ 1/(2*√t) by positivity),
    abs_of_nonneg (show 0 ≤ 1/(2*√(1-t)) by positivity)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hat) (by norm_num))) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hbt) (by norm_num))) (norm_nonneg _))

private theorem logSum_bound (hk : 0 < k) (hb : 0 < β) (x : Fin k → ℝ) :
    ‖logSum β x‖ ≤ ‖x‖ + |Real.log k / β| := by
  rw [Real.norm_eq_abs,abs_le]
  have hm := abs_le.mp (abs_maximum_le hk x)
  constructor
  · linarith only [hm.1,maximum_le_logSum hk hb x,abs_nonneg (Real.log k / β)]
  · exact (logSum_le hk hb x).trans (add_le_add hm.2 (le_abs_self _))

theorem integrable_logSum_mix (hk : 0 < k) (hb : 0 < β) (A B : Fin k → Fin m → ℝ) (t : ℝ) :
    Integrable (fun z => logSum β (mix A B t z)) (jointLaw m) := by
  have hi : Integrable (mix A B t) (jointLaw m) := integrable_pi_iff.mpr (integrable_mix A B t)
  exact (hi.norm.add (integrable_const |Real.log k / β|)).mono'
    ((continuous_logSum β).comp (continuous_mix A B t)).aestronglyMeasurable
    (ae_of_all _ (fun _ => logSum_bound hk hb _))

theorem continuous_logSum_integral (hk : 0 < k) (hb : 0 < β) (A B : Fin k → Fin m → ℝ) :
    ContinuousOn (fun t => ∫ z, logSum β (mix A B t z) ∂jointLaw m) (Set.Icc 0 1) := by
  refine continuousOn_of_dominated
    (fun t _ => (integrable_logSum_mix hk hb A B t).aestronglyMeasurable) ?_
    ((major_integrable A B 1 1).add (integrable_const |Real.log k / β|)) ?_
  · exact fun t ht => ae_of_all _ fun z =>
      (logSum_bound hk hb _).trans (add_le_add (mix_major A B ht z) le_rfl)
  · exact ae_of_all _ fun z =>
      ((continuous_logSum β).comp (continuous_mix_parameter A B z)).continuousOn

theorem logSum_interchange (hk : 0 < k) (hb : 0 < β) (A B : Fin k → Fin m → ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => ∫ z, logSum β (mix A B u z) ∂jointLaw m)
      (∫ z, avg β (mix A B t z) (velocity A B t z) ∂jointLaw m) t := by
  let a := t/2
  let b := (1-t)/2
  have ha : 0 < a := half_pos ht.1
  have hx : 0 < b := half_pos (sub_pos.mpr ht.2)
  have hs : Set.Ioo a (1-b) ∈ 𝓝 t :=
    Ioo_mem_nhds (half_lt_self ht.1) (by unfold b; linarith only [ht.2])
  have hc : Continuous (fun z => avg β (mix A B t z) (velocity A B t z)) :=
    (continuous_avg β).comp ((continuous_mix A B t).prodMk (continuous_velocity A B t))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u z => logSum β (mix A B u z))
    (F' := fun u z => avg β (mix A B u z) (velocity A B u z))
    hs (Filter.Eventually.of_forall fun u =>
      (integrable_logSum_mix hk hb A B u).aestronglyMeasurable)
    (integrable_logSum_mix hk hb A B t) hc.aestronglyMeasurable ?_
    (major_integrable A B (1/(2*√a)) (1/(2*√b))) ?_).2
  · refine ae_of_all _ fun z u hu => (norm_avg_le hk β _ _).trans ?_
    exact velocity_major A B ha hx hu.1.le (by linarith only [hu.2]) z
  · refine ae_of_all _ fun z u hu => ?_
    have hu' : u ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.trans hu.1,hu.2.trans (sub_lt_self _ hx)⟩
    exact hasDerivAt_logSum hk hb (u := fun t => mix A B t z) (mix_derivative A B hu' z)

theorem mix_mono (hk : 0 < k) (hb : 0 < β) (A B : Fin k → Fin m → ℝ)
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      (∫ z, avg β (mix A B t z) (velocity A B t z) ∂jointLaw m) ≤ 0) :
    (∫ z, logSum β (mix A B 1 z) ∂jointLaw m) ≤ ∫ z, logSum β (mix A B 0 z) ∂jointLaw m := by
  have hh : AntitoneOn (fun t => ∫ z, logSum β (mix A B t z) ∂jointLaw m) (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => ∫ z, avg β (mix A B t z) (velocity A B t z) ∂jointLaw m)
      (convex_Icc _ _) (continuous_logSum_integral hk hb A B) ?_ ?_
    · rw [interior_Icc]
      exact fun _ ht => (logSum_interchange hk hb A B ht).hasDerivWithinAt
    · rw [interior_Icc]
      exact h
  exact hh (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # §4, page 8. Finite Gaussian comparison in (19)

Interpolate two independent processes. Coordinate integration by parts
expresses the expected derivative as a sum of increment variance
differences with common nonnegative weights. -/
noncomputable section
namespace Slicing.Paper.Gauss
open MeasureTheory Finset
variable {k m : ℕ} {β : ℝ}

private theorem process_deriv (A : Fin k → Fin m → ℝ) (x : Fin m → ℝ)
    (i : Fin k) (l : Fin m) :
    HasDerivAt (fun u => process A (Function.update x l u) i) (A i l) (x l) := by
  have h (j : Fin m) :
      HasDerivAt (fun u => A i j * Function.update x l u j)
        (if j = l then A i j else 0) (x l) := by
    by_cases he : j = l
    · subst j
      simpa using (hasDerivAt_id' (x l)).const_mul (A i l)
    · simpa [he] using (hasDerivAt_const (x l) (A i j * x j))
  simpa [process] using HasDerivAt.fun_sum (u := univ) (fun j _ => h j)

private theorem transfer {f g : Fin k → Fin m → Samples m → ℝ}
    (hf : ∀ i l, Integrable (f i l) (jointLaw m))
    (hg : ∀ i l, Integrable (g i l) (jointLaw m))
    (he : ∀ i l, (∫ z, f i l z ∂jointLaw m) = ∫ z, g i l z ∂jointLaw m) :
    (∫ z, ∑ i, ∑ l, f i l z ∂jointLaw m) = ∫ z, ∑ i, ∑ l, g i l z ∂jointLaw m := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => hf i l)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => hg i l))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun l _ => hf i l),integral_finsetSum _ (fun l _ => hg i l)]
  exact sum_congr rfl fun l _ => he i l

private def slope (β : ℝ) (x h : Fin k → ℝ) (i : Fin k) :=
  β * prob β x i * (h i - avg β x h)

private theorem continuous_slope (β : ℝ) (h : Fin k → ℝ) (i : Fin k) :
    Continuous (fun x => slope β x h i) :=
  (continuous_const.mul (continuous_prob β i)).mul
    (continuous_const.sub ((continuous_avg β).comp (continuous_id.prodMk continuous_const)))

private theorem slope_norm (hk : 0 < k) (β : ℝ) (x h : Fin k → ℝ) (i : Fin k) :
    ‖slope β x h i‖ ≤ ‖β‖ * (‖h i‖ + ‖h‖) := by
  rw [slope,norm_mul,norm_mul]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (norm_prob_le hk β x i))
    ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_avg_le hk β x h)))
    (norm_nonneg _) (norm_nonneg _)

private def column (A : Fin k → Fin m → ℝ) (s : ℝ) (l : Fin m) (i : Fin k) := s * A i l

private def term (A : Fin k → Fin m → ℝ) (β s : ℝ) (x : Fin k → ℝ) (i : Fin k) (l : Fin m) :=
  A i l / (2*s) * slope β x (column A s l) i

private theorem term_eq (A : Fin k → Fin m → ℝ) {s : ℝ} (hs : 0 < s)
    (β : ℝ) (x : Fin k → ℝ) (i : Fin k) (l : Fin m) :
    term A β s x i l = β/2 * (prob β x i *
      (A i l * A i l - ∑ j, prob β x j * (A i l * A j l))) := by
  have h (u : ℝ) : (∑ j, prob β x j * (u * A j l)) = u * ∑ j, prob β x j * A j l := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [term,slope,avg]
  unfold column
  rw [h,h]
  field_simp

private theorem term_sum (A : Fin k → Fin m → ℝ) {s : ℝ} (hs : 0 < s)
    (β : ℝ) (x : Fin k → ℝ) :
    (∑ i, ∑ l, term A β s x i l) = β/2 *
      ∑ i, prob β x i * ((∑ l, A i l * A i l) -
        avg β x (fun j => ∑ l, A i l * A j l)) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [term_eq A hs,← mul_sum, sum_sub_distrib]
  rw [sum_comm (f := fun l j => prob β x j * (A i l * A j l))]
  simp only [avg,mul_sum]

private def contribution (A : Fin k → Fin m → ℝ) (β s : ℝ)
    (g : Samples m → Fin k → ℝ) (x : Samples m → Fin m → ℝ)
    (i : Fin k) (l : Fin m) (z : Samples m) :=
  A i l / (2*s) * (x z l * prob β (g z) i)

private theorem transform (hk : 0 < k) (A : Fin k → Fin m → ℝ) (β s : ℝ)
    (g : Samples m → Fin k → ℝ) (hg : Continuous g)
    (x : Samples m → Fin m → ℝ) (hx : ∀ l, Integrable (fun z => x z l) (jointLaw m))
    (he : ∀ i l, (∫ z, x z l * prob β (g z) i ∂jointLaw m) =
      ∫ z, slope β (g z) (column A s l) i ∂jointLaw m) :
    Integrable (fun z => ∑ i, ∑ l, contribution A β s g x i l z) (jointLaw m) ∧
    Integrable (fun z => ∑ i, ∑ l, term A β s (g z) i l) (jointLaw m) ∧
    (∫ z, ∑ i, ∑ l, contribution A β s g x i l z ∂jointLaw m) =
      ∫ z, ∑ i, ∑ l, term A β s (g z) i l ∂jointLaw m := by
  have hf (i l) : Integrable (contribution A β s g x i l) (jointLaw m) :=
    ((hx l).mul_bdd ((continuous_prob β i).comp hg).aestronglyMeasurable
      (ae_of_all _ fun z => norm_prob_le hk β (g z) i)).const_mul _
  have ht (i l) : Integrable (fun z => term A β s (g z) i l) (jointLaw m) := by
    have h := Integrable.of_bound (μ := jointLaw m)
      ((continuous_slope β (column A s l) i).comp hg).aestronglyMeasurable _
        (ae_of_all _ fun z => slope_norm hk β (g z) (column A s l) i)
    exact h.const_mul _
  refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => hf i l)),
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => ht i l)),
    transfer hf ht ?_⟩
  intro i l
  unfold contribution term
  rw [integral_const_mul,integral_const_mul,he]

private theorem contribution_eq (A B : Fin k → Fin m → ℝ) (β t : ℝ) (z : Samples m) :
    avg β (mix A B t z) (velocity A B t z) =
      (∑ i, ∑ l, contribution A β (Real.sqrt t) (mix A B t) Prod.fst i l z) -
      ∑ i, ∑ l, contribution B β (Real.sqrt (1-t)) (mix A B t) Prod.snd i l z := by
  rw [← sum_sub_distrib,avg]
  refine sum_congr rfl fun i _ => ?_
  rw [velocity,mul_sub]
  congr 1 <;> simp only [contribution,process,mul_sum] <;>
    exact sum_congr rfl fun _ _ => by ring

private theorem stein_mix_fst (hk : 0 < k) (hb : 0 < β)
    (A B : Fin k → Fin m → ℝ) (t : ℝ) (i : Fin k) (l : Fin m) :
    (∫ z, z.1 l * prob β (mix A B t z) i ∂jointLaw m) =
      ∫ z, slope β (mix A B t z) (column A (Real.sqrt t) l) i ∂jointLaw m := by
  let h := column A (Real.sqrt t) l
  refine stein_fst (C := max 1 (‖β‖ * (‖h i‖ + ‖h‖))) l
    ((continuous_prob β i).comp (continuous_mix A B t))
    ((continuous_slope β h i).comp (continuous_mix A B t)) ?_ ?_ ?_
  · intro z
    let u := fun y => mix A B t (Function.update z.1 l y,z.2)
    have hd (j : Fin k) : HasDerivAt (fun y => u y j) (h j) (z.1 l) :=
      ((process_deriv A z.1 j l).const_mul (Real.sqrt t)).add_const (Real.sqrt (1-t) * process B z.2 j)
    have he : u (z.1 l) = mix A B t z := by simp [u]
    have hh := hasDerivAt_prob hk hb (u := u) hd i
    rw [he] at hh
    exact hh
  · intro z
    rw [← Real.norm_eq_abs]
    exact (norm_prob_le hk β _ i).trans (le_max_left _ _)
  · intro z
    rw [← Real.norm_eq_abs]
    exact (slope_norm hk β _ h i).trans (le_max_right _ _)

private theorem stein_mix_snd (hk : 0 < k) (hb : 0 < β)
    (A B : Fin k → Fin m → ℝ) (t : ℝ) (i : Fin k) (l : Fin m) :
    (∫ z, z.2 l * prob β (mix A B t z) i ∂jointLaw m) =
      ∫ z, slope β (mix A B t z) (column B (Real.sqrt (1-t)) l) i ∂jointLaw m := by
  let h := column B (Real.sqrt (1-t)) l
  refine stein_snd (C := max 1 (‖β‖ * (‖h i‖ + ‖h‖))) l
    ((continuous_prob β i).comp (continuous_mix A B t))
    ((continuous_slope β h i).comp (continuous_mix A B t)) ?_ ?_ ?_
  · intro z
    let u := fun y => mix A B t (z.1,Function.update z.2 l y)
    have hd (j : Fin k) : HasDerivAt (fun y => u y j) (h j) (z.2 l) :=
      ((process_deriv B z.2 j l).const_mul (Real.sqrt (1-t))).const_add (Real.sqrt t * process A z.1 j)
    have he : u (z.2 l) = mix A B t z := by simp [u]
    have hh := hasDerivAt_prob hk hb (u := u) hd i
    rw [he] at hh
    exact hh
  · intro z
    rw [← Real.norm_eq_abs]
    exact (norm_prob_le hk β _ i).trans (le_max_left _ _)
  · intro z
    rw [← Real.norm_eq_abs]
    exact (slope_norm hk β _ h i).trans (le_max_right _ _)

/-- The sum of differences of increment variances in the derivative. -/
def variation (A B : Fin k → Fin m → ℝ) (β : ℝ) (x : Fin k → ℝ) :=
  β/4 * ∑ i, ∑ j, prob β x i * prob β x j *
    ((∑ l, (A i l - A j l)^2) - ∑ l, (B i l - B j l)^2)

theorem expected_velocity (hk : 0 < k) (hb : 0 < β)
    (A B : Fin k → Fin m → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (∫ z, avg β (mix A B t z) (velocity A B t z) ∂jointLaw m) =
      ∫ z, variation A B β (mix A B t z) ∂jointLaw m := by
  obtain ⟨hf,hf',he⟩ := transform hk A β (Real.sqrt t) _ (continuous_mix A B t)
    Prod.fst (fun l => (integrable_sample_coord l).comp_fst _)
    (stein_mix_fst hk hb A B t)
  obtain ⟨hg,hg',hu⟩ := transform hk B β (Real.sqrt (1-t)) _ (continuous_mix A B t)
    Prod.snd (fun l => (integrable_sample_coord l).comp_snd _)
    (stein_mix_snd hk hb A B t)
  simp_rw [contribution_eq]
  rw [integral_sub hf hg,he,hu,← integral_sub hf' hg']
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [term_sum A (Real.sqrt_pos.mpr ht.1),term_sum B (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)),
    covariance_sum hk,covariance_sum hk,variation]
  simp_rw [mul_sub,sum_sub_distrib]
  ring

theorem interpolation_deriv (hk : 0 < k) (hb : 0 < β) (A B : Fin k → Fin m → ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => ∫ z, logSum β (mix A B u z) ∂jointLaw m)
      (∫ z, variation A B β (mix A B t z) ∂jointLaw m) t := by
  rw [← expected_velocity hk hb A B ht]
  exact logSum_interchange hk hb A B ht

theorem logSum_comparison (hk : 0 < k) (hb : 0 < β) (A B : Fin k → Fin m → ℝ)
    (h : ∀ i j, (∑ l, (A i l - A j l)^2) ≤ ∑ l, (B i l - B j l)^2) :
    (∫ z, logSum β (mix A B 1 z) ∂jointLaw m) ≤
      ∫ z, logSum β (mix A B 0 z) ∂jointLaw m := by
  refine mix_mono hk hb A B fun t ht => ?_
  rw [expected_velocity hk hb A B ht]
  refine integral_nonpos fun z => ?_
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sum_nonpos fun i _ => sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (prob_pos hk β _ i).le (prob_pos hk β _ j).le)
        (sub_nonpos.mpr (h i j)))

theorem integrable_maximum_process (hk : 0 < k) (A : Fin k → Fin m → ℝ) :
    Integrable (fun x => maximum hk (process A x)) (Body.law m) := by
  have hi : Integrable (process A) (Body.law m) := integrable_pi_iff.mpr (integrable_process A)
  exact hi.norm.mono' ((continuous_maximum hk).comp (continuous_process A)).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (abs_maximum_le hk _))

/-- Finite Gaussian comparison. The two processes need only be ordered
by their increment variances. -/
theorem comparison (hk : 0 < k) (A B : Fin k → Fin m → ℝ)
    (h : ∀ i j, (∑ l, (A i l - A j l)^2) ≤ ∑ l, (B i l - B j l)^2) :
    (∫ x, maximum hk (process A x) ∂Body.law m) ≤
      ∫ x, maximum hk (process B x) ∂Body.law m := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let b := (|Real.log k| + 1)/ε
  have hb : 0 < b := by unfold b; positivity
  have hg : Real.log k/b ≤ ε := by
    rw [div_le_iff₀ hb,show ε*b = |Real.log k| + 1 by unfold b; field_simp]
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have hf := (integrable_maximum_process hk A).comp_fst (Body.law m)
  have ht := (integrable_maximum_process hk B).comp_snd (Body.law m)
  have h₁ := integral_mono hf (integrable_logSum_mix hk hb A B 1)
    (fun z => by simpa only [mix_one] using maximum_le_logSum hk hb (mix A B 1 z))
  have h₂ := integral_mono (integrable_logSum_mix hk hb A B 0) (ht.add (integrable_const ε))
    (fun z => by
      change logSum b (mix A B 0 z) ≤ maximum hk (process B z.2) + ε
      rw [mix_zero]
      exact (logSum_le hk hb _).trans (add_le_add le_rfl hg))
  have hh := h₁.trans ((logSum_comparison hk hb A B h).trans h₂)
  dsimp only [Pi.add_apply,jointLaw] at hh
  rw [integral_add ht (integrable_const ε),integral_const] at hh
  rw [integral_fun_fst (fun x => maximum hk (process A x)),
    integral_fun_snd (fun x => maximum hk (process B x))] at hh
  simpa using hh

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # §4, p. 8. Finite Gaussian comparison processes on independent spaces -/
noncomputable section
namespace Slicing.Paper.Gauss
open Finset MeasureTheory ProbabilityTheory
open Slicing.Body (law)
variable {m n k : ℕ}

def combine (m n : ℕ) : ((Fin m → ℝ) × (Fin n → ℝ)) ≃ᵐ (Fin (m+n) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)

theorem combine_preserving (m n : ℕ) :
    MeasurePreserving (combine m n) ((law m).prod (law n)) (law (m+n)) :=
  (measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ => gaussianReal 0 1))

theorem combine_left (z : (Fin m → ℝ) × (Fin n → ℝ)) (i : Fin m) :
    combine m n z (Fin.castAdd n i) = z.1 i := by
  unfold combine
  rw [MeasurableEquiv.trans_apply,show Fin.castAdd n i = finSumFinEquiv (.inl i) by rfl,
    MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem combine_right (z : (Fin m → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    combine m n z (Fin.natAdd m i) = z.2 i := by
  unfold combine
  rw [MeasurableEquiv.trans_apply,show Fin.natAdd m i = finSumFinEquiv (.inr i) by rfl,
    MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

variable (hk : 0 < k) (A : Fin k → Fin m → ℝ) (B : Fin k → Fin n → ℝ)

def jointRows (i : Fin k) := Fin.append (A i) (B i)

theorem process_joint (z : (Fin m → ℝ) × (Fin n → ℝ)) (i : Fin k) :
    process (jointRows A B) (combine m n z) i = process A z.1 i + process B z.2 i := by
  rw [process,Fin.sum_univ_add]
  simp only [jointRows,Fin.append_left,Fin.append_right,combine_left,combine_right,process]

def meanMax (hk : 0 < k) (A : Fin k → Fin m → ℝ) :=
  ∫ x, maximum hk (process A x) ∂law m

theorem jointRows_increment (i j : Fin k) :
    (∑ l, (jointRows A B i l - jointRows A B j l)^2) =
      (∑ l, (A i l - A j l)^2) + ∑ l, (B i l - B j l)^2 := by
  rw [Fin.sum_univ_add]
  simp only [jointRows,Fin.append_left,Fin.append_right]

theorem meanMax_joint :
    meanMax hk (jointRows A B) = ∫ z, maximum hk
      (fun i => process A z.1 i + process B z.2 i) ∂(law m).prod (law n) := by
  rw [meanMax,← (combine_preserving m n).integral_comp']
  exact integral_congr_ae (ae_of_all _ fun z =>
    congrArg (maximum hk) (funext (process_joint A B z)))

theorem meanMax_joint_le :
    meanMax hk (jointRows A B) ≤ meanMax hk A + meanMax hk B := by
  have hp := combine_preserving m n
  have h₀ := integrable_maximum_process hk (jointRows A B)
  have h₁ := (integrable_maximum_process hk A).comp_fst (law n)
  have h₂ := (integrable_maximum_process hk B).comp_snd (law m)
  have h := integral_mono ((hp.integrable_comp h₀.aestronglyMeasurable).mpr h₀) (h₁.add h₂)
    (fun z => by
      change maximum hk (process (jointRows A B) (combine m n z)) ≤
        maximum hk (process A z.1) + maximum hk (process B z.2)
      obtain ⟨i,hi⟩ := exists_maximum hk (process (jointRows A B) (combine m n z))
      rw [hi,process_joint]
      exact add_le_add (le_maximum hk _ _) (le_maximum hk _ _))
  dsimp only [Pi.add_apply,Function.comp_apply] at h
  rw [integral_add h₁ h₂,integral_fun_fst (fun x => maximum hk (process A x)),
    integral_fun_snd (fun x => maximum hk (process B x))] at h
  rw [meanMax,← hp.integral_comp']
  simpa [meanMax] using h

theorem meanMax_left (n : ℕ) :
    meanMax hk (jointRows A (0 : Fin k → Fin n → ℝ)) = meanMax hk A := by
  rw [meanMax_joint]
  have hz (x : Fin n → ℝ) (i : Fin k) : process 0 x i = 0 := by simp [process]
  simp_rw [hz,add_zero]
  rw [integral_fun_fst (fun x => maximum hk (process A x))]
  simp [meanMax]

theorem meanMax_right (m : ℕ) :
    meanMax hk (jointRows (0 : Fin k → Fin m → ℝ) B) = meanMax hk B := by
  rw [meanMax_joint]
  have hz (x : Fin m → ℝ) (i : Fin k) : process 0 x i = 0 := by simp [process]
  simp_rw [hz,zero_add]
  rw [integral_fun_snd (fun x => maximum hk (process B x))]
  simp [meanMax]

theorem comparison_general
    (h : ∀ i j, (∑ l, (A i l - A j l)^2) ≤ ∑ l, (B i l - B j l)^2) :
    meanMax hk A ≤ meanMax hk B := by
  rw [← meanMax_left hk A n,← meanMax_right hk B m]
  apply comparison
  intro i j
  rw [jointRows_increment,jointRows_increment]
  simpa using h i j

theorem meanMax_scale {c : ℝ} (hc : 0 ≤ c) :
    meanMax hk (fun i l => c*A i l) = c*meanMax hk A := by
  rw [meanMax,meanMax,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  let D := fun i l => c*A i l
  have hd (i : Fin k) : process D x i = c*process A x i := by
    simp only [D,process,mul_sum,mul_assoc]
  obtain ⟨i,hi⟩ := exists_maximum hk (process D x)
  obtain ⟨j,hj⟩ := exists_maximum hk (process A x)
  apply le_antisymm
  · rw [hi,hd]
    exact mul_le_mul_of_nonneg_left (le_maximum hk _ i) hc
  · rw [hj,← hd]
    exact le_maximum hk _ j

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # Section 5.1, page 10. Horizontal Gaussian motion in the covariance range

Conditionally on a time t, a common vector of independent Gaussians
produces each horizontal displacement. Projecting onto any row gives
exactly the scalar heat average with variance t times the row variance. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory Finset Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {n r : ℕ} (V : Rows n r) (v : Fin n → ℝ)

def horizontal (t : ℝ≥0) (g : Fin r → ℝ) : Fin n → ℝ :=
  Real.sqrt t • vector V g

theorem horizontal_continuous :
    Continuous (fun z : ℝ≥0 × (Fin r → ℝ) => horizontal V z.1 z.2) := by
  unfold horizontal
  exact (by fun_prop : Continuous (fun z : ℝ≥0 × (Fin r → ℝ) => Real.sqrt z.1)).smul
    ((vector_continuous V).comp continuous_snd)

theorem horizontal_dot (t : ℝ≥0) (g : Fin r → ℝ) :
    v ⬝ᵥ horizontal V t g = Real.sqrt t * gaussian (fun j => ∑ i, v i * V i j) g := by
  rw [horizontal,dotProduct_smul,smul_eq_mul,vector_dot]

theorem horizontal_integrable (t : ℝ≥0) :
    Integrable (fun g => v ⬝ᵥ horizontal V t g) (law r) := by
  simp only [horizontal_dot]
  exact ((gaussian_memLp _).integrable (by norm_num)).const_mul _

theorem horizontal_mean (t : ℝ≥0) :
    (∫ g, v ⬝ᵥ horizontal V t g ∂law r) = 0 := by
  simp only [horizontal_dot,integral_const_mul,gaussian_mean_zero,mul_zero]

theorem horizontal_sq_integrable (t : ℝ≥0) :
    Integrable (fun g => (v ⬝ᵥ horizontal V t g)^2) (law r) := by
  simp only [horizontal_dot,mul_pow]
  exact (gaussian_sq_integrable _).const_mul _

theorem horizontal_sq_mean (t : ℝ≥0) :
    (∫ g, (v ⬝ᵥ horizontal V t g)^2 ∂law r) = (t:ℝ)*quad (cov V) v := by
  simp only [horizontal_dot,mul_pow,Real.sq_sqrt t.coe_nonneg,integral_const_mul,
    gaussian_sq_mean,vector_variance]

variable (x y : ℝ) {ε : ℝ}

private theorem hlog_le (hε : 0 < ε) {q : ℝ} (hq : 0 ≤ q) (z : ℝ) :
    |Real.log ((x+z)^2 + y^2*q + ε^2)| ≤
      (|Real.log (ε^2)| + 2*x^2 + y^2*q + ε^2) + 2*z^2 := by
  have hl : ε^2 ≤ (x+z)^2 + y^2*q + ε^2 := le_add_of_nonneg_left (by positivity)
  refine abs_le.mpr ⟨?_,?_⟩
  · refine le_trans ?_ (Real.log_le_log (sq_pos_of_pos hε) hl)
    linarith only [neg_abs_le (Real.log (ε^2)),sq_nonneg x,sq_nonneg ε,sq_nonneg z,
      mul_nonneg (sq_nonneg y) hq]
  · refine (Real.log_le_self ((sq_nonneg ε).trans hl)).trans ?_
    linarith only [sq_nonneg (x-z),abs_nonneg (Real.log (ε^2))]

theorem horizontal_log_integrable (he : 0 < ε) (t : ℝ≥0) :
    Integrable (fun g => Real.log ((x + v ⬝ᵥ horizontal V t g)^2 +
      y^2*quad (cov V) v + ε^2)) (law r) := by
  have hi := horizontal_sq_integrable V v t
  have hq : 0 ≤ quad (cov V) v := by
    rw [← vector_variance]
    exact sum_nonneg fun _ _ => sq_nonneg _
  refine ((integrable_const (|Real.log (ε^2)| + 2*x^2 + y^2*quad (cov V) v + ε^2)).add
    (hi.const_mul 2)).mono' (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun g => ?_)
  · simp only [horizontal_dot,gaussian]
    fun_prop
  · rw [Real.norm_eq_abs]
    exact hlog_le x y he hq _

theorem horizontal_log_bound (he : 0 < ε) (t : ℝ≥0) :
    (∫ g, |Real.log ((x + v ⬝ᵥ horizontal V t g)^2 +
      y^2*quad (cov V) v + ε^2)| ∂law r) ≤
      |Real.log (ε^2)| + 2*x^2 + (2*(t:ℝ)+y^2)*quad (cov V) v + ε^2 := by
  have hq : 0 ≤ quad (cov V) v := by
    rw [← vector_variance]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hi := (horizontal_sq_integrable V v t).const_mul 2
  have hc : Integrable (fun _ : Fin r → ℝ =>
      |Real.log (ε^2)| + 2*x^2 + y^2*quad (cov V) v + ε^2) (law r) := integrable_const _
  refine (integral_mono (horizontal_log_integrable V v x y he t).abs (hc.add hi)
    (fun g => hlog_le x y he hq _)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hc hi,integral_const_mul,horizontal_sq_mean,integral_const,
    probReal_univ,one_smul]
  ring

theorem heat_horizontal (he : 0 < ε) (t : ℝ≥0) :
    heat x (Real.sqrt (quad (cov V) v)) ε t y =
      ∫ g, Real.log ((x + v ⬝ᵥ horizontal V t g)^2 + y^2*quad (cov V) v + ε^2) ∂law r := by
  let q := quad (cov V) v
  have hq : 0 ≤ q := by
    unfold q
    rw [← vector_variance]
    exact sum_nonneg fun _ _ => sq_nonneg _
  let f (z : ℝ) := Real.log ((x + Real.sqrt t*z)^2 + y^2*q + ε^2)
  have hf : Continuous f := by
    unfold f
    apply Continuous.log (by fun_prop)
    intro z
    positivity
  let a (j : Fin r) := ∑ i, v i * V i j
  have ha : Measurable (gaussian a) := by unfold gaussian; fun_prop
  have hs : Measurable (fun z : ℝ => Real.sqrt q*z) := by fun_prop
  have hh : (gaussianReal 0 1).map (fun z => Real.sqrt q*z) = (law r).map (gaussian a) := by
    unfold a
    rw [gaussianReal_map_const_mul,mul_zero,mul_one,gaussian_law,vector_variance]
    exact congrArg (gaussianReal 0) (NNReal.eq ((Real.sq_sqrt hq).trans
      (Real.coe_toNNReal _ hq).symm))
  calc
    _ = ∫ z, f (Real.sqrt q*z) ∂gaussianReal 0 1 := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change Real.log ((x+Real.sqrt q*Real.sqrt t*z)^2 + (Real.sqrt q*y)^2 + ε^2) = _
      rw [mul_pow,Real.sq_sqrt hq,mul_comm q (y^2),mul_comm (Real.sqrt q) _,mul_assoc]
    _ = ∫ g, f (gaussian a g) ∂law r := by
      rw [← integral_map hs.aemeasurable hf.aestronglyMeasurable,hh,
        integral_map ha.aemeasurable hf.aestronglyMeasurable]
    _ = _ := by simp only [horizontal_dot,f,q,a]

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 10. Brownian comparison between two arbitrary heights -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open Finset Matrix MeasureTheory ProbabilityTheory Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {a m ε : ℝ} {n r : ℕ}
  (V : Rows n r) (v : Fin n → ℝ) (x l : ℝ)

def displacement (a m : ℝ) (z : Ω × (Fin r → ℝ)) :=
  horizontal V (b.duration a m z.1) z.2

def rowLog (a m ε : ℝ) (z : Ω × (Fin r → ℝ)) :=
  Real.log ((x + v ⬝ᵥ b.displacement V a m z)^2 +
    (l+b.endpoint a m z.1)^2*quad (cov V) v + ε^2)

omit [IsProbabilityMeasure P] in
theorem displacement_meas (a m : ℝ) : Measurable (b.displacement V a m) :=
  (horizontal_continuous V).measurable.comp
    (((b.duration_meas a m).comp measurable_fst).prodMk measurable_snd)

omit [IsProbabilityMeasure P] in
theorem rowLog_meas (a m ε : ℝ) : Measurable (b.rowLog V v x l a m ε) := by
  have hm := b.displacement_meas V a m
  have hy := b.endpoint_meas a m
  unfold rowLog dotProduct
  fun_prop

set_option maxHeartbeats 500000 in
theorem row_integrable (ha : 0 < a) (ham : a < m) (he : 0 < ε) :
    Integrable (b.rowLog V v x l a m ε) (P.prod (law r)) := by
  have hme := (b.rowLog_meas V v x l a m ε).aestronglyMeasurable (μ := P.prod (law r))
  rw [integrable_prod_iff hme]
  refine ⟨ae_of_all P fun ω => horizontal_log_integrable V v x (l+b.endpoint a m ω) he (b.duration a m ω),?_⟩
  have ht := b.duration_integrable a (ha.trans ham)
  have hq : 0 ≤ quad (cov V) v := by
    rw [← vector_variance]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hI : Integrable (fun ω => |Real.log (ε^2)| + 2*x^2 +
      (2*(b.duration a m ω:ℝ)+(l^2+(l+m)^2))*quad (cov V) v + ε^2) P :=
    ((integrable_const _).add (((ht.const_mul 2).add (integrable_const _)).mul_const _)).add
      (integrable_const _)
  refine Integrable.mono_nonneg hI hme.norm.integral_prod_right' ?_ ?_
  · exact ae_of_all _ (fun ω => integral_nonneg (fun g => norm_nonneg (b.rowLog V v x l a m ε (ω,g))))
  filter_upwards [b.duration_boundary ha ham] with ω hw
  simp only [Real.norm_eq_abs]
  refine (horizontal_log_bound V v x (l+b.endpoint a m ω) he (b.duration a m ω)).trans ?_
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hq)) le_rfl
  unfold endpoint
  rcases hw with h|h
  · rw [h,add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [h]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem row_mean (ha : 0 < a) (ham : a < m) (he : 0 < ε) :
    Real.log (x^2+(l+a)^2*quad (cov V) v+ε^2) ≤
      ∫ z, b.rowLog V v x l a m ε z ∂P.prod (law r) := by
  have hq : 0 ≤ quad (cov V) v := by
    rw [← vector_variance]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have h := (b.heat_exit_shift ha ham x (Real.sqrt (quad (cov V) v)) l he).2
  rw [mul_pow,Real.sq_sqrt hq,mul_comm (quad (cov V) v)] at h
  rw [integral_prod _ (b.row_integrable V v x l ha ham he)]
  exact h.trans_eq (integral_congr_ae (ae_of_all P fun ω =>
    heat_horizontal V v x (l+b.endpoint a m ω) he (b.duration a m ω)))

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # Section 5.1. Moments of the common horizontal exit

Condition on the vertical path. Before and after coordinatewise clipping,
the horizontal displacement has zero mean by Gaussian symmetry. Its
unclipped covariance equals the covariance rate times the mean exit time. -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open Finset Matrix MeasureTheory ProbabilityTheory Slicing.Frame Clip
open Slicing.Body (law)
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {a m R : ℝ} {n r : ℕ} (V : Rows n r) (v : Fin n → ℝ)

omit [IsProbabilityMeasure P] in
theorem displacement_centered (a m : ℝ) (ω : Ω) :
    (∫ g, v ⬝ᵥ b.displacement V a m (ω,g) ∂law r) = 0 :=
  horizontal_mean V v (b.duration a m ω)

omit [IsProbabilityMeasure P] in
theorem displacement_dot_meas (a m : ℝ) :
    Measurable (fun z => v ⬝ᵥ b.displacement V a m z) := by
  have hm := b.displacement_meas V a m
  unfold dotProduct
  fun_prop

theorem displacement_sq_integrable (ha : 0 < a) (ham : a < m) :
    Integrable (fun z => (v ⬝ᵥ b.displacement V a m z)^2) (P.prod (law r)) := by
  have hm := ((b.displacement_dot_meas V v a m).pow_const 2).aestronglyMeasurable
    (μ := P.prod (law r))
  rw [integrable_prod_iff hm]
  refine ⟨ae_of_all P fun ω => horizontal_sq_integrable V v (b.duration a m ω),?_⟩
  refine ((b.duration_integrable a (ha.trans ham)).mul_const (quad (cov V) v)).congr
    (ae_of_all P fun ω => ?_)
  simp only [Real.norm_eq_abs,abs_pow,sq_abs]
  exact (horizontal_sq_mean V v (b.duration a m ω)).symm

theorem displacement_integrable (ha : 0 < a) (ham : a < m) :
    Integrable (fun z => v ⬝ᵥ b.displacement V a m z) (P.prod (law r)) :=
  ((memLp_two_iff_integrable_sq (b.displacement_dot_meas V v a m).aestronglyMeasurable).mpr
    (b.displacement_sq_integrable V v ha ham)).integrable (by norm_num)

theorem displacement_mean (ha : 0 < a) (ham : a < m) :
    (∫ z, v ⬝ᵥ b.displacement V a m z ∂P.prod (law r)) = 0 := by
  rw [integral_prod _ (b.displacement_integrable V v ha ham)]
  simp only [b.displacement_centered,integral_zero]

theorem displacement_sq_mean (ha : 0 < a) (ham : a < m) :
    (∫ z, (v ⬝ᵥ b.displacement V a m z)^2 ∂P.prod (law r)) = a*(m-a)*quad (cov V) v := by
  rw [integral_prod _ (b.displacement_sq_integrable V v ha ham)]
  simp only [displacement,horizontal_sq_mean]
  rw [integral_mul_const,b.duration_mean ha ham]

theorem displacement_coord_sq_integrable (ha : 0 < a) (ham : a < m) (i : Fin n) :
    Integrable (fun z => (b.displacement V a m z i)^2) (P.prod (law r)) := by
  simpa only [single_one_dotProduct] using
    b.displacement_sq_integrable V (Pi.single i 1) ha ham

theorem displacement_coord_sq_mean (ha : 0 < a) (ham : a < m) (i : Fin n) :
    (∫ z, (b.displacement V a m z i)^2 ∂P.prod (law r)) = a*(m-a)*cov V i i := by
  simpa only [quad,single_one_dotProduct,mulVec_single_one,Matrix.col_apply] using
    b.displacement_sq_mean V (Pi.single i 1) ha ham

theorem displacement_energy_integrable (ha : 0 < a) (ham : a < m) :
    Integrable (fun z => ∑ i, (b.displacement V a m z i)^2) (P.prod (law r)) :=
  integrable_finsetSum _ fun i _ => b.displacement_coord_sq_integrable V ha ham i

theorem displacement_energy (ha : 0 < a) (ham : a < m) :
    (∫ z, ∑ i, (b.displacement V a m z i)^2 ∂P.prod (law r)) =
      a*(m-a)*(cov V).trace := by
  rw [integral_finsetSum _ (fun i _ => b.displacement_coord_sq_integrable V ha ham i),
    Matrix.trace,mul_sum]
  exact sum_congr rfl fun i _ => b.displacement_coord_sq_mean V ha ham i

def clipped (a m R : ℝ) (z : Ω × (Fin r → ℝ)) (i : Fin n) :=
  max (-R) (min R (b.displacement V a m z i))

omit [IsProbabilityMeasure P] in
theorem clipped_meas (a m R : ℝ) : Measurable (b.clipped V a m R) := by
  have hm := b.displacement_meas V a m
  unfold clipped
  fun_prop

omit [IsProbabilityMeasure P] in
theorem clipped_eq_trial (a m R : ℝ) (ω : Ω) (g : Fin r → ℝ) :
    b.clipped V a m R (ω,g) =
      trial (8*R) (Real.sqrt (b.duration a m ω) • V) g := by
  funext i
  have hR : 8*R/8 = R := by ring
  simp only [clipped,displacement,horizontal,trial,hR,Pi.smul_apply,smul_eq_mul,vector,
    gaussian,mul_sum,mul_assoc]

omit [IsProbabilityMeasure P] in
theorem clipped_centered (a m : ℝ) (hR : 0 ≤ R) (ω : Ω) :
    (∫ g, v ⬝ᵥ b.clipped V a m R (ω,g) ∂law r) = 0 := by
  let A : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => v ⬝ᵥ u
      map_add' := fun u w => dotProduct_add _ _ _
      map_smul' := fun c u => dotProduct_smul _ _ _ }
  simp only [b.clipped_eq_trial]
  exact trial_linear_mean _ (by positivity) A

omit [IsProbabilityMeasure P] in
theorem clipped_bound (a m : ℝ) (hR : 0 ≤ R) (z : Ω × (Fin r → ℝ)) (i : Fin n) :
    |b.clipped V a m R z i| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hR) (min_le_left _ _)⟩

theorem clipped_integrable (a m : ℝ) (hR : 0 ≤ R) :
    Integrable (fun z => v ⬝ᵥ b.clipped V a m R z) (P.prod (law r)) := by
  unfold dotProduct
  refine integrable_finsetSum _ fun i _ => Integrable.const_mul ?_ (v i)
  refine Integrable.of_bound
    (((measurable_pi_apply i).comp (b.clipped_meas V a m R)).aestronglyMeasurable)
    R (ae_of_all _ fun z => ?_)
  exact (Real.norm_eq_abs _).trans_le (b.clipped_bound V a m hR z i)

theorem clipped_mean (a m : ℝ) (hR : 0 ≤ R) :
    (∫ z, v ⬝ᵥ b.clipped V a m R z ∂P.prod (law r)) = 0 := by
  rw [integral_prod _ (b.clipped_integrable V v a m hR)]
  simp only [b.clipped_centered V v a m hR,integral_zero]

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §5.1. Quadratic identities for one jump between two heights

For a jump from h to the endpoints l and m, the interpolation defect
of the concave quadratic y ↦ y(α − y) is (h − l)(m − h). This is exactly
the mean duration, hence it cancels the added horizontal variance.
-/
noncomputable section
namespace Slicing.Paper.Motion
open Finset Matrix MeasureTheory ProbabilityTheory Slicing.Frame Clip
open Slicing.Body (law)

def potential (m y z q : ℝ) := z^2 + (y*(m-y)+y/m)*q

def quadratic (α β y z q : ℝ) := z^2 + (y*(α-y)*q + β*y)

theorem quadratic_potential (m y z q : ℝ) :
    quadratic m (q/m) y z q = potential m y z q := by
  unfold quadratic potential
  ring

namespace Driver
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {l h m : ℝ} {n r : ℕ} (V : Rows n r) (v : Fin n → ℝ) (z : ℝ)

/-- The law on the two boundary heights, tested against any function. -/
theorem height_law (hlh : l < h) (hhm : h < m) (F : ℝ → ℝ) :
    Integrable (fun ω => F (l + b.endpoint (h-l) (m-l) ω)) P ∧
    (∫ ω, F (l + b.endpoint (h-l) (m-l) ω) ∂P) =
      F l + (h-l)/(m-l)*(F m - F l) := by
  have ha := sub_pos.mpr hlh
  have hab : h-l < m-l := sub_lt_sub_right hhm l
  let A := {ω | b.endpoint (h-l) (m-l) ω = m-l}
  have hA : MeasurableSet A :=
    measurableSet_eq_fun (b.endpoint_meas (h-l) (m-l)) measurable_const
  have he : (fun ω => F (l + b.endpoint (h-l) (m-l) ω)) =ᵐ[P]
      fun ω => F l + A.indicator (fun _ => F m - F l) ω := by
    filter_upwards [b.duration_boundary ha hab] with ω hω
    change b.endpoint (h-l) (m-l) ω = 0 ∨ b.endpoint (h-l) (m-l) ω = m-l at hω
    rcases hω with hx|hx
    · have hn : ω ∉ A := fun hy => (ha.trans hab).ne (hx.symm.trans hy)
      rw [hx,Set.indicator_of_notMem hn,add_zero,add_zero]
    · rw [hx,Set.indicator_of_mem (show ω ∈ A from hx),add_sub_cancel,add_sub_cancel]
  have hi := (integrable_const (μ := P) (F m - F l)).indicator hA
  refine ⟨((integrable_const _).add hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add (integrable_const _) hi,integral_indicator_const _ hA,
    integral_const,probReal_univ,one_smul,smul_eq_mul,show P.real A = _ from b.upper_prob ha hab]

theorem height_integrable (hlh : l < h) (hhm : h < m) :
    Integrable (fun ω => l + b.endpoint (h-l) (m-l) ω) P :=
  (b.height_law hlh hhm id).1

theorem height_mean (hlh : l < h) (hhm : h < m) :
    (∫ ω, l + b.endpoint (h-l) (m-l) ω ∂P) = h := by
  have he := (b.height_law hlh hhm id).2
  simp only [id_eq,div_mul_cancel₀ _ (sub_pos.mpr (hlh.trans hhm)).ne'] at he
  exact he.trans (by ring)

theorem jump_sq (hlh : l < h) (hhm : h < m) :
    Integrable (fun t => (z + v ⬝ᵥ b.displacement V (h-l) (m-l) t)^2) (P.prod (law r)) ∧
    (∫ t, (z + v ⬝ᵥ b.displacement V (h-l) (m-l) t)^2 ∂P.prod (law r)) =
      z^2 + (h-l)*(m-h)*quad (cov V) v := by
  have ha := sub_pos.mpr hlh
  have hab : h-l < m-l := sub_lt_sub_right hhm l
  have hi := b.displacement_integrable V v ha hab
  have hi₂ := b.displacement_sq_integrable V v ha hab
  have hj : Integrable (fun t => z^2 + 2*z*(v ⬝ᵥ b.displacement V (h-l) (m-l) t)) (P.prod (law r)) :=
    (integrable_const (z^2)).add (hi.const_mul (2*z))
  simp_rw [add_sq]
  refine ⟨hj.add hi₂,?_⟩
  rw [integral_add hj hi₂,integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul,b.displacement_mean V v ha hab,b.displacement_sq_mean V v ha hab,
    integral_const,probReal_univ,one_smul]
  ring

theorem potential_general (α β : ℝ) (hlh : l < h) (hhm : h < m) :
    Integrable (fun t => quadratic α β (l + b.endpoint (h-l) (m-l) t.1)
      (z + v ⬝ᵥ b.displacement V (h-l) (m-l) t) (quad (cov V) v)) (P.prod (law r)) ∧
    (∫ t, quadratic α β (l + b.endpoint (h-l) (m-l) t.1)
      (z + v ⬝ᵥ b.displacement V (h-l) (m-l) t) (quad (cov V) v) ∂P.prod (law r)) =
      quadratic α β h z (quad (cov V) v) := by
  let q := quad (cov V) v
  let F := fun y => y*(α-y)*q + β*y
  obtain ⟨hx,ex⟩ := b.jump_sq V v z hlh hhm
  obtain ⟨hy,ey⟩ := b.height_law hlh hhm F
  refine ⟨hx.add (hy.comp_fst (law r)),?_⟩
  unfold quadratic
  rw [integral_add hx (hy.comp_fst (law r)),ex,
    integral_fun_fst (fun ω => F (l + b.endpoint (h-l) (m-l) ω)),probReal_univ,one_smul,ey]
  unfold F q
  have hm := (sub_pos.mpr (hlh.trans hhm)).ne'
  field_simp
  ring

theorem potential_integrable (hlh : l < h) (hhm : h < m) :
    Integrable (fun t => potential m (l + b.endpoint (h-l) (m-l) t.1)
      (z + v ⬝ᵥ b.displacement V (h-l) (m-l) t) (quad (cov V) v)) (P.prod (law r)) := by
  simpa only [quadratic_potential] using
    (b.potential_general V v z m (quad (cov V) v / m) hlh hhm).1

theorem potential_mean (hlh : l < h) (hhm : h < m) :
    (∫ t, potential m (l + b.endpoint (h-l) (m-l) t.1)
      (z + v ⬝ᵥ b.displacement V (h-l) (m-l) t) (quad (cov V) v) ∂P.prod (law r)) =
      potential m h z (quad (cov V) v) := by
  simpa only [quadratic_potential] using
    (b.potential_general V v z m (quad (cov V) v / m) hlh hhm).2

end Driver

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. Weighted second moments through a change of covariance

For fixed denominators, one Brownian jump preserves the weighted sum.
A subsequent change in covariance contributes a linear term. At either
boundary the sum is the normalized squared displacement, with one
additional covariance term at the upper boundary.
-/
noncomputable section
namespace Slicing.Paper.Motion
open Finset Matrix MeasureTheory ProbabilityTheory Slicing.Frame Clip
open Slicing.Body (law)
variable {n k : ℕ} (u : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
  (m y : ℝ) (Z : Fin n → ℝ) (Q : Cov n)

def weighted : ℝ := ∑ j, potential m y (u j ⬝ᵥ Z) (quad Q (u j)) / d j

theorem weighted_split :
    weighted u d m y Z Q = (∑ j, (u j ⬝ᵥ Z)^2 / d j) +
      (y*(m-y)+y/m) * ∑ j, quad Q (u j) / d j := by
  simp only [weighted,potential,add_div,mul_div_assoc,sum_add_distrib,mul_sum]

theorem weighted_jump (C : Cov n) :
    weighted u d m y Z (Q+C) = weighted u d m y Z Q +
      (y*(m-y)+y/m) * ∑ j, quad C (u j) / d j := by
  rw [weighted_split,weighted_split]
  simp only [quad,add_mulVec,dotProduct_add,add_div,sum_add_distrib,mul_add,add_assoc]

theorem weighted_nn (hd : ∀ j, 0 < d j) (hy : 0 ≤ y) (hym : y ≤ m) (hQ : Q.PosSemidef) :
    0 ≤ weighted u d m y Z Q := by
  rw [weighted_split]
  exact add_nonneg (sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hd j).le)
    (mul_nonneg (add_nonneg (mul_nonneg hy (sub_nonneg.mpr hym)) (div_nonneg hy (hy.trans hym)))
      (sum_nonneg fun j _ => div_nonneg (quad_nn hQ _) (hd j).le))

theorem weighted_lower : weighted u d m 0 Z Q = ∑ j, (u j ⬝ᵥ Z)^2 / d j := by
  simp [weighted_split]

theorem weighted_upper (hm : 0 < m) :
    weighted u d m m Z Q = (∑ j, (u j ⬝ᵥ Z)^2 / d j) + ∑ j, quad Q (u j) / d j := by
  simp [weighted_split,hm.ne']

theorem weighted_terminal (hm : 0 < m) (he : y = 0 ∨ y = m) :
    weighted u d m y Z Q = (∑ j, (u j ⬝ᵥ Z)^2 / d j) +
      if y = m then ∑ j, quad Q (u j) / d j else 0 := by
  rcases he with rfl|rfl
  · simp [weighted_lower,hm.ne]
  · simp [weighted_upper u d _ Z Q hm]

namespace Driver
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {l h : ℝ} {r : ℕ}

theorem weighted_mean (b : Driver P) (V : Rows n r) (u : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (Z : Fin n → ℝ) {m : ℝ} (hlh : l < h) (hhm : h < m) :
    Integrable (fun t => weighted u d m (l + b.endpoint (h-l) (m-l) t.1)
      (Z + b.displacement V (h-l) (m-l) t) (cov V)) (P.prod (law r)) ∧
    (∫ t, weighted u d m (l + b.endpoint (h-l) (m-l) t.1)
      (Z + b.displacement V (h-l) (m-l) t) (cov V) ∂P.prod (law r)) =
      weighted u d m h Z (cov V) := by
  have hi (j : Fin k) := (b.potential_integrable V (u j) (u j ⬝ᵥ Z) hlh hhm).div_const (d j)
  simp only [weighted,dotProduct_add]
  refine ⟨integrable_finsetSum _ fun j _ => hi j,?_⟩
  rw [integral_finsetSum _ fun j _ => hi j]
  exact sum_congr rfl fun j _ => by
    rw [integral_div,b.potential_mean V (u j) (u j ⬝ᵥ Z) hlh hhm]

end Driver

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # Section 5.1, page 11. Adding an independent Gaussian motion

Append the columns of the new covariance factor to the old factor.
The old and new displacements use disjoint independent coordinates of
the same Gaussian sample, including when one factor has width zero. -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory ProbabilityTheory Matrix Finset
open Slicing.Body (law)
variable {n r s : ℕ}

def splitLeft (r s : ℕ) (g : Fin (r+s) → ℝ) (i : Fin r) := g (Fin.castAdd s i)
def splitRight (r s : ℕ) (g : Fin (r+s) → ℝ) (i : Fin s) := g (Fin.natAdd r i)

theorem split_eq (r s : ℕ) :
    (fun g => (splitLeft r s g,splitRight r s g)) = (Gauss.combine r s).symm := by
  funext g
  obtain ⟨z,rfl⟩ := (Gauss.combine r s).surjective g
  rw [MeasurableEquiv.symm_apply_apply]
  exact Prod.ext (funext (Gauss.combine_left z)) (funext (Gauss.combine_right z))

theorem split_preserving (r s : ℕ) :
    MeasurePreserving (fun g => (splitLeft r s g,splitRight r s g))
      (law (r+s)) ((law r).prod (law s)) := by
  rw [split_eq]
  exact (Gauss.combine_preserving r s).symm _

theorem splitLeft_preserving (r s : ℕ) :
    MeasurePreserving (splitLeft r s) (law (r+s)) (law r) :=
  measurePreserving_fst.comp (split_preserving r s)

theorem splitRight_preserving (r s : ℕ) :
    MeasurePreserving (splitRight r s) (law (r+s)) (law s) :=
  measurePreserving_snd.comp (split_preserving r s)

theorem split_indep (r s : ℕ) :
    IndepFun (splitLeft r s) (splitRight r s) (law (r+s)) := by
  have hl := splitLeft_preserving r s
  have hr := splitRight_preserving r s
  rw [indepFun_iff_map_prod_eq_prod_map_map hl.measurable.aemeasurable
    hr.measurable.aemeasurable,hl.map_eq,hr.map_eq]
  exact (split_preserving r s).map_eq

theorem splitLeft_append (x : Fin r → ℝ) (y : Fin s → ℝ) :
    splitLeft r s (Fin.append x y) = x := by
  funext i
  exact Fin.append_left x y i

theorem splitRight_append (x : Fin r → ℝ) (y : Fin s → ℝ) :
    splitRight r s (Fin.append x y) = y := by
  funext i
  exact Fin.append_right x y i

theorem append_preserving (r s : ℕ) :
    MeasurePreserving (fun z : (Fin r → ℝ) × (Fin s → ℝ) => Fin.append z.1 z.2)
      ((law r).prod (law s)) (law (r+s)) := by
  have h : (fun z : (Fin r → ℝ) × (Fin s → ℝ) => Fin.append z.1 z.2) = Gauss.combine r s := by
    funext z
    apply (Gauss.combine r s).symm.injective
    rw [MeasurableEquiv.symm_apply_apply,← split_eq]
    exact Prod.ext (splitLeft_append _ _) (splitRight_append _ _)
  rw [h]
  exact Gauss.combine_preserving r s

variable (V : Rows n r) (W : Rows n s)

def combine : Rows n (r+s) := fun i => Fin.append (V i) (W i)

theorem cov_combine : cov (combine V W) = cov V + cov W := by
  ext i j
  simp only [cov,combine,of_apply,Matrix.add_apply,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

theorem cov_zero_left (r : ℕ) (W : Rows n s) :
    cov (combine (0 : Rows n r) W) = cov W := by
  rw [cov_combine]
  have hz : cov (0 : Rows n r) = 0 := by ext; simp [cov]
  rw [hz,zero_add]

theorem vector_combine (g : Fin (r+s) → ℝ) :
    vector (combine V W) g = vector V (splitLeft r s g) + vector W (splitRight r s g) := by
  funext i
  simp only [vector,gaussian,combine,Pi.add_apply,Fin.sum_univ_add,Fin.append_left,
    Fin.append_right,splitLeft,splitRight]

theorem vector_combine_append (x : Fin r → ℝ) (y : Fin s → ℝ) :
    vector (combine V W) (Fin.append x y) = vector V x + vector W y := by
  rw [vector_combine,splitLeft_append,splitRight_append]

theorem vector_zero_left (r : ℕ) (W : Rows n s) (g : Fin (r+s) → ℝ) :
    vector (combine (0 : Rows n r) W) g = vector W (splitRight r s g) := by
  rw [vector_combine]
  have hz : vector (0 : Rows n r) (splitLeft r s g) = 0 := by ext; simp [vector,gaussian]
  rw [hz,zero_add]

theorem vector_split_indep :
    IndepFun (fun g => vector V (splitLeft r s g)) (fun g => vector W (splitRight r s g))
      (law (r+s)) :=
  (split_indep r s).comp (vector_continuous V).measurable (vector_continuous W).measurable

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # Section 5.1, page 11. A transition to the next lower height

At the upper exit the process stays fixed. At the current lower height
it restarts with a fresh independent driver and a covariance factor
that can depend measurably on the past. -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory Clip
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (b : Driver P)
  {n r : ℕ} {l h m y : ℝ}

def nextY (l h m y : ℝ) (ω : Ω) :=
  if y = h then l + b.endpoint (h-l) (m-l) ω else y

def nextX (V : Rows n r) (l h m y : ℝ) (X : Fin n → ℝ) (z : Ω × (Fin r → ℝ)) :=
  if y = h then X + b.displacement V (h-l) (m-l) z else X

theorem nextY_boundary [IsProbabilityMeasure P] (hlh : l < h) (hhm : h < m)
    (hy : y = h ∨ y = m) :
    ∀ᵐ ω ∂P, b.nextY l h m y ω = l ∨ b.nextY l h m y ω = m := by
  rcases hy with rfl|rfl
  · filter_upwards [b.duration_boundary (sub_pos.mpr hlh) (sub_lt_sub_right hhm l)]
      with ω hω
    simp only [nextY,ite_true,endpoint]
    exact hω.imp (fun h₀ => by rw [h₀,add_zero]) (fun hm => by rw [hm,add_sub_cancel])
  · exact ae_of_all _ fun ω => Or.inr (ite_eq_right hhm.ne')

variable {α : Type*} [MeasurableSpace α]

theorem meas_nextY (l h m : ℝ) {y : α → ℝ} {ω : α → Ω}
    (hy : Measurable y) (hω : Measurable ω) :
    Measurable (fun t => b.nextY l h m (y t) (ω t)) :=
  Measurable.ite (measurableSet_eq_fun hy measurable_const)
    (measurable_const.add ((b.endpoint_meas (h-l) (m-l)).comp hω)) hy

theorem meas_displacement (a m : ℝ) {V : α → Rows n r} {z : α → Ω × (Fin r → ℝ)}
    (hV : Measurable V) (hz : Measurable z) :
    Measurable (fun t => b.displacement (V t) a m (z t)) := by
  have ht := (b.duration_meas a m).comp hz.fst
  unfold displacement horizontal vector gaussian
  fun_prop

theorem meas_nextX (l h m : ℝ) {V : α → Rows n r} {y : α → ℝ}
    {X : α → Fin n → ℝ} {z : α → Ω × (Fin r → ℝ)}
    (hV : Measurable V) (hy : Measurable y) (hX : Measurable X) (hz : Measurable z) :
    Measurable (fun t => b.nextX (V t) l h m (y t) (X t) (z t)) :=
  Measurable.ite (measurableSet_eq_fun hy measurable_const)
    (hX.add (b.meas_displacement (h-l) (m-l) hV hz)) hX

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §5.1. The inverse square root of the exit time on the lower boundary

Optional sampling gives a linear bound on the mass of short lower exits.
Integrating it at times u⁻² bounds the mean of the Gaussian density factor.
-/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (b : Driver P) {a m : ℝ}

theorem lower_meas (a m : ℝ) :
    MeasurableSet {ω | a + b.B (b.duration a m ω) ω = 0} := by
  have h : Measurable (fun ω => b.B (b.duration a m ω) ω) :=
    (measurable_uncurry_of_continuous_of_measurable b.cont b.meas).comp
      ((b.duration_meas a m).prodMk measurable_id)
  exact measurableSet_eq_fun (measurable_const.add h) measurable_const

theorem duration_ne_zero_of_lower (ha : 0 < a) {ω : Ω}
    (hω : a + b.B (b.duration a m ω) ω = 0) : b.duration a m ω ≠ 0 := by
  intro hd
  rw [hd,b.zero,add_zero] at hω
  exact ha.ne' hω

variable [IsProbabilityMeasure P]

theorem lower_small (ha : 0 < a) (ham : a < m) (t : ℝ≥0) :
    P.real {ω | a + b.B (b.duration a m ω) ω = 0 ∧ b.duration a m ω ≤ t} ≤ (t:ℝ)/a^2 := by
  let A := {ω | a + b.B (b.duration a m ω) ω = 0 ∧ b.duration a m ω ≤ t}
  have hA : MeasurableSet A :=
    (b.lower_meas a m).inter (measurableSet_le (f := b.duration a m) (g := fun _ => t)
      (b.duration_meas a m) measurable_const)
  refine (le_div_iff₀ (sq_pos_of_pos ha)).mpr ?_
  change P.real A * a^2 ≤ (t:ℝ)
  rw [← smul_eq_mul, ← integral_indicator_const (a^2) hA]
  calc
    _ ≤ ∫ ω, (b.B (b.stop a m t ω) ω)^2 ∂P := by
      apply integral_mono_ae ((integrable_const _).indicator hA) (b.stop_sq_integrable a m t)
      filter_upwards [b.stop_min_ae a (ha.trans ham)] with ω hω
      by_cases hx : ω ∈ A
      · rw [indicator_of_mem hx,hω,min_eq_right hx.2,eq_neg_of_add_eq_zero_right hx.1,neg_sq]
      · rw [indicator_of_notMem hx]
        exact sq_nonneg _
    _ = ∫ ω, (b.stop a m t ω : ℝ) ∂P := b.stop_sq_mean a m t
    _ ≤ ∫ _ : Ω, (t : ℝ) ∂P := integral_mono (b.stop_integrable a m t) (integrable_const _)
      (fun ω => NNReal.coe_le_coe.mpr (b.stop_le a m t ω))
    _ = (t : ℝ) := by simp

private theorem inverse_tail (ha : 0 < a) (ham : a < m) (u : ℝ) (hu : 0 < u) :
    (P.restrict {ω | a + b.B (b.duration a m ω) ω = 0}).real
      {ω | u < (Real.sqrt (b.duration a m ω))⁻¹} ≤ u^(-2:ℝ)/a^2 := by
  have hX : Measurable fun ω => (Real.sqrt (b.duration a m ω))⁻¹ :=
    (NNReal.continuous_coe.measurable.comp (b.duration_meas a m)).sqrt.inv
  rw [measureReal_restrict_apply (measurableSet_lt measurable_const hX),Real.rpow_neg hu.le,
    Real.rpow_two,← inv_pow]
  refine (measureReal_mono ?_).trans (b.lower_small ha ham ⟨u⁻¹^2,sq_nonneg _⟩)
  rintro ω ⟨hx,hy⟩
  have hd : 0 < (b.duration a m ω : ℝ) :=
    NNReal.coe_pos.mpr (lt_of_le_of_ne bot_le (b.duration_ne_zero_of_lower ha hy).symm)
  exact ⟨hy,NNReal.coe_le_coe.mp
    (Real.sqrt_le_iff.mp ((lt_inv_comm₀ hu (Real.sqrt_pos.2 hd)).mp hx).le).2⟩

/-- Split the tail integral at 1/a. Each of the two pieces contributes at most 1/a. -/
theorem lower_inv_sqrt_sharp (ha : 0 < a) (ham : a < m) :
    IntegrableOn (fun ω => (Real.sqrt (b.duration a m ω))⁻¹)
      {ω | a + b.B (b.duration a m ω) ω = 0} P ∧
    (∫ ω in {ω | a + b.B (b.duration a m ω) ω = 0},
      (Real.sqrt (b.duration a m ω))⁻¹ ∂P) ≤ 2/a := by
  let Q := P.restrict {ω | a + b.B (b.duration a m ω) ω = 0}
  let X := fun ω => (Real.sqrt (b.duration a m ω))⁻¹
  have hX : Measurable X := (NNReal.continuous_coe.measurable.comp (b.duration_meas a m)).sqrt.inv
  have hx : 0 ≤ᵐ[Q] X := ae_of_all _ fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hp := inv_pos.mpr ha
  have h₁ : (∫⁻ u in Ioc (0:ℝ) a⁻¹, Q {ω | u < X ω}) ≤ ENNReal.ofReal a⁻¹ := by
    calc
      _ ≤ ∫⁻ _ in Ioc (0:ℝ) a⁻¹, 1 := by
        exact lintegral_mono fun u =>
          (Measure.restrict_le_self (μ := P) ..).trans prob_le_one
      _ = _ := by rw [setLIntegral_one,Real.volume_Ioc,sub_zero]
  have h₂ : (∫⁻ u in Ioi a⁻¹, Q {ω | u < X ω}) ≤ ENNReal.ofReal a⁻¹ := by
    have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hp).div_const (a^2)
    have hn : 0 ≤ᵐ[volume.restrict (Ioi a⁻¹)] (fun u => u^(-2:ℝ)/a^2) := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := a⁻¹))] with u hu
      have hu' : 0 < u := hp.trans hu
      exact div_nonneg (Real.rpow_nonneg hu'.le _) (sq_nonneg _)
    calc
      _ ≤ ∫⁻ u in Ioi a⁻¹, ENNReal.ofReal (u^(-2:ℝ)/a^2) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := a⁻¹))] with u hu
        simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
          ENNReal.ofReal_le_ofReal (b.inverse_tail ha ham u (hp.trans hu))
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_div,
          integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hp,
          show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one,inv_inv]
        congr 1
        field_simp
  have hb : (∫⁻ ω, ENNReal.ofReal (X ω) ∂Q) ≤ ENNReal.ofReal (2/a) := by
    rw [lintegral_eq_lintegral_meas_lt _ hx hX.aemeasurable,← Ioc_union_Ioi_eq_Ioi hp.le]
    exact (lintegral_union_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by
      rw [← ENNReal.ofReal_add hp.le hp.le,show a⁻¹+a⁻¹ = 2/a by ring]))
  refine ⟨⟨hX.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hx).mpr
    (hb.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  change (∫ ω, X ω ∂Q) ≤ 2/a
  rw [integral_eq_lintegral_of_nonneg_ae hx hX.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem lower_inv_sqrt (ha : 0 < a) (ham : a < m) :
    IntegrableOn (fun ω => (Real.sqrt (b.duration a m ω))⁻¹)
      {ω | a + b.B (b.duration a m ω) ω = 0} P ∧
    (∫ ω in {ω | a + b.B (b.duration a m ω) ω = 0},
      (Real.sqrt (b.duration a m ω))⁻¹ ∂P) ≤ 4/a := by
  obtain ⟨hi,hb⟩ := b.lower_inv_sqrt_sharp ha ham
  exact ⟨hi,hb.trans (div_le_div_of_nonneg_right (by norm_num) ha.le)⟩

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. Harmonic measure of the strip at the lower boundary

At frequency ξ its transform is the lower exit Laplace transform at
the absolute frequency multiplied by the standard deviation. The
intervening height cancels in the product of the two transforms. -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n r : ℕ} (V : Rows n r) (v : Fin n → ℝ)

theorem horizontal_law (t : ℝ≥0) :
    (law r).map (fun g => v ⬝ᵥ horizontal V t g) =
      gaussianReal 0 (t*(quad (cov V) v).toNNReal) := by
  let w (i : Fin r) := ∑ j, v j * V j i
  have hm : Measurable (gaussian w) := by unfold gaussian;fun_prop
  rw [show (fun g => v ⬝ᵥ horizontal V t g) = (Real.sqrt t * ·) ∘ gaussian w from
      funext (horizontal_dot V v t),← Measure.map_map (by fun_prop) hm,gaussian_law,
      gaussianReal_map_const_mul,mul_zero]
  have he : (NNReal.mk ((Real.sqrt t)^2) (sq_nonneg _) : ℝ≥0) = t := NNReal.eq (Real.sq_sqrt t.coe_nonneg)
  rw [he]
  unfold w
  rw [vector_variance]

theorem horizontal_character (t : ℝ≥0) (ξ : ℝ) :
    (∫ g, Complex.exp (ξ*(v ⬝ᵥ horizontal V t g : ℝ)*Complex.I) ∂law r) =
      (Real.exp (- (t:ℝ)*(|ξ| * Real.sqrt (quad (cov V) v))^2/2) : ℂ) := by
  have hu : 0 ≤ quad (cov V) v := by
    rw [← vector_variance]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hm : Measurable (fun g => v ⬝ᵥ horizontal V t g) := by
    simp only [horizontal_dot,gaussian]
    fun_prop
  have he := charFun_apply_real (μ:=(law r).map (fun g => v ⬝ᵥ horizontal V t g)) ξ
  rw [integral_map hm.aemeasurable (by fun_prop),horizontal_law,charFun_gaussianReal] at he
  rw [← he,Complex.ofReal_exp,mul_pow,sq_abs,Real.sq_sqrt hu]
  congr 1
  have hz : ((t*(quad (cov V) v).toNNReal:ℝ≥0):ℂ) = (t:ℝ)*(quad (cov V) v:ℂ) := by
    rw [NNReal.coe_mul,Real.coe_toNNReal _ hu,Complex.ofReal_mul]
  rw [hz]
  push_cast
  ring

namespace Driver
variable (b : Driver P)
def rowLaw (a m : ℝ) : Measure ℝ :=
  ((P.restrict {ω | b.endpoint a m ω = 0}).prod (law r)).map
    (fun z => v ⬝ᵥ b.displacement V a m z)

instance rowLaw_finite (a m : ℝ) : IsFiniteMeasure (b.rowLaw V v a m) := by
  unfold rowLaw
  infer_instance

theorem rowLaw_char {a m : ℝ} (ha : 0 < a) (ham : a < m) (ξ : ℝ) :
    let θ := |ξ| * Real.sqrt (quad (cov V) v)
    charFun (b.rowLaw V v a m) ξ = ((sinhRate θ (m-a)/sinhRate θ m:ℝ):ℂ) := by
  intro θ
  let A := {ω | b.endpoint a m ω = 0}
  let g (z : Ω × (Fin r → ℝ)) := v ⬝ᵥ b.displacement V a m z
  have hm : Measurable g := b.displacement_dot_meas V v a m
  have hi : Integrable (fun z => Complex.exp (ξ*g z * Complex.I)) ((P.restrict A).prod (law r)) := by
    apply Integrable.of_bound (by fun_prop) 1
    exact ae_of_all _ fun z => by rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  rw [rowLaw,charFun_apply_real,integral_map hm.aemeasurable (by fun_prop), integral_prod _ hi]
  simp only [g,displacement,horizontal_character]
  rw [integral_complex_ofReal,b.laplace_lower ha ham (by positivity)]


theorem rowLaw_across {l h y m : ℝ} (hlh : l < h) (hhy : h < y) (hym : y < m) :
    b.rowLaw V v (y-h) (m-h) ∗ b.rowLaw V v (h-l) (m-l) =
      b.rowLaw V v (y-l) (m-l) := by
  apply Measure.ext_of_charFun
  funext ξ
  let θ := |ξ| * Real.sqrt (quad (cov V) v)
  rw [charFun_conv,b.rowLaw_char V v (sub_pos.mpr hhy) (sub_lt_sub_right hym h) ξ,
      b.rowLaw_char V v (sub_pos.mpr hlh) (sub_lt_sub_right (hhy.trans hym) l) ξ,
      b.rowLaw_char V v (sub_pos.mpr (hlh.trans hhy)) (sub_lt_sub_right hym l) ξ]
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
      ← Complex.ofReal_mul,div_mul_div_cancel₀ (sinhRate_pos
        (by unfold θ;positivity : 0 ≤ θ) (sub_pos.mpr (hhy.trans hym))).ne']

end Driver
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. The strip extension and the expectation at the next hit -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (b : Driver P)
  {n r : ℕ} (V : Rows n r) (v : Fin n → ℝ) {f : ℝ → ℝ} {l h y m B : ℝ}

def strip (f : ℝ → ℝ) (l y m x : ℝ) :=
  if y = l then f x else ∫ z, f (x+z) ∂b.rowLaw V v (y-l) (m-l)

omit [IsProbabilityMeasure P] in
@[simp] theorem strip_lower (x : ℝ) : b.strip V v f l l m x = f x := by simp [strip]

theorem strip_integral (hf : Measurable f) (hly : l < y) (m x : ℝ) :
    b.strip V v f l y m x =
      ∫ z, if b.endpoint (y-l) (m-l) z.1 = 0 then
        f (x + v ⬝ᵥ b.displacement V (y-l) (m-l) z) else 0 ∂P.prod (law r) := by
  let A := {ω | b.endpoint (y-l) (m-l) ω = 0}
  let u (z : Ω × (Fin r → ℝ)) := f (x + v ⬝ᵥ b.displacement V (y-l) (m-l) z)
  have ha : MeasurableSet A := measurableSet_eq_fun (b.endpoint_meas _ _) measurable_const
  have he : (P.restrict A).prod (law r) =
      (P.prod (law r)).restrict (A ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have hg : Measurable (fun z : ℝ => f (x+z)) := hf.comp (by fun_prop)
  rw [strip,ite_eq_right hly.ne',rowLaw,integral_map (b.displacement_dot_meas V v _ _).aemeasurable
    hg.aestronglyMeasurable,he,← integral_indicator (ha.prod MeasurableSet.univ)]
  simp [Set.indicator,A]

theorem strip_meas_x (hf : Measurable f) (l y m : ℝ) :
    Measurable (b.strip V v f l y m) := by
  unfold strip
  split
  · exact hf
  have hm : Measurable (fun z : ℝ × ℝ => f (z.1+z.2)) := hf.comp (by fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem strip_semigroup (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hlh : l ≤ h) (hhy : h < y) (hym : y < m) (x : ℝ) :
    b.strip V v f l y m x =
      b.strip V v (b.strip V v f l h m) h y m x := by
  rcases hlh.eq_or_lt with rfl|hlh
  · rw [show b.strip V v f l l m = f from funext (b.strip_lower V v)]
  simp only [strip,ite_eq_right hhy.ne',ite_eq_right hlh.ne',ite_eq_right (hlh.trans hhy).ne']
  have hi : Integrable (fun z : ℝ => f (x+z))
      (b.rowLaw V v (y-h) (m-h) ∗ b.rowLaw V v (h-l) (m-l)) :=
    Integrable.of_bound (hf.comp (by fun_prop : Measurable (x+·))).aestronglyMeasurable B
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb _))
  rw [← b.rowLaw_across V v hlh hhy hym,integral_conv hi]
  simp only [add_assoc]

theorem strip_next (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hlh : l ≤ h) (hhy : h < y) (hym : y < m)
    {z : ℝ} (hz : z = y ∨ z = m) (x : ℝ) (X : Fin n → ℝ) :
    (∫ e, if b.nextY h y m z e.1 = h then
      b.strip V v f l h m (x + v ⬝ᵥ b.nextX V h y m z X e)
      else 0 ∂P.prod (law r)) =
      if z = y then b.strip V v f l y m (x + v ⬝ᵥ X) else 0 := by
  rcases hz with rfl|rfl
  · rw [ite_eq_left rfl,b.strip_semigroup V v hf hb hlh hhy hym,
      b.strip_integral V v (b.strip_meas_x V v hf l h m) hhy]
    simp [nextY,nextX,dotProduct_add,add_assoc]
  simp [nextY,hym.ne',(hhy.trans hym).ne']

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. Localization of the harmonic measure

Conditionally on the lifetime, the shifted Gaussian estimate retains
the factor min(1, t σ²/x²). Integrating this factor gives the y² decay
needed for a selection at an earlier height. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip Finset
open Slicing.Body (law)
open scoped NNReal
variable {n r : ℕ} (V : Rows n r) (v : Fin n → ℝ) {w σ x : ℝ}

theorem horizontal_decay (τ : ℝ≥0) (hw : 0 < w) (hx : 8*w ≤ |x|)
    (hσ : 0 < σ) (hs : quad (cov V) v = σ^2) :
    (law r).real {g | |x + v ⬝ᵥ horizontal V τ g| ≤ w} ≤
      384*w*σ^2/|x|^3 * min (τ:ℝ) ((|x|/σ)^2) := by
  have hxp : 0 < |x| := lt_of_lt_of_le (by positivity) hx
  have hxs : 0 < x^2 := sq_pos_of_ne_zero (abs_pos.mp hxp)
  let z (j : Fin r) := Real.sqrt τ*(∑ i, v i*V i j)
  have he (g : Fin r → ℝ) : v ⬝ᵥ horizontal V τ g = gaussian z g := by
    rw [horizontal_dot,gaussian,gaussian,mul_sum]
    exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  have hz : (∑ j, z j^2) = (τ:ℝ)*σ^2 := by
    simp only [z,mul_pow,Real.sq_sqrt τ.coe_nonneg,← mul_sum,vector_variance,hs]
  let t := 2*w/|x|
  have ht : 0 < t := by unfold t;positivity
  have ht' : t ≤ 1/4 := (div_le_iff₀ hxp).mpr (by linarith only [hx])
  let R := x^2+w^2+(τ:ℝ)*σ^2
  have hr : x^2 ≤ R := le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg w)) (by positivity)
  have hr' := hxs.trans_le hr
  have hh := baseline_small x hw z ht ht'
  rw [hz] at hh
  refine le_trans (measureReal_mono ?_) (hh.trans ?_)
  · intro g hg
    change |x + v ⬝ᵥ horizontal V τ g| ≤ w at hg
    rw [he] at hg
    have hv := pow_le_pow_left₀ (abs_nonneg _) hg 2
    rw [sq_abs] at hv
    have hx0 := abs_pos.mp hxp
    have hu : t^2 * x^2 = 4*w^2 := by
      unfold t
      rw [div_pow,sq_abs]
      field_simp
      ring
    change (x+gaussian z g)^2+w^2 ≤ t^2*R
    linarith only [hv,hu,mul_le_mul_of_nonneg_left hr (sq_nonneg t),sq_nonneg w]
  rcases le_total (τ:ℝ) ((|x|/σ)^2) with h|h
  · rw [min_eq_left h]
    refine (div_le_div_of_nonneg_left (by positivity) hxs hr).trans_eq ?_
    unfold t
    rw [← sq_abs x]
    field_simp
    <;> ring
  rw [min_eq_right h]
  have hu : (τ:ℝ)*σ^2 ≤ R := le_add_of_nonneg_left (by positivity)
  refine le_trans ?_ (le_of_eq (show 192*t = _ by unfold t;field_simp;ring))
  rw [div_le_iff₀ hr']
  exact mul_le_mul_of_nonneg_left hu (by positivity)

namespace Driver
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {a m : ℝ}

def ball (a m w x : ℝ) := (b.rowLaw V v a m).real {z | |x+z| ≤ w}

theorem ball_integral (a m w x : ℝ) :
    b.ball V v a m w x = ∫ ω in {ω | b.endpoint a m ω = 0},
      (law r).real {g | |x + v ⬝ᵥ horizontal V (b.duration a m ω) g| ≤ w} ∂P := by
  let A := {z : ℝ | |x+z| ≤ w}
  let Q := P.restrict {ω | b.endpoint a m ω = 0}
  have ha : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  let E := (fun z => v ⬝ᵥ b.displacement V a m z) ⁻¹' A
  have he : MeasurableSet E := (b.displacement_dot_meas V v a m) ha
  change (b.rowLaw V v a m).real A = _
  rw [rowLaw,measureReal_def,Measure.map_apply (b.displacement_dot_meas V v _ _) ha,← measureReal_def]
  have hE : (Q.prod (law r)).real E =
      ∫ z, E.indicator (fun _ => (1:ℝ)) z ∂Q.prod (law r) := by
    rw [integral_indicator_const _ he,smul_eq_mul,mul_one]
  rw [hE,integral_prod _ ((integrable_const _).indicator he)]
  refine integral_congr_ae (ae_of_all Q fun ω => ?_)
  have hm : MeasurableSet (Prod.mk ω ⁻¹' E) := (measurable_const.prodMk measurable_id) he
  change (∫ g, (Prod.mk ω ⁻¹' E).indicator (fun _ => (1:ℝ)) g ∂law r) =
    (law r).real (Prod.mk ω ⁻¹' E)
  rw [integral_indicator_const _ hm,smul_eq_mul,mul_one]


theorem ball_le_one (a m w x : ℝ) : b.ball V v a m w x ≤ 1 := by
  rw [ball_integral]
  by_cases hi : Integrable (fun ω => (law r).real
      {g | |x + v ⬝ᵥ horizontal V (b.duration a m ω) g| ≤ w})
      (P.restrict {ω | b.endpoint a m ω = 0})
  · refine (integral_mono hi (integrable_const (1:ℝ)) (fun _ => measureReal_le_one)).trans ?_
    rw [setIntegral_const,smul_eq_mul,mul_one]
    exact measureReal_le_one
  rw [integral_undef hi]
  exact zero_le_one

theorem ball_far (ha : 0 < a) (ham : a < m) (hw : 0 < w) (hx : 8*w ≤ |x|)
    (hσ : 0 < σ) (hs : quad (cov V) v = σ^2) :
    b.ball V v a m w x ≤ 768*w*σ*a/x^2 := by
  have hxp : 0 < |x| := lt_of_lt_of_le (by positivity) hx
  have hxs : 0 < x^2 := sq_pos_of_ne_zero (abs_pos.mp hxp)
  let C := 384*w*σ^2/|x|^3
  let q := |x|/σ
  have hc : 0 ≤ C := by unfold C;positivity
  have hq : 0 < q := by unfold q;positivity
  let T (ω : Ω) := min (b.duration a m ω:ℝ) (q^2)
  have hn (ω) : 0 ≤ T ω := le_min (NNReal.coe_nonneg _) (sq_nonneg _)
  have hi : Integrable T P := by
    have := b.duration_meas a m
    unfold T
    exact (b.duration_integrable a (ha.trans ham)).mono_nonneg (by fun_prop)
      (ae_of_all _ hn) (ae_of_all _ fun _ => min_le_left _ _)
  rw [ball_integral]
  by_cases hg : Integrable (fun ω => (law r).real
      {g | |x + v ⬝ᵥ horizontal V (b.duration a m ω) g| ≤ w})
      (P.restrict {ω | b.endpoint a m ω = 0})
  · refine (integral_mono hg ((hi.const_mul C).integrableOn)
      (fun ω => horizontal_decay V v _ hw hx hσ hs)).trans ?_
    refine (setIntegral_le_integral (hi.const_mul C)
      (ae_of_all _ fun ω => mul_nonneg hc (hn ω))).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (b.truncated_le ha ham hq) hc).trans_eq ?_
    unfold C q
    rw [← sq_abs x]
    field_simp
    ring
  rw [integral_undef hg]
  positivity


theorem ball_weight {y e : ℝ} (ha : 0 < a) (ham : a < m) (hw : 0 < w)
    (hσ : 0 < σ) (hs : quad (cov V) v = σ^2) (hy : a ≤ y)
    (hw' : w ≤ y*σ) (he : e^2 ≤ y^2*σ^2) (x : ℝ) :
    b.ball V v a m w x * (x^2+y^2*σ^2+e^2) ≤ 770*y^2*σ^2 := by
  have hyp := ha.trans_le hy
  have hu := b.ball_le_one V v a m w x
  have hz : 0 ≤ y^2*σ^2 := by positivity
  have h₁ : b.ball V v a m w x * x^2 ≤ 768*y^2*σ^2 := by
    rcases le_total (8*w) |x| with hx|hx
    · have hxp : 0 < |x| := lt_of_lt_of_le (by positivity) hx
      have hxs : 0 < x^2 := sq_pos_of_ne_zero (abs_pos.mp hxp)
      refine ((le_div_iff₀ hxs).mp (b.ball_far V v ha ham hw hx hσ hs)).trans ?_
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw'
        (by norm_num : (0:ℝ) ≤ 768)) hσ.le) hy ha.le (by positivity)).trans_eq (by ring)
    have hl := pow_le_pow_left₀ (abs_nonneg _) (hx.trans
      (mul_le_mul_of_nonneg_left hw' (by norm_num))) 2
    rw [sq_abs] at hl
    linarith only [hl,hz,mul_le_mul_of_nonneg_right hu (sq_nonneg x)]
  linarith only [h₁,mul_le_mul_of_nonneg_right hu hz,mul_le_mul_of_nonneg_right hu (sq_nonneg e),he]

end Driver
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. A monotonicity of Gaussian densities

Multiplication by the standard deviation removes the normalizing
denominator. This gives the one-sided comparison across a change of
rate directly, also for indicator data on the boundary. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {n r r' : ℕ} {σ σ' : ℝ}

private theorem scaled_pdf (τ : ℝ≥0) (hσ : 0 < σ) (x : ℝ) :
    σ * gaussianPDFReal 0 (τ*(σ^2).toNNReal) x =
      (Real.sqrt (2*Real.pi*τ))⁻¹ * Real.exp (-(x^2)/(2*((τ:ℝ)*σ^2))) := by
  rw [gaussianPDFReal,NNReal.coe_mul,Real.coe_toNNReal _ (sq_nonneg _),sub_zero,
    ← mul_assoc (2*Real.pi),Real.sqrt_mul (by positivity),Real.sqrt_sq hσ.le,
    mul_inv,← mul_assoc, mul_comm σ, mul_assoc _ σ⁻¹ σ,inv_mul_cancel₀ hσ.ne',mul_one]

theorem scaled_gaussian (τ : ℝ≥0) (hσ : 0 < σ) (hs : σ ≤ σ') (A : Set ℝ) :
    σ * (gaussianReal 0 (τ*(σ^2).toNNReal)).real A ≤
      σ' * (gaussianReal 0 (τ*(σ'^2).toNNReal)).real A := by
  rcases eq_or_ne τ 0 with rfl|ht
  · simp only [zero_mul]
    exact mul_le_mul_of_nonneg_right hs measureReal_nonneg
  have hτ : 0 < (τ:ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero ht)
  have hσ' := hσ.trans_le hs
  have hv := mul_ne_zero ht (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  have hv' := mul_ne_zero ht (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ')).ne'
  rw [measureReal_def,measureReal_def,gaussianReal_apply_eq_integral _ hv,
    gaussianReal_apply_eq_integral _ hv',
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
    ← integral_const_mul,← integral_const_mul]
  refine integral_mono ((integrable_gaussianPDFReal _ _).integrableOn.const_mul _)
    ((integrable_gaussianPDFReal _ _).integrableOn.const_mul _) (fun x => ?_)
  rw [scaled_pdf τ hσ,scaled_pdf τ hσ',neg_div,neg_div]
  gcongr

variable (V : Rows n r) (V' : Rows n r') (v : Fin n → ℝ)

theorem horizontal_mono (τ : ℝ≥0) (hσ : 0 < σ) (hs : σ ≤ σ')
    (hr : quad (cov V) v = σ^2) (hr' : quad (cov V') v = σ'^2) (w x : ℝ) :
    σ * (law r).real {g | |x + v ⬝ᵥ horizontal V τ g| ≤ w} ≤
      σ' * (law r').real {g | |x + v ⬝ᵥ horizontal V' τ g| ≤ w} := by
  let A := {z : ℝ | |x+z| ≤ w}
  have hm : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have he := scaled_gaussian τ hσ hs A
  rw [← hr,← hr',← horizontal_law,← horizontal_law,measureReal_def,measureReal_def,
    Measure.map_apply _ hm,Measure.map_apply _ hm] at he
  · exact he
  all_goals simp only [horizontal_dot,gaussian];fun_prop

namespace Driver
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P)

omit [IsProbabilityMeasure P] in
theorem ball_integrable (a m w x : ℝ) (Q : Measure Ω) [IsFiniteMeasure Q] :
    Integrable (fun ω => (law r).real
      {g | |x + v ⬝ᵥ horizontal V (b.duration a m ω) g| ≤ w}) Q := by
  let E := {z | |x + v ⬝ᵥ b.displacement V a m z| ≤ w}
  have hm : MeasurableSet E := measurableSet_le
    (measurable_const.add (b.displacement_dot_meas V v a m)).abs measurable_const
  have he := (measurable_measure_prodMk_left (ν:=law r) hm).ennreal_toReal
  refine Integrable.of_bound he.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem ball_mono (hσ : 0 < σ) (hs : σ ≤ σ')
    (hr : quad (cov V) v = σ^2) (hr' : quad (cov V') v = σ'^2) (a m w x : ℝ) :
    σ * b.ball V v a m w x ≤ σ' * b.ball V' v a m w x := by
  rw [ball_integral,ball_integral,← integral_const_mul,← integral_const_mul]
  exact integral_mono ((b.ball_integrable V v _ _ _ _ _).const_mul _)
    ((b.ball_integrable V' v _ _ _ _ _).const_mul _)
    (fun _ => horizontal_mono V V' v _ hσ hs hr hr' w x)

end Driver
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. Uniform initial mass for a prescribed row -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Slicing.Frame Clip ProbabilityTheory
open Slicing.Body (law)
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n r : ℕ} {m a x R h : ℝ}

/-- There is no optimization of this absolute constant. -/
def startFactor := Real.exp (-(10^14:ℝ))/16

theorem startFactor_pos : 0 < startFactor := by unfold startFactor;positivity

theorem prescribed_density (hR : 0 < R) (hx : x^2 ≤ 10^10*R)
    (hh : 0 < h) (hh' : h ≤ 1/2) {τ : ℝ≥0} (ht : 1/64 ≤ (τ:ℝ)) (ht' : (τ:ℝ) ≤ 64) :
    startFactor*h ≤ (gaussianReal 0 (τ*R.toNNReal)).real
      {z | |x+z| ≤ h*Real.sqrt R} := by
  let w := h*Real.sqrt R
  let I := Set.Icc (-w-x) (w-x)
  have hw : 0 < w := mul_pos hh (Real.sqrt_pos.mpr hR)
  have ht₀ : 0 < (τ:ℝ) := by linarith only [ht]
  have hn := mul_ne_zero (NNReal.coe_pos.mp ht₀).ne' (Real.toNNReal_pos.mpr hR).ne'
  have hI : {z | |x+z| ≤ h*Real.sqrt R} = I := by
    ext z
    simp only [I,Set.mem_ofPred,Set.mem_Icc,abs_le,w]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith only [ha,hb]
  rw [hI,measureReal_def,gaussianReal_apply_eq_integral _ hn,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  let c := (32*Real.sqrt R)⁻¹ * Real.exp (-(10^14:ℝ))
  have hc (z : ℝ) (hz : z ∈ I) : c ≤ gaussianPDFReal 0 (τ*R.toNNReal) z := by
    have h₁ : |x+z| ≤ w := by
      exact abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs,show w^2=h^2*R by unfold w; rw [mul_pow,Real.sq_sqrt hR.le]] at h₂
    have h₃ : z^2 ≤ 10^14*(2*((τ:ℝ)*R)) := by
      linarith only [h₂,hx,sq_nonneg (2*x+z),hR,
        mul_le_mul_of_nonneg_right ht hR.le,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hh' 2) hR.le]
    have hs : Real.sqrt (2*Real.pi*((τ:ℝ)*R)) ≤ 32*Real.sqrt R := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt hR.le]
      linarith only [hR,mul_le_mul_of_nonneg_right ht' hR.le,
        mul_le_mul_of_nonneg_right (show Real.pi < 4 by linarith only [Real.pi_lt_four]).le
          (mul_pos ht₀ hR).le]
    rw [gaussianPDFReal,NNReal.coe_mul,Real.coe_toNNReal _ hR.le,sub_zero]
    exact mul_le_mul (inv_anti₀ (by positivity) hs) (Real.exp_le_exp.mpr
      ((le_div_iff₀ (by positivity)).mpr (by linarith only [h₃]))) (by positivity) (by positivity)
  have hi := integral_mono_ae (integrableOn_const (μ:=volume) (s:=I) (C:=c)
    measure_Icc_lt_top.ne) (integrable_gaussianPDFReal 0 (τ*R.toNNReal)).integrableOn
    ((ae_restrict_mem measurableSet_Icc).mono hc)
  refine le_trans (le_of_eq ?_) hi
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,
    show w-x-(-w-x)=2*w by ring,max_eq_left (by positivity)]
  unfold startFactor c w
  field_simp
  <;> ring

namespace Driver
variable (b : Driver P)

def typical (a m : ℝ) := {ω | b.endpoint a m ω = 0 ∧
    1/64 ≤ (b.duration a m ω:ℝ) ∧ (b.duration a m ω:ℝ) ≤ 64}

theorem typical_meas (a m : ℝ) : MeasurableSet (b.typical a m) := by
  have := b.duration_meas a m
  have hv : Measurable (fun ω => (b.duration a m ω:ℝ)) := by fun_prop
  exact (measurableSet_eq_fun (b.endpoint_meas _ _) measurable_const).inter
    ((measurableSet_le measurable_const hv).inter
    (measurableSet_le hv measurable_const))

theorem typical_prob (ha : 1/2 ≤ a) (ha' : a ≤ 1) (ham : 1/2 ≤ m-a) (hm : m ≤ 2) :
    1/8 ≤ P.real (b.typical a m) := by
  have hap : 0 < a := by linarith only [ha]
  have ham' : a < m := by linarith only [ham]
  have hmp := hap.trans ham'
  let X := {ω | b.endpoint a m ω = 0}
  let A := {ω | b.endpoint a m ω = 0 ∧ b.duration a m ω ≤ (1/64:ℝ≥0)}
  let B := {ω | 64 ≤ (b.duration a m ω:ℝ)}
  have hl : 1/4 ≤ P.real X := by
    rw [show P.real X = _ from b.lower_prob hap ham',(le_div_iff₀ hmp)]
    linarith only [ham,hm]
  have hx : P.real A ≤ 1/16 := by
    refine (b.lower_small hap ham' (1/64)).trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos hap)]
    push_cast
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) ha 2]
  have hy : P.real B ≤ 1/16 := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => NNReal.coe_nonneg _)
      (b.duration_integrable a hmp) 64
    rw [b.duration_mean hap ham'] at h
    change 64*P.real B ≤ _ at h
    linarith only [h,sq_nonneg a,ha',mul_le_mul_of_nonneg_left hm hap.le]
  have hs : X ⊆ b.typical a m ∪ (A ∪ B) := by
    intro ω hω
    by_cases hv : b.duration a m ω ≤ 1/64
    · exact Or.inr (Or.inl ⟨hω,hv⟩)
    have hh := NNReal.coe_le_coe.mpr (le_of_not_ge hv)
    push_cast at hh
    rcases le_total (b.duration a m ω:ℝ) 64 with h|h
    · exact Or.inl ⟨hω,hh,h⟩
    exact Or.inr (Or.inr h)
  linarith only [hl,hx,hy,(measureReal_mono (μ:=P) hs).trans (measureReal_union_le _ _),
    measureReal_union_le (μ:=P) A B]

end Driver
end Slicing.Paper.Motion
end
end
