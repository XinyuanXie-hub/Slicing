module

public import Slicing.PaperExitAuxList

@[expose] public section

/-! # §11. Near-critical exponential moment of the vertical strip duration -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {a m : ℝ}

private theorem gaussian_cos_mul (x t : ℝ) (u : ℝ≥0) :
    (∫ z, Real.cos (t*z) ∂gaussianReal x u) =
      Real.exp (-((u:ℝ)*t^2/2)) * Real.cos (t*x) := by
  have hi : Integrable (fun z : ℝ => Complex.exp ((t:ℂ)*z*Complex.I))
      (gaussianReal x u) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z => ?_)
    rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  have he := integral_re hi
  simp only [RCLike.re_eq_complex_re] at he
  rw [← charFun_apply_real,charFun_gaussianReal] at he
  have hu : (u:ℂ)*(t:ℂ)^2/2 = (((u:ℝ)*t^2/2:ℝ):ℂ) := by push_cast; rfl
  rw [hu,← Complex.ofReal_mul,Complex.exp_re] at he
  simpa only [← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,sub_zero,zero_sub,add_zero] using he

private theorem strip_fatou {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (f n) P) (hn : ∀ n ω, 0 ≤ f n ω)
    (hb : ∀ n, (∫ ω, f n ω ∂P) ≤ C) (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, f n ω = g ω) :
    Integrable g P ∧ (∫ ω, g ω ∂P) ≤ C := by
  have hf (n) : 0 ≤ᵐ[P] f n := ae_of_all _ (hn n)
  have hg : 0 ≤ᵐ[P] g := by
    filter_upwards [he] with ω hω
    obtain ⟨n,hn'⟩ := hω.exists
    exact (hn n ω).trans_eq hn'
  have hm : AEStronglyMeasurable g P := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable)
    filter_upwards [he] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun _ h => h.symm)
  let X := fun (n : ℕ) (ω : Ω) => ENNReal.ofReal (f n ω)
  have hx (n) : AEMeasurable (X n) P := (hi n).aemeasurable.ennreal_ofReal
  have h₁ (n) : (∫⁻ ω, X n ω ∂P) ≤ ENNReal.ofReal C := by
    unfold X
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hf n)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have h₂ : (∫⁻ ω, ENNReal.ofReal (g ω) ∂P) ≤ ENNReal.ofReal C := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      ((lintegral_liminf_le' (u := atTop) hx).trans
        (liminf_le_of_frequently_le (Eventually.of_forall h₁).frequently))
    filter_upwards [he] with ω hω
    have ht : Tendsto (fun n => X n ω) atTop (𝓝 (ENNReal.ofReal (g ω))) :=
      tendsto_const_nhds.congr' (hω.mono fun n h => congrArg ENNReal.ofReal h.symm)
    exact ht.liminf_eq.symm
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hg).mpr (h₂.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hg hm]
  exact ENNReal.toReal_le_of_le_ofReal ((integral_nonneg (hn 0)).trans (hb 0)) h₂

def stripCos (q z : ℝ) (t : ℝ≥0) (ω : Ω) :=
  Real.exp (q^2/2*(t:ℝ))*Real.cos (q*(z+b.B t ω))

theorem strip_stop (q z a m : ℝ) (t : ℝ≥0) :
    Integrable (fun ω => b.stripCos q z (b.stop a m t ω) ω) P ∧
    (∫ ω, b.stripCos q z (b.stop a m t ω) ω ∂P) = Real.cos (q*z) := by
  have hb (s : ℝ≥0) (ω) : |b.stripCos q z s ω| ≤ Real.exp (q^2/2*(s:ℝ)) := by
    rw [stripCos,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hi (s) : Integrable (b.stripCos q z s) P := by
    have := b.meas s
    refine Integrable.of_bound ?_ _ (ae_of_all _ fun ω =>
      (Real.norm_eq_abs _).trans_le (hb s ω))
    unfold stripCos
    fun_prop
  have hc (ω) : Continuous (fun s => b.stripCos q z s ω) := by
    have := b.cont ω
    unfold stripCos
    fun_prop
  have hd (s) (hs : s ≤ t) (ω) : |b.stripCos q z s ω| ≤ Real.exp (q^2/2*(t:ℝ)) :=
    (hb s ω).trans <| Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr hs) (by positivity)
  have hmart (s u : ℝ≥0) (A : Set (Set.Iic s → ℝ)) (hA : MeasurableSet A) :
      (∫ ω in past b.B s ⁻¹' A, b.stripCos q z (s+u) ω ∂P) =
        ∫ ω in past b.B s ⁻¹' A, b.stripCos q z s ω ∂P := by
    let f (y : ℝ) := Real.exp (q^2/2*((s+u:ℝ≥0):ℝ))*Real.cos (q*(z+y))
    have hf : Continuous f := by unfold f; fun_prop
    have he := increment_integral_gaussian b.pre b.meas s u hA hf (hi (s+u))
    refine he.trans <| integral_congr_ae <| ae_of_all _ fun ω => ?_
    unfold f stripCos
    have hg : (∫ y, Real.cos (q*(z+b.B s ω+y)) ∂gaussianReal 0 u) =
        Real.exp (-((u:ℝ)*q^2/2))*Real.cos (q*(z+b.B s ω)) := by
      rw [← integral_map (φ := fun y => z+b.B s ω+y) (f := fun y : ℝ => Real.cos (q*y))
        (μ := gaussianReal 0 u) (by fun_prop) (by fun_prop),gaussianReal_map_const_add,zero_add]
      exact gaussian_cos_mul _ _ _
    simp only [← add_assoc z]
    rw [integral_const_mul,hg,← mul_assoc,← Real.exp_add,NNReal.coe_add,
      show q^2/2*((s:ℝ)+u) + -((u:ℝ)*q^2/2) = q^2/2*(s:ℝ) by ring]
  have hs : b.Sub (b.stripCos q z) := fun s u A hA => (hmart s u A hA).ge
  have hs' : b.Sub (fun s ω => -b.stripCos q z s ω) := by
    intro s u A hA
    rw [integral_neg,integral_neg,hmart s u A hA]
  obtain ⟨hi',hl⟩ := b.optional_horizon a m t hi hs hc hd
  have hu := (b.optional_horizon a m t (X := fun s ω => -b.stripCos q z s ω) (fun s => (hi s).neg) hs' (fun ω => (hc ω).neg)
    (fun s hs ω => by rw [abs_neg]; exact hd s hs ω)).2
  have hz (ω : Ω) : b.stripCos q z 0 ω = Real.cos (q*z) := by simp [stripCos,b.zero]
  simp only [hz,integral_neg,neg_le_neg_iff,integral_const,probReal_univ,one_smul] at hl hu
  exact ⟨hi',le_antisymm hu hl⟩

theorem strip_jordan {x r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : |x| ≤ r*Real.pi/2) : 1-r ≤ Real.cos x := by
  have hp := Real.pi_pos
  rw [← Real.cos_abs,← Real.sin_pi_div_two_sub]
  have h : 0 ≤ Real.pi/2-|x| := by
    linarith only [hx,mul_le_mul_of_nonneg_right hr' hp.le]
  refine le_trans ?_ (Real.mul_le_sin h (sub_le_self _ (abs_nonneg _)))
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [hx]

private theorem subcritical {y : ℝ} (hm : 0 < m) (hl : 0 ≤ y) (hu : y ≤ m) :
    1/100 ≤ Real.cos ((0.98*Real.pi/m)*(y-m/2)) := by
  refine le_trans (by norm_num : (1:ℝ)/100 ≤ 1-0.98) (strip_jordan (by norm_num) (by norm_num) ?_)
  rw [abs_mul,abs_of_pos (by positivity : 0 < 0.98*Real.pi/m)]
  calc
    _ ≤ (0.98*Real.pi/m)*(m/2) := mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)
    _ = _ := by field_simp

theorem strip_moment (ha : 0 < a) (ham : a < m) :
    Integrable (fun ω => Real.exp ((0.98*Real.pi/m)^2/2*(b.duration a m ω:ℝ))) P ∧
    (∫ ω, Real.exp ((0.98*Real.pi/m)^2/2*(b.duration a m ω:ℝ)) ∂P) ≤ 100 := by
  let q := 0.98*Real.pi/m
  let f := fun (t : ℝ≥0) ω => Real.exp (q^2/2*(b.stop a m t ω:ℝ))
  have hf (t) : Integrable (f t) P ∧ (∫ ω, f t ω ∂P) ≤ 100 := by
    obtain ⟨hi,he⟩ := b.strip_stop q (a-m/2) a m t
    have hb (ω) : f t ω ≤ 100*b.stripCos q (a-m/2) (b.stop a m t ω) ω := by
      have hl : 0 ≤ a + b.B (b.stop a m t ω) ω ∧ a + b.B (b.stop a m t ω) ω ≤ m :=
        hit_inside b.zero b.cont ha ham t ω
      have hc := subcritical (ha.trans ham) hl.1 hl.2
      rw [show a+b.B (b.stop a m t ω) ω-m/2 = a-m/2+b.B (b.stop a m t ω) ω by ring] at hc
      change f t ω ≤ 100*(f t ω*_ )
      change 1/100 ≤ Real.cos (q * _) at hc
      linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ f t ω from (Real.exp_pos _).le)]
    have h := b.stop_meas a m t
    have hm : Measurable (f t) := by unfold f; fun_prop
    have hfi := (hi.const_mul 100).mono_nonneg hm.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le) (ae_of_all _ hb)
    refine ⟨hfi,(integral_mono hfi (hi.const_mul 100) hb).trans ?_⟩
    rw [integral_const_mul,he]
    exact mul_le_of_le_one_right (by norm_num) (Real.cos_le_one _)
  refine strip_fatou (f := fun n => f n) (fun n => (hf _).1)
    (fun _ _ => (Real.exp_pos _).le) (fun n => (hf _).2) ?_
  filter_upwards [b.stop_eventually ha ham] with ω hω
  filter_upwards [hω] with n hn
  simp only [f,q,hn]

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. Lower mass at the relevant strip duration -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {a m : ℝ}

def later (a m : ℝ) (t : ℝ≥0) :=
  {ω | b.endpoint a m ω = 0 ∧ t ≤ b.duration a m ω}

theorem later_meas (a m : ℝ) (t : ℝ≥0) : MeasurableSet (b.later a m t) :=
  (measurableSet_eq_fun (b.endpoint_meas a m) measurable_const).inter
    ((b.duration_meas a m) (measurableSet_Ici (a:=t)))

private theorem cos_bound {z : ℝ} (hm : 1.89 ≤ m) (hz : z ≤ m) :
    Real.cos (Real.pi/m*(z-m/2)) ≤ 2*(m-z) := by
  have hm' : 0 < m := by linarith only [hm]
  rw [← Real.sin_pi_div_two_sub,show Real.pi/2-Real.pi/m*(z-m/2) =
    Real.pi/m*(m-z) by field_simp; ring]
  exact (Real.sin_le (mul_nonneg (by positivity) (sub_nonneg.mpr hz))).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hm').mpr
      (by linarith only [hm,Real.pi_lt_d2])) (sub_nonneg.mpr hz))

private theorem crit_bound (hm : 1.89 ≤ m) :
    (Real.pi/m)^2/2 ≤ 1.5 := by
  have hm' : 0 < m := by linarith only [hm]
  have ht : Real.pi/m ≤ 1.7 := (div_le_iff₀ hm').mpr
    (by linarith only [hm,Real.pi_lt_d2])
  linarith only [pow_le_pow_left₀ (by positivity) ht 2]

private theorem initial_cos (ha : 0.99 ≤ a) (ha' : a ≤ 1) (hm : 1.89 ≤ m) (hm' : m ≤ 2) :
    1/2 ≤ Real.cos (Real.pi/m*(a-m/2)) := by
  have hmp : 0 < m := by linarith only [hm]
  refine le_trans (by norm_num : (1:ℝ)/2 ≤ 1-1/2) (strip_jordan (by norm_num) (by norm_num) ?_)
  rw [abs_mul,abs_of_pos (by positivity : 0 < Real.pi/m)]
  calc
    _ ≤ (Real.pi/m)*(m/4) := mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)
    _ = _ := by field_simp; norm_num

theorem lower_late (ha : 0.99 ≤ a) (ha' : a ≤ 1) (hm : 1.89 ≤ m) (hm' : m ≤ 2)
    (t : ℝ≥0) :
    Real.exp (-(1.5*(t:ℝ)))/8 ≤ P.real (b.later a m t) := by
  let q := Real.pi/m
  let C := Real.exp (1.5*(t:ℝ))
  let A := b.later a m t
  have ha₀ : 0 < a := by linarith only [ha]
  have ham : a < m := by linarith only [ha',hm]
  have hm₀ := ha₀.trans ham
  have hc : 0 < C := Real.exp_pos _
  obtain ⟨hi,he⟩ := b.strip_stop q (a-m/2) a m t
  obtain ⟨hd,hz⟩ := b.exit_first ha₀ ham
  have hj := ((hd.sub (b.stop_B_integrable a m t)).add
    ((integrable_const m).indicator (b.later_meas a m t))).const_mul (C*2)
  have hh : ∀ᵐ ω ∂P, b.stripCos q (a-m/2) (b.stop a m t ω) ω ≤
      C*2*(b.B (b.duration a m ω) ω - b.B (b.stop a m t ω) ω +
      A.indicator (fun _ => m) ω) := by
    filter_upwards [b.stop_min_ae a hm₀,b.duration_boundary ha₀ ham] with ω hs hω
    let y := a + b.B (b.stop a m t ω) ω
    have hy : y ≤ m := (hit_inside b.zero b.cont ha₀ ham t ω).2
    have hd' : 0 < Real.exp (q^2/2*(b.stop a m t ω:ℝ)) := Real.exp_pos _
    rw [stripCos,show a-m/2+b.B (b.stop a m t ω) ω = y-m/2 by unfold y; ring]
    by_cases ht : t ≤ b.duration a m ω
    · have he' : b.B (b.duration a m ω) ω - b.B (b.stop a m t ω) ω +
          A.indicator (fun _ => m) ω = m-y := by
        rcases hω with h|h
        · rw [Set.indicator_of_mem (show ω ∈ A from ⟨h,ht⟩)]
          unfold y
          linarith only [h]
        · have hn : ω ∉ A := fun hw => hm₀.ne (hw.1.symm.trans h)
          rw [Set.indicator_of_notMem hn]
          unfold y
          linarith only [h]
      rw [he',mul_assoc C]
      have hex : Real.exp (q^2/2*(b.stop a m t ω:ℝ)) ≤ C :=
        Real.exp_le_exp.mpr (mul_le_mul (crit_bound hm)
          (NNReal.coe_le_coe.mpr (b.stop_le a m t ω)) NNReal.zero_le_coe (by norm_num))
      exact (mul_le_mul_of_nonneg_left (cos_bound hm hy) hd'.le).trans
        (mul_le_mul_of_nonneg_right hex (mul_nonneg (by norm_num) (sub_nonneg.mpr hy)))
    · have hn : ω ∉ A := fun hw => ht hw.2
      have hs' := (hs t).trans (min_eq_right (le_of_not_ge ht))
      unfold y q
      rw [Set.indicator_of_notMem hn,hs',sub_self,add_zero,mul_zero]
      rcases hω with h|h
      · rw [h,show Real.pi/m*(0-m/2) = -(Real.pi/2) by field_simp; ring,
          Real.cos_neg,Real.cos_pi_div_two,mul_zero]
      rw [h,show Real.pi/m*(m-m/2) = Real.pi/2 by field_simp; ring,Real.cos_pi_div_two,mul_zero]
  have hh' := (initial_cos ha ha' hm hm').trans (he.symm.trans_le (integral_mono_ae hi hj hh))
  rw [integral_const_mul,integral_add' (hd.sub (b.stop_B_integrable a m t))
    ((integrable_const m).indicator (b.later_meas a m t)),
    integral_indicator_const _ (b.later_meas a m t)] at hh'
  rw [integral_sub' hd (b.stop_B_integrable a m t),hz,b.stop_mean,smul_eq_mul] at hh'
  rw [Real.exp_neg,← one_div,div_div,div_le_iff₀ (show 0 < C * 8 by positivity)]
  linarith only [hh',mul_le_mul_of_nonneg_left hm'
    (mul_nonneg hc.le (show 0 ≤ P.real (b.later a m t) from measureReal_nonneg))]

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. A lower-exit window of mass comparable from below to exp(-1.5 t) -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {a m : ℝ}

def window (a m : ℝ) (t : ℝ≥0) :=
  {ω | b.endpoint a m ω = 0 ∧ t ≤ b.duration a m ω ∧ (b.duration a m ω : ℝ) ≤ 2*t}

theorem window_meas (a m : ℝ) (t : ℝ≥0) : MeasurableSet (b.window a m t) := by
  have hg := b.duration_meas a m
  have hm : Measurable (fun ω => (b.duration a m ω : ℝ)) := by fun_prop
  exact (measurableSet_eq_fun (b.endpoint_meas a m) measurable_const).inter
    ((hg (measurableSet_Ici (a:=t))).inter (measurableSet_le hm measurable_const))

private theorem tail_absorb {t : ℝ} (ht : 400 ≤ t) :
    100/Real.exp (2*t) ≤ Real.exp (-(1.5*t))/16 := by
  have h : 100 ≤ Real.exp (t/4) := by linarith only [ht,Real.add_one_le_exp (t/4)]
  have h₁ := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 100) h
  rw [← Real.exp_add] at h₁
  rw [Real.exp_neg,← one_div,div_div,div_le_div_iff₀ (by positivity) (by positivity),
    show 2*t = 1.5*t + (t/4+t/4) by ring,Real.exp_add (1.5*t)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (1.5*t)).le,Real.exp_pos (1.5*t)]

theorem duration_rate (hm : 0 < m) (hm' : m ≤ 2) :
    1.5^2/2 ≤ (0.98*Real.pi/m)^2/2 := by
  have h₁ : (1.5:ℝ) ≤ 0.98*Real.pi/m :=
    (le_div_iff₀ hm).mpr (by linarith only [hm', Real.pi_gt_d2])
  gcongr

theorem window_prob (ha : 0.99 ≤ a) (ha' : a ≤ 1) (hm : 1.89 ≤ m) (hm' : m ≤ 2)
    {t : ℝ≥0} (ht : 400 ≤ (t:ℝ)) :
    Real.exp (-(1.5*(t:ℝ)))/16 ≤ P.real (b.window a m t) := by
  have ha₀ : 0 < a := by linarith only [ha]
  have ham : a < m := by linarith only [ha',hm]
  have hm₀ := ha₀.trans ham
  let B := {ω | 2*(t:ℝ) ≤ (b.duration a m ω:ℝ)}
  let F (ω) := Real.exp ((0.98*Real.pi/m)^2/2*(b.duration a m ω:ℝ))
  obtain ⟨hi,hb⟩ := b.strip_moment ha₀ ham
  have hB : P.real B ≤ 100/Real.exp (2*(t:ℝ)) := by
    have hsub : B ⊆ {ω | Real.exp (2*(t:ℝ)) ≤ F ω} := by
      intro ω hω
      refine Real.exp_le_exp.mpr ?_
      exact le_trans (show 2*(t:ℝ) ≤ (b.duration a m ω:ℝ) from hω)
        (le_mul_of_one_le_left NNReal.zero_le_coe ((by norm_num : (1:ℝ) ≤ 1.5^2/2).trans
          (duration_rate hm₀ hm')))
    refine (measureReal_mono (μ:=P) hsub).trans ((le_div_iff₀' (Real.exp_pos _)).mpr ?_)
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
      hi _).trans hb
  have hsub : b.later a m t ⊆ b.window a m t ∪ B := by
    intro ω hω
    rcases le_total (b.duration a m ω:ℝ) (2*(t:ℝ)) with h|h
    · exact Or.inl ⟨hω.1,hω.2,h⟩
    exact Or.inr h
  linarith only [b.lower_late ha ha' hm hm' t,
    (measureReal_mono (μ:=P) hsub).trans (measureReal_union_le _ _),hB.trans (tail_absorb ht)]

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. Upper estimates for the initial Gaussian bump -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory
open scoped NNReal
variable {x ρ v t w L T : ℝ}

private theorem absorb_scale (hv : 0 < v) (hx : 0.85 ≤ |x|) :
    1/Real.sqrt v ≤ 10 * Real.exp (x^2/(20*v)) := by
  have h₁ := Real.add_one_le_exp (x^2/(20*v))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 10))
  have hs := Real.sqrt_pos.mpr hv
  rw [show 1/Real.sqrt v = Real.sqrt v/v by
    rw [div_eq_div_iff hs.ne' hv.ne',one_mul,← sq,Real.sq_sqrt hv.le]]
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.85) hx 2
  rw [sq_abs] at h₂
  have h₃ := sq_nonneg (20*Real.sqrt v-1)
  rw [sub_sq,mul_pow,Real.sq_sqrt hv.le] at h₃
  field_simp
  linarith only [h₂,h₃]

private theorem absorb_rate (hρ : 0 < ρ) (hx : 0.85 ≤ |x|) :
    1 ≤ 2500*ρ*Real.exp (|x|/Real.sqrt ρ/20) := by
  have hs := Real.sqrt_pos.mpr hρ
  have h₁ : 1 ≤ 50*Real.sqrt ρ * Real.exp (|x|/Real.sqrt ρ/40) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    field_simp
    linarith only [hx,hs]
  have h₂ := pow_le_pow_left₀ zero_le_one h₁ 2
  rw [one_pow,mul_pow,mul_pow,Real.sq_sqrt hρ.le,sq (Real.exp _),← Real.exp_add,
    show |x|/Real.sqrt ρ/40 + |x|/Real.sqrt ρ/40 = |x|/Real.sqrt ρ/20 by ring,
    show (50:ℝ)^2 = 2500 by norm_num] at h₂
  exact h₂

private theorem exp_rate (hρ : 0 < ρ) (hv : 0 < v) (ht : v ≤ 2*t*ρ) (x : ℝ) :
    |x|/Real.sqrt ρ ≤ 0.45*x^2/v + 1.125*t := by
  have hs := Real.sqrt_pos.mpr hρ
  rw [show |x|/Real.sqrt ρ = |x| *Real.sqrt ρ/ρ by
    rw [div_eq_div_iff hs.ne' hρ.ne',mul_assoc,← sq,Real.sq_sqrt hρ.le]]
  have h₁ := sq_nonneg (9*(|x| *Real.sqrt ρ)-10*v)
  rw [sub_sq,mul_pow,mul_pow,sq_abs,Real.sq_sqrt hρ.le] at h₁
  field_simp
  linarith only [h₁,mul_le_mul_of_nonneg_right ht hv.le,sq_nonneg v]

theorem bump_exp (hρ : 0 < ρ) (hv : 0 < v) (ht : v ≤ 2*t*ρ) (hx : 0.85 ≤ |x|)
    (hw : 0 ≤ w) :
    w/Real.sqrt v * Real.exp (-(x^2)/(2*v)) ≤
      25000*w*ρ*Real.exp (-(19/20)*|x|/Real.sqrt ρ)*Real.exp (1.125*t) := by
  have h := mul_le_mul (absorb_scale hv hx) (absorb_rate hρ hx) zero_le_one (by positivity)
  rw [mul_one] at h
  calc
    _ = w * (1/Real.sqrt v) * Real.exp (-(x^2)/(2*v)) := by ring
    _ ≤ w * (10*Real.exp (x^2/(20*v)) * (2500*ρ*Real.exp (|x|/Real.sqrt ρ/20))) *
          Real.exp (-(x^2)/(2*v)) := by gcongr
    _ = 25000*w*ρ*Real.exp (x^2/(20*v)+|x|/Real.sqrt ρ/20 + -(x^2)/(2*v)) := by
      rw [Real.exp_add,Real.exp_add]; ring
    _ ≤ _ := by
      rw [mul_assoc (25000*w*ρ),← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      convert (add_le_add_left (exp_rate hρ hv ht x) (-(19/20)*|x|/Real.sqrt ρ - 0.45*x^2/v))
        using 1 <;> ring

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. The initial upper estimate in (67) at one width -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {x m ρ v w L T : ℝ}

private theorem bump_small (hT : T = Real.log L) (hL : 100 ≤ L)
    (hw : 0 < w) (hwt : w ≤ 1/(50*Real.sqrt T)) (hx : 0.85 ≤ |x|)
    (hv : w^2 ≤ v) (hv' : v ≤ 2*w^2) :
    w/Real.sqrt v * Real.exp (-(x^2)/(2*v)) ≤ 1/L^100 := by
  have hLp : 1 < L := by linarith only [hL]
  have hT₀ : 0 < T := hT.symm ▸ Real.log_pos hLp
  have hv₀ := (sq_pos_of_pos hw).trans_le hv
  have hs : w/Real.sqrt v ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr hv₀)).mpr (Real.le_sqrt_of_sq_le hv)
  have h₁ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ w*(50*Real.sqrt T)) ((le_div_iff₀ (by positivity)).mp hwt) 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hT₀.le,one_pow] at h₁
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.85) hx 2
  rw [sq_abs] at h₂
  refine (mul_le_of_le_one_left (Real.exp_pos _).le hs).trans ?_
  rw [one_div,← Real.exp_log (pow_pos (zero_lt_one.trans hLp) 100),← Real.exp_neg,
    Real.log_pow,← hT,Real.exp_le_exp,div_le_iff₀ (by positivity)]
  norm_num
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hv' hT₀.le]

def bumpValue (w x ρ t : ℝ) :=
  w/Real.sqrt (w^2+t*ρ) * Real.exp (-(x^2)/(2*(w^2+t*ρ)))

private theorem bumpValue_int (x m : ℝ) (hw : 0 < w) (hρ : 0 ≤ ρ) :
    Integrable (fun ω => bumpValue w x ρ (b.duration 1 m ω)) P := by
  have := b.duration_meas 1 m
  refine Integrable.of_bound (by unfold bumpValue; fun_prop) 1 ?_
  · refine ae_of_all _ fun ω => ?_
    let v := w^2+(b.duration 1 m ω:ℝ)*ρ
    have hv : w^2 ≤ v := le_add_of_nonneg_right (by positivity)
    have hv₀ := (sq_pos_of_pos hw).trans_le hv
    unfold bumpValue
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans ?_
    exact (div_le_one (Real.sqrt_pos.mpr hv₀)).mpr (Real.le_sqrt_of_sq_le hv)

theorem bump_far (hT : T = Real.log L) (hL : 100 ≤ L)
    (hw : 0 < w) (hwt : w ≤ 1/(50*Real.sqrt T)) (hρ : 0 ≤ ρ)
    (hx : 0.85 ≤ |x|) (hm : 19/10 ≤ m) (hm' : m ≤ 2) :
    (∫ ω in {ω | b.endpoint 1 m ω = 0}, bumpValue w x ρ (b.duration 1 m ω) ∂P) ≤
      10^9*w*ρ*Real.exp (-(19/20)*|x|/Real.sqrt ρ) + 1/L^100 := by
  have hm₀ : 0 < m := by linarith only [hm]
  have hL₀ : 0 < L := by linarith only [hL]
  let c := 25000*w*ρ*Real.exp (-(19/20)*|x|/Real.sqrt ρ)
  have hc : 0 ≤ c := by unfold c; positivity
  obtain ⟨hi,he⟩ := b.strip_moment (by norm_num : (0:ℝ)<1) (by linarith only [hm] : 1 < m)
  have h₀ := (hi.const_mul c).add (integrable_const (1/L^100))
  refine le_trans ?_ (b := ∫ ω, c*Real.exp ((0.98*Real.pi/m)^2/2*(b.duration 1 m ω:ℝ)) +
    1/L^100 ∂P) ?_
  · refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s:={ω | b.endpoint 1 m ω = 0}))
      (ae_of_all _ fun _ => add_nonneg (mul_nonneg hc (Real.exp_pos _).le) (by positivity)) h₀)
    refine integral_mono (b.bumpValue_int x m hw hρ).integrableOn h₀.integrableOn fun ω => ?_
    let t := (b.duration 1 m ω:ℝ)
    have ht : 0 ≤ t := NNReal.coe_nonneg _
    have hv : w^2 ≤ w^2+t*ρ := le_add_of_nonneg_right (mul_nonneg ht hρ)
    simp only [Pi.add_apply]
    unfold bumpValue
    rcases le_or_gt (t*ρ) (w^2) with h|h
    · exact (bump_small hT hL hw hwt hx hv (by linarith only [h])).trans
        (le_add_of_nonneg_left (mul_nonneg hc (Real.exp_pos _).le))
    have hρ₀ : 0 < ρ := pos_of_mul_pos_right ((sq_nonneg w).trans_lt h) ht
    refine (bump_exp hρ₀ ((sq_pos_of_pos hw).trans_le hv)
      (by linarith only [h] : w^2+t*ρ ≤ 2*t*ρ) hx hw.le).trans ?_
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hc
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      ((by norm_num : (1.125:ℝ) ≤ 1.5^2/2).trans (duration_rate hm₀ hm')) ht)
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul]
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left he hc).trans ?_
  unfold c
  linarith only [show 0 ≤ w*ρ*Real.exp (-(19/20)*|x|/Real.sqrt ρ) by positivity]

theorem bump_near (hw : 0 < w) (hρ : 1/4 ≤ ρ) (x : ℝ) (hm : 19/10 ≤ m) :
    (∫ ω in {ω | b.endpoint 1 m ω = 0}, bumpValue w x ρ (b.duration 1 m ω) ∂P) ≤
      100*w := by
  obtain ⟨hi,hg⟩ := b.lower_inv_sqrt_sharp (by norm_num : (0:ℝ)<1)
    (by linarith only [hm] : 1 < m)
  have hρ₀ : 0 < ρ := by linarith only [hρ]
  refine le_trans ?_ (b := ∫ ω in {ω | b.endpoint 1 m ω = 0},
    2*w*(Real.sqrt (b.duration 1 m ω))⁻¹ ∂P) ?_
  · refine integral_mono_ae (b.bumpValue_int x m hw hρ₀.le).integrableOn
      (hi.const_mul _) ((ae_restrict_mem (b.lower_meas 1 m)).mono fun ω hω => ?_)
    let t := (b.duration 1 m ω:ℝ)
    have ht : 0 < t := NNReal.coe_pos.mpr (pos_of_ne_zero
      (b.duration_ne_zero_of_lower (by norm_num : (0:ℝ)<1) hω))
    have hs : Real.sqrt t ≤ 2*Real.sqrt (w^2+t*ρ) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt ht.le,mul_pow,Real.sq_sqrt (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hρ ht.le,sq_nonneg w]
    unfold bumpValue
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans ?_
    change w/Real.sqrt (w^2+t*ρ) ≤ 2*w*(Real.sqrt t)⁻¹
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hs hw.le]
  unfold endpoint
  rw [integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left hg hw.le,hw]

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11 (71). Narrow and broad widths in the Gaussian comparison -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset Real
open scoped Classical


structure Grid where
  w : ℝ
  k : ℕ
  m : ℕ
  pos : 0 < w

namespace Grid
variable (p : Grid)

def narrow (i : ℕ) := p.w/2^i
def broad (i : ℕ) := 2^i*p.w
def value (F : ℝ → ℝ) :=
  (∑ i ∈ range (p.k+1), (i+1:ℝ) * F (p.narrow i)) +
  (∑ i ∈ range (p.m+1), (1/(4:ℝ)^i) * F (p.broad i))

def short (x : ℝ) := p.value fun u => if u < x then u else 0
def long (x : ℝ) := p.value fun u => if x ≤ u then 1 else 0

theorem narrow_pos (i : ℕ) : 0 < p.narrow i := div_pos p.pos (by positivity)
theorem broad_pos (i : ℕ) : 0 < p.broad i := mul_pos (by positivity) p.pos

theorem narrow_anti : Antitone p.narrow :=
  fun _ _ h => div_le_div_of_nonneg_left p.pos.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

theorem broad_mono : Monotone p.broad :=
  fun _ _ h => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) p.pos.le

theorem mono {F G : ℝ → ℝ}
    (h : ∀ u, p.narrow p.k ≤ u → u ≤ p.broad p.m → F u ≤ G u) :
    p.value F ≤ p.value G := by
  have he : p.narrow 0 = p.broad 0 := by simp [narrow,broad]
  exact add_le_add
    (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h _
      (p.narrow_anti (Nat.le_of_lt_succ (mem_range.mp hi)))
      ((p.narrow_anti (Nat.zero_le i)).trans (he.trans_le
        (p.broad_mono (Nat.zero_le p.m))))) (by positivity))
    (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h _
      ((p.narrow_anti (Nat.zero_le p.k)).trans (he.trans_le
        (p.broad_mono (Nat.zero_le i))))
      (p.broad_mono (Nat.le_of_lt_succ (mem_range.mp hi)))) (by positivity))

theorem value_zero : p.value (fun _ => 0) = 0 := by simp [value]

theorem nonneg {F : ℝ → ℝ} (h : ∀ u, 0 < u → 0 ≤ F u) :
    0 ≤ p.value F :=
  p.value_zero.symm.trans_le (p.mono fun u hu _ => h u ((p.narrow_pos _).trans_le hu))

theorem value_sub (F G : ℝ → ℝ) :
    p.value (fun u => F u - G u) = p.value F - p.value G := by
  simp only [value,mul_sub,sum_sub_distrib]
  ring

theorem value_mul (F : ℝ → ℝ) (c : ℝ) :
    p.value (fun u => c * F u) = c * p.value F := by
  simp only [value,mul_add,mul_sum,mul_left_comm c]

theorem short_nn (x : ℝ) : 0 ≤ p.short x :=
  p.nonneg fun _ hu => by split <;> positivity
theorem long_nn (x : ℝ) : 0 ≤ p.long x :=
  p.nonneg fun _ _ => by split <;> positivity

theorem short_zero {x : ℝ} (h : x ≤ p.narrow p.k) : p.short x = 0 := by
  refine le_antisymm ?_ (p.short_nn _)
  rw [← p.value_zero]
  refine p.mono fun u hu _ => ?_
  rw [ite_eq_right (not_lt.mpr (h.trans hu))]

private theorem telescope (f : ℕ → ℝ) (i k : ℕ) (h : i ≤ k+1) :
    (∑ j ∈ Ico i (k+1), (f j - f (j+1))) = f i - f (k+1) := by
  rw [sum_Ico_eq_sub _ h,sum_range_sub',sum_range_sub']
  ring

theorem narrow_sum (i : ℕ) (h : i ≤ p.k+1) :
    (∑ j ∈ Ico i (p.k+1), (j+1:ℝ)*p.narrow j) ≤ (2*i+4:ℝ)*p.narrow i := by
  let f := fun j : ℕ => (2*j+4:ℝ)*p.narrow j
  have he (j : ℕ) : (j+1:ℝ)*p.narrow j = f j - f (j+1) := by
    unfold f narrow
    rw [Nat.cast_succ,pow_succ]
    field_simp
    ring
  simp_rw [he]
  rw [telescope _ _ _ h]
  exact sub_le_self _ (mul_nonneg (by positivity) (p.narrow_pos _).le)

theorem broad_sum :
    (∑ i ∈ range (p.m+1), (1/(4:ℝ)^i)*p.broad i) ≤ 2*p.w := by
  let f := fun j : ℕ => 2*p.narrow j
  have he (j : ℕ) : (1/(4:ℝ)^j)*p.broad j = f j - f (j+1) := by
    unfold f narrow broad
    rw [pow_succ,show (4:ℝ)^j = (2^j)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
    field_simp
    ring
  simp_rw [he]
  rw [sum_range_sub',show f 0 = 2*p.w by simp [f,narrow]]
  exact sub_le_self _ (mul_nonneg (by positivity) (p.narrow_pos _).le)

theorem first : p.value (fun u => u) ≤ 6*p.w := by
  have h := p.narrow_sum 0 (Nat.zero_le _)
  simp only [Nat.cast_zero,mul_zero,zero_add,Finset.range_eq_Ico] at h
  rw [show p.narrow 0 = p.w by simp [narrow]] at h
  rw [← Finset.range_eq_Ico] at h
  unfold value
  linarith only [h,p.broad_sum]

theorem short_le (x : ℝ) : p.short x ≤ 6*p.w :=
  (p.mono (F:=fun u => if u < x then u else 0) (G:=fun u => u)
    (fun u hu _ => by split; exact le_rfl; exact (p.narrow_pos _).le.trans hu)).trans p.first

end Grid
end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11 (71). The derivative sum is controlled by the square root of the lower data -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset Real
open scoped Classical

namespace Grid
variable (p : Grid) {x : ℝ}

theorem triangle (j : ℕ) :
    (∑ i ∈ range j, (i+1:ℝ)) = j*(j+1:ℝ)/2 := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

theorem narrow_long {j : ℕ} (hj : j ≤ p.k+1)
    (h : ∀ i < j, x ≤ p.narrow i) :
    j*(j+1:ℝ)/2 ≤ p.long x := by
  rw [← triangle]
  dsimp only [long,value]
  have ht (i : ℕ) : 0 ≤ (i+1:ℝ)*(if x ≤ p.narrow i then (1:ℝ) else 0) := by
    split <;> positivity
  apply le_add_of_le_of_nonneg _ (sum_nonneg fun i _ => by split <;> positivity)
  have hh := sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i _ _ => ht i)
  refine le_trans (le_of_eq ?_) hh
  exact sum_congr rfl fun i hi => by rw [ite_eq_left (h _ (mem_range.mp hi)),mul_one]

theorem narrow_short {j : ℕ} (hj : j ≤ p.k) (hx : x ≤ p.w) (hz : p.narrow j < x)
    (h : ∀ i < j, x ≤ p.narrow i) : p.short x ≤ (2*j+4:ℝ)*x := by
  have hzero : (∑ i ∈ range (p.m+1), 1/(4:ℝ)^i * (if p.broad i < x then p.broad i else 0)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have h₀ : p.w ≤ p.broad i := by
      simpa only [show p.broad 0 = p.w by simp [broad]] using p.broad_mono (Nat.zero_le i)
    rw [ite_eq_right (not_lt.mpr (hx.trans h₀)),mul_zero]
  have hlow : (∑ i ∈ range j, (i+1:ℝ)*(if p.narrow i < x then p.narrow i else 0)) = 0 :=
    sum_eq_zero fun i hi => by rw [ite_eq_right (not_lt.mpr (h _ (mem_range.mp hi))),mul_zero]
  have hh := Nat.le_succ_of_le hj
  have hh' := sum_Ico_eq_sub (fun i => (i+1:ℝ)*(if p.narrow i < x then p.narrow i else 0)) hh
  rw [hlow,sub_zero] at hh'
  dsimp only [short,value]
  rw [hzero,add_zero,← hh']
  refine le_trans (le_of_eq ?_) ((p.narrow_sum j hh).trans (mul_le_mul_of_nonneg_left hz.le (by positivity)))
  exact sum_congr rfl fun i hi => by
    rw [ite_eq_left ((p.narrow_anti (mem_Ico.mp hi).1).trans_lt hz)]

theorem split_small (hx : x ≤ p.w) (he : p.narrow p.k < x) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ p.k ∧ p.short x ≤ (2*j+4:ℝ)*x ∧ j*(j+1:ℝ)/2 ≤ p.long x := by
  have hh : ∃ j : ℕ, p.narrow j < x := ⟨p.k,he⟩
  let j := Nat.find hh
  have hj : j ≤ p.k := Nat.find_min' hh he
  have hf : p.narrow j < x := Nat.find_spec hh
  have hl (i) (hi : i < j) : x ≤ p.narrow i := le_of_not_gt (Nat.find_min hh hi)
  have hn : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun h =>
    (lt_irrefl p.w) (by rw [h,show p.narrow 0 = p.w by simp [narrow]] at hf; exact hf.trans_le hx)
  exact ⟨j,hn,hj,p.narrow_short hj hx hf hl,p.narrow_long (Nat.le_succ_of_le hj) hl⟩

theorem broad_long {j : ℕ} (hj : j ≤ p.m) (h : x ≤ p.broad j) :
    1/(4:ℝ)^j ≤ p.long x := by
  dsimp only [long,value]
  apply le_add_of_nonneg_of_le (sum_nonneg fun i _ => by split <;> positivity)
  refine le_trans (le_of_eq ?_) (single_le_sum (fun i _ => by split <;> positivity)
    (mem_range.mpr (Nat.lt_succ_of_le hj)))
  rw [ite_eq_left h,mul_one]

theorem split_large (hw : p.w < x) (he : x ≤ p.broad p.m) :
    ∃ j : ℕ, p.broad j ≤ 2*x ∧ 1/(4:ℝ)^j ≤ p.long x := by
  have hh : ∃ j : ℕ, x ≤ p.broad j := ⟨p.m,he⟩
  let j := Nat.find hh
  have hj : j ≤ p.m := Nat.find_min' hh he
  have hf : x ≤ p.broad j := Nat.find_spec hh
  refine ⟨j,?_,p.broad_long hj hf⟩
  have hn : j ≠ 0 := fun h =>
    (not_le.mpr hw) (by rw [h,show p.broad 0 = p.w by simp [broad]] at hf; exact hf)
  have h₁ : p.broad (j-1) < x := lt_of_not_ge (Nat.find_min hh (by change j-1 < j; omega))
  have h₂ : p.broad j = 2*p.broad (j-1) := by
    unfold broad
    rw [← mul_assoc,←pow_succ',Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
  rw [h₂]
  exact mul_le_mul_of_nonneg_left h₁.le (by norm_num)

end Grid
end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11 (71). Two bounds on the truncated first moment of the widths -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset Real
open scoped Classical

namespace Grid
variable (p : Grid) {x T : ℝ}

theorem first_short (hx : 0 ≤ x) (hT : 1 ≤ T) (hk : (p.k:ℝ) ≤ 8*T) :
    p.short x ≤ 20*T*x := by
  by_cases h : p.narrow p.k < x
  · rcases le_or_gt x p.w with hw|hw
    · obtain ⟨j,_,hj,hh,_⟩ := p.split_small hw h
      have hv : (j:ℝ) ≤ p.k := Nat.cast_le.mpr hj
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hv,hk,hT]) hx)
    exact (p.short_le x).trans (by linarith only [hw,mul_le_mul_of_nonneg_right hT hx,hx])
  rw [p.short_zero (not_lt.mp h)]
  positivity

theorem short_square (hx : 0 ≤ x) (he : x ≤ p.broad p.m) :
    (p.short x)^2 ≤ 144*p.long x*x^2 := by
  by_cases h : p.narrow p.k < x
  · rcases le_or_gt x p.w with hw|hw
    · obtain ⟨j,hj,_,hh,hb⟩ := p.split_small hw h
      have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
      have h₂ : (2*(j:ℝ)+4)^2 ≤ 144*p.long x := by
        linarith only [hb,h₁,sq_nonneg (j:ℝ)]
      refine (pow_le_pow_left₀ (p.short_nn x) hh 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    obtain ⟨j,hj,hb⟩ := p.split_large hw he
    have h₁ := pow_le_pow_left₀ (p.broad_pos _).le hj 2
    rw [broad,mul_pow,←pow_mul,mul_comm j, pow_mul,show (2:ℝ)^2 = 4 by norm_num] at h₁
    refine (pow_le_pow_left₀ (p.short_nn x) (p.short_le x) 2).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 144))
        (sq_nonneg _)))
    field_simp
    linarith only [h₁]
  rw [p.short_zero (not_lt.mp h),zero_pow (by decide : (2:ℕ) ≠ 0)]
  have := p.long_nn x
  positivity

end Grid
end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11 (71). Summing the one-width comparisons of a jump -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset Real
open scoped Classical

namespace Grid
variable (p : Grid) {x T y R δ d : ℝ} {U V : ℝ → ℝ}

theorem steps_sum (h : Steps x y R δ U V) {c : ℝ}
    (hb : ∀ u, 0 < u → V u - U u ≤ c * u) :
    p.value V - p.value U ≤ c * p.short |x| := by
  rw [short,← value_mul,← value_sub]
  refine p.mono fun u hu _ => ?_
  have he := (p.narrow_pos _).trans_le hu
  split
  · exact hb _ he
  next hx => rw [mul_zero]; exact h.down he (le_of_not_gt hx)

theorem sum_lower (h : Steps x y R δ U V) (hx : y*√R ≤ |x|) :
    p.long |x| ≤ 100*p.value U := by
  rw [← value_mul]
  refine p.mono fun u hu _ => ?_
  have he := (p.narrow_pos _).trans_le hu
  split
  next hz => linarith only [h.lower he hz (hx.trans hz)]
  exact mul_nonneg (by norm_num) (h.bounds he).1

theorem extinct (h : Steps x y R δ U V) (hx : |x| ≤ p.narrow p.k) :
    p.value V - p.value U ≤ 0 := by
  rw [← value_sub,← p.value_zero]
  exact p.mono fun _ hu _ => h.down ((p.narrow_pos _).trans_le hu) (hx.trans hu)

def G (x y R δ d : ℝ) := log (1+y^2*δ/(x^2+y^2*R+d))

theorem G_nn (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hd : 0 ≤ d) (x y : ℝ) :
    0 ≤ G x y R δ d :=
  log_nonneg (le_add_of_nonneg_right (by positivity))

theorem G_le (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hd : 0 < d) (x y : ℝ) :
    y^2*δ ≤ G x y R δ d * (x^2+y^2*R+d+y^2*δ) := by
  let D := x^2+y^2*R+d
  let H := y^2*δ
  have hD : 0 < D := by unfold D; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have h₁ := one_sub_inv_le_log_of_pos (show 0 < 1+H/D by positivity)
  change H ≤ log (1+H/D)*(D+H)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₁ (by positivity))
  rw [one_add_div hD.ne']
  field_simp
  <;> ring

theorem G_small {M : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hd : 0 < d)
    (hm : x^2+y^2*R+d ≤ 3*M) (hh : y^2*δ ≤ M) :
    y^2*δ ≤ 4*G x y R δ d*M := by
  have hG := G_nn hR hδ hd.le x y
  linarith only [G_le hR hδ hd x y,mul_le_mul_of_nonneg_left hm hG,
    mul_le_mul_of_nonneg_left hh hG]

end Grid
end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11 (71). Large jumps, large rates and the outer region -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset Real
open scoped Classical

namespace Grid
variable (p : Grid) {x T y R δ d : ℝ} {U V : ℝ → ℝ}

theorem updated (h : Steps x y R δ U V)
    (hy : 0 < y) (hr : 0 ≤ R) (hδ : 0 ≤ δ) (hd : 0 < d)
    (hT : 1 ≤ T) (hk : (p.k:ℝ) ≤ 8*T)
    (he : d ≤ x^2) (hR : y^2*R ≤ y^2*δ) (hx : x^2 ≤ y^2*δ) :
    p.value V - p.value U ≤ 160*T*G x y R δ d := by
  have hH : 0 < y^2*δ := lt_of_lt_of_le hd (he.trans hx)
  have hD : 0 < R+δ := by
    have hp : 0 < δ := pos_of_mul_pos_right hH (sq_nonneg _)
    positivity
  have hg := G_small hr hδ hd (by linarith only [he,hR,hx] :
    x^2+y^2*R+d ≤ 3*(y^2*δ)) le_rfl
  have hG : 1 ≤ 4*G x y R δ d := by
    rw [← mul_le_mul_iff_left₀ hH,one_mul]
    exact hg
  have hm : |x| ≤ y*√(R+δ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,sq_sqrt hD.le,mul_add]
    exact hx.trans (le_add_of_nonneg_left (by positivity))
  have ht := zero_lt_one.trans_le hT
  have hs := (p.first_short (abs_nonneg x) hT hk).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  refine (p.steps_sum h (c:=2/(y*√(R+δ))) (fun u hu =>
    ((sub_le_self _ (h.bounds hu).1).trans (h.updated hu hD)).trans_eq (by ring))).trans ?_
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2/(y*√(R+δ)))).trans ?_
  field_simp
  <;> linarith only [hG]

theorem rate (h : Steps x y R δ U V)
    (hy : 0 < y) (hr : 0 ≤ R) (hδ : 0 ≤ δ) (hd : 0 < d)
    (hT : 1 ≤ T) (hk : (p.k:ℝ) ≤ 8*T)
    (he : d ≤ x^2) (hR : y^2*δ ≤ y^2*R) (hx : x^2 ≤ y^2*R) :
    p.value V - p.value U ≤ 160*T*G x y R δ d := by
  have hp : 0 < R := pos_of_mul_pos_right (hd.trans_le (he.trans hx)) (sq_nonneg _)
  have hg := G_small hr hδ hd (by linarith only [he,hx] :
    x^2+y^2*R+d ≤ 3*(y^2*R)) hR
  have hm : |x| ≤ y*√R :=
    le_of_sq_le_sq (by rw [sq_abs,mul_pow,sq_sqrt hr]; exact hx) (by positivity)
  have ht := zero_lt_one.trans_le hT
  have hs := (p.first_short (abs_nonneg x) hT hk).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  refine (p.steps_sum h (c:=2*y^2*δ/(y*√R)^3) (fun u hu =>
    (h.rate hu hp).trans_eq (by ring))).trans ?_
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*y^2*δ/(y*√R)^3)).trans ?_
  have hd' : δ ≤ 4*G x y R δ d*R := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hy)
    linarith only [hg]
  field_simp
  rw [sq_sqrt hr]
  <;> linarith only [hd']

theorem far (h : Steps x y R δ U V)
    (hy : 0 < y) (hδ : 0 ≤ δ)
    (hw : 288*p.w ≤ (p.broad p.m)^3) (hx : p.broad p.m ≤ |x|) :
    p.value V - p.value U ≤ y*δ := by
  have hp := (p.broad_pos _).trans_le hx
  refine (p.steps_sum h (c:=48*y*δ/|x|^3) (fun u hu =>
    (h.far hu hp).trans_eq (by ring))).trans ?_
  refine (mul_le_mul_of_nonneg_left (p.short_le |x|) (by positivity : 0 ≤ 48*y*δ/|x|^3)).trans ?_
  have h₁ := hw.trans (pow_le_pow_left₀ (p.broad_pos _).le hx 3)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hy.le hδ)]

end Grid
end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11 (71). Central jump estimate from the quadratic bound on the derivative -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset Real
open scoped Classical

namespace Grid
variable (p : Grid) {x T y R δ d : ℝ} {U V : ℝ → ℝ}

private theorem young {A B C T : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : B^2 ≤ 200000000*A*C) : B ≤ A/T + 100000000*T*C := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have he : A/T * (100000000*T*C) = 100000000*A*C := by field_simp
  linarith only [h,he,sq_nonneg (A/T),sq_nonneg (100000000*T*C)]

theorem central (h : Steps x y R δ U V)
    (hy : 0 < y) (hr : 0 ≤ R) (hδ : 0 ≤ δ) (hd : 0 < d)
    (hT : 0 < T) (hx : 0 < |x|) (he : d ≤ x^2)
    (hf : |x| ≤ p.broad p.m) (hR : y^2*R ≤ x^2) (hδ' : y^2*δ ≤ x^2) :
    p.value V - p.value U ≤ p.value U/T + 100000000*T*G x y R δ d := by
  have hx' : 0 < x^2 := sq_pos_of_ne_zero (abs_pos.mp hx)
  have h₁ : y*√R ≤ |x| := le_of_sq_le_sq (by rw [mul_pow,sq_abs,sq_sqrt hr]; exact hR) hx.le
  have hu : 0 ≤ p.value U := p.nonneg (fun _ hu => (h.bounds hu).1)
  have hs : p.short |x| ^ 2 ≤ 14400*p.value U*x^2 := by
    have ht := p.short_square hx.le hf
    rw [sq_abs] at ht
    linarith only [ht,mul_le_mul_of_nonneg_right (p.sum_lower h h₁) hx'.le]
  have hg := G_small hr hδ hd (by linarith only [hR,he] : x^2+y^2*R+d ≤ 3*x^2) hδ'
  have hG := G_nn hr hδ hd.le x y
  refine (p.steps_sum h (c:=48*y*√δ/x^2) (fun u hu' =>
    (h.center hu' hx).trans_eq (by ring))).trans (young hT hu hG ?_)
  rw [mul_pow,div_pow,mul_pow,mul_pow,sq_sqrt hδ,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have hm := mul_le_mul hg hs (sq_nonneg _) (by positivity)
  linarith only [hm,show 0 ≤ p.value U * G x y R δ d * (x^2)^2 by positivity]

end Grid
end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11 (71). The full lower-range jump inequality -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset Real
open scoped Classical

namespace Grid
variable (p : Grid) {x T y R δ d : ℝ} {U V : ℝ → ℝ}


def profile (T : ℝ) (F : ℝ → ℝ) := (1/T)*p.value F

theorem mix (ht : 0 < T) : Mix (p.profile T) := by
  refine .mul (by positivity) ?_
  unfold value
  refine .add (Mix.sum _ ?_) (Mix.sum _ ?_)
  · exact fun i _ => .mul (by positivity) (.one (p.narrow_pos i))
  exact fun i _ => .mul (by positivity) (.one (p.broad_pos i))

theorem combined (h : Steps x y R δ U V) (hy : 0 < y)
    (hr : 0 ≤ R) (hδ : 0 ≤ δ) (hd : 0 < d) (he : d ≤ (p.narrow p.k)^2)
    (hT : 1 ≤ T) (hk : (p.k:ℝ) ≤ 8*T)
    (hw : 288*p.w ≤ (p.broad p.m)^3) :
    p.value V - p.value U ≤ p.value U/T + 100000000*T*G x y R δ d + y*δ := by
  have ht := zero_lt_one.trans_le hT
  have hu : 0 ≤ p.value U := p.nonneg (fun _ hu => (h.bounds hu).1)
  have hG := G_nn hr hδ hd.le x y
  have hG' : 0 ≤ T*G x y R δ d := by positivity
  have hu' : 0 ≤ p.value U/T := by positivity
  have hd' : 0 ≤ y*δ := by positivity
  rcases le_or_gt |x| (p.narrow p.k) with hz|hz
  · exact (p.extinct h hz).trans (by positivity)
  have hf := he.trans (pow_le_pow_left₀ (p.narrow_pos _).le hz.le 2)
  rw [sq_abs] at hf
  rcases le_total (p.broad p.m) |x| with hz'|hz'
  · exact (p.far h hy hδ hw hz').trans (le_add_of_nonneg_left (by positivity))
  rcases le_total (y^2*R) (x^2) with hR|hR
  · rcases le_total (y^2*δ) (x^2) with hx|hx
    · exact (p.central h hy hr hδ hd ht ((p.narrow_pos _).trans hz) hf hz' hR hx).trans
        (le_add_of_nonneg_right hd')
    linarith only [p.updated h hy hr hδ hd hT hk hf (hR.trans hx) hx,hG',hu',hd']
  rcases le_total (y^2*δ) (y^2*R) with hx|hx
  · linarith only [p.rate h hy hr hδ hd hT hk hf hx hR,hG',hu',hd']
  linarith only [p.updated h hy hr hδ hd hT hk hf hx (hR.trans hx),hG',hu',hd']

theorem control (hd : 0 < d) (he : d ≤ (p.narrow p.k)^2)
    (hT : 1 ≤ T) (hk : (p.k:ℝ) ≤ 8*T)
    (hw : 288*p.w ≤ (p.broad p.m)^3) : Control (p.profile T) T d 100000000 1 := by
  intro x y R δ U V hy _ hr hδ h
  have ht := zero_lt_one.trans_le hT
  have hc := p.combined h hy hr hδ hd he hT hk hw
  unfold profile
  unfold G at hc
  rw [one_mul]
  have h₀ : y*δ ≤ T*(y*δ) := le_mul_of_one_le_left (by positivity) hT
  apply le_of_mul_le_mul_left _ ht
  field_simp at hc ⊢
  linarith only [hc,mul_le_mul_of_nonneg_left h₀ ht.le]

end Grid
end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11 (71). Domination of the capped square logarithm by the Gaussian grid -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset Real
open scoped Classical

namespace Grid
variable (p : Grid) {x T y R δ d : ℝ} {U V : ℝ → ℝ}

theorem datum_low {u : ℝ} (hu : 0 < u) (hx : |x| ≤ u) :
    1/4 ≤ datum u x := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hh
  have hl := Real.exp_le_exp.mpr (show x^2/(2*u^2) ≤ 1 by
    rw [div_le_iff₀ (by positivity)]; linarith only [hh,sq_nonneg u])
  have he := hl.trans (Real.exp_one_lt_d9.le)
  rw [datum,neg_div,Real.exp_neg,one_div]
  exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr (by linarith only [he])

theorem long_datum (x : ℝ) : p.long |x| ≤ 4*p.value (fun u => datum u x) := by
  rw [← value_mul]
  refine p.mono fun u hu _ => ?_
  have hh := (p.narrow_pos _).trans_le hu
  split
  next hx => linarith only [datum_low hh hx]
  exact mul_nonneg (by norm_num) (datum_bounds u x).1.le

theorem index_log {u B : ℝ} (hu : 0 < u) (hw : u ≤ p.w) (hb : |x| ≤ 2*B)
    (j : ℕ) (hj : p.narrow j < |x|) : log (u/B) ≤ (j:ℝ)+1 := by
  have hx := (p.narrow_pos j).trans hj
  have hp : 0 < B := by linarith only [hx,hb]
  have he : u/B ≤ 2^(j+1) := by
    rw [div_le_iff₀ hp,pow_succ]
    rw [narrow,div_lt_iff₀ (by positivity)] at hj
    linarith only [hw,hj,mul_le_mul_of_nonneg_left hb (show 0 ≤ (2:ℝ)^j by positivity)]
  refine (log_le_log (by positivity) he).trans ?_
  rw [Real.log_pow,Nat.cast_succ]
  exact mul_le_of_le_one_right (by positivity)
    ((log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by norm_num))

theorem boundary {u B : ℝ} (hu : 0 < u) (hw : 2*u ≤ p.w)
    (ht : 1 ≤ T) (hk : 2*T ≤ (p.k:ℝ)) (hB : 0 < B)
    (hb : p.narrow p.k < |x| → |x| ≤ 2*B) :
    psi T (log (u/B)) ≤ 16*p.value (fun z => datum z x) := by
  have hh := p.long_datum x
  rcases le_or_gt |x| (p.narrow p.k) with he|he
  · have hc := p.narrow_long (x:=|x|) (le_refl (p.k+1))
      (fun i hi => he.trans (p.narrow_anti (Nat.le_of_lt_succ hi)))
    rw [Nat.cast_add,Nat.cast_one] at hc
    have hq := pow_le_pow_left₀ (by linarith only [ht]) hk 2
    exact (min_le_right _ _).trans (by linarith only [hc,hh,hq,sq_nonneg T,show 0 ≤ (p.k:ℝ) by positivity])
  rcases le_or_gt |x| p.w with hz|hz
  · have hf : ∃ j, p.narrow j < |x| := ⟨p.k,he⟩
    let j := Nat.find hf
    have hj : j ≤ p.k := Nat.find_min' hf he
    have hl : p.narrow j < |x| := Nat.find_spec hf
    have hn : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun h =>
      (not_le.mpr hl) (by rw [h]; simpa only [narrow,pow_zero,div_one] using hz)
    have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hn
    have he' := p.narrow_long (x:=|x|) (Nat.le_succ_of_le hj)
      (fun i hi => le_of_not_gt (Nat.find_min hf hi))
    have hr := p.index_log hu (by linarith only [hu,hw]) (hb he) j hl
    have hmax : max (log (u/B)) 0 ≤ (j:ℝ)+1 := max_le hr (by positivity)
    refine (min_le_left _ _).trans ((pow_le_pow_left₀ (le_max_right _ _) hmax 2).trans ?_)
    linarith only [he',hh,sq_nonneg (j-1:ℝ),h₁]
  have hx : u/B ≤ 1 := (div_le_one hB).mpr (by linarith only [hw,hz,hb he])
  have hl := Real.log_nonpos (div_nonneg hu.le hB.le) hx
  refine (min_le_left _ _).trans ?_
  rw [max_eq_right hl,zero_pow (by decide : (2:ℕ) ≠ 0)]
  linarith only [hh,p.long_nn |x|]

end Grid
end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11 (71). The cutoffs at the two ends of the Gaussian grid -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset Real
open scoped Classical

namespace Grid
variable (p : Grid) {x T y R δ d : ℝ} {U V : ℝ → ℝ}

variable {L u : ℝ}

def Calibrated (p : Grid) (T L u : ℝ) : Prop :=
  2*u ≤ p.w ∧ p.w ≤ 2*u + 1/L^16 ∧ 2*T ≤ (p.k:ℝ) ∧ (p.k:ℝ) ≤ 8*T ∧
  2/L^20 ≤ p.narrow p.k ∧ p.broad p.m ≤ 2/T^2 ∧
  288*p.w ≤ (p.broad p.m)^3

private theorem index_exists (hT : 1 ≤ T) (hL : 100 ≤ L) (ht : T = Real.log L) :
    ∃ k : ℕ, 2*T ≤ (k:ℝ) ∧ (k:ℝ) ≤ 8*T ∧ (2:ℝ)^k ≤ 2*L^3 := by
  have hl : 0 < L := by linarith
  have ht' := zero_lt_one.trans_le hT
  have h₂ : 1/2 ≤ log 2 := by linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have h₂' : 0 < log 2 := by linarith only [h₂]
  have h₂'' := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  let k := ⌈3*T/log 2⌉₊
  have h₁ : 3*T ≤ k*log 2 := (div_le_iff₀ h₂').mp (Nat.le_ceil _)
  have h₃ : (k:ℝ) < 3*T/log 2+1 := Nat.ceil_lt_add_one (by positivity)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ h₂'] at h₃
  refine ⟨k,?_,?_,?_⟩
  · linarith only [h₁,ht',mul_le_mul_of_nonneg_left h₂'' (show 0 ≤ (k:ℝ) by positivity)]
  · linarith only [h₃,h₂'',hT,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (k:ℝ) by positivity)]
  · rw [← log_le_log_iff (by positivity) (by positivity),Real.log_pow,
      Real.log_mul (by norm_num) (by positivity),Real.log_pow,← ht,Nat.cast_ofNat]
    linarith only [h₃]

theorem choose_grid (hT : 100 ≤ T) (hL : T ≤ L) (ht : T = Real.log L)
    (hu : 0 ≤ u) (hu' : u ≤ 1/T^20) :
    ∃ p : Grid, p.Calibrated T L u := by
  have ht₁ : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hl := ht₀.trans_le hL
  let w := max (2*u) (1/L^16)
  have hw : 0 < w := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have h₀ : 288*w ≤ 1/T^6 := by
    unfold w
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 288)]
    have h₁ : 576 ≤ T^14 :=
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)).trans
        (pow_le_pow_right₀ ht₁ (by decide))
    have h₂ : 288 ≤ T^10 :=
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)).trans
        (pow_le_pow_right₀ ht₁ (by decide))
    apply max_le
    · refine le_trans (b:=288*(2*(1/T^20))) (by gcongr) ?_
      field_simp
      linarith only [h₁]
    · refine le_trans (b:=288*(1/T^16)) (by gcongr) ?_
      field_simp
      exact h₂
  have h₁ : w ≤ 1/T^2 := by
    exact (show w ≤ 1/T^6 by linarith only [h₀,hw]).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ht₁ (by decide)))
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near ((one_le_div hw).mpr h₁)
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨k,hk,hk',hk''⟩ := index_exists ht₁ (hT.trans hL) ht
  let p : Grid := ⟨w,k,m+1,hw⟩
  refine ⟨p,le_max_left _ _,max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (by positivity)),hk,hk',?_,?_,?_⟩
  · change _ ≤ w/2^k
    refine le_trans ?_ (div_le_div₀ hw.le (le_max_right _ _) (by positivity) hk'')
    field_simp
    linarith only [hL,hT]
  · change 2^(m+1)*w ≤ _
    rw [pow_succ',mul_assoc]
    rw [show 2/T^2 = 2*(1/T^2) by ring]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hw).mp hm) (by norm_num)
  · change 288*w ≤ (2^(m+1)*w)^3
    refine h₀.trans ?_
    rw [show 1/T^6 = (1/T^2)^3 by ring]
    exact pow_le_pow_left₀ (by positivity) ((div_lt_iff₀ hw).mp hm').le 3

end Grid
end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11 (71). The initial value of the lower-range comparison -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset Real
open scoped Classical

namespace Grid
variable (p : Grid) {x T y R δ d : ℝ} {U V : ℝ → ℝ}

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {L u m ρ : ℝ}

private theorem base_estimate {z : ℝ}
    (hT : 100 ≤ T) (hL : T ≤ L) (ht : T = Real.log L) (hm : 19/10 ≤ m) (hm' : m ≤ 2)
    (hρ : 0 ≤ ρ) (hx : 0.99 ≤ x^2 + ρ) (hz : 2/L^20 ≤ z) (hz' : z ≤ 2/T^2) :
    b.bump 1 m z x ρ ≤ (10^9*ρ + 1/L^80)*z := by
  have hp : 0 < T := by linarith
  have hl := hp.trans_le hL
  have hz₀ : 0 < z := lt_of_lt_of_le (by positivity) hz
  have h₁ : z ≤ 1/(50*√T) := by
    refine hz'.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : √T ≤ T := Real.sqrt_le_iff.mpr ⟨hp.le,le_self_pow₀
      (by linarith only [hT]) (by norm_num)⟩
    linarith only [hh,mul_le_mul_of_nonneg_right hT hp.le]
  have h₂ : 1/L^100 ≤ 1/L^80*z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
    field_simp
    <;> norm_num
  rw [add_mul]
  rcases le_total (1/4:ℝ) ρ with h|h
  · refine (show b.bump 1 m z x ρ ≤ 100*z from b.bump_near hz₀ h x hm).trans ?_
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (by linarith only [h]) hz₀.le) (by positivity)
  have he : 0.85 ≤ |x| := le_of_sq_le_sq
    (by rw [sq_abs]; linarith only [hx,h]) (abs_nonneg _)
  have he' : exp (-(19/20)*|x|/√ρ) ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (abs_nonneg _)) (by positivity))
  refine le_trans (b.bump_far ht (hT.trans hL) hz₀ h₁ hρ he hm hm') (add_le_add ?_ h₂)
  exact (mul_le_of_le_one_right (by positivity) he').trans_eq (by ring)

theorem initial (hu₀ : 0 ≤ u) (hc : p.Calibrated T L u) (hT : 100 ≤ T) (hL : T ≤ L)
    (ht : T = Real.log L) (hm : 19/10 ≤ m) (hm' : m ≤ 2)
    (hρ : 0 ≤ ρ) (hx : 0.99 ≤ x^2 + ρ) :
    p.profile T (fun z => b.bump 1 m z x ρ) ≤ 10^11*(ρ*u/T + ρ/L^16 + 1/L^80) := by
  have hp : 1 ≤ T := by linarith only [hT]
  have hl : 0 < L := by linarith
  obtain ⟨hu,hw,_,_,hz,hz',_⟩ := hc
  have ht' := zero_lt_one.trans_le hp
  have hf : p.value (fun z => b.bump 1 m z x ρ) ≤
      (10^9*ρ + 1/L^80)*(6*p.w) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left p.first (by positivity))
    rw [← p.value_mul]
    exact p.mono fun z h₁ h₂ =>
      base_estimate b hT hL ht hm hm' hρ hx (hz.trans h₁) (h₂.trans hz')
  have hw' : p.w ≤ 1 := by
    have h₀ := p.broad_mono (Nat.zero_le p.m)
    rw [show p.broad 0 = p.w by simp [broad]] at h₀
    exact (h₀.trans hz').trans ((div_le_one (by positivity)).mpr (by
      linarith only [le_self_pow₀ hp (by norm_num : (2:ℕ) ≠ 0),hT]))
  have hw₁ := mul_le_mul_of_nonneg_left hw (show 0 ≤ ρ/T by positivity)
  have hw₂ := mul_le_mul_of_nonneg_right (show p.w/T ≤ 1 from (div_le_one ht').mpr (hw'.trans hp))
    (show 0 ≤ 1/L^80 by positivity)
  have hw₃ := mul_le_mul_of_nonneg_right
    (show ρ/T ≤ ρ from div_le_self hρ hp) (show 0 ≤ 1/L^16 by positivity)
  unfold profile
  refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 1/T)).trans ?_
  have h₁ : 0 ≤ ρ*u/T := by positivity
  have h₂ : 0 ≤ ρ/L^16 := by positivity
  have h₃ : 0 ≤ 1/L^80 := by positivity
  simp only [div_eq_mul_inv] at hw₁ hw₂ hw₃ h₁ h₂ h₃ ⊢
  linarith only [hw₁,hw₂,hw₃,h₁,h₂,h₃]

end Grid
end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11 (71). Pointwise lower-range estimates before summing the rows -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset Real MeasureTheory
open scoped Classical

namespace Penalty
variable {L T a f m u c d v F x ρ : ℝ} {small : Prop} [Decidable small]


theorem width_square (ht : 1 ≤ T) (hl : 0 < L) (ha : 1/L ≤ a)
    (hf : 0 < f) (hf' : f < T^50/L)
    (hw : u = v*√f/T^120) :
    u^2 ≤ a*v^2/T^190 := by
  have hp := zero_lt_one.trans_le ht
  have hfa : f ≤ T^50*a := hf'.le.trans (by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left ha (by positivity))
  rw [hw,div_pow,mul_pow,sq_sqrt hf.le]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfa (sq_nonneg _))
    (by positivity : 0 ≤ (T^120)^2)).trans_eq (by field_simp)

theorem small_charge (ht : 100 ≤ T) (hL : T ≤ L)
    (ha : 1/L ≤ a) (ha' : a ≤ 1) (hv : 0 < v)
    (hh : ¬small → v ≤ 2) (hw : u^2 ≤ a*v^2/T^190)
    (hd : d ≤ v^2/(L^40)^2) (hu : 1/T^20 < u ∨ (1/L^20)^2 < d) :
    4*T ≤ 4*(a/T)*(if small then v^2 else 0) := by
  have ht₁ : 1 ≤ T := by linarith only [ht]
  have hp := zero_lt_one.trans_le ht₁
  have hl := hp.trans_le hL
  have hl₁ := ht₁.trans hL
  have ha₀ := lt_of_lt_of_le (by positivity) ha
  have hA : T^2 ≤ a*v^2 := by
    rcases hu with hu|hd'
    · have he := (pow_le_pow_left₀ (by positivity) hu.le 2).trans hw
      have he' : T^150 ≤ a*v^2 := by
        field_simp at he
        exact he
      exact (pow_le_pow_right₀ ht₁ (by decide)).trans he'
    have he := hd'.le.trans hd
    have he' : L^40 ≤ v^2 := by
      field_simp at he
      exact he
    refine le_trans ?_ (mul_le_mul ha he' (by positivity) ha₀.le)
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hl]
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hL 2) hl.le) ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ hl₁ (by decide)
  have hs : small := by
    by_contra hn
    have hb := mul_le_mul ha' (pow_le_pow_left₀ hv.le (hh hn) 2) (sq_nonneg v) zero_le_one
    linarith only [hA,hb,pow_le_pow_left₀ (by norm_num) ht 2]
  rw [ite_eq_left hs]
  field_simp
  <;> linarith only [hA]

theorem charge (ht : 100 ≤ T) (ha : 0 < a) (hu : 0 ≤ u) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hF : 0 ≤ F) (hv : 0 < v) (hs : small → 1 ≤ 4*F)
    (hh : ¬small → v ≤ 2 ∧ ρ ≤ 4*F)
    (hw : u^2 ≤ a*v^2/T^190) (hw' : u ≤ v/T^120) :
    ρ*u/T ≤ (a/T)*(if small then v^2 else 0) + 8*F/T^60 := by
  have ht₁ : 1 ≤ T := by linarith only [ht]
  have hp := zero_lt_one.trans_le ht₁
  by_cases h : small
  · rw [ite_eq_left h]
    have he : u^2 ≤ (a*v^2)*(1/T^60) := hw.trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ ht₁ (show 60 ≤ 190 by decide))).trans_eq (by ring))
    have he' : u ≤ a*v^2 + 1/T^60 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [he,sq_nonneg (a*v^2),sq_nonneg (1/T^60),sq_nonneg u]
    have he'' : ρ*u ≤ a*v^2+1/T^60 := (mul_le_of_le_one_left hu hρ').trans he'
    refine (div_le_div_of_nonneg_right he'' hp.le).trans ?_
    rw [add_div,div_mul_eq_mul_div]
    exact add_le_add le_rfl ((div_le_self (by positivity) ht₁).trans
      (div_le_div_of_nonneg_right (by linarith only [hs h,hF]) (by positivity)))
  rw [ite_eq_right h,mul_zero,zero_add]
  have hh' := hh h
  refine (div_le_self (by positivity) ht₁).trans ?_
  refine (mul_le_mul hh'.2 (hw'.trans (div_le_div_of_nonneg_right hh'.1 (by positivity))) hu
    (by positivity)).trans ?_
  rw [← mul_div_assoc,show 4*F*2 = 8*F by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ ht₁ (by decide))

end Penalty
end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11 (71). Selecting the lower-range boundary comparison on one row -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset Real MeasureTheory
open scoped Classical

namespace Penalty
variable {L T a f m u c d v F x ρ : ℝ} {small : Prop} [Decidable small]


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (b : Driver P)

private theorem clip {p : Grid} (ht : 100 ≤ T) (hL : T ≤ L)
    (hu : 0 < u) (hc : p.Calibrated T L u) (hd : 0 < d) (X e : ℝ) :
    (1/T)*psi T (log (u/√((X+e)^2+d))) ≤
      16*datumMix (p.profile T) X + 4*L^41*e^2 := by
  have hp : 1 ≤ T := by linarith only [ht]
  have ht' := zero_lt_one.trans_le hp
  have hl := ht'.trans_le hL
  have hm : 0 ≤ datumMix (p.profile T) X :=
    (p.mix ht').nn fun w _ => (datum_bounds w X).1.le
  by_cases he : |e| ≤ 1/L^20
  · have hb : p.narrow p.k < |X| → |X| ≤ 2*√((X+e)^2+d) := by
      intro h
      have hx := hc.2.2.2.2.1.trans h.le
      have h₁ : |X+e| ≤ √((X+e)^2+d) :=
        Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right hd.le)
      have h₂ := abs_sub (X+e) e
      rw [add_sub_cancel_right] at h₂
      rw [show 2/L^20 = 2*(1/L^20) by ring] at hx
      linarith only [hx,h₁,h₂,he]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left
      (p.boundary hu hc.1 hp hc.2.2.1 (by positivity) hb) (by positivity : 0 ≤ 1/T)).trans_eq
      (by unfold datumMix Grid.profile; ring)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have he' := pow_le_pow_left₀ (by positivity) (le_of_not_ge he) 2
  rw [sq_abs] at he'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he' (by positivity))
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ 1/T)).trans ?_
  field_simp
  <;> linarith only [hL]

set_option maxHeartbeats 1000000 in
theorem profile (ht : 100 ≤ T) (hL : T ≤ L) (hlog : T = Real.log L)
    (hm : 19/10 ≤ m) (hm' : m ≤ 2)
    (ha : 1/L ≤ a) (ha' : a ≤ 1) (hf : 0 < f) (hf' : f < 1) (hlo : f < T^50/L)
    (hd : 0 < d) (hρ : 0 ≤ ρ) (hx : x^2 + d + ρ = 1)
    (hF : 0 ≤ F) (hv : 0 < v) (hs : small → 1 ≤ 4*F)
    (hh : ¬small → v ≤ 2 ∧ ρ ≤ 4*F) (hd' : d ≤ v^2/(L^40)^2)
    (hw : u = v*√f/T^120) :
    ∃ g, Mix g ∧ Control g T d 100000000 1 ∧
      g (fun z => b.bump 1 m z x ρ) ≤
        10^11*((a/T)*(if small then v^2 else 0) + 8*F/T^60 + ρ/L^16 + 1/L^80) ∧
      ∀ X e : ℝ, (1/T)*psi T (log (u/√((X+e)^2+d))) ≤
        16*datumMix g X + 4*L^41*e^2 + 4*(a/T)*(if small then v^2 else 0) := by
  have ht₁ : 1 ≤ T := by linarith only [ht]
  have hp := zero_lt_one.trans_le ht₁
  have hl := hp.trans_le hL
  have ha₀ := lt_of_lt_of_le (by positivity) ha
  have hsq := width_square ht₁ hl ha hf hlo hw
  have hu : 0 < u := by rw [hw]; positivity
  have hn : 0 ≤ (if small then v^2 else 0) := by split <;> positivity
  by_cases h : u ≤ 1/T^20 ∧ d ≤ (1/L^20)^2
  · obtain ⟨p,hc⟩ := Grid.choose_grid ht hL hlog hu.le h.1
    have he := h.2.trans (pow_le_pow_left₀ (by positivity)
      ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (by positivity)).trans
        hc.2.2.2.2.1) 2)
    refine ⟨p.profile T,p.mix hp,p.control hd he ht₁ hc.2.2.2.1 hc.2.2.2.2.2.2,?_,
      fun X e => (clip ht hL hu hc hd X e).trans (le_add_of_nonneg_right (by positivity))⟩
    have hb : 0.99 ≤ x^2+ρ := by
      have he' : 1/L^20 ≤ 1/100 := by
        exact one_div_le_one_div_of_le (by norm_num)
          ((ht.trans hL).trans (le_self_pow₀ (ht₁.trans hL) (by decide)))
      linarith only [hx,h.2,pow_le_pow_left₀ (by positivity) he' 2]
    have hw' : u ≤ v/T^120 := by
      rw [hw]; exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hv.le
        (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hf'.le⟩)) (by positivity)
    have hρ' : ρ ≤ 1 := by linarith only [hx,hd,sq_nonneg x]
    exact (p.initial b hu.le hc ht hL hlog hm hm' hρ hb).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (charge ht ha₀ hu.le hρ hρ' hF hv hs hh hsq hw') le_rfl) le_rfl) (by positivity))
  push Not at h
  have h' := small_charge ht hL ha ha' hv (fun hh' => (hh hh').1) hsq hd'
    (or_iff_not_imp_left.mpr (fun hn' => h (le_of_not_gt hn')))
  refine ⟨fun _ => 0,.zero,?_,by positivity,?_⟩
  · intro X y R δ U V hy _ hr hδ _
    have hlog' := Grid.G_nn hr hδ hd.le X y
    unfold Grid.G at hlog'
    positivity
  intro X e
  refine le_add_of_nonneg_of_le (by unfold datumMix; positivity) (le_trans ?_ h')
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ 1/T)).trans_eq ?_
  field_simp

end Penalty
end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11. Exact accounting for the additional rate through arbitrary jumps -/
noncomputable section
namespace Slicing.Paper.Motion.Run
open Finset Matrix MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {l h m y : ℝ} {j : Fin k} {u : (ℝ → ℝ) → ℝ}
  {c : Fin k → ℝ} {A C T : ℝ}
  (q : Run d U D F m y) (b : Driver P)

def accumulated (c : Fin k → ℝ) := ∫ ω, q.a.extra d c m ω ∂q.μ

theorem accumulated_advance (hc : ∀ i, 0 < c i) (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (hh : 0 ≤ h) (hhy : h < y) (hym : y < m) :
    (q.advance b hh hhy hym).accumulated c = q.accumulated c := by
  have hZ : Measurable q.a.Z := Measurable.of_eval (fun i => (q.trip.extra_int i hm hm').1)
  have hV := meas_combine (measurable_const (a := (0 : Rows n t))) q.mV
  have hp := b.across_weighted d.v c hc hh hhy hym q.my hV hZ q.boundary
    (by simp only [cov_zero_left];exact q.trip.extra_integrable (by linarith only [hm]) hm' hc)
  simp only [cov_zero_left] at hp
  exact hp.2

theorem accumulated_mark (hc : ∀ i, 0 < c i) (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (s : Selection d U F y) (hh : 1/d.L^3 ≤ y) (hu : y ≤ 1/2) :
    (q.mark s hh hu).accumulated c = q.accumulated c +
      ∫ ω, History.flux d (q.menu s) c m ω ∂q.μ := by
  change (∫ ω, (q.a.insert d U (q.menu s)).extra d c m ω ∂q.μ) = _
  rw [q.a.extra_insert d U (q.menu s) c (s.missed _ _ _ _)]
  exact integral_add (q.trip.extra_integrable (by linarith only [hm]) hm' hc)
    (History.flux_integrable d _ _ _)

theorem start_accumulated (c : Fin k → ℝ) :
    (start d U D F m).accumulated c = 0 := by
  have hz : cov (0 : Rows n 0) = 0 := by ext; simp [cov]
  simp [start,accumulated,History.start,History.extra,hz,weighted_split,quad]
  exact integral_zero _ _

end Slicing.Paper.Motion.Run
end
end

@[expose] public section

/-! # §11. Applying the profile comparison at an actual change of rate -/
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

theorem score_gain (hc : ∀ i, 0 < c i) {Q M : Cov n} (hq : Q.PosSemidef) (hr : M.PosSemidef)
    (j : Fin k) (X : Fin n → ℝ) (y : ℝ) :
    Real.log (1+y^2*(quad M (d.v j)/c j)/
      ((scaledScore d c j X)^2+y^2*(quad Q (d.v j)/c j)+d.ε^2/c j)) =
      d.gain X y Q M j := by
  rw [d.gain_log _ _ hq hr,scaledScore,div_pow,Real.sq_sqrt (hc j).le,
    ← mul_div_assoc,← mul_div_assoc,← add_div,← add_div,div_div_div_cancel_right₀ (hc j).ne']

theorem payout_mark (s : Selection d U F y) (hh : 1/d.L^3 ≤ y)
    (hy : y ≤ 1/2) (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (hc : ∀ i, 0 < c i) (hu : Mix u) (h₁ : 0 ≤ A) (h₂ : 0 ≤ C)
    (hv : Control u T (d.ε^2/c j) A C) (ω : q.α) :
    (q.mark s hh hy).payout b u c j ω ≤ (1+1/T)*q.payout b u c j ω +
      A*d.gain (q.a.X ω) y (cov U+cov (q.a.V ω)) ((q.menu s).J ω).rate j +
      C*y*(quad ((q.menu s).J ω).rate (d.v j)/c j) := by
  let J := (q.menu s).J ω
  let Q := cov U+cov (q.a.V ω)
  let V := combine U (q.a.V ω)
  let V' := combine U ((q.a.insert d U (q.menu s)).V ω)
  have hq : Q.PosSemidef := (factor_psd U).add (factor_psd _)
  have hr := J.rate_psd d.p_pos s.hh
  have hm₁ := div_nonneg (quad_nn hq (d.v j)) (hc j).le
  have hm₂ := div_nonneg (quad_nn hr (d.v j)) (hc j).le
  let X := scaledScore d c j (q.a.X ω)
  by_cases hhit : q.a.y ω = y
  · have he₁ : cov V = Q := cov_combine _ _
    have he₂ : cov V' = Q+J.rate := by
      simp only [V',History.insert,cov_combine,Menu.cov_factor,Q,J,add_assoc]
    have hs : quad (Q+J.rate) (d.v j)/c j = quad Q (d.v j)/c j + quad J.rate (d.v j)/c j := by
      simp only [quad,add_mulVec,dotProduct_add,add_div]
    have he := hv s.hh hy hm₁ hm₂ (b.bump_steps s.hh hy hm hm' hm₁ hm₂ X)
    rw [score_gain hc hq hr] at he
    change (if q.a.y ω = y then b.strip V' (scaledRow d c j) (datumMix u) 0 y m X else 0) ≤
      (1+1/T)*(if q.a.y ω = y then b.strip V (scaledRow d c j) (datumMix u) 0 y m X else 0) + _ + _
    rw [ite_eq_left hhit,ite_eq_left hhit,b.strip_mix _ _ hu s.hh,b.strip_mix _ _ hu s.hh]
    simp only [he₁,he₂,Trip.scaled_quad hc,hs]
    exact he
  · have hnn := add_nonneg (mul_nonneg h₁ (d.gain_nn (q.a.X ω) y hq hr j))
      (mul_nonneg (mul_nonneg h₂ s.hh.le) hm₂)
    change (if q.a.y ω = y then b.strip V' (scaledRow d c j) (datumMix u) 0 y m X else 0) ≤
      (1+1/T)*(if q.a.y ω = y then b.strip V (scaledRow d c j) (datumMix u) 0 y m X else 0) + _ + _
    rw [ite_eq_right hhit,ite_eq_right hhit,mul_zero,zero_add]
    exact hnn

theorem payout_sum (s : Selection d U F y) (hh : 1/d.L^3 ≤ y)
    (hy : y ≤ 1/2) (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (hc : ∀ i, 0 < c i) (I : Finset (Fin k)) {f : Fin k → (ℝ → ℝ) → ℝ}
    (hu : ∀ i ∈ I, Mix (f i)) (h₁ : 0 ≤ A) (h₂ : 0 ≤ C)
    (hv : ∀ i ∈ I, Control (f i) T (d.ε^2/c i) A C) (ω : q.α) :
    (∑ i ∈ I, (q.mark s hh hy).payout b (f i) c i ω) ≤
      (1+1/T)*(∑ i ∈ I, q.payout b (f i) c i ω) +
      A*q.a.gainAt d U (q.menu s) ω + C*History.flux d (q.menu s) c m ω := by
  let R := ((q.menu s).J ω).rate
  have hr := ((q.menu s).J ω).rate_psd d.p_pos s.hh
  have hq := (factor_psd U).add (factor_psd (q.a.V ω))
  have ht : y ≤ y*(m-y)+y/m := by
    have hp := s.hh
    linarith only [le_mul_of_one_le_right hp.le (by linarith only [hm,hy] : 1 ≤ m-y),
      show 0 ≤ y/m from div_nonneg hp.le (by linarith only [hm])]
  have hf (i) : 0 ≤ quad R (d.v i)/c i := div_nonneg (quad_nn hr _) (hc i).le
  have hg := sum_le_sum (s:=I) (fun i hi => q.payout_mark b s hh hy hm hm' hc (hu i hi)
    h₁ h₂ (hv i hi) ω)
  simp only [sum_add_distrib,← mul_sum] at hg
  refine hg.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ h₁)) ?_)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => d.gain_nn _ _ hq hr i)
  · rw [mul_assoc,History.flux]
    apply mul_le_mul_of_nonneg_left _ h₂
    exact mul_le_mul ht (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i))
      (sum_nonneg fun i _ => hf i) (s.hh.le.trans ht)

end Slicing.Paper.Motion.Run
end
end

@[expose] public section

/-! # §11. Iterating the comparison without changing the underlying run -/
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

variable {I : Finset (Fin k)} {f : Fin k → (ℝ → ℝ) → ℝ}

theorem expected_sum (s : Selection d U F y) (hh : 1/d.L^3 ≤ y)
    (hy : y ≤ 1/2) (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (hc : ∀ i, 0 < c i)
    (hu : ∀ i ∈ I, Mix (f i)) (h₁ : 0 ≤ A) (h₂ : 0 ≤ C)
    (hv : ∀ i ∈ I, Control (f i) T (d.ε^2/c i) A C) :
    (∑ i ∈ I, (q.mark s hh hy).expected b (f i) c i) ≤
      (1+1/T)*(∑ i ∈ I, q.expected b (f i) c i) +
      A*(∫ ω, q.a.gainAt d U (q.menu s) ω ∂q.μ) +
      C*(∫ ω, History.flux d (q.menu s) c m ω ∂q.μ) := by
  have hi i hi := q.payout_int b (hu i hi) s.hh.le c i
  have hi' i hi := (q.mark s hh hy).payout_int b (hu i hi) s.hh.le c i
  have h₀ := (integrable_finsetSum I hi).const_mul (1+1/T)
  have hG := (q.a.gain_integrable (μ:=q.μ) d U (q.menu s) q.mX q.mV).const_mul A
  have hF := (History.flux_integrable (μ:=q.μ) d (q.menu s) c m).const_mul C
  have he := integral_mono (integrable_finsetSum I hi') ((h₀.add hG).add hF)
    (q.payout_sum b s hh hy hm hm' hc I hu h₁ h₂ hv)
  erw [integral_add' (h₀.add hG) hF,integral_add' h₀ hG,
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_finsetSum I hi,integral_finsetSum I hi'] at he
  exact he

theorem initial_value (hu : Mix u) (hc : ∀ i, 0 < c i) (j : Fin k) :
    (start d U D F m).expected b u c j =
    u (fun w => b.bump 1 m w (scaledScore d c j D) (quad (cov U) (d.v j)/c j)) := by
  let V := combine U (0 : Rows n 0)
  have hV : cov V = cov U := by
    rw [show V = combine U (0 : Rows n 0) from rfl,cov_combine,
      show cov (0 : Rows n 0) = 0 by ext; simp [cov],add_zero]
  change (∫ _ : Unit, (if (1:ℝ) = 1 then b.strip V (scaledRow d c j) (datumMix u) 0 1 m
    (scaledScore d c j D) else 0) ∂Measure.dirac ()) = _
  rw [integral_const,probReal_univ,one_smul,ite_eq_left rfl,b.strip_mix V _ hu zero_lt_one,hV,
    Trip.scaled_quad hc]

private theorem collect {a B G E H K : ℝ} (ha : 1 ≤ a) (hG : 0 ≤ G) (hE : 0 ≤ E)
    (n : ℕ) (hi : H ≤ a^n*B) (hk : K ≤ a*H+G+E) : K ≤ a^(n+1)*(B+G+E) := by
  rw [mul_add,mul_add]
  refine hk.trans (add_le_add (add_le_add ?_
    (le_mul_of_one_le_left hG (one_le_pow₀ ha))) (le_mul_of_one_le_left hE (one_le_pow₀ ha)))
  rw [pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (zero_le_one.trans ha)

theorem iterate (hq : Generated b q) (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (hc : ∀ i, 0 < c i) (ht : 0 < T)
    (hu : ∀ i ∈ I, Mix (f i)) (h₁ : 0 ≤ A) (h₂ : 0 ≤ C)
    (hv : ∀ i ∈ I, Control (f i) T (d.ε^2/c i) A C) :
    (∑ i ∈ I, q.expected b (f i) c i) ≤
      (1 + 1/T)^q.j*((∑ i ∈ I, f i (fun w => b.bump 1 m w (scaledScore d c i D)
        (quad (cov U) (d.v i)/c i))) + A*q.gain + C*q.accumulated c) := by
  induction hq with
  | start =>
    rw [start_gain,start_accumulated,mul_zero,mul_zero,add_zero,add_zero,
      show (start d U D F m).j = 0 from rfl,pow_zero,one_mul]
    exact le_of_eq (sum_congr rfl fun i hi => initial_value b (hu i hi) hc i)
  | @advance y l q _ hl hly hym ih =>
    rw [sum_congr rfl (fun i hi => q.expected_advance b (hu i hi) hl hly hym c i),
      q.advance_gain,q.accumulated_advance b hc hm hm']
    exact ih
  | @mark y q _ s hh hy ih =>
    have hs := s.hh
    have hm₀ : 0 < m := by linarith only [hm]
    have hg (ω) : 0 ≤ q.a.gainAt d U (q.menu s) ω :=
      sum_nonneg fun i _ => d.gain_nn _ _ ((factor_psd _).add (factor_psd _))
        (((q.menu s).J ω).rate_psd d.p_pos hs) i
    have hf (ω) : 0 ≤ History.flux d (q.menu s) c m ω :=
      mul_nonneg (add_nonneg (mul_nonneg hs.le (by linarith only [hm,hy])) (by positivity))
        (sum_nonneg fun i _ => div_nonneg (quad_nn (((q.menu s).J ω).rate_psd d.p_pos hs) _)
          (hc i).le)
    have hk := collect (le_add_of_nonneg_right (by positivity : 0 ≤ 1/T))
      (mul_nonneg h₁ (integral_nonneg hg)) (mul_nonneg h₂ (integral_nonneg hf)) q.j ih
      (q.expected_sum b s hh hy hm hm' hc hu h₁ h₂ hv)
    rw [q.mark_gain,q.accumulated_mark hc hm hm',show (q.mark s hh hy).j = q.j+1 from rfl]
    exact hk.trans_eq (by ring)

end Slicing.Paper.Motion.Run
end
end

@[expose] public section

/-! # §11. Both lower penalties on the clipped comparison's terminal run -/
noncomputable section
namespace Slicing.Paper.Motion.Run
open Finset Matrix MeasureTheory Slicing.Frame Clip Bump
open Slicing.Body (law)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {l h m y : ℝ} {j : Fin k} {u : (ℝ → ℝ) → ℝ}
  {c : Fin k → ℝ} {A C T : ℝ}
  (q : Run d U D F m 0) (b : Driver P)

variable {I : Finset (Fin k)} {f : Fin k → (ℝ → ℝ) → ℝ}

theorem terminal_value (hu : ∀ i ∈ I, Mix (f i)) (c : Fin k → ℝ) :
    (∫ ω in {ω | q.a.y ω = 0}, ∑ i ∈ I,
      datumMix (f i) (scaledScore d c i (q.a.X ω)) ∂q.μ) =
      ∑ i ∈ I, q.expected b (f i) c i := by
  let E := {ω | q.a.y ω = 0}
  have hE : MeasurableSet E := measurableSet_eq_fun q.my measurable_const
  rw [← integral_indicator hE]
  have hfun : E.indicator (fun ω => ∑ i ∈ I, datumMix (f i) (scaledScore d c i (q.a.X ω))) =
      fun ω => ∑ i ∈ I, q.payout b (f i) c i ω := by
    funext ω
    by_cases hx : q.a.y ω = 0
    · rw [Set.indicator_of_mem (show ω ∈ E from hx)]
      simp only [payout,ite_eq_left hx,Driver.strip_lower]
    · rw [Set.indicator_of_notMem (show ω ∉ E from hx)]
      simp only [payout,ite_eq_right hx,sum_const_zero]
  rw [hfun,integral_finsetSum I (fun i hi => q.payout_int b (hu i hi) le_rfl c i)]
  rfl

end Slicing.Paper.Motion.Run

namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion Motion.Bump Motion.Run
open scoped Classical
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {p : Params s.data} {K : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : Driver P}
    {I : Finset (Fin k)} {f : Fin k → (ℝ → ℝ) → ℝ}
    {A C T R : ℝ} (b : x.Blocks S U) (q : Run s.d U x.origin w.F₀ x.height 0)

private theorem factor_upper (ht : 0 < T) {i : ℕ} (hi : (i:ℝ) ≤ R*T) :
    (1+1/T)^i ≤ Real.exp R := by
  have he : 1+1/T ≤ Real.exp (1/T) := by rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,mul_one]
  exact (div_le_iff₀ ht).mpr hi

include b in
set_option maxHeartbeats 900000 in
theorem penalty (h : x.Optimal S) (c : x.LateClip p K q.j)
    (hg : Generated d q) (ht : 0 < T) (hj : (q.j:ℝ) ≤ R*T)
    (hu : ∀ i ∈ I, Mix (f i)) (h₁ : 0 ≤ A) (h₂ : 0 ≤ C)
    (hv : ∀ i ∈ I, Control (f i) T (x.floorSq S i) A C) :
    (∫ ω in {ω | q.a.y ω = 0}, ∑ i ∈ I,
      datumMix (f i) (scaledScore s.d (x.l2 S) i (q.a.X ω)) ∂q.μ) ≤
    Real.exp R * ((∑ i ∈ I, f i (fun w => d.bump 1 x.height w (x.center S i) (x.rho S i))) +
      A*q.gain + C*(6*(∫ ω, q.a.N ω ∂q.μ) + s.B' (x.D+x.Y) S/s.d.L^100)) := by
  have hm : 3/2 ≤ x.height := by linarith only [x.height_bounds.1]
  have hm' := x.height_bounds.2.le
  obtain ⟨L,hr,hC⟩ := c.rows
  have ht₁ := h.trip_valid hr c.card c.eq22 c.a hC c.sc.scale_ge c.gamma q.trip
  have ht₂ := (h.eq26 hr c.card c.eq22 c.a hC c.sc.scale_ge c.gamma b.whole c.steps q.trip).2.2.2
  have he : q.accumulated (x.l2 S) ≤
      6*(∫ ω, q.a.N ω ∂q.μ) + s.B' (x.D+x.Y) S/s.d.L^100 := by
    exact (integral_congr_ae (ht₁.terminal_eq (by linarith only [hm]))).le.trans ht₂
  have hx (i) : scaledScore s.d (x.l2 S) i x.origin = x.center S i := by
    rw [scaledScore,origin,dotProduct_add,Input.center,Input.μ,w.g_eq,add_assoc]
    rfl
  have hρ (i) : 0 ≤ x.rho S i := div_nonneg (quad_nn h.psd _) (h.l2_pos i).le
  have hB := s.q.bn.trans h.B'_ge
  have hi : 0 ≤ ∑ i ∈ I, f i (fun w => d.bump 1 x.height w (x.center S i) (x.rho S i)) :=
    sum_nonneg fun i hi => (hu i hi).nn fun w hw => (d.bump_bounds hw (hρ i) _ _ _).1
  have hg₀ : 0 ≤ q.gain := integral_nonneg fun ω =>
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (q.counts ω)).trans (q.five ω)
  have hn₀ : 0 ≤ ∫ ω, q.a.N ω ∂q.μ := integral_nonneg q.counts
  have hl := zero_lt_one.trans_le s.d.L_ge
  have hb := q.iterate d hg hm hm' h.l2_pos ht hu h₁ h₂ hv
  simp only [hx,b.whole] at hb
  rw [q.terminal_value d hu]
  refine hb.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (factor_upper ht hj) (by positivity))
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he h₂)) (by positivity)

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §11 (71). Row normalization for the penalty at the lower exit -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion Motion.Bump Motion.Run
open scoped Classical
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t} {i : Fin k}
    {p : Params s.data} {K C R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : Driver P} {I : Finset (Fin k)}


def piRatio (x : Input w) (S : Cov n) (j : Fin k) :=
  s.c₁*s.target j / Real.sqrt (x.l2 S j)

def piFrame (x : Input w) (S : Cov n) (j : Fin k) :=
  ((s.d.v j ⬝ᵥ x.origin)^2 + quad S (s.d.v j))/(s.c₁*s.target j)^2

def piTarget (x : Input w) (S : Cov n) (j : Fin k) :=
  if |x.μ j| ≤ s.c₁*s.target j/2 then (x.piRatio S j)^2 else 0

def piValue (s : MaxInput N n k ι) (j : Fin k) (Z : Fin n → ℝ) :=
  piB (L N) (T N) s.d.a (s.q.rowRatio j) *
    psi (T N) (Real.log (piW (L N) (T N) s.c₁ (s.target j) (s.q.rowRatio j) /
      Real.sqrt ((s.rows.g Z j)^2+s.d.ε^2)))

theorem piTarget_nn (x : Input w) (S : Cov n) (j : Fin k) :
    0 ≤ x.piTarget S j := by unfold piTarget; split <;> positivity

theorem piFrame_nn (h : x.Optimal S) (j : Fin k) :
    0 ≤ x.piFrame S j :=
  div_nonneg (add_nonneg (sq_nonneg _) (quad_nn h.psd _)) (sq_nonneg _)

theorem piRatio_pos (h : x.Optimal S) (ht : 0 < s.c₁*s.target i) :
    0 < x.piRatio S i := div_pos ht (Real.sqrt_pos.mpr (h.l2_pos i))

theorem piSmall (h : x.Optimal S) (ht : 0 < s.c₁*s.target i)
    (hg : s.c₁*s.target i ≤ |s.d.ell i|) (hs : |x.μ i| ≤ s.c₁*s.target i/2) :
    1 ≤ 4*x.piFrame S i := by
  have he : x.μ i - s.d.v i ⬝ᵥ x.origin = s.d.ell i := by
    simp only [Input.μ,w.g_eq,origin,dotProduct_add,show s.data.d.v = s.d.v from rfl,
      show s.data.d.ell = s.d.ell from rfl]
    ring
  have ha := abs_sub (x.μ i) (s.d.v i ⬝ᵥ x.origin)
  rw [he] at ha
  have hb := pow_le_pow_left₀ ht.le (show s.c₁*s.target i ≤ 2*|s.d.v i ⬝ᵥ x.origin|
    by linarith only [ha,hg,hs]) 2
  rw [mul_pow 2,sq_abs] at hb
  rw [piFrame,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos ht)]
  linarith only [hb,quad_nn h.psd (s.d.v i)]

theorem piOther (h : x.Optimal S) (ht : 0 < s.c₁*s.target i)
    (hs : ¬|x.μ i| ≤ s.c₁*s.target i/2) :
    x.piRatio S i ≤ 2 ∧ x.rho S i ≤ 4*x.piFrame S i := by
  have hl := h.l2_pos i
  have hq := quad_nn h.psd (s.d.v i)
  have hm : (x.μ i)^2 ≤ x.l2 S i := by
    rw [l2,offset]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right hq)
  have hh := pow_le_pow_left₀ ht.le (show s.c₁*s.target i ≤ 2*|x.μ i|
    by linarith only [lt_of_not_ge hs]) 2
  rw [mul_pow 2,sq_abs] at hh
  have hu : (s.c₁*s.target i)^2 ≤ 4*x.l2 S i := by linarith only [hh,hm]
  constructor
  · rw [piRatio,div_le_iff₀ (by positivity)]
    exact le_of_sq_le_sq (by rw [mul_pow 2,Real.sq_sqrt hl.le]; norm_num; exact hu)
      (by positivity)
  rw [rho,piFrame,← mul_div_assoc,div_le_div_iff₀ hl (sq_pos_of_pos ht)]
  linarith only [mul_le_mul_of_nonneg_left hu hq,
    mul_nonneg (sq_nonneg (s.d.v i ⬝ᵥ x.origin)) hl.le]

theorem piFloor (h : x.Optimal S) (he : s.d.ε ≤ s.c₁*s.target i/(L N)^40) :
    x.floorSq S i ≤ (x.piRatio S i)^2/((L N)^40)^2 := by
  have hl := h.l2_pos i
  rw [floorSq,piRatio,div_pow,Real.sq_sqrt hl.le,div_right_comm]
  have hsq := pow_le_pow_left₀ s.d.eps_pos.le he 2
  rw [div_pow] at hsq
  exact div_le_div_of_nonneg_right hsq hl.le

theorem piNorm (h : x.Optimal S) (i : Fin k) :
    (x.center S i)^2 + x.floorSq S i + x.rho S i = 1 := by
  have hl := h.l2_pos i
  rw [center,div_pow,Real.sq_sqrt hl.le,floorSq,rho,← add_div,← add_div]
  exact div_self hl.ne'

theorem piScore (h : x.Optimal S) (i : Fin k) (Z : Fin n → ℝ) (W : ℝ) :
    W/Real.sqrt ((s.rows.g Z i)^2+s.d.ε^2) =
      (W/Real.sqrt (x.l2 S i)) /
        Real.sqrt ((scaledScore s.d (x.l2 S) i Z)^2+x.floorSq S i) := by
  have hl := h.l2_pos i
  rw [scaledScore,div_pow,Real.sq_sqrt hl.le,floorSq,← add_div,
    Real.sqrt_div (by positivity),div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hl).ne']
  rfl

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §11 (71). Lower-range penalty comparison on the normalized rows -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion Motion.Bump Motion.Run
open scoped Classical
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t} {i : Fin k}
    {p : Params s.data} {K C R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : Driver P} {I : Finset (Fin k)}

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem piValue_int (s : MaxInput N n k ι) (i : Fin k) {Z : α → Fin n → ℝ}
    (hz : Measurable Z) : Integrable (fun ω => piValue s i (Z ω)) μ := by
  let b := piB (L N) (T N) s.d.a (s.q.rowRatio i)
  have hm : Measurable (fun ω => piValue s i (Z ω)) := by
    unfold piValue psi RowData.g
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (|b| *(4*T N^2)) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,piValue,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by rw [psi,abs_of_nonneg (le_min (sq_nonneg _) (by positivity))]
        exact min_le_right _ _) (abs_nonneg _)

theorem piMix_int {g : (ℝ → ℝ) → ℝ} (hg : Mix g) (x : Input w)
    (S : Cov n) (i : Fin k) {Z : α → Fin n → ℝ} (hz : Measurable Z) :
    Integrable (fun ω => datumMix g (scaledScore s.d (x.l2 S) i (Z ω))) μ := by
  have hm : Measurable (fun ω => scaledScore s.d (x.l2 S) i (Z ω)) := by
    unfold scaledScore dotProduct
    fun_prop
  refine Integrable.of_bound (hg.datum_meas.comp hm).aestronglyMeasurable
    (g fun _ => 1) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact hg.datum_le _

set_option maxHeartbeats 950000 in
theorem piLowerRow (h : x.Optimal S) (hr : s.q.Rows s.rows s.c₁ C 1)
    (ha : 1/s.d.L ≤ s.d.a) (hf : s.finalRange = true)
    (hi : i ∈ piRows (L N) (T N) s.q.ordinary s.q.rowRatio true)
    (he : s.d.ε ≤ s.c₁*s.target i/(L N)^40) (hlo : s.q.rowRatio i < T N^50/L N)
    (d : Driver P) :
    ∃ g, Mix g ∧ Control g (T N) (x.floorSq S i) 100000000 1 ∧
      g (fun z => d.bump 1 x.height z (x.center S i) (x.rho S i)) ≤
        10^11*((s.d.a/T N)*x.piTarget S i + 8*x.piFrame S i/T N^60 +
          x.rho S i/L N^16 + 1/L N^80) ∧
      ∀ Z X : Fin n → ℝ, piValue s i Z ≤
        16*datumMix g (scaledScore s.d (x.l2 S) i X) +
        4*L N^41*(scaledRow s.d (x.l2 S) i ⬝ᵥ (Z-X))^2 +
        4*(s.d.a/T N)*x.piTarget S i := by
  obtain ⟨ho,hlow,hup⟩ := mem_filter.mp (show i ∈ s.q.ordinary.filter
      (fun j => 1/(L N*T N) ≤ s.q.rowRatio j ∧ s.q.rowRatio j < 1) from hi)
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have ht' : T N ≤ L N := (le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube
  have ha' := (s.final_iff.mp hf).2.trans ((div_le_one hl).mpr ht')
  have hfg := lt_of_lt_of_le (by positivity) hlow
  have htg : 0 < s.c₁*s.target i := mul_pos hr.constants.1 (hr.ordinary_target ho).1
  rw [s.hL] at ha
  let W := piW (L N) (T N) s.c₁ (s.target i) (s.q.rowRatio i)
  have hw : W / Real.sqrt (x.l2 S i) =
      x.piRatio S i * Real.sqrt (s.q.rowRatio i) / T N^120 := by
    unfold W
    rw [piW,ite_eq_right (not_le.mpr hlo),piRatio]
    ring
  obtain ⟨g,hg,hc,h₁,h₂⟩ := Penalty.profile d s.q.ht ht' rfl
    x.height_bounds.1 x.height_bounds.2.le ha ha' hfg hup hlo
    (h.floor_pos i) (show 0 ≤ x.rho S i from div_nonneg (quad_nn h.psd _) (h.l2_pos i).le)
    (piNorm h i) (piFrame_nn h i) (piRatio_pos h htg)
    (piSmall h htg (hr.ordinary_target ho).2) (piOther h htg) (piFloor h he) hw
  refine ⟨g,hg,hc,h₁,fun Z X => ?_⟩
  have hc' : scaledScore s.d (x.l2 S) i Z = scaledScore s.d (x.l2 S) i X +
      scaledRow s.d (x.l2 S) i ⬝ᵥ (Z-X) := by
    rw [scaledScore_eq,scaledScore_eq,dotProduct_sub]
    ring
  rw [piValue,piB,ite_eq_right (not_le.mpr hlo),piScore h,hc']
  exact h₂ _ _

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §11 (71). Iterating the lower-range penalty on the actual adaptive run -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion Motion.Bump Motion.Run
open scoped Classical
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t} {i : Fin k}
    {p : Params s.data} {K C R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : Driver P} {I : Finset (Fin k)}

namespace Blocks
variable (b : x.Blocks S U) (q : Run s.d U x.origin w.F₀ x.height 0)
    {ξ : q.α → Fin t → ℝ} {J : q.α → q.α}


set_option maxHeartbeats 1600000 in
theorem pi_lower_integral (h : x.Optimal S) (c : x.LateClip p K q.j)
    (hg : Generated d q) (hj : (q.j:ℝ) ≤ R*T N)
    (ht : Tracks s.d U x.origin w.F₀ x.height q.μ q.a 0 q.j ξ J)
    (hf : s.finalRange = true) (hi : I ⊆ piRows (L N) (T N) s.q.ordinary s.q.rowRatio true)
    (he : ∀ i ∈ s.q.ordinary, s.d.ε ≤ s.c₁*s.target i/(L N)^40)
    (hlo : ∀ i ∈ I, s.q.rowRatio i < T N^50/L N) :
    (∫ ω in {ω | q.a.y ω = 0}, ∑ i ∈ I, piValue s i (b.output q ξ ω) ∂q.μ) ≤
      16*(Real.exp R * (10^11*((s.d.a/T N)*(∑ i ∈ I, x.piTarget S i) +
        8*(∑ i ∈ I, x.piFrame S i)/T N^60 + (∑ i ∈ I, x.rho S i)/L N^16 +
        I.card*1/L N^80) + 100000000*q.gain +
        1*(6*(∫ ω, q.a.N ω ∂q.μ) + s.B' (x.D+x.Y) S/s.d.L^100))) +
      4*L N^41*((s.B' (x.D+x.Y) S + (∫ ω, q.a.N ω ∂q.μ))/s.d.L^190) +
      4*(s.d.a/T N)*(∑ i ∈ I, x.piTarget S i) := by
  obtain ⟨C,hr,hC⟩ := c.rows
  have ho (i) (h : i ∈ I) : i ∈ s.q.ordinary := (mem_filter.mp (hi h)).1
  choose! g hu hv h₁ h₂ using fun i (hmem : i ∈ I) =>
    piLowerRow h hr c.a hf (hi hmem) (he i (ho i hmem)) (hlo i hmem) d
  have hc := b.clipped h c ht
  have hZ : Measurable (b.output q ξ) := b.atPoint_meas ht.trip ht.meas
  have hp := b.penalty q h c hg s.q.tp hj hu (by norm_num) (by norm_num) hv
  have hi₀ := sum_le_sum h₁
  simp only [← mul_sum,sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul] at hi₀
  have hi₁ := hp.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hi₀ le_rfl) le_rfl) (Real.exp_pos R).le)
  let X := fun ω => ∑ i ∈ I, datumMix (g i) (scaledScore s.d (x.l2 S) i (q.a.X ω))
  let D := fun ω => ∑ i ∈ I, (x.change S q.a (b.output q ξ) i ω)^2
  let A := 4*(s.d.a/T N)*(∑ i ∈ I, x.piTarget S i)
  let E := {ω | q.a.y ω = 0}
  have hX : Integrable X q.μ := integrable_finsetSum _ (fun i h => piMix_int (hu i h) x S i q.mX)
  have hD : Integrable D q.μ := integrable_finsetSum _ (fun i _ => hc.1.square i)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) (div_nonneg x.ha.le s.q.tp.le))
    (sum_nonneg fun i _ => x.piTarget_nn S i)
  have hl := zero_lt_one.trans_le s.q.hl
  have hP : Integrable (fun ω => ∑ i ∈ I, piValue s i (b.output q ξ ω)) q.μ :=
    integrable_finsetSum _ fun i _ => piValue_int s i hZ
  have hD' : (∫ ω in E, D ω ∂q.μ) ≤
      (s.B' (x.D+x.Y) S + (∫ ω, q.a.N ω ∂q.μ))/s.d.L^190 := by
    refine (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun ω =>
      sum_nonneg fun i _ => sq_nonneg _) hD).trans ?_
    unfold D output
    rw [integral_finsetSum I (fun i _ => hc.1.square i)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ I)
      (fun i _ _ => integral_nonneg fun ω => sq_nonneg _)).trans hc.2
  have hA' : (∫ _ in E, A ∂q.μ) ≤ A :=
    (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => hA)
      (integrable_const A)).trans_eq (by rw [integral_const,probReal_univ,one_smul])
  have hh (ω) : (∑ i ∈ I, piValue s i (b.output q ξ ω)) ≤
      16*X ω + 4*L N^41*D ω + A := by
    unfold X D A
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun i h => h₂ i h _ _
  have hx := hX.const_mul (16:ℝ)
  have hd := hD.const_mul (4*L N^41)
  refine (integral_mono hP.integrableOn
    (((hx.add hd).add (integrable_const A)).integrableOn (s := E)) hh).trans ?_
  rw [integral_add' (hx.add hd).integrableOn (integrable_const A).integrableOn,
    integral_add' hx.integrableOn hd.integrableOn,integral_const_mul,integral_const_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi₁ (by norm_num))
    (mul_le_mul_of_nonneg_left hD' (by positivity))) hA'

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §11. The squared error from extra motion and clipping in (71) -/
noncomputable section
namespace Slicing.Paper.Height.Input
open scoped Classical
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion Motion.Run
variable {N n k t r : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} {p : Params s.data} {K : ℝ}

def baseScore (x : Input w) (S : Cov n) (a : History α n r) (i : Fin k) (ω : α) :=
  x.center S i + scaledRow s.d (x.l2 S) i ⬝ᵥ a.base x.origin ω

def baseError (x : Input w) (S : Cov n) (a : History α n r)
    (Z : α → Fin n → ℝ) (i : Fin k) (ω : α) :=
  scaledScore s.d (x.l2 S) i (Z ω) - x.baseScore S a i ω

private theorem error_id (x : Input w) (S : Cov n) (a : History α n r)
    (Z : α → Fin n → ℝ) (i : Fin k) (ω : α) :
    x.baseError S a Z i ω =
      x.change S a Z i ω + scaledRow s.d (x.l2 S) i ⬝ᵥ a.Z ω := by
  rw [baseError,scaledScore,←x.center_add,change,baseScore,History.base]
  simp only [dotProduct_sub]
  ring

namespace Blocks
variable (b : x.Blocks S U) (q : Run s.d U x.origin w.F₀ x.height 0)
    {ξ : q.α → Fin t → ℝ} {J : q.α → q.α}

private theorem error_bound {L B G : ℝ} (hl : 1 ≤ L) (hb : 0 ≤ B) (hg : 0 ≤ G) :
    2*((B+G)/L^190 + (6*G+B/L^100)) ≤ 20*(G+B/L^90) := by
  have hp := zero_lt_one.trans_le hl
  rw [add_div]
  have h₁ : B/L^190 ≤ B/L^90 := div_le_div_of_nonneg_left hb
    (by positivity) (pow_le_pow_right₀ hl (by norm_num))
  have h₂ : B/L^100 ≤ B/L^90 := div_le_div_of_nonneg_left hb
    (by positivity) (pow_le_pow_right₀ hl (by norm_num))
  linarith only [h₁,h₂,div_le_self hg (one_le_pow₀ hl (n:=190)),hg,
    (show 0 ≤ B/L^90 by positivity)]

set_option maxHeartbeats 1000000 in
theorem base_error (h : x.Optimal S) (c : LateClip x p K q.j)
    (ht : Tracks s.d U x.origin w.F₀ x.height q.μ q.a 0 q.j ξ J) :
    (∀ i, Integrable (fun ω => (x.baseError S q.a (b.output q ξ) i ω)^2) q.μ ∧
      Measurable (x.baseScore S q.a i)) ∧
    (∑ i, ∫ ω, (x.baseError S q.a (b.output q ξ) i ω)^2 ∂q.μ) ≤
      20*((∫ ω, q.a.N ω ∂q.μ) + s.B' (x.D+x.Y) S/s.d.L^90) := by
  obtain ⟨C,hr,hC⟩ := c.rows
  obtain ⟨_,_,hm,hz⟩ := h.eq26 hr c.card c.eq22 c.a hC c.sc.scale_ge c.gamma
    b.whole c.steps q.trip
  obtain ⟨hc,hs⟩ := b.clipped h c ht
  let Z := b.output q ξ
  let e := x.change S q.a Z
  let u := fun i ω => scaledRow s.d (x.l2 S) i ⬝ᵥ q.a.Z ω
  let g := x.baseError S q.a Z
  have h₀ (i) : Measurable (x.baseScore S q.a i) := by
    have hb := q.trip.base_meas
    unfold baseScore dotProduct
    fun_prop
  have h₁ (ω) : (∑ i, (u i ω)^2) ≤ q.a.terminalMoment s.d (x.l2 S) x.height ω := by
    simp only [u,Trip.scaled_dot h.l2_pos,History.terminalMoment]
    refine le_add_of_nonneg_right ?_
    split
    · exact sum_nonneg fun i _ => div_nonneg (quad_nn (factor_psd _) _) (h.l2_pos i).le
    exact le_rfl
  have h₂ (i) (ω) : (g i ω)^2 ≤ 2*((e i ω)^2 + (u i ω)^2) := by
    rw [show g i ω = e i ω + u i ω from x.error_id _ _ _ _ _]
    linarith only [sq_nonneg (e i ω-u i ω)]
  have h₃ (i) : Integrable (fun ω => (g i ω)^2) q.μ := by
    have hZ : Measurable Z := b.atPoint_meas q.trip ht.meas
    have hg : Measurable (g i) := by
      unfold g baseError
      refine Measurable.sub ?_ (h₀ i)
      unfold scaledScore dotProduct
      fun_prop
    refine (((hc.square i).add hm).const_mul 2).mono' (hg.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (h₂ i ω).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((single_le_sum (f := fun j => (u j ω)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
        (h₁ ω))) (by norm_num))
  refine ⟨fun i => ⟨h₃ i,h₀ i⟩,?_⟩
  have hi (i) (_ : i ∈ (univ : Finset (Fin k))) :
      Integrable (fun ω => (e i ω)^2) q.μ := hc.square i
  have hj := integrable_finsetSum _ hi
  have hk := integral_mono (integrable_finsetSum univ fun i _ => h₃ i)
    ((hj.add hm).const_mul 2) (fun ω => by
      refine (sum_le_sum (fun i _ => h₂ i ω)).trans ?_
      rw [← mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (h₁ ω)) (by norm_num))
  simp only [Pi.add_apply] at hk
  rw [integral_finsetSum _ (fun i _ => h₃ i),integral_const_mul,integral_add hj hm,
      integral_finsetSum _ hi] at hk
  exact hk.trans ((mul_le_mul_of_nonneg_left (add_le_add hs hz) (by norm_num : (0:ℝ)≤2)).trans
    (error_bound s.d.L_ge (s.q.bn.trans h.B'_ge) (integral_nonneg q.counts)))

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §11. Distribution of the initial motion in (71)

Marks change neither the initial projection nor its variance.
Its lower-exit strip test is therefore preserved exactly along the run. -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset Matrix MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {l h m : ℝ}

namespace Driver
variable (b : Driver P)

private theorem strip_zero_right (U : Rows n t) (r : ℕ) (v : Fin n → ℝ)
    (hh : 0 ≤ h) (hm : h < m) (z : ℝ) :
    b.strip (combine U (0 : Rows n r)) v (Slicing.Paper.Motion.window z) 0 h m = b.strip U v (Slicing.Paper.Motion.window z) 0 h m := by
  rcases hh.eq_or_lt with rfl|hh
  · ext; simp
  have he : b.rowLaw (combine U (0 : Rows n r)) v h m = b.rowLaw U v h m := by
    apply Measure.ext_of_charFun
    funext ξ
    rw [b.rowLaw_char _ _ hh hm,b.rowLaw_char _ _ hh hm,cov_right_zero]
  funext a
  simp only [strip,sub_zero,he]

end Driver

namespace Run
variable (q : Run d U D F m h) (b : Driver P) (v : Fin n → ℝ) (x z : ℝ)

private def baseWindow (ω : q.α) :=
  if q.a.y ω = h then b.strip U v (window z) 0 h m (x + v ⬝ᵥ q.a.base D ω) else 0

private theorem base_int (hh : 0 ≤ h) : Integrable (q.baseWindow b v x z) q.μ := by
  have hx : Measurable fun ω => x + v ⬝ᵥ q.a.base D ω := by
    have := q.trip.base_meas
    unfold dotProduct
    fun_prop
  have hm : Measurable (q.baseWindow b v x z) :=
    Measurable.ite (measurableSet_eq_fun q.my measurable_const)
      ((b.strip_meas_x U v (window_meas z) 0 h m).comp hx) measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,baseWindow]
  split
  · rcases hh.eq_or_lt with rfl|hh
    · rw [b.strip_lower]
      exact (window_bounds _ _).2
    rw [b.strip_ball _ _ hh,abs_of_nonneg (show 0 ≤ b.ball U v _ _ _ _ from measureReal_nonneg)]
    exact b.ball_le_one _ _ _ _ _ _
  norm_num

private theorem base_advance (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) :
    let q' := q.advance b hl hlh hhm
    (∫ ω, q'.baseWindow b v x z ω ∂q'.μ) = ∫ ω, q.baseWindow b v x z ω ∂q.μ := by
  let f : q.α × Ω × (Fin (t+q.r) → ℝ) → ℝ := (q.advance b hl hlh hhm).baseWindow b v x z
  change (∫ ω, f ω ∂q.μ.prod (P.prod (law (t+q.r)))) = _
  rw [integral_prod f ((q.advance b hl hlh hhm).base_int b v x z hl)]
  apply integral_congr_ae
  filter_upwards [q.boundary] with ω hω
  have he := b.strip_next (combine U (0 : Rows n q.r)) v
    (window_meas z) (fun a => (window_bounds z a).2)
    hl hlh hhm hω x (q.a.base D ω)
  rw [b.strip_zero_right _ _ _ hl (hlh.trans hhm),b.strip_zero_right _ _ _ (hl.trans hlh.le) hhm] at he
  simp only [f,baseWindow,advance,History.base_across]
  exact he

private theorem base_mean (hg : Generated b q) :
    (∫ ω, q.baseWindow b v x z ω ∂q.μ) = b.strip U v (window z) 0 1 m x := by
  induction hg with
  | start =>
    change (∫ _ : Unit, if (1:ℝ) = 1 then b.strip U v (window z) 0 1 m
        (x + v ⬝ᵥ (D-D-0)) else 0 ∂Measure.dirac ()) = _
    simp
  | advance _ hl hlh hhm ih => exact (base_advance _ b v x z hl hlh hhm).trans ih
  | mark _ _ _ _ ih => exact ih

variable (q : Run d U D F m 0)

theorem base_law (hg : Generated b q) :
    q.μ.real {ω | q.a.y ω = 0 ∧ |x + v ⬝ᵥ q.a.base D ω| ≤ z} =
      (P.prod (law t)).real {ω | b.endpoint 1 m ω.1 = 0 ∧ |x + v ⬝ᵥ b.displacement U 1 m ω| ≤ z} := by
  let A := {ω | q.a.y ω = 0 ∧ |x + v ⬝ᵥ q.a.base D ω| ≤ z}
  let B := {ω | b.endpoint 1 m ω.1 = 0 ∧ |x + v ⬝ᵥ b.displacement U 1 m ω| ≤ z}
  have hA : MeasurableSet A := by
    have := q.trip.base_meas
    refine (measurableSet_eq_fun q.my measurable_const).inter
      (measurableSet_le (f := fun ω => |x + v ⬝ᵥ q.a.base D ω|) ?_ measurable_const)
    unfold dotProduct
    fun_prop
  have hB : MeasurableSet B :=
    (measurableSet_eq_fun ((b.endpoint_meas 1 m).comp measurable_fst) measurable_const).inter
      (measurableSet_le (measurable_const.add (b.displacement_dot_meas U v 1 m)).abs measurable_const)
  have he := q.base_mean b v x z hg
  rw [b.strip_integral _ _ (window_meas z) zero_lt_one] at he
  have h₁ := integral_indicator_const (1:ℝ) hA (μ:=q.μ)
  have h₂ := integral_indicator_const (1:ℝ) hB (μ:=P.prod (law t))
  rw [smul_eq_mul,mul_one] at h₁ h₂
  refine h₁.symm.trans (Eq.trans ?_ (he.trans (Eq.trans ?_ h₂)))
  · congr 1
    funext ω
    simp [A,baseWindow,Set.indicator,window,ite_and]
  · congr 1
    funext ω
    simp [B,Set.indicator,window,ite_and]

end Run
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. Upper-range initial small-ball estimate in (71) -/
noncomputable section
namespace Slicing.Paper.Motion.Run
open Matrix MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {m : ℝ}

theorem base_small (q : Run d U D F m 0) (b : Driver P) (hg : Generated b q)
    (hm : 19/10 ≤ m) (hm' : m ≤ 2) (v : Fin n → ℝ) (x : ℝ) {z : ℝ}
    (hz : 0 < z) (hz' : z ≤ 1/4) (hx : 99/100 ≤ x^2 + quad (cov U) v) :
    q.μ.real {ω | q.a.y ω = 0 ∧ |x + v ⬝ᵥ q.a.base D ω| ≤ z} ≤ 10^10*z*quad (cov U) v := by
  rw [q.base_law b v x z hg]
  have h₀ : 1 < m := by linarith only [hm]
  rcases le_or_gt (1/4) (quad (cov U) v) with hr|hr
  · have hp : 0 < quad (cov U) v := by linarith only [hr]
    have hs : 1/2 ≤ Real.sqrt (quad (cov U) v) :=
      Real.le_sqrt_of_sq_le (by linarith only [hr])
    have ht := b.lower_density U v x hp zero_lt_one h₀ (show 0 < z/4 by positivity)
    rw [show 4*(z/4) = z by ring,one_mul] at ht
    refine ht.trans ((div_le_div_of_nonneg_left (by positivity)
      (by norm_num : (0:ℝ)<1/2) hs).trans ?_)
    linarith only [hz,mul_le_mul_of_nonneg_left hr hz.le]
  have hy : 1/4 ≤ |x/3| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
    nlinarith only [hr,hx,sq_abs x,abs_nonneg x]
  have ht := b.lower_far U ((1/3:ℝ) • v) zero_lt_one h₀ hm'
    (show 0 < z/12 by positivity) (by linarith only [hz']) hy
  refine (measureReal_mono ?_).trans (ht.trans ?_)
  · intro ω hω
    change |x/3 + ((1/3:ℝ) • v) ⬝ᵥ b.displacement U 1 m ω| ≤ _
    rw [smul_dotProduct,smul_eq_mul,
      show ∀ u : ℝ, x/3+1/3*u = (x+u)/3 from fun u => by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [show |x + v ⬝ᵥ b.displacement U 1 m ω| ≤ z from hω.2]
  · have hn := mul_nonneg hz.le (quad_nn (factor_psd U) v)
    rw [quad,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    unfold quad at *
    linarith only [hn]

end Slicing.Paper.Motion.Run
end
end

@[expose] public section

/-! # §11 (71). Cancellation of the upper-range bandwidth -/
noncomputable section
namespace Slicing.Paper.Motion.Bump.Penalty
open Finset Real MeasureTheory
variable {L T a f B u d v F x ρ : ℝ} {small : Prop} [Decidable small]

theorem upper_factors (ht : 100 ≤ T) (hL : T ≤ L)
    (ha : 1/L ≤ a) (ha' : a ≤ T/L) (hf : 0 < f) (hf' : f < 1) (hhi : T^50/L ≤ f)
    (hv : 0 < v) (hw : u = v*√(f*piR L T f/T)/100) :
    0 ≤ piB L T a f ∧ piB L T a f*T^14 ≤ 1 ∧ 0 < u ∧
      (v ≤ 2 → u ≤ 1/8) ∧ piB L T a f * u^2 = (a/T)*v^2/10000 := by
  have ht₁ : 1 ≤ T := by linarith only [ht]
  have ht₀ := zero_lt_one.trans_le ht₁
  have hl := ht₀.trans_le hL
  have ha₀ := lt_of_lt_of_le (by positivity) ha
  have hr : 1 ≤ piR L T f := by
    rw [piR,ite_eq_left hhi]
    simpa using Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le ht₁ (piH_ge f))
  have hr₀ := zero_lt_one.trans_le hr
  have hu : 0 < u := by rw [hw]; positivity
  refine ⟨(piB_bounds hl ht₁ ha₀.le ha' hf).1,?_,hu,?_,?_⟩
  · rw [piB,ite_eq_left hhi,div_mul_eq_mul_div,div_le_one (by positivity)]
    refine (mul_le_mul_of_nonneg_right ha' (by positivity)).trans
      (le_trans ?_ (hhi.trans (le_mul_of_one_le_right hf.le hr)))
    rw [div_mul_eq_mul_div,←pow_succ']
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ ht₁ (by norm_num)) hl.le
  · intro hv'
    have h₂ : 1/2 ≤ log 2 := by
      linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    have h₂' : 0 < log 2 := by linarith only [h₂]
    have hm : logb 2 (1/f) ≤ 2*(1/f-1) := by
      rw [logb,div_le_iff₀ h₂']
      linarith only [log_le_sub_one_of_pos (one_div_pos.mpr hf),
        mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ((one_le_div hf).mpr hf'.le))]
    have hh : piH f ≤ 2/f := by
      rw [show 2/f = 2*(1/f) by ring]
      linarith only [(piH_spec hf hf').1,hm]
    have hz : f*piR L T f/T ≤ 2 := by
      have hh' := zero_lt_one.trans_le (piH_ge f)
      rw [div_le_iff₀ ht₀,piR,ite_eq_left hhi]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (by positivity)]
      have hb := mul_le_mul_of_nonneg_left ((le_div_iff₀' hf).mp hh) (mul_pos hf ht₀).le
      linarith only [hb,ht₀,mul_le_mul_of_nonneg_right hf'.le ht₀.le,
        le_self_pow₀ ht₁ (by decide : (2:ℕ) ≠ 0)]
    have hz' : √(f*piR L T f/T) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,hz.trans (by norm_num)⟩
    rw [hw]
    linarith only [mul_le_mul hv' hz' (by positivity) (by norm_num)]
  · rw [hw,div_pow,mul_pow,Real.sq_sqrt (by positivity),piB,ite_eq_left hhi]
    field_simp
    <;> ring

end Slicing.Paper.Motion.Bump.Penalty
end
end

@[expose] public section

/-! # §11 (71). The upper range when the normalized regularizer is large -/
noncomputable section
namespace Slicing.Paper.Motion.Bump.Penalty
open Finset Real MeasureTheory
variable {L T a f B u d v F x ρ : ℝ} {small : Prop} [Decidable small]

theorem upper_floor (ht : 100 ≤ T) (hL : T ≤ L)
    (ha : 1/L ≤ a) (hd : 1/100 ≤ d) (hd' : d ≤ v^2/(L^40)^2)
    (hv : 0 < v) (hh : ¬small → v ≤ 2) :
    4 ≤ (a/T)*(if small then v^2 else 0) := by
  have ht₁ : 1 ≤ T := by linarith only [ht]
  have ht₀ := zero_lt_one.trans_le ht₁
  have hl := ht₀.trans_le hL
  have hl₁ := ht₁.trans hL
  have h₁ := (le_div_iff₀ (by positivity)).mp (hd.trans hd')
  rw [←pow_mul] at h₁
  have h₂ : 4*L^2 ≤ v^2 := by
    have hh' := pow_le_pow_left₀ (by norm_num) (ht.trans hL) 2
    refine le_trans ?_ h₁
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl₁ (by norm_num : (4:ℕ) ≤ 40*2)) (by norm_num))
    linarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg L),sq_nonneg L]
  have hs : small := by
    by_contra h
    linarith only [h₂,pow_le_pow_left₀ (by norm_num) (ht.trans hL) 2,
      pow_le_pow_left₀ hv.le (hh h) 2]
  rw [ite_eq_left hs]
  have ha' : 1/L^2 ≤ a/T := by
    rw [show 1/L^2=(1/L)/L by ring]
    exact div_le_div₀ (by linarith only [ha,show 0 < 1/L by positivity]) ha ht₀ hL
  refine le_trans ?_ (mul_le_mul ha' h₂ (by positivity)
    (lt_of_lt_of_le (by positivity) ha').le)
  field_simp
  exact le_rfl

end Slicing.Paper.Motion.Bump.Penalty
end
end

@[expose] public section

/-! # §11 (71). A dyadic majorant for the upper range -/
noncomputable section
namespace Slicing.Paper.Motion.Bump.Penalty
open Finset Real MeasureTheory
variable {L T a f B u d v F x ρ : ℝ} {small : Prop} [Decidable small]

def upperGrid (T : ℝ) : Grid where
  w := 1/4
  k := ⌈2*T⌉₊
  m := 0
  pos := by norm_num

theorem upper_log (ht : 100 ≤ T) (hB : 0 < B) (hx : |x| ≤ 2*B) :
    psi T (log ((1/8)/B)) ≤ 8*(upperGrid T).long |x| := by
  let p := upperGrid T
  have hw : p.w = 1/4 := rfl
  have hk : 2*T ≤ (p.k:ℝ) := Nat.le_ceil _
  change _ ≤ 8*p.long |x|
  rcases le_or_gt |x| (p.narrow p.k) with he|he
  · have hc := p.narrow_long (x:=|x|) (le_refl (p.k+1))
      (fun i hi => he.trans (p.narrow_anti (Nat.le_of_lt_succ hi)))
    rw [Nat.cast_add,Nat.cast_one] at hc
    have hq := pow_le_pow_left₀ (by linarith only [ht]) hk 2
    exact (min_le_right _ _).trans
      (by linarith only [hc,hq,sq_nonneg T,show 0 ≤ (p.k:ℝ) by positivity])
  rcases le_or_gt |x| p.w with hz|hz
  · have hf : ∃ j, p.narrow j < |x| := ⟨p.k,he⟩
    let j := Nat.find hf
    have hj : j ≤ p.k := Nat.find_min' hf he
    have hl : p.narrow j < |x| := Nat.find_spec hf
    have hn : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun h =>
      (not_le.mpr hl) (by rw [h]; simpa only [Grid.narrow,pow_zero,div_one] using hz)
    have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hn
    have he' := p.narrow_long (x:=|x|) (Nat.le_succ_of_le hj)
      (fun i hi => le_of_not_gt (Nat.find_min hf hi))
    have hr := p.index_log (by norm_num : 0 < (1:ℝ)/8)
      (by linarith only [hw]) hx j hl
    have hmax : max (log ((1/8)/B)) 0 ≤ (j:ℝ)+1 := max_le hr (by positivity)
    refine (min_le_left _ _).trans ((pow_le_pow_left₀ (le_max_right _ _) hmax 2).trans ?_)
    linarith only [he',sq_nonneg (j-1:ℝ),h₁]
  have hu : (1/8)/B ≤ 1 := (div_le_one hB).mpr (by linarith only [hw,hz,hx])
  have hl := Real.log_nonpos (by positivity) hu
  refine (min_le_left _ _).trans ?_
  rw [max_eq_right hl,zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact mul_nonneg (by norm_num) (p.long_nn |x|)

theorem upper_scale (hu : 0 < u) (hB : 0 < B) (hs : ¬small → u ≤ 1/8) :
    psi T (log (u/B)) ≤ 2*psi T (log ((1/8)/B)) + 128*(if small then u^2 else 0) := by
  have hp : (0:ℝ) ≤ if small then u^2 else 0 := by split <;> positivity
  rw [psi,psi]
  rcases le_total ((max (log ((1/8)/B)) 0)^2) (4*T^2) with h|h
  · rw [min_eq_left h]
    refine (min_le_left _ _).trans ?_
    split
    next h =>
      have he : log (u/B) = log (8*u) + log ((1/8)/B) := by
        rw [←log_mul (by positivity) (by positivity)]
        congr 1
        ring
      have hm : max (log (u/B)) 0 ≤ 8*u + max (log ((1/8)/B)) 0 := by
        apply max_le
        · linarith only [he,log_le_sub_one_of_pos (show 0 < 8*u by positivity),
            le_max_left (log ((1/8)/B)) 0]
        exact add_nonneg (by positivity) (le_max_right _ _)
      have hh := pow_le_pow_left₀ (le_max_right _ _) hm 2
      linarith only [hh,sq_nonneg (8*u-max (log ((1/8)/B)) 0)]
    next h =>
      have hx := log_le_log (div_pos hu hB) (div_le_div_of_nonneg_right (hs h) hB.le)
      have hh := pow_le_pow_left₀ (le_max_right _ 0) (max_le_max hx (le_refl (0:ℝ))) 2
      linarith only [hh, sq_nonneg (max (log ((1/8)/B)) 0)]
  rw [min_eq_right h]
  exact (min_le_right _ _).trans (by linarith only [sq_nonneg T,hp])

end Slicing.Paper.Motion.Bump.Penalty
end
end

@[expose] public section

/-! # §11 (71). Stability of the majorant under the clipping error -/
noncomputable section
namespace Slicing.Paper.Motion.Bump.Penalty
open Finset Real MeasureTheory
variable {L T a f B u d v F x ρ : ℝ} {small : Prop} [Decidable small]

def tube (x z : ℝ) := if |x| ≤ z then (1:ℝ) else 0

theorem tube_nn (x z : ℝ) : 0 ≤ tube x z := by unfold tube; split <;> norm_num

theorem upper_base (ht : 100 ≤ T) (hd : 0 < d) (X e : ℝ) :
    psi T (log ((1/8)/√((X+e)^2+d))) ≤
      8*(upperGrid T).long |X| + 4*T^2*tube X (2/T^6) + 4*T^14*e^2 := by
  have hp : 0 < T := by linarith only [ht]
  have h₁ := (upperGrid T).long_nn |X|
  have h₂ := tube_nn X (2/T^6)
  rcases le_or_gt |X| (2/T^6) with h|h
  · rw [tube,ite_eq_left h,mul_one]
    exact (min_le_right _ _).trans (le_add_of_nonneg_of_le (by positivity)
      (le_of_eq rfl) |>.trans (le_add_of_nonneg_right (by positivity)))
  rcases le_or_gt |e| (1/T^6) with he|he
  · have h₃ : |X+e| ≤ √((X+e)^2+d) :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right hd.le)
    have h₄ := abs_sub (X+e) e
    rw [add_sub_cancel_right] at h₄
    have h₅ : |X| ≤ 2*√((X+e)^2+d) := by
      rw [show 2/T^6 = 2*(1/T^6) by ring] at h
      linarith only [h,he,h₃,h₄]
    exact (upper_log ht (by positivity) h₅).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  have h₃ := pow_le_pow_left₀ (by positivity) he.le 2
  rw [sq_abs] at h₃
  refine (min_le_right _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left h₃ (by positivity))

theorem upper_perturb (ht : 100 ≤ T) (hd : 0 < d) (hu : 0 < u)
    (hs : ¬small → u ≤ 1/8) (X e : ℝ) :
    psi T (log (u/√((X+e)^2+d))) ≤
      16*(upperGrid T).long |X| + 8*T^2*tube X (2/T^6) + 8*T^14*e^2 +
      128*(if small then u^2 else 0) := by
  refine (upper_scale hu (by positivity) hs).trans ?_
  exact add_le_add (by linarith only [upper_base ht hd X e]) le_rfl

end Slicing.Paper.Motion.Bump.Penalty
end
end

@[expose] public section

/-! # §11 (71). The square logarithm is integrable against the initial lower density -/
noncomputable section
namespace Slicing.Paper.Motion.Bump.Penalty
open Finset Real MeasureTheory
variable {L T a f B u d v F x ρ : ℝ} {small : Prop} [Decidable small]

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {E : Set α} {X e : α → ℝ}

theorem tube_int (hX : Measurable X) (z : ℝ) :
    Integrable (fun ω => tube (X ω) z) μ := by
  have h := measurableSet_le hX.norm (measurable_const (a:=z))
  simp only [Real.norm_eq_abs] at h
  exact (integrable_const (1:ℝ)).indicator h

theorem tube_expect (hX : Measurable X) (E : Set α) (z : ℝ) :
    (∫ ω in E, tube (X ω) z ∂μ) = μ.real {ω | ω ∈ E ∧ |X ω| ≤ z} := by
  have h := measurableSet_le hX.norm (measurable_const (a:=z))
  simp only [Real.norm_eq_abs] at h
  change (∫ ω, {ω | |X ω| ≤ z}.indicator (1 : α → ℝ) ω ∂μ.restrict E) = _
  rw [integral_indicator_one h,measureReal_restrict_apply h,Set.inter_comm]
  rfl

theorem long_int (p : Grid) (hX : Measurable X) :
    Integrable (fun ω => p.long |X ω|) μ := by
  unfold Grid.long Grid.value
  exact (integrable_finsetSum _ (fun i _ =>
    (tube_int hX (p.narrow i)).const_mul _)).add
      (integrable_finsetSum _ (fun i _ => (tube_int hX (p.broad i)).const_mul _))

theorem long_expect (p : Grid) (hX : Measurable X) (E : Set α) :
    (∫ ω in E, p.long |X ω| ∂μ) =
      p.value (fun z => μ.real {ω | ω ∈ E ∧ |X ω| ≤ z}) := by
  have h (c z : ℝ) := ((tube_int (μ:=μ) hX z).const_mul c).integrableOn (s:=E)
  have h₁ (i : ℕ) := h (i+1:ℝ) (p.narrow i)
  have h₂ (i : ℕ) := h (1/(4:ℝ)^i) (p.broad i)
  unfold Grid.long Grid.value
  change (∫ ω in E, (∑ i ∈ range (p.k+1), (i+1:ℝ)*tube (X ω) (p.narrow i)) +
      (∑ i ∈ range (p.m+1), 1/(4:ℝ)^i*tube (X ω) (p.broad i)) ∂μ) = _
  rw [integral_add (integrable_finsetSum _ (fun i _ => h₁ i))
      (integrable_finsetSum _ (fun i _ => h₂ i)),
    integral_finsetSum _ (fun i _ => h₁ i), integral_finsetSum _ (fun i _ => h₂ i)]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul,tube_expect hX]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul,tube_expect hX]

theorem long_density (T : ℝ) (hρ : 0 ≤ ρ) (hX : Measurable X)
    (hball : ∀ z : ℝ, 0 < z → z ≤ 1/4 →
      μ.real {ω | ω ∈ E ∧ |X ω| ≤ z} ≤ 10^10*z*ρ) :
    (∫ ω in E, (upperGrid T).long |X ω| ∂μ) ≤ 2*10^10*ρ := by
  let p := upperGrid T
  rw [long_expect p hX]
  refine (p.mono (G:=fun z => 10^10*ρ*z) (fun z hz hz' => ?_)).trans ?_
  · have hu : p.broad p.m = 1/4 := by simp [p,Grid.broad,upperGrid]
    exact (hball z ((p.narrow_pos _).trans_le hz) (hz'.trans_eq hu)).trans_eq (by ring)
  rw [p.value_mul]
  refine (mul_le_mul_of_nonneg_left p.first (by positivity)).trans ?_
  change 10^10*ρ*(6*(1/4)) ≤ _
  linarith only [hρ]

end Slicing.Paper.Motion.Bump.Penalty
end
end

@[expose] public section

/-! # §11 (71). Integrate the upper-range majorant for one lower-exit score -/
noncomputable section
namespace Slicing.Paper.Motion.Bump.Penalty
open Finset Real MeasureTheory
variable {L T a f B u d v F x ρ : ℝ} {small : Prop} [Decidable small]

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {E : Set α} {X e : α → ℝ}

theorem tube_density (ht : 100 ≤ T) (hρ : 0 ≤ ρ) (hX : Measurable X)
    (hball : ∀ z : ℝ, 0 < z → z ≤ 1/4 →
      μ.real {ω | ω ∈ E ∧ |X ω| ≤ z} ≤ 10^10*z*ρ) :
    8*T^2*(∫ ω in E, tube (X ω) (2/T^6) ∂μ) ≤ 16*10^10*ρ := by
  have hp : 1 ≤ T := by linarith only [ht]
  have ht' := zero_lt_one.trans_le hp
  have hz : 2/T^6 ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [ht,le_self_pow₀ hp (by norm_num : (6:ℕ) ≠ 0)]
  rw [tube_expect hX]
  refine (mul_le_mul_of_nonneg_left (hball _ (by positivity) hz) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hp (by norm_num : (2:ℕ) ≤ 6)) (show 0 ≤ (8:ℝ) by norm_num))
    (by positivity)).trans_eq ?_
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem upper_expect (ht : 100 ≤ T) (hd : 0 < d) (hu : 0 < u)
    (hs : ¬small → u ≤ 1/8) (hρ : 0 ≤ ρ) (hX : Measurable X)
    (hie : Integrable (fun ω => (e ω)^2) μ)
    (hball : ∀ z : ℝ, 0 < z → z ≤ 1/4 →
      μ.real {ω | ω ∈ E ∧ |X ω| ≤ z} ≤ 10^10*z*ρ) :
    (∫ ω in E, psi T (log (u/√((X ω+e ω)^2+d))) ∂μ) ≤
      10^12*ρ + 8*T^14*(∫ ω, (e ω)^2 ∂μ) + 128*(if small then u^2 else 0) := by
  have ht' : 0 < T := by linarith only [ht]
  have h₁ := ((long_int (μ:=μ) (upperGrid T) hX).const_mul (16:ℝ)).integrableOn (s:=E)
  have h₂ := ((tube_int (μ:=μ) hX (2/T^6)).const_mul (8*T^2)).integrableOn (s:=E)
  have h₃ := (hie.const_mul (8*T^14)).integrableOn (s:=E)
  have h₄ := integrable_const (μ:=μ.restrict E) (128*(if small then u^2 else 0))
  have h₅ := Integrable.add h₁ h₂
  have h₆ := h₅.add h₃
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => le_min (sq_nonneg _) (by positivity))
    (h₆.add h₄) (ae_of_all _ fun ω => upper_perturb ht hd hu hs (X ω) (e ω))).trans ?_
  rw [integral_add' h₆ h₄,integral_add' h₅ h₃,integral_add' h₁ h₂,
    integral_const_mul,integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · linarith only [long_density T hρ hX hball,tube_density ht hρ hX hball,hρ]
  · exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hie
      (ae_of_all _ fun _ => sq_nonneg _)) (by positivity)
  · exact mul_le_of_le_one_left (by split <;> positivity) measureReal_le_one

end Slicing.Paper.Motion.Bump.Penalty
end
end

@[expose] public section

/-! # §11 (71). The upper range for arbitrary measurable lower scores -/
noncomputable section
namespace Slicing.Paper.Motion.Bump.Penalty
open Finset Real MeasureTheory
variable {L T a f B u d v F x ρ : ℝ} {small : Prop} [Decidable small]

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {E : Set α} {X e : α → ℝ}

set_option maxHeartbeats 1400000 in
theorem upper (ht : 100 ≤ T) (hL : T ≤ L)
    (ha : 1/L ≤ a) (ha' : a ≤ T/L) (hf : 0 < f) (hf' : f < 1) (hhi : T^50/L ≤ f)
    (hd : 0 < d) (hρ : 0 ≤ ρ) (hx : x^2+d+ρ = 1)
    (hF : 0 ≤ F) (hv : 0 < v) (hs : small → 1 ≤ 4*F)
    (hh : ¬small → v ≤ 2 ∧ ρ ≤ 4*F) (hd' : d ≤ v^2/(L^40)^2)
    (hw : u = v*√(f*piR L T f/T)/100)
    (hE : MeasurableSet E) (hX : Measurable X) (he : Measurable e)
    (hie : Integrable (fun ω => (e ω)^2) μ)
    (hball : ∀ z : ℝ, 0 < z → z ≤ 1/4 → 0.99 ≤ x^2+ρ →
      μ.real {ω | ω ∈ E ∧ |X ω| ≤ z} ≤ 10^10*z*ρ) :
    (∫ ω in E, piB L T a f*psi T (log (u/√((X ω+e ω)^2+d))) ∂μ) ≤
      10^20*((a/T)*(if small then v^2 else 0) + piB L T a f*F +
        (∫ ω, (e ω)^2 ∂μ)) := by
  have ht₁ : 1 ≤ T := by linarith only [ht]
  have ht₀ := zero_lt_one.trans_le ht₁
  have hl := ht₀.trans_le hL
  have ha₀ := lt_of_lt_of_le (by positivity) ha
  obtain ⟨hb,hb',hu,hw',heq⟩ := upper_factors ht hL ha ha' hf hf' hhi hv hw
  have hi : 0 ≤ ∫ ω, (e ω)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hQ : 0 ≤ (a/T)*(if small then v^2 else 0) := by split <;> positivity
  have hBF := mul_nonneg hb hF
  rw [integral_const_mul]
  rcases le_or_gt 0.99 (x^2+ρ) with h|h
  · have h₁ := upper_expect ht hd hu (fun hn => hw' (hh hn).1)
      hρ hX hie (fun z hz hz' => hball z hz hz' h)
    have h₂ : ρ ≤ 4*F := by
      by_cases h : small
      · linarith only [hx,hd,sq_nonneg x, hs h]
      exact (hh h).2
    have h₃ : piB L T a f*(if small then u^2 else 0) =
        (a/T)*(if small then v^2 else 0)/10000 := by
      split
      · exact heq
      simp
    refine (mul_le_mul_of_nonneg_left h₁ hb).trans ?_
    linarith only [h₃,mul_le_mul_of_nonneg_left h₂ hb,
      mul_le_mul_of_nonneg_right hb' hi,hBF,hi,hQ]
  have h₁ := upper_floor ht hL ha (by linarith only [hx,h] : 1/100 ≤ d)
    hd' hv (fun hn => (hh hn).1)
  have h₂ : (∫ ω in E, psi T (log (u/√((X ω+e ω)^2+d))) ∂μ) ≤ 4*T^2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ =>
      le_min (sq_nonneg _) (by positivity)) (integrable_const (4*T^2))
      (ae_of_all _ fun _ => min_le_right _ _)).trans ?_
    rw [setIntegral_const,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) measureReal_le_one
  have h₃ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht₁
    (by norm_num : (2:ℕ) ≤ 14)) hb).trans hb'
  exact (mul_le_mul_of_nonneg_left h₂ hb).trans (by linarith only [h₃,h₁,hBF,hi])

end Slicing.Paper.Motion.Bump.Penalty
end
end

@[expose] public section

/-! # §11 (71). Averaging the upper-range penalty on the actual adaptive run -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion Motion.Bump Motion.Run
open scoped Classical
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t} {i : Fin k}
    {p : Params s.data} {K C R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : Driver P} {I : Finset (Fin k)}

namespace Blocks
variable (b : x.Blocks S U) (q : Run s.d U x.origin w.F₀ x.height 0)
    {ξ : q.α → Fin t → ℝ} {J : q.α → q.α}


set_option maxHeartbeats 1400000 in
private theorem upper_row (h : x.Optimal S) (c : x.LateClip p K q.j)
    (hg : Generated d q) (ht : Tracks s.d U x.origin w.F₀ x.height q.μ q.a 0 q.j ξ J)
    (hf : s.finalRange = true) (hi : i ∈ piRows (L N) (T N) s.q.ordinary s.q.rowRatio true)
    (he : s.d.ε ≤ s.c₁*s.target i/(L N)^40) (hhi : T N^50/L N ≤ s.q.rowRatio i) :
    (∫ ω in {ω | q.a.y ω = 0}, piValue s i (b.output q ξ ω) ∂q.μ) ≤
      10^20*((s.d.a/T N)*x.piTarget S i +
        piB (L N) (T N) s.d.a (s.q.rowRatio i) * x.piFrame S i +
        (∫ ω, (x.baseError S q.a (b.output q ξ) i ω)^2 ∂q.μ)) := by
  obtain ⟨C,hr,hC⟩ := c.rows
  obtain ⟨ho,hlow,hup⟩ := mem_filter.mp (show i ∈ s.q.ordinary.filter
      (fun j => 1/(L N*T N) ≤ s.q.rowRatio j ∧ s.q.rowRatio j < 1) from hi)
  have ht' : T N ≤ L N := (le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube
  have hfg : 0 < s.q.rowRatio i := lt_of_lt_of_le
    (by have := s.q.tp; have := zero_lt_one.trans_le s.q.hl; positivity) hlow
  have htg : 0 < s.c₁*s.target i := mul_pos hr.constants.1 (hr.ordinary_target ho).1
  have ha := c.a
  rw [s.hL] at ha
  let W := piW (L N) (T N) s.c₁ (s.target i) (s.q.rowRatio i)
  have hw : W / Real.sqrt (x.l2 S i) =
      x.piRatio S i * Real.sqrt (s.q.rowRatio i*piR (L N) (T N) (s.q.rowRatio i)/T N) / 100 := by
    unfold W
    rw [piW,ite_eq_left hhi,piRatio]
    ring
  let X := x.baseScore S q.a i
  let e := x.baseError S q.a (b.output q ξ) i
  have hE : MeasurableSet {ω | q.a.y ω = 0} := measurableSet_eq_fun q.my measurable_const
  obtain ⟨hie,hX⟩ := (b.base_error q h c ht).1 i
  have hb : ∀ z : ℝ, 0 < z → z ≤ 1/4 → 0.99 ≤ (x.center S i)^2+x.rho S i →
      q.μ.real {ω | ω ∈ {ω | q.a.y ω = 0} ∧ |X ω| ≤ z} ≤ 10^10*z*x.rho S i := by
    intro z hz hz' hx
    have hv : quad (cov U) (scaledRow s.d (x.l2 S) i) = x.rho S i := by
      rw [Trip.scaled_quad h.l2_pos,b.whole]; rfl
    rw [←hv] at hx ⊢
    exact q.base_small d hg x.height_bounds.1 x.height_bounds.2.le _ _ hz hz'
      (by linarith only [hx])
  have he' : Measurable e := by
    have hZ : Measurable (b.output q ξ) := b.atPoint_meas ht.trip ht.meas
    refine Measurable.sub ?_ hX
    unfold scaledScore dotProduct
    fun_prop
  have hp := Penalty.upper s.q.ht ht' ha (s.final_iff.mp hf).2 hfg hup hhi
    (h.floor_pos i) (show 0 ≤ x.rho S i from div_nonneg (quad_nn h.psd _) (h.l2_pos i).le)
    (piNorm h i) (piFrame_nn h i) (piRatio_pos h htg)
    (piSmall h htg (hr.ordinary_target ho).2) (piOther h htg) (piFloor h he) hw
    hE hX he' hie hb
  have hs (ω : q.α) : X ω + e ω = scaledScore s.d (x.l2 S) i (b.output q ξ ω) := by
    unfold X e baseError; ring
  simp only [piValue,piScore h]
  change (∫ ω in {ω | q.a.y ω = 0}, piB (L N) (T N) s.d.a (s.q.rowRatio i) *
      psi (T N) (Real.log ((W/Real.sqrt (x.l2 S i)) /
        Real.sqrt ((scaledScore s.d (x.l2 S) i (b.output q ξ ω))^2+x.floorSq S i))) ∂q.μ) ≤ _
  simp_rw [← hs]
  exact hp

set_option maxHeartbeats 900000 in
theorem pi_upper_integral (h : x.Optimal S) (c : x.LateClip p K q.j)
    (hg : Generated d q)
    (ht : Tracks s.d U x.origin w.F₀ x.height q.μ q.a 0 q.j ξ J)
    (hf : s.finalRange = true) (hi : I ⊆ piRows (L N) (T N) s.q.ordinary s.q.rowRatio true)
    (he : ∀ i ∈ s.q.ordinary, s.d.ε ≤ s.c₁*s.target i/(L N)^40)
    (hhi : ∀ i ∈ I, T N^50/L N ≤ s.q.rowRatio i) :
    (∫ ω in {ω | q.a.y ω = 0}, ∑ i ∈ I, piValue s i (b.output q ξ ω) ∂q.μ) ≤
      10^20*((s.d.a/T N)*(∑ i ∈ I, x.piTarget S i) +
        (∑ i ∈ I, piB (L N) (T N) s.d.a (s.q.rowRatio i) * x.piFrame S i) +
        20*((∫ ω, q.a.N ω ∂q.μ) + s.B' (x.D+x.Y) S/s.d.L^90)) := by
  have ho (i) (h : i ∈ I) : i ∈ s.q.ordinary := (mem_filter.mp (hi h)).1
  have hv := sum_le_sum (fun i hmem =>
    b.upper_row q h c hg ht hf (hi hmem) (he i (ho i hmem)) (hhi i hmem))
  have hZ : Measurable (b.output q ξ) := b.atPoint_meas ht.trip ht.meas
  rw [integral_finsetSum _ (fun i _ => (piValue_int s i hZ).integrableOn)]
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum] at hv
  refine hv.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _)).trans (b.base_error q h c ht).2

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §11 (71). Exact splitting of the active penalty on the terminal run -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion Motion.Bump Motion.Run
open scoped Classical
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t} {i : Fin k}
    {p : Params s.data} {K C R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : Driver P} {I : Finset (Fin k)}

namespace Blocks
variable (b : x.Blocks S U) (q : Run s.d U x.origin w.F₀ x.height 0)
    {ξ : q.α → Fin t → ℝ} {J : q.α → q.α}


theorem pi_split (ht : Tracks s.d U x.origin w.F₀ x.height q.μ q.a 0 q.j ξ J)
    (hf : s.finalRange = true) :
    let A := piRows (L N) (T N) s.q.ordinary s.q.rowRatio true
    let I := A.filter (fun i => s.q.rowRatio i < T N^50/L N)
    let H := A.filter (fun i => ¬s.q.rowRatio i < T N^50/L N)
    (∫ ω in {ω | q.a.y ω = 0}, s.Pi (s.x + b.output q ξ ω) ∂q.μ) =
      s.cp * ((∫ ω in {ω | q.a.y ω = 0}, ∑ i ∈ I, piValue s i (b.output q ξ ω) ∂q.μ) +
        (∫ ω in {ω | q.a.y ω = 0}, ∑ i ∈ H, piValue s i (b.output q ξ ω) ∂q.μ)) := by
  intro A I H
  have hZ : Measurable (b.output q ξ) := b.atPoint_meas ht.trip ht.meas
  have hi (B : Finset (Fin k)) : Integrable
      (fun ω => ∑ i ∈ B, piValue s i (b.output q ξ ω)) q.μ :=
    integrable_finsetSum _ fun i _ => piValue_int s i hZ
  rw [← integral_add (hi I).integrableOn (hi H).integrableOn,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [s.Pi_move,s.hL,s.hT,hf,eq8]
  unfold I H
  rw [sum_filter_add_sum_filter_not]
  rfl

end Blocks
end Slicing.Paper.Height.Input
end
end
