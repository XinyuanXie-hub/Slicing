module

public import Slicing.PaperPiExitPartition
public import Slicing.PaperPiExitAbsorbLong

@[expose] public section

/-! # §11. Gaussian lower estimate for an auxiliary row -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {x R h t : ℝ} {τ : ℝ≥0}

private theorem aux_norm (_hR : 0 < R) (ht : 400 ≤ t) (ht' : (τ:ℝ) ≤ 2*t) :
    Real.sqrt (2*Real.pi*((τ:ℝ)*R)) ≤ (40*Real.sqrt R)*Real.exp (t/10) := by
  have ht₀ : 1 ≤ t := by linarith only [ht]
  have h₁ : Real.sqrt (2*Real.pi*(τ:ℝ)) ≤ 4*t := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith only [ht],?_⟩
    linarith only [pow_le_pow_right₀ ht₀ (by norm_num : (1:ℕ) ≤ 2),
      mul_le_mul_of_nonneg_right Real.pi_lt_four.le (NNReal.coe_nonneg τ),ht']
  rw [← mul_assoc,Real.sqrt_mul (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg R),
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t/10)) (Real.sqrt_nonneg R),Real.sqrt_nonneg R]

private theorem aux_exponent (hR : 0 < R) (ht : 400 ≤ t) (ht' : t ≤ (τ:ℝ))
    (hx : |x|/Real.sqrt R ≤ 5/3*t-1) (hh : h ≤ 1/100) {z : ℝ} (hz : |x+z| ≤ h*Real.sqrt R) :
    -(1.4*t) ≤ -(z^2)/(2*((τ:ℝ)*R)) := by
  have hs := Real.sqrt_pos.mpr hR
  have h₁ : |z| ≤ 5/3*t*Real.sqrt R := by
    have h₂ := abs_sub (x+z) x
    rw [add_sub_cancel_left] at h₂
    linarith only [h₂,hz,(div_le_iff₀ hs).mp hx,mul_le_mul_of_nonneg_right hh hs.le,hs]
  have h₂ := pow_le_pow_left₀ (abs_nonneg z) h₁ 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hR.le] at h₂
  have ht₀ : 0 < t := by linarith only [ht]
  have hτ := ht₀.trans_le ht'
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [h₂,mul_le_mul_of_nonneg_right ht' (mul_pos ht₀ hR).le,
    mul_nonneg (sq_nonneg t) hR.le]

theorem aux_density (hR : 0 < R) (ht : 400 ≤ t) (ht₁ : t ≤ (τ:ℝ)) (ht₂ : (τ:ℝ) ≤ 2*t)
    (hx : |x|/Real.sqrt R ≤ 5/3*t-1) (hh : 0 < h) (hh' : h ≤ 1/100) :
    h/20*Real.exp (-(1.5*t)) ≤ (gaussianReal 0 (τ*R.toNNReal)).real
      {z | |x+z| ≤ h*Real.sqrt R} := by
  let w := h*Real.sqrt R
  let I := Set.Icc (-w-x) (w-x)
  have hw : 0 < w := mul_pos hh (Real.sqrt_pos.mpr hR)
  have ht₀ : 0 < (τ:ℝ) := by linarith only [ht,ht₁]
  have hn := mul_ne_zero (NNReal.coe_pos.mp ht₀).ne' (Real.toNNReal_pos.mpr hR).ne'
  have hI : {z | |x+z| ≤ h*Real.sqrt R} = I := by
    ext z
    simp only [I,Set.mem_ofPred_eq,Set.mem_Icc,abs_le,w]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith only [ha,hb]
  rw [hI,measureReal_def,gaussianReal_apply_eq_integral _ hn,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  let c := (40*Real.sqrt R)⁻¹ * Real.exp (-(1.5*t))
  have hc (z : ℝ) (hz : z ∈ I) : c ≤ gaussianPDFReal 0 (τ*R.toNNReal) z := by
    have h₁ : |x+z| ≤ w := by
      exact abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
    rw [gaussianPDFReal,NNReal.coe_mul,Real.coe_toNNReal _ hR.le,sub_zero]
    refine le_trans ?_ (mul_le_mul (inv_anti₀ (by positivity) (aux_norm hR ht ht₂))
      (Real.exp_le_exp.mpr (aux_exponent hR ht ht₁ hx hh' h₁)) (by positivity) (by positivity))
    unfold c
    rw [mul_inv (40*Real.sqrt R) (Real.exp (t/10)),← Real.exp_neg,mul_assoc,← Real.exp_add,show -(t/10)+-(1.4*t) = -(1.5*t) by ring]
  have hi := integral_mono_ae (integrableOn_const (μ:=volume) (s:=I) (C:=c)
    measure_Icc_lt_top.ne) (integrable_gaussianPDFReal 0 (τ*R.toNNReal)).integrableOn
    ((ae_restrict_mem measurableSet_Icc).mono hc)
  refine le_trans (le_of_eq ?_) hi
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,
    show w-x-(-w-x)=2*w by ring,max_eq_left (by positivity)]
  unfold c w
  field_simp
  norm_num

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. Auxiliary initial value for (67) -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n r : ℕ} {m h x : ℝ}

def auxFactor := Real.exp (-1200)/320

theorem auxFactor_pos : 0 < auxFactor := by unfold auxFactor; positivity

theorem Driver.aux_start (b : Driver P) (V : Rows n r) (v : Fin n → ℝ)
    (hR : 0 < quad (cov V) v) (x : ℝ) (hh : 0 < h) (hh' : h ≤ 1/100)
    (hm : 19/10 ≤ m) (hm' : m ≤ 2) :
    auxFactor*h*Real.exp (-(9/5)*|x|/Real.sqrt (quad (cov V) v)) ≤
      b.ball V v (1-h) (m-h) (h*Real.sqrt (quad (cov V) v)) x := by
  let R := quad (cov V) v
  let a := 1-h
  let M := m-h
  let w := h*Real.sqrt R
  let t : ℝ≥0 := (400+3/5*(|x|/Real.sqrt R)).toNNReal
  have ht : (t:ℝ) = 400+3/5*(|x|/Real.sqrt R) := Real.coe_toNNReal _ (by positivity)
  have ht' : 400 ≤ (t:ℝ) := ht.symm ▸ le_add_of_nonneg_right (by positivity)
  have hx : |x|/Real.sqrt R ≤ 5/3*(t:ℝ)-1 := by linarith only [ht]
  let G (ω : Ω) := (law r).real {g | |x + v ⬝ᵥ horizontal V (b.duration a M ω) g| ≤ w}
  let A := {ω | b.endpoint a M ω = 0}
  rw [b.ball_integral]
  have hi : Integrable G P := b.ball_integrable V v _ _ _ _ _
  have hp := b.window_prob (a:=a) (m:=M) (by unfold a;linarith only [hh'])
    (by unfold a;linarith only [hh]) (by unfold M;linarith only [hm,hh'])
    (by unfold M;linarith only [hm',hh]) ht'
  have hsub : b.window a M t ⊆ A := fun _ hω => hω.1
  let c := h/20*Real.exp (-(1.5*(t:ℝ)))
  have hx' (ω : Ω) (hω : ω ∈ b.window a M t) : c ≤ G ω := by
    have he := aux_density hR ht' (NNReal.coe_le_coe.mpr hω.2.1) hω.2.2 hx hh hh'
    have hs : MeasurableSet {z : ℝ | |x+z| ≤ w} := measurableSet_le (by fun_prop) measurable_const
    rw [← horizontal_law V v,measureReal_def,Measure.map_apply _ hs] at he
    · exact he
    simp only [horizontal_dot,gaussian]
    fun_prop
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_mono hsub le_rfl)
    (ae_of_all _ (fun _ => measureReal_nonneg)) hi.integrableOn)
  refine le_trans ?_ (integral_mono_ae (integrable_const c) hi.integrableOn
    ((ae_restrict_mem (b.window_meas a M t)).mono hx'))
  rw [setIntegral_const,smul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hp (show 0 ≤ c by unfold c; positivity))
  have he : - (1.5*(t:ℝ)) + -(1.5*(t:ℝ)) =
      -1200 + -(9/5)*|x|/Real.sqrt (quad (cov V) v) := by rw [ht]; unfold R; ring
  unfold auxFactor c
  calc
    _ = h/320*(Real.exp (-1200)*Real.exp (-(9/5)*|x|/Real.sqrt (quad (cov V) v))) := by ring
    _ = _ := by rw [← Real.exp_add,← he,Real.exp_add]; ring

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11. Absorbing the initial bump at one of the retained widths -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory Matrix Slicing.Frame Clip
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {x m ρ w w₀ L T ν h d : ℝ}

def tiltρ (x ρ : ℝ) := Real.exp (-(19/20)*|x|/Real.sqrt ρ)

theorem tiltρ_bound (x ρ : ℝ) : 0 < tiltρ x ρ ∧ tiltρ x ρ ≤ 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _)) (by positivity))⟩

theorem tiltρ_small (hL : 100 ≤ L) (hp : 0 < ρ) (hs : ρ ≤ 1/L^2) (hx : 0.85 ≤ |x|) :
    tiltρ x ρ ≤ 2/L := by
  have hL₀ : 0 < L := by linarith only [hL]
  have h₁ : Real.sqrt ρ ≤ 1/L := Real.sqrt_le_iff.mpr ⟨by positivity,by simpa [div_pow] using hs⟩
  have h₂ : L/2 ≤ 19/20*|x|/Real.sqrt ρ := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr
    linarith only [hx,(le_div_iff₀ hL₀).mp h₁]
  rw [tiltρ,neg_mul,neg_div,Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) hL₀]
  linarith only [h₂,Real.add_one_le_exp (19/20*|x|/Real.sqrt ρ)]

theorem tiltρ_comp {n t : ℕ} (V : Rows n t) (v : Fin n → ℝ) (y : ℝ)
    (hR : 0 < quad (cov V) v) (hh : 0 < h) (hh' : h ≤ 1/100)
    (hm : 19/10 ≤ m) (hm' : m ≤ 2)
    (hx : |x|/Real.sqrt ρ = |y|/Real.sqrt (quad (cov V) v)) :
    auxFactor*h*(tiltρ x ρ)^2 ≤
      b.ball V v (1-h) (m-h) (h*Real.sqrt (quad (cov V) v)) y := by
  refine le_trans ?_ (b.aux_start V v hR y hh hh' hm hm')
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos auxFactor_pos hh).le
  rw [tiltρ,sq,← Real.exp_add,Real.exp_le_exp,mul_div_assoc,hx,mul_div_assoc]
  linarith only [show 0 ≤ |y|/Real.sqrt (quad (cov V) v) by positivity]

def bumpConstant := 10^9*Real.exp 2

theorem bumpConstant_ge : 10^9 ≤ bumpConstant :=
  le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by norm_num))

theorem bumpConstant_pos : 0 < bumpConstant := by unfold bumpConstant; positivity

theorem tiltρ_big (hρ : 1/4 ≤ ρ) (hx : x^2 ≤ 1) :
    100 ≤ bumpConstant * ρ * tiltρ x ρ := by
  have hp : 0 < ρ := by linarith only [hρ]
  have h₁ : -(2:ℝ) ≤ -(19/20)*|x|/Real.sqrt ρ := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr
    have hs : 1/2 ≤ Real.sqrt ρ := Real.le_sqrt_of_sq_le (by linarith only [hρ])
    have ha : |x| ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rwa [sq_abs,one_pow]
    linarith only [hs,ha]
  have h₂ := Real.exp_le_exp.mpr h₁
  have he : 1 ≤ Real.exp 2 * tiltρ x ρ := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at h₂
    rw [mul_comm]
    exact h₂
  unfold bumpConstant
  linarith only [he,mul_le_mul_of_nonneg_right hρ
    (show 0 ≤ Real.exp 2 * tiltρ x ρ by unfold tiltρ;positivity)]

theorem young_step (hp : 0 < L) (hw : w₀^2 = ν/L) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (z : ℝ) : w₀*ρ*z ≤ ρ/L + ν*z^2 := by
  have hv : ν = w₀^2 * L := ((eq_div_iff hp.ne').mp hw).symm
  rw [hv]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_div_cancel₀ _ hp.ne']
  linarith only [mul_nonneg hρ (sq_nonneg (w₀*L*z-1)),
    mul_nonneg (sub_nonneg.mpr hρ') (sq_nonneg (w₀*L*z)),
    sq_nonneg (w₀*L*z), hρ]

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. Initial upper and lower comparisons on the same normalized row -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory Matrix Slicing.Frame Clip
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {x m ρ w w₀ L T ν h d : ℝ}

structure InitialBump (L T m ν ρ x w₀ : ℝ) : Prop where
  hL : 100 ≤ L
  hT : 100 ≤ T
  ht : T = Real.log L
  pow : T^4 ≤ L
  hm : 19/10 ≤ m
  hm' : m ≤ 2
  ν₀ : 0 ≤ ν
  ν₁ : ν ≤ 1
  ρ₀ : 0 ≤ ρ
  score : 0.99 ≤ x^2+ρ
  score' : x^2+ρ ≤ 1
  width : w₀^2 = max ((2/L^20)^2) (ν/L)
  pos : 0 < w₀

namespace InitialBump
variable (s : InitialBump L T m ν ρ x w₀)
include s

theorem small_score (h : ρ ≤ 1/4) : 0.85 ≤ |x| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  linarith only [s.score,h]

theorem initial (hw : w₀ ≤ w) (hwt : w ≤ 1/(50*Real.sqrt T)) :
    w₀/w*b.bump 1 m w x ρ ≤
      bumpConstant*(w₀*ρ*tiltρ x ρ) + 1/L^100 := by
  have hw₀ := s.pos
  have hw₁ := hw₀.trans_le hw
  have hL₀ : 0 < L := by linarith only [s.hL]
  have hρ := s.ρ₀
  have h₁ : b.bump 1 m w x ρ ≤ bumpConstant*ρ*tiltρ x ρ*w + 1/L^100 := by
    rcases le_total (1/4:ℝ) ρ with h|h
    · refine (show b.bump 1 m w x ρ ≤ 100*w from b.bump_near hw₁ h x s.hm).trans ?_
      exact (mul_le_mul_of_nonneg_right (tiltρ_big h (by linarith only [s.score',hρ])) hw₁.le).trans
        (le_add_of_nonneg_right (by positivity))
    refine le_trans (b.bump_far s.ht s.hL hw₁ hwt hρ (s.small_score h) s.hm s.hm') ?_
    have h₂ := mul_le_mul_of_nonneg_right bumpConstant_ge
      (mul_nonneg (mul_pos hw₁ (tiltρ_bound x ρ).1).le hρ)
    unfold tiltρ at *
    linarith only [h₂]
  refine (mul_le_mul_of_nonneg_left h₁ (div_pos hw₀ hw₁).le).trans ?_
  rw [mul_add]
  exact add_le_add (le_of_eq (by field_simp)) (mul_le_of_le_one_left (by positivity)
    ((div_le_one hw₁).mpr hw))

theorem floor_width : 2/L^20 ≤ 2/L := by
  have hl : 1 ≤ L := by linarith only [s.hL]
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [hl])
    (le_self_pow₀ hl (by norm_num))

theorem width_or : w₀ ≤ 2/L ∨ w₀^2 = ν/L := by
  rcases max_choice ((2/L^20)^2) (ν/L) with h|h
  · exact Or.inl ((le_of_sq_le_sq (s.width.trans h).le (by have := s.hL; positivity)).trans
      s.floor_width)
  exact Or.inr (s.width.trans h)

theorem width_one : w₀ ≤ 1 := by
  have hp : 0 < L := by linarith only [s.hL]
  rcases s.width_or with h|h
  · exact h.trans ((div_le_one hp).mpr (by linarith only [s.hL]))
  apply le_of_sq_le_sq _ zero_le_one
  rw [h, one_pow]
  exact (div_le_one hp).mpr (by linarith only [s.ν₁,s.hL])

theorem width_small (hν : ν ≤ 1/L) : w₀ ≤ 2/L := by
  have hp : 0 < L := by linarith only [s.hL]
  rcases s.width_or with h|h
  · exact h
  apply le_of_sq_le_sq _ (by positivity)
  rw [h,div_pow,sq L,← div_div]
  exact div_le_div_of_nonneg_right (hν.trans
    (div_le_div_of_nonneg_right (by norm_num) hp.le)) hp.le

theorem small_bound (h : w₀ ≤ 2/L) :
    w₀*ρ*tiltρ x ρ ≤ 2*(ρ/L) := by
  refine (mul_le_of_le_one_right (mul_nonneg s.pos.le s.ρ₀) (tiltρ_bound x ρ).2).trans ?_
  exact (mul_le_mul_of_nonneg_right h s.ρ₀).trans_eq (by ring)

theorem tiny_rate (h : ρ ≤ 1/L^2) :
    w₀*ρ*tiltρ x ρ ≤ 2*(ρ/L) := by
  rcases s.ρ₀.eq_or_lt with he|hp
  · simp [← he]
  have hl : 0 < L := by linarith only [s.hL]
  have h' : ρ ≤ 1/4 := h.trans (one_div_le_one_div_of_le (by norm_num)
    (by linarith only [s.hL,sq_nonneg (L-1)]))
  exact (mul_le_mul (mul_le_of_le_one_left hp.le s.width_one)
    (tiltρ_small s.hL hp h (s.small_score h')) (tiltρ_bound x ρ).1.le hp.le).trans_eq (by ring)

theorem large_nu (h : 1/T ≤ ν) :
    w₀*ρ*tiltρ x ρ ≤ 2*(ρ/L) + ν/T := by
  have ht : 1 ≤ T := by linarith only [s.hT]
  have ht' := zero_lt_one.trans_le ht
  have hl : 0 < L := by linarith only [s.hL]
  rcases s.width_or with h₁|h₁
  · exact (s.small_bound h₁).trans (le_add_of_nonneg_right (div_nonneg s.ν₀ ht'.le))
  have h₂ : T^2 ≤ ν*L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h hl.le)
    rw [one_div,inv_mul_eq_div,le_div_iff₀ ht',← pow_succ]
    exact (pow_le_pow_right₀ ht (by norm_num : (3:ℕ) ≤ 4)).trans s.pow
  have h₃ : w₀ ≤ ν/T := by
    have hn := (one_div_pos.mpr ht').trans_le h
    apply le_of_sq_le_sq _ (by positivity)
    rw [h₁,div_pow,div_le_div_iff₀ hl (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₂ hn.le]
  refine (mul_le_of_le_one_right (mul_nonneg s.pos.le s.ρ₀) (tiltρ_bound x ρ).2).trans ?_
  exact ((mul_le_of_le_one_right s.pos.le (show ρ ≤ 1 by linarith only [s.score',sq_nonneg x])).trans h₃).trans (le_add_of_nonneg_left
      (mul_nonneg (by norm_num) (div_nonneg s.ρ₀ hl.le)))

end InitialBump
end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. One initial summand of (67) -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory Matrix Slicing.Frame Clip
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {x m ρ w w₀ L T ν h d : ℝ}

def initialConstant := bumpConstant * (4+2^21/auxFactor)

theorem initialConstant_pos : 0 < initialConstant := by
  have := auxFactor_pos
  have := bumpConstant_pos
  unfold initialConstant
  positivity

theorem tilt_ball {n t : ℕ} (V : Rows n t) (v : Fin n → ℝ) (y : ℝ)
    (hR : 0 < quad (cov V) v) (hh : 0 < h) (hh' : h ≤ 1/100)
    (hν : ν ≤ 2^21*h) (hm : 19/10 ≤ m) (hm' : m ≤ 2)
    (hx : |x|/Real.sqrt ρ = |y|/Real.sqrt (quad (cov V) v)) :
    ν*(tiltρ x ρ)^2 ≤ (2^21/auxFactor) *
      b.ball V v (1-h) (m-h) (h*Real.sqrt (quad (cov V) v)) y := by
  have hp := auxFactor_pos
  refine le_trans (mul_le_mul_of_nonneg_right hν (sq_nonneg _)) ?_
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left
    (b.tiltρ_comp V v y hR hh hh' hm hm' hx) (by positivity))

namespace InitialBump
variable (s : InitialBump L T m ν ρ x w₀) {B : ℝ}
include s

theorem initial_value (hw : w₀ ≤ w) (hwt : w ≤ 1/(50*Real.sqrt T))
    (hB : 0 ≤ B)
    (hmid : 1/L < ν → ν < 1/T → 1/L^2 < ρ →
      ν*(tiltρ x ρ)^2 ≤ (2^21/auxFactor)*B) :
    w₀/w*b.bump 1 m w x ρ ≤ initialConstant*
      (ρ/L+(if 1/T ≤ ν then ν/T else 0)+B+1/L^100) := by
  have hl : 0 < L := by linarith only [s.hL]
  have ht : 0 < T := by linarith only [s.hT]
  have hρ := s.ρ₀
  have hn := s.ν₀
  have hp := auxFactor_pos
  let Z := if 1/T ≤ ν then ν/T else 0
  have hz : 0 ≤ Z := by unfold Z;split <;> positivity
  have hb : w₀*ρ*tiltρ x ρ ≤ 2*(ρ/L) + Z + (2^21/auxFactor)*B := by
    have hh : 0 ≤ (2^21/auxFactor)*B := by positivity
    have he := (le_add_of_nonneg_right (a:=2*(ρ/L)) hz).trans (le_add_of_nonneg_right hh)
    rcases le_or_gt ν (1/L) with h|h
    · exact (s.small_bound (s.width_small h)).trans he
    rcases le_or_gt (1/T) ν with ht|ht
    · rw [show Z = ν/T from ite_eq_left ht]
      exact (s.large_nu ht).trans (le_add_of_nonneg_right hh)
    rcases le_or_gt ρ (1/L^2) with h₁|h₁
    · exact (s.tiny_rate h₁).trans he
    rcases s.width_or with hw|hw
    · exact (s.small_bound hw).trans he
    have hρ' : ρ ≤ 1 := by linarith only [s.score',sq_nonneg x]
    exact (young_step hl hw hρ hρ' _).trans
      (add_le_add (by linarith only [hz,div_nonneg hρ hl.le]) (hmid h ht h₁))
  have h₂ := bumpConstant_ge
  have h₃ := bumpConstant_pos
  have ha : 0 ≤ 2^21/auxFactor := by positivity
  refine (s.initial b hw hwt).trans ?_
  change _ ≤ initialConstant * (ρ/L+Z+B+1/L^100)
  unfold initialConstant
  have h₄ : 0 ≤ 1/L^100 := by positivity
  have h₅ : 0 ≤ ρ/L := by positivity
  linarith only [mul_le_mul_of_nonneg_left hb h₃.le,
    mul_nonneg h₃.le (add_nonneg (add_nonneg h₅ hz) hB),
    mul_nonneg h₃.le hB, mul_nonneg h₃.le h₅, mul_nonneg h₃.le hz,
    mul_nonneg h₃.le (mul_nonneg ha (add_nonneg (add_nonneg h₅ hz) h₄)),
    mul_le_mul_of_nonneg_right h₂ h₄,h₄]

end InitialBump
end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. Collecting the coefficients in (67) -/
noncomputable section
namespace Slicing.Paper.Motion.Driver

def phiCoeff (C R : ℝ) : ℝ := 10^6*(68+68*C +
  Real.exp R*(40*initialConstant*(2104+4*C) + 10^8 + 336))

theorem phiCoeff_pos {C R : ℝ} (hc : 0 ≤ C) : 0 < phiCoeff C R := by
  have := initialConstant_pos
  unfold phiCoeff
  positivity

set_option maxHeartbeats 1200000 in
theorem phi_absorb {L T τ C R V M B G N Φ I W : ℝ}
    (hl : 1 ≤ L) (ht : 1 ≤ T) (hτ : 0 ≤ τ) (hc : 0 ≤ C)
    (hv : 0 ≤ V) (hb : 0 ≤ B) (hm : B ≤ M) (hg : 0 ≤ G) (hn : 0 ≤ N)
    (hI : I ≤ 40*initialConstant*(V+T*((3+4*C)*(M/L)+2100*G)))
    (hw : W ≤ Real.exp R*(I+10^8*T*G+48*(6*N+B/L^100)))
    (hΦ : Φ ≤ 10^6*τ*(V+(M+N)/L^150+W+T/L*((1+4*C)*M+(32+32*C)*(M+N))))
    (hs : phiCoeff C R*τ*T ≤ 1/10000) :
    Φ ≤ phiCoeff C R*τ*V + 1/10000*(M/L+G+N) := by
  have hM := hb.trans hm
  have hl' := zero_lt_one.trans_le hl
  have ht' := zero_lt_one.trans_le ht
  have hC := initialConstant_pos
  let F := M/L+G+N
  have hm' : 0 ≤ M/L := by positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let Z := V+T*F
  have h₁ : T*(M/L) ≤ Z := by
    exact (mul_le_mul_of_nonneg_left (show M/L ≤ F by dsimp [F]; linarith only [hg,hn])
      ht'.le).trans (le_add_of_nonneg_left hv)
  have h₂ : T*G ≤ Z := by
    exact (mul_le_mul_of_nonneg_left (show G ≤ F by dsimp [F]; linarith only [hm',hn])
      ht'.le).trans (le_add_of_nonneg_left hv)
  have h₃ : F ≤ Z := (le_mul_of_one_le_left hF ht).trans (le_add_of_nonneg_left hv)
  have h₄ : N ≤ Z := (show N ≤ F by dsimp [F];linarith only [hg,hm']).trans h₃
  have h₅ : V ≤ Z := le_add_of_nonneg_right (by positivity)
  have h₆ : B/L^100 ≤ Z :=
    (div_le_div₀ hM hm hl' (le_self_pow₀ hl (by norm_num : (100 : ℕ) ≠ 0))).trans
      ((le_mul_of_one_le_left hm' ht).trans h₁)
  have h₇ : (M+N)/L ≤ F := by
    rw [add_div]
    dsimp [F]
    linarith only [div_le_self hn hl,hg]
  have h₈ : (M+N)/L^150 ≤ Z := (div_le_div_of_nonneg_left (by positivity)
    hl' (le_self_pow₀ hl (by norm_num : (150 : ℕ) ≠ 0))).trans (h₇.trans h₃)
  have h₉ : T*((M+N)/L) ≤ Z :=
    (mul_le_mul_of_nonneg_left h₇ ht'.le).trans (le_add_of_nonneg_left hv)
  have hi : I ≤ 40*initialConstant*((2104+4*C)*Z) := by
    refine hI.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith only [h₅,h₁,h₂,mul_le_mul_of_nonneg_left h₁ hc]
  have hw' : W ≤ Real.exp R*((40*initialConstant*(2104+4*C)+10^8+336)*Z) := by
    refine hw.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    linarith only [hi,h₂,h₄,h₆]
  have hx : T/L*((1+4*C)*M+(32+32*C)*(M+N)) ≤ (65+68*C)*Z := by
    rw [show T/L*((1+4*C)*M+(32+32*C)*(M+N)) =
        (1+4*C)*(T*(M/L))+(32+32*C)*(T*((M+N)/L)) by ring]
    linarith only [h₁,h₉,mul_le_mul_of_nonneg_left h₁ hc,
      mul_le_mul_of_nonneg_left h₉ hc,hv.trans h₅,mul_nonneg hc (hv.trans h₅)]
  refine hΦ.trans (le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs hF)))
  rw [mul_assoc _ T F,← mul_add]
  change _ ≤ phiCoeff C R*τ*Z
  unfold phiCoeff
  rw [show ∀ z : ℝ, 10^6*z*τ*Z = 10^6*τ*(z*Z) by intro z; ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [h₅,h₈,hw',hx,hv.trans h₅]

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. The small-score term of (71) from the final displacement (24) -/
noncomputable section
namespace Slicing.Paper.Height.Input.Optimal
open Finset Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {C d : ℝ}

theorem small_targets (h : x.Optimal S) (hf : s.finalRange = true)
    (hr : s.q.Rows s.rows s.c₁ C d) (I : Finset (Fin k))
    (ho : I ⊆ s.q.ordinary) (hs : ∀ j ∈ I, |x.μ j| ≤ s.c₁*s.target j/2) :
    (∑ j ∈ I, (s.target j)^2/x.l2 S j) ≤ (4/s.c₁^2)*
      (8*(w.E + s.B' (x.D+x.Y) S) + (4/x.c)*(s.d.T/s.d.a)*x.derivative S) := by
  have hc := hr.constants.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.eq24 hf) (by positivity : 0 ≤ 4/s.c₁^2))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun j _ _ =>
      div_nonneg (sq_nonneg _) (h.l2_pos j).le)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hh := hs j hj
  have hg : s.c₁*s.target j ≤ |s.d.ell j| := (hr.ordinary_target (ho hj)).2
  have hμ : x.μ j - s.d.v j ⬝ᵥ x.origin = s.d.ell j := by
    simp only [Input.μ,w.g_eq,origin,dotProduct_add,show s.data.d.v = s.d.v from rfl,show s.data.d.ell = s.d.ell from rfl]
    ring
  have ht : 0 < s.target j := (hr.ordinary_target (ho hj)).1
  have ha := abs_sub (x.μ j) (s.d.v j ⬝ᵥ x.origin)
  rw [hμ] at ha
  have hb : s.c₁*s.target j ≤ 2*|s.d.v j ⬝ᵥ x.origin| := by linarith only [ha,hg,hh]
  have h₂ := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,mul_pow,sq_abs] at h₂
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (h.l2_pos j).le
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  simpa only [origin,show (2:ℝ)^2=4 by norm_num] using h₂

end Slicing.Paper.Height.Input.Optimal
end
end

@[expose] public section

/-! # §11 (71). Summable terms shared by both ranges -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion Motion.Bump Motion.Run
open scoped Classical
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t} {i : Fin k}
    {p : Params s.data} {K C R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : Driver P} {I : Finset (Fin k)}

open Correction.Dyadic

theorem pi_age_nn : 0 ≤ ageConst := by
  have hr₀ : 1 < (2:ℝ)^(1/204:ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have := sub_pos.mpr hr₀
  unfold ageConst
  positivity

theorem pi_energy (h : x.Optimal S) :
    s.d.p*((∑ i, x.origin i^2) + S.trace) ≤ 2*(w.E+s.B' (x.D+x.Y) S) := by
  have hz : (∑ i, x.origin i^2) ≤
      2*((∑ i, w.Dstar i^2) + ∑ i, ((x.D+x.Y) i)^2) := by
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [origin,Pi.add_apply]
    linarith only [sq_nonneg (w.Dstar i-(x.D+x.Y) i)]
  rw [Move.E,MaxInput.B']
  change _ ≤ 2*(s.d.p*(∑ i, w.Dstar i^2) + _)
  linarith only [mul_le_mul_of_nonneg_left hz s.d.p_pos.le,s.q.bn,
    mul_nonneg s.d.p_pos.le h.psd.trace_nonneg]

theorem pi_targets (h : x.Optimal S) (hr : s.q.Rows s.rows s.c₁ C 1)
    (hf : s.finalRange = true) (hi : I ⊆ piRows (L N) (T N) s.q.ordinary s.q.rowRatio true) :
    (s.d.a/T N)*(∑ i ∈ I, x.piTarget S i) ≤
      32*s.d.a*(w.E+s.B' (x.D+x.Y) S) + 16*(1/x.c)*x.derivative S := by
  let J := I.filter fun i => |x.μ i| ≤ s.c₁*s.target i/2
  have ho : J ⊆ s.q.ordinary := fun i h => (mem_filter.mp (hi (mem_filter.mp h).1)).1
  have hc := hr.constants.1
  have ht := s.q.tp
  have ha : 0 < s.d.a := x.ha
  have hu : (∑ i ∈ I, x.piTarget S i) = s.c₁^2*(∑ i ∈ J, (s.target i)^2/x.l2 S i) := by
    unfold piTarget
    rw [← sum_filter,mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [piRatio,div_pow,Real.sq_sqrt (h.l2_pos i).le,mul_pow,mul_div_assoc]
  rw [hu]
  have hb := h.small_targets hf hr J ho (fun i h => (mem_filter.mp h).2)
  rw [s.hT] at hb
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
    (by positivity : 0 ≤ s.d.a/T N)).trans ?_
  have hE : 0 ≤ w.E+s.B' (x.D+x.Y) S := add_nonneg
    (mul_nonneg s.d.p_pos.le (sum_nonneg fun _ _ => sq_nonneg _)) (s.q.bn.trans h.B'_ge)
  have hc' := x.hc
  calc
    _ = 32*(s.d.a/T N)*(w.E+s.B' (x.D+x.Y) S) + 16*(1/x.c)*x.derivative S := by
      field_simp
      <;> ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_self ha.le s.q.tg) (by norm_num)) hE) le_rfl

variable {o : OrderData N n k} {J : Finset (Fin n)}

theorem pi_frame_low (h : x.Optimal S) (r : PenaltyFrame s o J C)
    (ha : 1/s.d.L ≤ s.d.a)
    (hi : I ⊆ piRows (L N) (T N) s.q.ordinary s.q.rowRatio true)
    (hlo : ∀ i ∈ I, s.q.rowRatio i < T N^50/L N) :
    8*(∑ i ∈ I, x.piFrame S i)/T N^60 ≤
      64*(C/s.c₁^2)*s.d.a*(w.E+s.B' (x.D+x.Y) S) := by
  obtain ⟨_,hr⟩ := r.rows
  have hc := hr.constants.1
  have hC := r.prep.pos
  have hl := o.lp
  have ht := o.tp
  have he : (∑ i ∈ I, x.piFrame S i) =
      (∑ i ∈ I, ((s.d.v i ⬝ᵥ x.origin)^2+quad S (s.d.v i))/(s.target i)^2)/s.c₁^2 := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by rw [piFrame,mul_pow]; ring
  rw [he]
  rw [s.hL] at ha
  have h₀ := r.lower hi hlo x.origin h.psd
  have h₁ := mul_le_mul_of_nonneg_left (pi_energy h) (show 0 ≤ 4*C*(T N^50/L N) by positivity)
  have h₂ := h₀.trans (le_trans (le_of_eq (by ring)) h₁)
  have hE : 0 ≤ w.E+s.B' (x.D+x.Y) S := add_nonneg
    (mul_nonneg s.d.p_pos.le (sum_nonneg fun _ _ => sq_nonneg _)) (s.q.bn.trans h.B'_ge)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h₂ (sq_nonneg s.c₁)) (by norm_num : (0:ℝ) ≤ 8))
      (by positivity : 0 ≤ T N^60)).trans ?_
  have h₃ : 1/L N/T N^10 ≤ s.d.a := (div_le_self (by positivity) (one_le_pow₀ s.q.tg)).trans ha
  exact le_trans (le_of_eq (by field_simp; ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ 64*(C/s.c₁^2))) hE)

theorem pi_frame_upper (h : x.Optimal S) (r : PenaltyFrame s o J C)
    (hi : I ⊆ piRows (L N) (T N) s.q.ordinary s.q.rowRatio true)
    (hhi : ∀ i ∈ I, T N^50/L N ≤ s.q.rowRatio i) :
    (∑ i ∈ I, piB (L N) (T N) s.d.a (s.q.rowRatio i) * x.piFrame S i) ≤
      32*ageConst*(C/s.c₁^2)*s.d.a*(w.E+s.B' (x.D+x.Y) S) := by
  have hC := r.prep.pos
  have ha := r.apos
  have hA := pi_age_nn
  have he : (∑ i ∈ I, piB (L N) (T N) s.d.a (s.q.rowRatio i) * x.piFrame S i) =
      (∑ i ∈ I, piB (L N) (T N) s.d.a (s.q.rowRatio i) *
      (((s.d.v i ⬝ᵥ x.origin)^2+quad S (s.d.v i))/(s.target i)^2))/s.c₁^2 := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by rw [piFrame,mul_pow]; ring
  rw [he]
  have h₀ := r.upper hi hhi x.origin h.psd
  have h₁ := mul_le_mul_of_nonneg_left (pi_energy h) (show 0 ≤ 16*C*ageConst*s.d.a by positivity)
  have h₂ := h₀.trans (le_trans (le_of_eq (by ring)) h₁)
  exact (div_le_div_of_nonneg_right h₂ (sq_nonneg s.c₁)).trans_eq (by ring)

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §11. Use one adaptive run in (27) and (66) -/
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

theorem LateClip.shorten (c : LateClip x p K j) {l : ℕ} (hl : l ≤ j) :
    LateClip x p K l :=
  { c with steps := (Nat.cast_le.mpr hl).trans c.steps }

namespace Blocks
variable (b : x.Blocks S U) (q : Run s.d U x.origin w.F₀ x.height 0)

theorem gap_nn (h : x.Optimal S) (c : LateClip x p K q.j) (ξ : q.α → Fin t → ℝ) :
    0 ≤ x.upperGap q.a U q.μ (b.output q ξ) := by
  have hb := b.box (ξ:=ξ) q.trip c.eq22 c.Y c.sc.scale_ge
  unfold upperGap
  apply setIntegral_nonneg (measurableSet_eq_fun q.my measurable_const)
  intro ω hω
  change q.a.y ω = x.height at hω
  apply s.d.gap_nonneg
  obtain ⟨y,lists,hy,hJ,_⟩ := q.trip.rates ω
  rw [atExit,hω,b.whole,← hJ]
  exact ⟨hb ω,h.jump_caps lists hy c.steps c.gamma c.a c.sc.scale_ge⟩

theorem count_gain :
    0 ≤ (∫ ω, q.a.N ω ∂q.μ) ∧ 5*(∫ ω, q.a.N ω ∂q.μ) ≤ q.gain := by
  refine ⟨integral_nonneg q.counts,?_⟩
  rw [← integral_const_mul]
  exact integral_mono (q.iN.const_mul 5) q.iG q.five

theorem joint {γ : ℝ} (h : x.Optimal S) (h23 : w.Eq23 γ s.d.gap)
    (d : Driver P) (A B : Listed s.d w.F₀) (ha : A.Prescribed U x.origin)
    (hb : B.Auxiliary U x.origin) (hl : 10^6 ≤ s.d.L)
    (c : LateClip x p K (A.S.image A.H ∪ B.S.image B.H).card) :
    ∃ q : Run s.d U x.origin w.F₀ x.height 0,
      q.j ≤ (A.S.image A.H ∪ B.S.image B.H).card ∧
      Run.Generated d q ∧ q.Final d ∧ LateClip x p K q.j ∧
      0 ≤ (∫ ω, q.a.N ω ∂q.μ) ∧ 5*(∫ ω, q.a.N ω ∂q.μ) ≤ q.gain ∧
      A.auxMass B d U x.origin x.height ≤ 2100*q.gain ∧
      startFactor/(8*2100)*(∑ i ∈ A.S, A.H i) ≤ q.gain ∧
      ∃ ξ J, Tracks s.d U x.origin w.F₀ x.height q.μ q.a 0 q.j ξ J ∧
      0 ≤ x.upperGap q.a U q.μ (b.output q ξ) ∧ x.ExitEstimate (b.loss27 q γ ξ) := by
  obtain ⟨q,hj,hs,hg,hr,hf⟩ := A.together B d hl ha hb
    (show 3/2 ≤ x.height by linarith only [x.height_bounds.1]) x.height_bounds.2.le
  obtain ⟨ξ,J,ht,he⟩ := b.eq27_exists q h (c.shorten hj) h23 hf
  exact ⟨q,hj,hr,hf,c.shorten hj,(count_gain q).1,(count_gain q).2,hs,hg,ξ,J,ht,
    b.gap_nn q h (c.shorten hj) ξ,he⟩

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §11. Instantiate (22)–(27) with the outgoing test and input budget -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}


theorem late_clip {C K : ℝ} (a : s.Baseline C 1) (nz : Nonempty (Fin n))
    (hB : s.data.d.betaPlus ≤ s.q.B) (hb : 0 < s.q.B) (hc : 385 ≤ s.d.Cf*s.d.T)
    (hC : 1+4*C ≤ s.d.L) (hP : P.Scale K s.d.L) (hd : P.drad = 1)
    (hΓ : s.d.L^200 ≤ s.d.Γ) (hΛ : s.d.L^200 ≤ 9*s.d.p*s.d.r)
    {j : ℕ} (hj : (j:ℝ) ≤ s.d.L) :
    x.input.LateClip P K j := by
  refine ⟨nz,⟨C,a.rows,hC⟩,?_,a.eq22 w hB hc hb P.ha,h.lower,hP,rfl,?_,hΓ,hj,
    ?_,s.hL,hΛ,a.hr',?_,a.hn,a.norm,?_⟩
  · rw [s.hE]
    exact MaxInput.exception_bound (.inr hB)
  · change P.c/P.drad^2 = P.c
    rw [hd,one_pow,div_one]
  · exact_mod_cast a.hN
  · intro i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x.Y i).trans x.small
  · rw [a.ε,inv_pow,one_div]

theorem eps_small {C : ℝ} (a : s.Baseline C 1) (hp : s.d.p ≤ N) :
    s.d.p*s.d.ε^2 ≤ 1/100 := by
  have hN : 100 ≤ (N:ℝ) := by exact_mod_cast a.hN
  have hn : 0 < (N:ℝ) := by linarith
  rw [a.ε,← pow_mul,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ ≤ (N:ℝ)*N := mul_le_mul hp hN (by norm_num) hn.le
    _ ≤ _ := by
      rw [one_mul,← sq]
      exact pow_le_pow_right₀ (by linarith only [hN]) (by norm_num)

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11. Cardinality of the frozen and Π rows at a late input -/
noncomputable section
namespace Slicing.Paper.Groups
open Finset
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {q : Groups N k ι} {C d c₁ : ℝ}
    {x : RowData n k}

theorem recent_size (hr : q.Rows x c₁ C d) (hl : q.lateStart ≤ q.now)
    (hb : q.UnitBirths) (hC : C ≤ L N^2) (i : ι) (hi : i ∈ q.recentLabels) :
    q.size i ≤ L N^2*(q.G i).birth.B/q.h i := by
  obtain ⟨hi',hy⟩ := mem_filter.mp hi
  have hp : q.phaseOne i = false := by
    by_contra! h
    exact hy (q.first_old i hi' (by simpa using h) hl).1
  rcases (q.level_bounds i hi').1.eq_or_lt with hh|hh
  · rw [← hh,div_one]
    exact hb i hi' hy hp hh.symm
  have hnn : 0 ≤ (q.G i).birth.B := by
    rw [q.budgets i hi']
    exact q.budget_nn _ (by have := q.born i hi'; omega)
  exact ((hr.eq1 i hi').count hh).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hnn) (zero_le_one.trans hh.le))

theorem ratio_card (hr : q.Rows x c₁ C d) (hl : q.lateStart ≤ q.now)
    (hb : q.UnitBirths) (hC : C ≤ L N^2) (I : Finset (Fin k))
    (ho : I ⊆ q.ordinary) (hf : ∀ j ∈ I, 1/L N^8 ≤ q.rowRatio j) :
    (I.card:ℝ) ≤ L N^12*q.B := by
  have hp := q.pp
  have ht : 1 < L N := by linarith only [q.ht,q.hcube,le_self_pow₀ q.tg (by norm_num : (3:ℕ) ≠ 0)]
  have hL := zero_lt_one.trans ht
  let R := q.recentLabels.biUnion fun i => (q.G i).rows
  have sub : I ⊆ R := by
    intro j hj
    obtain ⟨i,hi,hj'⟩ := mem_biUnion.mp (ho hj)
    refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,?_⟩,hj'⟩
    intro hold
    have h₁ := hf j hj
    rw [q.rowRatio_eq hr hi hj',(le_div_iff₀ hp)] at h₁
    have he : ({i} : Finset ι) ⊆ q.eligible := by
      rw [q.eligible_late hl]
      exact singleton_subset_iff.mpr hi
    have h₂ := q.old_weights he (fun l hh => (mem_singleton.mp hh).symm ▸ hold)
    rw [sum_singleton] at h₂
    rw [div_mul_eq_mul_div,one_mul] at h₁
    exact (div_lt_div_of_pos_left hp (by positivity)
      (pow_lt_pow_right₀ ht (by decide : (8:ℕ) < 20))).not_ge (h₁.trans h₂)
  have hdis : (↑q.recentLabels : Set ι).PairwiseDisjoint (fun i => (q.G i).rows) :=
    fun i hi j hj hn => hr.disjoint i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hn
  have hrn (j) (hj : j ∈ R) : 0 ≤ q.rowRatio j := by
    obtain ⟨i,hi,hj'⟩ := mem_biUnion.mp hj
    have hi' := (mem_filter.mp hi).1
    rw [q.rowRatio_eq hr hi' hj']
    exact div_nonneg (q.weight_pos i hi').le hp.le
  have hsum : (∑ j ∈ R, q.rowRatio j) ≤ L N^4*q.B := by
    unfold R
    rw [sum_biUnion hdis]
    refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_))
      (q.recent_weight_sum hl (recent_size hr hl hb hC))
    rw [sum_congr rfl (fun j hj => q.rowRatio_eq hr (mem_filter.mp hi).1 hj)]
    simp only [sum_const,nsmul_eq_mul,size]
  have h := ((sum_le_sum hf).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => hrn j hj))).trans hsum
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

end Slicing.Paper.Groups
end
end

@[expose] public section

/-! # §11. Both penalty lists have cardinality at most L^12 B -/
noncomputable section
namespace Slicing.Paper.MaxInput
open Finset
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {C d : ℝ}

private theorem threshold {L p w t g a : ℝ} (hl : 1 ≤ L) (hp : 0 < p)
    (hw : 0 < w) (ha : 0 < a) (hc : 0 < C) (hc' : C ≤ L*a)
    (ht : 1/Real.sqrt w ≤ C*t) (hg : a*t ≤ |g|) (he : p*g^2 ≤ L^5) :
    1/L^8 ≤ w/p := by
  have hL := zero_lt_one.trans_le hl
  have ht₀ := (one_div_pos.mpr (Real.sqrt_pos.mpr hw)).trans_le ht
  have ht₁ : 0 < t := pos_of_mul_pos_right ht₀ hc.le
  have h₀ := ht.trans ((mul_le_mul_of_nonneg_right hc' ht₁.le).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hg hL.le)))
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 2
  rw [div_pow,one_pow,Real.sq_sqrt hw.le,mul_pow,sq_abs] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
  rw [← mul_div_assoc,mul_one,mul_left_comm p] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left he (sq_nonneg L))
  rw [← pow_add] at h₃
  rw [div_le_div_iff₀ (by positivity) hp,one_mul,mul_comm w]
  exact (div_le_iff₀ hw).mp (h₃.trans (pow_le_pow_right₀ hl (by norm_num)))

theorem frozen_card (hr : s.q.Rows s.rows s.c₁ C d) (hl : s.late = true)
    (hb : s.q.UnitBirths) (hC : C ≤ s.d.L^2) (hc : C ≤ s.d.L*s.c₁) :
    (s.d.frozenI.card:ℝ) ≤ s.d.L^12*s.q.B := by
  rw [s.hL] at hC ⊢
  refine Groups.ratio_card hr (s.late_iff.mp hl) hb hC _ (by
    rw [s.frozenI_eq]; exact filter_subset _ _) ?_
  intro j hj
  have he := ((s.d.mem_frozenI j).mp hj).2
  rw [s.frozenI_eq] at hj
  obtain ⟨i,hi,hj'⟩ := mem_biUnion.mp (mem_filter.mp hj).1
  rw [s.q.rowRatio_eq hr hi hj',← s.hp,← s.hL]
  exact threshold s.d.L_ge s.d.p_pos (s.q.weight_pos i hi)
    hr.constants.1 hr.constants.2 hc ((hr.eq1 i hi).target j hj') ((hr.eq1 i hi).gap j hj') he

theorem pi_card (hr : s.q.Rows s.rows s.c₁ C d) (hl : s.late = true)
    (hb : s.q.UnitBirths) (hC : C ≤ s.d.L^2) :
    ((piRows s.d.L s.d.T s.q.ordinary s.q.rowRatio s.finalRange).card:ℝ) ≤ s.d.L^12*s.q.B := by
  rw [s.hL] at hC ⊢
  cases h : s.finalRange
  · simp only [piRows, Bool.false_eq_true,ite_false,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) s.q.bn
  simp only [piRows,ite_true]
  refine Groups.ratio_card hr (s.late_iff.mp hl) hb hC _ (filter_subset _ _) ?_
  intro j hj
  have hT : s.d.T ≤ L N := by
    rw [s.hT]
    exact (le_self_pow₀ s.q.tg (by norm_num : (3:ℕ) ≠ 0)).trans s.q.hcube
  have hL := zero_lt_one.trans_le s.q.hl
  have ht := s.T_pos
  exact le_trans (one_div_le_one_div_of_le (by positivity : 0 < L N*s.d.T)
    ((mul_le_mul_of_nonneg_left hT hL.le).trans (by
      rw [← sq]; exact pow_le_pow_right₀ s.q.hl (by norm_num : (2:ℕ) ≤ 8))))
    (mem_filter.mp hj).2.1

end Slicing.Paper.MaxInput
end
end

@[expose] public section

/-! # §11. Common assumptions for (27), (66) and the lower exit -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Frame Clip Motion
open scoped Classical
variable {N n k : ℕ} {ι : Type*}

structure MaxInput.ExitReady (s : MaxInput N n k ι) (P : Height.Params s.data) (C K : ℝ) : Prop where
  base : s.Baseline C 1
  budget : s.data.d.betaPlus ≤ s.q.B
  positive : 0 < s.q.B
  coeff : 385 ≤ s.d.Cf*s.d.T
  width : 1+4*C ≤ s.d.L
  scale : P.Scale K s.d.L
  drad : P.drad = 1
  gamma : s.d.L^200 ≤ s.d.Γ
  lambda : s.d.L^200 ≤ 9*s.d.p*s.d.r
  unit : ∀ j, ∑ i, (s.d.v j i)^2 = 1
  large : 10^8 ≤ s.d.L
  logs : s.d.T^20 ≤ s.d.L
  eps : s.d.p*s.d.ε^2*s.d.L^8 ≤ 1
  births : s.q.UnitBirths
  late : s.late = true
  col : s.AuxColumn
  lower : C ≤ s.d.L*s.c₁

end Slicing.Paper
end
end

@[expose] public section

/-! # §11 (71). Terminal clipping and finite-cardinality remainders -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion Motion.Bump Motion.Run
open scoped Classical
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t} {i : Fin k}
    {p : Params s.data} {K C R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : Driver P} {I : Finset (Fin k)}


theorem pi_remainders (h : x.Optimal S) (e : s.ExitReady p C K)
    (he : (s.d.E.card:ℝ) ≤ s.q.B)
    (hf : s.finalRange = true) (hi : I ⊆ piRows (L N) (T N) s.q.ordinary s.q.rowRatio true) :
    (∑ i ∈ I, x.rho S i) ≤ L N*(w.E+s.B' (x.D+x.Y) S) ∧
      (I.card:ℝ) ≤ L N^12*(w.E+s.B' (x.D+x.Y) S) := by
  have hr := e.base.rows
  have hC := hr.constants.2
  have hE : 0 ≤ w.E := mul_nonneg s.d.p_pos.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hB := h.B'_ge.trans (le_add_of_nonneg_left hE)
  have h₀ := s.q.bn.trans hB
  constructor
  · have h₁ := h.rho_bound hr zero_le_one he
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ =>
      show 0 ≤ x.rho S i from div_nonneg (quad_nn h.psd _) (h.l2_pos i).le)).trans
      (h₁.trans (mul_le_mul_of_nonneg_right ?_ h₀))
    rw [← s.hL]
    linarith only [e.width]
  have hc' : C ≤ s.d.L^2 := (show C ≤ s.d.L by linarith only [e.width,hC]).trans
    (le_self_pow₀ s.d.L_ge (by decide))
  have h₁ := s.pi_card hr e.late e.births hc'
  rw [s.hL,s.hT,hf] at h₁
  exact ((Nat.cast_le.mpr (card_le_card hi)).trans h₁).trans
    (mul_le_mul_of_nonneg_left hB (by positivity))

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §11. Summing all starting widths of (67) on one row -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory Bump Finset
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {x m ρ L T ν B : ℝ}

theorem InitialBump.starting (s : InitialBump L T m ν ρ x (width₀ L ν))
    (hB : 0 ≤ B)
    (hmid : 1/L < ν → ν < 1/T → 1/L^2 < ρ →
      ν*(tiltρ x ρ)^2 ≤ (2^21/auxFactor)*B) :
    (∑ i ∈ range (lastWidth L T ν + 1),
      ((2:ℝ)^i)⁻¹*b.bump 1 m (2^i*width₀ L ν) x ρ) ≤
    40*initialConstant*(T*(ρ/L) + (if 1/T ≤ ν then ν else 0) + T*B + T*(1/L^100)) := by
  have hl : 0 < L := by linarith only [s.hL]
  have ht : 0 < T := by linarith only [s.hT]
  have h₀ := s.pos
  have hν := s.ν₀
  have hρ := s.ρ₀
  have hC := initialConstant_pos
  have h (i : ℕ) (hi : i ∈ range (lastWidth L T ν + 1)) :
      ((2:ℝ)^i)⁻¹*b.bump 1 m (2^i*width₀ L ν) x ρ ≤
        initialConstant*(ρ/L+(if 1/T ≤ ν then ν/T else 0)+B+1/L^100) := by
    rw [show ((2:ℝ)^i)⁻¹ = width₀ L ν / (2^i*width₀ L ν) by field_simp]
    refine s.initial_value b (le_mul_of_one_le_left h₀.le (one_le_pow₀ (by norm_num)))
      (le_trans ?_ (width_range s.hT s.pow s.ν₁).2) hB hmid
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (Nat.le_of_lt_succ (mem_range.mp hi))) h₀.le
  refine (sum_le_sum h).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (width_count s.hT s.pow s.ν₁ s.ht)
    (by split <;> positivity)).trans_eq ?_
  split <;> field_simp <;> ring

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §11. The positive mixture for (67), and its first effective width -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {w x q r a y m z δ σ τ : ℝ}
variable {k n : ℕ} {T R ε : ℝ} {U V : ℝ → ℝ}

def sample (w : ℝ) (k : ℕ) (U : ℝ → ℝ) :=
  ∑ i ∈ range (k+1), ((2:ℝ)^i)⁻¹ * U (2^i*w)

theorem sample_mix (hw : 0 < w) (k : ℕ) : Mix (sample w k) :=
  Mix.sum (range (k+1)) (p:=fun f i => ((2:ℝ)^i)⁻¹ * f (2^i*w))
    (fun _ _ => .mul (by positivity) (.one (by positivity)))

theorem sample_sub (w : ℝ) (k : ℕ) (V U : ℝ → ℝ) :
    sample w k V - sample w k U =
      ∑ i ∈ range (k+1), ((2:ℝ)^i)⁻¹ * (V (2^i*w)-U (2^i*w)) := by
  simp only [sample,mul_sub,sum_sub_distrib]

theorem sample_limit (k : ℕ) : (∑ i ∈ range (k+1), ((2:ℝ)^i)⁻¹) ≤ 2 := by
  have he : (∑ i ∈ range (k+1), ((2:ℝ)^i)⁻¹) = 2 - ((2:ℝ)^k)⁻¹ := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [sum_range_succ,ih,pow_succ];ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem Steps.sample_nn (hs : Steps x y R δ U V) (hw : 0 < w) (k : ℕ) : 0 ≤ sample w k U :=
  (sample_mix hw k).nn fun _ hi => (hs.bounds hi).1

theorem Steps.sample_le (hs : Steps x y R δ U V) (hw : 0 < w) (k : ℕ) : sample w k V ≤ 2 := by
  refine ((sample_mix hw k).le (g:=fun _ => 1) (fun _ hi => (hs.bounds hi).2.2.2)).trans ?_
  simpa only [sample,mul_one] using sample_limit k

theorem Steps.sample_down (hs : Steps x y R δ U V) (hw : 0 < w)
    (hx : |x| ≤ w) (k : ℕ) : sample w k V ≤ sample w k U := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_nonpos.mp
    (hs.down (by positivity) (hx.trans ?_))) (by positivity)
  exact le_mul_of_one_le_left hw.le (one_le_pow₀ (by norm_num))

theorem Steps.sample_low (hs : Steps x y R δ U V) (hw : 0 < w)
    (hx : |x| ≤ 2^n*w) (hz : y*Real.sqrt R ≤ |x|) (hn : n ≤ k) :
    ((2:ℝ)^n)⁻¹*(1/100) ≤ sample w k U := by
  refine (mul_le_mul_of_nonneg_left (hs.lower (by positivity) hx (hz.trans hx))
    (by positivity : 0 ≤ ((2:ℝ)^n)⁻¹)).trans ?_
  exact single_le_sum (f:=fun i => ((2:ℝ)^i)⁻¹ * U (2^i*w))
    (fun _ _ => mul_nonneg (by positivity) (hs.bounds (by positivity)).1)
    (mem_range.mpr (Nat.lt_succ_of_le hn))

theorem find_width (hw : 0 < w) (hx : w < |x|) (hu : |x| ≤ 2^k*w) :
    ∃ n ≤ k, |x| ≤ 2^n*w ∧ (2:ℝ)^n*w ≤ 2*|x| := by
  have hp : ∃ n : ℕ, |x| ≤ 2^n*w := ⟨k,hu⟩
  let n := Nat.find hp
  refine ⟨n,Nat.find_min' hp hu,Nat.find_spec hp,?_⟩
  have h₀ : n ≠ 0 := by
    intro hz
    have he : |x| ≤ 2^n*w := Nat.find_spec hp
    rw [hz,pow_zero,one_mul] at he
    exact hx.not_ge he
  have he : 2^(n-1)*w < |x| := lt_of_not_ge (Nat.find_min hp (show n-1 < n by omega))
  conv_lhs => rw [show n = n-1+1 by omega,pow_succ]
  linarith only [he]

theorem prefix_square (n : ℕ) : (n:ℝ)^2 ≤ 2*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : n < 3
    · interval_cases n <;> norm_num
    rw [Nat.cast_succ,pow_succ (2:ℝ) n]
    have hp : (3:ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
    nlinarith only [ih,hp,sq_nonneg ((n:ℝ)-3)]

end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11 (67). The terminal bound on the full frozen set -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}

def profile (X : Fin n → ℝ) (i : Fin k) :=
  Bump.phi (x.startWidth i) (x.lastIndex i) (x.terminalScore X i)
def delta (Z X : Fin n → ℝ) (i : Fin k) := (x.terminalScore Z i - x.terminalScore X i)^2

theorem phi_total (Z X : Fin n → ℝ) (ha : s.active)
    (hp : s.d.p*s.d.ε^2 ≤ 1/100) (hl : 10^8 ≤ s.d.L) (ht : s.d.T^4 ≤ s.d.L) :
    s.Phi (s.x+Z) ≤ 10^6*s.τ*(x.V +
      s.d.L^40*(∑ i ∈ x.smallNu, x.delta Z X i) +
      (∑ i ∈ x.smallNu, x.profile X i) + s.d.T/s.d.L*
      ((∑ i ∈ x.smallNu, x.input.rho x.U i) +
        (∑ i ∈ x.smallNu, x.delta Z x.input.origin i))) := by
  rw [s.Phi_active ha.1 ha.2]
  let F := fun i => if (L N)^(-5/2:ℝ) ≤ x.nu i then min 1 (x.nu i) else 0
  have hV : x.V = ∑ i ∈ s.d.frozenI, F i := by rw [V,sum_filter]
  let G := fun i => s.d.L^40*x.delta Z X i + x.profile X i +
    s.d.T/s.d.L*(x.input.rho x.U i + x.delta Z x.input.origin i)
  have ht₀ := s.ht
  have hl₀ : 0 < s.d.L := by linarith
  have he : (∑ i ∈ s.d.frozenI, 10^6*s.τ*(F i + if x.nu i < 1 then G i else 0)) =
      10^6*s.τ*(x.V + s.d.L^40*(∑ i ∈ x.smallNu, x.delta Z X i) +
      (∑ i ∈ x.smallNu, x.profile X i) + s.d.T/s.d.L*
      ((∑ i ∈ x.smallNu, x.input.rho x.U i) +
        (∑ i ∈ x.smallNu, x.delta Z x.input.origin i))) := by
    rw [← mul_sum,sum_add_distrib,← hV,← sum_filter]
    simp only [G,smallNu,sum_add_distrib,← mul_sum,add_assoc]
  rw [← he]
  apply sum_le_sum
  intro i _
  change phiSummand s.d.L s.d.p s.d.ε s.τ (s.d.ell i + s.d.v i ⬝ᵥ Z) ≤ _
  by_cases hi : x.nu i < 1
  · have hrow := x.phi_row Z X hi hp hl ht
    rw [show s.d.L^(-5/2:ℝ) = (L N)^(-5/2:ℝ) by rw [s.hL]] at hrow
    simpa only [F,G,ite_eq_left hi,delta,profile,min_eq_right hi.le,add_assoc] using hrow
  have hi' := le_of_not_gt hi
  have hn : (L N)^(-5/2:ℝ) ≤ x.nu i :=
    (Real.rpow_le_one_of_one_le_of_nonpos s.q.hl (by norm_num : (-5/2:ℝ) ≤ 0)).trans hi'
  rw [ite_eq_right hi,add_zero,show F i = 1 by simp only [F,ite_eq_left hn,min_eq_left hi']]
  exact (phiSummand_bounds hl₀ s.d.p_pos ht₀ _).2.trans (by linarith only [ht₀])

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11. Integrate the terminal profile on the lower exit -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

private theorem lift_sum {I : Finset (Fin k)} {A : Set α} {f : Fin k → α → ℝ}
    (hi : ∀ j, Integrable (f j) μ) (hn : ∀ j z, 0 ≤ f j z) :
    (∫ ω in A, ∑ j ∈ I, f j ω ∂μ) ≤ ∑ j ∈ I, ∫ ω, f j ω ∂μ := by
  have hI := integrable_finsetSum I (fun j _ => hi j)
  exact (setIntegral_le_integral hI (ae_of_all μ fun ω =>
    sum_nonneg fun j _ => hn j ω)).trans_eq (integral_finsetSum I (fun j _ => hi j))

theorem profile_int {X : α → Fin n → ℝ} (hm : Measurable X) (i) :
    Integrable (fun ω => x.profile (X ω) i) μ := by
  unfold profile Bump.phi
  apply integrable_finsetSum
  intro j _
  refine Integrable.const_mul (Integrable.of_bound ?_ 1 ?_) _
  · unfold Bump.datum terminalScore scaledScore dotProduct
    apply Measurable.aestronglyMeasurable
    fun_prop
  · refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs,abs_of_pos (Bump.datum_bounds _ _).1]
    exact (Bump.datum_bounds _ _).2

set_option maxHeartbeats 1200000 in
theorem phi_expected {Z X : α → Fin n → ℝ} (A : Set α) (hm : Measurable Z)
    (hz : ∀ ω, ‖Z ω‖ ≤ s.d.r) (hx : Measurable X) (ha : s.active)
    (hp : s.d.p*s.d.ε^2 ≤ 1/100) (hl : 10^8 ≤ s.d.L) (ht : s.d.T^4 ≤ s.d.L)
    (he : ∀ i, Integrable (fun ω => x.delta (Z ω) (X ω) i) μ) :
    (∫ ω in A, s.Phi (s.x+Z ω) ∂μ) ≤ 10^6*s.τ*(x.V +
      s.d.L^40*(∑ i ∈ x.smallNu, ∫ ω, x.delta (Z ω) (X ω) i ∂μ) +
      (∫ ω in A, ∑ i ∈ x.smallNu, x.profile (X ω) i ∂μ) + s.d.T/s.d.L*
      ((∑ i ∈ x.smallNu, x.input.rho x.U i) +
        (∑ i ∈ x.smallNu, ∫ ω, x.delta (Z ω) x.input.origin i ∂μ))) := by
  have hd (i) : Integrable (fun ω => x.delta (Z ω) x.input.origin i) μ :=
    box_integrable hm hz (fun z => x.delta z x.input.origin i)
      (by unfold delta terminalScore scaledScore dotProduct; fun_prop)
  have hf : Integrable (fun ω => s.Phi (s.x+Z ω)) μ :=
    box_integrable hm hz _ (s.continuous_Phi.comp (continuous_const.add continuous_id))
  let H := μ.restrict A
  let R := ∑ i ∈ x.smallNu, x.input.rho x.U i
  have hi : Integrable (fun ω => ∑ i ∈ x.smallNu, x.delta (Z ω) (X ω) i) H :=
    (integrable_finsetSum _ (fun i _ => he i)).integrableOn
  have hj : Integrable (fun ω => ∑ i ∈ x.smallNu, x.profile (X ω) i) H :=
    (integrable_finsetSum _ (fun i _ => x.profile_int (μ:=μ) hx i)).integrableOn
  have hk : Integrable (fun ω => ∑ i ∈ x.smallNu, x.delta (Z ω) x.input.origin i) H :=
    (integrable_finsetSum _ (fun i _ => hd i)).integrableOn
  have h₁ := (integrable_const (μ:=H) x.V).add (hi.const_mul (s.d.L^40))
  have h₂ := ((integrable_const (μ:=H) R).add hk).const_mul (s.d.T/s.d.L)
  have h₃ := ((h₁.add hj).add h₂).const_mul (10^6*s.τ)
  refine (integral_mono hf.integrableOn h₃ (fun ω => x.phi_total (Z ω) (X ω) ha hp hl ht)).trans ?_
  rw [integral_const_mul,integral_add' (h₁.add hj) h₂,
    integral_add' h₁ hj,integral_add' (integrable_const _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,integral_add' (integrable_const _) hk]
  have hV : 0 ≤ x.V := sum_nonneg fun i _ => le_min zero_le_one (x.nu_nn i)
  have hR : 0 ≤ R := sum_nonneg fun i _ =>
    div_nonneg (quad_nn x.optimal.psd _) (x.optimal.l2_pos i).le
  have hc (c : ℝ) (hn : 0 ≤ c) : (∫ _ in A, c ∂μ) ≤ c :=
    (setIntegral_le_integral (integrable_const _) (ae_of_all μ fun _ => hn)).trans_eq
      (by simp)
  have h₄ := lift_sum (A:=A) (I:=x.smallNu) he (fun _ _ => sq_nonneg _)
  have h₅ := lift_sum (A:=A) (I:=x.smallNu) hd (fun _ _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (hc _ hV)
      (mul_le_mul_of_nonneg_left h₄ (by positivity))) le_rfl)
      (mul_le_mul_of_nonneg_left (add_le_add (hc _ hR) h₅)
        (div_nonneg s.T_pos.le (by linarith only [hl])))) (mul_nonneg (by norm_num) s.ht)

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11. The clipped contribution in (67) on the same run as (27) -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}

variable (b : x.input.Blocks x.U U) (q : Run s.d U x.input.origin w.F₀ x.input.height 0)
    {ξ : q.α → Fin m → ℝ} {J : q.α → q.α} {K C : ℝ}

theorem delta_change (i : Fin k) (ω : q.α) :
    x.delta (b.output q ξ ω) (q.a.X ω) i =
      (x.input.change x.U q.a (b.output q ξ) i ω)^2 := by
  rw [delta,terminalScore,terminalScore,scaledScore_eq,scaledScore_eq,
    add_sub_add_left_eq_sub,←dotProduct_sub]
  rfl

theorem delta_sum (i : Finset (Fin k)) (c : x.input.LateClip P K q.j)
    (ht : Tracks s.d U x.input.origin w.F₀ x.input.height q.μ q.a 0 q.j ξ J) :
    (∀ j, Integrable (fun ω => x.delta (b.output q ξ ω) (q.a.X ω) j) q.μ) ∧
    (∑ j ∈ i, ∫ ω, x.delta (b.output q ξ ω) (q.a.X ω) j ∂q.μ) ≤
      (s.B' (x.input.D+x.input.Y) x.U + (∫ ω, q.a.N ω ∂q.μ))/s.d.L^190 := by
  obtain ⟨ha,hb⟩ := b.clipped x.optimal c ht
  simp only [x.delta_change b q]
  exact ⟨ha.square,(sum_le_sum_of_subset_of_nonneg (subset_univ i)
    (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _)).trans hb⟩

def exitProfile :=
  ∫ ω in {ω | q.a.y ω = 0}, ∑ i ∈ x.smallNu, x.profile (q.a.X ω) i ∂q.μ

set_option maxHeartbeats 1600000 in
theorem phi_exit (c : x.input.LateClip P K q.j)
    (hr : s.q.Rows s.rows s.c₁ C 1)
    (ht : Tracks s.d U x.input.origin w.F₀ x.input.height q.μ q.a 0 q.j ξ J)
    (ha : s.active) (hp : s.d.p*s.d.ε^2 ≤ 1/100) (hl : 10^8 ≤ s.d.L)
    (hT : s.d.T^4 ≤ s.d.L) :
    let M := w.E+s.B' (x.input.D+x.input.Y) x.U
    let G := ∫ ω, q.a.N ω ∂q.μ
    (∫ ω in {ω | q.a.y ω = 0}, s.Phi (s.x+b.output q ξ ω) ∂q.μ) ≤
      10^6*s.τ*(x.V + (M+G)/s.d.L^150 + x.exitProfile q +
        s.d.T/s.d.L*((1+4*C)*M + (32+32*C)*(M+G))) := by
  intro M G
  obtain ⟨hi,hj⟩ := x.delta_sum b q x.smallNu c ht
  have hz := b.box (ξ:=ξ) q.trip c.eq22 c.Y c.sc.scale_ge
  have hX := b.atPoint_meas q.trip ht.meas
  have h₀ := x.phi_expected {ω | q.a.y ω = 0} hX hz q.mX ha hp hl hT hi
  have h₁ := b.score_moment q x.optimal c hr ht x.smallNu
  have h₂ : (∑ i ∈ x.smallNu, x.input.rho x.U i) ≤ (1+4*C)*M := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ x.smallNu)
      (fun i _ _ => div_nonneg (quad_nn x.optimal.psd _) (x.optimal.l2_pos i).le)).trans ?_
    rw [show 1+4*C = 1+C+3*C*1 by ring]
    exact x.optimal.rho_bound hr zero_le_one c.card
  have hL := zero_lt_one.trans_le s.d.L_ge
  have h₃ : s.d.L^40*((s.B' (x.input.D+x.input.Y) x.U + G)/s.d.L^190) ≤ (M+G)/s.d.L^150 := by
    rw [show s.d.L^40*((s.B' (x.input.D+x.input.Y) x.U + G)/s.d.L^190) =
        (s.B' (x.input.D+x.input.Y) x.U + G)/s.d.L^150 by field_simp]
    exact div_le_div_of_nonneg_right (add_le_add (le_add_of_nonneg_left w.energy_nn)
      le_rfl) (by positivity)
  refine h₀.trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hj (by positivity)).trans h₃))
      le_rfl) (mul_le_mul_of_nonneg_left (add_le_add h₂ ?_) (div_nonneg s.T_pos.le hL.le)))
      (mul_nonneg (by norm_num) s.ht))
  exact h₁

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11. The initial value of all frozen-row profiles -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def initialProfile (a : Driver μ) :=
  ∑ i ∈ x.smallNu, Bump.sample (x.startWidth i) (x.lastIndex i)
    (fun w => a.bump 1 x.input.height w (x.input.center x.U i) (x.input.rho x.U i))

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11. The normalized initial conditions on the rows of Φ -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Bump Height.Input Slicing.Manuscript
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem auxInitial (hl : 10^6 ≤ s.d.L) (ht : s.d.T^4 ≤ s.d.L)
    (he : s.d.p*s.d.ε^2*s.d.L^8 ≤ 1) {j} (hj : x.nu j < 1) :
    Driver.InitialBump s.d.L s.d.T x.input.height (x.nu j)
      (x.input.rho x.U j) (x.input.center x.U j) (x.startWidth j) := by
  have hL := zero_lt_one.trans_le s.d.L_ge
  have hT : 100 ≤ s.d.T := by rw [s.hT]; exact s.q.ht
  have hρ : 0 ≤ x.input.rho x.U j := div_nonneg (quad_nn x.optimal.psd _) (x.optimal.l2_pos j).le
  have hm := x.input.height_bounds
  refine ⟨by linarith only [hl],hT,by rw [s.hT,s.hL];rfl,ht,hm.1,hm.2.le,
    x.nu_nn j,hj.le,hρ,?_,?_,width₀_sq hL (x.nu_nn j),width₀_pos hL _⟩
  all_goals
    have hp := s.d.p_pos
    have hi : 0 < x.input.l2 x.U j := x.optimal.l2_pos j
    have hn : (x.input.center x.U j)^2 + x.input.rho x.U j + x.input.floorSq x.U j = 1 := by
      rw [center,rho,floorSq,div_pow,Real.sq_sqrt hi.le,add_right_comm,← add_div,← add_div]
      exact div_self hi.ne'
  · have hk : x.input.floorSq x.U j = (s.d.p*s.d.ε^2)*x.nu j := by
      rw [floorSq,nu]
      field_simp
    have hm : 100 ≤ s.d.L^8 := (by linarith only [hl] : 100 ≤ s.d.L).trans
      (le_self_pow₀ s.d.L_ge (by norm_num))
    have hp' := mul_nonneg hp.le (sq_nonneg s.d.ε)
    linarith only [hn,hk,mul_le_of_le_one_right hp' hj.le,
      (mul_le_mul_of_nonneg_left hm hp').trans he]
  · linarith only [hn,show 0 ≤ x.input.floorSq x.U j from
      div_nonneg (sq_nonneg _) hi.le]

theorem smallNu_keep :
    (∑ i ∈ x.smallNu, if 1/s.d.T ≤ x.nu i then x.nu i else 0) ≤ x.V := by
  have hp := zero_lt_one.trans_le s.q.hl
  have ht : s.d.T ≤ L N := by
    rw [s.hT]
    exact (le_self_pow₀ s.q.tg (by norm_num : (3:ℕ) ≠ 0)).trans s.q.hcube
  have hL : (L N)^(-5/2:ℝ) ≤ 1/s.d.T := by
    rw [show (-5/2:ℝ) = -(5/2:ℝ) by ring, Real.rpow_neg hp.le, ←one_div]
    exact one_div_le_one_div_of_le s.T_pos
      (ht.trans (Real.self_le_rpow_of_one_le s.q.hl (by norm_num)))
  rw [←sum_filter]
  have hs : x.smallNu.filter (fun j => 1/s.d.T ≤ x.nu j) ⊆
      s.d.frozenI.filter (fun j => (L N)^(-5/2:ℝ) ≤ x.nu j) := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(mem_filter.mp h₁).1,hL.trans h₂⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun i => min 1 (x.nu i)) (fun j _ _ => le_min zero_le_one (x.nu_nn j)))
  exact sum_le_sum fun i hi =>
    (min_eq_right (mem_filter.mp (mem_filter.mp hi).1).2.le).symm.le

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11. Starting likelihood on rows of the merged list -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Bump Height.Input Slicing.Manuscript
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable (a : Driver μ) (A : Listed s.d w.F₀) {hl : 10^6 ≤ s.d.L} {hc : s.AuxColumn}

theorem merged_height (hU : cov U = x.U)
    (hn : ∀ j, ∑ i, (s.d.v j i)^2 = 1)
    (ha : A.Prescribed U x.input.origin)
    {j} (hj : j ∈ (x.auxList hl hc).S) :
    x.nu j ≤ 2^21*A.heights (x.auxList hl hc) j ∧
      A.heights (x.auxList hl hc) j ≤ 1/100 := by
  have hp := s.d.p_pos
  have hj' : 0 < x.input.l2 x.U j := x.optimal.l2_pos j
  have hx : 0 < x.nu j := by unfold nu; positivity
  have hn' := (x.auxRows_nu j hj).2
  obtain ⟨h₁,h₂⟩ := auxHeight_pair hx hn'
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_left
    (A.from_right (x.auxList hl hc) j hj) (by positivity)),?_⟩
  rw [Listed.heights]
  split
  next h =>
    have hh := (ha j h.1).2.1
    rw [x.auxList_length hU] at hh
    have hu : (s.d.v j ⬝ᵥ A.dir j)^2 ≤ 1 := by
      refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      rw [hn j,A.unit j h.1,one_mul]
    have hb : 10^12*A.H j ≤ x.nu j := by
      rw [nu,inv_eq_one_div,le_div_iff₀ (by positivity)]
      linarith only [hh,hu]
    linarith only [hb,hn']
  change auxHeight (x.nu j) ≤ 1/100
  linarith only [h₂,hn']

def auxBall (U : Rows n m) (g : Fin k → ℝ) (j) :=
  a.ball U (s.d.v j) (1-g j) (x.input.height-g j)
    (g j*Real.sqrt (quad (cov U) (s.d.v j))) (s.d.ell j+s.d.v j ⬝ᵥ x.input.origin)

theorem auxBall_tilt (hU : cov U = x.U)
    (hn : ∀ j, ∑ i, (s.d.v j i)^2 = 1)
    (ha : A.Prescribed U x.input.origin)
    {j} (hj : j ∈ (x.auxList hl hc).S) :
    x.nu j*(Driver.tiltρ (x.input.center x.U j) (x.input.rho x.U j))^2 ≤
      (2^21/auxFactor)*x.auxBall a U (A.heights (x.auxList hl hc)) j := by
  obtain ⟨hν,hh⟩ := x.merged_height A hU hn ha hj
  have hm := x.input.height_bounds
  have hp := s.d.p_pos
  have hL := zero_lt_one.trans_le s.d.L_ge
  have hj' : 0 < x.input.l2 x.U j := x.optimal.l2_pos j
  have hρ := (mem_filter.mp (show j ∈ x.auxRows from hj)).2.2.2.1
  have hR : 0 < quad (cov U) (s.d.v j) := by
    rw [hU]
    rw [rho,div_lt_div_iff₀ (by positivity) hj',one_mul] at hρ
    exact pos_of_mul_pos_left (hj'.trans hρ) (sq_nonneg _)
  refine a.tilt_ball U _ _ hR ((x.auxList hl hc).positive j hj |>.trans_le
    (A.from_right _ j hj)) hh hν hm.1 hm.2.le ?_
  rw [← x.origin_score,terminalScore,Run.scaledScore,rho,hU,Real.sqrt_div (quad_nn x.optimal.psd _),
    abs_div,abs_of_pos (Real.sqrt_pos.mpr hj')]
  exact div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hj').ne' _ _

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11. Summing the lower-profile terms paid by auxiliary selections -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Bump Height.Input Slicing.Manuscript
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable (a : Driver μ) (A : Listed s.d w.F₀) {hl : 10^6 ≤ s.d.L} {hc : s.AuxColumn}

def auxContribution (U : Rows n m) (g : Fin k → ℝ) (j : Fin k) :=
  (if j ∈ x.auxRows then x.auxBall a U g j else 0) +
    (if (∑ i ∈ w.F₀, (s.d.v j i)^2) < 1/2 then (1:ℝ) else 0)

theorem auxContribution_nn (U : Rows n m) (g : Fin k → ℝ) (j : Fin k) :
    0 ≤ x.auxContribution a U g j := by
  unfold auxContribution
  split_ifs <;> exact add_nonneg (by first | exact measureReal_nonneg | exact le_rfl) (by norm_num)

theorem auxContribution_mid (hU : cov U = x.U)
    (hn : ∀ j, ∑ i, (s.d.v j i)^2 = 1)
    (ha : A.Prescribed U x.input.origin)
    (j) (hj : j ∈ x.smallNu)
    (h₁ : 1/s.d.L < x.nu j) (h₂ : x.nu j < 1/s.d.T) (h₃ : 1/s.d.L^2 < x.input.rho x.U j) :
    x.nu j*(Driver.tiltρ (x.input.center x.U j) (x.input.rho x.U j))^2 ≤
      (2^21/auxFactor)*x.auxContribution a U (A.heights (x.auxList hl hc)) j := by
  have hp := auxFactor_pos
  unfold auxContribution
  rcases lt_or_ge (∑ i ∈ w.F₀, (s.d.v j i)^2) (1/2) with h|h
  · rw [ite_eq_left h]
    have h₄ := (mem_filter.mp hj).2
    have h₅ := Driver.tiltρ_bound (x.input.center x.U j) (x.input.rho x.U j)
    refine (mul_le_one₀ h₄.le (sq_nonneg _) (pow_le_one₀ h₅.1.le h₅.2)).trans ?_
    refine one_le_mul_of_one_le_of_one_le ((one_le_div hp).mpr ?_) (le_add_of_nonneg_left ?_)
    · unfold auxFactor
      linarith only [Real.exp_le_one_iff.mpr (by norm_num : (-1200:ℝ) ≤ 0)]
    · split
      · exact measureReal_nonneg
      exact le_rfl
  have hj' : j ∈ x.auxRows := mem_filter.mpr ⟨hj,h₁,h₂,h₃,h⟩
  rw [ite_eq_left hj',ite_eq_right (not_lt.mpr h),add_zero]
  exact x.auxBall_tilt a A hU hn ha hj'

theorem auxContribution_sum (U : Rows n m)
    (hn : ∀ j, ∑ i, (s.d.v j i)^2 = 1)
    (hΛ : s.d.L^200 ≤ 9*s.d.p*s.d.r) :
    (∑ j ∈ x.smallNu, x.auxContribution a U (A.heights (x.auxList hl hc)) j) ≤
      A.auxMass (x.auxList hl hc) a U x.input.origin x.input.height + w.E/s.d.L := by
  unfold auxContribution
  rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h₁ : x.smallNu.filter (fun j => j ∈ x.auxRows) = x.auxRows := by
    ext j
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨x.auxRows_sub h,h⟩⟩
  rw [h₁]
  refine add_le_add (le_of_eq rfl) (hc.lost P hl hΛ hn ?_ (fun j hj => (mem_filter.mp hj).2))
  exact (filter_subset _ _).trans (filter_subset _ _)

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11. Initial profile on every frozen row with ν < 1 -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Bump Height.Input Slicing.Manuscript
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable (a : Driver μ) (A : Listed s.d w.F₀) {hl : 10^6 ≤ s.d.L} {hc : s.AuxColumn}

theorem smallNu_residual (hfr : (s.d.frozenI.card:ℝ) ≤ s.d.L^12*s.q.B) :
    (x.smallNu.card:ℝ)*(1/s.d.L^100) ≤ s.q.B/s.d.L := by
  have hL := zero_lt_one.trans_le s.d.L_ge
  have hb := s.q.bn
  have hs : (x.smallNu.card:ℝ) ≤ s.d.frozenI.card :=
    Nat.cast_le.mpr (card_filter_le _ _)
  refine (mul_le_mul_of_nonneg_right (hs.trans hfr) (by positivity)).trans ?_
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) hL]
  linarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ s.d.L_ge (by norm_num : (13:ℕ) ≤ 100)) hb]

theorem auxStart_sum (ht : s.d.T^4 ≤ s.d.L) (he : s.d.p*s.d.ε^2*s.d.L^8 ≤ 1)
    (hn : ∀ j, ∑ i, (s.d.v j i)^2 = 1) (hU : cov U = x.U)
    (ha : A.Prescribed U x.input.origin) (hΛ : s.d.L^200 ≤ 9*s.d.p*s.d.r)
    (hfr : (s.d.frozenI.card:ℝ) ≤ s.d.L^12*s.q.B) :
    x.initialProfile a ≤ 40*Driver.initialConstant*(s.d.T*
      ((∑ j ∈ x.smallNu, x.input.rho x.U j)/s.d.L) + x.V +
      s.d.T*(A.auxMass (x.auxList hl hc) a U x.input.origin x.input.height + w.E/s.d.L) +
      s.d.T*(s.q.B/s.d.L)) := by
  have ht' := s.T_pos
  have hrow (j) (hj : j ∈ x.smallNu) :=
    (x.auxInitial hl ht he (mem_filter.mp hj).2).starting a
      (x.auxContribution_nn a U (A.heights (x.auxList hl hc)) j)
      (x.auxContribution_mid a A hU hn ha j hj)
  refine (sum_le_sum hrow).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←sum_div,
    ←mul_sum,←mul_sum,sum_const,nsmul_eq_mul]
  have hc' := Driver.initialConstant_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact add_le_add (add_le_add (add_le_add le_rfl x.smallNu_keep)
    (mul_le_mul_of_nonneg_left (x.auxContribution_sum a A U hn hΛ) ht'.le))
    (mul_le_mul_of_nonneg_left (x.smallNu_residual hfr) ht'.le)

set_option maxHeartbeats 800000 in
theorem initialProfile_bound {C : ℝ} (ht : s.d.T^4 ≤ s.d.L) (he : s.d.p*s.d.ε^2*s.d.L^8 ≤ 1)
    (hn : ∀ j, ∑ i, (s.d.v j i)^2 = 1) (hU : cov U = x.U)
    (ha : A.Prescribed U x.input.origin) (hΛ : s.d.L^200 ≤ 9*s.d.p*s.d.r)
    (hfr : (s.d.frozenI.card:ℝ) ≤ s.d.L^12*s.q.B)
    (hr : s.q.Rows s.rows s.c₁ C 1) (hcard : (s.d.E.card:ℝ) ≤ s.q.B)
    (q : Run s.d U x.input.origin w.F₀ x.input.height 0)
    (hg : A.auxMass (x.auxList hl hc) a U x.input.origin x.input.height ≤ 2100*q.gain) :
    x.initialProfile a ≤ 40*Driver.initialConstant*(x.V +
      s.d.T*((3+4*C)*((w.E+s.B' (x.input.D+x.input.Y) x.U)/s.d.L) + 2100*q.gain)) := by
  have hL := zero_lt_one.trans_le s.d.L_ge
  have ht' := s.T_pos
  have hc' := Driver.initialConstant_pos
  have hb : s.q.B ≤ s.B' (x.input.D+x.input.Y) x.U := by
    unfold MaxInput.B'
    exact (le_add_of_nonneg_right (mul_nonneg s.d.p_pos.le
      (sum_nonneg fun _ _ => sq_nonneg _))).trans
        (le_add_of_nonneg_right (mul_nonneg s.d.p_pos.le x.optimal.psd.trace_nonneg))
  have hρ : (∑ j ∈ x.smallNu, x.input.rho x.U j) ≤
      (1+C+3*C*1)*(w.E+s.B' (x.input.D+x.input.Y) x.U) := (sum_le_sum_of_subset_of_nonneg (subset_univ x.smallNu)
    (f:=fun j => x.input.rho x.U j) (fun j _ _ =>
      div_nonneg (quad_nn x.optimal.psd _) (x.optimal.l2_pos j).le)).trans
        (x.optimal.rho_bound hr zero_le_one hcard)
  refine (x.auxStart_sum a A (hl:=hl) (hc:=hc) ht he hn hU ha hΛ hfr).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum : (∑ j ∈ x.smallNu, x.input.rho x.U j) + w.E + s.q.B ≤
      (3+4*C)*(w.E+s.B' (x.input.D+x.input.Y) x.U) := by
    linarith only [hρ,hb,w.energy_nn,s.q.bn]
  have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum hL.le) ht'.le
  rw [add_div,add_div,mul_div_assoc] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hg ht'.le]

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11. Bounds for the three regimes of the Φ jump -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {w x q r a y m z δ σ τ : ℝ}
variable {k n : ℕ} {T R ε : ℝ} {U V : ℝ → ℝ}

variable (hs : Steps x y R δ U V)
include hs

theorem Steps.sample_far (hw : 0 < w) (hy : 0 < y) (hd : 0 ≤ δ)
    (hx : 0 < |x|) (hg : ((k:ℝ)+1)*w ≤ |x|^3) :
    sample w k V - sample w k U ≤ 48*y*δ := by
  rw [sample_sub]
  calc
    _ ≤ ∑ _i ∈ range (k+1), (48*w*y*δ/|x|^3) := by
      refine sum_le_sum fun i _ => ?_
      refine (mul_le_mul_of_nonneg_left (hs.far (by positivity : 0 < 2^i*w) hx)
        (by positivity : 0 ≤ ((2:ℝ)^i)⁻¹)).trans_eq ?_
      field_simp
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,←mul_div_assoc,
        div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ y*δ)]

theorem Steps.sample_prefix (hw : 0 < w) (hy : 0 < y)
    (hx : 0 < |x|) (hn : |x| ≤ 2^n*w) (hn' : n ≤ k) :
    sample w k V - sample w k U ≤ n*(48*w*y*Real.sqrt δ/x^2) := by
  let g (i : ℕ) := ((2:ℝ)^i)⁻¹ * (V (2^i*w)-U (2^i*w))
  have hI : range n ⊆ range (k+1) := range_mono (by omega)
  rw [sample_sub,← sum_sdiff hI]
  have ht : ∑ i ∈ range (k+1) \ range n, g i ≤ 0 := by
    refine sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (hs.down (by positivity) (hn.trans ?_))
    have he : n ≤ i := le_of_not_gt (fun hij => (mem_sdiff.mp hi).2 (mem_range.mpr hij))
    gcongr
    norm_num
  refine (add_le_of_nonpos_left ht).trans ?_
  calc
    _ ≤ ∑ _i ∈ range n, (48*w*y*Real.sqrt δ/x^2) := by
      refine sum_le_sum fun i _ => ?_
      refine (mul_le_mul_of_nonneg_left (hs.center (by positivity : 0 < 2^i*w) hx)
        (by positivity : 0 ≤ ((2:ℝ)^i)⁻¹)).trans_eq ?_
      field_simp
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem Steps.sample_rate (hw : 0 < w) (hy : 0 < y) (hr : 0 < R)
    (hd : 0 ≤ δ) (hx : |x| ≤ y*Real.sqrt R) (k : ℕ) :
    sample w k V - sample w k U ≤ 4*(y^2*δ/(y^2*R)) := by
  have h (u : ℝ) (hu : 0 < u) : V u - U u ≤ 2*(y^2*δ/(y^2*R)) := by
    rcases le_total |x| u with ht|ht
    · exact (hs.down hu ht).trans (by positivity)
    refine (hs.rate hu hr).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (ht.trans hx) (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg y)) hd)
      (by positivity : 0 ≤ (y*Real.sqrt R)^3)).trans_eq ?_
    field_simp
    rw [Real.sq_sqrt hr.le,mul_comm δ R]
  rw [sample_sub]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h (2^i*w) (by positivity))
    (by positivity : 0 ≤ ((2:ℝ)^i)⁻¹)).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (sample_limit _) (by positivity)).trans_eq (by ring)

end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11. The single multiplicative error absorbed at the first effective width -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {w x q r a y m z δ σ τ : ℝ}
variable {k n : ℕ} {T R ε : ℝ} {U V : ℝ → ℝ}

private theorem young {a b u : ℝ} (ht : 0 < T) (h : a^2 ≤ 4000000*u) :
    a*b ≤ u/T + 10^6*T*b^2 := by
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_div_cancel₀ _ ht.ne']
  linarith only [h,sq_nonneg (a-2000000*T*b)]

private theorem prefactor (hw : 0 < w) (hx : 0 < |x|)
    (hn : 2^n*w ≤ 2*|x|) {a : ℝ} (ha : ((2:ℝ)^n)⁻¹*(1/100) ≤ a) :
    (n*(48*w/|x|))^2 ≤ 4000000*a := by
  have hs := pow_le_pow_left₀ (by positivity) hn 2
  have ht : (n:ℝ)^2*w^2*2^n ≤ 8*|x|^2 := by
    linarith only [hs,mul_le_mul_of_nonneg_right (prefix_square n)
      (by positivity : 0 ≤ w^2*2^n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4000000))
  field_simp
  linarith only [ht,sq_nonneg |x|]

theorem Steps.sample_young (hs : Steps x y R δ U V) (hw : 0 < w) (hy : 0 < y)
    (ht : 0 < T) (hd : 0 ≤ δ) (hx : w < |x|) (hz : y*Real.sqrt R ≤ |x|)
    (hu : |x| ≤ 2^k*w) :
    sample w k V - sample w k U ≤ sample w k U/T + 10^6*T*(y^2*δ/x^2) := by
  obtain ⟨n,hn,h₁,h₂⟩ := find_width hw hx hu
  have hp := hw.trans hx
  have hb := prefactor hw hp h₂ (hs.sample_low hw h₁ hz hn)
  have he := young (b:= y*Real.sqrt δ/|x|) ht hb
  rw [div_pow (y*Real.sqrt δ),mul_pow y,Real.sq_sqrt hd,sq_abs] at he
  refine (hs.sample_prefix hw hy hp h₁ hn).trans (le_trans (le_of_eq ?_) he)
  rw [← sq_abs x]
  ring

theorem gain_le_ratio {a B : ℝ} (ha : 0 ≤ a) (hb : 0 < B) :
    a/(B+a) ≤ Real.log (1+a/B) := by
  refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1+a/B))
  rw [one_add_div hb.ne',inv_div]
  field_simp
  ring

theorem gain_small {a B z : ℝ} (ha : 0 ≤ a) (hb : 0 < B) (hz : B ≤ 3*z)
    (h : a ≤ B) :
    a/z ≤ 6*Real.log (1+a/B) := by
  have h₀ : 0 < z := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gain_le_ratio ha hb) (by norm_num : (0:ℝ) ≤ 6))
  rw [← mul_div_assoc,div_le_div_iff₀ h₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (show B+a ≤ 6*z by linarith only [h,hz]) ha]

end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11. Equation (70) for the simultaneous Φ widths -/
noncomputable section
namespace Slicing.Paper.Motion.Bump
open Finset MeasureTheory ProbabilityTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {w x q r a y m z δ σ τ : ℝ}
variable {k n : ℕ} {T R ε : ℝ} {U V : ℝ → ℝ}

set_option maxHeartbeats 1000000 in
theorem sample_control (hw : 0 < w) (ht : 1 ≤ T) (he : 0 < ε) (he' : ε ≤ w^2)
    (hl : ((k:ℝ)+1)*w ≤ (2^k*w)^3) :
    Control (sample w k) T ε (10^8*T) 48 := by
  intro x y R δ U V hy _ hr hd hs
  let B := x^2+y^2*R+ε
  let a := y^2*δ
  let G := Real.log (1+a/B)
  have hb : 0 < B := by unfold B;positivity
  have ha : 0 ≤ a := by unfold a;positivity
  have hg : 0 ≤ G := (div_nonneg ha (by positivity)).trans (gain_le_ratio ha hb)
  have ht₀ := zero_lt_one.trans_le ht
  have hu := hs.sample_nn hw k
  have h₁ : 0 ≤ sample w k U/T := by positivity
  have h₂ := le_mul_of_one_le_left hg ht
  have h₃ : 0 ≤ y*δ := by positivity
  change _ ≤ _ + 10^8*T*G + 48*y*δ
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  rcases le_total B a with h|h
  · have hp : 1/2 ≤ G := by
      refine le_trans ?_ (gain_le_ratio ha hb)
      rw [le_div_iff₀ (by positivity)]
      linarith only [h]
    linarith only [hp,hs.sample_le hw k,hu,h₁,h₂,h₃]
  rcases le_or_gt |x| w with hx|hx
  · linarith only [hs.sample_down hw hx k,h₁,h₂,h₃,hg]
  have hp := hw.trans hx
  have hx' := pow_le_pow_left₀ hw.le hx.le 2
  rw [sq_abs] at hx'
  rcases le_total |x| (y*Real.sqrt R) with hz|hz
  · have hr' : 0 < R := lt_of_le_of_ne hr (fun h =>
      hp.not_ge (by simpa only [← h,Real.sqrt_zero,mul_zero] using hz))
    have hh := pow_le_pow_left₀ (abs_nonneg x) hz 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hr] at hh
    have h₄ : B ≤ 3*(y^2*R) := by unfold B;linarith only [he',hx',hh]
    have h₅ : y^2*δ/(y^2*R) ≤ 6*G := gain_small ha hb h₄ h
    linarith only [hs.sample_rate hw hy hr' hd hz k,hg,h₁,h₂,h₃,h₅]
  rcases le_total (2^k*w) |x| with ht'|ht'
  · have h₄ := hl.trans (pow_le_pow_left₀ (by positivity) ht' 3)
    linarith only [hs.sample_far hw hy hd hp h₄,h₁,h₂,hg]
  have hh := pow_le_pow_left₀ (by positivity) hz 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hr] at hh
  have h₄ : B ≤ 3*x^2 := by unfold B; linarith only [he',hx',hh]
  have h₅ : y^2*δ/x^2 ≤ 6*G := gain_small ha hb h₄ h
  linarith only [hs.sample_young hw hy ht₀ hd hx hz ht',h₃,hg,h₂,
    mul_le_mul_of_nonneg_left h₅ ht₀.le]

end Slicing.Paper.Motion.Bump
end
end

@[expose] public section

/-! # §11. Applying (70) to the complete frozen-row list -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Bump

private theorem scales {T L ν : ℝ} (ht : 100 ≤ T) (hν : ν ≤ 1)
    (hT : T = Real.log L) (hL : T^20 ≤ L) :
    ((lastWidth L T ν:ℝ)+1)*width₀ L ν ≤ (2^lastWidth L T ν*width₀ L ν)^3 := by
  have h₀ : 1 ≤ T := by linarith only [ht]
  have h₁ := zero_lt_one.trans_le h₀
  have h₂ := (pow_pos h₁ 20).trans_le hL
  have hp := (pow_le_pow_right₀ h₀ (by norm_num : (4:ℕ) ≤ 20)).trans hL
  have h₃ : width₀ L ν ≤ 2/T^10 := by
    apply max_le
    · refine div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (((pow_le_pow_right₀ h₀ (by norm_num : (10:ℕ) ≤ 20)).trans hL).trans ?_)
      exact le_self_pow₀ ((one_le_pow₀ h₀).trans hL) (by norm_num)
    apply Real.sqrt_le_iff.mpr
    rw [div_pow,← pow_mul,show 10*2 = (20:ℕ) by norm_num]
    exact ⟨by positivity,div_le_div₀ (by norm_num) (le_trans hν (by norm_num))
      (by positivity) hL⟩
  have h₄ := width_count ht hp hν hT
  rw [Nat.cast_succ] at h₄
  have h₅ : 1/(100*T) ≤ 2^lastWidth L T ν*width₀ L ν :=
    (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_iff.mpr ⟨h₁.le,le_self_pow₀ h₀ (by norm_num)⟩)
        (by norm_num : (0:ℝ) ≤ 100))).trans (width_range ht hp hν).1.le
  refine (mul_le_mul h₄ h₃ (width₀_pos h₂ ν).le (by positivity)).trans
    (le_trans ?_ (pow_le_pow_left₀ (by positivity) h₅ 3))
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num) ht 6]

theorem profile_control (b : x.input.Blocks x.U U)
    (q : Run s.d U x.input.origin w.F₀ x.input.height 0)
    {K R : ℝ} {a : Driver μ} (c : x.input.LateClip P K q.j)
    (hg : Generated a q) (hj : (q.j:ℝ) ≤ R*s.d.T)
    (hT : s.d.T = Real.log s.d.L) (hL : s.d.T^20 ≤ s.d.L)
    (hε : s.d.p*s.d.ε^2 ≤ 1/s.d.L) :
    x.exitProfile q ≤ Real.exp R * (x.initialProfile a +
      10^8*s.d.T*q.gain + 48*(6*(∫ ω, q.a.N ω ∂q.μ) +
        s.B' (x.input.D+x.input.Y) x.U/s.d.L^100)) := by
  let f := fun i => sample (x.startWidth i) (x.lastIndex i)
  have ht : 100 ≤ s.d.T := by rw [s.hT]; exact s.q.ht
  have hp := s.T_pos
  have hl := zero_lt_one.trans_le s.d.L_ge
  have hm (i) (_ : i ∈ x.smallNu) : Mix (f i) := sample_mix (width₀_pos hl _) _
  have hctrl (i) (hi : i ∈ x.smallNu) : Control (f i) s.d.T
      (x.input.floorSq x.U i) (10^8*s.d.T) 48 := by
    refine sample_control (width₀_pos hl _) (by linarith only [ht])
      (x.optimal.floor_pos i) ?_ (scales ht (mem_filter.mp hi).2.le hT hL)
    have he : x.input.floorSq x.U i = s.d.p*s.d.ε^2*x.nu i := by
      have := s.d.p_pos
      have := x.optimal.l2_pos i
      rw [floorSq,nu]
      field_simp
    erw [he,width₀_sq hl (x.nu_nn i)]
    refine (mul_le_mul_of_nonneg_right hε (x.nu_nn i)).trans ?_
    rw [one_div,inv_mul_eq_div]
    exact le_max_right _ _
  exact b.penalty q x.optimal c hg hp hj hm (by positivity) (by norm_num) hctrl

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11 (67). Both regimes of the frozen penalty on the adaptive run -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K C C₂ R : ℝ} (a : Driver μ) (A : Listed s.d w.F₀)
    (b : x.input.Blocks x.U U) (q : Run s.d U x.input.origin w.F₀ x.input.height 0)
    {ξ : q.α → Fin m → ℝ} {J : q.α → q.α}

set_option maxHeartbeats 1800000 in
theorem eq67 (e : s.ExitReady P C K)
    (hl : 10^6 ≤ s.d.L) (ha : A.Prescribed U x.input.origin)
    (hg : A.auxMass (x.auxList hl e.col) a U x.input.origin x.input.height ≤ 2100*q.gain)
    (c : x.input.LateClip P K q.j) (hr : Generated a q) (hj : (q.j:ℝ) ≤ R*s.d.T)
    (ht : Tracks s.d U x.input.origin w.F₀ x.input.height q.μ q.a 0 q.j ξ J)
    (hτ : Driver.phiCoeff C R*s.τ*s.d.T ≤ 1/10000)
    (h₂ : Driver.phiCoeff C R ≤ C₂) :
    (∫ ω in {ω | q.a.y ω = 0}, s.Phi (s.x+b.output q ξ ω) ∂q.μ) ≤
      x.activeError C₂ + 1/10000*((w.E+s.B' (x.input.D+x.input.Y) x.U)/s.d.L +
        q.gain + (∫ ω, q.a.N ω ∂q.μ)) := by
  obtain ⟨hn,hg'⟩ := Blocks.count_gain q
  have hq : 0 ≤ q.gain := (mul_nonneg (by norm_num) hn).trans hg'
  have hB := s.B'_nonneg (x.input.D+x.input.Y) x.optimal.psd
  have hL := zero_lt_one.trans_le s.d.L_ge
  by_cases hs : s.active
  · rw [activeError, ite_eq_left hs]
    have hT : 1 ≤ s.d.T := by rw [s.hT]; exact s.q.tg
    have ht4 := (pow_le_pow_right₀ hT (by norm_num : (4:ℕ) ≤ 20)).trans e.logs
    have he : s.d.p*s.d.ε^2 ≤ 1/s.d.L := by
      rw [le_div_iff₀ hL]
      exact (mul_le_mul_of_nonneg_left (le_self_pow₀ s.d.L_ge (by norm_num : (8:ℕ) ≠ 0))
        (mul_nonneg s.d.p_pos.le (sq_nonneg _))).trans e.eps
    have hp := he.trans (one_div_le_one_div_of_le (by norm_num) e.base.hL)
    have hfr := MaxInput.frozen_card e.base.rows e.late e.births
      ((show C ≤ s.d.L by linarith only [e.width,s.d.L_ge]).trans
        (le_self_pow₀ s.d.L_ge (by norm_num))) e.lower
    have hinit := x.initialProfile_bound a A ht4 e.eps e.unit b.whole ha
      c.lambda hfr e.base.rows c.card q hg
    have hprof := x.profile_control b q c hr hj (by rw [s.hT,s.hL];rfl) e.logs he
    have hphi := x.phi_exit b q c e.base.rows ht hs hp e.large ht4
    refine (Driver.phi_absorb s.d.L_ge hT s.ht e.base.rows.constants.2.le x.V_nonneg
      hB (le_add_of_nonneg_left w.energy_nn) hq hn hinit hprof hphi hτ).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ s.ht)
      x.V_nonneg) le_rfl
  · rw [activeError,ite_eq_right hs]
    have hz (Y : Fin n → ℝ) : s.Phi (s.x+Y) = 0 := by
      rw [s.Phi_move,LogData.phiPenalty,ite_eq_right (mt s.active_iff.mpr hs)]
    simp only [hz,integral_zero,zero_add]
    have := w.energy_nn
    positivity

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11. Realize (27), (66) and (67) on one adaptive process -/
noncomputable section
namespace Slicing.Paper.Motion.Listed
open Finset
variable {n k : ℕ}
def nonePrescribed (d : LogData n k) (F : Finset (Fin n)) : Listed d F where
  S := ∅
  H := 0
  dir := 0
  unit _ h := (notMem_empty _ h).elim
  support _ h := (notMem_empty _ h).elim
  column _ _ := by
    simp only [filter_empty, sum_empty]
    exact div_nonneg (by positivity) d.p_pos.le
  minimum _ h := (notMem_empty _ h).elim
  maximum _ h := (notMem_empty _ h).elim

end Slicing.Paper.Motion.Listed

namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K C C₂ : ℝ}

structure AdaptiveExit (x : Chosen h t hf) (a : Driver μ) (U : Rows n m) (K C₂ : ℝ) where
  b : x.input.Blocks x.U U
  q : Run s.d U x.input.origin w.F₀ x.input.height 0
  ξ : q.α → Fin m → ℝ
  J : q.α → q.α
  c : x.input.LateClip P K q.j
  generated : Generated a q
  steps : (q.j:ℝ) ≤ 3*T N
  tracks : Tracks s.d U x.input.origin w.F₀ x.input.height q.μ q.a 0 q.j ξ J
  gap : 0 ≤ x.input.upperGap q.a U q.μ (b.output q ξ)
  upper : x.input.ExitEstimate (b.loss27 q s.gamma ξ)
  lower : (∫ ω in {ω | q.a.y ω = 0}, s.Phi (s.x+b.output q ξ ω) ∂q.μ) ≤
    x.activeError C₂ + 1/10000*((w.E+s.B' (x.input.D+x.input.Y) x.U)/s.d.L +
      q.gain + (∫ ω, q.a.N ω ∂q.μ))

set_option maxHeartbeats 1500000 in
theorem adaptive_exit (a : Driver μ) (e : s.ExitReady P C K) (nz : Nonempty (Fin n))
    (h₂ : Driver.phiCoeff C 3 ≤ C₂) (hτ : Driver.phiCoeff C 3*s.τ*s.d.T ≤ 1/10000) :
    ∃ U : Rows n (n+1+1+1), Nonempty (x.AdaptiveExit a U K C₂) := by
  have ho : x.input.Optimal x.U := x.optimal
  obtain ⟨U,⟨b⟩⟩ := ho.blocks
  have hl : 10^6 ≤ s.d.L := by linarith only [e.large]
  let A := Listed.nonePrescribed s.d w.F₀
  let B := x.auxList hl e.col
  have ha : A.Prescribed U x.input.origin := fun j hj => (notMem_empty _ hj).elim
  have hb : B.Auxiliary U x.input.origin := x.auxList_ready b.whole e.eps
  have hj : ((A.S.image A.H ∪ B.S.image B.H).card:ℝ) ≤ 3*s.d.T := by
    simp only [A,Listed.nonePrescribed,image_empty,empty_union]
    exact x.auxList_card hl e.col
  have hT : 100 ≤ s.d.T := by rw [s.hT]; exact s.q.ht
  have hL : 3*s.d.T ≤ s.d.L := by
    have ht : 1 ≤ s.d.T := by linarith
    refine le_trans ?_ ((pow_le_pow_right₀ ht (by norm_num : (2:ℕ) ≤ 20)).trans e.logs)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hT]) s.T_pos.le
  have c := x.late_clip e.base nz e.budget e.positive e.coeff e.width e.scale e.drad
    e.gamma e.lambda (hj.trans hL)
  obtain ⟨q,hi,hg,_,hc,_,_,haux,_,ξ,J,ht,hgap,hu⟩ :=
    b.joint ho (e.base.eq23 w) a A B ha hb hl c
  have hi' := (Nat.cast_le.mpr hi).trans hj
  refine ⟨U,⟨⟨b,q,ξ,J,hc,hg,?_,ht,hgap,hu,
    x.eq67 a A b q e hl ha haux hc hg hi' ht hτ h₂⟩⟩⟩
  rwa [s.hT] at hi'

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11 (71). The lower exit for the active score penalty -/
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


set_option maxHeartbeats 2000000 in
theorem eq71_long (h : x.Optimal S) (c : x.LateClip p K q.j)
    (hg : Generated d q) (hj : (q.j:ℝ) ≤ 10*T N)
    (ht : Tracks s.d U x.origin w.F₀ x.height q.μ q.a 0 q.j ξ J)
    (e : s.ExitReady p C K) (r : s.PiReady p C) :
    (∫ ω in {ω | q.a.y ω = 0}, s.Pi (s.x + b.output q ξ ω) ∂q.μ) ≤
      1/10000*(s.d.a*(w.E+s.B' (x.D+x.Y) S) + x.derivative S + q.gain +
        (∫ ω, q.a.N ω ∂q.μ)) := by
  have hE : 0 ≤ w.E := mul_nonneg s.d.p_pos.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hB := s.q.bn.trans h.B'_ge
  have hd := h.derivative_nn
  have ha : 0 < s.d.a := x.ha
  have hG : 0 ≤ q.gain := integral_nonneg fun ω =>
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (q.counts ω)).trans (q.five ω)
  have hN : 0 ≤ ∫ ω, q.a.N ω ∂q.μ := integral_nonneg q.counts
  by_cases hf : s.finalRange = true
  · let A := piRows (L N) (T N) s.q.ordinary s.q.rowRatio true
    let I := A.filter (fun i => s.q.rowRatio i < T N^50/L N)
    let H := A.filter (fun i => ¬s.q.rowRatio i < T N^50/L N)
    have hi : I ⊆ A := filter_subset _ _
    have hh : H ⊆ A := filter_subset _ _
    have hlo (i) (h : i ∈ I) : s.q.rowRatio i < T N^50/L N := (mem_filter.mp h).2
    have hhi (i) (h : i ∈ H) : T N^50/L N ≤ s.q.rowRatio i := le_of_not_gt (mem_filter.mp h).2
    have h₁ := b.pi_lower_integral q h c hg hj ht hf hi r.floor hlo
    have h₂ := b.pi_upper_integral q h c hg ht hf hh r.floor hhi
    rw [s.hL,show 4*(s.d.a/T N)*(∑ i ∈ I, x.piTarget S i) =
      4*((s.d.a/T N)*(∑ i ∈ I, x.piTarget S i)) from mul_assoc _ _ _] at h₁
    rw [s.hL] at h₂
    obtain ⟨o,J₀,pf⟩ := r.frame
    obtain ⟨hr,hq⟩ := pi_remainders h e c.card hf hi
    have ha' := c.a
    rw [s.hL] at ha'
    have h₃ := pi_absorb_long s.q.hl ha' hB (le_add_of_nonneg_left hE)
      hG hN hd pf.prep.pos.le x.hc pi_age_nn
      (pi_targets h e.base.rows hf hi) (pi_frame_low h pf c.a hi hlo)
      hr hq (pi_targets h e.base.rows hf hh) (pi_frame_upper h pf hh hhi)
    have hm := r.small
    rw [← c.c] at hm
    rw [b.pi_split q ht hf]
    refine (mul_le_mul_of_nonneg_left ((add_le_add h₁ h₂).trans h₃) r.cp).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  have hz (ω) : s.Pi (s.x + b.output q ξ ω) = 0 := by
    rw [s.Pi_move,piPenalty,piRows,ite_eq_right hf,sum_empty]
  simp only [hz,integral_zero]
  positivity

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §11 (73). Simultaneous restrictions for an arbitrary prescribed list -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K C C₂ : ℝ}

structure ProbeExit (x : Chosen h t hf) (a : Driver μ) (U : Rows n m) (K C₂ : ℝ) (A : Listed s.d w.F₀) where
  b : x.input.Blocks x.U U
  q : Run s.d U x.input.origin w.F₀ x.input.height 0
  ξ : q.α → Fin m → ℝ
  J : q.α → q.α
  c : x.input.LateClip P K q.j
  generated : Generated a q
  steps : (q.j:ℝ) ≤ 8*T N
  final : q.Final a
  pay : startFactor/(8*2100)*(∑ i ∈ A.S, A.H i) ≤ q.gain
  tracks : Tracks s.d U x.input.origin w.F₀ x.input.height q.μ q.a 0 q.j ξ J
  gap : 0 ≤ x.input.upperGap q.a U q.μ (b.output q ξ)
  upper : x.input.ExitEstimate (b.loss27 q s.gamma ξ)
  pi : (∫ ω in {ω | q.a.y ω = 0}, s.Pi (s.x+b.output q ξ ω) ∂q.μ) ≤
    1/10000*(s.d.a*(w.E+s.B' (x.input.D+x.input.Y) x.U) + x.input.derivative x.U +
      q.gain + (∫ ω, q.a.N ω ∂q.μ))
  lower : (∫ ω in {ω | q.a.y ω = 0}, s.Phi (s.x+b.output q ξ ω) ∂q.μ) ≤
    x.activeError C₂ + 1/10000*((w.E+s.B' (x.input.D+x.input.Y) x.U)/s.d.L +
      q.gain + (∫ ω, q.a.N ω ∂q.μ))

set_option maxHeartbeats 1500000 in
theorem probe_exit (a : Driver μ) (e : s.ExitReady P C K) (nz : Nonempty (Fin n))
    (rπ : s.PiReady P C) (A : Listed s.d w.F₀)
    (hA : ∀ U : Rows n (n+1+1+1), cov U = x.U → A.Prescribed U x.input.origin)
    (hjA : ((A.S.image A.H).card:ℝ) ≤ 5*s.d.T)
    (h₂ : Driver.phiCoeff C 8 ≤ C₂) (hτ : Driver.phiCoeff C 8*s.τ*s.d.T ≤ 1/10000) :
    ∃ U : Rows n (n+1+1+1), Nonempty (x.ProbeExit a U K C₂ A) := by
  have ho : x.input.Optimal x.U := x.optimal
  obtain ⟨U,⟨b⟩⟩ := ho.blocks
  have hl : 10^6 ≤ s.d.L := by linarith only [e.large]
  let B := x.auxList hl e.col
  have ha : A.Prescribed U x.input.origin := hA U b.whole
  have hb : B.Auxiliary U x.input.origin := x.auxList_ready b.whole e.eps
  have hj : ((A.S.image A.H ∪ B.S.image B.H).card:ℝ) ≤ 8*s.d.T := by
    have hm := Nat.cast_le (α:=ℝ) |>.mpr
      (card_union_le (A.S.image A.H) (B.S.image B.H))
    rw [Nat.cast_add] at hm
    exact hm.trans ((add_le_add hjA (x.auxList_card hl e.col)).trans_eq (by ring))
  have hT : 100 ≤ s.d.T := by rw [s.hT]; exact s.q.ht
  have hL : 8*s.d.T ≤ s.d.L := by
    have ht : 1 ≤ s.d.T := by linarith
    refine le_trans ?_ ((pow_le_pow_right₀ ht (by norm_num : (2:ℕ) ≤ 20)).trans e.logs)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hT]) s.T_pos.le
  have c := x.late_clip e.base nz e.budget e.positive e.coeff e.width e.scale e.drad
    e.gamma e.lambda (hj.trans hL)
  obtain ⟨q,hi,hg,hf',hc,_,_,haux,hpay,ξ,J,ht,hgap,hu⟩ :=
    b.joint ho (e.base.eq23 w) a A B ha hb hl c
  have hi' := (Nat.cast_le.mpr hi).trans hj
  refine ⟨U,⟨⟨b,q,ξ,J,hc,hg,?_,hf',hpay,ht,hgap,hu,?_,
    x.eq67 a A b q e hl ha haux hc hg hi' ht hτ h₂⟩⟩⟩
  · rwa [s.hT] at hi'
  · rw [s.hT] at hi'
    exact b.eq71_long q ho hc hg (hi'.trans (mul_le_mul_of_nonneg_right (by norm_num)
      s.q.tp.le)) ht e rπ

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §14. Conditional measure on the upper exit of the actual run -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset Matrix MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {l h m : ℝ}


namespace Run
variable (q : Run d U D F m 0)

def plus : Measure q.α := ENNReal.ofReal m • q.μ.restrict {ω | q.a.y ω = m}

theorem plus_integral (hm : 1 < m) (f : q.α → ℝ) :
    (∫ ω, f ω ∂q.plus) = m * ∫ ω in {ω | q.a.y ω = m}, f ω ∂q.μ := by
  rw [plus,integral_smul_measure,ENNReal.toReal_ofReal (by linarith only [hm]),smul_eq_mul]

theorem plus_integrable {f : q.α → ℝ} (h : Integrable f q.μ) : Integrable f q.plus :=
  h.integrableOn.smul_measure ENNReal.ofReal_ne_top

theorem plus_weighted (hm : 1 < m) (f : q.α → ℝ) :
    (∫ ω, f ω ∂q.plus) = ∫ ω, q.a.y ω * f ω ∂q.μ := by
  rw [q.plus_integral hm,← integral_const_mul,← integral_indicator
    (measurableSet_eq_fun q.my measurable_const)]
  refine integral_congr_ae (q.boundary.mono fun ω h => ?_)
  dsimp only
  rcases h with he|he
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | q.a.y ω = m}
      from fun h => by change q.a.y ω = m at h; linarith only [h,he,hm]),he,zero_mul]
  rw [Set.indicator_of_mem (show ω ∈ {ω | q.a.y ω = m} from he),he]

theorem plus_prob (hm : 1 < m) : IsProbabilityMeasure q.plus := by
  have h := q.plus_weighted hm (fun _ => 1)
  rw [integral_const,smul_eq_mul,mul_one] at h
  simp only [mul_one,q.trip.base_height.2] at h
  have hne : q.plus Set.univ ≠ ⊤ := by
    intro hh
    rw [measureReal_def,hh,ENNReal.toReal_top] at h
    exact zero_ne_one h
  exact ⟨by rw [← ENNReal.ofReal_toReal hne]
            change ENNReal.ofReal (q.plus.real Set.univ) = 1
            rw [h, ENNReal.ofReal_one]⟩

theorem plus_exit : ∀ᵐ ω ∂q.plus, q.a.y ω = m := by
  let A := {ω | q.a.y ω = m}
  have ha : MeasurableSet A := measurableSet_eq_fun q.my measurable_const
  change (ENNReal.ofReal m • q.μ.restrict A) Aᶜ = 0
  rw [Measure.smul_apply,show q.μ.restrict A Aᶜ = 0 from ae_restrict_mem ha,smul_zero]

end Run
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11 (73). The incoming test on the conditional upper measure -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen.ProbeExit
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {x : Chosen h t hf} {U : Rows n m}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K C₂ : ℝ} {a : Driver μ} {A : Listed s.d w.F₀}
    (p : x.ProbeExit a U K C₂ A)


def test (ω : p.q.α) : s.d.Test where
  D := p.b.output p.q p.ξ ω
  S := x.input.height^2 • (x.U + cov (p.q.a.V ω))
  ok := by
    obtain ⟨y,lists,hy,hJ,_⟩ := p.q.trip.rates ω
    rw [←hJ]
    exact ⟨p.b.box p.q.trip p.c.eq22 p.c.Y p.c.sc.scale_ge ω,
      x.optimal.jump_caps lists hy p.c.steps p.c.gamma p.c.a p.c.sc.scale_ge⟩

theorem plus_prob : IsProbabilityMeasure p.q.plus :=
  p.q.plus_prob (by linarith only [x.input.height_bounds.1])

theorem test_S (ω : p.q.α) (hy : p.q.a.y ω = x.input.height) :
    (p.test ω).S = atExit p.q.a U ω := by
  rw [atExit,p.b.whole,hy];rfl

private theorem terminal_aux (b : x.input.Blocks x.U U)
    (q : Run s.d U x.input.origin w.F₀ x.input.height 0)
    {ξ : q.α → Fin m → ℝ} {J : q.α → q.α} (c : x.input.LateClip P K q.j)
    (ht : Tracks s.d U x.input.origin w.F₀ x.input.height q.μ q.a 0 q.j ξ J)
    (hq : q.Final a) :
    Integrable (fun ω => s.d.Fx (b.output q ξ ω) (atExit q.a U ω)) q.μ := by
  obtain ⟨y,q₀,hy,h₀,hym,rfl⟩ := hq
  exact (b.terminal x.optimal c q₀.trip a hy hym ξ J ht).1

theorem test_gap :
    Integrable (fun ω => (p.test ω).gap) p.q.plus ∧
    (∫ ω, (p.test ω).gap ∂p.q.plus) = x.input.height *
      x.input.upperGap p.q.a U p.q.μ (p.b.output p.q p.ξ) := by
  have hh : 1 < x.input.height := by linarith only [x.input.height_bounds.1]
  have hz := p.b.box (ξ:=p.ξ) p.q.trip p.c.eq22 p.c.Y p.c.sc.scale_ge
  have hi := p.q.plus_integrable (exit_common p.q.trip p.b.whole
    (p.b.atPoint_meas p.q.trip p.tracks.meas) hz (p.b.center p.tracks)
    (terminal_aux p.b p.q p.c p.tracks p.final)).1
  have he : (fun ω => s.d.gap (p.b.output p.q p.ξ ω) (atExit p.q.a U ω)) =ᵐ[p.q.plus]
      (fun ω => (p.test ω).gap) := by
    filter_upwards [p.q.plus_exit] with ω hw
    rw [LogData.Test.gap,p.test_S ω hw]
    rfl
  refine ⟨hi.congr he,?_⟩
  rw [← integral_congr_ae he,p.q.plus_integral hh]
  rfl

theorem test_variance (ω : p.q.α) (i : Fin k) :
    quad (p.test ω).S (s.d.v i) =
      x.input.height^2 * (quad x.U (s.d.v i) + quad (cov (p.q.a.V ω)) (s.d.v i)) := by
  simp only [test,quad,smul_mulVec,dotProduct_smul,smul_eq_mul,
    Matrix.add_mulVec,dotProduct_add]

end Slicing.Paper.Signing.Chosen.ProbeExit
end
end

@[expose] public section

/-! # §§11, 14. Displacement of a surviving row at the upper exit -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen.ProbeExit
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {x : Chosen h t hf} {U : Rows n m}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K C₂ : ℝ} {a : Driver μ} {A : Listed s.d w.F₀}
    (p : x.ProbeExit a U K C₂ A)


def clipped (i : Fin k) (ω : p.q.α) : Prop :=
  1/s.d.T^3 < |x.input.change x.U p.q.a (p.b.output p.q p.ξ) i ω|

private theorem shift_bound {a v d e u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 ≤ v)
    (he : e^2 ≤ u^2*d) :
    (a+e)^2+v ≤ (1+u)*(a^2+v)+2*u*d := by
  have hi := mul_le_mul_of_nonneg_right hu' (sq_nonneg e)
  apply le_of_mul_le_mul_left _ hu
  linarith only [he,hi,sq_nonneg (u*a-e),mul_nonneg (sq_nonneg u) hv]

set_option maxHeartbeats 700000 in
theorem test_denominator (i : Fin k) (ω : p.q.α) (hh : ¬p.clipped i ω) :
    (s.d.ell i + s.d.v i ⬝ᵥ (p.test ω).D)^2 + s.d.ε^2 + quad (p.test ω).S (s.d.v i) ≤
    (1+1/s.d.T^3) * ((x.input.μ i + p.q.a.projection x.input.origin (s.d.v i) ω)^2 +
      s.d.ε^2 + x.input.height^2*(quad x.U (s.d.v i)+quad (cov (p.q.a.V ω)) (s.d.v i))) +
      2*(1/s.d.T^3)*x.input.l2 x.U i := by
  let e := s.d.v i ⬝ᵥ (p.b.output p.q p.ξ ω - p.q.a.X ω)
  have hT : 1 ≤ s.d.T := by rw [s.hT]; exact s.q.tg
  have hu := one_le_pow₀ hT (n:=3)
  have hl := x.optimal.l2_pos i
  have he : e^2 ≤ (1/s.d.T^3)^2 * x.input.l2 x.U i := by
    unfold clipped at hh
    have hz := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hh) 2
    rw [sq_abs,change,Trip.scaled_dot (c:=x.input.l2 x.U) x.optimal.l2_pos] at hz
    exact (div_le_iff₀ hl).mp hz
  have hid : s.d.ell i + s.d.v i ⬝ᵥ (p.test ω).D =
      x.input.μ i + p.q.a.projection x.input.origin (s.d.v i) ω + e := by
    simp only [test,Height.Input.μ,w.g_eq,History.projection,origin,e,
      dotProduct_sub,dotProduct_add,show s.data.d.v = s.d.v from rfl,
      show s.data.d.ell = s.d.ell from rfl]
    ring
  rw [hid,← p.test_variance ω i,add_assoc,add_assoc _ (s.d.ε^2) (quad _ _)]
  exact shift_bound (one_div_pos.mpr (zero_lt_one.trans_le hu))
    ((div_le_one (zero_lt_one.trans_le hu)).mpr hu)
    (add_nonneg (sq_nonneg _) (quad_nn (p.test ω).ok.2.1 _)) he

end Slicing.Paper.Signing.Chosen.ProbeExit
end
end

@[expose] public section

/-! # §14. The cubic harmonic polynomial for a conditional upper increment -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset Matrix MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {l h m : ℝ}


def plusTest (y x q : ℝ) := y*x^2 - y^3/3*q

namespace Driver
variable (b : Driver P) {r : ℕ}

def Cubic : Prop :=
  ∀ {a m : ℝ}, 0 < a → a < m →
    Integrable (fun ω => (b.duration a m ω:ℝ)*b.endpoint a m ω) P ∧
    (∫ ω, (b.duration a m ω:ℝ)*b.endpoint a m ω ∂P) = a*(m^2-a^2)/3

private theorem test_horizontal (V : Rows n r) (v : Fin n → ℝ) (x y : ℝ) (a : NNReal) :
    (∫ g, plusTest y (x+v ⬝ᵥ horizontal V a g) (quad (cov V) v) ∂law r) =
      plusTest y x (quad (cov V) v) + ((a:ℝ)*y)*quad (cov V) v := by
  have hi := horizontal_integrable V v a
  have hj := horizontal_sq_integrable V v a
  have hk : Integrable (fun g => x^2+2*x*(v ⬝ᵥ horizontal V a g)) (law r) :=
    (integrable_const _).add (hi.const_mul _)
  simp_rw [plusTest,add_sq]
  erw [integral_sub ((hk.add hj).const_mul _) (integrable_const _),
    integral_const_mul,integral_add hk hj,integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul (2*x),horizontal_mean,horizontal_sq_mean,integral_const,integral_const,
    probReal_univ,one_smul,one_smul]
  ring

private theorem cubic_law (hc : b.Cubic) (hlh : l < h) (hhm : h < m) (x q : ℝ) :
    (∫ ω, (plusTest (l+b.endpoint (h-l) (m-l) ω) x q +
      ((b.duration (h-l) (m-l) ω:ℝ)*(l+b.endpoint (h-l) (m-l) ω))*q) ∂P) =
      plusTest h x q := by
  have ha := sub_pos.mpr hlh
  have hab := sub_lt_sub_right hhm l
  obtain ⟨hi,he⟩ := hc ha hab
  obtain ⟨hj,hf⟩ := b.height_law hlh hhm (fun y => plusTest y x q)
  have hu := (b.duration_integrable (h-l) (ha.trans hab)).mul_const l
  simp_rw [mul_add (↑(b.duration _ _ _) : ℝ)]
  erw [integral_add hj ((hu.add hi).mul_const _),hf,integral_mul_const,integral_add hu hi,
    integral_mul_const,he,b.duration_mean ha hab]
  have hn := (ha.trans hab).ne'
  unfold plusTest
  field_simp
  ring

theorem test_one (hc : b.Cubic) (hlh : l < h) (hhm : h < m)
    (V : Rows n r) (v : Fin n → ℝ) (X D : Fin n → ℝ) (x y : ℝ)
    (hi : Integrable (fun z => plusTest (b.nextY l h m y z.1)
      (x + v ⬝ᵥ (b.nextX V l h m y X z-D)) (quad (cov V) v)) (P.prod (law r))) :
    (∫ z, plusTest (b.nextY l h m y z.1)
      (x + v ⬝ᵥ (b.nextX V l h m y X z-D)) (quad (cov V) v) ∂P.prod (law r)) =
      plusTest y (x + v ⬝ᵥ (X-D)) (quad (cov V) v) := by
  rw [integral_prod _ hi]
  by_cases hy : y = h
  · subst y
    simp only [nextY,nextX,ite_true,add_sub_right_comm X,dotProduct_add,← add_assoc x,
      displacement,test_horizontal]
    exact b.cubic_law hc hlh hhm _ _
  simp [nextY,nextX,hy]

end Driver
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §14. Conditional upper moments under predictable covariance jumps -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset Matrix MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {l h m : ℝ}


namespace Run
variable (q : Run d U D F m h) (b : Driver P)

def plusProbe (v : Fin n → ℝ) (x : ℝ) (ω : q.α) :=
  plusTest (q.a.y ω) (x+q.a.projection D v ω) (q.a.variance U v ω)

theorem proj_int (hm : 3/2 ≤ m) (hm' : m ≤ 2) (v : Fin n → ℝ) :
    Integrable (q.a.projection D v) q.μ := by
  have ht := q.trip.tilted v hm hm' zero_lt_one
  exact ((memLp_two_iff_integrable_sq ht.mx.aestronglyMeasurable).mpr ht.ix).integrable
    (by norm_num)

theorem plusProbe_int (hm : 3/2 ≤ m) (hm' : m ≤ 2) (v : Fin n → ℝ) (x : ℝ) :
    Integrable (q.plusProbe v x) q.μ := by
  have ht := q.trip.tilted v hm hm' zero_lt_one
  have hx : Integrable (fun ω => (x+q.a.projection D v ω)^2) q.μ := by
    simp_rw [add_sq]
    exact ((integrable_const _).add ((q.proj_int hm hm' v).const_mul _)).add ht.ix
  have hy : ∀ᵐ ω ∂q.μ, ‖q.a.y ω‖ ≤ |h|+|m| := by
    filter_upwards [q.boundary] with ω hω
    rw [Real.norm_eq_abs]
    rcases hω with he|he <;> rw [he] <;> linarith only [abs_nonneg h,abs_nonneg m]
  have hz : ∀ᵐ ω ∂q.μ, ‖(q.a.y ω)^3/3‖ ≤ (|h|+|m|)^3/3 := by
    filter_upwards [hy] with ω hω
    rw [norm_div,norm_pow,show ‖(3:ℝ)‖ = 3 by norm_num]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hω _) (by norm_num)
  have hi := hx.bdd_mul q.my.aestronglyMeasurable hy
  have hj := ht.ir.bdd_mul ((q.my.pow_const 3).div_const 3).aestronglyMeasurable hz
  exact hi.sub hj

set_option maxHeartbeats 750000 in
theorem plusProbe_advance (hc : b.Cubic) (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (v : Fin n → ℝ) (x : ℝ) (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) :
    (∫ ω, (q.advance b hl hlh hhm).plusProbe v x ω ∂(q.advance b hl hlh hhm).μ) =
    ∫ ω, q.plusProbe v x ω ∂q.μ := by
  let A := fun ω => combine U (q.a.V ω)
  let f := fun z : q.α × Ω × (Fin (t+q.r) → ℝ) => plusTest (b.nextY l h m (q.a.y z.1) z.2.1)
    (x + v ⬝ᵥ (b.nextX (A z.1) l h m (q.a.y z.1) (q.a.X z.1) z.2-D)) (quad (cov (A z.1)) v)
  have he : (q.advance b hl hlh hhm).plusProbe v x = f := by
    funext z
    unfold f A
    rw [cov_combine]
    rfl
  rw [he]
  have hi := (q.advance b hl hlh hhm).plusProbe_int hm hm' v x
  rw [he] at hi
  change Integrable f (q.μ.prod (P.prod (law (t+q.r)))) at hi
  change (∫ z, f z ∂q.μ.prod (P.prod (law (t+q.r)))) = _
  rw [integral_prod f hi]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae] with ω hω
  have hr := b.test_one hc hlh hhm (A ω) v (q.a.X ω) D x (q.a.y ω) hω
  unfold f
  rw [hr]
  unfold A
  rw [cov_combine]
  rfl

theorem plusProbe_mark (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (v : Fin n → ℝ) (x : ℝ) (c : Selection d U F h) (hh : 1/d.L^3 ≤ h) (hu : h ≤ 1/2) :
    (∫ ω, (q.mark c hh hu).plusProbe v x ω ∂(q.mark c hh hu).μ) ≤
      ∫ ω, q.plusProbe v x ω ∂q.μ := by
  refine integral_mono_ae ((q.mark c hh hu).plusProbe_int hm hm' v x) (q.plusProbe_int hm hm' v x) ?_
  filter_upwards [q.boundary] with ω hω
  have hy : 0 ≤ q.a.y ω := by rcases hω with he|he <;> linarith only [he,c.hh,hm]
  have hs : q.a.variance U v ω ≤ (q.mark c hh hu).a.variance U v ω := by
    change _ ≤ quad (cov U + cov (combine (q.a.V ω) ((q.menu c).factor ω))) v
    rw [cov_combine,←add_assoc]
    unfold quad
    rw [add_mulVec,dotProduct_add]
    exact le_add_of_nonneg_right (quad_nn (factor_psd _) _)
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (q.a.y ω)^3/3))

theorem plusProbe_bound (hc : b.Cubic) (hg : q.Generated b) (hm : 3/2 ≤ m) (hm' : m ≤ 2)
    (v : Fin n → ℝ) (x : ℝ) :
    (∫ ω, q.plusProbe v x ω ∂q.μ) ≤ x^2 := by
  induction hg with
  | start =>
    have hh : 0 ≤ quad (cov U + cov (0 : Rows n 0)) v :=
      quad_nn ((factor_psd _).add (factor_psd _)) _
    change (∫ _ : Unit, plusTest 1 (x+v ⬝ᵥ (D-D)) (quad (cov U+cov (0 : Rows n 0)) v)
      ∂Measure.dirac ()) ≤ _
    rw [integral_const,probReal_univ,one_smul,sub_self,dotProduct_zero,add_zero,plusTest]
    linarith only [hh]
  | @advance y l q _ hl hly hym ih =>
    rw [q.plusProbe_advance b hc hm hm' v x hl hly hym]
    exact ih
  | @mark y q _ c hh hu ih =>
    exact (q.plusProbe_mark hm hm' v x c hh hu).trans ih

end Run
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §14. The cubic space-time harmonic polynomial -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {a m : ℝ}


def cubic (t : ℝ≥0) (x : ℝ) : ℝ := x^3-3*(t:ℝ)*x

theorem cubic_int (x : ℝ) (s : ℝ≥0) (u : ℝ≥0) :
    Integrable (cubic s) (gaussianReal x u) := by
  have hi : Integrable (fun z => z) (gaussianReal x u) := by
    simpa only [pow_one] using gaussian_pow_integrable x u 1
  exact (gaussian_pow_integrable x u 3).sub (hi.const_mul _)

theorem cubic_int_sq (x : ℝ) (s u : ℝ≥0) :
    Integrable (fun z => (cubic s z)^2) (gaussianReal x u) := by
  refine (((gaussian_pow_integrable x u 6).add ((gaussian_pow_integrable x u 4).const_mul
    (-6*(s:ℝ)))).add ((gaussian_pow_integrable x u 2).const_mul (9*(s:ℝ)^2))).congr
      (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply,cubic]
  ring

theorem cubic_gauss (x : ℝ) (s u : ℝ≥0) :
    (∫ z, cubic (s+u) z ∂gaussianReal x u) = cubic s x := by
  have hz : (∫ z, z^3 ∂gaussianReal 0 u) = 0 := by
    apply eq_zero_of_neg_eq
    have h := integral_map (μ:=gaussianReal 0 u) (φ:=fun z => -z) (f:=fun z => z^3)
      (by fun_prop) (by fun_prop)
    rw [gaussianReal_map_neg,neg_zero] at h
    simpa only [show ∀ z : ℝ, (-z)^3 = -(z^3) from fun _ => by ring,integral_neg] using h.symm
  have h₁ : Integrable (fun z => z) (gaussianReal 0 u) := by
    simpa only [pow_one] using gaussian_pow_integrable 0 u 1
  have he (z : ℝ) : cubic (s+u) (x+z) =
      z^3 + 3*x*z^2 + (3*x^2-3*(s+u:ℝ))*z + (x^3-3*(s+u:ℝ)*x) := by
    rw [cubic,NNReal.coe_add];ring
  have hi := gaussian_pow_integrable 0 u 3
  have hj := (gaussian_pow_integrable 0 u 2).const_mul (3*x)
  have hk := h₁.const_mul (3*x^2-3*(s+u:ℝ))
  have hm : Measurable (cubic (s+u)) := by unfold cubic; fun_prop
  have hp : (gaussianReal 0 u).map (fun z => x+z) = gaussianReal x u := by
    rw [gaussianReal_map_const_add,zero_add]
  rw [←hp,integral_map (by fun_prop) hm.aestronglyMeasurable]
  simp_rw [he]
  have h₁' := integral_add' (μ:=gaussianReal 0 u) ((hi.add hj).add hk)
    (integrable_const (x^3-3*(s+u:ℝ)*x))
  rw [integral_add' (hi.add hj) hk,integral_add' hi hj,integral_const_mul,
    integral_const_mul,hz,gaussian_sq,integral_id_gaussianReal,integral_const,
    probReal_univ,one_smul] at h₁'
  simp only [Pi.add_apply] at h₁'
  exact h₁'.trans (by unfold cubic;ring)

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §14. Optional sampling of the cubic polynomial -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {a m : ℝ}


theorem cubic_gauss_sq (x : ℝ) (s u : ℝ≥0) :
    cubic s x ^2 ≤ ∫ z, (cubic (s+u) z)^2 ∂gaussianReal x u := by
  have hi := (cubic_int x (s+u) u).const_mul (2*cubic s x)
  have hj := integrable_const (μ:=gaussianReal x u) (cubic s x ^2)
  have hh := integral_mono (hi.sub hj) (cubic_int_sq x (s+u) u)
    (fun z => by simp only [Pi.sub_apply]; linarith only [sq_nonneg (cubic s x - cubic (s+u) z)])
  rw [integral_sub' hi hj,integral_const_mul,cubic_gauss,integral_const,
    probReal_univ,one_smul] at hh
  linarith only [hh]

omit [IsProbabilityMeasure P] in
theorem cubicB_int (s : ℝ≥0) : Integrable (fun ω => cubic s (b.B s ω)) P :=
  (integrable_map_measure (g:=cubic s)
    (by unfold cubic;fun_prop) (b.meas s).aemeasurable).mp
      (by rw [(b.pre.hasLaw_eval s).map_eq];exact cubic_int _ _ _)

omit [IsProbabilityMeasure P] in
theorem cubicB_sq (s : ℝ≥0) : Integrable (fun ω => (cubic s (b.B s ω))^2) P :=
  (integrable_map_measure (g:=fun x => (cubic s x)^2)
    (by unfold cubic;fun_prop) (b.meas s).aemeasurable).mp
      (by rw [(b.pre.hasLaw_eval s).map_eq];exact cubic_int_sq _ _ _)

theorem cubicB_step (s u : ℝ≥0) {A : Set (Set.Iic s → ℝ)} (hA : MeasurableSet A) :
    (∫ ω in past b.B s ⁻¹' A, cubic (s+u) (b.B (s+u) ω) ∂P) =
      ∫ ω in past b.B s ⁻¹' A, cubic s (b.B s ω) ∂P := by
  have hc : Continuous (cubic (s+u)) := by unfold cubic;fun_prop
  rw [increment_integral_gaussian b.pre b.meas s u hA hc (b.cubicB_int _)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [← integral_map (φ:=fun z => b.B s ω+z) (μ:=gaussianReal 0 u)
    (by fun_prop) hc.measurable.aestronglyMeasurable,
    gaussianReal_map_const_add,zero_add,cubic_gauss]

theorem cubicB_sq_step : b.Sub (fun s ω => (cubic s (b.B s ω))^2) := by
  intro s u A hA
  have hc : Continuous (fun z => (cubic (s+u) z)^2) := by unfold cubic;fun_prop
  obtain ⟨hi,he⟩ := increment_integral_aux b.pre b.meas s u hA hc (b.cubicB_sq _)
  rw [he]
  refine integral_mono (b.cubicB_sq _).integrableOn hi.integrableOn (fun ω => ?_)
  rw [← integral_map (φ:=fun z => b.B s ω+z) (μ:=gaussianReal 0 u)
    (by fun_prop) hc.measurable.aestronglyMeasurable,
    gaussianReal_map_const_add,zero_add]
  exact cubic_gauss_sq _ _ _

theorem cubicB_stop (a m : ℝ) (t : ℝ≥0) :
    Integrable (fun ω => cubic (b.stop a m t ω) (b.B (b.stop a m t ω) ω)) P ∧
    (∫ ω, cubic (b.stop a m t ω) (b.B (b.stop a m t ω) ω) ∂P) = 0 := by
  let X := fun s ω => cubic s (b.B s ω)
  have hz : (∫ ω, X 0 ω ∂P) = 0 := by simp [X,cubic,b.zero]
  rcases eq_or_ne t 0 with rfl|ht
  · have he (ω) : b.stop a m 0 ω = 0 := le_antisymm (b.stop_le a m 0 ω) zero_le
    simp only [he]
    exact ⟨b.cubicB_int _,hz⟩
  have hi := b.rounded_mean a m (pos_of_ne_zero ht) X b.cubicB_int
    (fun s u _ h => (b.cubicB_step s u h).ge)
  have hj := b.rounded_mean a m (pos_of_ne_zero ht) (fun s ω => (X s ω)^2)
    b.cubicB_sq b.cubicB_sq_step
  have hk := b.rounded_mean a m (pos_of_ne_zero ht) (fun s ω => -X s ω)
    (fun s => (b.cubicB_int s).neg) (by
      intro s u A hA
      rw [integral_neg,integral_neg]
      exact neg_le_neg (b.cubicB_step s u hA).le)
  have hl (ω) : Continuous (fun s => X s ω) := by
    have := b.cont ω
    unfold X cubic
    fun_prop
  obtain ⟨hh,he⟩ := mean_limit (fun n => (hi n).1) (fun n => (hj n).1)
    (fun n => (hj n).2.2)
    (Y:=fun ω => X (b.stop a m t ω) ω)
    (fun ω => ((hl ω).tendsto _).comp (b.rounded_tendsto a m t ω))
  have h₁ (n) : (∫ ω, X (b.rounded a m t n ω) ω ∂P) = 0 := by
    have hn := (hk n).2.1
    rw [integral_neg,integral_neg,hz,neg_le_neg_iff] at hn
    exact le_antisymm hn (hz.symm.trans_le (hi n).2.1)
  simp_rw [h₁] at he
  exact ⟨hh,tendsto_nhds_unique he tendsto_const_nhds⟩

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §14. Exact mean duration weighted by the upper endpoint -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {a m : ℝ}


theorem cubic_exit (ha : 0 < a) (ham : a < m) :
    Integrable (fun ω => cubic (b.duration a m ω) (b.B (b.duration a m ω) ω)) P ∧
    (∫ ω, cubic (b.duration a m ω) (b.B (b.duration a m ω) ω) ∂P) = 0 := by
  have hm := ha.trans ham
  have hg := (integrable_const (m^3)).add
    ((b.duration_integrable a hm).const_mul (3*m))
  obtain ⟨hi,ht⟩ := b.limit ha ham (fun t ω => cubic t (b.B t ω))
    (fun t => (b.cubicB_stop a m t).1) hg (fun t => by
      filter_upwards [b.stop_le_duration ha ham t] with ω hω
      have hh := b.stop_abs ha ham t ω
      rw [cubic]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hh _
      rw [abs_mul,abs_of_nonneg (by positivity)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr hω) (by norm_num : (0:ℝ) ≤ 3))
        hh (abs_nonneg _) (by positivity)).trans_eq ?_
      ring)
  simp_rw [fun t => (b.cubicB_stop a m t).2] at ht
  exact ⟨hi,tendsto_nhds_unique ht tendsto_const_nhds⟩

theorem duration_endpoint (ha : 0 < a) (ham : a < m) :
    Integrable (fun ω => (b.duration a m ω:ℝ)*b.endpoint a m ω) P ∧
    (∫ ω, (b.duration a m ω:ℝ)*b.endpoint a m ω ∂P) = a*(m^2-a^2)/3 := by
  obtain ⟨hi,he⟩ := b.cubic_exit ha ham
  obtain ⟨hj,hz⟩ := b.exit_first ha ham
  let c := m^2-3*a*m+3*a^2
  let d := a*(m-2*a)*(m-a)
  let g := fun ω => c*b.B (b.duration a m ω) ω + d + 3*a*(b.duration a m ω:ℝ) -
    cubic (b.duration a m ω) (b.B (b.duration a m ω) ω)
  have h₁ := (hj.const_mul c).add (integrable_const d)
  have h₂ := (b.duration_integrable a (ha.trans ham)).const_mul (3*a)
  have hi' : Integrable g P := (h₁.add h₂).sub hi
  have h : (fun ω => (b.duration a m ω:ℝ)*b.endpoint a m ω) =ᵐ[P] fun ω => g ω/3 := by
    filter_upwards [b.duration_boundary ha ham] with ω hω
    simp only [g,c,d,cubic,endpoint]
    rcases hω with h|h <;>
      rw [show b.B (b.duration a m ω) ω = _ from eq_sub_of_add_eq' h] <;> ring
  refine ⟨(hi'.div_const _).congr h.symm,?_⟩
  rw [integral_congr_ae h,integral_div]
  have hu := integral_sub' (h₁.add h₂) hi
  rw [he,integral_add' h₁ h₂,
    integral_add' (hj.const_mul _) (integrable_const _),integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_const_mul,hz,b.duration_mean ha ham] at hu
  have hu' : (∫ ω, g ω ∂P) = _ := hu
  rw [hu']
  unfold d
  ring

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §14. Simultaneous conditional centering and quadratic estimate -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset Matrix MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n k t : ℕ} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {F : Finset (Fin n)} {l h m : ℝ}


namespace Run
variable (q : Run d U D F m 0) (b : Driver P)

private theorem linear_coefficient {a b : ℝ} (h : ∀ x : ℝ, x*a ≤ b) : a = 0 := by
  by_contra hn
  have hh := h ((b+1)/a)
  rw [div_mul_cancel₀ _ hn] at hh
  linarith only [hh]

set_option maxHeartbeats 1100000 in
theorem plus_moments (hg : q.Generated b)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) (v : Fin n → ℝ) :
    Integrable (q.a.projection D v) q.plus ∧
    Integrable (fun ω => (q.a.projection D v ω)^2) q.plus ∧
    Integrable (fun ω => quad (cov (q.a.V ω)) v) q.plus ∧
    (∫ ω, q.a.projection D v ω ∂q.plus) = 0 ∧
    (∫ ω, (q.a.projection D v ω)^2 ∂q.plus) ≤
      2*(quad (cov U) v + ∫ ω, quad (cov (q.a.V ω)) v ∂q.plus) := by
  have hc : b.Cubic := fun ha ham => b.duration_endpoint ha ham
  have hm₁ : 1 < m := by linarith only [hm]
  haveI := q.plus_prob hm₁
  have ht := q.trip.tilted v hm hm' zero_lt_one
  have hi := q.plus_integrable (q.proj_int hm hm' v)
  have hi₂ := q.plus_integrable ht.ix
  have hv := q.plus_integrable ht.ir
  have he : q.a.variance U v = fun ω => quad (cov U) v + quad (cov (q.a.V ω)) v := by
    funext ω; rw [History.variance,quad,add_mulVec,dotProduct_add]; rfl
  have hw : Integrable (fun ω => quad (cov (q.a.V ω)) v) q.plus := by
    rw [he] at hv
    exact (hv.sub (integrable_const (quad (cov U) v))).congr
      (ae_of_all _ fun ω => add_sub_cancel_left _ _)
  refine ⟨hi,hi₂,hw,?_⟩
  have hq (x : ℝ) : (∫ ω, ((x + q.a.projection D v ω)^2 -
      m^2/3*q.a.variance U v ω) ∂q.plus) ≤ x^2 := by
    rw [q.plus_weighted hm₁]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (q.plusProbe_bound b hc hg hm hm' v x)
    filter_upwards [q.boundary] with ω hω
    rw [plusProbe,plusTest]
    rcases hω with h|h <;> rw [h] <;> ring
  have hu (x : ℝ) : x*(∫ ω, q.a.projection D v ω ∂q.plus) ≤
      (m^2/3*(∫ ω, q.a.variance U v ω ∂q.plus) -
        (∫ ω, (q.a.projection D v ω)^2 ∂q.plus))/2 := by
    have hx := hq x
    have hi₁ : Integrable (fun ω => x^2+2*x*q.a.projection D v ω) q.plus :=
      (integrable_const _).add (hi.const_mul _)
    have hi₃ : Integrable (fun ω => (x+q.a.projection D v ω)^2) q.plus := by
      simp_rw [add_sq]; exact hi₁.add hi₂
    rw [integral_sub hi₃ (hv.const_mul _),integral_const_mul] at hx
    simp_rw [add_sq] at hx
    rw [integral_add hi₁ hi₂,integral_add (integrable_const _) (hi.const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul] at hx
    linarith only [hx]
  refine ⟨linear_coefficient hu,?_⟩
  have hv₀ : 0 ≤ ∫ ω, q.a.variance U v ω ∂q.plus :=
    integral_nonneg fun ω => quad_nn ((factor_psd _).add (factor_psd _)) _
  have hn : m^2/3 ≤ 2 := by
    linarith only [pow_le_pow_left₀ (by linarith only [hm] : 0 ≤ m) hm' 2]
  have hi₀ : (∫ ω, (q.a.projection D v ω)^2 ∂q.plus) ≤
      2*(∫ ω, q.a.variance U v ω ∂q.plus) := by
    linarith only [hu 0,mul_le_mul_of_nonneg_right hn hv₀]
  rw [he,integral_add (integrable_const _) hw,integral_const,probReal_univ,one_smul] at hi₀
  exact hi₀

end Run
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §11 (73). Conditional clipping counts and variance sums -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen.ProbeExit
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {x : Chosen h t hf} {U : Rows n m}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K C₂ : ℝ} {a : Driver μ} {A : Listed s.d w.F₀}
    (p : x.ProbeExit a U K C₂ A)


theorem clipped_meas (i : Fin k) : MeasurableSet {ω | p.clipped i ω} := by
  have hZ : Measurable (p.b.output p.q p.ξ) := p.b.atPoint_meas p.q.trip p.tracks.meas
  have hX := p.q.mX
  have hm : Measurable (x.input.change x.U p.q.a (p.b.output p.q p.ξ) i) := by
    unfold change dotProduct
    fun_prop
  exact measurableSet_lt measurable_const hm.abs

theorem clipped_sum :
    (∑ i, p.q.plus.real {ω | p.clipped i ω}) ≤ 2*s.d.T^6*
      ((s.B' (x.input.D+x.input.Y) x.U + (∫ ω, p.q.a.N ω ∂p.q.μ))/s.d.L^190) := by
  haveI := p.plus_prob
  have hc := p.b.clipped x.optimal p.c p.tracks
  have ht := s.T_pos
  have hh : 1 < x.input.height := by linarith only [x.input.height_bounds.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc.2 (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  let e := x.input.change x.U p.q.a (p.b.output p.q p.ξ) i
  have hi : Integrable (fun ω => (e ω)^2) p.q.μ := hc.1.square i
  have h₁ := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => sq_nonneg _) (p.q.plus_integrable hi) ((1/s.d.T^3)^2)
  have h₂ : (∫ ω, (e ω)^2 ∂p.q.plus) ≤ 2*(∫ ω, (e ω)^2 ∂p.q.μ) := by
    rw [p.q.plus_integral hh]
    exact mul_le_mul x.input.height_bounds.2.le
      (setIntegral_le_integral hi (ae_of_all _ fun ω => sq_nonneg _))
      (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  have hs : {ω | p.clipped i ω} ⊆ {ω | (1/s.d.T^3)^2 ≤ (e ω)^2} := by
    intro ω hω
    have h₃ := pow_le_pow_left₀ (by positivity)
      (show 1/s.d.T^3 ≤ |e ω| from le_of_lt hω) 2
    rwa [sq_abs] at h₃
  refine (measureReal_mono hs).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < (1/s.d.T^3)^2 by positivity)
  refine (h₁.trans h₂).trans_eq ?_
  change 2*(∫ ω, (e ω)^2 ∂p.q.μ) = _ * (2*s.d.T^6*(∫ ω, (e ω)^2 ∂p.q.μ))
  field_simp

theorem rate_int (i : Fin k) :
    Integrable (fun ω => quad (cov (p.q.a.V ω)) (s.d.v i)) p.q.plus :=
  (p.q.plus_moments a p.generated (by linarith only [x.input.height_bounds.1])
    x.input.height_bounds.2.le (s.d.v i)).2.2.1

theorem rate_sum :
    (∑ i, (∫ ω, quad (cov (p.q.a.V ω)) (s.d.v i) ∂p.q.plus) / x.input.l2 x.U i) ≤
      2*(6*(∫ ω, p.q.a.N ω ∂p.q.μ) + s.B' (x.input.D+x.input.Y) x.U/s.d.L^100) := by
  haveI := p.plus_prob
  have hh : 1 < x.input.height := by linarith only [x.input.height_bounds.1]
  obtain ⟨C,hr,hC⟩ := p.c.rows
  obtain ⟨_,_,hi,hb⟩ := x.optimal.eq26 hr p.c.card p.c.eq22 p.c.a hC p.c.sc.scale_ge
    p.c.gamma p.b.whole p.c.steps p.q.trip
  let X := p.q.a.terminalMoment s.d (x.input.l2 x.U) x.input.height
  have hn (ω) : 0 ≤ X ω := by
    unfold X History.terminalMoment
    refine add_nonneg (sum_nonneg fun i _ =>
      div_nonneg (sq_nonneg _) (x.optimal.l2_pos i).le) ?_
    split
    · exact sum_nonneg fun i _ =>
        div_nonneg (quad_nn (factor_psd _) _) (x.optimal.l2_pos i).le
    exact le_rfl
  have he : (∫ ω, X ω ∂p.q.plus) ≤ 2*(∫ ω, X ω ∂p.q.μ) := by
    rw [p.q.plus_integral hh]
    exact mul_le_mul x.input.height_bounds.2.le
      (setIntegral_le_integral hi (ae_of_all _ hn)) (integral_nonneg hn) (by norm_num)
  simp_rw [← integral_div]
  have hj (i) (_ : i ∈ univ) := (p.rate_int i).div_const (x.input.l2 x.U i)
  rw [← integral_finsetSum _ hj]
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
  refine integral_mono_ae (integrable_finsetSum _ hj) (p.q.plus_integrable hi) ?_
  filter_upwards [p.q.plus_exit] with ω hω
  unfold X History.terminalMoment
  rw [ite_eq_left hω]
  exact le_add_of_nonneg_left (sum_nonneg fun i _ =>
    div_nonneg (sq_nonneg _) (x.optimal.l2_pos i).le)

end Slicing.Paper.Signing.Chosen.ProbeExit
end
end
