module

public import Slicing.PaperOutgoingFixed

@[expose] public section

/-! # §8 (45). Rotation of the two Gaussian variables in the scale mixture. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Student
open MeasureTheory ProbabilityTheory Real Finset

abbrev N₀ := gaussianReal 0 1
abbrev N₂ := N₀.prod N₀

def rot (a b : ℝ) (z : ℝ × ℝ) := (a*z.1 - b*z.2,b*z.1 + a*z.2)

theorem rotation {a b : ℝ} (h : a^2+b^2=1) : MeasurePreserving (rot a b) N₂ N₂ := by
  let V : Clip.Rows 2 2 := ![![a,-b],![b,a]]
  let W : Clip.Rows 2 2 := ![![1,0],![0,1]]
  have hv : Clip.cov V = Clip.cov W := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V,W,Clip.cov,Fin.sum_univ_two] <;> linarith only [h]
  let p := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have hp : MeasurePreserving p (Slicing.Body.law 2) N₂ := measurePreserving_piFinTwo _
  have he : Clip.vector W = id := by
    funext g i
    fin_cases i <;> simp [Clip.vector,Clip.gaussian,W,Fin.sum_univ_two]
  have hy : MeasurePreserving (Clip.vector V) (Slicing.Body.law 2) (Slicing.Body.law 2) :=
    ⟨(Clip.vector_continuous V).measurable,by rw [Clip.vector_law_eq hv,he,Measure.map_id]⟩
  have hrot : rot a b = p ∘ Clip.vector V ∘ p.symm := by
    funext z
    obtain ⟨x,rfl⟩ := p.surjective z
    simp only [Function.comp_apply,MeasurableEquiv.symm_apply_apply]
    change (a*x 0-b*x 1,b*x 0+a*x 1) = (Clip.vector V x 0,Clip.vector V x 1)
    simp [V,Clip.vector,Clip.gaussian,Fin.sum_univ_two,sub_eq_add_neg]
  rw [hrot]
  exact hp.comp (hy.comp (hp.symm p))

theorem int_sq : Integrable (fun x : ℝ => x^2) N₀ :=
  (IsGaussian.memLp_two_id (μ:=N₀)).integrable_sq

theorem mean_sq : (∫ x : ℝ, x^2 ∂N₀) = 1 := by
  have h := variance_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa [id_def,integral_id_gaussianReal] using h

def Q (d x : ℝ) := log (x^2+d)

theorem int_Q {d : ℝ} (hd : 0 < d) :
    Integrable (Q d) N₀ ∧ Integrable (fun x => x*Q d x) N₀ ∧
      Integrable (fun x => x^2*Q d x) N₀ := by
  have hum (x : ℝ) : |Q d x| ≤ x^2 + (d + |log d|) := by
    rw [Q,abs_le]
    constructor
    · linarith only [Real.log_le_log hd (by linarith [sq_nonneg x] : d ≤ x^2+d),
        neg_abs_le (log d),sq_nonneg x,hd]
    linarith only [Real.log_le_self (show 0 ≤ x^2+d by positivity),abs_nonneg (log d)]
  have hq : Integrable (Q d) N₀ :=
    (int_sq.add (integrable_const (d+|log d|))).mono'
      (by apply Measurable.aestronglyMeasurable; unfold Q; fun_prop) (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hum x))
  have hf : Integrable (fun x : ℝ => x^4) N₀ := by
    simpa [id_def,Real.norm_eq_abs,show ∀ x : ℝ, |x|^4 = x^4 by intro x; rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_abs,pow_mul]] using
      (IsGaussian.memLp_id N₀ (↑(4:ℕ)) (by simp)).integrable_norm_pow (by decide)
  have h₂ : Integrable (fun x => x^2*Q d x) N₀ := by
    refine (hf.add (int_sq.mul_const (d+|log d|))).mono'
      (by apply Measurable.aestronglyMeasurable; unfold Q; fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hum x) (sq_nonneg x)).trans_eq (by simp only [Pi.add_apply]; ring)
  refine ⟨hq,(h₂.abs.add hq.abs).mono' (by apply Measurable.aestronglyMeasurable; unfold Q; fun_prop) (ae_of_all _ fun x => ?_),h₂⟩
  change ‖x*Q d x‖ ≤ |x^2*Q d x|+|Q d x|
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg x),← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_abs x,sq_nonneg (|x|-1)])
    (abs_nonneg _)

end Slicing.Paper.Correction.Dyadic.Student
end
end

@[expose] public section

/-! # §8 (45). Two real shifts dominate a regularized row after mixing signs. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Student
open MeasureTheory ProbabilityTheory Real Finset

variable {x ε v d c u : ℝ}

theorem sign_mix {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q=1)
    {A B C : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) {r : ℝ}
    (he : p*A+q*B = C+r) :
    p*log A+q*log B ≤ log C+r/C := by
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ha hc)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hb hc)
  rw [Real.log_div ha.ne' hc.ne'] at h₁
  rw [Real.log_div hb.ne' hc.ne'] at h₂
  have h₃ : p*(A/C)+q*(B/C)=1+r/C := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,he,add_div,div_self hc.ne']
  linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hq,
    h,h₃,congrArg (fun z : ℝ => z*log C) h]

def kernel (d u X Y : ℝ) :=
  log ((X+u*Y)^2 + (1+u^2)*d)

def raw (x ε v Y : ℝ) :=
  log ((x+v*Y)^2+ε^2) - log (x^2+ε^2)

def p (x ε : ℝ) := (1+x/√(x^2+ε^2))/2

theorem p_bounds (he : 0 < ε) (x : ℝ) :
    0 ≤ p x ε ∧ 0 ≤ 1-p x ε := by
  have h : |x/√(x^2+ε^2)| ≤ 1 := by
    rw [abs_div,abs_of_nonneg (sqrt_nonneg _),div_le_one (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
  unfold p
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem average_eq (he : 0 < ε) (x v d X Y : ℝ) (hx : X ≠ 0) :
    let u := v/√(x^2+ε^2)
    p x ε*((X+u*Y)^2 + (1+u^2)*d) + (1-p x ε)*((X+(-u)*Y)^2 + (1+u^2)*d) =
      X^2*(((x+v/X*Y)^2+ε^2)/(x^2+ε^2)) + (1+u^2)*d := by
  dsimp only [p]
  have h₀ : 0 < x^2+ε^2 := by positivity
  have h₁ := Real.sqrt_pos.mpr h₀
  field_simp
  ring_nf
  simp only [show (3:ℕ) = 2+1 from rfl,pow_succ _ 2,Real.sq_sqrt h₀.le]
  ring


theorem mixed_log (he : 0 < ε) (hd : 0 < d) (x v X Y : ℝ) :
    let u := v/√(x^2+ε^2)
    X^2*(p x ε*kernel d u X Y+(1-p x ε)*kernel d (-u) X Y-Q d X) ≤
      X^2*raw x ε (v/X) Y+d*((1+u^2)*(x^2+ε^2)/ε^2) := by
  intro u
  by_cases hx : X = 0
  · rw [hx,zero_pow (by decide),zero_mul,zero_mul,zero_add]
    positivity
  let R := ((x+v/X*Y)^2+ε^2)/(x^2+ε^2)
  have hr : 0 < R := by unfold R; positivity
  have h₁ := sign_mix (p_bounds he x).1 (p_bounds he x).2 (by ring)
    (by positivity) (by positivity) (by positivity) (average_eq he x v d X Y hx)
  change p x ε*kernel d u X Y+(1-p x ε)*log ((X+(-u)*Y)^2 + (1+u^2)*d) ≤
    log (X^2*R)+(1+u^2)*d/(X^2*R) at h₁
  have h₂ : log (X^2*R) - Q d X ≤ raw x ε (v/X) Y := by
    rw [Real.log_mul (by positivity) hr.ne',Q,raw]
    unfold R
    rw [Real.log_div (by positivity) (by positivity)]
    linarith only [Real.log_le_log (by positivity : 0 < X^2)
      (show X^2 ≤ X^2+d from le_add_of_nonneg_right hd.le)]
  have h₃ : X^2*((1+u^2)*d/(X^2*R)) ≤ d*((1+u^2)*(x^2+ε^2)/ε^2) := by
    rw [show X^2*((1+u^2)*d/(X^2*R)) = d*((1+u^2)*(x^2+ε^2)/((x+v/X*Y)^2+ε^2))
      from by unfold R; field_simp]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (le_add_of_nonneg_left (sq_nonneg _))) hd.le
  simp only [kernel,neg_sq] at h₁ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg X),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg X),h₃]

end Slicing.Paper.Correction.Dyadic.Student
end
end

@[expose] public section

/-! # §8 (45). A bound uniform in the random scale, for both penalty terms. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Student
open MeasureTheory ProbabilityTheory Real Finset Slicing.Manuscript.MatrixDrop.Cutoff

variable {x ε v d c u : ℝ}

variable {z t h H T τ cp : ℝ}

theorem tiny (hz : 0 ≤ z) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t*log (1+z/t) ≤ log (1+z) := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,zero_mul]; exact log_nonneg (le_add_of_nonneg_right hz)
  have hi := sign_mix ht (sub_nonneg.mpr ht') (by ring)
    (show 0 < 1+z/t by positivity) zero_lt_one (show 0 < 1+z by positivity)
    (r:=0) (by field_simp; ring)
  simpa using hi

theorem log_first (hz : 0 ≤ z) (ht : 0 ≤ t) :
    t*log (1+z/t) ≤ (1+t)*log (1+z) := by
  have h₁ := log_nonneg (le_add_of_nonneg_right hz)
  rcases le_total t 1 with h|h
  · exact (tiny hz ht h).trans (le_mul_of_one_le_left h₁ (le_add_of_nonneg_right ht))
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (Real.log_le_log (by positivity : 0 < 1+z/t)
      (add_le_add le_rfl (div_le_self hz h)))
    (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity)

theorem log_second (hz : 0 ≤ z) (ht : 0 ≤ t) :
    t*log (1+z/t)^2 ≤ 2*t*log (1+z)^2 + 8*log (1+z) := by
  have hh : 0 ≤ log (1+z) := log_nonneg (le_add_of_nonneg_right hz)
  rcases ht.eq_or_lt with h|h
  · rw [← h]; simpa using hh
  have hh₁ : z/(1+z) ≤ log (1+z) := by
    have he := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+z)⁻¹)
    rw [log_inv] at he
    rw [show z/(1+z) = 1-(1+z)⁻¹ from by field_simp; ring]
    linarith only [he]
  have he : 1+z/t ≤ (1+z)*(1+√(log (1+z)/t))^2 := by
    have hj := (div_le_iff₀ (by positivity : 0 < 1+z)).mp hh₁
    rw [add_sq,sq_sqrt (by positivity)]
    field_simp
    linarith only [hj,show 0 ≤ t*z+2*t*(1+z)*√(log (1+z)/t) by positivity]
  have hc := log_le_log (by positivity : 0 < 1+z/t) he
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at hc
  have hb : log (1+z/t) ≤ log (1+z)+2*√(log (1+z)/t) := by
    linarith only [hc,log_le_sub_one_of_pos (by positivity : 0 < 1+√(log (1+z)/t))]
  have hs := pow_le_pow_left₀
    (log_nonneg (le_add_of_nonneg_right (by positivity : 0 ≤ z/t))) hb 2
  have hx : log (1+z/t)^2 ≤ 2*log (1+z)^2+8*(log (1+z)/t) := by
    linarith only [hs,sq_nonneg (log (1+z)-2*√(log (1+z)/t)),
      sq_sqrt (by positivity : 0 ≤ log (1+z)/t)]
  exact (mul_le_mul_of_nonneg_left hx ht).trans_eq (by field_simp)

def debit (T h : ℝ) := ((1/T)*h + Tilt.loss (1/T) h)/4

theorem debit_nn (ht : 0 < T) (hh : 0 ≤ h) : 0 ≤ debit T h := by
  unfold debit Tilt.loss
  positivity

theorem pay_large (ht : 0 < T) (hh : 0 ≤ h) (hT : T ≤ h) :
    h/20 ≤ debit T h := by
  have he : h/5 ≤ Tilt.loss (1/T) h := by
    rw [Tilt.loss,le_div_iff₀ (by positivity)]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hT hh]
  unfold debit
  linarith only [he,show 0 ≤ 1/T*h by positivity]

theorem pay_small (ht : 0 < T) (hh : 0 ≤ h) (hT : h ≤ T) :
    h/(4*T)+h^2/(20*T) ≤ debit T h := by
  have he : h^2/(5*T) ≤ Tilt.loss (1/T) h := by
    rw [Tilt.loss,le_div_iff₀ (by positivity)]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hT (sq_nonneg h)]
  unfold debit
  rw [show h/(4*T)=(1/T*h)/4 from by ring,show h^2/(20*T)=(h^2/(5*T))/4 from by ring]
  linarith only [he]

end Slicing.Paper.Correction.Dyadic.Student
end
end

@[expose] public section

/-! # §8. Integrating the scaled penalties in the quadratic tilt -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Student
open MeasureTheory ProbabilityTheory Real Finset Slicing.Manuscript.MatrixDrop.Cutoff

variable {x ε v d c u : ℝ}

variable {T τ cp z h t H : ℝ}

theorem penalty (ht : 0 ≤ t) (hh : 0 ≤ h) (hH : 0 ≤ H)
    (h₁ : t*H ≤ (1+t)*h)
    (h₂ : t*H^2 ≤ 2*t*h^2+8*h)
    (htau : τ ≤ 1/(100*T)) (hcp : cp ≤ 1/1000) (hT : 1 ≤ T) :
    t*(τ*H+cp*pt T H) ≤ (1+t)*debit T h := by
  have ht₀ := zero_lt_one.trans_le hT
  have hp : 0 ≤ pt T H := by unfold pt; positivity
  rw [mul_add,← mul_assoc, mul_comm t τ,mul_assoc,← mul_assoc t cp,mul_comm t cp,mul_assoc]
  refine le_trans (add_le_add (mul_le_mul htau h₁ (mul_nonneg ht hH) (by positivity))
    (mul_le_mul_of_nonneg_right hcp (mul_nonneg ht hp))) ?_
  rcases le_total T h with h'|h'
  · have hu : pt T H ≤ H := mul_le_of_le_one_right hH (min_le_left _ _)
    have hq := (mul_le_mul_of_nonneg_left hu ht).trans h₁
    have hv : 1/(100*T) ≤ (1:ℝ)/100 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hT])
    linarith only [hq,mul_le_mul_of_nonneg_left (pay_large ht₀ hh h') (by positivity : 0 ≤ 1+t),
      mul_le_mul_of_nonneg_right hv (show 0 ≤ (1+t)*h by positivity),
      show 0 ≤ (1+t)*h by positivity]
  have hu : pt T H ≤ H*((1+H)/T) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hH
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu ht) (by norm_num : (0:ℝ) ≤ 1/1000))) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pay_small ht₀ hh h') (by positivity : 0 ≤ 1+t))
  field_simp
  linarith only [h₁,h₂,hh,sq_nonneg h,mul_nonneg ht hh,mul_nonneg ht (sq_nonneg h)]

def bad (T : ℝ) := Set.Ioo (-(1/(8*T))) (1/(8*T))

theorem bad_mass (ht : 0 < T) : N₀.real (bad T) ≤ 1/(4*T) := by
  have hd (x : ℝ) : ‖gaussianPDFReal 0 1 x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),gaussianPDFReal_def,
      NNReal.coe_one,mul_one]
    refine (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans ?_
    exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith only [Real.pi_gt_three]))
  rw [N₀,bad,measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
  refine le_trans (Real.le_norm_self _) ?_
  refine (norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) (fun x _ => hd x)).trans ?_
  rw [Real.volume_real_Ioo,sub_neg_eq_add,max_eq_left (by positivity)]
  exact le_of_eq (by ring)

def envelope (T h X : ℝ) :=
  (1+X^2)*debit T h + (bad T).indicator (fun _ => h) X

theorem envelope_int (ht : 0 < T) (hh : 0 ≤ h) :
    Integrable (envelope T h) N₀ ∧
    (∫ X, envelope T h X ∂N₀) ≤ (1/T)*h + Tilt.loss (1/T) h := by
  have hi := ((integrable_const 1).fun_add int_sq).mul_const (debit T h)
  have hb : MeasurableSet (bad T) := measurableSet_Ioo
  have hy := (integrable_const (μ:=N₀) h).indicator hb
  refine ⟨hi.add hy,?_⟩
  unfold envelope
  rw [integral_add hi hy,integral_mul_const,integral_add (integrable_const _) int_sq,
    integral_const,probReal_univ,one_smul,mean_sq,integral_indicator hb,
    setIntegral_const,smul_eq_mul]
  unfold debit
  have hh₁ := mul_le_mul_of_nonneg_right (bad_mass ht) hh
  have hh₂ : 0 ≤ Tilt.loss (1/T) h := by unfold Tilt.loss; positivity
  rw [show 1/(4*T) = (1/T)/4 by ring] at hh₁
  linarith only [hh₁,hh₂,show 0 ≤ 1/T*h by positivity]

end Slicing.Paper.Correction.Dyadic.Student
end
end

@[expose] public section

/-! # §8 (45). Integration by parts for the regularized logarithm. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Student
open MeasureTheory ProbabilityTheory Real Finset

private theorem normal_weight {g : ℝ → ℝ} (h : Integrable g N₀) :
    Integrable (fun x => gaussianPDFReal 0 1 x*g x) := by
  rw [N₀,gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simpa only [toReal_gaussianPDF,smul_eq_mul] using h

private theorem density_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(gaussianPDFReal 0 1 x * x)) x := by
  have hd : HasDerivAt (fun y : ℝ => -y^2/2) (-x) x := by
    convert (((hasDerivAt_id' x).pow 2).neg.div_const 2) using 1
    ring
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
  convert hd.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
  ring

theorem stein {d : ℝ} (hd : 0 < d) :
    (∫ x, x^2*Q d x ∂N₀) ≤ (∫ x, Q d x ∂N₀)+2 := by
  let ρ := gaussianPDFReal 0 1
  let f := fun x : ℝ => x*(2*x/(x^2+d))
  have h₀ (x : ℝ) : 0 ≤ f x ∧ f x ≤ 2 := by
    unfold f
    rw [← mul_div_assoc,show x*(2*x)=2*x^2 from by ring]
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith only [hd])⟩
  have hi : Integrable f N₀ := Integrable.of_bound (by unfold f; fun_prop) 2
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (h₀ x).1]; exact (h₀ x).2)
  obtain ⟨ha,hb,hc⟩ := int_Q hd
  have hh : (∫ x, x^2*Q d x-Q d x ∂N₀) = ∫ x, f x ∂N₀ := by
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun x => ρ x*x) (u' := fun x => ρ x*(1-x^2))
      (v := Q d) (v' := fun x => 2*x/(x^2+d))
      (fun x _ => by
        convert (density_deriv x).mul (hasDerivAt_id' x) using 1
        unfold ρ; ring)
      (fun x _ => by
        have hq : HasDerivAt (fun t : ℝ => t^2 + d) (2*x) x := by
          simpa using ((hasDerivAt_id' x).fun_pow 2).add_const d
        exact hq.log (show x^2+d ≠ 0 by positivity))
      ((normal_weight hi).congr (ae_of_all _ fun x => by
        simp only [Pi.mul_apply,f,ρ];ring))
      ((normal_weight (ha.sub hc)).congr (ae_of_all _ fun x => by
        simp only [Pi.mul_apply,Pi.sub_apply,ρ];ring))
      ((normal_weight hb).congr (ae_of_all _ fun x => by simp only [Pi.mul_apply,ρ];ring))
    rw [N₀,integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine Eq.trans ?_ (h.symm.trans ?_)
    · rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul,ρ];ring)
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul,ρ,f];ring)
  rw [integral_sub hc ha] at hh
  have hle := integral_mono hi (integrable_const 2) (fun x => (h₀ x).2)
  rw [integral_const,probReal_univ,one_smul] at hle
  linarith only [hh,hle]

end Slicing.Paper.Correction.Dyadic.Student
end
end

@[expose] public section

/-! # §8 (45). The change under the density proportional to X². -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Student
open MeasureTheory ProbabilityTheory Real Finset

variable {a b d : ℝ}

def numerator (d a b : ℝ) (z : ℝ × ℝ) :=
  z.1^2*Q d (a*z.1+b*z.2)

private theorem expanded (hd : 0 < d) (a b : ℝ) :
    Integrable (fun z : ℝ × ℝ => (a*z.1-b*z.2)^2*Q d z.1) N₂ ∧
    (∫ z : ℝ × ℝ, (a*z.1-b*z.2)^2*Q d z.1 ∂N₂) =
      a^2*(∫ x, x^2*Q d x ∂N₀) + b^2*(∫ x, Q d x ∂N₀) := by
  obtain ⟨ha,hb,hc⟩ := int_Q hd
  have hi₁ := hc.mul_prod (integrable_const (μ:=N₀) (1:ℝ))
  have hi₂ := hb.mul_prod (show Integrable (fun y : ℝ => y) N₀ from IsGaussian.integrable_id)
  have hi₃ := ha.mul_prod int_sq
  have h₀ : (fun z : ℝ × ℝ => (a*z.1-b*z.2)^2*Q d z.1) =
      fun z => a^2*((z.1^2*Q d z.1)*1) - 2*a*b*((z.1*Q d z.1)*z.2) +
        b^2*(Q d z.1*z.2^2) := by funext z; ring
  rw [h₀]
  have h₁ := (hi₁.const_mul (a^2)).sub' (hi₂.const_mul (2*a*b))
  refine ⟨h₁.add (hi₃.const_mul _),?_⟩
  rw [integral_add h₁ (hi₃.const_mul _),integral_sub (hi₁.const_mul _)
    (hi₂.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,
    integral_prod_mul (fun x => x^2*Q d x) (fun _ => 1),
    integral_prod_mul (fun x => x*Q d x) (fun y => y),
    integral_prod_mul (Q d) (fun y => y^2),mean_sq,integral_id_gaussianReal,
    integral_const,probReal_univ,one_smul]
  ring

theorem weighted (hd : 0 < d) (h : a^2+b^2=1) :
    Integrable (numerator d a b) N₂ ∧
    (∫ x, x^2*Q d x ∂N₀) - 2*b^2 ≤ ∫ z, numerator d a b z ∂N₂ := by
  have hp := rotation h
  have hm : Measurable (numerator d a b) := by unfold numerator Q; fun_prop
  have he : numerator d a b ∘ rot a b =
      fun z => (a*z.1-b*z.2)^2*Q d z.1 := by
    funext z
    simp only [Function.comp_apply,numerator,rot]
    rw [show a*(a*z.1-b*z.2)+b*(b*z.1+a*z.2)=z.1 from by
      linarith only [congrArg (fun t : ℝ => t*z.1) h]]
  have hx := expanded hd a b
  rw [← he] at hx
  refine ⟨(hp.integrable_comp hm.aestronglyMeasurable).mp hx.1, ?_⟩
  have hh : (∫ z, numerator d a b z ∂N₂) = ∫ z, (numerator d a b ∘ rot a b) z ∂N₂ :=
    (congrArg (fun μ => ∫ z, numerator d a b z ∂μ) hp.map_eq.symm).trans
      (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable)
  rw [hh,hx.2]
  linarith only [congrArg (fun t : ℝ => t*(∫ x, x^2*Q d x ∂N₀)) h,
    mul_le_mul_of_nonneg_left (stein hd) (sq_nonneg b)]

end Slicing.Paper.Correction.Dyadic.Student
end
end

@[expose] public section

/-! # §8 (45). The unmixed logarithmic change -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Student
open MeasureTheory ProbabilityTheory Real Finset Slicing.Manuscript.MatrixDrop.Cutoff

variable {x ε v d c u : ℝ}

theorem raw_int (he : 0 < ε) (x v : ℝ) : Integrable (raw x ε v) N₀ := by
  have hi := ((int_sq.const_mul (2*v^2)).add (integrable_const
    (2*x^2+ε^2+|log (ε^2)|))).add (integrable_const |log (x^2+ε^2)|)
  refine hi.mono' (by apply Measurable.aestronglyMeasurable; unfold raw; fun_prop)
    (ae_of_all _ fun y => ?_)
  simp only [raw,Real.norm_eq_abs,Pi.add_apply]
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_le]
  constructor
  · linarith only [Real.log_le_log (show 0 < ε^2 by positivity)
        (le_add_of_nonneg_left (sq_nonneg (x+v*y))),
      neg_abs_le (log (ε^2)),sq_nonneg x,sq_nonneg (v*y),sq_nonneg ε]
  linarith only [Real.log_le_self (show 0 ≤ (x+v*y)^2+ε^2 by positivity),
    sq_nonneg (x-v*y),abs_nonneg (log (ε^2))]

theorem even_change (x ε v : ℝ) : gaussianChange x ε (-v) = gaussianChange x ε v := by
  have h : N₀.map (fun x => -x) = N₀ := by rw [N₀,gaussianReal_map_neg,neg_zero]
  have hm : Measurable (raw x ε v) := by unfold raw; fun_prop
  have hp : (∫ y, raw x ε v y ∂N₀) = ∫ y, raw x ε v (-y) ∂N₀ :=
    (congrArg (fun μ => ∫ y, raw x ε v y ∂μ) h.symm).trans
      (integral_map (by fun_prop) hm.aestronglyMeasurable)
  simpa [raw,gaussianChange] using hp.symm

theorem change_upper (he : 0 < ε) (x v : ℝ) :
    gaussianChange x ε v ≤ log (1+v^2/(x^2+ε^2)) := by
  let A := x^2+ε^2+v^2
  have ha : 0 < A := by unfold A; positivity
  have heq : log (1+v^2/(x^2+ε^2)) = log A-log (x^2+ε^2) := by
    rw [← Real.log_div ha.ne' (by positivity)]
    congr 1
    unfold A
    rw [add_div,div_self (by positivity)]
  let P := fun y : ℝ => (x^2+ε^2)+2*x*v*y+v^2*y^2
  have hp : Integrable P N₀ := ((integrable_const _).fun_add
    ((show Integrable (fun y : ℝ => y) N₀ from IsGaussian.integrable_id).const_mul
      (2*x*v))).fun_add (int_sq.const_mul _)
  have hm : (∫ y, P y ∂N₀) = A := by
    have hi : Integrable (fun y : ℝ => y) N₀ := IsGaussian.integrable_id
    unfold P
    rw [integral_add ((integrable_const _).fun_add (hi.const_mul (2*x*v))) (int_sq.const_mul _),
      integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,
      integral_const_mul,mean_sq,integral_const,probReal_univ,one_smul]
    have h₀ : (∫ y : ℝ, y ∂N₀) = 0 := integral_id_gaussianReal
    rw [h₀]
    unfold A
    ring
  let l := log (1+v^2/(x^2+ε^2))
  refine (integral_mono (raw_int he x v)
    ((hp.div_const A).fun_add (integrable_const (l-1))) ?_).trans_eq ?_
  · intro y
    have hy := log_le_sub_one_of_pos (div_pos (show 0 < (x+v*y)^2+ε^2 by positivity) ha)
    rw [Real.log_div (by positivity) ha.ne',show (x+v*y)^2+ε^2=P y from by unfold P; ring] at hy
    simp only [l,heq,raw,show (x+v*y)^2+ε^2=P y from by unfold P; ring]
    linarith only [hy]
  · rw [integral_add (hp.div_const _) (integrable_const _),integral_div,hm,div_self ha.ne',
      integral_const,probReal_univ,one_smul]
    unfold l
    ring

end Slicing.Paper.Correction.Dyadic.Student
end
end

@[expose] public section

/-! # §8 (45). A Gaussian scale with quadratic weight yields the logarithmic derivative. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Student
open MeasureTheory ProbabilityTheory Real Finset Slicing.Manuscript.MatrixDrop.Cutoff

variable {x ε v d c u : ℝ}

def score (d u : ℝ) (z : ℝ × ℝ) := z.1^2*kernel d u z.1 z.2

theorem kernel_int (hd : 0 < d) (u : ℝ) :
    Integrable (score d u) N₂ ∧
    log (1+u^2) - Tilt.frac (u^2) + (∫ x, x^2*Q d x ∂N₀) ≤
      ∫ z, score d u z ∂N₂ := by
  let r := √(1+u^2)
  have hr : 0 < r := by unfold r; positivity
  have hs : r^2=1+u^2 := Real.sq_sqrt (by positivity)
  have hi : (∫ z, z.1^2 ∂N₂) = 1 := by
    rw [integral_fun_fst (fun x => x^2),mean_sq,probReal_univ,one_smul]
  have hh : (1/r)^2 + (u/r)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,one_pow,hs,div_self (by positivity)]
  obtain ⟨hy,hb⟩ := weighted hd hh
  have he : score d u = fun z => z.1^2*log (1+u^2) + numerator d (1/r) (u/r) z := by
    funext z
    rw [score,numerator,Q,kernel,show (z.1+u*z.2)^2 + (1+u^2)*d =
        (1+u^2)*((1/r*z.1+u/r*z.2)^2+d) from by
      rw [← hs]; field_simp,Real.log_mul (by positivity) (by positivity),mul_add]
  have hs' : Integrable (fun z : ℝ × ℝ => z.1^2) N₂ := int_sq.comp_fst _
  rw [he]
  refine ⟨(hs'.mul_const _).add hy,?_⟩
  rw [integral_add (hs'.mul_const _) hy,integral_mul_const,hi,Tilt.frac]
  rw [div_pow,hs,← mul_div_assoc] at hb
  linarith only [hb]

def mixed (d x ε v : ℝ) (z : ℝ × ℝ) :=
  let u := v/√(x^2+ε^2)
  p x ε * score d u z + (1-p x ε)*score d (-u) z - z.1^2 * Q d z.1

theorem mixed_int (he : 0 < ε) (hd : 0 < d) (x v : ℝ) :
    let u := v/√(x^2+ε^2)
    Integrable (mixed d x ε v) N₂ ∧
    log (1+u^2) - Tilt.frac (u^2) ≤ ∫ z, mixed d x ε v z ∂N₂ := by
  intro u
  obtain ⟨ha,h⟩ := kernel_int hd u
  obtain ⟨hb,h'⟩ := kernel_int hd (-u)
  rw [neg_sq] at h'
  have hi : Integrable (fun z : ℝ × ℝ => z.1^2*Q d z.1) N₂ :=
    (int_Q hd).2.2.comp_fst _
  have hh := (ha.const_mul (p x ε)).fun_add (hb.const_mul (1-p x ε))
  refine ⟨hh.sub hi,?_⟩
  change _ ≤ (∫ z, p x ε*score d u z + (1-p x ε)*score d (-u) z - z.1^2*Q d z.1 ∂N₂)
  rw [integral_sub hh hi,integral_add (ha.const_mul _) (hb.const_mul _),integral_const_mul,
    integral_const_mul,integral_fun_fst (fun t => t^2*Q d t),probReal_univ,one_smul]
  linarith only [mul_le_mul_of_nonneg_left h (p_bounds he x).1,
    mul_le_mul_of_nonneg_left h' (p_bounds he x).2]

def error (x ε v : ℝ) := (1+(v/√(x^2+ε^2))^2)*(x^2+ε^2)/ε^2

theorem mixed_bound (he : 0 < ε) (hd : 0 < d) (x v : ℝ) :
    ∀ᵐ X ∂N₀, (∫ y, mixed d x ε v (X,y) ∂N₀) ≤
      X^2*gaussianChange x ε (v/|X|) + d*error x ε v := by
  filter_upwards [(mixed_int he hd x v).1.prod_right_ae] with X hi
  have hr := (raw_int he x (v/X)).const_mul (X^2)
  have h := integral_mono hi (hr.fun_add (integrable_const (d*error x ε v))) (fun y => by
    simp only [mixed,score,error]
    linarith only [mixed_log he hd x v X y])
  rw [integral_add hr (integrable_const _),integral_const,probReal_univ,
    one_smul,integral_const_mul] at h
  change _ ≤ X^2*gaussianChange x ε (v/X)+_ at h
  rcases le_total 0 X with hx|hx
  · rwa [abs_of_nonneg hx]
  rwa [abs_of_nonpos hx,div_neg,even_change]

end Slicing.Paper.Correction.Dyadic.Student
end
end

@[expose] public section

/-! # §8 (45). Testing one ray on the scales below and above the cutoff -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Student
open MeasureTheory ProbabilityTheory Real Finset Slicing.Manuscript.MatrixDrop.Cutoff

variable {x ε v d c u : ℝ}

variable {T τ cp X z y : ℝ}

theorem penalty_at (hz : 0 ≤ z) (htau : τ ≤ 1/(100*T)) (hcp : cp ≤ 1/1000)
    (hT : 1 ≤ T) (y X : ℝ) :
    X^2*(τ*Tilt.h z (y/|X|) + cp*pt T (Tilt.h z (y/|X|))) ≤
      envelope T (Tilt.h z y) X := by
  have hx : Tilt.h z (y/|X|) = log (1 + (y^2*z)/X^2) := by
    rw [Tilt.h,div_pow,sq_abs,div_mul_eq_mul_div]
  have hp := penalty (sq_nonneg X) (Tilt.h_nn hz y) (Tilt.h_nn hz (y/|X|))
    (by rw [hx]; exact log_first (by positivity) (sq_nonneg X))
    (by rw [hx]; exact log_second (by positivity) (sq_nonneg X)) htau hcp hT
  exact hp.trans (le_add_of_nonneg_right
    (Set.indicator_nonneg (fun _ _ => Tilt.h_nn hz _) _))

theorem small_at (he : 0 < ε) (hz : 0 ≤ z) (hT : 1 ≤ T) (hx : X ∈ bad T)
    (x y : ℝ) :
    X^2*gaussianChange x ε (y*√z/|X|) ≤ envelope T (Tilt.h (z/(x^2+ε^2)) y) X := by
  have ht := zero_lt_one.trans_le hT
  have hX : X^2 ≤ 1 := by
    have h := (abs_lt.mpr hx).le.trans
      (div_le_self zero_le_one (by linarith only [hT] : 1 ≤ 8*T))
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold envelope
  rw [Set.indicator_of_mem hx]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity)
    (debit_nn ht (Tilt.h_nn (by positivity) _))))
  refine (mul_le_mul_of_nonneg_left (change_upper he x _) (sq_nonneg X)).trans ?_
  rw [div_pow,mul_pow,sq_abs,sq_sqrt hz,div_right_comm,mul_div_assoc]
  exact tiny (by positivity) (sq_nonneg X) hX

variable {k : ℕ} {a g b : Fin k → ℝ} {E B : ℝ}

def scaled (g b : Fin k → ℝ) (ε : ℝ) (j : Fin k) := b j / ((g j)^2+ε^2)

def Ray (a g b : Fin k → ℝ) (ε T τ cp B E R : ℝ) : Prop :=
  ∀ t, 0 ≤ t → t ≤ R →
    (∑ j, a j * gaussianChange (g j) ε (t*√(b j))) ≤
    B*t^2 + (∑ j, a j * (τ*Tilt.h (scaled g b ε j) t +
      cp * pt T (Tilt.h (scaled g b ε j) t))) + E

theorem weighted_ray (he : 0 < ε) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hT : 1 ≤ T) (htau : τ ≤ 1/(100*T)) (hcp : cp ≤ 1/1000)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hy : 0 ≤ y)
    (hr : Ray a g b ε T τ cp B E (8*T*y)) (X : ℝ) :
    (∑ j, a j * (X^2 * gaussianChange (g j) ε (y*√(b j)/|X|))) ≤
    B*y^2 + (∑ j, a j * envelope T (Tilt.h (scaled g b ε j) y) X) + X^2 * E := by
  have ht := zero_lt_one.trans_le hT
  by_cases hx : X ∈ bad T
  · refine (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (small_at he (hb j) hT hx (g j) y) (ha j))).trans ?_
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ B*y^2)).trans
      (le_add_of_nonneg_right (by positivity))
  have hX : 1/(8*T) ≤ |X| := le_of_not_gt (fun h => hx (abs_lt.mp h))
  have hp : 0 < |X| := lt_of_lt_of_le (by positivity) hX
  have hw : y/|X| ≤ 8*T*y := by
    rw [div_le_iff₀ hp]
    have ht₁ := (div_le_iff₀ (by positivity : 0 < 8*T)).mp hX
    linarith only [mul_le_mul_of_nonneg_right ht₁ hy]
  have hu := mul_le_mul_of_nonneg_left (hr (y/|X|) (by positivity) hw) (sq_nonneg X)
  rw [mul_add,mul_add,show X^2*(B*(y/|X|)^2) = B*y^2 from by
    have hn := abs_pos.mp hp
    rw [div_pow,sq_abs];field_simp] at hu
  simp only [mul_sum,mul_left_comm (X^2) (a _),div_mul_eq_mul_div] at hu
  exact hu.trans (add_le_add (add_le_add le_rfl (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left
      (penalty_at (div_nonneg (hb j) (by positivity)) htau hcp hT y X) (ha j))) le_rfl)

end Slicing.Paper.Correction.Dyadic.Student
end
end

@[expose] public section

/-! # §8. Integration on the random scale and removal of the auxiliary regularization -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Student
open MeasureTheory ProbabilityTheory Real Finset Slicing.Manuscript.MatrixDrop.Cutoff

variable {x ε v d c u : ℝ}

variable {T τ cp X z y : ℝ} {k : ℕ} {a g b : Fin k → ℝ} {E B : ℝ}

def credit (T x : ℝ) := (1/T)*x + Tilt.loss (1/T) x

def tilted (d g ε v X : ℝ) := ∫ Y, mixed d g ε v (X,Y) ∂N₀

theorem tilted_mean (he : 0 < ε) (hd : 0 < d) (hz : 0 ≤ z) (g T y : ℝ) :
    let h := Tilt.h (z/(g^2+ε^2)) y
    Integrable (tilted d g ε (y*√z)) N₀ ∧
    Tilt.residual (1/T) (z/(g^2+ε^2)) y + credit T h ≤
      ∫ X, tilted d g ε (y*√z) X ∂N₀ := by
  intro h
  obtain ⟨hi,hb⟩ := mixed_int he hd g (y*√z)
  refine ⟨hi.integral_prod_left,?_⟩
  unfold tilted
  rw [← integral_prod _ hi]
  rw [div_pow,mul_pow,sq_sqrt (by positivity : 0 ≤ g^2+ε^2),sq_sqrt hz,mul_div_assoc] at hb
  change h - Tilt.frac (y^2*(z/(g^2+ε^2))) ≤ _ at hb
  unfold Tilt.residual Tilt.P credit
  unfold h at *
  linarith only [hb]

theorem regularized (he : 0 < ε) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hT : 1 ≤ T) (htau : τ ≤ 1/(100*T)) (hcp : cp ≤ 1/1000)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hy : 0 ≤ y)
    (hr : Ray a g b ε T τ cp B E (8*T*y)) (hd : 0 < d) :
    (∑ j, a j * Tilt.residual (1/T) (scaled g b ε j) y) ≤
      B*y^2 + E + d*(∑ j, a j * error (g j) ε (y*√(b j))) := by
  let H := fun j => Tilt.h (scaled g b ε j) y
  let D := ∑ j, a j * error (g j) ε (y*√(b j))
  have hh (j) : 0 ≤ H j := Tilt.h_nn (div_nonneg (hb j) (by positivity)) _
  have hm (j) := tilted_mean he hd (hb j) (g j) T y
  have hv (j) := envelope_int (zero_lt_one.trans_le hT) (hh j)
  have hv' (j) (hj : j ∈ univ) := (hv j).1.const_mul (a j)
  have hm' (j) (hj : j ∈ univ) := (hm j).1.const_mul (a j)
  have hi := (integrable_const (μ:=N₀) (B*y^2)).fun_add (integrable_finsetSum _ hv')
  have hu := hi.fun_add (int_sq.mul_const E)
  have hs : ∀ᵐ X ∂N₀, (∑ j, a j * tilted d (g j) ε (y*√(b j)) X) ≤
      B*y^2 + (∑ j, a j*envelope T (H j) X) + X^2 * E + d*D := by
    filter_upwards [ae_all_iff.mpr (fun j => mixed_bound he hd (g j) (y*√(b j)))] with X hx
    have h₀ := weighted_ray he ha hb hT htau hcp hB hE hy hr X
    refine (sum_le_sum (fun j (_ : j ∈ univ) => mul_le_mul_of_nonneg_left (hx j) (ha j))).trans ?_
    simp only [mul_add,sum_add_distrib,mul_left_comm (a _) d,← mul_sum]
    exact add_le_add h₀ le_rfl
  have hu' := integral_mono_ae (integrable_finsetSum _ hm') (hu.fun_add (integrable_const _)) hs
  rw [integral_finsetSum _ hm',integral_add hu (integrable_const _),
    integral_add hi (int_sq.mul_const _),integral_add (integrable_const _) (integrable_finsetSum _ hv'),
    integral_finsetSum _ hv',integral_mul_const,integral_mul_const,mean_sq,one_mul] at hu'
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul] at hu'
  have h₁ : (∑ j, a j * (Tilt.residual (1/T) (scaled g b ε j) y + credit T (H j))) ≤ _ :=
    (sum_le_sum (fun j (_ : j ∈ univ) => mul_le_mul_of_nonneg_left (hm j).2 (ha j))).trans hu'
  simp only [mul_add,sum_add_distrib] at h₁
  have h₂ : (∑ j, a j * ∫ X, envelope T (H j) X ∂N₀) ≤ ∑ j, a j * credit T (H j) :=
    sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hv j).2 (ha j))
  change _ ≤ B*y^2+E+d*D
  linarith only [h₁,h₂]

end Slicing.Paper.Correction.Dyadic.Student
end
end

@[expose] public section

/-! # §8. The Gaussian estimate (45) implies the differential inequality for the tilted potential -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Student
open MeasureTheory ProbabilityTheory Real Finset Slicing.Manuscript.MatrixDrop.Cutoff

variable {x ε v d c u : ℝ}


private theorem remove {A B D : ℝ} (h : ∀ d, 0 < d → A ≤ B + d*D) : A ≤ B := by
  by_contra! hab
  have h₀ := sub_pos.mpr hab
  have hd : 0 < (A-B)/(|D|+1) := by positivity
  have ht := h _ hd
  have he := (div_mul_cancel₀ (A-B) (by positivity : |D|+1 ≠ 0))
  linarith only [ht,he,mul_le_mul_of_nonneg_left (le_abs_self D) hd.le,hd]

variable {k : ℕ} {a g b : Fin k → ℝ} {T τ cp B E y : ℝ}
theorem ray (he : 0 < ε) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hT : 1 ≤ T) (htau : τ ≤ 1/(100*T)) (hcp : cp ≤ 1/1000)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hy : 0 ≤ y)
    (hr : Ray a g b ε T τ cp B E (8*T*y)) :
    (∑ j, a j * Tilt.residual (1/T) (scaled g b ε j) y) ≤ B*y^2 + E :=
  remove (fun _ hd => regularized he ha hb hT htau hcp hB hE hy hr hd)

end Slicing.Paper.Correction.Dyadic.Student

namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Real Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff
open Slicing.Manuscript.MatrixDrop.Insertions Slicing.Manuscript.MatrixDrop.TwoChains

variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {a : Fin k → ℝ} {R U q C E τ cp : ℝ}

theorem GaussianBound.scalar (h : GaussianBound w a R U q C E τ cp)
    (hT : 8 ≤ T N) (htau : τ ≤ 1/(100*T N)) (hcp : cp ≤ 1/1000)
    (hE : 0 ≤ E) {Y₀ : ℝ} (hr : 8*T N*Y₀ ≤ R) :
    ScalarBound w a (1/T N) Y₀ U q C E := by
  have ht : 0 < T N := by linarith
  refine ⟨⟨by positivity,one_div_le_one_div_of_le (by norm_num) hT⟩,
    h.weights,h.pos,h.cap,h.hc,?_⟩
  intro t Y hY y hy hy'
  have hh := h.hc
  have hq := h.pos
  have hf := frob_nn Y
  let b := fun j => normSq (s.d.v j ᵥ* Y)
  have hu (j) : 0 ≤ b j := normSq_nn _
  have hv : Student.Ray a w.g b s.d.ε (T N) τ cp (C*(q*frobSq Y)) E (8*T N*y) := by
    intro r hr₀ hr₁
    rw [show C*(q*frobSq Y)*r^2 = C*r^2*(q*frobSq Y) from by ring]
    exact h.ray t Y hY r hr₀ (hr₁.trans
      ((mul_le_mul_of_nonneg_left hy' (by positivity)).trans hr))
  have hb : 0 ≤ C*(q*frobSq Y) := by positivity
  refine (Student.ray s.d.eps_pos (fun i => zero_le_one.trans (h.weights i).1)
    hu (by linarith only [hT]) htau hcp hb hE hy hv).trans_eq ?_
  ring

theorem GaussianBound.scalar_late {o : OrderData N n k}
    (h : GaussianBound w a (L N^12) (L N^156/o.p) (o.a*o.p) C
      (s.q.B/L N^20) τ cp)
    (htau : τ ≤ 1/(100*T N)) (hcp : cp ≤ 1/1000) :
    ScalarBound w a (1/T N) (L N^8) (L N^156/o.p) (o.a*o.p) C (s.q.B/L N^20) := by
  have ht := s.q.ht
  have hL : 1 ≤ L N := s.hL ▸ s.d.L_ge
  have hl := zero_lt_one.trans_le hL
  have ht' : T N ≤ L N := by
    change log (L N) ≤ _
    linarith only [log_le_sub_one_of_pos hl]
  apply h.scalar (by linarith only [ht]) htau hcp (div_nonneg s.q.bn (by positivity))
  rw [show (12:ℕ) = 4+8 from rfl,pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h₀ : 8 ≤ L N := by linarith only [ht',ht]
  exact (mul_le_mul h₀ ht' s.q.tp.le hl.le).trans
    (by rw [← sq]; exact pow_le_pow_right₀ hL (by norm_num))

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (45). Projection to the univariate Gaussian and Jensen's inequality -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix MeasureTheory ProbabilityTheory Real Slicing.RealMove
open Slicing.Paper.Clip Slicing.Paper.Radial
open Slicing.Body (law)
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    (w : Move s.data) {C d : ℝ}

theorem centered_log {z ε : ℝ} (he : 0 < ε) (v : Fin t → ℝ) :
    Integrable (fun g => change z ε (gaussian v g)) (law t) ∧
    (∫ g, change z ε (gaussian v g) ∂law t) = gaussianChange z ε √(∑ i, v i^2) := by
  have hm : Measurable (change z ε) := by unfold change; fun_prop
  have hc : Measurable (gaussian v) := by unfold gaussian; fun_prop
  have hv : 0 ≤ ∑ i, v i^2 := sum_nonneg fun i _ => sq_nonneg _
  have h : (law t).map (gaussian v) =
      (gaussianReal 0 1).map (fun x : ℝ => √(∑ i, v i^2)*x) := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one,gaussian_law]
    apply congrArg (gaussianReal 0)
    apply NNReal.eq
    simp only [Real.coe_toNNReal _ hv,NNReal.coe_mk,Real.sq_sqrt hv]
  refine ⟨(baseline_gaussian z v he).1.sub (integrable_const _),?_⟩
  rw [← integral_map hc.aemeasurable hm.aestronglyMeasurable,h,
    integral_map (by fun_prop) hm.aestronglyMeasurable]
  rfl

theorem square_log {B : ℝ} (hb : 0 < B) (v : Fin t → ℝ) :
    Integrable (fun g => log (1+(gaussian v g)^2/B)) (law t) ∧
    (∫ g, log (1+(gaussian v g)^2/B) ∂law t) ≤ log (1+(∑ i, v i^2)/B) := by
  let A := 1+(∑ i, v i^2)/B
  have hA : 0 < A := by unfold A; positivity
  let f := fun g => 1+(gaussian v g)^2/B
  have hi : Integrable f (law t) :=
    (integrable_const _).add ((gaussian_sq_integrable v).div_const B)
  have hm : Measurable f := by unfold f gaussian; fun_prop
  have ht : Integrable (fun g => log (f g)) (law t) := by
    refine hi.mono' hm.log.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    have hg : 1 ≤ f g := le_add_of_nonneg_right (by positivity)
    rw [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hg)]
    exact Real.log_le_self (zero_le_one.trans hg)
  have hf (g) : log (f g) ≤ f g/A - 1 + log A := by
    have hp : 0 < f g := by unfold f; positivity
    have h := log_le_sub_one_of_pos (div_pos hp hA)
    rw [log_div hp.ne' hA.ne'] at h
    linarith only [h]
  have hx : (∫ g, f g ∂law t) = A := by
    unfold f A
    rw [integral_add (integrable_const _) ((gaussian_sq_integrable v).div_const B),
      integral_div,gaussian_sq_mean,integral_const,probReal_univ,one_smul]
  have hdiv := hi.div_const A
  have hsub : Integrable (fun g => f g/A - 1) (law t) := hdiv.sub (integrable_const 1)
  refine ⟨ht,(integral_mono ht (hsub.add (integrable_const (log A))) hf).trans_eq ?_⟩
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [integral_add hsub (integrable_const _),integral_sub hdiv (integrable_const _),
    integral_div,hx,div_self hA.ne',integral_const,integral_const,probReal_univ,
    one_smul,one_smul,sub_self,zero_add]

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (45). The exact Gaussian expectation in each row -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix MeasureTheory ProbabilityTheory Real Slicing.RealMove
open Slicing.Paper.Clip Slicing.Paper.Radial
open Slicing.Body (law)
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    (w : Move s.data) {C d : ℝ}

def discounted (z : Fin n → ℝ) := logGain w z - error45 w z

def projSq (s : MaxInput N n k ι) (V : Rows n t) (j : Fin k) :=
  ∑ l, (∑ i, s.d.v j i * V i l)^2

def projLog (V : Rows n t) (j : Fin k) :=
  log (1+projSq s V j / ((w.g j)^2+s.d.ε^2))

def rowPayment (V : Rows n t) :=
  ∑ j, correctionWeights w j * (16*phiConstant*s.τ * projLog w V j +
    10^9*s.cp * pt (T N) (projLog w V j))

namespace Local45
variable {w} (a : Local45 w) (V : Rows n t)

private theorem gain_mean :
    Integrable (fun g => logGain w (vector V g)) (law t) ∧
    (∫ g, logGain w (vector V g) ∂law t) =
      ∑ j, correctionWeights w j * gaussianChange (w.g j) s.d.ε √(projSq s V j) := by
  have h j := centered_log (z:=w.g j) s.d.eps_pos (fun l => ∑ i, s.d.v j i * V i l)
  have hi (j) (_ : j ∈ univ) := (h j).1.const_mul (correctionWeights w j)
  simp only [logGain,vector_dot]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun j _ => by rw [integral_const_mul,(h j).2]; rfl

private theorem log_mean :
    Integrable (fun g => logSquare w (vector V g)) (law t) ∧
    (∫ g, logSquare w (vector V g) ∂law t) ≤ ∑ j, projLog w V j := by
  have h j := square_log (add_pos_of_nonneg_of_pos (sq_nonneg (w.g j))
    (sq_pos_of_pos s.d.eps_pos)) (fun l => ∑ i, s.d.v j i * V i l)
  have hi (j) (_ : j ∈ univ) := (h j).1
  simp only [logSquare,vector_dot]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_le_sum fun j _ => (h j).2

private theorem rem_mean :
    Integrable (fun g => logRemainder w (vector V g)) (law t) ∧
    (∫ g, logRemainder w (vector V g) ∂law t) ≤
       ∑ j, 10000000*pt (T N) (projLog w V j) := by
  have ht : 2 ≤ s.d.T := by rw [s.hT]; linarith only [s.q.ht]
  have h j := change_rem (w.g j) s.d.eps_pos ht (fun l => ∑ i, s.d.v j i * V i l)
  have hi (j) (_ : j ∈ univ) := (h j).1
  simp only [logRemainder,vector_dot]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,← s.hT]
  exact sum_le_sum fun j _ => (h j).2

include a

theorem measure :
    Integrable (fun g => discounted w (vector V g)) (law t) ∧
    (∑ j, correctionWeights w j * gaussianChange (w.g j) s.d.ε √(projSq s V j)) ≤
      (∫ g, discounted w (vector V g) ∂law t) + rowPayment w V := by
  obtain ⟨i₁,h₁⟩ := gain_mean (w:=w) V
  obtain ⟨i₂,h₂⟩ := log_mean (w:=w) V
  obtain ⟨i₃,h₃⟩ := rem_mean (w:=w) V
  have hcp := a.cp
  have hτ := s.ht
  have hf := phiConstant_pos
  have i₄ : Integrable (fun g => error45 w (vector V g)) (law t) :=
    (i₂.const_mul _).add (i₃.const_mul _)
  refine ⟨i₁.sub i₄,?_⟩
  unfold discounted
  rw [integral_sub i₁ i₄,h₁]
  suffices (∫ g, error45 w (vector V g) ∂law t) ≤ rowPayment w V by linarith only [this]
  unfold error45
  rw [integral_add (i₂.const_mul _) (i₃.const_mul _),integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
    (mul_le_mul_of_nonneg_left h₃ (by positivity))).trans ?_
  rw [mul_sum,mul_sum,← sum_add_distrib,rowPayment]
  refine sum_le_sum fun j _ => ?_
  have hp : 0 ≤ projLog w V j := log_nonneg
    (le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
  have ht := s.q.tp
  have hu : 0 ≤ pt (T N) (projLog w V j) := by unfold pt; positivity
  have hw := (weights_between w a.pos.le a.cp a.cp' j).1
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hw)
  linarith only [mul_nonneg (mul_nonneg hf.le hτ) hp,mul_nonneg hcp hu]

end Local45
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (45). Averaging the two sides, retaining the logarithmic contributions on all rows -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix MeasureTheory ProbabilityTheory Real Slicing.RealMove
open Slicing.Paper.Clip Slicing.Paper.Radial
open Slicing.Body (law)
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    (w : Move s.data) {C d : ℝ}

open scoped Classical

private theorem flip (t : ℕ) :
    MeasurePreserving (fun x : Fin t → ℝ => -x) (law t) (law t) := by
  refine measurePreserving_pi _ _ (f := fun (_ : Fin t) (x : ℝ) => -x) ?_
  exact fun _ => ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩

namespace Local45
variable {w} (a : Local45 w) (V : Rows n t)
include a

theorem discounted_flip :
    Integrable (fun g => discounted w (-vector V g)) (law t) ∧
    (∫ g, discounted w (-vector V g) ∂law t) =
    (∫ g, discounted w (vector V g) ∂law t) := by
  have hi := (a.measure V).1
  have he : (fun g => discounted w (-vector V g)) =
      (fun g => discounted w (vector V g)) ∘ (fun g => -g) := by
    funext g
    have hg : vector V (-g) = -vector V g := by
      funext i
      simp [vector,gaussian,mul_neg,sum_neg_distrib]
    rw [Function.comp_apply,hg]
  rw [he]
  refine ⟨((flip t).integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  have h := (flip t).map_eq
  conv_rhs => rw [← h]
  exact (integral_map (flip t).measurable.aemeasurable
    (h.symm ▸ hi.aestronglyMeasurable)).symm

def bad (s : MaxInput N n k ι) (V : Rows n t) :=
  {g | trial (s.d.r/s.d.L^24) V g ≠ vector V g}

theorem discounted_pair (g : Fin t → ℝ) :
    discounted w (vector V g) + discounted w (-vector V g) ≤
    3*(s.d.a*s.d.p)*sqLen (vector V g) + 960*s.q.B*s.d.T/s.d.L^24 +
      (bad s V).indicator (fun _ => (204:ℝ)*k*N) g +
      4*k*(sqLen (vector V g)/(N:ℝ)^30) := by
  have hp := a.pos
  have hq := s.d.p_pos
  have hs := sqLen_nonneg (vector V g)
  have hb := s.q.bn
  have ht := s.T_pos
  have hl := zero_lt_one.trans_le s.d.L_ge
  unfold discounted
  by_cases h : g ∈ bad s V
  · rw [Set.indicator_of_mem h]
    have hc := a.all_gain (-vector V g)
    rw [show sqLen (-vector V g) = sqLen (vector V g) by simp [sqLen]] at hc
    linarith only [hc,a.all_gain (vector V g),error45_nn w a.cp (vector V g),
      error45_nn w a.cp (-vector V g),show 0 ≤ 3*(s.d.a*s.d.p)*sqLen (vector V g) by positivity,
      show 0 ≤ 960*s.q.B*s.d.T/s.d.L^24 by positivity]
  rw [Set.indicator_of_notMem h]
  have he : trial (s.d.r/s.d.L^24) V g = vector V g := not_not.mp h
  have hy : ‖vector V g‖ ≤ s.d.r/s.d.L^24 := by
    have hr : 0 ≤ s.d.r/s.d.L^24 := div_nonneg a.rad.le (by positivity)
    rw [← he]
    exact (trial_norm V hr g).trans (div_le_self hr (by norm_num))
  linarith only [a.pair _ hy,show 0 ≤ 4*k*(sqLen (vector V g)/(N:ℝ)^30) by positivity]

theorem integrated_pair :
    2*(∫ g, discounted w (vector V g) ∂law t) ≤
      3*(s.d.a*s.d.p)*(cov V).trace + 960*s.q.B*s.d.T/s.d.L^24 +
      (law t).real (bad s V) * (204*k*N) + 4*k*((cov V).trace/(N:ℝ)^30) := by
  have hm : MeasurableSet (bad s V) :=
    (measurableSet_eq_fun (trial_continuous _ _).measurable (vector_continuous _).measurable).compl
  obtain ⟨hi,he⟩ := a.discounted_flip V
  have hj := (a.measure V).1
  have h : Integrable (fun g => sqLen (vector V g)) (law t) := (vector_energy V).1
  have h₁ := h.const_mul (3*(s.d.a*s.d.p))
  have h₂ := integrable_const (μ:=law t) (960*s.q.B*s.d.T/s.d.L^24)
  have h₃ := (integrable_const (μ:=law t) ((204:ℝ)*k*N)).indicator hm
  have h₄ := (h.div_const ((N:ℝ)^30)).const_mul (4*k)
  have hu := integral_mono (hj.add hi) (((h₁.add h₂).add h₃).add h₄) (a.discounted_pair V)
  rw [integral_add' hj hi,he,← two_mul,integral_add' ((h₁.add h₂).add h₃) h₄,
    integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂,integral_const_mul,integral_const,
    probReal_univ,one_smul,integral_indicator_const _ hm,smul_eq_mul,integral_const_mul,
    integral_div] at hu
  rw [show (∫ g, sqLen (vector V g) ∂law t) = (cov V).trace from (vector_energy V).2] at hu
  exact hu

end Local45
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8, equation (45). Gaussian changes at a maximizer with the same weights for every ray -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix MeasureTheory ProbabilityTheory Real Slicing.RealMove
open Slicing.Paper.Clip Slicing.Paper.Radial
open Slicing.Body (law)
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    (w : Move s.data) {C d : ℝ}

namespace Local45
variable {w} (a : Local45 w)
include a

theorem displacement (V : Rows n t) (hv : ∀ i, (∑ l, V i l^2) ≤ (s.d.r/s.d.L^27)^2) :
    (∑ j, correctionWeights w j * gaussianChange (w.g j) s.d.ε √(projSq s V j)) ≤
      3*(s.d.a*s.d.p)*(cov V).trace + rowPayment w V + s.q.B/(L N)^20 := by
  have h₁ : (law t).real (bad s V) ≤ 1/(N:ℝ)^30 :=
    bad_rare a.hN a.hn s.hL a.hl a.rad V hv
  have h₂ := a.absorb h₁ (a.trace_bound V hv)
  have h₃ := a.integrated_pair V
  have h₄ := (a.measure V).2
  have h₅ : 0 ≤ 3*(s.d.a*s.d.p)*(cov V).trace :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg a.pos.le s.d.p_pos.le))
      (by rw [← (vector_energy V).2]; exact integral_nonneg fun g => sqLen_nonneg _)
  linarith only [h₂,h₃,h₄,h₅]

open Slicing.Manuscript.MatrixDrop Slicing.Manuscript.MatrixDrop.Insertions
open Slicing.Manuscript.MatrixDrop.Cutoff

omit a in
private theorem projected (Y : Matrix (Fin n) (Fin t) ℝ) (y : ℝ) (j : Fin k) :
    projSq s (fun i l => y*Y i l) j = y^2*normSq (s.d.v j ᵥ* Y) := by
  simp only [projSq,normSq,vecMul,dotProduct,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [mul_left_comm (s.d.v j _) y,← mul_sum,mul_pow,← sq]

omit a in
private theorem shifted_trace (Y : Matrix (Fin n) (Fin t) ℝ) (y : ℝ) :
    (cov (fun i l => y*Y i l)).trace = y^2*frobSq Y := by
  simp only [trace,diag_apply,cov,of_apply,frobSq,normSq,dotProduct,Matrix.col,
    ← sq,mul_pow,mul_sum]
  exact sum_comm

theorem eq45 {R U : ℝ} (hU : 0 ≤ U) (hs : R*U ≤ s.d.r/s.d.L^27) :
    GaussianBound w (correctionWeights w) R U (s.d.a*s.d.p) 3
      (s.q.B/(L N)^20) (16*phiConstant*s.τ) (10^9*s.cp) := by
  refine ⟨weights_between w a.pos.le a.cp a.cp',mul_pos a.pos s.d.p_pos,hU,by norm_num,?_⟩
  intro t Y hY y hy hy'
  let V : Clip.Rows n t := fun i l => y*Y i l
  have hv (i) : (∑ l, V i l^2) ≤ (s.d.r/s.d.L^27)^2 := by
    have h₀ := pow_le_pow_left₀ (mul_nonneg hy hU)
      ((mul_le_mul_of_nonneg_right hy' hU).trans hs) 2
    refine le_trans ?_ h₀
    simp only [V,mul_pow,← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [normSq,dotProduct,Matrix.row,← sq] using hY i) (sq_nonneg y)
  have h := a.displacement V hv
  have hp (j) : √(projSq s V j) = y*√(normSq (s.d.v j ᵥ* Y)) := by
    rw [show projSq s V j = _ from projected Y y j,sqrt_mul (sq_nonneg y),sqrt_sq hy]
  have hh (j) : projLog w V j =
      Tilt.h (normSq (s.d.v j ᵥ* Y)/((w.g j)^2+s.d.ε^2)) y := by
    rw [projLog,show projSq s V j = _ from projected Y y j,mul_div_assoc]
    rfl
  have hc : 3*(s.d.a*s.d.p)*(cov V).trace = 3*y^2*(s.d.a*s.d.p*frobSq Y) := by
    unfold V
    rw [shifted_trace]
    ring
  simpa only [hp,hc,rowPayment,hh] using h

end Local45
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (45). The late scale, with constants inherited from the maximization data -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix MeasureTheory ProbabilityTheory Real Slicing.RealMove
open Slicing.Paper.Clip Slicing.Paper.Radial
open Slicing.Body (law)
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    (w : Move s.data) {C d : ℝ}


theorem from_baseline (b : s.Baseline C d) (hB : s.data.d.betaPlus ≤ s.q.B)
    (hC : 385 ≤ s.d.Cf*s.d.T) (hr : 1 ≤ s.q.B) (ha : 0 < s.d.a) (hp : s.cp ≤ 1/2) :
    Local45 w := by
  have hn : 100 ≤ (N:ℝ) := by exact_mod_cast b.hN
  refine ⟨⟨C,d,b.rows⟩,ha,b.hcp,hp,b.eq22 w hB hC (zero_lt_one.trans_le hr) ha,b.hr,
    b.hr',b.hL,b.hn,b.hk,hn,b.norm,?_,?_⟩
  · rw [b.ε,one_div,inv_pow]
  exact (div_le_self zero_le_one (show 1 ≤ (N:ℝ) by linarith)).trans hr

theorem Local45.scheduled {w : Move s.data} {o : OrderData N n k} (a : Local45 w)
    (ho : o.a = s.d.a) (hp : o.p = s.d.p) (hΛ : s.d.L^200 ≤ 9*s.d.p*s.d.r) :
    GaussianBound w (correctionWeights w) (L N^12) (L N^156/o.p) (o.a*o.p) 3
      (s.q.B/L N^20) (16*phiConstant*s.τ) (10^9*s.cp) := by
  rw [ho,hp]
  have hP := s.d.p_pos
  have hL := zero_lt_one.trans_le s.d.L_ge
  apply a.eq45 (by positivity)
  rw [← s.hL]
  have h₀ : 9 ≤ s.d.L^5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a.hl 5)
  have h₁ := mul_le_mul_of_nonneg_right h₀ (pow_nonneg hL.le 195)
  rw [← pow_add,show (5:ℕ)+195 = 200 from rfl] at h₁
  field_simp
  linarith only [h₁,hΛ]

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The tilted direction estimate at the actual maximizer, for either chain -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

theorem Local45.scalar (a : Local45 w) (ho : o.a = s.d.a) (hp : o.p = s.q.p)
    (hΛ : s.d.L^200 ≤ 9*s.d.p*s.d.r)
    (htau : 16*phiConstant*s.τ ≤ 1/(100*T N)) (hcp : 10^9*s.cp ≤ 1/1000)
    (hc : 3 ≤ C) :
    ScalarBound w (correctionWeights w) (1/T N) (L N^8) (L N^156/o.p) (o.a*o.p) C
      (s.q.B/L N^20) := by
  have h := (a.scheduled ho (hp.trans s.hp.symm) hΛ).scalar_late (o:=o) htau hcp
  refine ⟨h.gamma,h.weights,h.pos,h.cap,h.hc.trans hc,?_⟩
  intro t Y hY y hy hy'
  exact (h.ray t Y hY y hy hy').trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sq_nonneg y)) (mul_nonneg h.pos.le (frob_nn Y))) le_rfl)

theorem baseline_scalar (b : s.Baseline C μ) (hB : s.data.d.betaPlus ≤ s.q.B)
    (hC : 385 ≤ s.d.Cf*s.d.T) (hr : 1 ≤ s.q.B)
    (ho : o.a = s.d.a) (hp : o.p = s.q.p) (hΛ : s.d.L^200 ≤ 9*s.d.p*s.d.r)
    (htau : 16*phiConstant*s.τ ≤ 1/(100*T N)) (hcp : 10^9*s.cp ≤ 1/1000)
    (hc : 3 ≤ C') :
    ScalarBound w (correctionWeights w) (1/T N) (L N^8) (L N^156/o.p) (o.a*o.p) C'
      (s.q.B/L N^20) :=
  (from_baseline w b hB hC hr (ho ▸ o.ap) (by linarith only [hcp])).scalar ho hp hΛ htau hcp hc

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §6. The late optimizer and common deletion on the active face -/
noncomputable section
namespace Slicing.Paper.LateMarks
open Finset Matrix Slicing.Frame Slicing.RealMove
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {C d γ G : ℝ} {gap : (Fin n → ℝ) → Cov n → ℝ}
    {P : Height.Params s.data} {r : Proposal s.q s.rows}

theorem off_face (w : Move s.data) (P : Height.Params s.data)
    (i : Fin n) (hv : ∀ j, s.d.v j i = 0) (hA : s.d.A (Pi.single i 1) = 0) :
    w.Dstar i = 0 := by
  let y := Function.update w.Dstar i 0
  have hle (j) : |y j| ≤ |w.Dstar j| := by
    by_cases hj : j = i <;> simp [y,hj]
  have hnorm : ‖y‖ ≤ ‖w.Dstar‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
      rw [Real.norm_eq_abs]
      exact (hle j).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w.Dstar j)
  have hr : 0 < s.d.r := P.early_radius
  have hrad (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
      radial s.q.B s.d.r c t y ≤ radial s.q.B s.d.r c t w.Dstar := by
    unfold radial
    apply mul_le_mul_of_nonneg_left _ s.q.bn
    apply Real.rpow_le_rpow (mul_nonneg hc (le_max_right _ _)) _ ht
    gcongr
  have hP : s.data.P y ≤ s.data.P w.Dstar := by
    cases hf : s.data.finalRange
    · rw [s.data.P_before hf]
      exact hrad _ _ (by norm_num) (by norm_num)
    rw [s.data.P_final hf]
    exact hrad _ _ (by norm_num) (mul_nonneg (by norm_num) P.T_pos.le)
  have hterm j l : s.d.v j l * y l = s.d.v j l * w.Dstar l := by
    by_cases hl : l = i
    · simp [hl,hv]
    simp [y,hl]
  have hlog : logs s.d.test y = logs s.d.test w.Dstar := by
    simp only [logs,LogData.test,hterm]
  have hpen : s.data.penalties y ≤ s.data.penalties w.Dstar := by
    change s.data.P y+s.Phi (s.x+y)+s.Pi (s.x+y) ≤
      s.data.P w.Dstar+s.Phi (s.x+w.Dstar)+s.Pi (s.x+w.Dstar)
    have he : s.rows.g y = s.rows.g w.Dstar := by
      funext j
      simp only [RowData.g,MaxInput.rows,hterm]
    simp only [s.Phi_move,s.Pi_move,LogData.phiPenalty,dotProduct,he,hterm]
    exact add_le_add_left (add_le_add_left hP _) _
  have hlin : (∑ j, s.d.test.slope j*y j) = ∑ j, s.d.test.slope j*w.Dstar j := by
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj,LogData.test,hA]
    simp [y,hj]
  have h₀ := w.optimum.maximal y (fun j => (hle j).trans (w.optimum.feasible j))
  rw [objective_eq,objective_eq] at h₀
  change logs s.d.test y - (∑ i, s.d.test.slope i * y i) - 3/2*s.d.test.ap*sqLen y -
      s.data.penalties y ≤ logs s.d.test w.Dstar - (∑ i, s.d.test.slope i * w.Dstar i) -
      3/2*s.d.test.ap * sqLen w.Dstar - s.data.penalties w.Dstar at h₀
  rw [hlin,hlog] at h₀
  have hsq : sqLen w.Dstar - sqLen y = (w.Dstar i)^2 := by
    rw [sqLen,sqLen,← sum_sub_distrib,sum_eq_single i]
    · simp [y]
    · intro j _ hj; simp [y,hj]
    simp
  have hp : 0 < s.d.test.ap := mul_pos P.ha s.d.p_pos
  by_contra hn
  have hu : 0 < s.d.test.ap * (sqLen w.Dstar - sqLen y) := by
    rw [hsq]
    exact mul_pos hp (sq_pos_of_ne_zero hn)
  linarith only [h₀,hpen,hu]

theorem active (w : Move s.data) (P : Height.Params s.data)
    (face : Finset (Fin n)) (hv : ∀ j i, i ∉ face → s.d.v j i = 0)
    (hA : ∀ i ∉ face, s.d.A (Pi.single i 1) = 0) : w.J₀ ⊆ face := by
  intro i hi
  by_contra hn
  have hz := off_face w P i (fun j => hv j i hn) (hA i hn)
  have hr : s.d.r/8 < |w.Dstar i| := (mem_filter.mp hi).2
  rw [hz,abs_zero] at hr
  linarith only [hr,show 0 < s.d.r from P.early_radius]

theorem Levels.pad (h : Levels w P C d G r)
    (face : Finset (Fin n)) (hv : ∀ j i, i ∉ face → s.d.v j i = 0)
    (hA : ∀ i ∉ face, s.d.A (Pi.single i 1) = 0) :
    ∃ r' : Proposal s.q s.rows, Levels w P C d G r' ∧ ∀ i ∉ r'.F₁, i ∈ face := by
  let F := r.F₁ ∪ (univ \ face)
  have hF : F ⊆ w.F₀ := by
    apply union_subset h.sub
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_sdiff.mp hi).2 (active w P face hv hA hh)⟩
  have hframe (S : Finset (Fin k)) (a : ℝ) (ha : 0 ≤ a)
      (hs : ∀ z : Fin n → ℝ, (∀ i ∉ r.F₁, z i = 0) →
        (∑ j ∈ S, (∑ i, s.rows.v j i*z i)^2 /
          ((s.rows.g w.Dstar j)^2+(1/(N:ℝ)^10)^2)) ≤ a*∑ i, (z i)^2)
      (z : Fin n → ℝ) (hz : ∀ i ∉ F, z i = 0) :
      (∑ j ∈ S, (∑ i, s.rows.v j i*z i)^2 /
        ((s.rows.g w.Dstar j)^2+(1/(N:ℝ)^10)^2)) ≤ a*∑ i, (z i)^2 := by
    let y := fun i => if i ∈ face then z i else 0
    have he j i : s.rows.v j i * z i = s.rows.v j i * y i := by
      by_cases hi : i ∈ face
      · simp [hi,y]
      simp [MaxInput.rows,hv j i hi]
    have hn : (∑ i, (y i)^2) ≤ ∑ i, (z i)^2 := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ face <;> simp [y,hi,sq_nonneg]
    have hy (i) (hi : i ∉ r.F₁) : y i = 0 := by
      by_cases hp : i ∈ face
      · simp only [y,ite_eq_left hp]
        exact hz i (by simp [F,hi,hp])
      simp [y,hp]
    simp_rw [he]
    exact (hs y hy).trans (mul_le_mul_of_nonneg_left hn ha)
  have hp := s.q.pp
  let r' := {r with F₁ := F
                    eq31 := by
                      intro t ht
                      have ht' := zero_le_one.trans (dyadic_bounds s.q.star_ge ht).1
                      have hf := r.eq31 t ht
                      rw [h.move] at hf ⊢
                      refine hframe _ _ ?_ hf
                      rw [levelFactor,h.phase,ite_eq_right (by decide)]
                      have hc := r.rows.constants.2
                      positivity }
  have hsub : w.F₀ \ F ⊆ w.F₀ \ r.F₁ := by
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun hj => (mem_sdiff.mp hi).2 (mem_union_left _ hj)⟩
  refine ⟨r',⟨h.move,h.phase,h.restart,h.rad,h.upper,h.lower,h.factor,hF,h.tight,
    hframe _ _ (by positivity) h.first,(Nat.cast_le.mpr (card_le_card hsub)).trans h.count⟩,?_⟩
  exact fun i hi => by_contra fun hn => hi (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hn⟩))

end Slicing.Paper.LateMarks
end
end

@[expose] public section

/-! # §8. The score floor at (42) from the incoming weights and (31) -/
noncomputable section
namespace Slicing.Paper.LateMarks
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} {j : Fin k}

theorem target_bound (e : s.q.Exceptions s.rows)
    (hl : s.late = true) (hp : s.q.p*s.q.B ≤ (N:ℝ)^2) (hb : 1 ≤ s.q.B)
    (hC : 1 ≤ r.C) (hj : j ∈ s.q.ordinary ∪ e.prot) :
    1/(4*(N:ℝ)*L N) ≤ r.C*s.target j := by
  have h₁ := (le_mul_of_one_le_right s.q.pp.le hb).trans hp
  have hN := zero_lt_one.trans_le (EarlyInput.dim s.q)
  have hL := zero_lt_one.trans_le s.q.hl
  rcases mem_union.mp hj with hj|hj
  · obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
    have hs : ({i} : Finset ι) ⊆ s.q.eligible :=
      singleton_subset_iff.mpr (mem_filter.mpr ⟨hi,Or.inr (s.late_iff.mp hl)⟩)
    have hw := s.q.total_weights hs
    rw [sum_singleton] at hw
    have ht := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 15))
      s.q.star_le (zero_le_one.trans s.q.star_ge) (by positivity)
    have hm : Real.sqrt (s.q.w i) ≤ 4*(N:ℝ)*L N :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [hw,ht,sq_nonneg ((N:ℝ)*L N)]⟩
    exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (s.q.weight_pos _ hi)) hm).trans
      ((r.rows.eq1 i hi).target j hj)
  have hv : Real.sqrt s.q.p ≤ 4*(N:ℝ)*L N :=
    (Real.sqrt_le_iff.mpr ⟨hN.le,h₁⟩).trans
      ((by linarith only [hN] : (N:ℝ) ≤ 4*(N:ℝ)).trans (le_mul_of_one_le_right (by positivity) s.q.hl))
  exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr s.q.pp) hv).trans
    ((e.protect j hj).1.trans (le_mul_of_one_le_left (e.prot_pos hj).le hC))

theorem assigned_score (e : s.q.Exceptions s.rows)
    (hl : s.late = true) (hp : s.q.p*s.q.B ≤ (N:ℝ)^2) (hb : 1 ≤ s.q.B)
    (hC : 1 ≤ r.C) (hC' : r.C ≤ T N) (hc : 4/r.c₁ ≤ T N)
    (hj : j ∈ s.q.ordinary ∪ e.prot) :
    4*s.q.mStar*(1/(N:ℝ)^3) ≤ |s.d.ell j| := by
  have h₁ := target_bound e hl hp hb hC hj
  have hn := EarlyInput.dim s.q
  have hN := zero_lt_one.trans_le hn
  have hL := zero_lt_one.trans_le s.q.hl
  have ht := s.q.tp
  have he : T N ≤ L N := (le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube
  have hd : L N^6 ≤ (N:ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) hN,Real.log_pow]
    change (↑(6:ℕ):ℝ)*T N ≤ L N
    have ht' := (show 6 ≤ T N^2 from (show 6 ≤ T N by linarith only [s.q.ht]).trans
      (le_self_pow₀ s.q.tg (by decide)))
    norm_num
    exact (mul_le_mul_of_nonneg_right ht' ht.le).trans
      ((show T N^2*T N = T N^3 by ring).trans_le s.q.hcube)
  have hc₁ := r.rows.constants.1
  have hmin : 1/L N ≤ min r.c₁ 1 :=
    le_min ((div_le_iff₀' hL).mpr (by linarith only [mul_le_mul_of_nonneg_right he hc₁.le,(div_le_iff₀ hc₁).mp hc]))
      (div_le_self zero_le_one s.q.hl)
  have hC₀ := r.rows.constants.2
  have hs : 4*s.q.mStar*(4*(N:ℝ)*L N)*r.C ≤ 1/L N*(N:ℝ)^3 := by
    calc
      _ ≤ 4*L N^2*(4*(N:ℝ)*L N)*L N := by
        have hm := zero_lt_one.trans_le s.q.star_ge
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left s.q.star_le (by norm_num)) (by positivity))
          (hC'.trans he) hC₀.le (by positivity)
      _ = 16*L N^4*N := by ring
      _ ≤ L N*L N^4*N := by
        have hx : 16 ≤ L N := by linarith only [s.q.ht,he]
        gcongr
      _ = 1/L N*(L N^6*N) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hd hN.le).trans
        ((show (N:ℝ)*N = (N:ℝ)^2 by ring).trans_le (pow_le_pow_right₀ hn (by decide))))
          (by positivity)
  have h₂ : 4*s.q.mStar*(1/(N:ℝ)^3) ≤ min r.c₁ 1 * (1/(4*(N:ℝ)*L N))/r.C := by
    field_simp
    apply le_of_mul_le_mul_left _ hN
    linarith only [hs,mul_le_mul_of_nonneg_right hmin (by positivity : 0 ≤ (N:ℝ)^3)]
  have h₃ : min r.c₁ 1 * (1/(4*(N:ℝ)*L N))/r.C ≤ min r.c₁ 1 * s.target j :=
    (div_le_iff₀ hC₀).mpr ((mul_le_mul_of_nonneg_left h₁ (le_min hc₁.le zero_le_one)).trans_eq
      (by ring))
  exact (h₂.trans h₃).trans (e.target_on r.rows hj).2

theorem floor (o : OrderData N n k) (e : s.q.Exceptions s.rows)
    (hd : r.Dstar = w.Dstar) (hphase : r.phaseOne = false)
    (hl : s.late = true) (hp : s.q.p*s.q.B ≤ (N:ℝ)^2) (hb : 1 ≤ s.q.B)
    (hC : 1 ≤ r.C) (hC' : r.C ≤ T N) (hc : 4/r.c₁ ≤ T N)
    (he : s.d.ε = 1/(N:ℝ)^10) (hj : j ∉ initial o w e r) :
    1/(N:ℝ)^3 ≤ |s.rows.g r.Dstar j| := by
  rw [show s.rows.g r.Dstar j = w.g j by rw [hd,w.g_eq]; rfl]
  have hmem : j ∈ (s.q.ordinary ∪ e.prot) ∪ (e.deferred ∪ e.unprotected) := by
    rw [union_assoc,e.partition]
    exact mem_univ _
  rcases mem_union.mp hmem with has|hu
  · exact EarlyInput.assigned_floor e he has (assigned_score e hl hp hb hC hC' hc has)
      (fun hs => hj (steep_sub o w e r hs))
  have hraw := (mem_union.mp hu).resolve_left (fun h => hj (deferred_sub o w e r h))
  exact (FallMoments.floor hd hphase he (fun hi => hj (first o w e r hi))
    (norm o w e r (Subset.refl _) j (mem_sdiff.mpr ⟨hraw,hj⟩))
    (s.q.reserve_price r.rows.constants.2.le hC' hp hb)).2

end Slicing.Paper.LateMarks
end
end

@[expose] public section

/-! # §8. Forming the actual initial and final late proposals

The input displacement determines the level tests and the initial marks.
The final two exclusions use the split on precisely the initial falls.
Changing X preserves the level lists, the free coordinates and all scores. -/
noncomputable section
namespace Slicing.Paper.LateMarks
open Finset Slicing.Frame
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {C d γ G : ℝ} {gap : (Fin n → ℝ) → Cov n → ℝ}
    {P : Height.Params s.data} {r : Proposal s.q s.rows}
    {o : OrderData N n k} {e : s.q.Exceptions s.rows}

theorem proposal (o : OrderData N n k) (e : s.q.Exceptions s.rows)
    (h : Radial.Compare w γ gap) (P : Height.Params s.data)
    (hrows : s.q.Rows s.rows s.c₁ C d) (hR : P.cR ≤ 1/324)
    (hg : 1006632960/P.cR ≤ G/32) (he : s.d.ε = 1/(N:ℝ)^10)
    (hC : 21474836480 ≤ C) (hC' : C ≤ T N) (hc : 4/s.c₁ ≤ T N)
    (hl : s.late = true) (hp : s.q.p*s.q.B ≤ (N:ℝ)^2) (hb : 1 ≤ s.q.B)
    (face : Finset (Fin n)) (hv : ∀ j i, i ∉ face → s.d.v j i = 0)
    (hA : ∀ i ∉ face, s.d.A (Pi.single i 1) = 0) :
    ∃ r : Proposal s.q s.rows,
      Levels w P C d G r ∧ (∀ i ∉ r.F₁, i ∈ face) ∧ r.X = initial o w e r := by
  obtain ⟨_,hr⟩ := eq31 h P hrows hR hg he hC
  obtain ⟨r,a,hF⟩ := hr.pad face hv hA
  let r' : Proposal s.q s.rows := {r with
    X := initial o w e r
    endpoint := first o w e r
    floor := fun _ hj => floor o e a.move a.phase hl hp hb
      (by rw [a.upper]; linarith only [hC]) (a.upper.trans_le hC')
      (by rw [a.lower]; exact hc) he hj }
  exact ⟨r',⟨a.move,a.phase,a.restart,a.rad,a.upper,a.lower,a.factor,a.sub,a.tight,a.first,a.count⟩,
    hF,rfl⟩

def finish {p : LateSign.InitialPair N k m} (v : p.Split w.V)
    (h : r.X = initial o w e r) : Proposal s.q s.rows :=
  {r with
    X := v.marks (initial o w e r)
    endpoint := (first o w e r).trans subset_union_left
    floor := fun j hj => r.floor j (fun hx => hj (mem_union_left _ (h ▸ hx))) }

variable {p : LateSign.InitialPair N k m} (v : p.Split w.V)
  (h : r.X = initial o w e r)

theorem finish_levels (a : Levels w P C d G r) : Levels w P C d G (finish v h) :=
  ⟨a.move,a.phase,a.restart,a.rad,a.upper,a.lower,a.factor,a.sub,a.tight,a.first,a.count⟩

theorem finish_marks :
    (finish v h).X = v.marks (initial o w e (finish v h)) := rfl

theorem finish_falls : falls o w e (finish v h) = falls o w e r := rfl

theorem finish_cover {face : Finset (Fin n)} (a : ∀ i ∉ r.F₁, i ∈ face) :
    ∀ i ∉ (finish v h).F₁, i ∈ face := a

theorem finish_deferred : e.deferred ⊆ (finish v h).X :=
  (deferred_sub o w e r).trans subset_union_left

end Slicing.Paper.LateMarks
end
end

@[expose] public section

/-! # §8. The two score floors for a late input, including rows from old groups -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

theorem law_floors (hr : s.q.Rows s.rows s.c₁ C μ) (hl : s.late = true)
    (hp : s.q.p*s.q.B ≤ (N:ℝ)^2) (hb : 1 ≤ s.q.B) (hC : r.C ≤ T N)
    (hc : 4/s.c₁ ≤ T N) (he : s.d.ε = 1/(N:ℝ)^10) :
    (∀ j ∈ s.q.ordinary, s.d.ε ≤ |s.d.ell j|/2) ∧
    (∀ j ∈ s.q.ordinary, s.d.ε ≤ s.c₁*s.target j/L N^6) := by
  have h₁ := EarlyInput.dim s.q
  have hN := zero_lt_one.trans_le h₁
  have hL := zero_lt_one.trans_le s.q.hl
  have hT : T N ≤ L N := (le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube
  have hprice := s.q.reserve_price r.rows.constants.2.le hC hp hb
  have hh : L N^2 ≤ (N:ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) hN,Real.log_pow,Nat.cast_ofNat]
    change 2*T N ≤ L N
    exact (mul_le_mul_of_nonneg_right ((show 2 ≤ T N by linarith only [s.q.ht]).trans
      (le_self_pow₀ s.q.tg (by decide : (2:ℕ) ≠ 0))) s.q.tp.le).trans
      (by rw [← pow_succ]; exact s.q.hcube)
  have h₂ : L N^7 ≤ (N:ℝ)^6 := calc
    _ ≤ (L N^2)^6 := by rw [← pow_mul]; exact pow_le_pow_right₀ s.q.hl (by decide)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hh _
  have h₃ : 1 ≤ s.c₁*L N := by
    have h := (div_le_iff₀' hr.constants.1).mp (hc.trans hT)
    linarith only [h]
  have h₄ : s.d.ε*L N^6 ≤ s.c₁*(1/(N:ℝ)^4) := by
    rw [he]
    field_simp
    apply le_of_mul_le_mul_left _ hL
    linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (N:ℝ)^6)]
  have hu (j) (hj : j ∈ s.q.ordinary) : s.d.ε*L N^6 ≤ s.c₁*s.target j :=
    h₄.trans (mul_le_mul_of_nonneg_left
      (FallMoments.target_lower (r:=r) hl (hC.trans hT) hprice hj) hr.constants.1.le)
  refine ⟨?_,fun j hj => (le_div_iff₀ (by positivity)).mpr (hu j hj)⟩
  intro j hj
  have hh' : 2 ≤ L N^6 := (show 2 ≤ L N by linarith only [s.q.ht,hT]).trans
    (le_self_pow₀ s.q.hl (by decide))
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((mul_le_mul_of_nonneg_left hh' s.d.eps_pos.le).trans
      ((hu j hj).trans (hr.ordinary_target hj).2))

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (41),(48). The summable q-dependent weights. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real OrderData
open Slicing.Manuscript.Assign (Separated geometric_sum)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {j : Fin k} {b r : ℕ}

theorem invF_sum (S : Finset ℕ) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ i ∈ S, 1/F i ≤ B) :
    (∑ i ∈ S, 1/F i) ≤ 2*B := by
  have hs : Separated S (fun i => 1/F i) 2 := by
    intro i hi j hj hij
    rcases F_separated _ i hi j hj hij with h|h
    · right
      rw [← mul_div_assoc,div_le_div_iff₀ (F_pos _) (F_pos _)]
      linarith only [h]
    left
    rw [← mul_div_assoc,div_le_div_iff₀ (F_pos _) (F_pos _)]
    linarith only [h]
  exact (geometric_sum hs (by norm_num) hB
    (fun i _ => (one_div_pos.mpr (F_pos _)).le) hu).trans_eq (by ring)

def envelope (q : ℝ) := if q < 1 then (1:ℝ) else (1/q)^2

theorem envelope_nn (q : ℝ) : 0 ≤ envelope q := by
  rw [envelope]
  split <;> positivity

theorem envelope_sum (hj : j ∈ o.extraRows true) :
    (∑ r ∈ o.intermediate, envelope (o.qAt j r)/F r) ≤ 4*(1/(o.Rf j*o.f j)) := by
  let P := fun r => o.qAt j r < 1
  let y := o.Rf j*o.f j
  have hy : 0 < y := mul_pos (zero_lt_one.trans_le (o.Rf_ge hj))
    (o.f_pos (o.mem_extraRows.mp hj).2.1)
  have hu (r) (hr : r ∈ o.intermediate.filter P) : 1/F r ≤ 1/y := by
    exact one_div_le_one_div_of_le hy ((div_lt_one (F_pos r)).mp (mem_filter.mp hr).2).le
  have hv (r) (hr : r ∈ o.intermediate.filter fun r => ¬P r) : F r ≤ y :=
    (one_le_div (F_pos r)).mp (le_of_not_gt (mem_filter.mp hr).2)
  rw [← sum_filter_add_sum_filter_not o.intermediate P]
  have h₀ := invF_sum _ (one_div_pos.mpr hy).le hu
  have h₁ := div_le_div_of_nonneg_right (F_sum _ hy.le hv) (sq_nonneg y)
  rw [sum_div] at h₁
  refine le_trans ?_ ((add_le_add h₀ h₁).trans_eq ?_)
  · refine le_of_eq (congrArg₂ (· + ·) (sum_congr rfl fun r hr => ?_)
      (sum_congr rfl fun r hr => ?_))
    · rw [envelope,ite_eq_left (mem_filter.mp hr).2]
    rw [envelope,ite_eq_right (mem_filter.mp hr).2]
    change (1/(y/F r))^2/F r = F r/y^2
    have := F_pos r
    field_simp
  · change _ = 4*(1/y)
    field_simp
    <;> ring

def envelopeAt (w : Move s.data) (o : OrderData N n k) (r : ℕ) :=
  ∑ j ∈ extraFalls w o, envelope (o.qAt j r)

theorem envelope_weight (hr : s.q.Rows s.rows s.c₁ C μ)
    (hp : o.p = s.q.p) (hprep : o.Prepared C) (hK : o.Agrees K s)
    (hm : o.M ≤ T N) (hl : s.late = true)
    (hc : 0 ≤ s.cp) (ha : o.a = s.d.a) (hmin : 1/L N ≤ o.a) :
    (∑ r ∈ o.intermediate, envelopeAt w o r / (L N*F r))
      ≤ (16*ageConst*belowConst s C) * (s.W w o/T N^2) := by
  obtain ⟨he,_,hv,_⟩ := size_parts w o hl hc ha hmin
  have hr₀ : 1 < (2:ℝ)^(1/204:ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hA : 0 ≤ ageConst := by have := sub_pos.mpr hr₀; unfold ageConst; positivity
  have hB : 0 ≤ belowConst s C := by have := hprep.pos; unfold belowConst; positivity
  have hL := o.lp
  have h := sum_le_sum (s:=extraFalls w o) fun j hj => envelope_sum (mem_filter.mp hj).1
  rw [← mul_sum,sum_comm] at h
  have h' := div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
    (age_amount hr hp hprep hK hm) (by norm_num))) hL.le
  rw [sum_div] at h'
  refine le_trans ?_ (h'.trans ?_)
  · exact le_of_eq (sum_congr rfl fun r _ => by
      rw [envelopeAt,← sum_div]; ring)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right he hL.le).trans hv) (by positivity))

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (48). Grouping upper falls by q and summing both frame and length bounds. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real OrderData
open Slicing.Manuscript.Assign (Separated geometric_sum)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {j : Fin k} {b r : ℕ}

def qBin (q : ℝ) : ℕ := if h : 1 ≤ q then
  (F_unique (one_div_pos.mpr (zero_lt_one.trans_le h)) (div_le_self zero_le_one h)).exists.choose
  else 0

theorem qBin_spec {q : ℝ} (h : 1 ≤ q) :
    F (qBin q)/2 < 1/q ∧ 1/q ≤ F (qBin q) := by
  rw [qBin,dite_eq_left h]
  exact (F_unique (one_div_pos.mpr (zero_lt_one.trans_le h))
    (div_le_self zero_le_one h)).exists.choose_spec

def bins (o : OrderData N n k) :=
  o.intermediate.sup fun r => univ.sup fun j => qBin (o.qAt j r)+1

theorem bin_lt (o : OrderData N n k) (hr : r ∈ o.intermediate) (j : Fin k) :
    qBin (o.qAt j r) < bins o :=
  Nat.lt_of_succ_le ((le_sup (f:=fun j => qBin (o.qAt j r)+1) (mem_univ j)).trans
    (le_sup (f:=fun r => univ.sup fun j => qBin (o.qAt j r)+1) hr))

def upperAll (w : Move s.data) (o : OrderData N n k) (r : ℕ) :=
  (extraFalls w o).filter fun j => o.f j < F r ∧ 1 ≤ o.qAt j r ∧
    o.upperRange j ∧ floorAt s o r j ≤ |w.g j|

def upperPart (w : Move s.data) (o : OrderData N n k) (r b : ℕ) :=
  (upperAll w o r).filter fun j => qBin (o.qAt j r) = b

def upperBand (b : ℕ) := Band43.upper (1/F b)

def upperConst (s : MaxInput N n k ι) := (100/s.c₁)^2*46080

theorem upper_membership (hj : j ∈ upperPart w o r b) :
    (upperBand b).membership w o true r j := by
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  obtain ⟨he,hf,hq,hu,hg⟩ := mem_filter.mp hj
  refine ⟨(mem_filter.mp he).1,hf,hq,hu,?_,hg⟩
  rw [← hb]
  exact (one_div_le_one_div_of_le (one_div_pos.mpr (zero_lt_one.trans_le hq))
    (qBin_spec hq).2).trans_eq (one_div_one_div _)

theorem upper_coeff (s : MaxInput N n k ι) (b : ℕ) :
    (upperBand b).coeff s ≤ upperConst s * F b^3 := by
  have h := F_pos b
  rw [upperBand, Band43.coeff,upperConst,mul_assoc,neg_div,exp_neg,← one_div]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h₀ := Real.pow_div_factorial_le_exp (√(1/F b)/2) (by positivity) 6
  rw [div_pow,show (6:ℕ) = 2*3 from rfl,pow_mul (√(1/F b)),sq_sqrt (by positivity)] at h₀
  refine (one_div_le_one_div_of_le (by positivity) h₀).trans_eq ?_
  norm_num [Nat.factorial]
  field_simp
  norm_num

theorem upper_frame_sum (s : MaxInput N n k ι) (t : ℕ) :
    (∑ b : Fin t, (upperBand b.val).coeff s) ≤ 2*upperConst s := by
  have hc : 0 ≤ upperConst s := by unfold upperConst; positivity
  rw [Fin.sum_univ_eq_sum_range (fun b => (upperBand b).coeff s)]
  have h := mul_le_mul_of_nonneg_left
    (F_sum (range t) zero_le_one (fun i _ => F_le_one i)) hc
  rw [mul_sum,mul_one,mul_comm (upperConst s) 2] at h
  exact (sum_le_sum (fun b _ => (upper_coeff s b).trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (F_pos b).le (F_le_one b) (by decide : (3:ℕ) ≠ 0)) hc))).trans h

theorem upper_length (w : Move s.data) (o : OrderData N n k) (hr : r ∈ o.intermediate) :
    (∑ b : Fin (bins o), √((upperPart w o r b.val).card*(upperBand b.val).coeff s))^2
      ≤ 8*upperConst s*envelopeAt w o r := by
  let B := fun b => ∑ j ∈ upperPart w o r b, envelope (o.qAt j r)
  have hB : (∑ b ∈ range (bins o), B b) ≤ envelopeAt w o r := by
    have he (j) (_ : j ∈ upperAll w o r) : qBin (o.qAt j r) ∈ range (bins o) :=
      mem_range.mpr (bin_lt _ hr j)
    exact le_trans (le_of_eq (sum_fiberwise_of_maps_to he (fun j => envelope (o.qAt j r))))
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => envelope_nn _))
  have hf (b) : (upperPart w o r b).card*(F b)^2 ≤ 4*B b := by
    unfold B
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    have h := (mem_filter.mp (mem_filter.mp hj).1).2.2.1
    rw [envelope,ite_eq_right h.not_gt,← (mem_filter.mp hj).2]
    nlinarith only [(qBin_spec h).1,F_pos (qBin (o.qAt j r))]
  have hc : 0 ≤ upperConst s := by unfold upperConst; positivity
  have hh (b) (_ : b ∈ range (bins o)) :
      (√((upperPart w o r b).card*(upperBand b).coeff s))^2 ≤
        F b * (4*upperConst s*B b) := by
    rw [sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Band43.coeff_nn _ _))]
    refine (mul_le_mul_of_nonneg_left (upper_coeff s b) (Nat.cast_nonneg _)).trans ?_
    have h := mul_le_mul_of_nonneg_left (hf b) (mul_nonneg (F_pos b).le hc)
    linarith only [h]
  rw [Fin.sum_univ_eq_sum_range
    (fun b => √((upperPart w o r b).card*(upperBand b).coeff s))]
  have hg (b) (_ : b ∈ range (bins o)) : 0 ≤ 4*upperConst s*B b :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => envelope_nn _)
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun b _ => (F_pos b).le) hg hh).trans ?_
  have ha := F_sum (range (bins o)) zero_le_one (fun b _ => F_le_one b)
  refine (mul_le_mul_of_nonneg_right ha (sum_nonneg hg)).trans ?_
  rw [← mul_sum]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hB (by positivity))

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (41). A score below the prescribed floor incurs a Π summand. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real OrderData
open Slicing.Manuscript.Assign (Separated geometric_sum)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {j : Fin k} {b r : ℕ}

theorem floor_psi (o : OrderData N n k) {W ε g d : ℝ}
    (hW : 0 < W) (he : 0 < ε) (hd : 1/L N ≤ d) (hd' : d ≤ T N)
    (he' : ε ≤ W/L N^3) (hg : |g| ≤ W*exp (-d)) :
    (d/2)^2 ≤ psi (T N) (log (W/√(g^2+ε^2))) := by
  have hl := o.lp
  have ht := o.tp
  have hL : 2 ≤ L N := le_trans (by linarith only [o.ht] : 2 ≤ T N) (T_le_L o)
  have hd₀ := (one_div_pos.mpr hl).trans_le hd
  have h₁ : 1/L N ≤ exp (-d) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (exp_pos _)
      ((exp_le_exp.mpr hd').trans_eq (exp_log hl))
  have h₂ : ε ≤ W * exp (-d)*(d/2) :=
    he'.trans (le_trans (show W/L N^3 ≤ W*(1/L N)*(1/L N/2) from by
      field_simp; linarith only [hL]) (mul_le_mul
        (mul_le_mul_of_nonneg_left h₁ hW.le)
        (div_le_div_of_nonneg_right hd (by norm_num)) (by positivity) (by positivity)))
  have hh : √(g^2+ε^2) ≤ W*exp (-(d/2)) := by
    calc
      _ ≤ |g|+ε := Real.sqrt_le_iff.mpr ⟨by positivity,
        by nlinarith only [sq_abs g,mul_nonneg (abs_nonneg g) he.le]⟩
      _ ≤ W*exp (-d)+W*exp (-d)*(d/2) := add_le_add hg h₂
      _ = W*exp (-d)*(d/2+1) := by ring
      _ ≤ W*exp (-d)*exp (d/2) := mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp _) (by positivity)
      _ = _ := by rw [mul_assoc,← exp_add]; ring_nf
  have hu : d/2 ≤ log (W/√(g^2+ε^2)) := by
    rw [← Real.exp_le_exp,Real.exp_log (by positivity),le_div_iff₀' (by positivity)]
    rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hh
    exact hh
  rw [psi]
  refine le_min (pow_le_pow_left₀ (by positivity)
    (hu.trans (le_max_left _ _)) _) ?_
  nlinarith only [sq_nonneg (T N),mul_nonneg (sub_nonneg.mpr hd') (add_nonneg ht.le hd₀.le)]

theorem floor_W {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hL : T N^120 ≤ L N) (hj : j ∈ o.extraRows true) :
    c*t/L N^3 ≤ piW (L N) (T N) c t (o.f j) := by
  have h₀ := o.mem_extraRows.mp hj
  have hf := o.f_pos h₀.2.1
  have hl := o.lp
  have ht' := o.tp
  have h₁ : 1/L N^2 ≤ o.f j := (one_div_le_one_div_of_le
    (mul_pos hl ht') ((mul_le_mul_of_nonneg_left (T_le_L o) hl.le).trans_eq
      (sq _).symm)).trans h₀.2.2.1
  have h₃ : 1/L N^3 ≤ (o.f j*o.Rf j)/T N := by
    rw [show 1/L N^3=1/L N^2/L N from by ring]
    exact div_le_div₀ (mul_nonneg hf.le (zero_le_one.trans (o.Rf_ge hj))) (h₁.trans (le_mul_of_one_le_right hf.le (o.Rf_ge hj)))
      ht' (T_le_L o)
  rw [piW]
  split
  · have h₂ : 1/L N^2 ≤ √(o.f j*o.Rf j/T N) := by
      apply Real.le_sqrt_of_sq_le
      rw [div_pow,one_pow,← pow_mul]
      exact (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ o.hl (by decide : (3:ℕ) ≤ 2*2))).trans h₃
    have h₄ : 100 ≤ L N := o.ht.trans (T_le_L o)
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ c*t by positivity)) (by norm_num : (0:ℝ) ≤ 100))
    field_simp
    <;> linarith only [h₄]
  have h₂ : 1/L N ≤ √(o.f j) := Real.le_sqrt_of_sq_le (by
    rw [div_pow,one_pow]; exact h₁)
  refine le_trans ?_ (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ c*t by positivity)) (by positivity) hL)
  field_simp
  <;> linarith only [o.hl]

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (41). The weighted count of omissions below the score floor. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real OrderData
open Slicing.Manuscript.Assign (Separated geometric_sum)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {j : Fin k} {b r : ℕ}

def severe (w : Move s.data) (o : OrderData N n k) (r : ℕ) :=
  (extraFalls w o).filter fun j => o.f j < F r ∧ 1 ≤ o.qAt j r ∧
    |w.g j| < floorAt s o r j

def penalty (w : Move s.data) (o : OrderData N n k) (j : Fin k) :=
  piRow (L N) (T N) s.d.a s.c₁ s.cp s.d.ε (s.target j) (o.f j) (w.g j)

theorem severe_le (hr : s.q.Rows s.rows s.c₁ C μ)
    (hL : T N^120 ≤ L N) (hmin : 1/L N ≤ s.d.a) (hc : 0 < s.cp)
    (hε : ∀ i ∈ s.q.ordinary, s.d.ε ≤ s.c₁*s.target i/L N^6)
    (hj : j ∈ severe w o r) : s.cp*(1/(L N*F r)) ≤ 64*penalty w o j := by
  obtain ⟨hj,hf,hq,hg⟩ := mem_filter.mp hj
  obtain ⟨he,hfall⟩ := mem_filter.mp hj
  have h₀ := o.mem_extraRows.mp he
  have hf₀ := o.f_pos h₀.2.1
  have ht := o.tp
  have hl := o.lp
  have hF := F_pos r
  have hR := zero_lt_one.trans_le (o.Rf_ge he)
  have hq₀ := o.qAt_pos he r
  have h₁ : 0 < s.target j := (hr.ordinary_target hfall.1).1
  have hW := floor_W hr.constants.1 h₁ hL he
  have hW' := (piW_bounds (L:=L N) o.tg hr.constants.1 h₁ hf₀ h₀.2.2.2).1
  have he' := (hε j hfall.1).trans ((show s.c₁*s.target j/L N^6 =
      (s.c₁*s.target j/L N^3)/L N^3 by ring).trans_le
    (div_le_div_of_nonneg_right hW (by positivity)))
  have ha := (one_div_pos.mpr hl).trans_le hmin
  rw [floorAt] at hg
  rw [penalty,piRow,piB]
  by_cases hu : o.upperRange j
  · have h₂ : √(o.qAt j r) ≤ T N := by
      have h := upper_exp he hu hf.le
      rw [exp_neg,← one_div,one_div_le_one_div hl (by positivity)] at h
      exact (Real.exp_le_exp.mp (h.trans_eq (Real.exp_log hl).symm))
    have h₃ : 1/L N ≤ √(o.qAt j r)/4 := by
      rw [div_le_div_iff₀ hl (by norm_num)]
      exact (show 1*4 ≤ L N by linarith only [o.ht,T_le_L o]).trans
        (le_mul_of_one_le_left hl.le (Real.one_le_sqrt.mpr hq))
    rw [ite_eq_left hu,neg_div] at hg
    have hψ := floor_psi o hW' s.d.eps_pos h₃ (by linarith only [h₂,ht]) he' hg.le
    rw [ite_eq_left (show T N^50/L N ≤ o.f j from hu)]
    change _ ≤ 64*(s.cp*(s.d.a/(o.f j*o.Rf j))*_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ
      (by positivity : 0 ≤ s.cp*(s.d.a/(o.f j*o.Rf j)))) (by norm_num))
    rw [div_pow,div_pow,Real.sq_sqrt hq₀.le,qAt]
    field_simp
    <;> linarith only [(div_le_iff₀ hl).mp hmin]
  have hs := o.sPrime_ge he
  have hs' := zero_lt_one.trans_le hs
  have h₂ : √(o.sPrime j) ≤ L N := by
    refine sqrt_le_iff.mpr ⟨hl.le,?_⟩
    exact (mul_le_of_le_one_right (mul_pos hl ht).le h₀.2.2.2.le).trans
      ((mul_le_mul_of_nonneg_left (T_le_L o) hl.le).trans_eq (sq _).symm)
  have h₃ : 1/L N ≤ T N/√(o.sPrime j) :=
    div_le_div₀ ht.le o.tg (sqrt_pos.mpr hs') h₂
  rw [ite_eq_right hu,neg_div] at hg
  have hψ := floor_psi o hW' s.d.eps_pos h₃ (div_le_self ht.le
    (Real.one_le_sqrt.mpr hs)) he' hg.le
  rw [ite_eq_right (show ¬ T N^50/L N ≤ o.f j from hu)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ
    (by positivity : 0 ≤ s.cp*(1/T N))) (by norm_num))
  rw [div_pow,div_pow,Real.sq_sqrt hs'.le,sPrime]
  field_simp
  <;> linarith only [hf,hf₀]

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. All three classes of remaining falls in the final range. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real OrderData
open Slicing.Manuscript.Assign (Separated geometric_sum)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {j : Fin k} {b r : ℕ}

def lowQ (w : Move s.data) (o : OrderData N n k) (r : ℕ) :=
  (extraFalls w o).filter fun i => o.f i < F r ∧ o.qAt i r < 1

def lowerPart (w : Move s.data) (o : OrderData N n k) (r : ℕ) :=
  (extraFalls w o).filter fun i => o.f i < F r ∧ 1 ≤ o.qAt i r ∧
    ¬o.upperRange i ∧ floorAt s o r i ≤ |w.g i|

def finalO (w : Move s.data) (o : OrderData N n k) (r : ℕ) :=
  commonDrop w o r ∪ tinyRows w o ∪ lowQ w o r ∪ severe w o r

def finalBand (o : OrderData N n k) : Fin (bins o + 1 + 1) → Band43 :=
  Fin.cons .central (Fin.cons .lower fun z => upperBand z.val)

def finalRows (w : Move s.data) (o : OrderData N n k) (r : ℕ) :
    Fin (bins o + 1 + 1) → Finset (Fin k) :=
  Fin.cons (centralPart w o r) (Fin.cons (lowerPart w o r) fun z => upperPart w o r z.val)

theorem final_cover (hs : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    (h : r ∈ o.intermediate) (hj : j ∈ initialRows w \ finalO w o r) :
    ∃ z, j ∈ finalRows w o r z := by
  obtain ⟨hj,hh⟩ := mem_sdiff.mp hj
  simp only [finalO,mem_union,not_or] at hh
  rcases common_cover hs (mem_sdiff.mpr ⟨hj,hh.1.1.1⟩) with hf|hf
  · exact ⟨0,hf⟩
  obtain ⟨hi,hf,hf'⟩ := mem_filter.mp hf
  have h₀ : 1/(L N*T N) ≤ o.f j := le_of_not_gt fun h =>
    hh.1.1.2 (mem_filter.mpr ⟨hi,hf,h⟩)
  have he : j ∈ extraFalls w o := mem_filter.mpr
    ⟨o.mem_extraRows.mpr ⟨rfl,hi,h₀,hf'.trans_le (F_le_one _)⟩,hf⟩
  have hq : 1 ≤ o.qAt j r := le_of_not_gt fun h =>
    hh.1.2 (mem_filter.mpr ⟨he,hf',h⟩)
  have hg : floorAt s o r j ≤ |w.g j| := le_of_not_gt fun h =>
    hh.2 (mem_filter.mpr ⟨he,hf',hq,h⟩)
  by_cases hu : o.upperRange j
  · refine ⟨(⟨_,bin_lt o h j⟩ : Fin (bins o)).succ.succ,?_⟩
    simp only [finalRows,Fin.cons_succ]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,hf',hq,hu,hg⟩,rfl⟩
  refine ⟨(0 : Fin (bins o+1)).succ,?_⟩
  simp only [finalRows,Fin.cons_succ,Fin.cons_zero]
  exact mem_filter.mpr ⟨he,hf',hq,hu,hg⟩

theorem final_mem {z : Fin (bins o+1+1)} (hj : j ∈ finalRows w o r z) :
    j ∈ o.recent ∧ w.fall s.q.ordinary j ∧ (finalBand o z).membership w o true r j := by
  cases z using Fin.cases with
  | zero =>
    simp only [finalRows,Fin.cons_zero] at hj
    exact mem_filter.mp hj
  | succ z =>
    cases z using Fin.cases with
    | zero =>
      simp only [finalRows,Fin.cons_succ,Fin.cons_zero] at hj
      obtain ⟨he,hf,hq,hu,hg⟩ := mem_filter.mp hj
      obtain ⟨he,hfall⟩ := mem_filter.mp he
      simp only [finalBand,Fin.cons_succ,Fin.cons_zero]
      exact ⟨(o.mem_extraRows.mp he).2.1,hfall,he,hf,hq,hu,hg⟩
    | succ z =>
      simp only [finalRows,Fin.cons_succ] at hj
      obtain ⟨he,hfall⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hj).1).1
      simp only [finalBand,Fin.cons_succ]
      exact ⟨(o.mem_extraRows.mp he).2.1,hfall,upper_membership hj⟩

theorem final_frame (s : MaxInput N n k ι) (o : OrderData N n k) :
    (∑ z, (finalBand o z).coeff s) ≤
      Band43.central.coeff s + (Band43.lower.coeff s + 2*upperConst s) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [finalBand,Fin.cons_zero,Fin.cons_succ]
  exact add_le_add le_rfl (add_le_add le_rfl (upper_frame_sum s _))

theorem final_card (w : Move s.data) (o : OrderData N n k) (r : ℕ) :
    ((finalO w o r).card:ℝ) ≤ (commonDrop w o r).card + (tinyRows w o).card +
      envelopeAt w o r + (severe w o r).card := by
  have hq : ((lowQ w o r).card:ℝ) ≤ envelopeAt w o r := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=lowQ w o r) (filter_subset _ _)
      (fun j _ _ => envelope_nn _))
    rw [sum_congr rfl (fun j hj =>
      (show envelope (o.qAt j r) = 1 by rw [envelope,ite_eq_left (mem_filter.mp hj).2.2]))]
    simp
  have hu (U V : Finset (Fin k)) : ((U ∪ V).card:ℝ) ≤ (U.card:ℝ)+V.card := by
    exact_mod_cast card_union_le U V
  exact (hu _ _).trans (add_le_add ((hu _ _).trans (add_le_add (hu _ _) hq)) le_rfl)

theorem final_length (w : Move s.data) (o : OrderData N n k) (h : r ∈ o.intermediate) :
    (∑ z, √((finalRows w o r z).card*(finalBand o z).coeff s))^2 ≤
      3*((centralPart w o r).card*Band43.central.coeff s) +
      3*((lowerPart w o r).card*Band43.lower.coeff s) +
      24*upperConst s*envelopeAt w o r := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [finalBand,finalRows,Fin.cons_zero,Fin.cons_succ]
  have h₁ (a b c : ℝ) : (a+(b+c))^2 ≤ 3*a^2+3*b^2+3*c^2 := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]
  refine (h₁ _ _ _).trans ?_
  rw [sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Band43.coeff_nn _ _)),
    sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Band43.coeff_nn _ _))]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (upper_length w o h)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (41). Summing the severe omissions against Π. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real OrderData
open Slicing.Manuscript.Assign (Separated geometric_sum)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {j : Fin k} {b r : ℕ}

theorem penalty_nn (hc : 0 ≤ s.cp) (ha : 0 ≤ s.d.a)
    (hfin : s.finalRange = true) (hj : j ∈ extraFalls w o) :
    0 ≤ penalty w o j := by
  have h := (piB_bounds o.lp o.tg ha (s.final_iff.mp hfin).2
    (o.f_pos (o.mem_extraRows.mp (mem_filter.mp hj).1).2.1)).1
  unfold penalty piRow psi
  positivity

theorem penalty_sum (hc : 0 ≤ s.cp) (ha : 0 ≤ s.d.a) (hfin : s.finalRange = true)
    (heq : ∀ i ∈ s.q.ordinary, s.q.rowRatio i = o.f i) :
    (∑ j ∈ extraFalls w o, penalty w o j) ≤ s.Pi w.z := by
  rw [MaxInput.Pi,piPenalty,s.hT,s.hL,hfin,piRows,ite_eq_left rfl]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (s:=extraFalls w o) ?_ ?_)
  · refine sum_congr rfl fun j hj => ?_
    rw [heq j (mem_filter.mp hj).2.1]
    rfl
  · intro j hj
    have hm := (mem_filter.mp hj).2.1
    exact mem_filter.mpr ⟨hm,by rw [heq _ hm]
                                exact (o.mem_extraRows.mp (mem_filter.mp hj).1).2.2⟩
  intro j hj _
  have h := (piB_bounds o.lp o.tg ha (s.final_iff.mp hfin).2
    ((one_div_pos.mpr (mul_pos o.lp o.tp)).trans_le (mem_filter.mp hj).2.1)).1
  unfold piRow psi
  positivity

theorem severe_weight (hr : s.q.Rows s.rows s.c₁ C μ) (ha : o.a = s.d.a)
    (hL : T N^120 ≤ L N) (hmin : 1/L N ≤ o.a) (hc : 0 < s.cp)
    (hε : ∀ i ∈ s.q.ordinary, s.d.ε ≤ s.c₁*s.target i/L N^6)
    (hfin : s.finalRange = true) (heq : ∀ i ∈ s.q.ordinary, s.q.rowRatio i = o.f i) :
    (∑ r ∈ o.intermediate, (severe w o r).card/(L N*F r)) ≤
      128/s.cp*(s.W w o/T N^2) := by
  have hl := o.lp
  have ht := o.tp
  have ha' : 0 ≤ s.d.a := ha ▸ o.ap.le
  have h₀ := (penalty_sum (w:=w) hc.le ha' hfin heq).trans
    (size_parts w o (s.final_iff.mp hfin).1 hc.le ha hmin).2.2.2.2
  have hrow (j) (hj : j ∈ extraFalls w o) :
      (∑ r ∈ o.intermediate, if j ∈ severe w o r then 1/(L N*F r) else 0) ≤
        128/s.cp*penalty w o j := by
    rw [← sum_filter]
    have hu (r) (hr' : r ∈ o.intermediate.filter (fun r => j ∈ severe w o r)) :
        1/F r ≤ 64*penalty w o j*L N/s.cp := by
      have h := severe_le hr hL (hmin.trans_eq ha) hc hε (mem_filter.mp hr').2
      have hF := F_pos r
      field_simp at h ⊢
      linarith only [h]
    have hn := penalty_nn hc.le ha' hfin hj
    have hb := div_le_div_of_nonneg_right (invF_sum _ (by positivity) hu) hl.le
    rw [sum_div] at hb
    refine le_trans (le_of_eq ?_) (hb.trans_eq (by field_simp; ring))
    exact sum_congr rfl fun r _ => by ring
  have h := sum_le_sum hrow
  rw [sum_comm,← mul_sum] at h
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left h₀ (by positivity)))
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_filter,show (extraFalls w o).filter (fun j => j ∈ severe w o r) =
    severe w o r from by
      ext j
      rw [mem_filter,and_iff_right_of_imp]
      exact fun h => (mem_filter.mp h).1,
    sum_const,nsmul_eq_mul]
  ring

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The final range of (41) and (48), with both matrix tests. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real OrderData
open Slicing.Manuscript.Assign (Separated geometric_sum)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {j : Fin k} {b r : ℕ}

variable {D C₃₂ C' : ℝ}

theorem lower_weight (hr : s.q.Rows s.rows s.c₁ C μ)
    (hp : o.p = s.q.p) (hprep : o.Prepared C) (hK : o.Agrees K s)
    (hm : o.M ≤ T N) (hl : s.late = true)
    (hc : 0 ≤ s.cp) (ha : o.a = s.d.a) (hmin : 1/L N ≤ o.a) :
    (∑ r ∈ o.intermediate, (lowerPart w o r).card * Band43.lower.coeff s/(L N*F r))
      ≤ 5*(1/s.c₁)^2 * belowConst s C * (s.W w o/T N^2) := by
  obtain ⟨he,_,hv,_⟩ := size_parts w o hl hc ha hmin
  have hL := o.lp
  have ht := o.tp
  have hB : 0 ≤ belowConst s C := by have := hprep.pos; unfold belowConst; positivity
  have hE := w.energy_nn
  have hW := (div_le_div_of_nonneg_right he hL.le).trans hv
  have hnn := Band43.coeff_nn s .lower
  have h₀ := level_sum o hm (by positivity : 0 ≤ belowConst s C*w.E*Band43.lower.coeff s)
  refine le_trans ?_ (h₀.trans ?_)
  · refine sum_le_sum fun r h => ?_
    have hs : lowerPart w o r ⊆ belowPart w o r := by
      intro j hj
      obtain ⟨he,hf,_⟩ := mem_filter.mp hj
      obtain ⟨he,hfall⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(o.mem_extraRows.mp he).2.1,hfall,hf⟩
    rw [mul_right_comm (belowConst s C*w.E)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (below_count hr hp hprep hK h hs) hnn) (mul_nonneg hL.le (F_pos _).le)
  have h₁ : T N*Band43.lower.coeff s ≤ (1/s.c₁)^2 := by
    rw [Band43.coeff,← mul_div_assoc,div_le_iff₀' (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ o.tg (by decide)) (sq_nonneg _)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 5)) hB)
      hW (by positivity) (by positivity))

def finalConst (s : MaxInput N n k ι) (o : OrderData N n k) (C C₃₂ : ℝ) :=
  coreConst s o C C₃₂ + 5*o.M*belowConst s C +
    (1+24*upperConst s)*(16*ageConst*belowConst s C) + 128/s.cp +
    3*centerConst s C₃₂ + 3*(5*(1/s.c₁)^2*belowConst s C)

variable (hr : s.q.Rows s.rows s.c₁ C μ)
    (hp : o.p = s.q.p) (hprep : o.Prepared C) (hK : o.Agrees K s)
    (hm : o.M ≤ T N) (hfin : s.finalRange = true)
    (hc : 0 < s.cp) (ha : o.a = s.d.a) (hmin : 1/L N ≤ o.a)
    (hs : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V)) (h₀ : 0 ≤ C₃₂)
    (hε : ∀ i ∈ s.q.ordinary, s.d.ε ≤ |s.d.ell i|/2)
    (hL : T N^120 ≤ L N)
    (hε' : ∀ i ∈ s.q.ordinary, s.d.ε ≤ s.c₁*s.target i/L N^6)
    (heq : ∀ i ∈ s.q.ordinary, s.q.rowRatio i = o.f i)
    (hF : Band43.central.coeff s + (Band43.lower.coeff s + 2*upperConst s) ≤ C')
    (h₁ : finalConst s o C C₃₂ ≤ C')

def finalCounts : RowCounts w o true C' where
  t := bins o+1+1
  O := finalO w o
  bands _ := finalBand o
  rows := finalRows w o
  cover := fun _ h _ hj => final_cover hs h hj
  recent _ _ _ _ hj := (final_mem hj).1
  falling _ _ _ _ hj := (final_mem hj).2.1
  condition _ _ _ _ hj := (final_mem hj).2.2
  frame _ _ := (final_frame s o).trans hF
  total := by
    have hl := (s.final_iff.mp hfin).1
    have hU : 0 ≤ upperConst s := by unfold upperConst; positivity
    have hA := common_weight hr hl hc.le ha hmin h32 h₀ hm
    have hB := small_weight (w:=w) hr hp hprep hK hm hl hc.le ha hmin
      (final:=true) (fun h => by contradiction)
    have hC := mul_le_mul_of_nonneg_left
      (envelope_weight (w:=w) hr hp hprep hK hm hl hc.le ha hmin)
      (by positivity : 0 ≤ 1+24*upperConst s)
    have hD := severe_weight (w:=w) hr ha hL hmin hc hε' hfin heq
    have hE := mul_le_mul_of_nonneg_left
      (central_weight hl hc.le ha hmin h32 h₀ hm hε) (by norm_num : (0:ℝ) ≤ 3)
    have hG := mul_le_mul_of_nonneg_left
      (lower_weight (w:=w) hr hp hprep hK hm hl hc.le ha hmin) (by norm_num : (0:ℝ) ≤ 3)
    have hW : 0 ≤ s.W w o/T N^2 := (mul_nonneg o.tp.le (Nat.cast_nonneg _)).trans
      (size_parts w o hl hc.le ha hmin).2.2.2.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ hW)
    refine le_trans ?_ ((add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add hA hB) hC) hD) hE) hG).trans_eq (by unfold finalConst; ring))
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun r h => ?_
    exact (div_le_div_of_nonneg_right (add_le_add (final_card w o r) (final_length w o h))
      (mul_nonneg o.lp.le (F_pos _).le)).trans_eq (by
        simp [smallDrop];ring)

def finalData (d : Dyadic o) (hD : 1 < D) (hmax : o.a ≤ 1)
    (h₀' : 1 ≤ C') (h₁' : 5*C₃₂ ≤ C') (hC : (2/s.c₁)^2*(5*C+1) ≤ C') :
    ∀ b i, d.OmissionData hD K true w (testRows w o i) C' b i :=
  (finalCounts hr hp hprep hK hm hfin hc ha hmin hs h32 h₀ hε hL hε' heq hF h₁).complete
    hD d hr (s.final_iff.mp hfin).1 hc.le hprep hK hp hm ha hmin hmax hs h32 hε h₀' h₁' hC

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. Omission estimates for the actual two matrix tests -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

variable {p : Preparation N n k κ} {hD : 1 < D} {V : p.WithMarks hD}
open OrderData

structure LawConstants (s : MaxInput N n k ι) (o : OrderData N n k) (C C₃₂ C' : ℝ) : Prop where
  three : 3 ≤ C'
  five : 5*C₃₂ ≤ C'
  first : (2/s.c₁)^2*(5*C+1) ≤ C'
  prior : beforeConst s o C C₃₂ ≤ C'
  final : finalConst s o C C₃₂ ≤ C'
  bands : Band43.central.coeff s + (Band43.lower.coeff s + 2*upperConst s) ≤ C'
  large : 4*comparisonConstant (allowance43 C') ≤ L N
  tau : 16*phiConstant*s.τ ≤ 1/(100*T N)
  cp : 10^9*s.cp ≤ 1/1000
  scale : T N^120 ≤ L N

structure LawInput (V : p.WithMarks hD) (s : MaxInput N n k ι) (C C₃₂ C' μ : ℝ) : Prop where
  constants : LawConstants s p.o C C₃₂ C'
  rows : s.q.Rows s.rows s.c₁ C μ
  prev : p.r.C = C
  final : p.final = s.finalRange
  price : p.o.p = s.q.p
  rate : p.o.a = s.d.a
  late : s.late = true
  agree : p.o.Agrees V.K s
  cover : s.q.ordinary ⊆ p.o.recent ∪ s.q.oldRows
  ratio : ∀ i ∈ s.q.ordinary, s.q.rowRatio i = p.o.f i
  cp : 0 < s.cp
  pos : 0 ≤ C₃₂
  lambda : s.d.L^200 ≤ 9*s.d.p*s.d.r
  less : s.q.p*s.q.B ≤ (N:ℝ)^2
  budget : 1 ≤ s.q.B
  width : 4/s.c₁ ≤ T N

namespace LawInput
variable (g : LawInput V s C C₃₂ C' μ)

include g in
theorem scalar (h : Local45 w) :
    ScalarBound w (correctionWeights w) (1/T N) (L N^8) (L N^156/p.o.p) (p.o.a*p.o.p) C'
      (s.q.B/L N^20) :=
  h.scalar g.rate g.price g.lambda g.constants.tau g.constants.cp g.constants.three

def omissions (h : Local45 w) (hC : r.C ≤ T N)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V)) :
    ∀ b i, V.d.OmissionData hD V.K p.final w (testRows w p.o i) C' b i := by
  have hf := law_floors g.rows g.late g.less g.budget hC g.width h.eps
  have hp : p.o.Prepared C := g.prev ▸ p.prepared
  have hm : p.o.M ≤ T N := p.s.q.hm'
  have hu : p.o.a ≤ 1 := p.upper.trans (div_le_self zero_le_one p.o.tg)
  have h₀ : 1 ≤ C' := by linarith only [g.constants.three]
  rw [g.final]
  cases he : s.finalRange with
  | false =>
    have hfin : T N/L N ≤ p.o.a := by
      rw [g.rate]
      apply le_of_not_gt
      intro hl
      exact Bool.false_ne_true (he.symm.trans (s.final_iff.mpr ⟨g.late,hl.le⟩))
    exact beforeData g.rows g.price hp g.agree hm g.late g.cp.le g.rate p.lower hfin
      g.cover h32 g.pos hf.1 g.constants.first g.constants.prior V.d hD hu h₀ g.constants.five
  | true =>
    exact finalData g.rows g.price hp g.agree hm he g.cp g.rate p.lower g.cover h32 g.pos
      hf.1 g.constants.scale hf.2 g.ratio g.constants.bands g.constants.final V.d hD hu h₀
      g.constants.five g.constants.first

end LawInput

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The initial set in (42) and the actual projection tests (43) from the clipped Gaussian law. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

variable {p : Preparation N n k κ} {hD : 1 < D} {V : p.WithMarks hD}
namespace LawInput
variable (g : LawInput V s C C₃₂ C' μ)
open LateMarks

include g in
theorem marked_tests (h : Local45 w) (e : s.q.Exceptions s.rows)
    (hd : r.Dstar = w.Dstar) (hph : r.phaseOne = false)
    (hC : r.C ≤ T N) (hc : 4/r.c₁ ≤ T N)
    (hM : FallMoments.coefficient C₃₂ r.c₁ ≤ T N)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V))
    (hB : 15*C*(4/r.c₁)^2 ≤ L N) (hw : s.W w p.o ≤ L N^10*w.V) :
    ∃ t : V.d.Tests hD V.K p.final w (falls p.o w e r),
      t.C = allowance43 C' ∧ Nonempty (t.test.pair.Split w.V) := by
  have ht : T N ≤ L N := (le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube
  have hp := s.q.reserve_price r.rows.constants.2.le hC g.less g.budget
  have hi := LateMarks.first p.o w e r
  have hn := LateMarks.survival p.o w e r g.late (hC.trans ht) hp hc h.eps
  have hs := steep_sub p.o w e r
  let t : V.d.Tests hD V.K p.final w (falls p.o w e r) :=
    tests_of_eq35 (H:=e.prot) (X₀:=LateMarks.initial p.o w e r)
      (g.omissions h hC h32) (g.scalar h)
      p.lower p.upper p.s.q.hm' le_rfl g.late g.cp.le g.rate g.constants.large
      hd hph h.eps hp g.pos hM h32 rfl hi hn hs
      p.r.F₁ V.e p.old V.face V.tests
  exact ⟨t,rfl,t.split_initial (H:=e.prot) (X₀:=LateMarks.initial p.o w e r)
    hd hph h.eps hp rfl hi hn hs g.rows hB g.price p.s.q.hm' hw⟩

end LawInput

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§6–8. Closing the two projection tests before selecting the late signs -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

variable {p : Preparation N n k κ} {hD : 1 < D} {V : p.WithMarks hD}
namespace LawInput
variable (g : LawInput V s C C₃₂ C' μ)
open LateMarks

include g in
theorem initial_bound (hC : C ≤ T N) : 15*C*(4/s.c₁)^2 ≤ L N := by
  have ht := s.q.tp
  have hc := g.rows.constants
  have hh := g.width
  have h₀ : 15 ≤ T N := by linarith only [s.q.ht]
  have h₁ : 0 < C := hc.2
  have h₂ : 0 < s.c₁ := hc.1
  calc
    _ ≤ T N*T N*(T N)^2 := by gcongr
    _ = (T N)^4 := by ring
    _ ≤ L N := (pow_le_pow_right₀ s.q.tg (by decide : (4:ℕ) ≤ 120)).trans g.constants.scale

include g in
theorem finish {G γ : ℝ} {gap : (Fin n → ℝ) → Slicing.Frame.Cov n → ℝ}
    (h : Local45 w) (e : s.q.Exceptions s.rows)
    (hr : Radial.Compare w γ gap) (P : Height.Params s.data)
    (hR : P.cR ≤ 1/324) (hg : 1006632960/P.cR ≤ G/32)
    (hC : 21474836480 ≤ C) (hC' : C ≤ T N)
    (hM : FallMoments.coefficient C₃₂ s.c₁ ≤ T N)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V))
    (hw : s.W w p.o ≤ L N^10*w.V)
    {face : Finset (Fin n)} (hv : ∀ j i, i ∉ face → s.d.v j i = 0)
    (hA : ∀ i ∉ face, s.d.A (Pi.single i 1) = 0) :
    ∃ (r : Proposal s.q s.rows) (t : V.d.Tests hD V.K p.final w (falls p.o w e r))
      (v : t.test.pair.Split w.V),
      Levels w P C μ G r ∧ (∀ i ∉ r.F₁, i ∈ face) ∧
      r.X = v.marks (LateMarks.initial p.o w e r) ∧ t.C = allowance43 C' := by
  obtain ⟨r,a,hF,hX⟩ := LateMarks.proposal p.o e hr P g.rows hR hg h.eps hC hC' g.width
    g.late g.less g.budget face hv hA
  obtain ⟨t,he,⟨v⟩⟩ := g.marked_tests h e a.move a.phase (a.upper.trans_le hC')
    (by rw [a.lower]; exact g.width) (by rw [a.lower]; exact hM)
    h32 (by rw [a.lower]; exact g.initial_bound hC') hw
  exact ⟨LateMarks.finish v hX,t,v,finish_levels v hX a,finish_cover v hX hF,rfl,he⟩

end LawInput

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. From (5) and the preceding preparation to the two late projection estimates -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

variable {p : Preparation N n k κ} {hD : 1 < D} {V : p.WithMarks hD}
namespace LawInput
open LateMarks

set_option maxHeartbeats 1000000 in
theorem baseline {G : ℝ} (w : Move s.data)
    (P : Height.Params s.data) (g : LawInput V s C (Radial.coeff C μ P.cR) C' μ)
    (b : s.Baseline C μ) (e : s.q.Exceptions s.rows) (hd : 0 ≤ μ)
    (hB : s.data.d.betaPlus ≤ s.q.B) (hCf : 385 ≤ s.d.Cf*s.d.T)
    (hR : P.cR ≤ 1/324) (hg : 1006632960/P.cR ≤ G/32)
    (hC : 21474836480 ≤ C) (hC' : C ≤ T N)
    (hM : FallMoments.coefficient (Radial.coeff C μ P.cR) s.c₁ ≤ T N)
    (hsmall : Radial.smallCoeff s*T N ≤ 1/(2*(1+8*Real.pi))) (hs : P.scheduled)
    (hf : (∑ j ∈ p.o.recent, p.o.f j) ≤ L N^4*s.q.B)
    {face : Finset (Fin n)} (hv : ∀ j i, i ∉ face → s.d.v j i = 0)
    (hA : ∀ i ∉ face, s.d.A (Pi.single i 1) = 0) :
    ∃ (r : Proposal s.q s.rows) (t : V.d.Tests hD V.K p.final w (falls p.o w e r))
      (v : t.test.pair.Split w.V),
      Levels w P C μ G r ∧ (∀ i ∉ r.F₁, i ∈ face) ∧
      r.X = v.marks (LateMarks.initial p.o w e r) ∧ t.C = allowance43 C' := by
  have ht : T N ≤ L N := (le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube
  have h45 := from_baseline w b hB hCf g.budget (show 0 < s.d.a from P.ha)
    (by linarith only [g.constants.cp])
  have hr : Radial.Compare w s.gamma s.d.gap :=
    ⟨b.eq23 w,fun _ _ hh => s.d.gap_nonneg hh,s.gamma_le hB hCf,b.hcp,P.ha.le,hsmall⟩
  have he : (s.d.E.card:ℝ) ≤ s.q.B := by rw [s.hE]; exact MaxInput.exception_bound (.inr hB)
  have h32 := Radial.eq32 P g.rows hd he h45.h22 hr.test hr.gap_nn hr.gamma b.hcp hsmall hs
  have hQ := p.o.Q_upper p.prepared (g.prev.trans_le (hC'.trans ht))
    (p.upper.trans (div_le_self zero_le_one p.o.tg)) hf
  have hw := MaxInput.W_upper w p.o g.late g.rate p.lower p.upper (.inr hB)
    hr.pi_bound hQ
  exact g.finish h45 e hr P hR hg hC hC' hM h32 hw hv hA

end LawInput

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. Enlarging the frame constant after the projection tests are fixed -/
noncomputable section
namespace Slicing.Paper.Groups
open Finset
variable {N n k : ℕ} {ι : Type*} {q : Groups N k ι} {x : RowData n k}
  {c₁ C C' μ : ℝ}

theorem Rows.widen (hr : q.Rows x c₁ C μ) (hm : 0 ≤ μ) (hc : C ≤ C') :
    q.Rows x c₁ C' μ := by
  refine ⟨⟨hr.constants.1,hr.constants.2.trans_le hc⟩,hr.disjoint,?_,?_⟩
  · intro i hi
    have h := hr.eq1 i hi
    refine ⟨h.positive,h.gap,fun j hj => (h.target j hj).trans
      (mul_le_mul_of_nonneg_right hc (h.positive j hj).le),?_,?_,h.recent⟩
    · exact fun z => (h.matrix z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (q.weight_pos i hi).le)
        (sum_nonneg fun _ _ => sq_nonneg _))
    · intro hl
      have hb : 0 ≤ (q.G i).birth.B := by
        rw [q.budgets i hi]
        exact q.budget_nn _ (by have := q.born i hi; omega)
      exact (h.count hl).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc hb) (zero_le_one.trans hl.le))
  obtain ⟨Y,hY,hy⟩ := hr.eq3
  exact ⟨Y,hY.trans (mul_le_mul_of_nonneg_right hc q.bn),fun z =>
    (hy z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hm) q.pp.le)
      (sum_nonneg fun _ _ => sq_nonneg _))⟩

end Slicing.Paper.Groups
end
end

@[expose] public section

/-! # §8. Parameters for both projections, chosen before the late signs -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

open Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
variable {p : Preparation N n k κ} {z : RowWidths N} {V : p.WithMarks z.hd}
  {P : Height.Params s.data} {i : ℕ} {Λ₀ A H ε : ℝ}
  {face : Finset (Fin n)}

def signingWidth (C C' : ℝ) := max C (comparisonConstant (allowance43 C'))

structure StageParameters (s : MaxInput N n k ι) (P : Height.Params s.data)
    (z : RowWidths N) (C C' μ A H ε : ℝ) where
  W : ℝ
  G : ℝ
  M : ℝ
  F : ℝ
  l₀ : ℕ
  δ : ℝ
  κ : ℝ
  cw : ℝ
  K : ℝ
  hl : 0 < l₀
  hδ : 0 < δ
  hδ' : δ ≤ 1/6
  hκ : 0 < κ
  hK : 0 < K
  hcw : 0 ≤ cw
  hcw' : 12*signingConstant*cw ≤ 1
  w_nn : 0 ≤ W
  w_le : W ≤ Real.sqrt (T N)
  G_le : 5184 ≤ G
  smallRad : P.cR ≤ 1/324
  radius : 1006632960/P.cR ≤ G/32
  frame : 21474836480 ≤ C
  count : C + 2*Radial.coeff C μ P.cR + 4*G*z.cu^2 +
    16*C/s.c₁^2 + 4*G*W^2 ≤ H
  hT : 40000 ≤ T N
  hC : signingWidth C C' ≤ T N
  sign : 4*signingConstant ≤ T N
  shift : 320*signingConstant ≤ s.c₁*Real.sqrt (T N)
  res : 8*(2*(4*signingConstant+K)+4) ≤ s.c₁*Real.sqrt (T N)
  large : 65*A ≤ T N
  scale : 2*(s.τ+64*s.cp+32) ≤ T N
  widths : (16*s.q.M*z.ce*z.cw)^2 + 128*C*s.q.M*z.cu^2 ≤ cw^2
  first : FallMoments.coefficient (Radial.coeff C μ P.cR) s.c₁ ≤ T N
  moment : FallMoments.coefficient (Radial.coeff C μ P.cR) s.c₁ ≤ M
  reserve : 9*reserveCoeff (2*((l₀:ℝ)+1/κ^2)) (signingWidth C C') K M s.q.M ≤ A
  alpha : P.α⁻¹ ≤ A
  chain : 1 + 96*(comparisonConstant (allowance43 C'))^2 ≤ F
  scales : (4*signingConstant)^2*M*s.q.M ≤ F
  main : chainCoeff F ≤ A
  small : ε ≤ 1
  rate : totalRate l₀ δ κ cw K (L N) ≤ ε/2
  loss : (65*A)/T N^(varsigma N z.D) ≤ ε/2
  extra : 32*(comparisonConstant (allowance43 C'))^2+4*comparisonConstant (allowance43 C') ≤ H*(65*A)

structure StageState (s : MaxInput N n k ι) (V : p.WithMarks z.hd) (P : Height.Params s.data)
    (e : s.q.Exceptions s.rows) (face : Finset (Fin n)) (i : ℕ) (Λ₀ C C' μ A H ε : ℝ) where
  par : StageParameters s P z C C' μ A H ε
  law : LawInput V s C (Radial.coeff C μ P.cR) C' μ
  schedule : Signing.PhaseTwoAt P Λ₀ i
  start : L N^220 ≤ Λ₀
  horizon : i ≤ horizonTwo N
  drad : P.drad = 1
  budget : s.data.d.betaPlus ≤ s.q.B
  epsCoeff : 385 ≤ s.d.Cf*s.d.T
  unit : ∀ j, (∑ i, (s.d.v j i)^2) = 1
  level : s.q.HighRule
  double : s.q.p = 2*s.q.pAt (s.q.now-1)
  hM : p.o.M = s.q.M
  plateau : p.o.plateau = s.q.throughPlateau
  amount : s.q.throughPlateau = true → s.d.a = 1/T N
  smallCoeff : Radial.smallCoeff s*T N ≤ 1/(2*(1+8*Real.pi))
  mu : 0 ≤ μ
  baseline : s.Baseline C μ
  fits : e.Matches s.d
  cap : e.Caps z .lateTwo par.W
  sum : (∑ j ∈ p.o.recent, p.o.f j) ≤ L N^4*s.q.B
  sub : face ⊆ V.K
  dense : ∀ j i, i ∈ face → s.d.v j i ≠ 0
  padded : ∀ j i, i ∉ face → s.d.v j i = 0
  linear : ∀ i ∉ face, s.d.A (Pi.single i 1) = 0

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§8–9. The late input and the enlarged frame bound for signing -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

open Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
variable {p : Preparation N n k κ} {z : RowWidths N} {V : p.WithMarks z.hd}
  {P : Height.Params s.data} {i : ℕ} {Λ₀ A H ε : ℝ}
  {face : Finset (Fin n)}

namespace StageState
variable (b : StageState s V P e face i Λ₀ C C' μ A H ε)

theorem width (C C' : ℝ) : C ≤ signingWidth C C' := le_max_left _ _

include b

theorem scheduled : P.scheduled := by
  rcases P.hΓ with hh|hh
  · exact Or.inl ⟨hh,by rw [b.drad]; linarith only [P.ht]⟩
  exact Or.inr ⟨hh,b.drad⟩

theorem small : s.cp ≤ 1/2 := by linarith only [b.law.constants.cp]

theorem h45 (w : Move s.data) : Local45 w :=
  from_baseline w b.baseline b.budget b.epsCoeff b.law.budget P.ha b.small

theorem produce (w : Move s.data) :
    ∃ (r : Proposal s.q s.rows) (t : V.d.Tests z.hd V.K p.final w (LateMarks.falls p.o w e r))
      (v : t.test.pair.Split w.V),
      LateMarks.Levels w P C μ b.par.G r ∧ (∀ j ∉ r.F₁, j ∈ face) ∧
      r.X = v.marks (LateMarks.initial p.o w e r) ∧ t.C = allowance43 C' :=
  LawInput.baseline w P b.law b.baseline e b.mu b.budget b.epsCoeff b.par.smallRad
    b.par.radius b.par.frame ((width C C').trans b.par.hC) b.par.first b.smallCoeff b.scheduled
    b.sum b.padded b.linear

set_option maxHeartbeats 1200000 in
def stage (l : LateMarks.Levels w P C μ b.par.G r)
    {I : Finset (Fin n)} (a : Reservation w r I z)
    (t : V.d.Tests z.hd V.K p.final w (LateMarks.falls p.o w a.incoming r))
    (v : t.test.pair.Split w.V)
    (hmarks : r.X = v.marks (LateMarks.initial p.o w a.incoming r))
    (ht : t.C = allowance43 C')
    (he : a.incoming = e) (hl : a.l₀ = b.par.l₀)
    (hδ : a.δ = b.par.δ) (hκ : a.κ = b.par.κ)
    (hcw : a.cw = b.par.cw) (hK : a.K = b.par.K)
    (hcover : ∀ j ∉ r.F₁, j ∈ I) :
    Stage t v a P Λ₀ i (signingWidth C C') μ A ε H where
  falls := rfl
  marks := hmarks
  schedule := b.schedule
  start := b.start
  horizon := b.horizon
  drad := b.drad
  less := b.law.less
  budget := .inr b.budget
  running := b.law.budget
  phase := l.phase
  eps := (b.h45 w).eps
  unit := b.unit
  nle := b.baseline.hn
  kle := b.baseline.hk
  level := b.level
  double := b.double
  hM := b.hM
  plateau := b.plateau
  amount := b.amount
  h22 := (b.h45 w).h22
  compare := ⟨s.gamma,s.d.gap,b.baseline.eq23 w,fun _ _ hh => s.d.gap_nonneg hh,
    s.gamma_le b.budget b.epsCoeff⟩
  smallCoeff := b.smallCoeff
  rows := b.law.rows.widen b.mu (width C C')
  mu := b.mu
  cover := hcover
  W := b.par.W
  G := b.par.G
  M := b.par.M
  F := b.par.F
  w_nn := b.par.w_nn
  w_le := b.par.w_le
  cap := by rw [he]; exact b.cap
  G_le := b.par.G_le
  hJ := l.count
  count := by unfold LateMarks.K; rw [l.upper,l.lower]; exact b.par.count
  hT := b.par.hT
  hC := b.par.hC
  hr := l.upper.trans_le ((width C C').trans b.par.hC)
  width := by rw [l.lower]; exact b.law.width
  sign := b.par.sign
  shift := b.par.shift
  res := by rw [hK,l.lower]; exact b.par.res
  large := b.par.large
  scale := b.par.scale
  widths := by rw [l.upper,hcw]; exact b.par.widths
  moment := by rw [l.upper,l.lower]; exact b.par.moment
  reserve := by rw [hl,hκ,hK]; exact b.par.reserve
  alpha := b.par.alpha
  chain := by change 1+96*(comparisonConstant t.C)^2 ≤ _; rw [ht]; exact b.par.chain
  scales := b.par.scales
  main := b.par.main
  small := b.par.small
  rate := by rw [hl,hδ,hκ,hcw,hK]; exact b.par.rate
  loss := b.par.loss
  extra := by
    change 32*(comparisonConstant t.C)^2 + 4*comparisonConstant t.C ≤ _
    rw [ht]
    exact b.par.extra
  comparison := (show t.test.pair.C = comparisonConstant (allowance43 C') from
      congrArg comparisonConstant ht).trans_le (le_max_right _ _)
  rowsSmall := by rw [l.upper]; exact b.law.rows

end StageState

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The common choice of marks, coordinates and two projection tests -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

open Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
variable {p : Preparation N n k κ} {z : RowWidths N} {V : p.WithMarks z.hd}
  {P : Height.Params s.data} {i : ℕ} {Λ₀ A H ε : ℝ}
  {face : Finset (Fin n)}

namespace StageState
variable (b : StageState s V P e face i Λ₀ C C' μ A H ε)

def plan (l : LateMarks.Levels w P C μ b.par.G r)
    (hm : LateMarks.initial p.o w e r ⊆ r.X)
    (hx : ∀ j ∈ face, |w.z j| ≤ 1/2) : LatePlan w r z where
  e := e
  matchesIn := b.fits
  marked := (LateMarks.deferred_sub p.o w e r).trans hm
  hd := l.move
  face := face
  prescribed := ∅
  sub := empty_subset _
  dense := b.dense
  padded := b.padded
  hx := hx
  Wu := z.Wu .lateTwo
  hw := by
    change 0 < z.cu * price N z.D * Real.sqrt (T N)
    have hp := price_pos (zero_lt_one.trans_le s.q.hl) (by linarith only [s.q.ht]) z.hd
    have ht := s.q.tp
    have hu := z.hu
    positivity
  l₀ := b.par.l₀
  δ := b.par.δ
  κ := b.par.κ
  cw := b.par.cw
  K := b.par.K
  hl := b.par.hl
  hδ := b.par.hδ
  hδ' := b.par.hδ'
  hκ := b.par.hκ
  hK := b.par.hK
  hcw := b.par.hcw
  hcw' := b.par.hcw'

def nextPrep (l : LateMarks.Levels w P C μ b.par.G r) :=
  Preparation.scheduled b.schedule (s.late_iff.mp b.law.late) l.phase

structure Bundle (b : StageState s V P e face i Λ₀ C C' μ A H ε) (w : Move s.data) where
  r : Proposal s.q s.rows
  l : LateMarks.Levels w P C μ b.par.G r
  hm : LateMarks.initial p.o w e r ⊆ r.X
  hx : ∀ j ∈ face, |w.z j| ≤ 1/2
  g : (b.nextPrep l).JointPlan (b.plan l hm hx)
  t : V.d.Tests z.hd V.K p.final w (LateMarks.falls p.o w e r)
  v : t.test.pair.Split w.V
  st : Stage t v g.input P Λ₀ i (signingWidth C C') μ A ε H
  fixed : w.J₀ ⊆ g.marks.J

set_option maxHeartbeats 1500000 in
theorem assemble (hx : ∀ j ∈ face, |w.z j| ≤ 1/2) : Nonempty (b.Bundle w) := by
  obtain ⟨r,t,v,l,hf,hmarks,ht⟩ := b.produce w
  have hm : LateMarks.initial p.o w e r ⊆ r.X := by
    rw [hmarks]
    exact subset_union_left
  obtain ⟨g⟩ := (b.nextPrep l).joint_plan (b.plan l hm hx)
  exact ⟨⟨r,l,hm,hx,g,t,v,b.stage l g.input t v hmarks ht rfl rfl rfl rfl rfl rfl
    (g.cover hf),g.fixed hf l.sub⟩⟩

end StageState

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§7–9. Passing the ordered weights and geometric data to the next law -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

open Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
variable {p : Preparation N n k κ} {z : RowWidths N} {V : p.WithMarks z.hd}
  {P : Height.Params s.data} {i : ℕ} {Λ₀ A H ε : ℝ}
  {face : Finset (Fin n)}

namespace Preparation.Cut
variable {w₀ : Move p.s.data} {u : Slicing.Paper.Signing p.s w₀ p.r}
  {a : Signing.Advance p.r} {s' : MaxInput N n k (κ ⊕ ℝ)}
  {P' : Height.Params s'.data}

theorem ratios
    (hq : s'.q = (u.groups a).live) (hp : a.p = 2*p.s.q.p)
    (hr : s'.q.Rows s'.rows s'.c₁ C μ) :
    ∀ j ∈ s'.q.ordinary, s'.q.rowRatio j = p.o.f j := by
  intro j hj
  have ht : s'.q.now = p.s.q.now+1 := by rw [hq]; rfl
  have hl : s'.q.lateStart = p.s.q.lateStart := by rw [hq]; rfl
  have hc : s'.q.Cd = p.s.q.Cd := by rw [hq]; rfl
  have he : s'.q.p = 2*p.s.q.p := by rw [hq]; exact (u.groups_price a).trans hp
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  obtain ⟨l,h₀,hj',hb⟩ := live_birth hq i hi j hj
  have h₁ := s'.q.born i hi
  rw [hb,ht] at h₁
  have h₂ := (p.r.proposed p.phase).born l h₀
  change (p.r.proposedGroup l).birth.step + 1 + (p.r.proposedGroup l).age = p.s.q.now+1 at h₂
  have hage : (s'.q.G i).age = (p.r.proposedGroup l).age := by omega
  rw [s'.q.rowRatio_eq hr hi hj,he]
  change _ = p.r.proposedWeight (p.r.labelOf j) / (2*p.s.q.p)
  rw [p.r.label_eq h₀ hj',Groups.w,Proposal.proposedWeight,Group.weight,Group.weight,
      Group.updates,Group.updates,Groups.lateSteps,ht,hl,hc,hb,hage]

theorem agree_live (cut : Cut V u)
    (hq : s'.q = (u.groups a).live) (hr : s'.rows = u.restricted) :
    p.o.Agrees V.K s' := by
  intro j hj ho
  have hs : j ∈ u.ordinary := by rwa [hq,Groups.live_ordinary,u.groups_ordinary] at ho
  have hc : ∀ i, s'.d.v j i = if i ∈ V.K then p.s.d.v j i / u.ρ j else 0 := by
    intro i
    change s'.rows.v j i = _
    rw [hr]
    exact cut.coord j i
  have ht : s'.target j = u.nextTarget j / u.ρ j := by
    change s'.rows.target j = _
    rw [hr]
    rfl
  obtain ⟨b,he,_,he'⟩ := u.successful_multiple V.sub hs (cut.alive.1 j) hc ht
  rw [he,he' hj,one_smul]
  rfl

set_option maxHeartbeats 1000000 in
theorem law (cut : Cut V u) (hq : s'.q = (u.groups a).live)
    (hr : s'.rows = u.restricted) (hp : a.p = 2*p.s.q.p)
    (hrow : s'.q.Rows s'.rows s'.c₁ C μ)
    (hprev : p.r.C = C)
    (hfinal : p.final = s'.finalRange) (ha : p.a = s'.d.a)
    (hconst : LawConstants s' p.o C (Radial.coeff C μ P'.cR) C')
    (hsc : Signing.PhaseTwoAt P' Λ₀ i) (hstart : L N^220 ≤ Λ₀)
    (hi : i ≤ horizonTwo N) (hd : P'.drad = 1) (hμ : 0 ≤ μ)
    (hcp : 0 < s'.cp) (hless : s'.q.p*s'.q.B ≤ (N:ℝ)^2)
    (hbudget : 1 ≤ s'.q.B) (hwidth : 4/s'.c₁ ≤ T N) :
    LawInput V s' C (Radial.coeff C μ P'.cR) C' μ := by
  have ht : s'.q.now = p.s.q.now+1 := by rw [hq]; rfl
  have hl : s'.q.lateStart = p.s.q.lateStart := by rw [hq]; rfl
  have hlate : s'.late = true := s'.late_iff.mpr (by rw [ht,hl]; exact p.late)
  have hprice : s'.q.p = 2*p.s.q.p := by rw [hq]; exact (u.groups_price a).trans hp
  refine ⟨hconst,hrow,hprev,hfinal,hprice.symm,ha,hlate,cut.agree_live hq hr,?_,
    ratios hq hp hrow,hcp,?_,?_,hless,hbudget,hwidth⟩
  · intro j hj
    by_cases ho : j ∈ s'.q.oldRows
    · exact mem_union_right _ ho
    have he : p.o = p.r.order p.phase s'.d.a P'.ha p.plateau := by
      unfold Preparation.o
      congr
    rw [he]
    exact mem_union_left _
      ((history_ages p.phase P'.ha p.plateau ht (live_birth hq) j hj).mpr ho)
  · have := hrow.constants.2
    have := P'.hR
    unfold Radial.coeff Radial.Compare.priceFactor
    positivity
  · rw [s'.hL]
    have hb : s'.d.r = P'.drad*s'.d.Λ/(9*s'.d.p) := P'.hr
    rw [hb,hd,one_mul,mul_div_cancel₀ _ (by have := s'.d.p_pos; positivity)]
    exact scheduled_lambda hsc hstart hi hd

end Preparation.Cut

end Slicing.Paper.Correction.Dyadic
end
end
