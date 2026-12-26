module

public import Slicing.PaperSavingStart

@[expose] public section

/-! # §5.1, page 11. Mean square error of horizontal clipping

The error starts at radius R. For exit times below ⌈100 H⌉ m², use
the Gaussian exponential moment with parameter equal to the inverse
square root of the variance rate. For the other times integrate the
remaining first moment of the geometric exit bound. -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open Finset MeasureTheory ProbabilityTheory Clip
open Slicing.Body (law)
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {n r : ℕ} (V : Rows n r) {m R H L : ℝ}

private def loss (R x : ℝ) : ℝ := (max (-R) (min R x) - x)^2

private theorem loss_le (hR : 0 ≤ R) (x : ℝ) : loss R x ≤ x^2 := by
  unfold loss
  rcases le_total x (-R) with h|h
  · rw [min_eq_right (h.trans (neg_le_self hR)),max_eq_left h]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos
      (h.trans (neg_nonpos.mpr hR))]; linarith only [hR])
  rcases le_total x R with h'|h'
  · rw [min_eq_right h',max_eq_right h,sub_self]
    simpa using sq_nonneg x
  · rw [min_eq_left h',max_eq_right (neg_le_self hR)]
    apply sq_le_sq.mpr
    rw [abs_of_nonpos (sub_nonpos.mpr h'),abs_of_nonneg (hR.trans h')]
    linarith only [hR]

private theorem loss_exp {a : ℝ} (ha : 0 < a) (hR : 0 ≤ R) (x : ℝ) :
    loss R x ≤ (8/a^2 * Real.exp (-(a*R/2))) *
      (Real.exp (a*x) + Real.exp (-a*x)) := by
  rcases le_total |x| R with hx|hx
  · rw [loss,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1,sub_self]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity
  have hp := Real.pow_div_factorial_le_exp (a*|x|/2) (by positivity) 2
  norm_num [Nat.factorial,div_pow,mul_pow,sq_abs] at hp
  have h₁ : x^2 ≤ 8/a^2 * Real.exp (a*|x|/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hp]
  have h₂ : Real.exp (a*|x|) ≤ Real.exp (a*x) + Real.exp (-a*x) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (loss_le hR x).trans (h₁.trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hx ha.le]

private theorem loss_gauss (v : Fin r → ℝ) (t : ℝ≥0) (hR : 0 ≤ R) :
    Integrable (fun g => loss R (Real.sqrt t * gaussian v g)) (law r) ∧
    (∫ g, loss R (Real.sqrt t * gaussian v g) ∂law r) ≤ (t:ℝ) * ∑ j, v j^2 := by
  have hi := (gaussian_sq_integrable v).const_mul (t:ℝ)
  have hl (g : Fin r → ℝ) : loss R (Real.sqrt t * gaussian v g) ≤ (t:ℝ)*(gaussian v g)^2 :=
    (loss_le hR _).trans_eq (by rw [mul_pow,Real.sq_sqrt t.coe_nonneg])
  have hi' : Integrable (fun g => loss R (Real.sqrt t * gaussian v g)) (law r) :=
    hi.mono_nonneg (by unfold loss gaussian; fun_prop) (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ hl)
  refine ⟨hi',(integral_mono hi' hi hl).trans_eq ?_⟩
  rw [integral_const_mul,gaussian_sq_mean]

private theorem early_gauss (v : Fin r → ℝ) (t : ℝ≥0) (hH : 100 ≤ H)
    (ht : (t:ℝ) ≤ 404*H) (hR : 1000*H*Real.sqrt (∑ j, v j^2) ≤ R) :
    (∫ g, loss R (Real.sqrt t * gaussian v g) ∂law r) ≤
      16*Real.exp (-10*H)*(∑ j, v j^2) := by
  let q := ∑ j, v j^2
  have hp : 0 < H := by linarith only [hH]
  have hr : 0 ≤ R := (by positivity : 0 ≤ 1000*H*Real.sqrt (∑ j, v j^2)).trans hR
  have hi := loss_gauss v t hr
  have hq : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
  rcases hq.eq_or_lt with h|h
  · change 0 = ∑ j, v j^2 at h
    exact hi.2.trans_eq (by rw [← h,mul_zero,mul_zero])
  let a := (Real.sqrt q)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have haa : a^2 = q⁻¹ := by unfold a; rw [inv_pow,Real.sq_sqrt h.le]
  have hR' : 1000*H ≤ a*R := by
    rw [show a = (Real.sqrt q)⁻¹ from rfl,inv_mul_eq_div,le_div_iff₀ (Real.sqrt_pos.mpr h)]
    exact hR
  let c := 8/a^2 * Real.exp (-(a*R/2))
  let d := a*Real.sqrt t
  have hi' (u : ℝ) : Integrable (fun g => Real.exp (u * gaussian v g)) (law r) :=
    mgf_pos_iff.mp (by rw [gaussian_mgf]; exact Real.exp_pos _)
  have hpp : ∀ g, loss R (Real.sqrt t * gaussian v g) ≤
      c*(Real.exp (d*gaussian v g)+Real.exp (-d*gaussian v g)) := by
    intro g
    simpa only [c,d,neg_mul,mul_assoc] using loss_exp ha hr (Real.sqrt t * gaussian v g)
  refine (integral_mono hi.1 (((hi' d).add (hi' (-d))).const_mul c) hpp).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (hi' d) (hi' (-d))]
  change c * (mgf (gaussian v) (law r) d + mgf (gaussian v) (law r) (-d)) ≤ _ * q
  rw [gaussian_mgf,gaussian_mgf,neg_sq]
  have hd : q*d^2 = (t:ℝ) := by
    rw [show d = a*Real.sqrt t from rfl,mul_pow,haa,Real.sq_sqrt t.coe_nonneg,
      ← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]
  change c * (Real.exp (q*d^2/2) + Real.exp (q*d^2/2)) ≤ _
  rw [hd]
  calc
    _ = 16*Real.exp (-(a*R/2)+(t:ℝ)/2)*q := by
      unfold c
      rw [haa,div_inv_eq_mul,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hH,hR',ht])) (by norm_num)) h.le

private theorem block_size (hm : 0 < m) (hm' : m ≤ 2) (hH : 100 ≤ H) :
    ((⌈100*H⌉₊:ℝ)+2)*((m.toNNReal^2:ℝ≥0):ℝ) ≤ 404*H := by
  have hp : 0 < H := by linarith only [hH]
  rw [NNReal.coe_pow, Real.coe_toNNReal _ hm.le]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hm' 2) (by positivity)).trans ?_
  linarith only [hH,Nat.ceil_lt_add_one (show 0 ≤ 100*H by positivity)]

private theorem late_moment (a : ℝ) (hm : 0 < m) (hm' : m ≤ 2) (hH : 100 ≤ H) :
    (∫ ω in {ω | (⌈100*H⌉₊:ℝ≥0)*m.toNNReal^2 < b.duration a m ω},
      (b.duration a m ω:ℝ) ∂P) ≤ Real.exp (-10*H) := by
  have hh := (geometric_exit (b.duration_meas a m)
    (pow_pos (Real.toNNReal_pos.mpr hm) 2) (b.duration_tail a hm)).2 ⌈100*H⌉₊
  have hbp := block_size hm hm' hH
  have hp : 0 < H := by linarith only [hH]
  have hd : 404*H ≤ Real.exp (40*H) := by
    have h := Real.pow_div_factorial_le_exp (40*H) (by positivity) 2
    norm_num [Nat.factorial] at h
    linarith only [h,hp.le,mul_le_mul_of_nonneg_right hH hp.le]
  have he : (1/2:ℝ)^⌈100*H⌉₊ ≤ Real.exp (-50*H) := by
    rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg,Real.exp_log (by norm_num),one_div]]
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [Nat.le_ceil (100*H),mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
      (Nat.cast_nonneg (α := ℝ) ⌈100*H⌉₊)]
  exact hh.trans ((mul_le_mul (hbp.trans hd) he (by positivity) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring))

theorem clipping_error_integrable {a : ℝ} (ha : 0 < a) (ham : a < m)
    (i : Fin n) (hR : 0 ≤ R) :
    Integrable (fun z => (b.clipped V a m R z i - b.displacement V a m z i)^2)
      (P.prod (law r)) := by
  have hu := (measurable_pi_apply i).comp (b.clipped_meas V a m R)
  have hv := (measurable_pi_apply i).comp (b.displacement_meas V a m)
  exact (b.displacement_coord_sq_integrable V ha ham i).mono_nonneg
    (((hu.sub hv).pow_const 2).aestronglyMeasurable) (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun z => loss_le hR (b.displacement V a m z i))

theorem clipping_error (hm : 1 < m) (hm' : m ≤ 2) (hH : 100 ≤ H) (i : Fin n)
    (hR : 1000*H*Real.sqrt (cov V i i) ≤ R) :
    Integrable (fun z => (b.clipped V 1 m R z i - b.displacement V 1 m z i)^2)
      (P.prod (law r)) ∧
    (∫ z, (b.clipped V 1 m R z i - b.displacement V 1 m z i)^2 ∂P.prod (law r)) ≤
      20*Real.exp (-10*H)*cov V i i := by
  have hmp := zero_lt_one.trans hm
  have hp : 0 < H := by linarith only [hH]
  have hr := (by positivity : 0 ≤ 1000*H*Real.sqrt (cov V i i)).trans hR
  have hi := b.clipping_error_integrable V zero_lt_one hm i hr
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  let q := cov V i i
  have heq : (∑ j, V i j^2) = q := by simp [q,cov,sq]
  have hq : 0 ≤ q := heq ▸ sum_nonneg fun _ _ => sq_nonneg _
  let T (ω : Ω) : ℝ := b.duration 1 m ω
  let A := {ω | (⌈100*H⌉₊:ℝ≥0)*m.toNNReal^2 < b.duration 1 m ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (b.duration_meas 1 m)
  have hti : Integrable T P := b.duration_integrable 1 hmp
  let K := 16*Real.exp (-10*H)*q
  have hb : Integrable (fun ω => K + A.indicator T ω * q) P :=
    (integrable_const _).add ((hti.indicator hA).mul_const _)
  refine (integral_mono hi.integral_prod_left hb (fun ω => ?_)).trans ?_
  · change (∫ g, loss R (Real.sqrt (b.duration 1 m ω)*gaussian (V i) g) ∂law r) ≤ _
    by_cases ha : ω ∈ A
    · rw [Set.indicator_of_mem ha]
      refine (loss_gauss (V i) _ hr).2.trans ?_
      rw [heq]
      exact le_add_of_nonneg_left (by unfold K; positivity)
    rw [Set.indicator_of_notMem ha,zero_mul,add_zero]
    have ht : (b.duration 1 m ω:ℝ) ≤ 404*H := by
      have hl := NNReal.coe_le_coe.mpr (show b.duration 1 m ω ≤
        (⌈100*H⌉₊:ℝ≥0)*m.toNNReal^2 from le_of_not_gt ha)
      rw [NNReal.coe_mul, NNReal.coe_natCast] at hl
      refine hl.trans (le_trans ?_ (block_size hmp hm' hH))
      exact mul_le_mul_of_nonneg_right (by linarith only) NNReal.zero_le_coe
    unfold K
    rw [← heq]
    exact early_gauss (V i) _ hH ht (by rw [heq]; exact hR)
  · rw [integral_add (integrable_const _) ((hti.indicator hA).mul_const _),integral_const,
      probReal_univ,one_smul,integral_mul_const,integral_indicator hA]
    have ht : (∫ ω in A, T ω ∂P) ≤ Real.exp (-10*H) := b.late_moment 1 hmp hm' hH
    change 16*Real.exp (-10*H)*q + _ ≤ 20*Real.exp (-10*H)*q
    linarith only [mul_le_mul_of_nonneg_right ht hq,mul_nonneg (Real.exp_pos (-10*H)).le hq]

theorem clipping_error_log (hm : 1 < m) (hm' : m ≤ 2) (hL : 100 ≤ L) (i : Fin n)
    (hR : 1000*(30*Real.log L)*Real.sqrt (cov V i i) ≤ R) :
    Integrable (fun z => (b.clipped V 1 m R z i - b.displacement V 1 m z i)^2)
      (P.prod (law r)) ∧
    (∫ z, (b.clipped V 1 m R z i - b.displacement V 1 m z i)^2 ∂P.prod (law r)) ≤
      (L⁻¹)^250*cov V i i := by
  have hp : 0 < L := by linarith only [hL]
  have hH : 100 ≤ 30*Real.log L := by
    have h := Real.log_le_log (show (0:ℝ) < 2^6 by norm_num)
      ((by norm_num : (2:ℝ)^6 ≤ 100).trans hL)
    rw [Real.log_pow,Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_gt_d9]
  obtain ⟨hi,ht⟩ := b.clipping_error V hm hm' hH i hR
  have hq : 0 ≤ cov V i i := by
    simp only [cov,Matrix.of_apply]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  refine ⟨hi,ht.trans (mul_le_mul_of_nonneg_right ?_ hq)⟩
  have hh : 20 ≤ Real.exp (Real.log L) := by rw [Real.exp_log hp]; linarith only [hL]
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  have he : (L⁻¹)^250 = Real.exp ((250:ℝ)*(-Real.log L)) := by
    simpa only [Nat.cast_ofNat,Real.exp_neg,Real.exp_log hp] using (Real.exp_nat_mul (-Real.log L) 250).symm
  rw [he,← Real.exp_add,Real.exp_le_exp]
  linarith only [hH]

end Slicing.Paper.Motion.Driver
end
end
