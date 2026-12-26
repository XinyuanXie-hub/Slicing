module

public import Slicing.PaperJumpMean
public import Slicing.ExitComparison
public import Slicing.PaperOutgoingLipschitz

@[expose] public section

/-! Clipping with the added variance δ (U + Y Yᵀ) at both endpoints.
The resulting logarithmic bound is uniform in the regularizer. -/
noncomputable section
namespace Slicing.Exit
open Finset StopLog
open scoped Classical

variable {s b d q r w e ρ δ : ℝ}

def tailWeight (δ : ℝ) := Real.log (2/δ)

def soft (b d q r y δ : ℝ) := (b+y)^2 + (d+r*q) + δ*(q+y^2)

theorem soft_floor (hb : b^2+d+q=1) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (ht : 0 < δ) (ht' : δ ≤ 1) (y : ℝ) :
    δ/2 ≤ soft b d q r y δ := by
  have hh : 1 ≤ 2*((b+y)^2+d+q+y^2) := by
    linarith only [hb,sq_nonneg (b+2*y),hd,hq]
  unfold soft
  linarith only [mul_le_mul_of_nonneg_left hh ht.le,
    mul_le_mul_of_nonneg_right ht' (add_nonneg (sq_nonneg (b+y)) hd),mul_nonneg hr hq]

theorem tailWeight_nn (ht : 0 < δ) (ht' : δ ≤ 1) : 0 ≤ tailWeight δ :=
  Real.log_nonneg ((one_le_div ht).mpr (by linarith))

def flag (x : ℝ) (s : ℝ) := if x ≤ (2*s)^2 then (1:ℝ) else 0

theorem flag_nn (x s : ℝ) : 0 ≤ flag x s := by unfold flag; split <;> norm_num

theorem soft_tail {x y z : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (ht : 0 < δ) (ht' : δ ≤ 1)
    (hz : δ/2 ≤ z) (hy : y ≤ z) (he : x ≤ 2*y + 2*e^2) (hp : 0 < y) :
    Real.log y + max 0 (Real.log (s^2/y)) ≤
      Real.log z + tailWeight δ * (flag x s + e^2/s^2) := by
  have hn := tailWeight_nn ht ht'
  have ha := flag_nn x s
  have hh : 0 ≤ e^2/s^2 := by positivity
  have hz' := hp.trans_le hy
  rw [Real.log_div (by positivity) hp.ne',add_max,add_zero,add_sub_cancel]
  apply max_le
  · exact (Real.log_le_log hp hy).trans (le_add_of_nonneg_right (by positivity))
  rcases le_total (s^2) y with hl|hl
  · exact (Real.log_le_log (by positivity) (hl.trans hy)).trans (le_add_of_nonneg_right (by positivity))
  have hq : 1 ≤ flag x s + e^2/s^2 := by
    unfold flag
    split
    · linarith
    · rw [zero_add,one_le_div (by positivity)]
      linarith
  refine le_trans ?_ (add_le_add le_rfl (le_mul_of_one_le_right hn hq))
  rw [tailWeight,← Real.log_mul hz'.ne' (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ ht]
  linarith only [hz,mul_le_mul_of_nonneg_right (pow_le_one₀ hs.le hs' (n:=2)) ht.le]

theorem soft_loss (hs : 0 < s) (hs' : s ≤ 1) (ht : 0 < δ) (ht' : δ ≤ 1)
    (hb : b^2+d+q=1) (hd : 0 < d) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hρ : ρ = (r-1)*q) (w e : ℝ) :
    Real.log ((b+w)^2 + (d+r*q)) - Real.log (soft b d q r (w+e) δ) ≤
      -2*b*e + 3/s^2 * (|w| + |e| + |ρ|) * |e| +
        tailWeight δ * (flag ((b+w)^2+(d+r*q)) s + e^2/s^2) := by
  have hbb : |b| ≤ 1 := abs_le_of_sq_le_sq (by linarith only [hb,hd,hq]) zero_le_one
  have h := tangent_loss hs hs' (by positivity : 0 ≤ d+r*q) hbb
    (by rw [hρ]; linarith only [hb] : b^2+(d+r*q) = 1+ρ)
    (by positivity : 0 < (b+w)^2+(d+r*q)) (by positivity : 0 < (b+w+e)^2+(d+r*q))
  have h' := soft_tail (x:=(b+w)^2+(d+r*q)) (e:=e) (y:=(b+w+e)^2+(d+r*q))
    hs hs' ht ht' (soft_floor hb hd.le hq hr ht ht' (w+e))
    (by rw [soft,← add_assoc b w e]; exact le_add_of_nonneg_right (by positivity))
    (by linarith only [hd,mul_nonneg hr hq,sq_nonneg (b+w+2*e)]) (by positivity)
  linarith only [h,h']

end Slicing.Exit
end
end

@[expose] public section

/-! # A single square factor for both the baseline and the rank-one addition -/
noncomputable section
namespace Slicing.Exit
open Finset StopLog Slicing.Frame Matrix
variable {n : ℕ} {r δ : ℝ}

theorem softFactor_gram (U : Factor n n) (y : Space n) (hr : 0 ≤ r) (hδ : 0 ≤ δ) :
    ∃ V : Factor n n, gram V = r • gram U + δ • (gram U + vecMulVec y y) := by
  have hy : (vecMulVec y y).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star y
  exact factor (((gram_psd U).smul hr).add (((gram_psd U).add hy).smul hδ))

theorem softFactor (U : Factor n n) (y : Space n) (hr : 0 ≤ r) (hδ : 0 ≤ δ) :
    ∃ V : Factor n n,
      (∀ i, power V i = r * power U i + δ * (power U i + (y i)^2)) ∧
      total V = r * total U + δ * (total U + RealMove.sqLen y) ∧
      ∀ u, variance V u = r * variance U u + δ * (variance U u + (lin u y)^2) := by
  obtain ⟨V,hV⟩ := softFactor_gram U y hr hδ
  have hd (i : Fin n) : power V i = r * power U i + δ * (power U i + (y i)^2) := by
    unfold power
    rw [← gram_diag,← gram_diag,hV]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,sq]
  refine ⟨V,hd,?_,fun u => ?_⟩
  · simp only [total,hd,sum_add_distrib,← mul_sum,RealMove.sqLen]
  · unfold variance
    rw [← gram_quad,← gram_quad,hV]
    change _ = r * quad (gram U) u + δ * (quad (gram U) u + (u ⬝ᵥ y)^2)
    rw [← outer_quad]
    simp only [quad,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]

end Slicing.Exit
end
end

@[expose] public section

noncomputable section
namespace Slicing.Exit
open Finset StopLog
variable {s b d q r w e ρ δ α : ℝ}

def errCoeff (s δ α : ℝ) := (3*(1+1/α)+tailWeight δ)/s^2

theorem errCoeff_nn (ht : 0 < δ) (ht' : δ ≤ 1) (ha : 0 < α) :
    0 ≤ errCoeff s δ α := by
  have := tailWeight_nn ht ht'
  unfold errCoeff
  positivity

theorem soft_young (hs : 0 < s) (hs' : s ≤ 1) (ht : 0 < δ) (ht' : δ ≤ 1)
    (ha : 0 < α) (hb : b^2+d+q=1) (hd : 0 < d) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hr' : r ≤ 4) (w e : ℝ) :
    Real.log ((b+w)^2 + (d+r*q)) - Real.log (soft b d q r (w+e) δ) ≤
      -2*b*e + (3*α/s^2)*(w^2+9*q) + errCoeff s δ α * e^2 +
        tailWeight δ * flag ((b+w)^2+(d+r*q)) s := by
  have hq' : q ≤ 1 := by linarith only [hb, hd, sq_nonneg b]
  have hh : |(r-1)*q| ≤ 3*q := by
    have hr'' : |r-1| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    rw [abs_mul,abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_right hr'' hq
  have hwe : (|w|+|e|+|(r-1)*q|)*|e| ≤ α*(w^2+9*q)+(1+1/α)*e^2 := by
    refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl hh) (abs_nonneg e)).trans ?_
    field_simp
    linarith only [sq_nonneg (α*|w|),sq_nonneg (3*α*q),sq_nonneg (α*|w|-|e|),sq_nonneg (3*α*q-|e|),
      congrArg (fun a : ℝ => α^2*a) (sq_abs w),sq_abs e,
      congrArg (fun a : ℝ => α*a) (sq_abs e),
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hq hq') (sq_nonneg α)]
  refine (soft_loss hs hs' ht ht' hb hd hq hr rfl w e).trans ?_
  unfold errCoeff
  rw [mul_assoc (3/s^2)]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hwe (show 0 ≤ 3/s^2 by positivity))) le_rfl).trans_eq ?_
  ring

set_option maxHeartbeats 900000 in
theorem soft_rescale {H : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (ht : 0 < δ) (ht' : δ ≤ 1)
    (ha : 0 < α) (hb : b^2+d+q=H) (hd : 0 < d) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hr' : r ≤ 4) (w y : ℝ) :
    Real.log ((b+w)^2 + (d+r*q)) - Real.log (soft b d q r y δ) ≤
      (-2*b/H)*(y-w) + (3*α/s^2)*(w^2/H+9*(q/H)) + errCoeff s δ α * ((y-w)^2/H) +
        tailWeight δ * flag (((b+w)^2+(d+r*q))/H) s := by
  have hH : 0 < H := by rw [← hb]; positivity
  let t := Real.sqrt H
  have hp : 0 < t := Real.sqrt_pos.mpr hH
  have he : t^2 = H := Real.sq_sqrt hH.le
  have hb' : (b/t)^2 + d/H + q/H = 1 := by
    rw [div_pow,he,← add_div,← add_div,hb,div_self hH.ne']
  have h := soft_young hs hs' ht ht' ha hb' (div_pos hd hH)
    (div_nonneg hq hH.le) hr hr' (w/t) ((y-w)/t)
  have hn (x : ℝ) : (b/t+x/t)^2+(d/H+r*(q/H)) = ((b+x)^2+(d+r*q))/H := by
    rw [← add_div,div_pow,he]
    ring
  have hy : soft (b/t) (d/H) (q/H) r (w/t+(y-w)/t) δ = soft b d q r y δ / H := by
    rw [← add_div,add_sub_cancel,soft,hn,div_pow,he,soft]
    ring
  have hpos : 0 < soft b d q r y δ := by unfold soft; positivity
  rw [hy,hn,Real.log_div (by positivity) hH.ne',Real.log_div hpos.ne' hH.ne',
    sub_sub_sub_cancel_right,div_pow,div_pow,he,
    show -2*(b/t)*((y-w)/t) = -2*b/H*(y-w) by rw [← he]; field_simp] at h
  exact h

end Slicing.Exit
end
end

@[expose] public section

/-! Displacement at a maximizing baseline covariance in §5.
Only exceptional rows are passed to the covariance comparison, so
the additive constant scales with their cardinality. -/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.Frame
variable {n k : ℕ}

private theorem rows_sum (E : Finset (Fin k)) (f : Fin k → ℝ) :
    (∑ j : Fin E.card, f (E.equivFin.symm j).val) = ∑ j ∈ E, f j := by
  rw [← E.sum_attach f]
  exact Equiv.sum_comp E.equivFin.symm (fun j : E => f j.val)

private theorem log_sum_square (g z : ℝ) {ε : ℝ} (he : 0 < ε) :
    Real.log ((g+z)^2 + ε^2) ≤ Real.log (g^2 + z^2 + ε^2) + 1 := by
  have h := Real.log_le_log (by positivity : 0 < (g+z)^2 + ε^2)
    (show (g+z)^2 + ε^2 ≤ (g^2 + z^2 + ε^2)*2 by
      linarith only [sq_nonneg (g-z), sq_nonneg ε])
  rw [Real.log_mul (by positivity) (by norm_num)] at h
  linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private def exceptionalTest (x : Allowance n k) : LogTest n x.exceptional.card where
  normal j := x.test.normal (x.exceptional.equivFin.symm j).val
  value j := x.test.value (x.exceptional.equivFin.symm j).val
  slope := x.test.slope
  ap := x.test.ap
  p := x.basePrice
  eps := x.test.eps
  eps_pos := x.test.eps_pos
  rad := 0
  cap := x.baseCap
  rad_nn := le_rfl
  cap_nn := x.cap_nn

private theorem split_baseline (x : Allowance n k) (U : Fin n → Fin n → ℝ) :
    x.baseline.payoff 0 U = full (exceptionalTest x) 0 U +
      (∑ j ∈ univ \ x.exceptional, Real.log ((x.test.value j)^2+x.test.eps^2)) -
      x.basePrice * (gram U).trace := by
  rw [full_eq]
  simp only [sqLen, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), sum_const_zero,
    mul_zero, sub_zero]
  apply congrArg (· - x.basePrice * (gram U).trace)
  unfold full eval
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
  rw [← sum_sdiff (subset_univ x.exceptional), add_comm]
  congr 1
  · refine Eq.trans ?_ (rows_sum x.exceptional (fun j =>
      Real.log ((x.test.value j)^2 + quad (gram U) (x.test.normal j) + x.test.eps^2))).symm
    refine sum_congr rfl fun j hj => ?_
    simp only [Allowance.baseline, hj, ite_true]
  · refine sum_congr rfl fun j hj => ?_
    simp [Allowance.baseline, (mem_sdiff.mp hj).2, quad]

theorem baseline_trial (x : Allowance n k) :
    ∃ (U : Fin n → Fin n → ℝ) (y : Fin n → ℝ),
      x.baseline.admissible 0 U ∧ x.baseline.best = x.baseline.payoff 0 U ∧
      (∀ i, (y i)^2 ≤ (∑ h, (U i h)^2) / 256) ∧
      x.baseline.best ≤
        (∑ j ∈ x.exceptional, Real.log ((x.test.value j)^2 +
          (∑ i, x.test.normal j i * y i)^2 + x.test.eps^2)) +
        (∑ j ∈ univ \ x.exceptional, Real.log ((x.test.value j)^2+x.test.eps^2)) -
        x.basePrice * (gram U).trace + 1345 * (x.exceptional.card:ℝ) := by
  obtain ⟨D,U,hU,he⟩ := x.baseline.attained
  have hd : D = 0 := funext fun i => abs_nonpos_iff.mp ((hU i).1 : |D i| ≤ 0)
  subst D
  obtain ⟨y,hy,ht⟩ := real_trial (exceptionalTest x) 0 U
  refine ⟨U,y,hU,he,fun i => by simpa using hy i,?_⟩
  have eq : logs (exceptionalTest x) y = ∑ j ∈ x.exceptional,
      Real.log ((x.test.value j + ∑ i, x.test.normal j i * y i)^2 + x.test.eps^2) :=
    rows_sum x.exceptional (fun j =>
      Real.log ((x.test.value j + ∑ i, x.test.normal j i * y i)^2 + x.test.eps^2))
  have hlog := sum_le_sum (s := x.exceptional) fun j _ =>
    log_sum_square (x.test.value j) (∑ i, x.test.normal j i * y i) x.test.eps_pos
  rw [← eq, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hlog
  rw [he, split_baseline]
  linarith only [ht,hlog]

end Slicing.RealMove
end
end

@[expose] public section

/-!
# Noninitial baseline shifts, section 5

For an ordinary row the two signs of the same shift cancel the
linear variation. The loss in the log is bounded by the relative squared
displacement. For an exceptional row we retain the full variance gain up
to an absolute constant. Both estimates use the same uniform scalar.
-/

noncomputable section
namespace Slicing
open MeasureTheory Real Finset

private theorem safe_shift_pair (g h : ℝ) {ε : ℝ} (he : 0 < ε)
    (hs : 4*h^2 ≤ g^2+ε^2) :
    2 * log (g^2+ε^2) - 4*h^2/(g^2+ε^2) ≤
      log ((g+h)^2+ε^2) + log ((g-h)^2+ε^2) := by
  let B := g^2+ε^2
  have hb : 0 < B := by unfold B; positivity
  let u := 2*h^2 / B
  have hu : u ≤ 1/2 := (div_le_iff₀ hb).mpr (by unfold B; linarith only [hs])
  have hn : 0 ≤ u := div_nonneg (by positivity) hb.le
  have hp : 0 < 1-u := by linarith
  have hl : -2*u ≤ log (1-u) := by
    have h := one_sub_inv_le_log_of_pos hp
    refine le_trans ?_ h
    have hh : (1-u)⁻¹ ≤ 1+2*u := by
      rw [← one_div, div_le_iff₀ hp]
      nlinarith only [hn, hu]
    linarith only [hh]
  have hprod : B^2*(1-u) ≤ ((g+h)^2+ε^2)*((g-h)^2+ε^2) := by
    have hmul : B^2*u = B*(2*h^2) := by unfold u; field_simp
    rw [mul_sub, hmul]
    unfold B
    linarith only [sq_nonneg (ε*h), sq_nonneg (h^2)]
  have hlog := log_le_log (mul_pos (sq_pos_of_pos hb) hp) hprod
  rw [log_mul (by positivity) hp.ne', log_pow, log_mul (by positivity) (by positivity)] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hfrac : 4*h^2 / B = 2*u := by unfold u; ring
  change 2 * log B - 4*h^2/B ≤ _
  rw [hfrac]
  linarith only [hl,hlog]

/-- The two uniform shifts of a regularized log have a loss quadratic in
the relative perturbation, even when the segment meets the root. -/
theorem ordinary_log_integral (g z : ℝ) {ε : ℝ} (he : 0 < ε) :
    2 * (log (g^2+ε^2) - 120 * (z^2/(g^2+ε^2))) ≤
      (∫ t in (0:ℝ)..1, log ((g+t*z)^2+ε^2)) +
      (∫ t in (0:ℝ)..1, log ((g+(-t)*z)^2+ε^2)) := by
  have hb : 0 < g^2+ε^2 := by positivity
  by_cases hs : 4*z^2 ≤ g^2+ε^2
  · have h₁ := regularized_log_integrable g z he
    have h₂ : IntervalIntegrable (fun t => log ((g+(-t)*z)^2+ε^2)) volume 0 1 := by
      simpa only [mul_neg, neg_mul] using regularized_log_integrable g (-z) he
    rw [← intervalIntegral.integral_add h₁ h₂]
    let A := 2 * (log (g^2+ε^2) - 120 * (z^2/(g^2+ε^2)))
    have h : (∫ _t in (0:ℝ)..1, A) ≤
        ∫ t in (0:ℝ)..1, log ((g+t*z)^2+ε^2) + log ((g+(-t)*z)^2+ε^2) := by
      refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (h₁.add h₂) ?_
      intro t ht
      have hz : (t*z)^2 ≤ z^2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [ht.1, ht.2])
      rw [neg_mul, ← sub_eq_add_neg]
      refine le_trans ?_ (safe_shift_pair g (t*z) he (by linarith only [hz,hs]))
      have hfrac := div_le_div_of_nonneg_right
        (show 4*(t*z)^2 ≤ 240*z^2 by linarith only [hz, sq_nonneg z]) hb.le
      rw [mul_div_assoc 240] at hfrac
      unfold A
      linarith only [hfrac]
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h
  · have hp := log_integral_lower g z he
    have hm := log_integral_lower g (-z) he
    simp only [neg_sq, mul_neg] at hm
    simp only [neg_mul]
    have hz : 1/4 ≤ z^2/(g^2+ε^2) := (le_div_iff₀ hb).mpr (by linarith only [hs])
    linarith only [hp, hm, hz, log_le_log hb
      (show g^2+ε^2 ≤ g^2+z^2+ε^2 by linarith only [sq_nonneg z])]

variable {k : ℕ}

/-- Symmetric uniform law shared by the two groups. -/
theorem mixed_log_integral (g z : Fin k → ℝ) (E : Finset (Fin k))
    {ε : ℝ} (he : 0 < ε) :
    2 * (
      (∑ j ∈ E, log ((g j)^2+(z j)^2+ε^2)) - 30 * (E.card : ℝ) +
      ((∑ j ∈ univ \ E, log ((g j)^2+ε^2)) -
        120 * ∑ j ∈ univ \ E, (z j)^2/((g j)^2+ε^2))) ≤
      (∫ t in (0:ℝ)..1, ∑ j, log ((g j+t*z j)^2+ε^2)) +
      (∫ t in (0:ℝ)..1, ∑ j, log ((g j+(-t)*z j)^2+ε^2)) := by
  let f (j : Fin k) (t : ℝ) := log ((g j+t*z j)^2+ε^2)
  have hc (j) : Continuous (f j) := Continuous.log (by fun_prop) (by intro; positivity)
  have hplus (j) := (hc j).intervalIntegrable (μ := volume) 0 1
  have hminus (j) : IntervalIntegrable (fun t => f j (-t)) volume 0 1 :=
    (show Continuous (fun t => f j (-t)) from (hc j).comp continuous_neg).intervalIntegrable _ _
  change _ ≤ (∫ t in (0:ℝ)..1, ∑ j, f j t) + (∫ t in (0:ℝ)..1, ∑ j, f j (-t))
  rw [intervalIntegral.integral_finsetSum (fun j _ => hplus j),
    intervalIntegral.integral_finsetSum (fun j _ => hminus j), ← sum_add_distrib,
    ← sum_sdiff (subset_univ E)]
  have hp (j : Fin k) :
      2 * (log ((g j)^2+(z j)^2+ε^2) - 30) ≤
      (∫ t in (0:ℝ)..1, f j t) + (∫ t in (0:ℝ)..1, f j (-t)) := by
    have h := log_integral_lower (g j) (-(z j)) he
    simp only [mul_neg, neg_sq] at h
    simp only [f, neg_mul]
    linarith only [h, log_integral_lower (g j) (z j) he]
  have hm := sum_le_sum (s := univ \ E) fun j _ => ordinary_log_integral (g j) (z j) he
  have hp' := sum_le_sum (s := E) fun j _ => hp j
  simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at hp' hm
  unfold f at *
  linarith only [hp',hm]


/-- A single signed displacement meets the ordinary and exceptional bounds
in aggregate, after subtraction of any prescribed linear functional. -/
theorem exists_mixed_log_shift (g z : Fin k → ℝ) (E : Finset (Fin k)) (c : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, |t| ≤ 1 ∧
      (∑ j ∈ E, log ((g j)^2+(z j)^2+ε^2)) - 30 * (E.card : ℝ) +
      ((∑ j ∈ univ \ E, log ((g j)^2+ε^2)) -
        120 * ∑ j ∈ univ \ E, (z j)^2/((g j)^2+ε^2)) ≤
      (∑ j, log ((g j+t*z j)^2+ε^2)) - c*t := by
  have hc : Continuous (fun t => ∑ j, log ((g j+t*z j)^2+ε^2)) :=
    continuous_finsetSum _ fun _ _ => Continuous.log (by fun_prop) (by intro; positivity)
  exact choose_symmetric_shift hc c (mixed_log_integral g z E he)

/-- Quadratic near the origin, linear past unit size. -/
def logChange (h : ℝ) := min (h^2) |h|

/-- A deterministic substitute for estimating the second moment of a log.
Since x − 1 − log x dominates (√x − 1)², it also controls the truncated
quadratic of the log. -/
theorem logChange_bound {x : ℝ} (hx : 0 < x) :
    logChange (log x) ≤ 16 * (x-1-log x) := by
  let d := x-1-log x
  let y := √x - 1
  have hy : y^2 ≤ d := by
    have hl := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
    rw [log_sqrt hx.le] at hl
    unfold y d
    linarith only [hl,sq_sqrt hx.le]
  have he : log x = y^2 + 2*y - d := by
    unfold y d
    linarith only [sq_sqrt hx.le]
  have hn := (sq_nonneg _).trans hy
  change logChange (log x) ≤ 16*d
  rcases le_total d 1 with hd | hd
  · apply (min_le_left _ _).trans
    have h₁ : (log x)^2 ≤ 2*(y^2-d)^2+8*y^2 := by
      rw [he]
      linarith only [sq_nonneg (y^2-d-2*y)]
    have h₂ : (y^2-d)^2 ≤ d^2 := by
      rw [← neg_sq, neg_sub]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hy) (sub_le_self _ (sq_nonneg _)) _
    linarith only [h₁, h₂, hy, hn, mul_le_of_le_one_right hn hd]
  · apply (min_le_right _ _).trans
    rw [abs_le]
    constructor
    · linarith only [he,hd,sq_nonneg (y+1)]
    · linarith only [he,hd,hy,sq_nonneg (y-1)]

/-- The lower-range penalty (8), when the input lies below its activation
threshold. This also covers smaller weights by monotonicity. -/
theorem capped_penalty_le {T q h : ℝ} (hT : 1 ≤ T) (hq : q ≤ -h/2) :
    min ((max q 0)^2) (4*T^2) / T ≤ logChange h := by
  have ht : 0 < T := zero_lt_one.trans_le hT
  have ha : 2 * max q 0 ≤ |h| := by
    rcases max_choice q 0 with he | he
    · rw [he]; linarith only [hq,neg_le_abs h]
    · rw [he,mul_zero]; exact abs_nonneg h
  apply le_min
  · apply (div_le_iff₀ ht).mpr
    refine (min_le_left _ _).trans (le_trans ?_ (le_mul_of_one_le_right (sq_nonneg h) hT))
    rw [← sq_abs h]
    exact pow_le_pow_left₀ (le_max_right _ _) (by linarith only [ha,abs_nonneg h]) _
  · apply (div_le_iff₀ ht).mpr
    have hu := mul_le_mul_of_nonneg_right ha ht.le
    rcases le_total (max q 0) (2*T) with hl | hl
    · apply (min_le_left _ _).trans
      linarith only [hu,mul_le_mul_of_nonneg_left hl (le_max_right q 0)]
    · apply (min_le_right _ _).trans
      linarith only [hu,mul_le_mul_of_nonneg_right hl ht.le]

/-- Relative log variation along the common one-dimensional experiment. -/
def shiftChange (g z ε t : ℝ) :=
  logChange (log ((g+t*z)^2+ε^2) - log (g^2+ε^2))

theorem continuous_shiftChange (g z : ℝ) {ε : ℝ} (he : 0 < ε) :
    Continuous (shiftChange g z ε) := by
  have hc : Continuous (fun t => log ((g+t*z)^2+ε^2) - log (g^2+ε^2)) :=
    (Continuous.log (by fun_prop) (by intro; positivity)).sub continuous_const
  exact (hc.pow 2).min hc.abs


/-- A quadratic bound for the capped log penalty, obtained by first bounding
the log average once for both signs and then using the scalar inequality
above for each sign. -/
theorem shiftChange_integral (g z : ℝ) {ε : ℝ} (he : 0 < ε) :
    (∫ t in (0:ℝ)..1, shiftChange g z ε t) +
      (∫ t in (0:ℝ)..1, shiftChange g z ε (-t)) ≤
    3872 * (z^2/(g^2+ε^2)) := by
  let B := g^2+ε^2
  let R (t : ℝ) := (g+t*z)^2+ε^2
  have hb : 0 < B := by unfold B; positivity
  have hr (t) : 0 < R t := by unfold R; positivity
  have hc := continuous_shiftChange g z he
  have hi : IntervalIntegrable (fun t => log (R t)) volume 0 1 :=
    regularized_log_integrable g z he
  have hj : IntervalIntegrable (fun t => log (R (-t))) volume 0 1 :=
    (Continuous.log (by unfold R; fun_prop) (fun _ => (hr _).ne')).intervalIntegrable _ _
  have hci := hc.intervalIntegrable (μ := volume) 0 1
  have hcj : IntervalIntegrable (fun t => shiftChange g z ε (-t)) volume 0 1 :=
    (hc.comp continuous_neg).intervalIntegrable _ _
  let A := 2 * (z^2/B) + 2 * log B
  have h (t : ℝ) : shiftChange g z ε t ≤ 16 * (R t/B-1-(log (R t)-log B)) := by
    have hh := logChange_bound (div_pos (hr t) hb)
    rw [log_div (hr t).ne' hb.ne'] at hh
    exact hh
  have hull : (∫ t in (0:ℝ)..1, shiftChange g z ε t + shiftChange g z ε (-t)) ≤
      ∫ t in (0:ℝ)..1, 16 * (A - (log (R t) + log (R (-t)))) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hci.add hcj)
      ((intervalIntegrable_const.sub (hi.add hj)).const_mul 16) ?_
    intro t ht
    have hu : R t/B + R (-t)/B ≤ 2 + 2*(z^2/B) := by
      rw [← add_div, ← mul_div_assoc, div_le_iff₀ hb, add_mul, div_mul_cancel₀ _ hb.ne']
      have hz : (t*z)^2 ≤ z^2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [ht.1, ht.2])
      unfold R B
      linarith only [hz]
    unfold A
    linarith only [hu,h t,h (-t)]
  rw [intervalIntegral.integral_add hci hcj, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hi.add hj),
    intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_add hi hj] at hull
  refine hull.trans ?_
  unfold A B R
  linarith only [ordinary_log_integral g z he]

/-- One common shift after paying for the relative log variations of all
ordinary rows. The coefficient C may account for the penalty in (8). -/
theorem exists_penalized_log_shift (g z : Fin k → ℝ) (E : Finset (Fin k)) (c : ℝ)
    {ε C : ℝ} (he : 0 < ε) (hC : 0 ≤ C) :
    ∃ t : ℝ, |t| ≤ 1 ∧
      (∑ j ∈ E, log ((g j)^2+(z j)^2+ε^2)) - 30 * (E.card : ℝ) +
      ((∑ j ∈ univ \ E, log ((g j)^2+ε^2)) -
        (120 + 1936*C) * ∑ j ∈ univ \ E, (z j)^2/((g j)^2+ε^2)) ≤
      (∑ j, log ((g j+t*z j)^2+ε^2)) -
        C * (∑ j ∈ univ \ E, shiftChange (g j) (z j) ε t) - c*t := by
  let F (t : ℝ) := ∑ j, log ((g j+t*z j)^2+ε^2)
  let P (t : ℝ) := ∑ j ∈ univ \ E, shiftChange (g j) (z j) ε t
  have hc : Continuous F :=
    continuous_finsetSum _ fun _ _ => Continuous.log (by fun_prop) (by intro; positivity)
  have hp : Continuous P :=
    continuous_finsetSum _ fun _ _ => continuous_shiftChange _ _ he
  have hsum : (∫ t in (0:ℝ)..1, P t) + (∫ t in (0:ℝ)..1, P (-t)) ≤
      3872 * ∑ j ∈ univ \ E, (z j)^2/((g j)^2+ε^2) := by
    unfold P
    rw [intervalIntegral.integral_finsetSum (fun j _ =>
      (continuous_shiftChange (g j) (z j) he).intervalIntegrable _ _),
      intervalIntegral.integral_finsetSum (fun j _ =>
        (show Continuous (fun t => shiftChange (g j) (z j) ε (-t)) from
          (continuous_shiftChange (g j) (z j) he).comp continuous_neg).intervalIntegrable _ _),
      ← sum_add_distrib, mul_sum]
    exact sum_le_sum fun j _ => shiftChange_integral (g j) (z j) he
  refine choose_symmetric_shift (hc.sub (hp.const_mul C)) c ?_
  have hcn : Continuous (fun t => F (-t)) := hc.comp continuous_neg
  have hpn : Continuous (fun t => P (-t)) := hp.comp continuous_neg
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      ((hp.const_mul C).intervalIntegrable _ _),
    intervalIntegral.integral_sub (hcn.intervalIntegrable _ _)
      ((hpn.const_mul C).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold F
  linarith only [mixed_log_integral g z E he, mul_le_mul_of_nonneg_left hsum hC]

end Slicing
end
end

@[expose] public section

/-! Noninitial real displacement in §5. Apply the same scalar t to the
bounded vector realizing the exceptional baseline, to the linear
functional, and to every ordinary log penalty. -/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.Frame
variable {n k : ℕ} {x : Allowance n k} {P : (Fin n → ℝ) → ℝ}
  {M C P₀ : ℝ}

def ordinaryFrame (x : Allowance n k) (M : ℝ) : Prop :=
  ∀ z : Fin n → ℝ, (∑ j ∈ univ \ x.exceptional,
    (∑ i, x.test.normal j i * z i)^2 / ((x.test.value j)^2 + x.test.eps^2)) ≤ M * sqLen z

def penaltyShift (x : Allowance n k) (P : (Fin n → ℝ) → ℝ) (P₀ C : ℝ) : Prop :=
  ∀ y : Fin n → ℝ, (∀ i, |y i| ≤ x.test.rad/2) → ∀ t : ℝ, |t| ≤ 1 →
    P (t • y) ≤ P₀ + C * ∑ j ∈ univ \ x.exceptional,
      shiftChange (x.test.value j) (∑ i, x.test.normal j i * y i) x.test.eps t

private theorem frame_scaled (h : ordinaryFrame x M)
    {U : Fin n → Fin n → ℝ} {y : Fin n → ℝ}
    (hy : ∀ i, (y i)^2 ≤ (∑ h, (U i h)^2) / 256) :
    (∑ j ∈ univ \ x.exceptional,
      (∑ i, x.test.normal j i * y i)^2 / ((x.test.value j)^2+x.test.eps^2)) ≤
      M * ((gram U).trace / 256) := by
  let r := fun i => (∑ h, (U i h)^2) / 256 - (y i)^2
  let z := fun i => Real.sqrt (r i)
  have he : (gram U).trace / 256 = sqLen y + sqLen z := by
    rw [gram_trace, sum_div, sqLen, sqLen, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show z i ^ 2 = r i from Real.sq_sqrt (sub_nonneg.mpr (hy i))]
    unfold r
    ring
  rw [he, mul_add]
  exact le_add_of_le_of_nonneg (h y) (le_trans (by positivity) (h z))

private theorem shift_logs (x : Allowance n k) (y : Fin n → ℝ) (t : ℝ) :
    logs x.test (t • y) = ∑ j, Real.log ((x.test.value j +
      t * (∑ i, x.test.normal j i * y i))^2 + x.test.eps^2) := by
  unfold logs
  simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm t]

theorem Optimum.delta_le_baseline (w : Optimum x P)
    (hframe : ordinaryFrame x M) (hshift : penaltyShift x P P₀ C)
    (hC : 0 ≤ C) (ha : 0 ≤ x.test.ap) (hcap : x.baseCap ≤ x.test.rad^2)
    (hp : (3/2 * x.test.ap + (120+1936*C)*M)/256 ≤ x.basePrice) :
    w.delta ≤ x.beta + P₀ + 1375 * (x.exceptional.card : ℝ) := by
  obtain ⟨U,y,hU,_,hy,base⟩ := baseline_trial x
  have half (i) : |y i| ≤ x.test.rad/2 := by
    apply abs_le_of_sq_le_sq _ (div_nonneg x.test.rad_nn (by norm_num))
    have hi : (∑ h, (U i h)^2) ≤ x.baseCap := (hU i).2
    linarith only [hy i, hi, hcap, sq_nonneg x.test.rad]
  obtain ⟨t,ht,hs⟩ := exists_penalized_log_shift x.test.value
    (fun j => ∑ i, x.test.normal j i * y i) x.exceptional (∑ i, x.test.slope i * y i)
    x.test.eps_pos hC
  have hsmall (i) : |(t • y) i| ≤ |y i| := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ht
  have hbox (i) : |(t • y) i| ≤ x.test.rad :=
    (hsmall i).trans ((half i).trans (half_le_self x.test.rad_nn))
  have hlen : sqLen (t • y) ≤ (gram U).trace / 256 := by
    rw [sqLen, gram_trace, sum_div]
    refine sum_le_sum fun i _ => le_trans ?_ (hy i)
    exact sq_le_sq.mpr (hsmall i)
  have hslope : (∑ i, x.test.slope i * (t • y) i) = (∑ i, x.test.slope i * y i) * t := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  have har := mul_le_mul_of_nonneg_left (frame_scaled hframe hy)
    (show 0 ≤ 120+1936*C by positivity)
  have hpay := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ (gram U).trace by rw [gram_trace]; positivity)
  have htrial := w.delta_le_trial _ hbox
  rw [objective_eq, shift_logs, hslope] at htrial
  linarith only [htrial, hpay, har, mul_le_mul_of_nonneg_left hlen ha, hshift y half t ht, hs, base]

theorem Optimum.delta_le_joint (w : Optimum x P)
    (hframe : ordinaryFrame x M) (hshift : penaltyShift x P P₀ C)
    (hC : 0 ≤ C) (ha : 0 ≤ x.test.ap) (hcap : x.baseCap ≤ x.test.rad^2)
    (hp : (3/2 * x.test.ap + (120+1936*C)*M)/256 ≤ x.basePrice)
    (hu : 1375 ≤ x.unit) (hP : P₀ ≤ x.extra) :
    w.delta ≤ x.joint := by
  unfold Allowance.joint
  linarith only [w.delta_le_baseline hframe hshift hC ha hcap hp, hP,
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) x.exceptional.card)]

end Slicing.RealMove
end
end

@[expose] public section

/-! # The first signed face and its test -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

structure FirstSigned (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (c : Constants) (l : ℕ) where
  q : FirstPrepared a b c l
  v : Vertex n
  scale : SigningScale c l
  nonzero : ∀ j i, a j i ≠ 0
  marks : BudgetRun.MarkCases (c.markFactor+1) (T n) (slack n k) (1/100) q.f.o.budget
    q.f.E 0 q.f.V 0 k q.f.o.deferred.card q.markBound 0
  signed : ((q.deferred v).card:ℝ) + (q.failed v).card ≤
    signedRate c.δ scale.w l * q.markBound
  rel : q.ρ ≤ 1/4
  cap : 1/(L n)^12 ≤ c.cR

theorem first_signed (b : Fin k → ℝ) (ha : ∀ j i, a j i ≠ 0)
    (h : Large c n k) (s : SigningScale c l)
    (hs : c.initialFactor < slack n k) (hl' : (l:ℝ) ≤ T n) (hc : 1/c.cR ≤ T n)
    (hu : 82944*(c.cu/Real.sqrt c.J)^2 ≤ T n) (hs' : c.firstTotal < slack n k)
    (ht : 1296 ≤ T n) (he : 4*c.ce*(2+2*c.M) ≤ T n) :
    Nonempty (FirstSigned a b c l) := by
  obtain ⟨q⟩ := first_prepared b ha h hs s.lpos hl' hc hu hs'
  obtain ⟨v,hv⟩ := q.sign s
  have hp : 1/T n^4 ≤ c.cR := by
    rw [div_le_iff₀ (pow_pos h.tp _)]
    exact (div_le_iff₀' c.cR_pos).mp (hc.trans (le_self_pow₀ h.T_ge (by decide)))
  refine ⟨⟨q,v,s,ha,q.charged_marks hs' hp hu,hv,q.ρ_quarter ht he,?_⟩⟩
  rw [div_le_iff₀ (pow_pos h.lp _)]
  exact (div_le_iff₀' c.cR_pos).mp ((hc.trans h.T_le).trans
    (le_self_pow₀ h.hl (by decide)))

namespace FirstSigned
variable (s : FirstSigned a b c l)

theorem eq61 :
    ((s.q.deferredOut s.v).card:ℝ) ≤ signedRate c.δ s.scale.w l*s.q.markBound ∧
    ((s.q.exceptions s.v).card:ℝ) ≤ 2*s.q.markBound := by
  have hcard (X Y : Finset (Fin k)) : ((X ∪ Y).card:ℝ) ≤ (X.card:ℝ) + Y.card :=
    by exact_mod_cast card_union_le X Y
  refine ⟨(hcard _ _).trans ((add_le_add (Nat.cast_le.mpr card_image_le) le_rfl).trans s.signed),
    (hcard _ _).trans ?_⟩
  have h₁ := s.signed.trans (mul_le_mul_of_nonneg_right s.scale.rate s.q.mark_nn)
  have h₂ : (s.q.g.X.card:ℝ) ≤ s.q.markBound :=
    le_add_of_nonneg_right (mul_nonneg s.q.f.o.large.rate_pos.le (Nat.cast_nonneg _))
  linarith only [h₁,h₂,s.q.mark_nn,Nat.cast_nonneg (α:=ℝ) (s.q.deferred s.v).card]

def d : Allowance n k where
  test := {
    normal := fun j => onFace (a j) s.q.fixed
    value := fun j => score (a j) (b j) (s.q.newPoint s.v) / massFree (a j) s.q.fixed
    slope := fun i => if i ∈ s.q.fixed then 0 else 2*(lam n k/100)*s.q.f.w.D i
    ap := 2*lam n k / 104
    p := 2*lam n k
    eps := s.q.f.o.data.test.eps
    eps_pos := s.q.f.o.data.test.eps_pos
    rad := (1.04:ℝ)/18
    cap := c.cR/4
    rad_nn := by norm_num
    cap_nn := div_nonneg c.cR_pos.le (by norm_num) }
  exceptional := s.q.exceptions s.v
  baseCap := (1/(L n)^12)/4
  basePrice := 2*lam n k*(L n)^6
  cap_nn := by positivity
  cap_le := div_le_div_of_nonneg_right s.cap (by norm_num)
  price_ge := le_mul_of_one_le_right (mul_nonneg (by norm_num) s.q.f.o.large.price_pos.le)
    (one_le_pow₀ s.q.f.o.large.hl)
  unit := c.Cf*T n
  unit_ge := one_le_mul_of_one_le_of_one_le (by linarith only [c.Cf_ge]) s.q.f.o.large.T_ge
  extra := c.Ch*T n*(s.q.deferredOut s.v).card
  extra_nn := mul_nonneg (mul_nonneg c.Ch_pos.le s.q.f.o.large.tp.le) (Nat.cast_nonneg _)

theorem cap_bound : s.d.test.rad^2+s.d.test.cap ≤ L n^14*s.d.baseCap := by
  have hl := s.q.f.o.large.lp
  change ((1.04:ℝ)/18)^2+c.cR/4 ≤ L n^14*(1/L n^12/4)
  rw [show L n^14*(1/L n^12/4) = L n^2/4 by field_simp]
  linarith only [c.cR_le,one_le_pow₀ s.q.f.o.large.hl (n:=2)]

end FirstSigned
end Slicing.Manuscript
end
end

@[expose] public section

/-! # Incoming test at the first optimizer

Use the initialization comparison at the chosen optimizer. For a real
increment D test the covariance S + cR D Dᵀ. The linear term in the
bound is the cross term of the real quadratic penalty. -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove Slicing.Frame
variable {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

namespace FirstInput
variable (f : FirstInput a b c)

theorem initial_delta : f.w.delta ≤ 1344*(k:ℝ) := by
  have hp := f.o.large.price_pos
  exact f.w.initial_delta rfl
    (show 0 ≤ lam n k / 100 by positivity)
    (show lam n k / 100 ≤ lam n k by linarith)
    (c.cR_le.trans (by norm_num [Opening.data]))
    (radial_half (by norm_num [Opening.data]) (by norm_num))

theorem translated_box (D : Fin n → ℝ) (hd : ∀ i, |D i| ≤ 1/16)
    (hz : ∀ i ∈ f.w.large, D i = 0) (i : Fin n) :
    |(f.w.D + D) i| ≤ f.o.data.test.rad := by
  rw [Pi.add_apply]
  by_cases hi : i ∈ f.w.large
  · rw [hz i hi,add_zero]
    exact f.w.feasible i
  have hs : |f.w.D i| ≤ f.o.data.test.rad/8 :=
    le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ i,h⟩)
  have hr : f.o.data.test.rad = 1/9 := rfl
  exact (abs_add_le _ _).trans ((add_le_add hs (hd i)).trans (by rw [hr]; norm_num))

private theorem translated_price (x y : Fin n → ℝ) (p : ℝ) :
    p * sqLen (x+y) = p * sqLen x + (∑ i, 2*p*x i*y i) + p * sqLen y := by
  simp only [sqLen,mul_sum,← sum_add_distrib,Pi.add_apply]
  exact sum_congr rfl fun i _ => by ring

/-- The estimate for an arbitrary feasible covariance, before adding
the rank-one direction. -/
theorem covariance_gain (D : Fin n → ℝ) (A : Cov n)
    (hA : feasible (fun _ => c.cR) A)
    (hd : ∀ i, |D i| ≤ 1/16) (hz : ∀ i ∈ f.w.large, D i = 0) :
    (∑ j, (Real.log ((eval f.o.data.test f.w.D j + response f.o.data.test D j)^2 +
      quad A (f.o.data.test.normal j) + f.o.data.test.eps^2) -
      Real.log (regular f.o.data.test f.w.D j))) ≤
      1344*k + (∑ i, 2*(lam n k/100)*f.w.D i * D i) +
      (lam n k/100)*sqLen D + lam n k*A.trace := by
  obtain ⟨U,hU⟩ := factor hA.1
  have hadd : f.o.data.test.admissible (f.w.D + D) U := fun i =>
    ⟨f.translated_box D hd hz i, by rw [← gram_diag,hU]; exact hA.2 i⟩
  have h := f.o.data.test.le_best hadd
  have hδ := f.initial_delta
  have hs : f.o.data.test.slope = 0 := rfl
  have hap : f.o.data.test.ap = lam n k/100 := rfl
  have hp : f.o.data.test.p = lam n k := rfl
  rw [full_eq,hs,hU,hap,hp,translated_price] at h
  rw [Optimum.delta,objective_eq,hs,hap] at hδ
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,sub_zero] at h hδ
  have he j : eval f.o.data.test (f.w.D + D) j =
      eval f.o.data.test f.w.D j + response f.o.data.test D j := by
    simpa only [one_smul,one_mul] using shift_eval f.o.data.test f.w.D D 1 j
  rw [sum_sub_distrib]
  simp_rw [← he,← hU]
  change full f.o.data.test (f.w.D + D) U - logs f.o.data.test f.w.D ≤ _
  rw [hU]
  have hn := radial_nonneg (r := f.o.data.test.rad) (t := 2)
    f.o.budget_pos.le (by norm_num : (0:ℝ) ≤ 16) f.w.D
  have he₀ := mul_nonneg f.o.large.price_pos.le (sqLen_nonneg f.w.D)
  linarith only [h,hδ,hn,he₀]

/-- The rank-one enlargement fits within the original covariance cap. -/
theorem incoming_gain (D : Fin n → ℝ) (S : Cov n)
    (hS : S.PosSemidef) (hv : ∀ i, S i i ≤ c.cR/4)
    (hd : ∀ i, |D i| ≤ 1/16) (hz : ∀ i ∈ f.w.large, D i = 0) :
    (∑ j, (Real.log ((eval f.o.data.test f.w.D j + response f.o.data.test D j)^2 +
      quad S (f.o.data.test.normal j) + c.cR * (response f.o.data.test D j)^2 +
      f.o.data.test.eps^2) - Real.log (regular f.o.data.test f.w.D j))) ≤
      1344*k + (∑ i, 2*(lam n k/100)*f.w.D i * D i) +
      (lam n k/100 + c.cR*lam n k)*sqLen D + lam n k*S.trace := by
  have hc (i) : S i i + c.cR*(D i)^2 ≤ c.cR := by
    have hy := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    rw [sq_abs] at hy
    linarith only [hv i,mul_le_mul_of_nonneg_left hy c.cR_pos.le,c.cR_pos]
  have h := f.covariance_gain D _ (feasible_add_outer hS c.cR_pos.le hc) hd hz
  have hq (j) :
      quad (S + c.cR • Matrix.vecMulVec D D) (f.o.data.test.normal j) =
      quad S (f.o.data.test.normal j) + c.cR * (response f.o.data.test D j)^2 := by
    change _ = _ + c.cR * (f.o.data.test.normal j ⬝ᵥ D)^2
    rw [← outer_quad]
    simp only [quad,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  have hlen : D ⬝ᵥ D = sqLen D := by simp only [dotProduct,sqLen,sq]
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_vecMulVec,smul_eq_mul,hlen] at h
  simp_rw [hq,← add_assoc] at h
  exact h.trans_eq (by ring)

end FirstInput
end Slicing.Manuscript
end
end

@[expose] public section

/-! # Restart with the tangent functional
For the ordinary rows use the tangent to log at each regularized squared
score. Its first-order displacement term is exactly linear in the common
test displacement. Its two quadratic terms are bounded by the same frame
constant, the second by applying the frame bound to each column of U. -/
noncomputable section
namespace Slicing.RealMove
open Slicing.Frame Finset
variable {n k : ℕ} {x : Allowance n k} {M L : ℝ}

def tangent (x : Allowance n k) (i : Fin n) : ℝ :=
  ∑ j ∈ univ \ x.exceptional, 2 * x.test.value j / ((x.test.value j)^2 + x.test.eps^2) *
    x.test.normal j i

theorem tangent_apply (x : Allowance n k) (Y : Fin n → ℝ) :
    (∑ i, tangent x i * Y i) = ∑ j ∈ univ \ x.exceptional,
      2 * x.test.value j / ((x.test.value j)^2 + x.test.eps^2) * (x.test.normal j ⬝ᵥ Y) := by
  simp only [tangent, sum_mul, dotProduct, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem log_tangent {e v : ℝ} (he : 0 < e) (hv : 0 ≤ v) (g z : ℝ) :
    Real.log ((g+z)^2+v+e^2) ≤ Real.log (g^2+e^2) +
      2*g/(g^2+e^2) * z + z^2/(g^2+e^2) + v/(g^2+e^2) := by
  have hb : 0 < g^2 + e^2 := by positivity
  have h := Real.log_le_sub_one_of_pos (by positivity :
    0 < ((g+z)^2 + v + e^2) / (g^2 + e^2))
  rw [Real.log_div (by positivity) hb.ne'] at h
  have heq : ((g+z)^2 + v + e^2) / (g^2 + e^2) - 1 =
      2*g/(g^2+e^2) * z + z^2/(g^2+e^2) + v/(g^2+e^2) := by
    field_simp
    ring
  linarith only [h,heq]

theorem ordinaryFrame.gram_bound (hf : ordinaryFrame x M) (U : Fin n → Fin n → ℝ) :
    (∑ j ∈ univ \ x.exceptional,
      quad (gram U) (x.test.normal j) / ((x.test.value j)^2 + x.test.eps^2)) ≤
      M * (gram U).trace := by
  simp only [gram_quad, sum_div, gram_trace]
  rw [sum_comm, sum_comm (f := fun i h => (U i h)^2), mul_sum]
  exact sum_le_sum fun h _ => hf (fun i => U i h)

theorem ordinaryFrame.full_bound (hf : ordinaryFrame x M) (Y : Fin n → ℝ)
    (U : Fin n → Fin n → ℝ) :
    full x.test Y U ≤ x.ordinaryAtZero + x.exceptionalSum Y (gram U) +
      (∑ i, tangent x i * Y i) + M * (sqLen Y + (gram U).trace) := by
  have h := sum_le_sum (s := univ \ x.exceptional) fun j _ =>
    log_tangent x.test.eps_pos (quad_nn (gram_psd U) (x.test.normal j))
      (x.test.value j) (x.test.normal j ⬝ᵥ Y)
  simp only [sum_add_distrib] at h
  rw [full, ← sum_sdiff (subset_univ x.exceptional), tangent_apply]
  have hy := hf Y
  have hu := hf.gram_bound U
  simp only [eval, Allowance.ordinaryAtZero, Allowance.exceptionalSum, dotProduct] at h hu ⊢
  linarith only [h, hy, hu]

/-- Restart bound using the ordinary frame and the exceptional baseline
at the manuscript scale L^14. The tangent is independent of Y and U. -/
theorem restart (hf : ordinaryFrame x M) (hs : x.test.slope = tangent x)
    (hl : 2 ≤ L) (hcap : x.test.rad^2 + x.test.cap ≤ L^14 * x.baseCap)
    (hprice : x.basePrice ≤ x.test.p * L^6)
    (hap : M + x.test.p / L^8 ≤ x.test.ap) (hp : x.test.ap ≤ x.test.p) :
    x.beta ≤ 15 * Real.log L * (x.exceptional.card : ℝ) := by
  apply x.least
  intro Y U had
  have he := Allowance.exceptional_upper_21 hl had hcap hprice
  have hd := mul_le_mul_of_nonneg_right hap (sqLen_nonneg Y)
  have hu := mul_le_mul_of_nonneg_right (hap.trans hp) (gram_psd U).trace_nonneg
  rw [full_eq, hs]
  linarith only [hf.full_bound Y U, he, hd, hu]

end Slicing.RealMove
end
end

@[expose] public section

/-! # Upper bound for the first allowance

The ordinary logarithmic increments may include a uniform additive term K.
Reserving p/L⁸ from each quadratic coefficient pays for both terms in (21). -/
noncomputable section
namespace Slicing.Manuscript
open Finset Slicing.Frame Slicing.RealMove

theorem first_beta {n k : ℕ} (x : Allowance n k) {L K : ℝ}
    (hl : 2 ≤ L) (hcap : x.test.rad^2 + x.test.cap ≤ L^14 * x.baseCap)
    (hprice : x.basePrice ≤ x.test.p * L^6)
    (hord : ∀ D U, x.test.admissible D U →
      (∑ j ∈ univ \ x.exceptional,
        (Real.log ((x.test.value j + response x.test D j)^2 +
          quad (gram U) (x.test.normal j) + x.test.eps^2) -
         Real.log ((x.test.value j)^2 + x.test.eps^2))) ≤
        K + (∑ i, x.test.slope i * D i) +
        (x.test.ap - x.test.p / L^8) * sqLen D +
        (x.test.p - x.test.p / L^8) * (gram U).trace) :
    x.beta ≤ K + 15 * Real.log L * (x.exceptional.card : ℝ) := by
  apply x.least
  intro D U had
  have he := Allowance.exceptional_upper_21 hl had hcap hprice
  have ho := hord D U had
  rw [sum_sub_distrib] at ho
  rw [full_eq, full, ← sum_sdiff (subset_univ x.exceptional)]
  simp only [eval, response, Allowance.ordinaryAtZero, Allowance.exceptionalSum, dotProduct] at he ho ⊢
  linarith only [he, ho]

end Slicing.Manuscript
end
end

@[expose] public section

/-! # The outgoing logarithmic inequality on the first signed face
In this step alone we can afford a constant per input row. The linear
term comes from expansion of the quadratic at the real maximizer. -/
noncomputable section
namespace Slicing.Manuscript.FirstSigned
open Finset RealMove Slicing.Frame
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable (s : FirstSigned a b c l)

def incoming (D : Fin n → ℝ) (U : Fin n → Fin n → ℝ) (j : Fin k) :=
  let x := s.q.f.o.data.test
  let α := response x (s.q.maskD D) j
  Real.log ((s.q.before j + α)^2 + quad (gram (s.q.maskU U)) (x.normal j) +
    c.cR*α^2 + x.eps^2) - Real.log (regular x s.q.f.w.D j)

theorem price_terms :
    lam n k/100 + c.cR*lam n k ≤ s.d.test.ap - s.d.test.p/L n^8 ∧
    lam n k ≤ s.d.test.p - s.d.test.p/L n^8 := by
  have h := s.q.f.o.large
  have hp := h.price_pos
  have hl := h.lp
  have hl' : 100 ≤ L n := h.ht.trans h.T_le
  have hq : 2*lam n k/L n^8 ≤ lam n k/1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have ht : 2000 ≤ L n^8 := (by norm_num : (2000:ℝ) ≤ 100^8).trans
      (pow_le_pow_left₀ (by norm_num) hl' _)
    linarith only [mul_le_mul_of_nonneg_right ht hp.le]
  simp only [d]
  constructor <;> linarith only [hq,hp,mul_le_mul_of_nonneg_right c.cR_le hp.le]

theorem compare_sum (D : Fin n → ℝ) (U : Fin n → Fin n → ℝ) :
    (∑ j ∈ univ \ s.d.exceptional,
      (Real.log ((s.d.test.value j + response s.d.test D j)^2 +
        quad (gram U) (s.d.test.normal j) + s.d.test.eps^2) -
       Real.log ((s.d.test.value j)^2 + s.d.test.eps^2))) ≤
      ∑ j, (s.incoming D U j + Real.log (100/c.cR)) := by
  let F (j) := s.incoming D U j + Real.log (100/c.cR)
  have hq j := quad_nn (gram_psd (s.q.maskU U)) (s.q.f.o.data.test.normal j)
  have hc : c.cR ≤ 1 := c.cR_le.trans (by norm_num)
  have he := s.q.f.o.data.test.eps_pos
  have hnn (j) : 0 ≤ F j :=
    firstLog_exceptional c.cR_pos hc (hq j) he
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=F) (subset_univ (univ \ s.d.exceptional))
    (fun j _ _ => hnn j))
  refine sum_le_sum fun j hj => ?_
  have hj' : j ∉ s.q.exceptions s.v := (mem_sdiff.mp hj).2
  have hs := s.q.surviving hj' s.rel
  have hu := s.q.g.eps (j:=j) (fun h => hj' (mem_union_left _ h))
  exact (s.q.mask_log s.nonzero s.v D U j).trans_le
    (firstLog_ordinary c.cR_pos hc (hq j) he
      (mul_pos he (s.q.faceRatio_pos s.nonzero j)) hu hs.1 hs.2)

theorem allowance :
    s.d.beta ≤ (1344+Real.log (100/c.cR))*k + 15*T n*s.d.exceptional.card := by
  have h := s.q.f.o.large
  have hp := h.price_pos
  have hc := c.cR_pos
  refine first_beta s.d (L:=L n) (by linarith only [h.ht,h.T_le]) s.cap_bound le_rfl ?_
  intro D U had
  have hv (i) : gram (s.q.maskU U) i i ≤ c.cR/4 := by
    rw [gram_diag]
    exact (s.q.maskU_row U i).trans (had i).2
  have hd (i) : |s.q.maskD D i| ≤ 1/16 :=
    ((s.q.maskD_abs D i).trans (had i).1).trans (by norm_num [d])
  have hf := s.q.f.incoming_gain _ _ (gram_psd _) hv hd (s.q.maskD_large D)
  have h₁ := mul_le_mul s.price_terms.1 (s.q.maskD_sqLen D)
    (sqLen_nonneg _) (by linarith only [s.price_terms.1,hp,mul_pos hc hp])
  have h₂ := mul_le_mul s.price_terms.2 (s.q.maskU_trace U)
    (gram_psd _).trace_nonneg (hp.le.trans s.price_terms.2)
  have h₃ : (∑ i, 2*(lam n k/100)*s.q.f.w.D i * s.q.maskD D i) =
      ∑ i, s.d.test.slope i * D i := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s.q.fixed <;> simp [FirstPrepared.maskD,d,hi]
  rw [h₃] at hf
  refine (s.compare_sum D U).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hh : (∑ j, s.incoming D U j) ≤ _ := hf
  linarith only [hh,h₁,h₂]

end Slicing.Manuscript.FirstSigned
end
end

@[expose] public section

/-! # Closing the first output with the actual joint budget (5)
All constants are independent of n. The first input convention allows
an absolute term per row in the logarithmic comparison. -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

def Constants.firstMarks (c : Constants) := 558^3 + c.markFactor*403 + 1

def Constants.firstLimit (c : Constants) :=
  8*(30+2*c.Cf+c.Ch)*c.firstMarks

def Constants.startSize (c : Constants) :=
  8*(1344+Real.log (100/c.cR))

namespace FirstSigned
variable (s : FirstSigned a b c l)

theorem energy : s.q.f.E ≤ 200*s.q.f.o.budget := by
  have h := s.q.f.energy
  change lam n k/100 * sqLen s.q.f.w.D ≤ _ at h
  unfold FirstInput.E
  linarith only [h]

theorem mark_decay (hs : c.firstTotal < slack n k) (hc : 1/c.cR ≤ T n)
    (hu : 82944*(c.cu/Real.sqrt c.J)^2 ≤ T n) :
    s.q.markBound ≤ c.firstMarks*(s.q.f.o.budget / T n^3) := by
  have h := s.q.f.o.large
  have ht := h.tp
  have hb := s.q.f.o.budget_pos
  have hp : 1/T n^4 ≤ c.cR := by
    rw [div_le_iff₀ (pow_pos ht _)]
    exact (div_le_iff₀' c.cR_pos).mp (hc.trans (le_self_pow₀ h.T_ge (by decide)))
  have hg : (s.q.g.X.card:ℝ) ≤ _ :=
    s.q.f.marks_count (s.q.g.count _ (endpoint_mem _)) hp hu
  have hv : s.q.f.V ≤ 201*s.q.f.o.budget := by
    unfold FirstInput.V
    linarith only [s.energy]
  have hm : T n^4 ≤ s.q.f.mStar := le_mul_of_one_le_left (by positivity) c.M_ge
  have hT : T n^3 ≤ T n^4 := pow_le_pow_right₀ h.T_ge (by decide)
  have hh : T n*s.q.f.V/s.q.f.mStar ≤ 201*(s.q.f.o.budget/T n^3) := by
    calc
      _ ≤ (T n*(201*s.q.f.o.budget))/T n^4 := by
        have := s.q.f.V_pos
        gcongr
      _ = _ := by field_simp
  have h₁ : s.q.f.V/s.q.f.mStar ≤ T n*s.q.f.V/s.q.f.mStar :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left s.q.f.V_pos.le h.T_ge)
      (zero_le_one.trans s.q.f.m_ge)
  have h₂ := div_le_div_of_nonneg_left hb.le (pow_pos ht 3) hT
  have h₃ : (s.q.f.o.deferred.card:ℝ) ≤ 558^3*(s.q.f.o.budget / T n^3) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [s.q.f.o.count,s.q.f.o.budget_ge,Nat.cast_nonneg (α:=ℝ) k]
  have h₄ : s.q.f.V/s.q.f.mStar + s.q.f.o.budget/T n^4 + T n*s.q.f.V/s.q.f.mStar ≤
      403*(s.q.f.o.budget/T n^3) := by linarith only [h₁,h₂,hh]
  have hnn : 0 ≤ c.markFactor := by have := c.cR_pos; unfold Constants.markFactor; positivity
  unfold FirstPrepared.markBound Constants.firstMarks
  linarith only [hg,h₃,h₂,s.q.supplemental hs,mul_le_mul_of_nonneg_left h₄ hnn]

theorem joint_bound :
    s.d.joint ≤ (1344+Real.log (100/c.cR))*k +
      (30+2*c.Cf+c.Ch)*T n*s.q.markBound := by
  have ht := s.q.f.o.large.tp
  have hf : 0 < c.Cf := by linarith only [c.Cf_ge]
  have hh := c.Ch_pos
  have hd := s.eq61.1.trans (mul_le_mul_of_nonneg_right s.scale.rate s.q.mark_nn)
  have hd' : ((s.q.deferredOut s.v).card:ℝ) ≤ s.q.markBound := by
    linarith only [hd,s.q.mark_nn]
  have he : (s.d.exceptional.card:ℝ) ≤ 2*s.q.markBound := s.eq61.2
  change s.d.beta+c.Cf*T n*s.d.exceptional.card + c.Ch*T n*(s.q.deferredOut s.v).card ≤ _
  linarith only [s.allowance,mul_le_mul_of_nonneg_left hd' (mul_pos hh ht).le,
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (15+c.Cf)*T n)]

theorem eq5 (hsize : c.startSize ≤ c.C₀) (hs : c.firstTotal < slack n k)
    (hc : 1/c.cR ≤ T n) (hu : 82944*(c.cu/Real.sqrt c.J)^2 ≤ T n)
    (hT : c.firstLimit ≤ T n) :
    s.d.joint ≤ s.q.f.o.budget/4 := by
  have h := s.q.f.o.large
  have ht := h.tp
  have hb := s.q.f.o.budget_pos
  have hf : 0 < c.Cf := by linarith only [c.Cf_ge]
  have hh := c.Ch_pos
  have h₁ : (1344+Real.log (100/c.cR))*k ≤ s.q.f.o.budget/8 := by
    unfold Constants.startSize at hsize
    unfold Opening.budget
    linarith only [mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α:=ℝ) k)]
  have h₂ := mul_le_mul_of_nonneg_left (s.mark_decay hs hc hu)
    (by positivity : 0 ≤ (30+2*c.Cf+c.Ch)*T n)
  refine s.joint_bound.trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ := hT.trans (le_self_pow₀ h.T_ge (by decide : (2:ℕ) ≠ 0))
  unfold Constants.firstLimit at h₃
  field_simp
  linarith only [h₃]

end FirstSigned
end Slicing.Manuscript
end
end

@[expose] public section

/-! # The first restriction with its common functional and joint budget -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove Filter
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

structure Ready (c : Constants) (l n k : ℕ) : Prop where
  large : Large c n k
  hs : c.initialFactor < slack n k
  hl : (l:ℝ) ≤ T n
  hc : 1/c.cR ≤ T n
  hu : 82944*(c.cu/Real.sqrt c.J)^2 ≤ T n
  hs' : c.firstTotal < slack n k
  ht : 1296 ≤ T n
  he : 4*c.ce*(2+2*c.M) ≤ T n
  hT : c.firstLimit ≤ T n

theorem eventually_ready {d k : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hk : ∀ i, 0 < k i) (hD : Tendsto (fun i => deficit (d i) (k i)) atTop atTop)
    (c : Constants) (l : ℕ) : ∀ᶠ i in atTop, Ready c l (d i) (k i) := by
  have t := tendsto_T.comp hd
  have s := slack_grows hd hD
  filter_upwards [hd.eventually (eventually_gt_atTop 0),
    (tendsto_L.comp hd).eventually (eventually_ge_atTop 1),
    (tendsto_L.comp hd).eventually (eventually_ge_atTop (1/c.δ)),
    s.eventually (eventually_ge_atTop 1),s.eventually (eventually_gt_atTop c.initialFactor),
    s.eventually (eventually_gt_atTop c.firstTotal),t.eventually (eventually_ge_atTop 1296),
    t.eventually (eventually_ge_atTop (l:ℝ)), t.eventually (eventually_ge_atTop (1/c.cR)),
    t.eventually (eventually_ge_atTop (82944*(c.cu/Real.sqrt c.J)^2)),
    t.eventually (eventually_ge_atTop (4*c.ce*(2+2*c.M))),
    t.eventually (eventually_ge_atTop c.firstLimit)]
    with i hn hL hδ hsl hs hs' ht hl hc hu he hT
  exact ⟨⟨hn,hk i,hL,le_trans (by norm_num : (100:ℝ) ≤ 1296) ht,
    hsl,(div_le_iff₀' c.δ_pos).mp hδ⟩,hs,hl,hc,hu,hs',ht,he,hT⟩

structure FirstStep (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (c : Constants) (l : ℕ)
    extends FirstSigned a b c l where
  joint : toFirstSigned.d.joint ≤ q.f.o.budget/4

theorem first_step (b : Fin k → ℝ) (ha : ∀ j i, a j i ≠ 0)
    (h : Ready c l n k) (s : SigningScale c l) (hc : c.startSize ≤ c.C₀) :
    Nonempty (FirstStep a b c l) := by
  obtain ⟨u⟩ := first_signed b ha h.large s h.hs h.hl h.hc h.hu h.hs' h.ht h.he
  exact ⟨⟨u,u.eq5 hc h.hs' h.hc h.hu h.hT⟩⟩

namespace FirstStep
variable (s : FirstStep a b c l)

def budget (K : ℝ) := s.q.f.o.budget/2 + K*(1/100)*s.q.f.o.budget

theorem eq16 {K : ℝ} (hK : 0 ≤ K) :
    (1/8)*(1/100*s.q.f.E) ≤ s.budget K - s.d.joint := by
  unfold budget
  linarith only [s.energy,s.joint,mul_nonneg hK s.q.f.o.budget_pos.le]

theorem eq4 (D : Fin n → ℝ) (U : Fin n → Fin n → ℝ) (had : s.d.test.admissible D U) :
    s.d.test.payoff D U ≤ s.d.baseline.best + s.d.beta :=
  sub_nonneg.mp (s.d.gap_nonneg had)

theorem eq5 {K : ℝ} (hK : 0 ≤ K) :
    s.d.beta + c.Cf*T n*s.d.exceptional.card +
      c.Ch*T n*(s.q.deferredOut s.v).card ≤ s.budget K := by
  change s.d.joint ≤ s.budget K
  unfold budget
  linarith only [s.joint,s.q.f.o.budget_pos,mul_nonneg hK s.q.f.o.budget_pos.le]

theorem columns (i : Fin n) (hi : i ∉ s.q.fixed) :
    (∑ j ∈ univ \ s.d.exceptional,
      (a j i)^2 / (score (a j) (b j) (s.q.newPoint s.v))^2) ≤ c.C*eta2 n k :=
  s.q.signed_columns s.scale s.v s.rel i hi

end FirstStep
end Slicing.Manuscript
end
end

@[expose] public section

/-! The noninitial move on an early input, with the common set of
directions in (31). The chosen displacement preserves all the old pins. -/
noncomputable section
namespace Slicing.RealMove
open Finset
variable {n k : ℕ} {d : Allowance n k} {B Γ : ℝ}

theorem Optimum.pinned_zero (w : Optimum d (radial B d.test.rad 16 2))
    (hb : 0 ≤ B) (hr : 0 < d.test.rad) (hap : 0 < d.test.ap)
    (i : Fin n) (hn : ∀ j, d.test.normal j i = 0) (ha : d.test.slope i = 0) :
    w.D i = 0 := by
  let y : Fin n → ℝ := Function.update w.D i 0
  have hle (j) : |y j| ≤ |w.D j| := by
    by_cases hj : j = i <;> simp [y,hj]
  have hnorm : ‖y‖ ≤ ‖w.D‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
      rw [Real.norm_eq_abs]
      exact (hle j).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w.D j)
  have hP : radial B d.test.rad 16 2 y ≤ radial B d.test.rad 16 2 w.D := by
    unfold radial
    apply mul_le_mul_of_nonneg_left _ hb
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    gcongr
  have hlog : logs d.test y = logs d.test w.D := by
    have hterm j l : d.test.normal j l * y l = d.test.normal j l * w.D l := by
      by_cases hl : l = i
      · simp [hl,hn]
      · simp [y,hl]
    simp only [logs,hterm]
  have hs : (∑ j, d.test.slope j*y j) = ∑ j, d.test.slope j*w.D j := by
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [y,hj,ha]
  have h := w.maximal y fun j => (hle j).trans (w.feasible j)
  rw [objective_eq,objective_eq,hlog,hs] at h
  have hsq : sqLen w.D - sqLen y = (w.D i)^2 := by
    rw [sqLen,sqLen,← sum_sub_distrib,sum_eq_single i]
    · simp [y]
    · intro j _ hj
      simp [y,hj]
    · simp
  by_contra hn'
  have hu : 0 < d.test.ap * (sqLen w.D - sqLen y) := by
    rw [hsq]
    exact mul_pos hap (sq_pos_of_ne_zero hn')
  linarith only [h,hP,hu]

structure EarlyMove (d : Allowance n k) (B Γ : ℝ) where
  w : Optimum d (radial B d.test.rad 16 2)
  zero : ∀ i, (∀ j, d.test.normal j i = 0) → d.test.slope i = 0 → w.D i = 0
  delta : w.delta ≤ d.joint
  energy : d.test.ap * sqLen w.D ≤ 2*B
  penalty : radial B d.test.rad 16 2 w.D ≤ B
  norm : ‖w.D‖ ≤ 7*d.test.rad/8
  count : d.test.ap * ((w.large.card:ℝ) * d.test.rad^2) ≤ 128*B
  levels : ∀ (H : Finset ℝ) (u : ℝ → ℝ), (∀ h ∈ H, 1 ≤ h) → (∀ h ∈ H, 1 ≤ u h) →
    AtLevels d.test w.D w.large H u B (167772160*d.test.p*B/Γ * ∑ h ∈ H, 1/u h)

theorem early_move {M : ℝ} (hB : 0 < B) (hj : d.joint ≤ B) (hr : 0 < d.test.rad)
    (ha : 0 < d.test.ap) (hp : d.test.ap ≤ d.test.p) (hΓ : 0 < Γ)
    (he : d.test.cap = Γ/d.test.p^2) (hcap : d.test.cap ≤ (d.test.rad/2)^2)
    (hf : ordinaryFrame d M)
    (hprice : (3/2*d.test.ap + 120*M)/256 ≤ d.basePrice)
    (hu : 1375 ≤ d.unit) : Nonempty (EarlyMove d B Γ) := by
  obtain ⟨w⟩ := exists_optimum d (continuous_radial (B := B) (r := d.test.rad)
    (c := 16) (by norm_num : (0:ℝ) ≤ 2))
  have shift : penaltyShift d (radial B d.test.rad 16 2) 0 0 := by
    intro y hy t ht
    rw [zero_mul,add_zero]
    exact (radial_half hr (by norm_num) _ (fun i => by
      rw [Pi.smul_apply, smul_eq_mul,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (hy i))).le
  have hc : d.baseCap ≤ d.test.rad^2 :=
    d.cap_le.trans (hcap.trans (by nlinarith [sq_nonneg d.test.rad]))
  have hd := w.delta_le_joint hf shift le_rfl ha.le hc
    (by simpa only [mul_zero,add_zero] using hprice) hu d.extra_nn
  have he' := w.energy_penalty.trans (hd.trans hj)
  have h₁ : d.test.ap * sqLen w.D ≤ 2 * B := by
    linarith only [he', radial_nonneg (t := 2) (r := d.test.rad) hB.le
      (by norm_num : (0:ℝ) ≤ 16) w.D]
  have h₂ : radial B d.test.rad 16 2 w.D ≤ B := by
    linarith only [he', mul_nonneg ha.le (sqLen_nonneg w.D)]
  refine ⟨⟨w,w.pinned_zero hB.le hr ha,hd,h₁,h₂,
    norm_le_of_radial hB hr (by norm_num) (by norm_num) h₂,?_,?_⟩⟩
  · linarith only [mul_le_mul_of_nonneg_left w.count_large ha.le, h₁]
  · exact fun _ _ hh hd' => radial_levels w hB.le (by norm_num) (by norm_num) hr
      ha.le hp (ha.trans_le hp) hΓ he hcap (hd.trans hj) hh hd'

theorem EarlyMove.phase_one (m : EarlyMove d B Γ)
    (hb : 0 ≤ B) (hp : 0 ≤ d.test.p) (hΓ : 0 < Γ)
    {M r : ℝ} (hM : 1 ≤ M) (hr : 1 ≤ r) (b : Bool) :
    AtLevels d.test m.w.D m.w.large (dyadicLevels M) (phaseOneFactor r b) B
      (167772160*d.test.p*B/Γ * (17/r + (if b then 1 else 0))) := by
  apply (m.levels _ _ (fun _ hh => (dyadic_bounds hM hh).1)
    (fun _ hh => phaseOneFactor_ge hr b (dyadic_bounds hM hh).1)).mono
  exact mul_le_mul_of_nonneg_left (phase_one_sum hM hr b) (by positivity)

end Slicing.RealMove
end
end

@[expose] public section

/-! # Ordinary rows of the second input

All of the ordinary rows survived the test at the endpoint height.
Masking a displacement to the output face and converting the scores
and normals by the same ratio transfers that test to the new units.
-/
noncomputable section
namespace Slicing.Manuscript.FirstStep
open Finset RealMove
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

private theorem transfer {x y g f r e t : ℝ} (he : 0 < e)
    (hx : x = r*y) (hf : f = r*t) (hsg : 3/4*|g| ≤ |f|) (hg : e^2 ≤ g^2) :
    y^2 / (t^2 + e^2) ≤ 4 * (x^2 / (g^2 + e^2)) := by
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 3/4*|g|) hsg 2
  rw [mul_pow,sq_abs,sq_abs,hf,mul_pow] at hsq
  rw [hx,mul_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : g^2 + e^2 ≤ 4*r^2*(t^2+e^2) := by
    linarith only [hsq,hg,sq_nonneg g,mul_nonneg (sq_nonneg r) (sq_nonneg e)]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg y)).trans_eq (by ring)

variable (s : FirstStep a b c l)

private theorem frame_row (z : Fin n → ℝ) (j) (hj : j ∉ s.d.exceptional) :
    (∑ i, s.d.test.normal j i * z i)^2 / ((s.d.test.value j)^2 + s.d.test.eps^2) ≤
      4 * ((response s.q.f.o.data.test (s.q.maskD z) j)^2 /
        regular s.q.f.o.data.test s.q.f.w.D j) := by
  have hn : j ∉ s.q.g.X := fun h => hj (mem_union_left _ h)
  exact transfer s.q.f.o.data.test.eps_pos
    (s.q.mask_response s.nonzero z j) (s.q.mask_after s.nonzero s.v j)
    (s.q.surviving hj s.rel).1 (s.q.g.eps hn)

private theorem frame_factor (h : 1000000*c.M^2 ≤ T n) :
    4 * (36*phaseOneFactor 1 false s.q.f.mStar*s.q.f.mStar*s.q.f.o.data.test.p)
      ≤ s.d.test.p * (L n)^6 / 100 := by
  have hL := s.q.f.o.large
  have hm := s.q.f.m_ge
  have hp := hL.price_pos
  have ht := hL.tp
  have hpow : phaseOneFactor 1 false s.q.f.mStar ≤ s.q.f.mStar := by
    simp only [phaseOneFactor,Bool.false_eq_true,false_and,ite_false,one_mul]
    exact Real.rpow_le_self_of_one_le hm (by norm_num)
  have hm' : 1000000*s.q.f.mStar^2 ≤ L n^6 := by
    rw [FirstInput.mStar,mul_pow,← pow_mul,← mul_assoc]
    apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
    rw [← pow_succ',show 4*2+1=3*3 from rfl,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hL.T_cube 3).trans
      (pow_le_pow_right₀ hL.hl (by decide))
  rw [show s.d.test.p = 2*lam n k from rfl,
      show s.q.f.o.data.test.p = lam n k from rfl]
  have hbound : 14400 * (phaseOneFactor 1 false s.q.f.mStar * s.q.f.mStar) ≤ 2*L n^6 := by
    linarith only [mul_le_mul_of_nonneg_right hpow (zero_le_one.trans hm),
      hm',sq_nonneg s.q.f.mStar]
  linarith only [mul_le_mul_of_nonneg_right hbound hp.le]

theorem ordinary_frame (h : 1000000*c.M^2 ≤ T n) :
    RealMove.ordinaryFrame s.d (s.d.test.p * (L n)^6 / 100) := by
  intro z
  have sub : univ \ s.d.exceptional ⊆ univ \ s.q.g.I s.q.f.mStar :=
    sdiff_subset_sdiff Subset.rfl (s.q.g.end_sub.trans subset_union_left)
  have hz : ∀ i ∈ s.q.f.w.large ∪ s.q.f.J₁, s.q.maskD z i = 0 :=
    fun _ hi => ite_eq_left (s.q.prescribed_sub (mem_union_left _ hi))
  have hsum := sum_le_sum (s:=univ \ s.d.exceptional)
    fun j hj => s.frame_row z j (mem_sdiff.mp hj).2
  rw [← mul_sum] at hsum
  have hsub := sum_le_sum_of_subset_of_nonneg
    (f:=fun j => (response s.q.f.o.data.test (s.q.maskD z) j)^2 /
      regular s.q.f.o.data.test s.q.f.w.D j)
    sub (fun _ _ _ => div_nonneg (sq_nonneg _) (reg_pos _ _ _).le)
  have bound := hsub.trans (s.q.g.bound _ (endpoint_mem _) _ hz)
  apply (hsum.trans (mul_le_mul_of_nonneg_left bound (by norm_num))).trans
  rw [← mul_assoc]
  have hp : 0 < s.d.test.p := mul_pos (by norm_num) s.q.f.o.large.price_pos
  exact mul_le_mul (s.frame_factor h) (s.q.maskD_sqLen z) (sqLen_nonneg _) (by positivity)

end Slicing.Manuscript.FirstStep
end
end

@[expose] public section

/-! The actual move on the first signed face. The functional in this
test is the same one used in the first comparison. -/
noncomputable section
namespace Slicing.Manuscript.FirstStep
open Finset RealMove
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable (s : FirstStep a b c l) {K : ℝ}

theorem budget_pos (hK : 0 ≤ K) : 0 < s.budget K := by
  have := s.q.f.o.budget_pos
  unfold budget
  positivity

theorem admissible_budget (hK : 0 ≤ K) : s.d.joint ≤ s.budget K := by
  have h := s.q.f.o.budget_pos
  unfold budget
  exact s.joint.trans ((by linarith only [h] : s.q.f.o.budget/4 ≤ s.q.f.o.budget/2).trans
    (le_add_of_nonneg_right (by positivity)))

abbrev Movement (K : ℝ) :=
  EarlyMove s.d (s.budget K) (c.cR * lam n k ^ 2)

theorem move (hK : 0 ≤ K) (hM : 1000000*c.M^2 ≤ T n) :
    Nonempty (s.Movement K) := by
  have h := s.q.f.o.large
  have hp := h.price_pos
  have happ : 0 < s.d.test.ap := by change 0 < 2 * lam n k / 104; positivity
  have hap : s.d.test.ap ≤ s.d.test.p := by
    change 2 * lam n k / 104 ≤ 2 * lam n k
    linarith
  have hprice : s.d.test.p ≤ s.d.basePrice := s.d.price_ge
  apply early_move (s.budget_pos hK) (s.admissible_budget hK)
    (by norm_num [FirstSigned.d]) happ hap (mul_pos c.cR_pos (sq_pos_of_pos hp))
    _ _ (s.ordinary_frame hM)
  · change (3/2 * s.d.test.ap + 120 * (s.d.basePrice / 100)) / 256 ≤ s.d.basePrice
    linarith only [happ,hap,hprice]
  · change 1375 ≤ c.Cf * T n
    exact c.Cf_ge.trans (le_mul_of_one_le_right (by linarith only [c.Cf_ge]) h.T_ge)
  · change c.cR/4 = c.cR * lam n k ^ 2 / (2*lam n k)^2
    field_simp
    ring
  · change c.cR/4 ≤ ((1.04:ℝ)/18/2)^2
    linarith only [c.cR_le]

variable (u : s.Movement K)

theorem preserve (i : Fin n) (hi : i ∈ s.q.fixed) : u.w.D i = 0 :=
  u.zero i (fun _ => ite_eq_left hi) (ite_eq_left hi)

theorem next_levels (hK : 0 ≤ K) :
    AtLevels s.d.test u.w.D u.w.large (dyadicLevels (c.M*T n^4))
      (phaseOneFactor 1.04 false) (s.budget K)
      (167772160*s.d.test.p*s.budget K/(c.cR*lam n k^2) * (17/1.04)) := by
  have h := s.q.f.o.large
  have hp : 0 ≤ s.d.test.p := mul_nonneg (by norm_num) h.price_pos.le
  simpa using u.phase_one (s.budget_pos hK).le hp
    (mul_pos c.cR_pos (sq_pos_of_pos h.price_pos))
    (one_le_mul_of_one_le_of_one_le c.M_ge (one_le_pow₀ h.T_ge (n:=4)))
    (by norm_num : (1:ℝ) ≤ 1.04) false

end Slicing.Manuscript.FirstStep
end
end

@[expose] public section

/-! # Rate sum for a stopped strip experiment

The bound before (24) follows from (3) by a pointwise inequality, without
a separate list of rows whose score changed by more than half. It applies
to a rectangular factor, with all the reserved drivers included.
-/
noncomputable section
namespace Slicing
open Finset StopLog RealMove
variable {n k d : ℕ}

namespace RealMove

def rate (x : LogTest n k) (z : Space n) (U : Factor n d) (j : Fin k) :=
  variance U (x.normal j) / scoreSq U (x.normal j) (eval x z j) x.eps 0 1

theorem rate_le_one (x : LogTest n k) (z : Space n) (U : Factor n d) (j : Fin k) :
    rate x z U j ≤ 1 := by
  apply (div_le_one (score_pos U _ _ x.eps_pos 0 1)).mpr
  simp only [scoreSq, one_pow, one_mul]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))

private theorem rate_scalar {a b t e : ℝ} (he : 0 < e) (ht : 0 ≤ t) :
    t / ((a+b)^2 + (t + e^2)) ≤ 2 * (b^2 / (a^2+e^2) + t / (a^2+e^2)) := by
  rw [← add_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : a^2 + e^2 ≤ 2*((a+b)^2+(t+e^2)) + 2*b^2 := by
    linarith only [sq_nonneg (a+2*b),sq_nonneg e,ht]
  linarith only [mul_le_mul_of_nonneg_left hs ht,
    mul_nonneg (sq_nonneg b) (add_nonneg (sq_nonneg (a+b)) (sq_nonneg e))]

theorem rates_of_frame (x : LogTest n k) (Y : Finset (Fin k)) {M : ℝ}
    (hf : ∀ v : Space n, (∑ j ∈ univ \ Y, (response x v j)^2 /
       ((x.value j)^2 + x.eps^2)) ≤ M * sqLen v)
    (z : Space n) (U : Factor n d) :
    (∑ j, rate x z U j) ≤ (Y.card : ℝ) + 2*M*(sqLen z + total U) := by
  have hvar : (∑ j ∈ univ \ Y, variance U (x.normal j) /
      ((x.value j)^2 + x.eps^2)) ≤ M * total U := by
    simp only [variance,sum_div]
    rw [sum_comm]
    refine (sum_le_sum (s:=univ) (fun i _ => hf (fun l => U l i))).trans_eq ?_
    rw [← mul_sum]
    unfold sqLen total power
    rw [sum_comm]
  have hrest (j : Fin k) :
      rate x z U j ≤ 2*((response x z j)^2 / ((x.value j)^2 + x.eps^2) +
        variance U (x.normal j) / ((x.value j)^2 + x.eps^2)) := by
    simp only [rate,scoreSq,lin,Pi.zero_apply,mul_zero,sum_const_zero,add_zero,one_pow,one_mul]
    exact rate_scalar x.eps_pos (variance_nn U _)
  have hr := sum_le_sum (s:=univ \ Y) (fun j _ => hrest j)
  rw [← mul_sum,sum_add_distrib] at hr
  have hy := sum_le_sum (s:=Y) (fun j _ => rate_le_one x z U j)
  rw [sum_const,nsmul_eq_mul,mul_one] at hy
  rw [← sum_sdiff (subset_univ Y)]
  linarith only [hr,hy,hvar,hf z]

end RealMove

namespace RealMove
open Slicing.Frame

theorem rate_pairing (x : LogTest n k) (z : Space n) (U : Factor n n) :
    (∑ j, rate x z U j) = pairing x.normal (regular x z) (gram U) (gram U) := by
  simp only [rate,scoreSq,lin,Pi.zero_apply,mul_zero,sum_const_zero,add_zero,one_pow,
    one_mul,pairing,regular,gram_quad,variance]
  exact sum_congr rfl fun _ _ => by rw [add_comm (_ + _) _]; ring

theorem covariance_rates (x : LogTest n k) (Y : Finset (Fin k)) {M : ℝ}
    (hf : ∀ v : Space n, (∑ j ∈ univ \ Y, (response x v j)^2 /
       ((x.value j)^2 + x.eps^2)) ≤ M * sqLen v) (z : Space n)
    {S : Cov n} (hs : S.PosSemidef) :
    pairing x.normal (regular x z) S S ≤ (Y.card : ℝ) + 2*M*(sqLen z + S.trace) := by
  obtain ⟨U,rfl⟩ := factor hs
  rw [← rate_pairing,gram_trace]
  exact rates_of_frame x Y hf z U

end RealMove

namespace Manuscript.FirstStep
variable {l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable (s : FirstStep a b c l) {K : ℝ} (u : s.Movement K)

/-- The second input still has a budget exceeding its total row count.
This controls arbitrary covariance factors and all corrections in §5.1. -/
theorem second_rates (hK : 0 ≤ K) (D : Space n) (U : Factor n d) :
    (∑ j, variance U (s.d.test.normal j) /
        scoreSq U (s.d.test.normal j) (eval s.d.test (u.w.D + D) j) s.d.test.eps 0 1) ≤
      s.budget K / 672 := by
  have h := sum_le_sum (s:=univ)
    (fun j _ => rate_le_one s.d.test (u.w.D + D) U j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  refine h.trans ?_
  have := s.q.f.o.budget_pos
  unfold budget
  linarith only [s.q.f.o.budget_ge,show 0 ≤ K*(1/100)*s.q.f.o.budget by positivity]

theorem second_pairing (hK : 0 ≤ K) (D : Space n) {S : Frame.Cov n} (hs : S.PosSemidef) :
    Frame.pairing s.d.test.normal (regular s.d.test (u.w.D+D)) S S ≤
      s.budget K / 672 := by
  obtain ⟨U,rfl⟩ := Frame.factor hs
  rw [← rate_pairing]
  exact s.second_rates u hK D U

end Manuscript.FirstStep

namespace Frame
open Matrix
variable {R A S V : Cov n} {D r : Space n} {g t ω η : ℝ} {x : LogTest n k} {z : Space n}

private theorem pairing_le_add {W : Cov n}
    (hS : S.PosSemidef) (hW : W.PosSemidef) (x : LogTest n k) (z : Space n)
    (V : Cov n) : pairing x.normal (regular x z) S V ≤
      pairing x.normal (regular x z) S (W + V) := by
  refine sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_
    (add_nonneg (reg_pos x z j).le (quad_nn hS _))
  simpa only [quad,add_mulVec,dotProduct_add] using
    (le_add_of_nonneg_left (a:=quad V (x.normal j)) (quad_nn hW (x.normal j)))

/-- The derivative bound on an arbitrary free-block test.  The reserved
covariance remains in both competitors, with no charge to its trace.
Use a zero trace difference for clipping when the free diagonal contracts. -/
theorem block_response (hR : R.PosSemidef) (hA : feasible D A) (ht : t ∈ Set.Icc 0 g)
    (hS : S = R + A + t • vecMulVec r r)
    (hm : ∀ Q ∈ block R D r g,
      objective x.normal (regular x z) ω Q ≤ objective x.normal (regular x z) ω S)
    (hV : V.PosSemidef) (hη : 0 < η) (hcap : ∀ i, V i i ≤ η * D i) :
    pairing x.normal (regular x z) S V ≤
      η * pairing x.normal (regular x z) S S + ω * (V.trace - η*A.trace) := by
  let W := R + t • vecMulVec r r
  have hW : W.PosSemidef := by
    have hr : (vecMulVec r r).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star r
    exact hR.add (hr.smul ht.1)
  have hmem (Q : Cov n) (hQ : feasible D Q) : W + Q ∈ block R D r g :=
    ⟨(Q,t),⟨hQ,ht⟩,by simp only [W]; abel⟩
  have hsplit : S = W + A := by rw [hS]; unfold W; abel
  have hs : S ∈ block R D r g := hsplit.symm ▸ hmem A hA
  have hs' := block_psd hR hs
  have hf : feasible D (η⁻¹ • V) :=
    ⟨hV.smul (inv_pos.mpr hη).le,fun i => (inv_mul_le_iff₀ hη).mpr (hcap i)⟩
  have h := support_segment (u:=x.normal) (T:=W + η⁻¹ • V) (ω:=ω)
    (reg_pos x z) hs' (fun _ hl hu => hm _ (block_segment hs (hmem _ hf) hl hu))
  have hc := pairing_le_add hs' hW x z (η⁻¹ • V)
  rw [pairing_smul] at hc
  have htr : S.trace = W.trace + A.trace := by rw [hsplit,trace_add]
  rw [htr,trace_add,trace_smul,smul_eq_mul] at h
  refine ((inv_mul_le_iff₀ hη).mp (hc.trans
    (le_sub_iff_add_le.mpr ?_ : pairing x.normal (regular x z) S (W + η⁻¹ • V) ≤
      pairing x.normal (regular x z) S S - ω * (A.trace - η⁻¹ * V.trace)))).trans_eq ?_
  · linarith only [h]
  · field_simp
    ring

/-- Weighted mean squared errors of the clipped free drivers, in the
same units as the optimizer in §5.1. -/
theorem block_clipping {ι : Type*} [Fintype ι] {w : ι → ℝ} {Z : ι → Space n}
    (hR : R.PosSemidef) (hA : feasible D A) (ht : t ∈ Set.Icc 0 g)
    (hS : S = R + A + t • vecMulVec r r) (hω : 0 ≤ ω)
    (hm : ∀ Q ∈ block R D r g,
      objective x.normal (regular x z) ω Q ≤ objective x.normal (regular x z) ω S)
    (hw : ∀ v, 0 ≤ w v) (hη : 0 < η)
    (hZ : ∀ i, (∑ v, w v * (Z v i)^2) ≤ η * A i i) :
    (∑ v, w v * ∑ j, (response x (Z v) j)^2 /
      (regular x z j + quad S (x.normal j))) ≤ η * pairing x.normal (regular x z) S S := by
  have hcap (i) : moment w Z i i ≤ η * A i i := (moment_diag _ _ i).trans_le (hZ i)
  have htr : (moment w Z).trace ≤ η * A.trace := by
    rw [Matrix.trace,Matrix.trace,mul_sum]
    exact sum_le_sum fun i _ => hcap i
  have h := block_response hR hA ht hS hm (moment_psd hw Z) hη
    (fun i => (hcap i).trans (mul_le_mul_of_nonneg_left (hA.2 i) hη.le))
  refine le_trans (le_of_eq ?_) (h.trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hω (sub_nonpos.mpr htr))))
  simp only [pairing,moment_quad,sum_div,mul_sum,mul_div_assoc,response,dotProduct]
  rw [sum_comm]

end Frame

namespace Manuscript.FirstStep
open Slicing.Frame Matrix
variable {l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable (s : FirstStep a b c l) {K : ℝ} (u : s.Movement K)

theorem second_clipping {ι : Type*} [Fintype ι] {w : ι → ℝ} {Z : ι → Space n}
    (hK : 0 ≤ K) (D : Space n) {R A S : Cov n} {d r : Space n} {g t ω η : ℝ}
    (hR : R.PosSemidef) (hA : feasible d A) (ht : t ∈ Set.Icc 0 g)
    (hS : S = R + A + t • vecMulVec r r) (hω : 0 ≤ ω)
    (hm : ∀ Q ∈ block R d r g,
      Frame.objective s.d.test.normal (regular s.d.test (u.w.D+D)) ω Q ≤
        Frame.objective s.d.test.normal (regular s.d.test (u.w.D+D)) ω S)
    (hw : ∀ v, 0 ≤ w v) (hη : 0 < η)
    (hZ : ∀ i, (∑ v, w v * (Z v i)^2) ≤ η * A i i) :
    (∑ v, w v * ∑ j, (response s.d.test (Z v) j)^2 /
      (regular s.d.test (u.w.D+D) j + quad S (s.d.test.normal j))) ≤ η * (s.budget K / 672) := by
  have hs : S ∈ block R d r g := ⟨(A,t), ⟨hA,ht⟩,hS.symm⟩
  exact (block_clipping hR hA ht hS hω hm hw hη hZ).trans
    (mul_le_mul_of_nonneg_left (s.second_pairing u hK D (block_psd hR hs)) hη.le)

end Manuscript.FirstStep
end Slicing
end
end

@[expose] public section

/-! # One finite exit law on the second input

For each displacement and each free covariance optimizer, the same law
gives the raw logarithmic comparison, the threshold probabilities and
the normalized error of replacing the noise by its centered clipping.
The diagonal caps can vanish on any set of fixed coordinates.
-/
noncomputable section
namespace Slicing.Manuscript.FirstStep
open Finset RealMove StopLog Slicing.Frame
open scoped Classical
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable (s : FirstStep a b c l) {K : ℝ} (u : s.Movement K)

def rareMass (U : Factor n n) (v : Space n) (y ε m τ : ℝ) (q : Exit.Law n) :=
  ∑ i ∈ univ.filter (fun i =>
    scoreSq U v y ε (Exit.push U (q.x i)) (Exit.level m (q.top i)) ≤
      τ^6*scoreSq U v y ε 0 1), q.p i

structure SecondLaw (D : Space n) (U : Factor n n) (m R τ : ℝ) where
  q : Exit.Law n
  Y : q.J → Space n
  top : q.prob true = 1/m
  moments : ∀ v, (∑ i, q.p i * lin v (Exit.push U (q.x i))) = 0 ∧
    (∑ i, q.p i * (lin v (Exit.push U (q.x i)))^2) = (m-1)*variance U v
  raw : StopLog.logs U s.d.test.normal (eval s.d.test (u.w.D+D)) s.d.test.eps 0 1 ≤
    ∑ i, q.p i * StopLog.logs U s.d.test.normal (eval s.d.test (u.w.D+D)) s.d.test.eps
      (Exit.push U (q.x i)) (Exit.level m (q.top i))
  radius : ∀ i j, |Y i j| ≤ 2*R*m*Real.sqrt (power U j)
  centered : ∀ j, ∑ i, q.p i * Y i j = 0
  errors : ∀ j, ∑ i, q.p i * (Y i j - Exit.push U (q.x i) j)^2 ≤
    16 * Real.exp (-R) * m^2 * power U j
  energy : (∑ i, q.p i * sqLen (Y i)) ≤ (m-1)*total U
  rare : ∀ j, Exit.RareRow U (s.d.test.normal j)
    (eval s.d.test (u.w.D+D) j) s.d.test.eps m τ q
  thresholds : (∑ j, rareMass U (s.d.test.normal j)
    (eval s.d.test (u.w.D+D) j) s.d.test.eps m τ q) ≤ 262144*τ*(s.budget K/672)
  normalized : (∑ i, q.p i * ∑ j, (response s.d.test (Y i - Exit.push U (q.x i)) j)^2 /
      scoreSq U (s.d.test.normal j) (eval s.d.test (u.w.D+D) j) s.d.test.eps 0 1) ≤
    16 * Real.exp (-R) * m^2 * (s.budget K/672)

variable {m R τ ω : ℝ} {d : Space n}

theorem second_law_of_max (hK : 0 ≤ K) (D : Space n) (U : Factor n n)
    (hω : 0 ≤ ω) (hf : feasible d (gram U))
    (hmax : ∀ Q, feasible d Q →
      Frame.objective s.d.test.normal (regular s.d.test (u.w.D+D)) ω Q ≤
        Frame.objective s.d.test.normal (regular s.d.test (u.w.D+D)) ω (gram U))
    (hm : 1 < m) (hm' : m ≤ 2) (hR : 0 < R) (ht : 0 < τ) (ht' : τ ≤ 1/8) :
    Nonempty (s.SecondLaw u D U m R τ) := by
  obtain ⟨q,Y,rare,top,moments,raw,radius,centered,errors,energy⟩ :=
    Exit.clipped_rows U s.d.test.normal (eval s.d.test (u.w.D+D)) s.d.test.eps_pos
      hm hR hm' ht ht'
  refine ⟨⟨q,Y,top,moments,raw,radius,centered,errors,energy,rare,?_,?_⟩⟩
  · have h := sum_le_sum (s:=univ) fun j _ =>
      (show rareMass U (s.d.test.normal j) (eval s.d.test (u.w.D+D) j) s.d.test.eps m τ q ≤
        262144*τ*(variance U (s.d.test.normal j) /
          scoreSq U (s.d.test.normal j) (eval s.d.test (u.w.D+D) j) s.d.test.eps 0 1) from rare j)
    rw [← mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left (s.second_rates u hK D U) (by positivity))
  · have hm0 := zero_lt_one.trans hm
    have hblock (Q) (hQ : Q ∈ block 0 d 0 0) :
        Frame.objective s.d.test.normal (regular s.d.test (u.w.D+D)) ω Q ≤
          Frame.objective s.d.test.normal (regular s.d.test (u.w.D+D)) ω (gram U) := by
      obtain ⟨⟨A,t⟩,⟨hA,ht⟩,rfl⟩ := hQ
      simpa using hmax A hA
    have hdiag (j) : ∑ i, q.p i * ((Y i - Exit.push U (q.x i)) j)^2 ≤
        16 * Real.exp (-R) * m^2 * gram U j j := by
      rw [gram_diag]
      exact errors j
    have h := s.second_clipping u hK D (R:=0) (r:=0) (t:=0) (g:=0) (S:=gram U)
      (Z:=fun i => Y i - Exit.push U (q.x i)) Matrix.PosSemidef.zero hf
      ⟨le_rfl,le_rfl⟩ (by simp) hω hblock q.nn (by positivity) hdiag
    have eq (j) :
        scoreSq U (s.d.test.normal j) (eval s.d.test (u.w.D+D) j) s.d.test.eps 0 1 =
        regular s.d.test (u.w.D+D) j + quad (gram U) (s.d.test.normal j) := by
      simp only [scoreSq,lin,Pi.zero_apply,mul_zero,sum_const_zero,add_zero,one_pow,one_mul,
        regular,gram_quad,variance]
      ring
    simp_rw [eq]
    exact h

theorem second_law (hK : 0 ≤ K) (D : Space n) (hω : 0 ≤ ω) (hd : ∀ i, 0 ≤ d i)
    (hm : 1 < m) (hm' : m ≤ 2) (hR : 0 < R) (ht : 0 < τ) (ht' : τ ≤ 1/8) :
    ∃ U, feasible d (gram U) ∧
      (∀ Q, feasible d Q →
        Frame.objective s.d.test.normal (regular s.d.test (u.w.D+D)) ω Q ≤
          Frame.objective s.d.test.normal (regular s.d.test (u.w.D+D)) ω (gram U)) ∧
      Nonempty (s.SecondLaw u D U m R τ) := by
  obtain ⟨S,hS,hmax⟩ := Frame.attained (reg_pos s.d.test (u.w.D+D)) hd s.d.test.normal ω
  obtain ⟨U,rfl⟩ := Frame.factor hS.1
  exact ⟨U,hS,hmax,s.second_law_of_max u hK D U hω hS hmax hm hm' hR ht ht'⟩

end Slicing.Manuscript.FirstStep
end
end

@[expose] public section

noncomputable section
namespace Slicing.Exit
open Finset StopLog
open scoped Classical
variable {n : ℕ} {m τ ε s δ α : ℝ}

theorem flag_sum (U : Factor n n) (u : Space n) (b : ℝ) (L : Law n)
    (he : 0 < ε) (h : RareRow U u b ε m τ L) :
    (∑ i, L.p i * flag (scoreSq U u b ε (push U (L.x i)) (level m (L.top i)) /
      scoreSq U u b ε 0 1) (τ^3/2)) ≤ 262144*τ*(variance U u / scoreSq U u b ε 0 1) := by
  have hh : (2*(τ^3/2))^2 = τ^6 := by ring
  unfold RareRow at h
  rw [sum_filter] at h
  simpa only [flag,hh,div_le_iff₀ (score_pos U u b he 0 1),mul_ite,mul_one,mul_zero] using h

theorem centered_lin (L : Law n) (Y : L.J → Space n)
    (hc : ∀ j, ∑ i, L.p i * Y i j = 0) (u : Space n) :
    ∑ i, L.p i * lin u (Y i) = 0 := by
  simp only [lin,mul_sum,mul_left_comm (L.p _) (u _)]
  rw [sum_comm]
  simp only [← mul_sum,hc,mul_zero,sum_const_zero]

theorem soft_single (U V : Factor n n) (u : Space n) (b : ℝ) (x y : Space n)
    (he : 0 < ε) (hs : 0 < s) (hs' : s ≤ 1) (ht : 0 < δ) (ht' : δ ≤ 1)
    (ha : 0 < α) {r : ℝ} (hr : r^2 ≤ 4)
    (hV : variance V u = r^2*variance U u + δ*(variance U u + (lin u y)^2)) :
    let H := scoreSq U u b ε 0 1
    row U u b ε x r - row V u b ε y 1 ≤
      (-2*b/H)*(lin u y-lin u x) + (3*α/s^2)*((lin u x)^2/H+9*(variance U u/H)) +
        errCoeff s δ α * ((lin u (y-x))^2/H) +
        tailWeight δ * flag (scoreSq U u b ε x r / H) s := by
  have hb : b^2+ε^2+variance U u = scoreSq U u b ε 0 1 := by simp [scoreSq,lin,add_comm,add_left_comm,add_assoc]
  have h := soft_rescale hs hs' ht ht' ha hb (sq_pos_of_pos he) (variance_nn U u)
    (sq_nonneg r) hr (lin u x) (lin u y)
  have hv : soft b (ε^2) (variance U u) (r^2) (lin u y) δ = scoreSq V u b ε y 1 := by
    rw [soft,scoreSq,hV]
    ring
  have hx : (b+lin u x)^2+(ε^2+r^2*variance U u) = scoreSq U u b ε x r := by
    rw [scoreSq,add_comm (ε^2)]
  have hy : lin u y - lin u x = lin u (y-x) := by
    simp only [lin,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [hx,hv,hy] at h
  dsimp only [row]
  rw [hy]
  exact h

private theorem expect (L : Law n) (a c f p q v h : ℝ) (X Y Z E F : L.J → ℝ)
    (hx : ∑ i, L.p i * X i = 0) (hy : ∑ i, L.p i * Y i = 0)
    (hz : ∑ i, L.p i * Z i = v) :
    (∑ i, L.p i * (a*(Y i-X i) + c*(Z i/h+9*(q/h)) + f*E i + p*F i)) =
      c*(v/h+9*(q/h)) + f*(∑ i, L.p i * E i) + p*(∑ i, L.p i * F i) := by
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    mul_left_comm (L.p _) a,mul_left_comm (L.p _) f,mul_left_comm (L.p _) p,
    mul_left_comm (L.p _) c,← mul_div_assoc (L.p _) (Z _), ← sum_div,
    ← mul_sum,← sum_mul,L.norm,hx,hy,hz]
  ring

def softCoeff (τ δ α : ℝ) := 30*α/(τ^3/2)^2 + tailWeight δ * (262144*τ)

set_option maxHeartbeats 750000 in
theorem soft_mean (U : Factor n n) (u : Space n) (b : ℝ) (L : Law n)
    (Y : L.J → Space n) (V : L.J → Factor n n) (he : 0 < ε)
    (hm : 1 < m) (hm' : m ≤ 2) (ht : 0 < δ) (ht' : δ ≤ 1)
    (htau : 0 < τ) (htau' : τ ≤ 1/8) (ha : 0 < α)
    (hc : ∀ j, ∑ i, L.p i * Y i j = 0)
    (hmom : (∑ i, L.p i * lin u (push U (L.x i))) = 0 ∧
      (∑ i, L.p i * (lin u (push U (L.x i)))^2) = (m-1)*variance U u)
    (h : RareRow U u b ε m τ L)
    (hV : ∀ i, variance (V i) u = (level m (L.top i))^2*variance U u +
      δ*(variance U u + (lin u (Y i))^2)) :
    let H := scoreSq U u b ε 0 1
    (∑ i, L.p i * (row U u b ε (push U (L.x i)) (level m (L.top i)) -
      row (V i) u b ε (Y i) 1)) ≤
      softCoeff τ δ α * (variance U u / H) + errCoeff (τ^3/2) δ α *
        (∑ i, L.p i * ((lin u (Y i-push U (L.x i)))^2/H)) := by
  let s := τ^3/2
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := by unfold s; linarith [pow_le_one₀ htau.le (by linarith : τ ≤ 1) (n:=3)]
  have hr (i : L.J) : (level m (L.top i))^2 ≤ 4 := by
    unfold level; split <;> nlinarith
  have q := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (soft_single U (V i) u b (push U (L.x i)) (Y i) he hs hs' ht ht' ha (hr i) (hV i)) (L.nn i)
  intro H
  refine q.trans ?_
  rw [expect L _ _ _ _ _ _ _ _ _ _ _ _ hmom.1 (centered_lin L Y hc u) hmom.2]
  have hq : 0 ≤ variance U u/H := div_nonneg (variance_nn U _) (score_pos U u b he 0 1).le
  have hh := mul_le_mul_of_nonneg_left (flag_sum U u b L he h) (tailWeight_nn ht ht')
  have hq' := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hq
    (show m-1 ≤ 1 by linarith)) (by positivity : 0 ≤ 3*α/s^2)
  rw [mul_div_assoc (m-1)]
  unfold softCoeff
  unfold s H at *
  rw [mul_add (3*α/_)]
  refine (add_le_add (add_le_add (add_le_add hq' le_rfl) le_rfl) hh).trans_eq ?_
  ring

end Slicing.Exit
end
end

@[expose] public section

/-! On the first signed face, the loss in the lower bound on the
expected gain is independent of the regularizing floor. -/
noncomputable section
namespace Slicing.Manuscript.FirstStep.SecondLaw
open Finset StopLog Slicing.Exit
open Slicing.RealMove (eval response)
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K : ℝ} {u : s.Movement K}
  {m R τ δ α : ℝ} {D : Space n} {U : Factor n n}
variable (Q : s.SecondLaw u D U m R τ)

def lowerError (m R τ δ α : ℝ) :=
  softCoeff τ δ α + errCoeff (τ^3/2) δ α * (16 * Real.exp (-R) * m^2)

set_option maxHeartbeats 900000 in
theorem log_bound (V : Q.q.J → Factor n n)
    (hK : 0 ≤ K) (hm : 1 < m) (hm' : m ≤ 2) (ht : 0 < δ) (ht' : δ ≤ 1)
    (htau : 0 < τ) (htau' : τ ≤ 1/8) (ha : 0 < α)
    (hV : ∀ i v, variance (V i) v = (level m (Q.q.top i))^2 * variance U v +
      δ*(variance U v + (lin v (Q.Y i))^2)) :
    let x := s.d.test
    let y := eval x (u.w.D+D)
    (∑ i, Q.q.p i * (logs U x.normal y x.eps (push U (Q.q.x i)) (level m (Q.q.top i)) -
      logs (V i) x.normal y x.eps (Q.Y i) 1)) ≤
        lowerError m R τ δ α * (s.budget K/672) := by
  intro x y
  have hh := sum_le_sum (s:=univ) fun j _ =>
    soft_mean U (x.normal j) (y j) Q.q Q.Y V x.eps_pos hm hm' ht ht' htau htau' ha
      Q.centered (Q.moments _) (Q.rare j) (fun i => hV i _)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  have hc : 0 ≤ softCoeff τ δ α := by
    have := tailWeight_nn ht ht'
    unfold softCoeff
    positivity
  simp only [logs,← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  refine hh.trans ?_
  rw [lowerError,add_mul,mul_assoc (errCoeff _ _ _)]
  apply add_le_add (mul_le_mul_of_nonneg_left (s.second_rates u hK D U) hc)
  apply mul_le_mul_of_nonneg_left _ (errCoeff_nn ht ht' ha)
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact Q.normalized

theorem lower (V : Q.q.J → Factor n n)
    (hK : 0 ≤ K) (hm : 1 < m) (hm' : m ≤ 2) (ht : 0 < δ) (ht' : δ ≤ 1)
    (htau : 0 < τ) (htau' : τ ≤ 1/8) (ha : 0 < α)
    (hV : ∀ i v, variance (V i) v = (level m (Q.q.top i))^2 * variance U v +
      δ*(variance U v + (lin v (Q.Y i))^2)) :
    gain s.d.test U u.w.D D 1 ≤
      (∑ i, Q.q.p i * gain s.d.test (V i) u.w.D (D + Q.Y i) 1) +
        lowerError m R τ δ α * (s.budget K/672) := by
  have h := Q.log_bound V hK hm hm' ht ht' htau htau' ha hV
  simp only [mul_sub,sum_sub_distrib] at h
  have hi := Q.raw
  unfold gain
  simp only [mul_sub,sum_sub_distrib,← sum_mul,Q.q.norm,one_mul]
  rw [sub_add_eq_add_sub,sub_le_sub_iff_right]
  have hcenter : eval s.d.test (u.w.D+D) = StopLog.center s.d.test (u.w.D+D) := rfl
  rw [hcenter] at h hi
  simp_rw [Slicing.Exit.shift_logs,add_zero] at h hi
  exact hi.trans (sub_le_iff_le_add'.mp h)

end Slicing.Manuscript.FirstStep.SecondLaw
end
end

@[expose] public section

/-! # The radial penalty on the clipped free coordinates

The threshold for entry into the fixed set is one eighth of the radius.
Thus a displacement of at most five eighths keeps every other coordinate
in the flat part of the radial penalty. -/
noncomputable section
namespace Slicing.RealMove
open Finset
variable {n k : ℕ} {x : Allowance n k}

theorem radial_free_five {B c t : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hr : 0 < x.test.rad) (w : Optimum x (radial B x.test.rad c t))
    {v : Fin n → ℝ} (hv : ∀ i ∈ w.large, v i = 0)
    (hm : ∀ i, |v i| ≤ 5 * x.test.rad / 8) :
    (∀ i, |(w.D + v) i| ≤ x.test.rad) ∧
    radial B x.test.rad c t (w.D + v) ≤ radial B x.test.rad c t w.D := by
  let r := x.test.rad
  have hn (i) : |(w.D + v) i| ≤ max ‖w.D‖ (3*r/4) := by
    by_cases h : i ∈ w.large
    · rw [Pi.add_apply, hv i h, add_zero]
      exact le_max_of_le_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w.D i)
    · have hi : |w.D i| ≤ r/8 := le_of_not_gt fun hh =>
        h (mem_filter.mpr ⟨mem_univ _, hh⟩)
      exact le_max_of_le_right ((abs_add_le _ _).trans (by
        unfold r at *; linarith only [hi, hm i, hr]))
  have hw : ‖w.D‖ ≤ r := (pi_norm_le_iff_of_nonneg hr.le).mpr fun i =>
    by simpa only [Real.norm_eq_abs] using w.feasible i
  refine ⟨fun i => (hn i).trans (max_le hw (by linarith)), ?_⟩
  have ht' : ‖w.D + v‖ ≤ max ‖w.D‖ (3*r/4) :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))).mpr fun i =>
      by simpa only [Real.norm_eq_abs] using hn i
  apply mul_le_mul_of_nonneg_left _ hb
  apply Real.rpow_le_rpow (mul_nonneg hc (le_max_right _ _)) _ ht
  apply mul_le_mul_of_nonneg_left _ hc
  refine max_le ?_ (le_max_right _ _)
  rcases le_max_iff.mp ht' with hd | hd
  · exact le_max_of_le_left (sub_le_sub (div_le_div_of_nonneg_right hd hr.le) le_rfl)
  · exact le_max_of_le_right (sub_nonpos.mpr ((div_le_iff₀ hr).mpr (by unfold r at hd; linarith)))

end Slicing.RealMove

namespace Slicing.Manuscript.FirstStep.SecondLaw
open Finset RealMove StopLog
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K : ℝ} {u : s.Movement K}
variable {D : Space n} {U : Factor n n} {m R τ δ : ℝ} (Q : s.SecondLaw u D U m R τ)

theorem soft_power (hδ : 0 ≤ δ) (i : Q.q.J) (j : Fin n) :
    δ * (power U j + (Q.Y i j)^2) ≤ δ * (1 + (2*R*m)^2) * power U j := by
  have hu : 0 ≤ power U j := sum_nonneg fun _ _ => sq_nonneg _
  have hy : (Q.Y i j)^2 ≤ (2*R*m*Real.sqrt (power U j))^2 :=
    sq_le_sq.mpr ((Q.radius i j).trans (le_abs_self _))
  rw [mul_pow,Real.sq_sqrt hu] at hy
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hy) hδ

theorem in_box (hK : 0 ≤ K)
    (hD : ∀ j ∈ u.w.large, D j = 0) (hU : ∀ j ∈ u.w.large, power U j = 0)
    (hbox : ∀ j, |D j| + (2*R*m + Real.sqrt (δ*(1+(2*R*m)^2))) * Real.sqrt (power U j) ≤
      5*s.d.test.rad/8)
    (i : Q.q.J) (v : Space n) (hv : ∀ j, |v j| ≤
      Real.sqrt (δ*(1+(2*R*m)^2)) * Real.sqrt (power U j)) :
    (∀ j, |(u.w.D+(D+Q.Y i)+v) j| ≤ s.d.test.rad) ∧
      radial (s.budget K) s.d.test.rad 16 2 (u.w.D+(D+Q.Y i)+v) ≤
        radial (s.budget K) s.d.test.rad 16 2 u.w.D := by
  rw [add_assoc u.w.D]
  apply radial_free_five (s.budget_pos hK).le (by norm_num) (by norm_num)
    (by norm_num [FirstSigned.d]) u.w
  · intro j hj
    have hy := Q.radius i j
    specialize hv j
    rw [hU j hj,Real.sqrt_zero,mul_zero,abs_nonpos_iff] at hv hy
    simp [hD j hj,hy,hv]
  · intro j
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add le_rfl (Q.radius i j))) (hv j)).trans ?_)
    rw [add_assoc,← add_mul]
    exact hbox j

theorem trial_box (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hD : ∀ j ∈ u.w.large, D j = 0) (hU : ∀ j ∈ u.w.large, power U j = 0)
    (hbox : ∀ j, |D j| + (2*R*m + Real.sqrt (δ*(1+(2*R*m)^2))) * Real.sqrt (power U j) ≤
      5*s.d.test.rad/8)
    (i : Q.q.J) {V : Factor n n}
    (hV : ∀ j, power V j ≤ δ*(1+(2*R*m)^2)*power U j)
    (z : Space n) (hz : ∀ j, (z j)^2 ≤ power V j/256) (r : ℝ) (hr : |r| ≤ 1) :
    (∀ j, |(u.w.D+(D+Q.Y i)+r • z) j| ≤ s.d.test.rad) ∧
      radial (s.budget K) s.d.test.rad 16 2 (u.w.D+(D+Q.Y i)+r • z) ≤
        radial (s.budget K) s.d.test.rad 16 2 u.w.D := by
  refine Q.in_box hK hD hU hbox i _ fun j => ?_
  rw [Pi.smul_apply, smul_eq_mul,abs_mul,← Real.sqrt_mul (by positivity)]
  refine (mul_le_of_le_one_left (abs_nonneg _) hr).trans ?_
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have hv : 0 ≤ power V j := sum_nonneg fun _ _ => sq_nonneg _
  exact (hz j).trans ((by linarith only [hv] : power V j/256 ≤ power V j).trans (hV j))

end Slicing.Manuscript.FirstStep.SecondLaw
end
end

@[expose] public section

/-! # Rows with small lower-exit values after clipping

On a lower exit a row below the reduced threshold either started
below the raw threshold at exit or changed by at least the reduced
threshold during clipping. Both bounds use the same law.
-/
noncomputable section
namespace Slicing.Manuscript.FirstStep.SecondLaw
open Finset RealMove StopLog
open scoped Classical

private theorem threshold_count {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (bad : ι → Finset κ) (rare : κ → ι → Prop)
    (e : ι → κ → ℝ) {r A B : ℝ} (hr : 0 < r)
    (hp : ∀ i, 0 ≤ p i) (he : ∀ i j, 0 ≤ e i j)
    (sep : ∀ i, ∀ j ∈ bad i, ¬ rare j i → r ≤ e i j)
    (hA : (∑ j, ∑ i ∈ univ.filter (rare j), p i) ≤ A)
    (hB : (∑ i, p i * ∑ j, e i j) ≤ B) :
    (∑ i, p i * ((bad i).card : ℝ)) ≤ A + B / r := by
  let f (i : ι) (j : κ) := if rare j i then p i else 0
  have h (i : ι) : p i * ((bad i).card : ℝ) ≤
      (∑ j, f i j) + p i * (∑ j, e i j) / r := by
    rw [mul_sum,sum_div,← sum_add_distrib]
    have hn (j) : 0 ≤ f i j := by unfold f; split <;> simp [hp]
    have hy (j) : 0 ≤ p i * e i j / r := div_nonneg (mul_nonneg (hp i) (he i j)) hr.le
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (bad i))
      (fun j _ _ => add_nonneg (hn j) (hy j)))
    have hc : p i * ((bad i).card : ℝ) = ∑ _j ∈ bad i, p i := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [hc]
    refine sum_le_sum fun j hj => ?_
    by_cases h' : rare j i
    · exact (show p i = f i j from (ite_eq_left h').symm).trans_le (le_add_of_nonneg_right (hy j))
    · exact le_trans ((le_div_iff₀ hr).mpr (mul_le_mul_of_nonneg_left (sep i j hj h') (hp i)))
        (le_add_of_nonneg_left (hn j))
  have hsum := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_add_distrib,sum_comm (f:=f),← sum_div] at hsum
  simp only [sum_filter] at hA
  exact hsum.trans (add_le_add hA (div_le_div_of_nonneg_right hB hr.le))

variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K : ℝ} {u : s.Movement K}
variable {D : Space n} {U : Factor n n} {m R τ : ℝ} (Q : s.SecondLaw u D U m R τ)

def bad (i : Q.q.J) : Finset (Fin k) :=
  if Q.q.top i then ∅ else univ.filter fun j =>
    (StopLog.center s.d.test (u.w.D+(D+Q.Y i)) j)^2 + s.d.test.eps^2 <
      (τ^3/2)^2 * scoreSq U (s.d.test.normal j) (eval s.d.test (u.w.D+D) j) s.d.test.eps 0 1

theorem bad_top {i : Q.q.J} (hi : Q.q.top i = true) : Q.bad i = ∅ := by
  simp [bad,hi]

theorem not_bad {i : Q.q.J} (hi : Q.q.top i = false) {j : Fin k} (hj : j ∉ Q.bad i) :
    (τ^3/2)^2 * scoreSq U (s.d.test.normal j) (eval s.d.test (u.w.D+D) j) s.d.test.eps 0 1 ≤
      (StopLog.center s.d.test (u.w.D+(D+Q.Y i)) j)^2 + s.d.test.eps^2 := by
  simpa [bad,hi] using hj

private theorem raw_le (i : Q.q.J) (hi : Q.q.top i = false) (j : Fin k) :
    scoreSq U (s.d.test.normal j) (eval s.d.test (u.w.D+D) j) s.d.test.eps
      (Exit.push U (Q.q.x i)) (Exit.level m (Q.q.top i)) ≤
      2*((StopLog.center s.d.test (u.w.D+(D+Q.Y i)) j)^2 + s.d.test.eps^2) +
      2*(response s.d.test (Q.Y i - Exit.push U (Q.q.x i)) j)^2 := by
  let y := StopLog.center s.d.test (u.w.D+(D+Q.Y i)) j
  let e := response s.d.test (Q.Y i - Exit.push U (Q.q.x i)) j
  have h : eval s.d.test (u.w.D+D) j + lin (s.d.test.normal j) (Exit.push U (Q.q.x i)) =
      y - e := by
    simp only [y,e,eval,StopLog.center,lin,response,Pi.add_apply,Pi.sub_apply,
      mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
    ring
  rw [scoreSq,hi,show Exit.level m false = 0 by simp [Exit.level],h]
  change (y-e)^2 + _ ≤ 2*(y^2+_) + 2*e^2
  linarith only [sq_nonneg (y+e),sq_nonneg s.d.test.eps]

theorem bad_count (ht : 0 < τ) :
    (∑ i, Q.q.p i * ((Q.bad i).card:ℝ)) ≤
      (262144*τ + 16*Real.exp (-R)*m^2 / (τ^3/2)^2)*(s.budget K/672) := by
  let base (j) := scoreSq U (s.d.test.normal j) (eval s.d.test (u.w.D+D) j) s.d.test.eps 0 1
  let rare (j i) := scoreSq U (s.d.test.normal j) (eval s.d.test (u.w.D+D) j)
      s.d.test.eps (Exit.push U (Q.q.x i)) (Exit.level m (Q.q.top i)) ≤ τ^6 * base j
  let e (i j) := (response s.d.test (Q.Y i - Exit.push U (Q.q.x i)) j)^2 / base j
  have hp (j) : 0 < base j := score_pos U _ _ s.d.test.eps_pos _ _
  rw [add_mul,div_mul_eq_mul_div]
  apply threshold_count Q.q.p Q.bad rare e (by positivity) Q.q.nn
    (fun i j => div_nonneg (sq_nonneg _) (hp j).le) _ Q.thresholds Q.normalized
  intro i j hj hr
  have hi : Q.q.top i = false := by
    cases ht' : Q.q.top i
    · rfl
    · simp [Q.bad_top ht'] at hj
  have hx : (StopLog.center s.d.test (u.w.D+(D+Q.Y i)) j)^2 + s.d.test.eps^2 <
      (τ^3/2)^2 * base j := by simpa [bad,hi] using hj
  apply (le_div_iff₀ (hp j)).mpr
  exact le_of_not_gt fun h => hr (by
    apply (Q.raw_le i hi j).trans
    linarith only [hx,h])

end Slicing.Manuscript.FirstStep.SecondLaw
end
end

@[expose] public section

/-! # Averaging the comparison with an extra covariance on both exits
The upper gap is evaluated directly at the new factor, which already
contains the squared height. The mean addition to the trace is bounded
by δ times m times the starting trace. -/
noncomputable section
namespace Slicing.Exit
open Finset StopLog
open Slicing.RealMove (Optimum sqLen sqLen_nonneg oriented)
variable {n k r : ℕ} {d : Slicing.Allowance n k} {P : Space n → ℝ}
  {L : Law r} {m δ : ℝ}

private theorem softPoint (w : Optimum d P) (U V : Factor n n) (v y : Space n)
    (i : L.J) (G : ℝ) (hp : 0 ≤ d.test.p) (ha : 0 ≤ d.test.ap) (hδ : 0 ≤ δ)
    (hP : 0 ≤ P w.D) (hG : 0 ≤ G)
    (ht : total V = (level m (L.top i))^2 * total U + δ*(total U + sqLen y))
    (hl : L.top i = false → gain d.test V w.D v 1 ≤ oriented d.test w.D v +
      3/2*d.test.ap*sqLen v + 2*d.test.ap*total V + G) :
    L.p i * gain d.test V w.D v 1 + L.weight true i * d.gap (w.D+v) V ≤
      L.p i * oriented d.test w.D v +
      (8/5*d.test.ap)*(L.p i * sqLen v) +
      L.weight true i * (w.delta - d.test.ap*sqLen w.D/40 + d.test.p*m^2*total U) +
      ((d.test.p+2*d.test.ap)*δ)*(L.p i * (total U+sqLen y)) + L.p i * G := by
  have hy : 0 ≤ δ * (total U + sqLen y) :=
    mul_nonneg hδ (add_nonneg (total_nn _) (sqLen_nonneg _))
  have hv := mul_nonneg ha (sqLen_nonneg v)
  cases hb : L.top i
  · specialize hl hb
    simp only [Law.weight,hb,level,Bool.true_eq_false,Bool.false_eq_true,ite_false,zero_mul,zero_pow
      (by decide : 2 ≠ 0),zero_add,add_zero] at ht ⊢
    rw [ht] at hl
    rw [mul_left_comm _ (L.p i),mul_left_comm _ (L.p i) (total U+sqLen y),
      ← mul_add,← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (L.nn i)
    linarith only [hl,hv,mul_nonneg hp hy]
  · have ht' := top w V v 1 ha
    rw [show scaled 1 V = V by ext j l; simp [scaled],one_pow,mul_one,ht] at ht'
    simp only [Law.weight,hb,level,ite_true] at ht' ⊢
    rw [mul_left_comm (8/5*d.test.ap) (L.p i),
      mul_left_comm _ (L.p i) (total U+sqLen y)]
    simp only [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (L.nn i)
    linarith only [ht',hv,hP,hG,mul_nonneg ha hy]

set_option maxHeartbeats 650000 in
theorem softAverage (w : Optimum d P) (U : Factor n n) (V : L.J → Factor n n)
    (D : Space n) (Y : L.J → Space n) (G : L.J → ℝ)
    (hp : 0 ≤ d.test.p) (ha : 0 ≤ d.test.ap) (hδ : 0 ≤ δ)
    (hm : 1 < m) (ht : L.prob true = 1/m)
    (hP : 0 ≤ P w.D) (hG : ∀ i, 0 ≤ G i)
    (hc : ∀ j, ∑ i, L.p i * Y i j = 0)
    (hs : (∑ i, L.p i * sqLen (Y i)) ≤ (m-1)*total U)
    (hV : ∀ i, total (V i) = (level m (L.top i))^2 * total U + δ*(total U + sqLen (Y i)))
    (hl : ∀ i, L.top i = false → gain d.test (V i) w.D (D+Y i) 1 ≤
      oriented d.test w.D (D+Y i) + 3/2*d.test.ap*sqLen (D+Y i) + 2*d.test.ap*total (V i) + G i) :
    (∑ i, L.p i * gain d.test (V i) w.D (D + Y i) 1) +
      (∑ i, L.weight true i * d.gap (w.D + (D + Y i)) (V i)) ≤
      oriented d.test w.D D + (8/5)*d.test.ap*sqLen D +
      (d.test.p + 2*d.test.ap)*m*total U - 2*d.test.ap*total U +
      (w.delta - d.test.ap*sqLen w.D/40)/m +
      (d.test.p+2*d.test.ap)*δ*m*total U + ∑ i, L.p i * G i := by
  have h := sum_le_sum (s:=univ) fun i _ => softPoint w U (V i) (D+Y i) (Y i) i
    (G i) hp ha hδ hP (hG i) (hV i) (hl i)
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at h
  have ht' : ∑ i, L.weight true i = 1/m := ht
  have he : ∑ i, L.p i * (total U + sqLen (Y i)) ≤ m * total U := by
    simp only [mul_add,sum_add_distrib,← sum_mul,L.norm,one_mul]
    linarith only [hs]
  rw [centered_slope d.test w.D D Y hc,centered_sum D Y hc,ht'] at h
  have hm' := zero_lt_one.trans hm
  rw [mul_add (1/m),show 1/m*(d.test.p*m^2*total U) = d.test.p*m*total U by field_simp,
    one_div_mul_eq_div] at h
  have hδ' : 0 ≤ (d.test.p+2*d.test.ap)*δ := by positivity
  linarith only [h,mul_le_mul_of_nonneg_left he hδ',mul_le_mul_of_nonneg_left hs ha,
    mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hm.le)) (total_nn U)]

end Slicing.Exit
end
end

@[expose] public section

/-! # The lower exit with an additional covariance
A single trial vector treats the exceptional rows. The ordinary rows
contribute only the sum of the relative squared changes. The scalar
shift cancels the linear part of the objective at the trial center. -/
noncomputable section
namespace Slicing.Exit
open Finset StopLog
open Slicing.RealMove (Optimum objective_eq sqLen oriented eval response)
variable {n k : ℕ} {d : Slicing.Allowance n k} {P : Space n → ℝ}

private theorem sum_except (E : Finset (Fin k)) (f : Fin k → ℝ) :
    (∑ j : Fin E.card, f (E.equivFin.symm j).val) = ∑ j ∈ E, f j := by
  rw [← E.sum_attach f]
  exact Equiv.sum_comp E.equivFin.symm (fun j : E => f j.val)

private theorem soft_trial (t : LogTest n k) (V : Factor n n) (g : Fin k → ℝ)
    (E : Finset (Fin k)) :
    ∃ z : Space n, (∀ i, (z i)^2 ≤ power V i / 256) ∧
      (∑ j ∈ E, Real.log ((g j)^2 + variance V (t.normal j) + t.eps^2)) ≤
      (∑ j ∈ E, Real.log ((g j)^2 + (lin (t.normal j) z)^2 + t.eps^2)) +
        1345 * (E.card:ℝ) := by
  let s : LogTest n E.card := {
    normal := fun j => t.normal (E.equivFin.symm j).val
    value := fun j => g (E.equivFin.symm j).val
    slope := t.slope
    ap := t.ap
    p := t.p
    eps := t.eps
    eps_pos := t.eps_pos
    rad := t.rad
    cap := t.cap
    rad_nn := t.rad_nn
    cap_nn := t.cap_nn }
  obtain ⟨z,hz,h⟩ := RealMove.real_trial s 0 V
  refine ⟨z,fun i => by simpa [power] using hz i,?_⟩
  have eq : RealMove.full s 0 V =
      ∑ j ∈ E, Real.log ((g j)^2 + variance V (t.normal j) + t.eps^2) := by
    simp only [RealMove.full,eval,Frame.gram_quad,Pi.zero_apply,mul_zero,sum_const_zero,add_zero]
    exact sum_except E (fun j => Real.log ((g j)^2 + variance V (t.normal j) + t.eps^2))
  have eq' : RealMove.logs s z =
      ∑ j ∈ E, Real.log ((g j + lin (t.normal j) z)^2 + t.eps^2) :=
    sum_except E (fun j => Real.log ((g j + lin (t.normal j) z)^2 + t.eps^2))
  have hz' (j : Fin k) (_ : j ∈ E) :
      Real.log ((g j + lin (t.normal j) z)^2 + t.eps^2) ≤
      Real.log ((g j)^2 + (lin (t.normal j) z)^2 + t.eps^2) + 1 := by
    have he := t.eps_pos
    have hu := Real.log_le_log (by positivity : 0 < (g j + lin (t.normal j) z)^2 + t.eps^2)
      (show (g j + lin (t.normal j) z)^2 + t.eps^2 ≤
        ((g j)^2 + (lin (t.normal j) z)^2 + t.eps^2) * 2 by
        linarith only [sq_nonneg (g j - lin (t.normal j) z),sq_nonneg t.eps])
    rw [Real.log_mul (by positivity) (by norm_num)] at hu
    linarith only [hu,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hz'' := sum_le_sum hz'
  rw [eq,eq'] at h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hz''
  linarith only [h,hz'']

private theorem soft_reg {u g ε : ℝ} (hu : 0 ≤ u) (he : 0 < ε) :
    Real.log (g^2 + u + ε^2) ≤ Real.log (g^2 + ε^2) + 120 * (u / (g^2 + ε^2)) := by
  have hp : 0 < g^2 + ε^2 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos (show 0 < g^2 + u + ε^2 by positivity) hp)
  rw [Real.log_div (by positivity) hp.ne',show (g^2+u+ε^2)/(g^2+ε^2) = 1 + u/(g^2+ε^2)
    by field_simp; ring] at h
  linarith only [h,div_nonneg hu hp.le]

private theorem soft_mixed (t : LogTest n k) (V : Factor n n) (g : Fin k → ℝ)
    (E : Finset (Fin k)) (C : Space n → ℝ) :
    ∃ (z : Space n) (r : ℝ), (∀ i, (z i)^2 ≤ power V i / 256) ∧ |r| ≤ 1 ∧
      (∑ j, Real.log ((g j)^2 + variance V (t.normal j) + t.eps^2)) ≤
      (∑ j, Real.log ((g j + r * lin (t.normal j) z)^2 + t.eps^2)) -
      C z*r + 1400 * (E.card:ℝ) +
      120 * ∑ j ∈ univ \ E, (variance V (t.normal j) + (lin (t.normal j) z)^2) /
        ((g j)^2 + t.eps^2) := by
  obtain ⟨z,hz,h⟩ := soft_trial t V g E
  obtain ⟨r,hr,hr'⟩ := exists_mixed_log_shift g (fun j => lin (t.normal j) z) E (C z) t.eps_pos
  refine ⟨z,r,hz,hr,?_⟩
  have ho := sum_le_sum (s := univ \ E) fun j _ =>
    soft_reg (g := g j) (variance_nn V (t.normal j)) t.eps_pos
  rw [sum_add_distrib,← mul_sum] at ho
  rw [← sum_sdiff (subset_univ E)]
  simp_rw [add_div (variance V _),sum_add_distrib]
  linarith only [h,hr',ho,Nat.cast_nonneg (α:=ℝ) E.card]

private theorem soft_move (w : Optimum d P) (v z : Space n) {r : ℝ}
    (h : ∀ i, |(w.D + v + r • z) i| ≤ d.test.rad)
    (hP : P (w.D + v + r • z) ≤ P w.D) :
    (∑ j, Real.log ((StopLog.center d.test (w.D+v) j +
      r * lin (d.test.normal j) z)^2 + d.test.eps^2)) -
    oriented d.test (w.D+v) z*r - RealMove.logs d.test w.D ≤
      oriented d.test w.D v + 3/2*d.test.ap*sqLen v + 3/2*d.test.ap*sqLen z*r^2 := by
  have eq : RealMove.logs d.test (w.D+v+r • z) =
      ∑ j, Real.log ((StopLog.center d.test (w.D+v) j +
        r * lin (d.test.normal j) z)^2 + d.test.eps^2) := by
    exact sum_congr rfl fun j _ => congrArg (fun y => Real.log (y^2+d.test.eps^2))
      (RealMove.shift_eval d.test (w.D+v) z r j)
  have h₁ := w.maximal _ h
  rw [objective_eq,objective_eq,eq] at h₁
  have h₂ := RealMove.shift_price d.test w.D v 1
  rw [one_smul,mul_one,one_pow,mul_one] at h₂
  linarith only [h₁,h₂,RealMove.shift_price d.test (w.D+v) z r,hP]

/-- Comparison at the lower exit in the presence of a smoothing covariance.
The trial point is chosen once for all the rows, including the rows in E. -/
theorem soft_bottom (w : Optimum d P) (V : Factor n n) (v : Space n)
    (E : Finset (Fin k)) {R : ℝ} (ha : 0 ≤ d.test.ap)
    (hR : ∀ z : Space n, (∀ i, (z i)^2 ≤ power V i / 256) →
      (∑ j ∈ univ \ E, (variance V (d.test.normal j) + (lin (d.test.normal j) z)^2) /
        ((StopLog.center d.test (w.D+v) j)^2 + d.test.eps^2)) ≤ R)
    (hbox : ∀ z : Space n, (∀ i, (z i)^2 ≤ power V i / 256) → ∀ r : ℝ, |r| ≤ 1 →
      (∀ i, |(w.D + v + r • z) i| ≤ d.test.rad) ∧ P (w.D + v + r • z) ≤ P w.D) :
    gain d.test V w.D v 1 ≤ oriented d.test w.D v + 3/2*d.test.ap*sqLen v +
      2*d.test.ap*total V + 1400 * (E.card:ℝ) + 120*R := by
  obtain ⟨z,r,hz,hr,h⟩ := soft_mixed d.test V
    (StopLog.center d.test (w.D+v)) E (oriented d.test (w.D+v))
  obtain ⟨hh,hp⟩ := hbox z hz r hr
  have h₁ := soft_move w v z hh hp
  have hz' : sqLen z ≤ total V / 256 := by
    rw [total,sum_div]
    exact sum_le_sum fun i _ => hz i
  have hr' : r^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hr 2
  have h₂ : 3/2*d.test.ap*sqLen z*r^2 ≤ 2*d.test.ap*total V := by
    have hnn := RealMove.sqLen_nonneg z
    apply (mul_le_of_le_one_right (by positivity) hr').trans
    linarith only [mul_le_mul_of_nonneg_left hz' ha,mul_nonneg ha (total_nn V)]
  have eq : logs V d.test.normal (StopLog.center d.test w.D) d.test.eps v 1 =
      ∑ j, Real.log ((StopLog.center d.test (w.D+v) j)^2 +
        variance V (d.test.normal j) + d.test.eps^2) := by
    refine sum_congr rfl fun j _ => ?_
    simp only [row,scoreSq,StopLog.center,one_pow,one_mul,lin,Pi.add_apply,
      mul_add,sum_add_distrib,add_assoc]
  rw [gain,eq]
  linarith only [h,h₁,h₂,hR z hz]

end Slicing.Exit
end
end

@[expose] public section

/-! # Lower exit for a free covariance block

Compare the smoothing covariance and the rank-one trial covariance separately
against the optimizing Gram matrix. The exceptional rows are precisely where
the initial denominator need not remain valid after the displacement.
-/

noncomputable section
namespace Slicing.Exit
open Finset StopLog Slicing.Frame
open Slicing.RealMove (Optimum sqLen oriented regular reg_pos)
variable {n k : ℕ} {d : Slicing.Allowance n k} {P : Space n → ℝ}

private theorem soft_denom (x : LogTest n k) (U : Factor n n) (a : Space n) (j : Fin k) :
    regular x a j + quad (gram U) (x.normal j) =
      scoreSq U (x.normal j) (StopLog.center x a j) x.eps 0 1 := by
  simp only [regular,RealMove.eval,gram_quad,scoreSq,StopLog.center,lin,variance,
    Pi.zero_apply,mul_zero,sum_const_zero,add_zero,one_pow,one_mul]
  ring

theorem soft_response (x : LogTest n k) (U V : Factor n n) (a z : Space n)
    {D : Space n} {ω η : ℝ} (hU : feasible D (gram U))
    (hmax : ∀ Q, feasible D Q →
      Frame.objective x.normal (regular x a) ω Q ≤
        Frame.objective x.normal (regular x a) ω (gram U))
    (hω : 0 ≤ ω) (hη : 0 < η)
    (hV : ∀ i, power V i ≤ η * power U i) (hz : ∀ i, (z i)^2 ≤ power V i / 256) :
    (∑ j, (variance V (x.normal j) + (lin (x.normal j) z)^2) /
      scoreSq U (x.normal j) (StopLog.center x a j) x.eps 0 1) ≤
    2 * η * ∑ j, variance U (x.normal j) /
      scoreSq U (x.normal j) (StopLog.center x a j) x.eps 0 1 := by
  have h₁ := Frame.scaled (reg_pos x a) hω hU hmax (gram_psd V) hη (fun i => by
    rw [gram_diag,gram_diag]
    exact hV i)
  have hp : (Matrix.vecMulVec z z).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star z
  have h₂ := Frame.scaled (reg_pos x a) hω hU hmax hp hη (fun i => by
    rw [gram_diag,Matrix.vecMulVec_apply,← sq]
    have hv : 0 ≤ power V i := sum_nonneg fun _ _ => sq_nonneg _
    exact (hz i).trans ((show power V i / 256 ≤ power V i by linarith only [hv]).trans (hV i)))
  simp only [Frame.pairing,soft_denom] at h₁ h₂
  simp only [outer_quad,gram_quad] at h₁ h₂
  simp only [add_div,sum_add_distrib,variance,lin]
  simp only [dotProduct] at h₂
  linarith only [h₁,h₂]

theorem soft_lower (w : Optimum d P) (U V : Factor n n) (H Y : Space n)
    (E : Finset (Fin k)) {D : Space n} {ω M δ s : ℝ} (ha : 0 ≤ d.test.ap)
    (hU : feasible D (gram U))
    (hmax : ∀ Q, feasible D Q →
      Frame.objective d.test.normal (regular d.test (w.D+H)) ω Q ≤
        Frame.objective d.test.normal (regular d.test (w.D+H)) ω (gram U))
    (hω : 0 ≤ ω) (hM : 0 ≤ M) (hδ : 0 < δ) (hs : 0 < s)
    (hV : ∀ i, power V i ≤ δ*(1+M)*power U i)
    (hE : ∀ j ∉ E, s^2 * scoreSq U (d.test.normal j)
        (StopLog.center d.test (w.D+H) j) d.test.eps 0 1 ≤
      (StopLog.center d.test (w.D+(H+Y)) j)^2 + d.test.eps^2)
    (hbox : ∀ z : Space n, (∀ i, (z i)^2 ≤ power V i / 256) → ∀ r : ℝ, |r| ≤ 1 →
      (∀ i, |(w.D + (H+Y) + r • z) i| ≤ d.test.rad) ∧
        P (w.D + (H+Y) + r • z) ≤ P w.D) :
    gain d.test V w.D (H+Y) 1 ≤ oriented d.test w.D (H+Y) + 3/2*d.test.ap*sqLen (H+Y) +
      2*d.test.ap*total V + 1400 * (E.card:ℝ) +
      120 * (2*δ*(1+M)/s^2 * ∑ j, variance U (d.test.normal j) /
        scoreSq U (d.test.normal j) (StopLog.center d.test (w.D+H) j) d.test.eps 0 1) := by
  refine soft_bottom w V (H+Y) E ha (fun z hz => ?_) hbox
  have h := soft_response d.test U V (w.D+H) z hU hmax hω
    (show 0 < δ*(1+M) by positivity) hV hz
  let g (j : Fin k) := scoreSq U (d.test.normal j)
    (StopLog.center d.test (w.D+H) j) d.test.eps 0 1
  let f (j : Fin k) := variance V (d.test.normal j) + (lin (d.test.normal j) z)^2
  have hg (j : Fin k) : 0 < g j := score_pos U _ _ d.test.eps_pos _ _
  have hf (j : Fin k) : 0 ≤ f j := add_nonneg (variance_nn _ _) (sq_nonneg _)
  calc
    _ ≤ ∑ j ∈ univ \ E, f j / (s^2 * g j) :=
      sum_le_sum fun j hj => div_le_div_of_nonneg_left (hf j)
        (mul_pos (sq_pos_of_pos hs) (hg j)) (hE j (mem_sdiff.mp hj).2)
    _ ≤ ∑ j, f j / (s^2 * g j) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun j _ _ => div_nonneg (hf j) (mul_nonneg (sq_nonneg _) (hg j).le)
    _ = (∑ j, f j / g j) / s^2 := by
      rw [sum_div]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := (div_le_div_of_nonneg_right h (sq_nonneg s)).trans_eq (by ring)

end Slicing.Exit
end
end

@[expose] public section

/-! # Upper comparison on the second input

Both exits use the same regularized covariance. The lower exit uses
the small-coordinate trial box and the tail count, while the upper
exit contributes its full admissible gap to the left side.
-/
noncomputable section
namespace Slicing.Manuscript.FirstStep.SecondLaw
open Finset RealMove StopLog Slicing.Frame
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K : ℝ} {u : s.Movement K}
variable {D d : Space n} {U : Factor n n} {m R τ ω δ : ℝ} (Q : s.SecondLaw u D U m R τ)

private theorem average_error (ht : 0 < τ) :
    (∑ i, Q.q.p i * (1400 * ((Q.bad i).card : ℝ) +
      120 * (2*δ*(1+(2*R*m)^2)/(τ^3/2)^2 * (s.budget K/672)))) ≤
      (1400*(262144*τ + 16*Real.exp (-R)*m^2/(τ^3/2)^2) +
        120*(2*δ*(1+(2*R*m)^2)/(τ^3/2)^2))*(s.budget K/672) := by
  simp only [mul_add (Q.q.p _),mul_left_comm (Q.q.p _) 1400,sum_add_distrib,
    ← mul_sum,← sum_mul,Q.q.norm,one_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (Q.bad_count ht) (by norm_num : (0:ℝ) ≤ 1400))
    le_rfl).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem upper (hK : 0 ≤ K) (hω : 0 ≤ ω) (hf : feasible d (gram U))
    (hmax : ∀ S, feasible d S →
      Frame.objective s.d.test.normal (regular s.d.test (u.w.D+D)) ω S ≤
        Frame.objective s.d.test.normal (regular s.d.test (u.w.D+D)) ω (gram U))
    (hm : 1 < m) (ht : 0 < τ) (hδ : 0 < δ)
    (hD : ∀ j ∈ u.w.large, D j = 0) (hU : ∀ j ∈ u.w.large, power U j = 0)
    (hbox : ∀ j, |D j| + (2*R*m + Real.sqrt (δ*(1+(2*R*m)^2))) * Real.sqrt (power U j) ≤
      5*s.d.test.rad/8)
    (hcap : ∀ j, (m^2+δ*(1+(2*R*m)^2))*power U j ≤ s.d.test.cap) :
    ∃ V : Q.q.J → Factor n n,
      (∀ i v, variance (V i) v = (Exit.level m (Q.q.top i))^2 * variance U v +
        δ * (variance U v + (lin v (Q.Y i))^2)) ∧
      (∀ i, s.d.test.admissible (u.w.D+(D+Q.Y i)) (V i)) ∧
      0 ≤ (∑ i, Q.q.weight true i * s.d.gap (u.w.D + (D + Q.Y i)) (V i)) ∧
      (∑ i, Q.q.p i * Exit.gain s.d.test (V i) u.w.D (D + Q.Y i) 1) +
        (∑ i, Q.q.weight true i * s.d.gap (u.w.D + (D + Q.Y i)) (V i)) ≤
      oriented s.d.test u.w.D D + (8/5)*s.d.test.ap*sqLen D +
      (s.d.test.p + 2*s.d.test.ap)*m*total U - 2*s.d.test.ap*total U +
      (u.w.delta - s.d.test.ap*sqLen u.w.D/40)/m +
      (s.d.test.p+2*s.d.test.ap)*δ*m*total U +
      (1400*(262144*τ + 16*Real.exp (-R)*m^2/(τ^3/2)^2) +
        120*(2*δ*(1+(2*R*m)^2)/(τ^3/2)^2))*(s.budget K/672) := by
  choose V hv htr hvar using fun i : Q.q.J =>
    Exit.softFactor U (Q.Y i) (sq_nonneg (Exit.level m (Q.q.top i))) hδ.le
  have had (i) : s.d.test.admissible (u.w.D+(D+Q.Y i)) (V i) := by
    intro j
    refine ⟨?_,?_⟩
    · have h := Q.in_box hK hD hU hbox i 0 (fun j => by simp only [Pi.zero_apply,abs_zero]; positivity)
      simpa only [add_zero] using h.1 j
    · change power (V i) j ≤ _
      rw [hv]
      apply le_trans _ (hcap j)
      rw [add_mul]
      have hl : (Exit.level m (Q.q.top i))^2 ≤ m^2 := by
        cases Q.q.top i <;> simp [Exit.level,sq_nonneg]
      exact add_le_add (mul_le_mul_of_nonneg_right hl
        (show 0 ≤ power U j from sum_nonneg fun _ _ => sq_nonneg _)) (Q.soft_power hδ.le i j)
  refine ⟨V,hvar,had,sum_nonneg (fun i _ => mul_nonneg
    (Exit.weight_nonneg _ _ _) (s.d.gap_nonneg (had i))),?_⟩
  have hp : 0 ≤ s.d.test.p := mul_nonneg (by norm_num) s.q.f.o.large.price_pos.le
  have ha : 0 ≤ s.d.test.ap := div_nonneg hp (by norm_num)
  have hb := (s.budget_pos hK).le
  let G (i : Q.q.J) := 1400 * ((Q.bad i).card : ℝ) +
    120 * (2*δ*(1+(2*R*m)^2)/(τ^3/2)^2 * (s.budget K/672))
  refine (Exit.softAverage u.w U V D Q.Y G hp ha hδ.le hm Q.top
    (radial_nonneg hb (by norm_num) _) (fun i => by unfold G; positivity)
    Q.centered Q.energy htr ?_).trans (add_le_add le_rfl (Q.average_error (δ:=δ) ht))
  intro i hi
  have hV (j : Fin n) : power (V i) j ≤ δ*(1+(2*R*m)^2)*power U j := by
    rw [hv,hi]
    simpa only [Exit.level,Bool.false_eq_true,ite_false,zero_pow (by decide : 2 ≠ 0),
      zero_mul,zero_add] using Q.soft_power hδ.le i j
  have h := Exit.soft_lower u.w U (V i) D (Q.Y i) (Q.bad i)
    ha hf hmax hω (sq_nonneg (2*R*m)) hδ (show 0 < τ^3/2 by positivity)
    hV (fun _ hj => Q.not_bad hi hj) (Q.trial_box hK hδ.le hD hU hbox i hV)
  unfold G
  rw [← add_assoc]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (s.second_rates u hK D U) (by positivity)) (by norm_num)))

end Slicing.Manuscript.FirstStep.SecondLaw
end
end

@[expose] public section

/-! Transfer from the maximizing free covariance to an arbitrary test
under the same diagonal bounds. -/
noncomputable section
namespace Slicing.Manuscript.FirstStep
open Finset RealMove StopLog Slicing.Frame
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K : ℝ} {u : s.Movement K}
  {m R τ δ α : ℝ} {D d : Space n} {U : Factor n n}

theorem priced_gain (x : LogTest n k) (z D : Space n) (U : Factor n n) (ω : ℝ) :
    Exit.gain x U z D 1 - ω * total U =
      Frame.objective x.normal (regular x (z+D)) ω (gram U) - RealMove.logs x z := by
  have eq : StopLog.logs U x.normal (StopLog.center x z) x.eps D 1 =
      (∑ j, Real.log (regular x (z+D) j + quad (gram U) (x.normal j))) := by
    refine sum_congr rfl fun j _ => ?_
    simp only [row,scoreSq,StopLog.center,regular,eval,lin,Pi.add_apply,mul_add,
      sum_add_distrib,one_pow,one_mul,gram_quad,variance]
    congr 1
    ring
  rw [Exit.gain,eq,Frame.objective,gram_trace]
  unfold total power
  ring

def stripPrice (x : LogTest n k) (m δ : ℝ) :=
  (x.p+2*x.ap)*m*(1+δ)-2*x.ap

theorem stripPrice_nn (x : LogTest n k) (hp : 0 ≤ x.p) (ha : 0 ≤ x.ap)
    (hm : 1 < m) (hδ : 0 < δ) : 0 ≤ stripPrice x m δ := by
  unfold stripPrice
  exact sub_nonneg.mpr ((le_add_of_nonneg_left hp).trans
    ((le_mul_of_one_le_right (by positivity) hm.le).trans
      (le_mul_of_one_le_right (by have := zero_lt_one.trans hm; positivity) (by linarith))))

def capTest (x : LogTest n k) (D d : Space n) (L : Finset (Fin n)) (m R δ : ℝ) : Prop :=
  (∀ i, 0 ≤ d i) ∧ (∀ i ∈ L, D i = 0 ∧ d i = 0) ∧
  (∀ i, |D i| + (2*R*m + Real.sqrt (δ*(1+(2*R*m)^2))) * Real.sqrt (d i) ≤ 5*x.rad/8) ∧
  (∀ i, (m^2+δ*(1+(2*R*m)^2))*d i ≤ x.cap)

theorem capTest.of_feasible {x : LogTest n k} {L : Finset (Fin n)}
    (h : capTest x D d L m R δ) (hU : feasible d (gram U))
    (hm : 1 < m) (hR : 0 < R) (hδ : 0 < δ) :
    capTest x D (power U) L m R δ := by
  have hp (i) : 0 ≤ power U i := sum_nonneg fun _ _ => sq_nonneg _
  have hu (i) : power U i ≤ d i := by simpa only [gram_diag,power] using hU.2 i
  have := zero_lt_one.trans hm
  refine ⟨hp,fun i hi => ⟨(h.2.1 i hi).1, le_antisymm ((hu i).trans_eq (h.2.1 i hi).2) (hp i)⟩,
    fun i => le_trans ?_ (h.2.2.1 i),fun i => le_trans ?_ (h.2.2.2 i)⟩
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hu i)) (by positivity))
  · exact mul_le_mul_of_nonneg_left (hu i) (by positivity)

end Slicing.Manuscript.FirstStep
end
end

@[expose] public section

/-! # Numerical smoothing parameters for the second step -/
noncomputable section
namespace Slicing.Manuscript.FirstStep.SecondLaw
open Slicing.Exit
set_option exponentiation.threshold 5000
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def upperError (m R τ δ : ℝ) :=
  1400*(262144*τ + 16*Real.exp (-R)*m^2/(τ^3/2)^2) +
    120*(2*δ*(1+(2*R*m)^2)/(τ^3/2)^2)

private theorem exp_bound : (10:ℝ)^500 ≤ Real.exp 4096 := by
  have h : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 4096
  rw [← Real.exp_nat_mul, mul_one, Nat.cast_ofNat] at hp
  exact le_trans (by norm_num : (10:ℝ)^500 ≤ 2^4096) hp

theorem second_numbers {m : ℝ} (hm : m^2 ≤ 4) :
    upperError m 4096 (1/10^30) (1/10^300) +
      lowerError m 4096 (1/10^30) (1/10^300) (1/10^220) ≤ 1/10^14 := by
  have he : Real.exp (-4096) ≤ 1/10^500 := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by positivity) exp_bound
  have ht : tailWeight (1/10^300) ≤ 4096 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    exact le_trans (by norm_num) exp_bound
  unfold upperError lowerError softCoeff errCoeff
  rw [mul_pow (2*4096:ℝ) m]
  have hn : 0 ≤ tailWeight (1/10^300) := tailWeight_nn (by norm_num) (by norm_num)
  calc
    _ ≤ (1400*(262144*(1/10^30) + 16*(1/10^500)*4 / ((1/10^30)^3/2)^2) +
        120*(2*(1/10^300)*(1+(2*4096)^2*4) / ((1/10^30)^3/2)^2) +
        (30*(1/10^220)/((1/10^30)^3/2)^2 + 4096*(262144*(1/10^30)) +
          (3*(1+1/(1/10^220))+4096)/((1/10^30)^3/2)^2 * (16*(1/10^500)*4)) : ℝ) := by
      gcongr
    _ ≤ _ := by norm_num

end Slicing.Manuscript.FirstStep.SecondLaw
end
end

@[expose] public section

/-! The phase-one comparison at the second input, for every prescribed
free-block covariance. The order of the quantifiers fixes the move and
its linear functional before any of the tests. -/
noncomputable section
namespace Slicing.Manuscript.FirstStep
open Finset RealMove StopLog Slicing.Frame SecondLaw
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K : ℝ} (u : s.Movement K)
  {m R τ δ α : ℝ} {D d : Space n} {U : Factor n n}

set_option maxHeartbeats 1000000 in
theorem compare_free (hK : 0 ≤ K) (hm : 1 < m) (hm' : m ≤ 2) (hR : 0 < R)
    (ht : 0 < δ) (ht' : δ ≤ 1) (htau : 0 < τ) (htau' : τ ≤ 1/8) (ha : 0 < α)
    (hc : capTest s.d.test D d u.w.large m R δ) (hU : feasible d (gram U)) :
    Exit.gain s.d.test U u.w.D D 1 - stripPrice s.d.test m δ * total U ≤
      oriented s.d.test u.w.D D + (8/5)*s.d.test.ap*sqLen D +
      (u.w.delta - s.d.test.ap*sqLen u.w.D/40)/m +
      (upperError m R τ δ + lowerError m R τ δ α)*(s.budget K/672) := by
  let ω := stripPrice s.d.test m δ
  have hω : 0 ≤ ω := stripPrice_nn _ (mul_nonneg (by norm_num) s.q.f.o.large.price_pos.le)
    (div_nonneg (mul_nonneg (by norm_num) s.q.f.o.large.price_pos.le) (by norm_num)) hm ht
  obtain ⟨W,hW,hmax,⟨Q⟩⟩ := s.second_law u hK D hω hc.1 hm hm' hR htau htau'
  have hw := hc.of_feasible hW hm hR ht
  obtain ⟨V,hv,_,hg,hu⟩ := Q.upper hK hω hW hmax hm htau ht
    (fun i hi => (hw.2.1 i hi).1) (fun i hi => (hw.2.1 i hi).2) hw.2.2.1 hw.2.2.2
  have hl := Q.lower V hK hm hm' ht ht' htau htau' ha hv
  have hop : Exit.gain s.d.test U u.w.D D 1 - ω*total U ≤
      Exit.gain s.d.test W u.w.D D 1 - ω*total W := by
    rw [priced_gain,priced_gain]
    exact sub_le_sub (hmax _ hU) le_rfl
  refine hop.trans ?_
  unfold ω stripPrice upperError
  linarith only [hu,hg,hl]

end Slicing.Manuscript.FirstStep
end
end

@[expose] public section

/-! The phase-one comparison at the second input, for every prescribed
free-block covariance. The order of the quantifiers fixes the move and
its linear functional before any of the tests. -/
noncomputable section
namespace Slicing.Manuscript.FirstStep
open Finset RealMove StopLog Slicing.Frame SecondLaw
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K : ℝ} (u : s.Movement K)
  {D : Space n} {U : Factor n n}

set_option exponentiation.threshold 500 in
private theorem caps (hc : c.cR ≤ 1/10^15)
    (hs : ∀ i ∈ u.w.large, D i = 0 ∧ power U i = 0)
    (hD : ∀ i, |D i| ≤ (11/20)*s.d.test.rad)
    (hU : ∀ i, power U i ≤ s.d.test.cap/4) :
    capTest s.d.test D (power U) u.w.large (39/20) 4096 (1/10^300) := by
  have hp (i) : 0 ≤ power U i := sum_nonneg fun _ _ => sq_nonneg _
  have he : (1:ℝ)/10^300 ≤ 1/10^12 := by norm_num
  have hq : (1:ℝ)/10^300 * (1+(2*4096*(39/20))^2) ≤ 1/100 :=
    (mul_le_mul_of_nonneg_right he (by positivity)).trans (by norm_num)
  refine ⟨hp,hs,fun i => ?_,fun i => ?_⟩
  · have hv : power U i ≤ 1/10^14 := by
      change ∀ i, power U i ≤ c.cR/4/4 at hU
      linarith only [hU i,hc]
    have hv' : Real.sqrt (power U i) ≤ 1/10^7 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by convert hv using 1; norm_num⟩
    have hh : Real.sqrt ((1:ℝ)/10^300 * (1+(2*4096*(39/20))^2)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith only [hq]⟩
    exact (add_le_add (hD i) (mul_le_mul (add_le_add le_rfl hh) hv' (by positivity)
      (by norm_num))).trans (by change (11/20)*((1.04:ℝ)/18) + _ ≤ 5*(1.04/18)/8; norm_num)
  · have h : (39/20:ℝ)^2 + 1/10^300*(1+(2*4096*(39/20))^2) ≤ 4 := by linarith only [hq]
    exact (mul_le_mul_of_nonneg_right h (hp i)).trans (by linarith only [hU i])


set_option exponentiation.threshold 500 in
private theorem price_aux {p : ℝ} (hp : 0 ≤ p) :
    (p+2*(p/104))*(39/20)*(1+1/10^300) - 2*(p/104) ≤ (199/100)*p := by
  have he : (1:ℝ)/10^300 ≤ 1/10^6 := one_div_le_one_div_of_le (by norm_num)
    (pow_le_pow_right₀ (by norm_num) (by decide))
  linarith only [hp,mul_le_mul_of_nonneg_left he hp]

set_option exponentiation.threshold 500 in
/-- Numerical form of (27) for the free covariance, with the common
linear form and with the negative displacement term retained. -/
theorem second_test (hc : c.cR ≤ 1/10^15) (hK : 0 ≤ K)
    (hs : ∀ i ∈ u.w.large, D i = 0 ∧ power U i = 0)
    (hD : ∀ i, |D i| ≤ (11/20)*s.d.test.rad)
    (hU : ∀ i, power U i ≤ s.d.test.cap/4) :
    Exit.gain s.d.test U u.w.D D 1 ≤
      oriented s.d.test u.w.D D + (8/5)*s.d.test.ap*sqLen D +
      (199/100)*s.d.test.p*total U +
      (s.d.joint - s.d.test.ap*sqLen u.w.D/40)/(39/20) +
      s.budget K/10^14 := by
  have hf : feasible (power U) (gram U) := ⟨gram_psd U,fun i => (gram_diag U i).le⟩
  have h := compare_free u hK (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by norm_num)
    (by positivity : (0:ℝ) < 1/10^30) (by norm_num)
    (by positivity : (0:ℝ) < 1/10^220) (caps u hc hs hD hU) hf
  have hp : stripPrice s.d.test (39/20) (1/10^300) ≤ (199/100)*s.d.test.p :=
    price_aux (mul_nonneg (by norm_num) s.q.f.o.large.price_pos.le)
  have hn := second_numbers (by norm_num : (39/20:ℝ)^2 ≤ 4)
  have hb := s.budget_pos hK
  linarith only [h,u.delta,hb,mul_le_mul_of_nonneg_right hp (total_nn U),
    mul_le_mul_of_nonneg_right hn (show 0 ≤ s.budget K/672 by positivity)]

end Slicing.Manuscript.FirstStep
end
end
