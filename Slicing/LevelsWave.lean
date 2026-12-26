module

public import Slicing.LevelsDyadic

@[expose] public section

/-! # A harmonic majorant for the late steps of §6

The symmetric increase of the penalty Φ has to be compared to H(t)
on the entire lower boundary. At each dyadic scale r, the harmonic wave
2r(1−exp(−πy/(2r))cos(πs/(2r))) dominates |s| on the bottom annulus
r ≤ |s| ≤ 2r. At the center it contributes at most π. -/
noncomputable section
namespace Slicing.Strip
open Slicing.RealMove Slicing.StopLog Finset Real

def wave (r s y : ℝ) := 2*r * (1 - exp (-(π/(2*r))*y) * cos (π/(2*r)*s))

private theorem cosine_second (s k : ℝ) :
    Second (fun t => cos (s+t*k)) (-cos s * k^2) := by
  have h (t : ℝ) : HasDerivAt (fun u => s+u*k) k t := by
    simpa using ((hasDerivAt_id' t).mul_const k).const_add s
  refine ⟨fun t => -sin (s+t*k)*k,fun t => (h t).cos,?_⟩
  simpa [sq,mul_assoc] using (h 0).sin.neg.mul_const k

private theorem product_trace (k : ℝ) (x : Space 1) (y : ℝ) :
    Trace line x y (fun z t => exp (-k*t) * cos (k*z 0)) 0 := by
  have hv := Second.mul (cos (k*x 0)) (Second.exp (-k*y) (-k))
  have hw := Second.mul (exp (-k*y)) (cosine_second (k*x 0) k)
  have he : (fun t => exp (-k*(y+t)) * cos (k*x 0)) =
      fun t => cos (k*x 0) * exp (-k*y+t*(-k)) := by
    funext t
    rw [mul_comm (exp _), mul_add, mul_comm (-k) t]
  have hf (l : Fin 1) : (fun t => exp (-k*y) * cos (k*dir line x l t 0)) =
      fun t => exp (-k*y) * cos (k*x 0+t*k) := by
    funext t
    simp [dir,line,mul_add,mul_comm k t]
  rw [← he] at hv
  exact ⟨_,_,hv,fun l => (hf l).symm ▸ hw,by rw [Fin.sum_univ_one]; ring⟩

theorem wave_trace (r : ℝ) (x : Space 1) (y : ℝ) :
    Trace line x y (fun z t => wave r (z 0) t) 0 := by
  simpa only [wave,sub_zero,mul_zero] using
    (((Trace.const 1).sub (product_trace (π/(2*r)) x y)).mul (2*r))

theorem wave_nonneg {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y) (s : ℝ) :
    0 ≤ wave r s y := by
  apply mul_nonneg (by positivity : 0 ≤ 2*r)
  apply sub_nonneg.mpr
  have hn := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (show 0 ≤ π/(2*r) by positivity)) hy
  exact (mul_le_of_le_one_right (exp_pos _).le (cos_le_one _)).trans
    (exp_le_one_iff.mpr hn)

theorem wave_center {r : ℝ} (hr : 0 < r) : wave r 0 1 ≤ π := by
  rw [wave,mul_zero,cos_zero,mul_one,mul_one]
  have hh : 1 - exp (-(π/(2*r))) ≤ π/(2*r) := by
    linarith only [add_one_le_exp (-(π/(2*r)))]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*r)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

theorem wave_bottom {r s : ℝ} (hr : 0 < r) (hs : r ≤ |s|) (hs' : |s| ≤ 2*r) :
    |s| ≤ wave r s 0 := by
  have hp : 0 < π/(2*r) := by positivity
  have h₁ : π/2 ≤ |π/(2*r)*s| := by
    rw [abs_mul,abs_of_pos hp]
    exact le_trans (by field_simp; exact le_rfl : π/2 ≤ π/(2*r)*r)
      (mul_le_mul_of_nonneg_left hs hp.le)
  have h₂ : |π/(2*r)*s| ≤ π := by
    rw [abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hs' hp.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  have h := cos_le_cos_of_nonneg_of_le_pi (by positivity) h₂ h₁
  rw [cos_abs,cos_pi_div_two] at h
  rw [wave,mul_zero,exp_zero,one_mul]
  exact hs'.trans (le_mul_of_one_le_right (by positivity) (by linarith only [h]))

def envelope (m s y : ℝ) := 1 + ∑ r : ↥(dyadicLevels m), wave r s y

def waveFactor (m : ℝ) := 1 + (2*Real.log m+2)*π

theorem waveFactor_mono {m m' : ℝ} (hm : 0 < m) (hle : m ≤ m') :
    waveFactor m ≤ waveFactor m' := by
  unfold waveFactor
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hm hle)
      (by norm_num)) le_rfl) pi_pos.le)

theorem envelope_trace (m : ℝ) (x : Space 1) (y : ℝ) :
    Trace line x y (fun z t => envelope m (z 0) t) 0 := by
  simpa only [envelope,sum_const_zero,add_zero] using (Trace.const 1).add
    (Trace.sum (f := fun r : ↥(dyadicLevels m) => fun z t => wave r (z 0) t)
      (c := fun _ => 0) (fun r => wave_trace r x y))

theorem envelope_continuous (m : ℝ) :
    Continuous (fun p : Space 1 × ℝ => envelope m (p.1 0) p.2) := by
  unfold envelope wave
  fun_prop

theorem envelope_one {m y : ℝ} (hm : 1 ≤ m) (hy : 0 ≤ y) (s : ℝ) :
    1 ≤ envelope m s y :=
  le_add_of_nonneg_right (sum_nonneg (fun r _ =>
    wave_nonneg (zero_lt_one.trans_le (dyadic_bounds hm r.property).1) hy s))

theorem envelope_bottom {m s : ℝ} (hm : 1 ≤ m) (hs : |s| ≤ m) :
    max 1 |s| ≤ envelope m s 0 := by
  have he := envelope_one hm le_rfl s
  apply max_le he
  rcases le_total |s| 1 with h | h
  · exact h.trans he
  obtain ⟨i,hi,hj⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ) < 2)
  rw [pow_succ'] at hj
  let r : ↥(dyadicLevels m) := ⟨(2:ℝ)^i,(dyadic_mem hm).mpr
    (Or.inr ⟨i,rfl,hi.trans hs⟩)⟩
  have hh : |s| ≤ wave r s 0 := wave_bottom (by change 0 < (2:ℝ)^i; positivity) hi hj.le
  refine hh.trans ((single_le_sum (f := fun x : ↥(dyadicLevels m) => wave x s 0)
    (fun x _ => wave_nonneg (zero_lt_one.trans_le (dyadic_bounds hm x.property).1)
      le_rfl s) (mem_univ r)).trans ?_)
  exact le_add_of_nonneg_left zero_le_one

theorem envelope_center {m : ℝ} (hm : 1 ≤ m) : envelope m 0 1 ≤ waveFactor m := by
  unfold envelope waveFactor
  apply add_le_add le_rfl
  refine (sum_le_sum (g := fun _ => π) (fun r _ =>
    wave_center (zero_lt_one.trans_le (dyadic_bounds hm r.property).1))).trans ?_
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (dyadic_card hm) pi_pos.le

theorem estimate_wave (F : ℝ → ℝ → ℝ) {B K m : ℝ} (hm : 1 ≤ m)
    (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hc : Continuous (fun p : Space 1 × ℝ => F (p.1 0) p.2))
    (ht : ∀ x y, |x 0| ≤ m → 0 ≤ y → y ≤ m →
      ∃ L, Trace line x y (fun z t => F (z 0) t) L ∧ 0 ≤ L)
    (hlo : ∀ s, |s| ≤ m → F s 0 ≤ K*max 1 |s|)
    (hbd : ∀ s y, |s| ≤ m → 0 ≤ y → y ≤ m → F s y ≤ B) :
    F 0 1 ≤ K*waveFactor m + 4*B/m := by
  have h : F 0 1 - K*envelope m 0 1 ≤ 0 + 4*B/m := by
    apply estimate (fun s y => F s y - K*envelope m s y) hm hB
      (hc.sub (continuous_const.mul (envelope_continuous m)))
    · intro x y hx hy hy'
      obtain ⟨L,hL,hn⟩ := ht x y hx hy hy'
      exact ⟨_,hL.sub ((envelope_trace m x y).mul K),by simpa using hn⟩
    · intro s hs
      exact sub_nonpos.mpr ((hlo s hs).trans
        (mul_le_mul_of_nonneg_left (envelope_bottom hm hs) hK))
    · intro s y hs hy hy' _
      have he := mul_nonneg hK (zero_le_one.trans (envelope_one hm hy s))
      exact (sub_le_self _ he).trans ((hbd s y hs hy hy').trans_eq (zero_add _).symm)
  linarith only [h,mul_le_mul_of_nonneg_left (envelope_center hm) hK]

end Slicing.Strip
