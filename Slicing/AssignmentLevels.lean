module

public import Slicing.AssignmentGroup
public import Slicing.LevelsDyadic

@[expose] public section

/-! # Level sums for the assignments in §1
The extra endpoint of a dyadic list is kept separate. Write x = T^(1/4)
and D for the upper endpoint of the phase one levels. -/
noncomputable section
namespace Slicing.Manuscript.Assign
open Finset RealMove
variable {x D M K B E V p T L : ℝ}

def eighth (h : ℝ) := h ^ (1/8:ℝ)

theorem dyadic_separated (hd : 1 ≤ D) :
    Separated ((dyadicLevels D).erase D) id 2 := by
  have hh (i : ℝ) (hi : i ∈ (dyadicLevels D).erase D) : ∃ k : ℕ, 2^k = i := by
    obtain ⟨hn,h⟩ := mem_erase.mp hi
    obtain ⟨k,hk,_⟩ := ((dyadic_mem hd).mp h).resolve_left hn
    exact ⟨k,hk⟩
  intro i hi j hj hn
  obtain ⟨k,rfl⟩ := hh i hi
  obtain ⟨l,rfl⟩ := hh j hj
  rcases lt_or_gt_of_ne (show k ≠ l from fun e => hn (by rw [e])) with h|h
  · left
    rw [id_eq,id_eq, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) h
  · right
    rw [id_eq,id_eq, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) h

theorem eighths_sum (hd : 1 ≤ D) (hm : 1 ≤ M) (hx : 1 ≤ x)
    (hD : D ≤ (M*x^2)^8) :
    ∑ h ∈ dyadicLevels D, eighth h ≤ 17*M*x^2 := by
  have hm' := zero_lt_one.trans_le hm
  have hx' := zero_lt_one.trans_le hx
  have hb (h : ℝ) (hh : h ∈ dyadicLevels D) : eighth h ≤ M*x^2 := by
    have he := dyadic_bounds hd hh
    unfold eighth
    rw [one_div,Real.rpow_inv_le_iff_of_pos (zero_lt_one.trans_le he.1).le
      (by positivity) (by norm_num)]
    simpa only [Real.rpow_ofNat] using he.2.trans hD
  have hroot : (16:ℝ)/15 ≤ (2:ℝ)^(1/8:ℝ) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have step (i j : ℝ) (hi : i ∈ (dyadicLevels D).erase D) (hij : 2*i ≤ j) :
      16/15*eighth i ≤ eighth j := by
    have hi' := zero_lt_one.trans_le (dyadic_bounds hd (mem_erase.mp hi).2).1
    refine (mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hi'.le _)).trans ?_
    rw [← Real.mul_rpow (by norm_num) hi'.le]
    exact Real.rpow_le_rpow (by positivity) hij (by norm_num)
  have hs : Separated ((dyadicLevels D).erase D) eighth (16/15) :=
    fun i hi j hj hn =>
      ((dyadic_separated hd) i hi j hj hn).imp (step i j hi) (step j i hj)
  have hsum := geometric_sum hs (by norm_num) (show 0 ≤ M*x^2 by positivity)
    (fun i hi => Real.rpow_nonneg
      (zero_le_one.trans (dyadic_bounds hd (mem_erase.mp hi).2).1) _)
    (fun i hi => hb i (mem_erase.mp hi).2)
  rw [← sum_erase_add _ _ (endpoint_mem D)]
  linarith only [hsum,hb D (endpoint_mem D)]

theorem level_count (hd : 1 ≤ D) (hm : 1 ≤ M) (hx : 1 ≤ x)
    (hD : D ≤ (M*x^2)^8) :
    ((dyadicLevels D).card : ℝ) ≤ 50*M*x := by
  have hm' := zero_lt_one.trans_le hm
  have hx' := zero_lt_one.trans_le hx
  have h := Real.log_le_log (zero_lt_one.trans_le hd) hD
  rw [Real.log_pow,Real.log_mul hm'.ne' (by positivity),Real.log_pow] at h
  push_cast at h
  linarith only [dyadic_card hd,h,Real.log_le_sub_one_of_pos hm',
    Real.log_le_sub_one_of_pos hx',le_mul_of_one_le_right hm'.le hx,
    le_mul_of_one_le_left hx'.le hm,one_le_mul_of_one_le_of_one_le hm hx]

theorem reciprocal_sum (hd : 1 ≤ D) :
    ∑ h ∈ dyadicLevels D, 1/h ≤ 3 := by
  have hp (i : ℝ) (hi : i ∈ (dyadicLevels D).erase D) :=
    zero_lt_one.trans_le (dyadic_bounds hd (mem_erase.mp hi).2).1
  have step (i j : ℝ) (hi : i ∈ (dyadicLevels D).erase D) (hj : j ∈ (dyadicLevels D).erase D)
      (hij : 2*i ≤ j) : 2*(1/j) ≤ 1/i := by
    rw [← mul_div_assoc,div_le_div_iff₀ (hp j hj) (hp i hi)]
    simpa using hij
  have hs : Separated ((dyadicLevels D).erase D) (fun h => 1/h) 2 :=
    fun i hi j hj hn =>
      (((dyadic_separated hd) i hi j hj hn).imp (step i j hi hj) (step j i hj hi)).symm
  have hsum := geometric_sum hs (by norm_num) zero_le_one
    (fun i hi => one_div_nonneg.mpr (hp i hi).le)
    (fun i hi => (div_le_one (hp i hi)).mpr (dyadic_bounds hd (mem_erase.mp hi).2).1)
  rw [← sum_erase_add _ _ (endpoint_mem D)]
  linarith only [hsum,(div_le_one (zero_lt_one.trans_le hd)).mpr hd]

/-- Count all level-one assignments before the signs are chosen. Old
groups are from phase one. The compulsory high-level replacements
in phase two only involve the immediately preceding output. -/
structure Incoming (K M D x B E : ℝ) where
  old : ∀ h : ℝ, Band K x (eighth h) E B
  unit : Band K 1 1 E B
  unit_ratio : ∀ i, unit.f i ≤ 1
  exceptions : ℝ
  exc : exceptions ≤ K*B
  high : ℝ
  high_ge : 1 ≤ high
  forced : ℝ → ℝ
  prev : ∀ h ∈ dyadicLevels high, forced h ≤ K*(2*B)/h
  new : ℝ
  partition : new ≤ exceptions + (∑ h ∈ dyadicLevels high, forced h) + unit.total +
    ∑ h ∈ dyadicLevels D, (old h).total
  hk : 0 ≤ K
  hm : 1 ≤ M
  hx : 1 ≤ x
  hd : 1 ≤ D
  hD : D ≤ (M*x^2)^8
  hb : 0 ≤ B
  he : 0 ≤ E

namespace Incoming
variable (u : Incoming K M D x B E) {q : ℝ}

def lower := ∑ h ∈ dyadicLevels D, (u.old h).lower
def upper := ∑ h ∈ dyadicLevels D, (u.old h).upper

theorem upper_bound : u.upper ≤ 51*K*M*x^2*B := by
  have h (h : ℝ) (hh : h ∈ dyadicLevels D) : (u.old h).upper ≤ 3*K*B*eighth h :=
    (u.old h).upper_bound u.hk (zero_lt_one.trans_le u.hx) u.hb
      (Real.rpow_nonneg (zero_le_one.trans (dyadic_bounds u.hd hh).1) _)
  have hs := sum_le_sum h
  rw [← mul_sum] at hs
  have ht := eighths_sum u.hd u.hm u.hx u.hD
  exact hs.trans ((mul_le_mul_of_nonneg_left ht
    (mul_nonneg (mul_nonneg (by norm_num) u.hk) u.hb)).trans_eq (by ring))

theorem upper_zero (h : ∀ t ∈ dyadicLevels D, ∀ i, (u.old t).f i ≤ x) :
    u.upper = 0 := sum_eq_zero fun t ht => (u.old t).upper_zero (h t ht)

theorem lower_bound (hq : 0 ≤ q)
    (h : ∀ t ∈ dyadicLevels D, ∀ i, (u.old t).f i ≤ x → (u.old t).f i ≤ x*q^2) :
    u.lower ≤ 200*K*M*x^2*q*E := by
  have hh := sum_le_sum fun t ht => (u.old t).lower_bound u.hk (zero_lt_one.trans_le u.hx)
    u.he hq (h t ht)
  rw [sum_const,nsmul_eq_mul] at hh
  have hk := u.hk
  have he := u.he
  have hx := zero_lt_one.trans_le u.hx
  exact hh.trans ((mul_le_mul_of_nonneg_right (level_count u.hd u.hm u.hx u.hD)
    (by positivity)).trans_eq (by ring))

theorem basic : u.new ≤ 7*K*(B+E) + u.lower + u.upper := by
  have hu := u.unit.lower_bound u.hk one_pos u.he zero_le_one
    (fun i hi => by simpa using hi)
  have hf : (∑ h ∈ dyadicLevels u.high, u.forced h) ≤ 6*K*B := by
    have h := sum_le_sum u.prev
    have e (h : ℝ) : K*(2*B)/h = K*(2*B)*(1/h) := by ring
    simp_rw [e] at h
    rw [← mul_sum] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (reciprocal_sum u.high_ge)
      (mul_nonneg u.hk (mul_nonneg (by norm_num) u.hb))).trans_eq (by ring))
  have h₀ := u.partition
  simp only [Band.split,sum_add_distrib,u.unit.upper_zero u.unit_ratio] at h₀
  unfold lower upper
  linarith only [h₀,hf,hu,u.exc,mul_nonneg u.hk u.he]

theorem total (hv : B+E ≤ V) : u.new ≤ 258*K*M*x^2*V := by
  have h₀ := u.lower_bound zero_le_one (fun t _ i hi => by simpa using hi)
  have h₁ := one_le_mul_of_one_le_of_one_le u.hm (one_le_pow₀ u.hx (n := 2))
  have h₂ : 0 ≤ M*x^2 := zero_le_one.trans h₁
  have h₃ := mul_le_mul_of_nonneg_left hv (mul_nonneg u.hk h₂)
  linarith only [u.basic,h₀,u.upper_bound,h₃,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg u.hk (add_nonneg u.hb u.he)),
    mul_nonneg (mul_nonneg u.hk h₂) u.he,mul_nonneg (mul_nonneg u.hk h₂) u.hb]

/-- Phase one groups are old at late uses and have f ≤ L^(-20). -/
theorem late (hv : B+E ≤ V) (hl : x ≤ L)
    (h : ∀ t ∈ dyadicLevels D, ∀ i, (u.old t).f i ≤ 1/L^20) :
    u.new ≤ 207*K*M*V := by
  have hx := zero_lt_one.trans_le u.hx
  have hL := hx.trans_le hl
  have h₀ : 1/L^20 ≤ x := (div_le_one (by positivity)).mpr
    (one_le_pow₀ (u.hx.trans hl)) |>.trans u.hx
  have h₁ : 1/L^20 ≤ x*(1/x^2)^2 := by
    rw [show x*(1/x^2)^2 = 1/x^3 by field_simp]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_left₀ hx.le hl 3).trans
      (pow_le_pow_right₀ (u.hx.trans hl) (by decide)))
  have h₂ := u.lower_bound (by positivity : 0 ≤ 1/x^2)
    (fun t ht i _ => (h t ht i).trans h₁)
  rw [show 200*K*M*x^2*(1/x^2)*E = 200*K*M*E by field_simp] at h₂
  have h₃ := u.upper_zero (fun t ht i => (h t ht i).trans h₀)
  have hM := zero_le_one.trans u.hm
  linarith only [u.basic,h₂,h₃,mul_le_mul_of_nonneg_left hv (mul_nonneg u.hk hM),
    mul_le_mul_of_nonneg_left u.hm (mul_nonneg u.hk (add_nonneg u.hb u.he)),
    mul_nonneg (mul_nonneg u.hk hM) u.hb]

end Incoming
end Slicing.Manuscript.Assign
