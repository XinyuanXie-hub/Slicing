module

public import Slicing.AssignmentLevels

@[expose] public section

/-! # The weights of the new assignments in (10)
New assignments include proposals that subsequently fail. Each count
above level one is controlled by the preceding list. -/
noncomputable section
namespace Slicing.Manuscript.Assign
open Finset RealMove
variable {x D D₂ M K B E V p T L : ℝ} {N : ℝ → ℝ}

theorem previous_list {h g : ℝ} (hh : 0 < h) (hg : 0 < g) (hd : h ≤ 2*g)
    (hb : 0 ≤ B) (hk : 0 ≤ K)
    {ι : Type*} {R I : Finset ι} (hs : R ⊆ I) (hI : (I.card:ℝ) ≤ K*B/g) :
    (R.card:ℝ) ≤ 2*K*B/h := by
  apply (Nat.cast_le.mpr (card_le_card hs)).trans (hI.trans _)
  rw [div_le_div_iff₀ hg hh]
  linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hk hb)]

namespace Incoming
variable (u : Incoming K M D x B E)

def massOne (p : ℝ) (N : ℝ → ℝ) :=
  2*p*x*u.new + ∑ h ∈ (dyadicLevels D).erase 1, 2*p*x*h*eighth h*N h

def massTwo (p d : ℝ) (N : ℝ → ℝ) :=
  2*p*u.new + ∑ h ∈ (dyadicLevels d).erase 1, 2*p*h*N h

theorem phaseOne (hp : 0 ≤ p) (hv : B+E ≤ V)
    (hN : ∀ h ∈ (dyadicLevels D).erase 1, N h ≤ K*B/h) :
    u.massOne p N ≤ 550*K*M*x^3*(p*V) := by
  have hx := zero_lt_one.trans_le u.hx
  have hm := zero_lt_one.trans_le u.hm
  have hk := u.hk
  have hb := u.hb
  have hlocal (h) (hh : h ∈ (dyadicLevels D).erase 1) :
      2*p*x*h*eighth h*N h ≤ 2*p*x*K*B*eighth h := by
    have h₀ := zero_lt_one.trans_le (dyadic_bounds u.hd (mem_erase.mp hh).2).1
    have he := Real.rpow_nonneg h₀.le (1/8:ℝ)
    unfold eighth
    exact (mul_le_mul_of_nonneg_left (hN h hh) (by positivity)).trans_eq (by field_simp)
  have hh := sum_le_sum hlocal
  rw [← mul_sum] at hh
  have hsub : (∑ h ∈ (dyadicLevels D).erase 1, eighth h) ≤ 17*M*x^2 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun i hi _ => Real.rpow_nonneg (zero_le_one.trans (dyadic_bounds u.hd hi).1) _)).trans
        (eighths_sum u.hd u.hm u.hx u.hD)
  have hbv := (le_add_of_nonneg_right u.he).trans hv
  unfold massOne
  linarith only [hh,mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2*p*x*K*B),
    mul_le_mul_of_nonneg_left hbv (by positivity : 0 ≤ K*M*x^3*p),
    mul_le_mul_of_nonneg_left (u.total hv) (by positivity : 0 ≤ 2*p*x)]

theorem phaseTwo (hp : 0 ≤ p) (hv : B+E ≤ V)
    (ht : x^4 = T) (hD₂ : 1 ≤ D₂) (hc : ((dyadicLevels D₂).card:ℝ) ≤ 6*T)
    (hN : ∀ h ∈ (dyadicLevels D₂).erase 1, N h ≤ K*B/h) :
    u.massTwo p D₂ N ≤ 528*K*M*T*(p*V) := by
  have hx := zero_lt_one.trans_le u.hx
  have hm := zero_lt_one.trans_le u.hm
  have hk := u.hk
  have hb := u.hb
  have ht' := (pow_pos hx 4).trans_eq ht
  have hlocal (h) (hh : h ∈ (dyadicLevels D₂).erase 1) : 2*p*h*N h ≤ 2*p*K*B := by
    have h₀ := zero_lt_one.trans_le (dyadic_bounds hD₂ (mem_erase.mp hh).2).1
    exact (mul_le_mul_of_nonneg_left (hN h hh) (by positivity)).trans_eq (by field_simp)
  have hh := sum_le_sum hlocal
  rw [sum_const,nsmul_eq_mul] at hh
  have hsub := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (erase_subset 1 (dyadicLevels D₂)))).trans hc
  have hbv := (le_add_of_nonneg_right u.he).trans hv
  have hv' := hb.trans hbv
  have h₂ := (pow_le_pow_right₀ u.hx (show (2:ℕ) ≤ 4 by decide)).trans_eq ht
  have hm' := hbv.trans (le_mul_of_one_le_left hv' u.hm)
  unfold massTwo
  linarith only [hh,mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ K*T*p),
    mul_le_mul_of_nonneg_right hsub (by positivity : 0 ≤ 2*p*K*B),
    mul_le_mul_of_nonneg_left (u.total hv) (by positivity : 0 ≤ 2*p),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ K*M*V*p)]

theorem eq10_one (hp : 0 ≤ p) (hv : B+E ≤ V)
    (ht : x^4 = T) (hN : ∀ h ∈ (dyadicLevels D).erase 1, N h ≤ K*B/h) :
    u.massOne p N ≤ 550*K*M*T^(3/4:ℝ)*(p*V) := by
  rw [← ht,← Real.rpow_natCast_mul (zero_le_one.trans u.hx),show ((4:ℕ):ℝ)*(3/4:ℝ)=3 by norm_num,
    Real.rpow_ofNat]
  exact u.phaseOne hp hv hN

theorem eq10_two (hp : 0 ≤ p) (hv : B+E ≤ V) (ht : x^4 = T) (hl : Real.log L = T)
    (hD₂ : 1 ≤ D₂) (hi : D₂ ≤ L^2)
    (hN : ∀ h ∈ (dyadicLevels D₂).erase 1, N h ≤ K*B/h) :
    u.massTwo p D₂ N ≤ 528*K*M*T*(p*V) := by
  have ht' := one_le_pow₀ u.hx (n:=4)
  apply u.phaseTwo hp hv ht hD₂ _ hN
  rw [← hl]
  exact phase_two_card hD₂ (ht'.trans (ht.trans hl.symm).le) hi

end Incoming
end Slicing.Manuscript.Assign
