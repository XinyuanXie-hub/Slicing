module

public import Slicing.BaselineUpper

@[expose] public section

/-! # Section 1. The logarithmic inequality, (4) and (5)

Here n counts the free coordinates and k counts the rows. The values of
L and T refer to the original dimension. The fields ell and Φ are the
scores and penalty evaluated at the current point x. The baseline uses
one positive semidefinite matrix for the entire exceptional set.
-/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Frame
variable {n k : ℕ}

/-- Data at a noninitial input. The price and the two covariance caps
satisfy the comparisons needed for testing at the baseline optimizer. -/
structure LogData (n k : ℕ) where
  v : Fin k → Fin n → ℝ
  ell : Fin k → ℝ
  A : (Fin n → ℝ) →ₗ[ℝ] ℝ
  p : ℝ
  a : ℝ
  Λ : ℝ
  Γ : ℝ
  r : ℝ
  ε : ℝ
  L : ℝ
  T : ℝ
  E : Finset (Fin k)
  ed : ℕ
  Cf : ℝ
  Ch : ℝ
  Φ : ℝ
  p_pos : 0 < p
  r_nn : 0 ≤ r
  eps_pos : 0 < ε
  L_ge : 1 ≤ L
  cap_le : Λ^2 / L^12 ≤ Γ
  ed_le : ed ≤ E.card
  unit_ge : 1 ≤ Cf*T
  extra_nn : 0 ≤ Ch*T*ed + Φ

namespace LogData
variable (d : LogData n k)

/-- The test T = (D,S) in the manuscript. The Pi norm is the sup norm. -/
def allowed (D : Fin n → ℝ) (S : Cov n) : Prop :=
  ‖D‖ ≤ d.r ∧ S.PosSemidef ∧ ∀ i, S i i ≤ d.Γ/d.p^2

def Fx (D : Fin n → ℝ) (S : Cov n) : ℝ :=
  ∑ j, Real.log ((d.ell j + d.v j ⬝ᵥ D)^2 + quad S (d.v j) + d.ε^2)

def baseAllowed (V : Cov n) : Prop :=
  V.PosSemidef ∧ ∀ i, V i i ≤ (d.Λ^2/d.L^12)/d.p^2

def baseIncrease (V : Cov n) : ℝ :=
  (∑ j ∈ d.E, Real.log (1 + quad V (d.v j) / ((d.ell j)^2 + d.ε^2))) -
    d.p*d.L^6*V.trace

def Fxbase : ℝ := d.Fx 0 0 + sSup (d.baseIncrease '' {V | d.baseAllowed V})

/-- The inequality required of one scalar β for all tests at once. -/
def inequality (β : ℝ) : Prop :=
  ∀ D S, d.allowed D S →
    d.Fx D S ≤ d.Fxbase + d.A D + d.a*d.p*(∑ i, (D i)^2) + d.p*S.trace + β

/-- Coordinate representation of the given linear functional. -/
def test : LogTest n k where
  normal := d.v
  value := d.ell
  slope := fun i => d.A (Pi.single i 1)
  ap := d.a*d.p
  p := d.p
  eps := d.ε
  eps_pos := d.eps_pos
  rad := d.r
  cap := d.Γ/d.p^2
  rad_nn := d.r_nn
  cap_nn := div_nonneg ((show 0 ≤ d.Λ^2/d.L^12 by positivity).trans d.cap_le) (sq_nonneg _)

def allowance : Allowance n k where
  test := d.test
  exceptional := d.E
  baseCap := (d.Λ^2/d.L^12)/d.p^2
  basePrice := d.p*d.L^6
  cap_nn := by positivity
  cap_le := div_le_div_of_nonneg_right d.cap_le (sq_nonneg _)
  price_ge := le_mul_of_one_le_right d.p_pos.le (one_le_pow₀ d.L_ge)
  unit := d.Cf*d.T
  unit_ge := d.unit_ge
  extra := d.Ch*d.T*d.ed + d.Φ
  extra_nn := d.extra_nn

theorem linear_eval (D : Fin n → ℝ) : d.A D = ∑ i, d.test.slope i * D i := by
  have he : ∑ i, D i • (Pi.single i 1 : Fin n → ℝ) = D := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    d.A D = d.A (∑ i, D i • (Pi.single i 1 : Fin n → ℝ)) := congrArg d.A he.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,test,mul_comm]

theorem allowed_gram_iff (D : Fin n → ℝ) (U : Fin n → Fin n → ℝ) :
    d.allowed D (gram U) ↔ d.test.admissible D U := by
  simp only [allowed,gram_psd,gram_diag,pi_norm_le_iff_of_nonneg d.r_nn,
    Real.norm_eq_abs,LogTest.admissible,test,true_and,forall_and]

theorem allowed_iff (D : Fin n → ℝ) (S : Cov n) :
    d.allowed D S ↔ ∃ U, d.test.admissible D U ∧ gram U = S := by
  constructor
  · intro h
    obtain ⟨U,rfl⟩ := factor h.2.1
    exact ⟨U,(d.allowed_gram_iff _ _).mp h,rfl⟩
  · rintro ⟨U,h,rfl⟩
    exact (d.allowed_gram_iff _ _).mpr h

theorem baseAllowed_gram_iff (U : Fin n → Fin n → ℝ) :
    d.baseAllowed (gram U) ↔ d.allowance.baseline.admissible 0 U := by
  simp only [baseAllowed,gram_psd,gram_diag,LogTest.admissible,Allowance.baseline,allowance,
    Pi.zero_apply,abs_zero,le_refl,true_and]

theorem baseAllowed_iff (V : Cov n) :
    d.baseAllowed V ↔ ∃ U, d.allowance.baseline.admissible 0 U ∧ gram U = V := by
  constructor
  · intro h
    obtain ⟨U,rfl⟩ := factor h.1
    exact ⟨U,(d.baseAllowed_gram_iff _).mp h,rfl⟩
  · rintro ⟨U,h,rfl⟩
    exact (d.baseAllowed_gram_iff _).mpr h

theorem payoff_eq (D : Fin n → ℝ) (U : Fin n → Fin n → ℝ) :
    d.test.payoff D U =
      d.Fx D (gram U) - d.A D - d.a*d.p*(∑ i, (D i)^2) - d.p*(gram U).trace := by
  rw [d.linear_eval,gram_trace]
  simp only [LogTest.payoff,test,Fx,dotProduct,gram_quad]

/-- On exceptional rows the logarithm of the ratio cancels the zero-test
logarithm. On every other row the zero-test term remains unchanged. -/
theorem baseIncrease_eq {V : Cov n} (hV : V.PosSemidef) :
    d.Fx 0 0 + d.baseIncrease V =
      d.allowance.ordinaryAtZero + d.allowance.exceptionalSum 0 V -
        d.allowance.basePrice * V.trace := by
  have hrow (j : Fin k) :
      Real.log ((d.ell j)^2+d.ε^2) +
        Real.log (1+quad V (d.v j)/((d.ell j)^2+d.ε^2)) =
      Real.log ((d.ell j)^2+quad V (d.v j)+d.ε^2) := by
    have he := d.eps_pos
    have hv := quad_nn hV (d.v j)
    have hg : 0 < (d.ell j)^2+d.ε^2 := by positivity
    rw [← Real.log_mul hg.ne' (by positivity),mul_add,mul_one,
      mul_div_cancel₀ _ hg.ne',add_right_comm]
  have hzero : d.Fx 0 0 = ∑ j, Real.log ((d.ell j)^2+d.ε^2) := by
    simp [Fx,quad]
  rw [hzero,← sum_sdiff (subset_univ d.E),baseIncrease,← add_sub_assoc,add_assoc,
    ← sum_add_distrib]
  simp only [hrow,Allowance.ordinaryAtZero,Allowance.exceptionalSum,allowance,test,
    dotProduct_zero,add_zero]

theorem baseline_payoff (U : Fin n → Fin n → ℝ) :
    d.allowance.baseline.payoff 0 U = d.Fx 0 0 + d.baseIncrease (gram U) :=
  (d.allowance.baseline_payoff U).trans (d.baseIncrease_eq (gram_psd U)).symm

/-- A single baseline covariance maximizes the sum over the exceptional
rows. No choice of the subsequent displacement is involved. -/
theorem baseline_attained :
    ∃ V, d.baseAllowed V ∧ d.allowance.baseline.best = d.Fx 0 0 + d.baseIncrease V ∧
      ∀ W, d.baseAllowed W → d.baseIncrease W ≤ d.baseIncrease V := by
  obtain ⟨D,U,had,he⟩ := d.allowance.baseline.attained
  have hD : D = 0 := funext fun i => abs_nonpos_iff.mp ((had i).1 : |D i| ≤ 0)
  subst D
  rw [d.baseline_payoff] at he
  refine ⟨gram U,(d.baseAllowed_gram_iff _).mpr had,he,fun W hW => ?_⟩
  have hw := d.allowance.baseline_trial (Q:=W) hW
  rw [← d.baseIncrease_eq hW.1,he] at hw
  exact le_of_add_le_add_left hw

theorem Fxbase_eq : d.Fxbase = d.allowance.baseline.best := by
  obtain ⟨V,hV,he,hm⟩ := d.baseline_attained
  have h : IsGreatest (d.baseIncrease '' {W | d.baseAllowed W}) (d.baseIncrease V) := by
    refine ⟨⟨V,hV,rfl⟩,?_⟩
    rintro _ ⟨W,hW,rfl⟩
    exact hm W hW
  rw [Fxbase,h.csSup_eq,he]

theorem inequality_iff (β : ℝ) :
    d.inequality β ↔ ∀ D U, d.test.admissible D U →
      d.test.payoff D U ≤ d.allowance.baseline.best + β := by
  constructor
  · intro h D U hU
    have hi := h D (gram U) ((d.allowed_gram_iff _ _).mpr hU)
    rw [d.payoff_eq,← d.Fxbase_eq]
    linarith only [hi]
  · intro h D S hS
    obtain ⟨U,hU,rfl⟩ := (d.allowed_iff _ _).mp hS
    have hi := h D U hU
    rw [d.payoff_eq,← d.Fxbase_eq] at hi
    linarith only [hi]

def beta := d.allowance.beta

def gap (D : Fin n → ℝ) (S : Cov n) :=
  d.Fxbase + d.A D + d.a*d.p*(∑ i, (D i)^2) + d.p*S.trace + d.beta - d.Fx D S

theorem gap_gram (D : Fin n → ℝ) (U : Fin n → Fin n → ℝ) :
    d.gap D (gram U) = d.allowance.gap D U := by
  rw [gap,Allowance.gap,d.Fxbase_eq,beta]
  change _ = d.allowance.baseline.best + d.allowance.beta - d.test.payoff D U
  rw [d.payoff_eq]
  ring

/-- Equation (4) with the same linear functional and scalar for every test. -/
theorem eq4 : d.inequality d.beta := by
  rw [d.inequality_iff]
  intro D U hU
  exact sub_nonneg.mp (d.allowance.gap_nonneg hU)

theorem beta_least : IsLeast {β | d.inequality β} d.beta :=
  ⟨d.eq4,fun β hβ => d.allowance.least ((d.inequality_iff β).mp hβ)⟩

/-- The baseline optimizer is also an allowed covariance at D = 0.
The ordinary terms can only increase and the trace price can only decrease. -/
theorem beta_nonneg : 0 ≤ d.beta := sub_nonneg.mpr d.allowance.base_le

theorem gap_nonneg {D S} (h : d.allowed D S) : 0 ≤ d.gap D S :=
  sub_nonneg.mpr (d.eq4 D S h)

theorem gap_zero : ∃ D S, d.allowed D S ∧ d.gap D S = 0 := by
  obtain ⟨D,U,ha,hg⟩ := d.allowance.gap_zero
  exact ⟨D,gram U,(d.allowed_gram_iff _ _).mpr ha,(d.gap_gram D U).trans hg⟩

theorem base_is_test {V : Cov n} (hV : d.baseAllowed V) : d.allowed 0 V :=
  ⟨by simpa using d.r_nn, hV.1, fun i => (hV.2 i).trans
    (div_le_div_of_nonneg_right d.cap_le (sq_nonneg _))⟩

/-- The maximum in the baseline and equality in (4) are attained for
this same choice of data and the least scalar β. -/
theorem simultaneous :
    ∃ V D S, d.baseAllowed V ∧ d.allowed 0 V ∧
      d.Fxbase = d.Fx 0 0 + d.baseIncrease V ∧
      (∀ W, d.baseAllowed W → d.baseIncrease W ≤ d.baseIncrease V) ∧
      d.allowed D S ∧ d.gap D S = 0 ∧
      (∀ Y Q, d.allowed Y Q → 0 ≤ d.gap Y Q) ∧
      IsLeast {β | d.inequality β} d.beta ∧ 0 ≤ d.beta := by
  obtain ⟨V,hV,he,hm⟩ := d.baseline_attained
  obtain ⟨D,S,ha,hg⟩ := d.gap_zero
  exact ⟨V,D,S,hV,d.base_is_test hV,d.Fxbase_eq.trans he,hm,ha,hg,
    fun _ _ h => d.gap_nonneg h,d.beta_least,d.beta_nonneg⟩

/-- The noninitial joint budget in (5). -/
def betaPlus : ℝ := d.beta + d.Cf*d.T*d.E.card + d.Ch*d.T*d.ed + d.Φ

theorem betaPlus_eq : d.betaPlus = d.allowance.joint := by
  change d.beta + d.Cf*d.T*d.E.card + d.Ch*d.T*d.ed + d.Φ =
    d.beta + d.Cf*d.T*d.E.card + (d.Ch*d.T*d.ed + d.Φ)
  exact add_assoc _ _ _

theorem eq5 {B : ℝ} (hb : d.allowance.joint ≤ B) :
    d.beta + d.Cf*d.T*d.E.card + d.Ch*d.T*d.ed + d.Φ ≤ B :=
  d.betaPlus_eq.trans_le hb

/-- A uniform candidate for (4) suffices for (5) precisely when the
joint budget with the least such scalar satisfies (5). -/
theorem eq5_iff (B : ℝ) :
    d.betaPlus ≤ B ↔ ∃ β, d.inequality β ∧
      β + d.Cf*d.T*d.E.card + d.Ch*d.T*d.ed + d.Φ ≤ B := by
  constructor
  · exact fun h => ⟨d.beta,d.eq4,h⟩
  · rintro ⟨β,hβ,h⟩
    unfold betaPlus
    linarith only [h,d.beta_least.2 hβ]

theorem exception_count {B : ℝ} (h : d.betaPlus ≤ B) :
    (d.ed:ℝ) ≤ d.E.card ∧ (d.E.card:ℝ) ≤ B :=
  ⟨Nat.cast_le.mpr d.ed_le, d.allowance.exception_bound.trans (d.betaPlus_eq.symm.trans_le h)⟩

end LogData

/-- At the initial input only the manuscript stipulates β⁺ = B = C₀ k
directly. Its logarithmic estimate belongs to Section 5. -/
def initialBetaPlus (C₀ : ℝ) (k : ℕ) := C₀*k

end Slicing.Paper
