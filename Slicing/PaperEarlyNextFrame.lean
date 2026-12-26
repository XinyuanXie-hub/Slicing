module

public import Slicing.PaperJumpMean
public import Slicing.PaperOutgoingMasks
public import Mathlib.Data.Finset.Sum

@[expose] public section

/-! # Section 5, page 9. The price of the baseline covariance

The two lists have total weight at most 15(1+M²)pL², since T³ ≤ L
and T ≥ 100. The constants in the three row estimates are therefore
absorbed by pL⁶ as soon as L dominates their fixed parameters. -/
noncomputable section
namespace Slicing.Paper.MaxInput
open Slicing.RealMove (phiConstant phiConstant_pos)
variable {N n k : ℕ} {ι : Type*}

private theorem weights (q : Groups N k ι) :
    q.earlyBound + 15*q.p*q.mStar ≤ 15*(1+q.M^2)*q.p*L N^2 := by
  have hp := q.pp
  have ht := q.tp
  have h₁ : T N^(11/2:ℝ) ≤ L N^2 := by
    calc
      _ ≤ T N^((6:ℕ):ℝ) :=
        Real.rpow_le_rpow_of_exponent_le q.tg (by norm_num)
      _ = (T N^3)^2 := by rw [Real.rpow_natCast,← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) q.hcube _
  unfold Groups.earlyBound
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 9*q.M^2*q.p))
    (mul_le_mul_of_nonneg_left q.star_le (by positivity : 0 ≤ 15*q.p))).trans ?_
  linarith only [show 0 ≤ q.M^2*q.p*L N^2 by positivity]

private theorem absorb {p L a M c H b W : ℝ}
    (hp : 0 < p) (hL : 100 ≤ L) (hbig : 1000 ≤ L) (ha : a ≤ 1/100)
    (hc : 0 ≤ c) (hH : 0 ≤ H) (hb : b ≤ 6000000*(1+H))
    (hw : 0 ≤ W) (hw' : W ≤ 15*(1+M^2)*p*L^2)
    (hlarge : (1+c)*(1+H)*(1+M^2) ≤ L) :
    3/2*a*p + b*c*W ≤ p*L^6 := by
  have hl : 1 ≤ L := by linarith only [hL]
  have hh : 90000001 ≤ L^3 := by
    exact le_trans (by norm_num : (90000001:ℝ) ≤ 1000^3)
      (pow_le_pow_left₀ (by norm_num) hbig _)
  have h₁ : 3/2*a*p ≤ p*L^3 := by
    refine (mul_le_of_le_one_left hp.le (by linarith only [ha])).trans ?_
    exact le_mul_of_one_le_right hp.le (one_le_pow₀ hl)
  have h₂ : b*c*W ≤ 90000000*p*L^3 := by
    calc
      _ ≤ 6000000*(1+H)*(1+c)*(15*(1+M^2)*p*L^2) :=
        mul_le_mul (mul_le_mul hb (le_add_of_nonneg_left zero_le_one) hc (by positivity))
          hw' hw (by positivity)
      _ = 90000000*p*L^2*((1+c)*(1+H)*(1+M^2)) := by ring
      _ ≤ 90000000*p*L^2*L := mul_le_mul_of_nonneg_left hlarge (by positivity)
      _ = _ := by ring
  refine (add_le_add h₁ h₂).trans ?_
  have hl' := zero_lt_one.trans_le hl
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ p*L^3 by positivity)]

theorem baseline_price (s : MaxInput N n k ι) {C d : ℝ}
    (h : s.q.Rows s.rows s.c₁ C d) (ha : s.d.a ≤ 1/100) (hc : s.cp ≤ 1)
    (ht : s.τ ≤ 1) (hL : 100 ≤ s.d.L)
    (hlarge : (1+C/s.c₁^2)*(1+phiConstant)*(1+s.q.M^2) ≤ s.d.L) :
    3/2*s.d.a*s.d.p + (19456+4*phiConstant*s.τ+5000000*s.cp)*(C/s.c₁^2)*
      (s.q.earlyBound+15*s.q.p*s.q.mStar) ≤ s.d.p*s.d.L^6 := by
  have hbig : 1000 ≤ s.d.L := by
    rw [s.hL]
    exact le_trans (by norm_num : (1000:ℝ) ≤ 100^3)
      ((pow_le_pow_left₀ (by norm_num) s.q.ht 3).trans s.q.hcube)
  refine absorb s.d.p_pos hL hbig ha (div_nonneg h.constants.2.le (sq_nonneg _))
    phiConstant_pos.le ?_ ?_ ?_ hlarge
  · linarith only [hc,phiConstant_pos,mul_le_mul_of_nonneg_left ht phiConstant_pos.le]
  · have hp := s.q.pp
    have ht' := s.q.tp
    have hm := zero_lt_one.trans_le s.q.star_ge
    unfold Groups.earlyBound
    positivity
  · rw [s.hL,s.hp]
    exact weights s.q

end Slicing.Paper.MaxInput

namespace Slicing.Paper
open Slicing.RealMove (phiConstant phiConstant_pos)
variable {N n k : ℕ} {ι : Type*}

/-- All three clipping remainders together are at most one. In the
nonempty exceptional case this is at most the number of exceptional rows. -/
theorem MaxInput.baseline_errors (s : MaxInput N n k ι) (hN : 100 ≤ N) (hk : k ≤ N)
    (hc : s.cp ≤ 1) (ht : s.τ ≤ 1) (hphi : phiConstant ≤ (N:ℝ)) :
    (k:ℝ) * (1/(N:ℝ)^4) + (4*phiConstant)*s.τ*((k:ℝ)*(1/(N:ℝ)^12)) +
      s.cp*((k:ℝ)*(4*s.d.T^2)*(1/(N:ℝ)^12)) ≤ 1 := by
  have hn : 100 ≤ (N:ℝ) := by exact_mod_cast hN
  have h1 : 1 ≤ (N:ℝ) := by linarith only [hn]
  have hp := zero_lt_one.trans_le h1
  have hk' : (k:ℝ) ≤ N := Nat.cast_le.mpr hk
  have hT : s.d.T ≤ N := by
    rw [s.hT]
    exact (Real.log_le_self (zero_le_one.trans s.q.hl)).trans (Real.log_le_self hp.le)
  have h₄ : (1:ℝ)/(N:ℝ)^12 ≤ 1/(N:ℝ)^4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))
  have h₅ : 4*phiConstant*s.τ ≤ 4*(N:ℝ) :=
    (mul_le_of_le_one_right (mul_nonneg (by norm_num) phiConstant_pos.le) ht).trans
      (mul_le_mul_of_nonneg_left hphi (by norm_num))
  have h₆ : (k:ℝ)*(4*s.d.T^2) ≤ (N:ℝ)*(4*(N:ℝ)^2) :=
    mul_le_mul hk' (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.T_pos.le hT 2) (by norm_num))
      (by positivity) hp.le
  calc
    _ ≤ (N:ℝ)*(1/(N:ℝ)^4) + 4*(N:ℝ)*((N:ℝ)*(1/(N:ℝ)^4)) +
        (N:ℝ)*(4*(N:ℝ)^2)*(1/(N:ℝ)^4) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hk' (by positivity))
        (mul_le_mul h₅ (mul_le_mul hk' h₄ (by positivity) hp.le) (by positivity) (by positivity)))
        ((mul_le_of_le_one_left (by positivity) hc).trans
          (mul_le_mul h₆ h₄ (by positivity) (by positivity)))
    _ ≤ 1 := by
      have h₂ := pow_le_pow_right₀ h1 (show 1 ≤ 2 by decide)
      have h₃ := one_le_pow₀ h1 (n := 2)
      have h₇ := mul_le_mul_of_nonneg_right hn (show 0 ≤ (N:ℝ)^2 by positivity)
      field_simp
      linarith only [h₂,h₃,h₇]

/-- With an empty exceptional set the baseline covariance can give no increase. -/
theorem LogData.no_exceptions (d : LogData n k) (he : d.E = ∅) :
    d.Fxbase ≤ d.Fx 0 0 := by
  obtain ⟨V,hV,hbest,_⟩ := d.baseline_attained
  rw [d.Fxbase_eq,hbest,LogData.baseIncrease,he,Finset.sum_empty]
  exact add_le_of_nonpos_right (sub_nonpos.mpr
    (mul_nonneg (mul_nonneg d.p_pos.le (by positivity)) hV.1.trace_nonneg))

end Slicing.Paper
end
end

@[expose] public section

/-! # §5, page 9. Addition of the two logarithmic estimates at the baseline

The same sample is used for every row. Only exceptional rows use the
constant bound. For ordinary rows the loss is proportional to the
variance divided by the regularized square of the input score. -/
noncomputable section
namespace Slicing.Paper
open MeasureTheory Finset Matrix Slicing.Frame
open Slicing.Body (law)
open Clip
variable {N n m k : ℕ} {ι : Type*}

namespace LogData
variable (d : LogData n k)

def weightSum (S : Cov n) :=
  ∑ j ∈ univ \ d.E, quad S (d.v j) / ((d.ell j)^2 + d.ε^2)

def realLog (j : Fin k) (D : Fin n → ℝ) :=
  Real.log ((d.ell j + d.v j ⬝ᵥ D)^2 + d.ε^2)

theorem realLog_continuous (j : Fin k) : Continuous (d.realLog j) := by
  have he := d.eps_pos
  unfold realLog dotProduct
  exact Continuous.log (by fun_prop) (fun _ => by positivity)

theorem Fx_real (D : Fin n → ℝ) : d.Fx D 0 = ∑ j, d.realLog j D := by
  simp [Fx,realLog,quad]

theorem add_baseline (V : Rows n m) (b : ℝ)
    (hi : ∀ j, Integrable (fun g => d.realLog j (trial d.r V g)) (law m))
    (ho : ∀ j, Real.log ((d.ell j)^2+d.ε^2) -
      19456 * quad (cov V) (d.v j) / ((d.ell j)^2 + d.ε^2) - b ≤
      ∫ g, d.realLog j (trial d.r V g) ∂law m)
    (he : ∀ j, Real.log ((d.ell j)^2+quad (cov V) (d.v j)+d.ε^2) - 384 - b ≤
      ∫ g, d.realLog j (trial d.r V g) ∂law m) :
    d.allowance.ordinaryAtZero + d.allowance.exceptionalSum 0 (cov V) -
      384*d.E.card - 19456*d.weightSum (cov V) - k*b ≤
      ∫ g, d.Fx (trial d.r V g) 0 ∂law m := by
  let f (j : Fin k) := ∫ g, d.realLog j (trial d.r V g) ∂law m
  have h₁ : d.allowance.ordinaryAtZero - 19456*d.weightSum (cov V) ≤
      ∑ j ∈ univ \ d.E, (f j+b) := by
    change (∑ j ∈ univ \ d.E, Real.log ((d.ell j)^2+d.ε^2)) - _ ≤ _
    rw [weightSum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    rw [← mul_div_assoc]
    exact sub_le_iff_le_add.mp (ho j)
  have h₂ : d.allowance.exceptionalSum 0 (cov V) - 384*d.E.card ≤
      ∑ j ∈ d.E, (f j+b) := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    unfold Allowance.exceptionalSum
    simp only [dotProduct_zero,add_zero,allowance,test]
    rw [← sum_sub_distrib]
    exact sum_le_sum fun j _ => sub_le_iff_le_add.mp (he j)
  have hs := add_le_add h₁ h₂
  rw [sum_sdiff (subset_univ d.E),sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin] at hs
  simp_rw [Fx_real]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  change _ ≤ ∑ j, f j
  linarith only [hs]

end LogData

namespace MaxInput
variable (s : MaxInput N n k ι)

theorem weightSum_eq (S : Cov n) :
    s.d.weightSum S =
      ∑ j ∈ s.q.ordinary, quad S (s.d.v j) / ((s.d.ell j)^2 + s.d.ε^2) := by
  simp [LogData.weightSum,s.hE,Groups.exceptional]

end MaxInput
end Slicing.Paper
end
end

@[expose] public section

/-! # §5, page 9. Testing the real maximum at the clipped trial

Every clipped trial is feasible and has radial penalty zero. Integrate
(9) before any row estimates, retaining the two actual penalties. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix MeasureTheory
open Slicing.Body (law)
variable {N n m k : ℕ} {ι : Type*}

namespace Clip

theorem trial_integrable (r : ℝ) (V : Rows n m) (hr : 0 ≤ r)
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) :
    Integrable (fun g => f (trial r V g)) (law m) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (r/8)).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.of_bound (hf.comp (trial_continuous r V)).aestronglyMeasurable C
    (ae_of_all _ fun g => hC _ ?_)
  simpa [Metric.mem_closedBall] using trial_norm V hr g

theorem trial_trace (V : Rows n m) {r : ℝ} (hr : 0 ≤ r) :
    (∫ g, ∑ i, (trial r V g i)^2 ∂law m) ≤ (cov V).trace := by
  rw [integral_finsetSum _ (fun i _ => trial_sq_integrable V hr i)]
  simpa only [trace,diag_apply,cov,of_apply,sq] using
    sum_le_sum (s := univ) (fun i _ => trial_moment V hr i)

end Clip

theorem LogData.continuous_Fx_zero (d : LogData n k) :
    Continuous (fun Y => d.Fx Y 0) := by
  have he := d.eps_pos
  simp only [LogData.Fx,Slicing.Frame.quad,zero_mulVec,dotProduct_zero,add_zero]
  unfold dotProduct
  refine continuous_finsetSum _ fun j _ => Continuous.log (by fun_prop) ?_
  intro Y
  positivity

namespace MaxInput
open Clip
variable (s : MaxInput N n k ι)

theorem trial_P_zero (V : Clip.Rows n m) (g : Fin m → ℝ) :
    s.data.P (trial s.d.r V g) = 0 := by
  have hr := s.d.r_nn
  have hi : ‖trial s.d.r V g‖ / s.data.d.r ≤ 3/4 := by
    change ‖trial s.d.r V g‖ / s.d.r ≤ _
    rcases hr.eq_or_lt with h|h
    · rw [← h,div_zero]
      norm_num
    · exact (div_le_iff₀ h).mpr ((trial_norm V hr g).trans (by linarith only [hr]))
  have ht : 0 < s.data.d.T := s.T_pos
  rw [MoveData.P,max_eq_right (sub_nonpos.mpr hi)]
  split
  · rw [mul_zero,Real.zero_rpow (by positivity),mul_zero]
  · simp

theorem trial_objective (w : Move s.data) (V : Clip.Rows n m) (g : Fin m → ℝ) :
    let Z := trial s.d.r V g
    s.d.Fx Z 0 - s.d.A Z - 3/2*s.d.a*s.d.p*(∑ i, (Z i)^2) -
      s.Phi (s.x+Z) - s.Pi (s.x+Z) ≤ w.Astar := by
  have hr := s.d.r_nn
  have h := w.eq9 (trial s.d.r V g) ((trial_norm V hr g).trans (by
    change s.d.r/8 ≤ s.d.r
    linarith only [hr]))
  rw [s.trial_P_zero,sub_zero] at h
  exact h

theorem baseline_max (w : Move s.data) (V : Clip.Rows n m) (ha : 0 ≤ s.d.a) :
    (∫ g, s.d.Fx (trial s.d.r V g) 0 ∂law m) -
      3/2*s.d.a*s.d.p*(cov V).trace -
      (∫ g, s.Phi (s.x + trial s.d.r V g) ∂law m) -
      (∫ g, s.Pi (s.x + trial s.d.r V g) ∂law m) ≤ w.Astar := by
  have hr := s.d.r_nn
  have hf := trial_integrable s.d.r V hr _ s.d.continuous_Fx_zero
  have hl := trial_integrable s.d.r V hr _ s.d.A.continuous_of_finiteDimensional
  have hm : Integrable (fun g => ∑ i, (trial s.d.r V g i)^2) (law m) :=
    integrable_finsetSum _ fun i _ => trial_sq_integrable V hr i
  have he := hm.const_mul (3/2*s.d.a*s.d.p)
  have hφ := trial_integrable s.d.r V hr (fun z => s.Phi (s.x+z))
    (s.continuous_Phi.comp (continuous_const.add continuous_id))
  have hπ := trial_integrable s.d.r V hr (fun z => s.Pi (s.x+z))
    (s.continuous_Pi.comp (continuous_const.add continuous_id))
  have h := integral_mono ((((hf.sub hl).sub he).sub hφ).sub hπ)
    (integrable_const w.Astar) (s.trial_objective w V)
  rw [integral_sub' (((hf.sub hl).sub he).sub hφ) hπ,integral_sub' ((hf.sub hl).sub he) hφ,
    integral_sub' (hf.sub hl) he,integral_sub' hf hl,trial_linear_mean V hr s.d.A,
    sub_zero,integral_const_mul,integral_const] at h
  have hp := s.d.p_pos
  have hq := mul_le_mul_of_nonneg_left (trial_trace V hr)
    (by positivity : 0 ≤ 3/2*s.d.a*s.d.p)
  simp only [probReal_univ,one_smul] at h
  exact le_trans (sub_le_sub (sub_le_sub (sub_le_sub le_rfl hq) le_rfl) le_rfl) h

end MaxInput
end Slicing.Paper
end
end

@[expose] public section

/-! # §5, page 9. The logarithmic objective at the clipped Gaussian trial -/
noncomputable section
namespace Slicing.Paper.LogData
open Finset Matrix MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)
variable {n m k : ℕ} (d : LogData n k) (V : Rows n m) {δ M₀ b : ℝ}

theorem trial_log_lower (hr : 0 < d.r) (h₀ : 0 < M₀)
    (hv : ∀ j, (∑ i, d.v j i ^ 2) ≤ 1)
    (hd : (law m).real {g | trial d.r V g ≠ vector V g} ≤ δ)
    (hb : δ * Real.log (2 + 2*M₀/d.ε^2) + (cov V).trace/M₀ ≤ b) :
    d.allowance.ordinaryAtZero + d.allowance.exceptionalSum 0 (cov V) -
      384*d.E.card - 19456*d.weightSum (cov V) - k*b ≤
      ∫ g, d.Fx (trial d.r V g) 0 ∂law m := by
  have hi (j : Fin k) := trial_integrable d.r V hr.le _ (d.realLog_continuous j)
  let a (j : Fin k) (l : Fin m) := ∑ i, d.v j i * V i l
  let f (j : Fin k) (g : Fin m → ℝ) := Real.log ((d.ell j + gaussian (a j) g)^2 + d.ε^2)
  have aux (j : Fin k) : (∫ g, f j g ∂law m) - b ≤
      ∫ g, d.realLog j (trial d.r V g) ∂law m := by
    have hf : Integrable (f j) (law m) := (baseline_gaussian (d.ell j) (a j) d.eps_pos).1
    obtain ⟨hit,het⟩ := trial_log_projection V (d.v j) (d.ell j) hr d.eps_pos h₀ (hv j) hd
    have hu : (∫ g, f j g - d.realLog j (trial d.r V g) ∂law m) ≤ b :=
      (integral_mono (hf.sub (hi j)) hit (fun g => by
        change f j g - d.realLog j (trial d.r V g) ≤ |d.realLog j (trial d.r V g) - f j g|
        rw [abs_sub_comm]
        exact le_abs_self _)).trans (het.trans hb)
    rw [integral_sub hf (hi j)] at hu
    linarith only [hu]
  apply d.add_baseline V b hi
  · intro j
    refine le_trans (sub_le_sub ?_ le_rfl) (aux j)
    rw [← vector_variance]
    exact (baseline_gaussian (d.ell j) (a j) d.eps_pos).2.2.2.1
  · intro j
    refine le_trans (sub_le_sub ?_ le_rfl) (aux j)
    rw [add_right_comm ((d.ell j)^2),← vector_variance]
    exact (baseline_gaussian (d.ell j) (a j) d.eps_pos).2.2.1

end Slicing.Paper.LogData
end
end

@[expose] public section

/-! # Section 5, page 9. The Φ term at the clipped baseline trial

Symmetry gives (7) for each row. The minimum in that estimate is at
most one on the event that a coordinate is clipped. Everywhere else
we use the second moment of the original Gaussian linear form. -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory ProbabilityTheory Finset Matrix Slicing.Frame
open Slicing.RealMove (phiConstant phiConstant_pos)
open Slicing.Body (law)
variable {n m : ℕ} (v : Fin n → ℝ) (V : Rows n m)
  (s : ℝ) {r ε L p τ δ : ℝ}

theorem trial_dot_symmetric (hr : 0 ≤ r) :
    IdentDistrib (fun g => v ⬝ᵥ trial r V g) (fun g => -(v ⬝ᵥ trial r V g)) (law m) (law m) := by
  have ht : IdentDistrib (trial r V) (fun g => -trial r V g) (law m) (law m) :=
    ⟨(trial_continuous r V).aemeasurable,(trial_continuous r V).neg.aemeasurable,
      (trial_symmetric V hr).symm⟩
  have hd : Continuous (fun x => v ⬝ᵥ x) := by unfold dotProduct; fun_prop
  simpa only [Function.comp_def,dotProduct_neg] using ht.comp hd.measurable

private theorem dot_vector_eq (g : Fin m → ℝ) :
    v ⬝ᵥ vector V g = gaussian (fun j => ∑ i, v i * V i j) g := by
  simp only [dotProduct,vector,gaussian,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

theorem trial_min_mean (he : 0 < ε)
    (hδ : (law m).real {g | trial r V g ≠ vector V g} ≤ δ) :
    (∫ g, min 1 ((v ⬝ᵥ trial r V g)^2/(s^2+ε^2)) ∂law m) ≤
      quad (cov V) v/(s^2+ε^2) + δ := by
  let E := {g | trial r V g ≠ vector V g}
  let a (j : Fin m) := ∑ i, v i * V i j
  let f (g : Fin m → ℝ) := min 1 ((v ⬝ᵥ trial r V g)^2/(s^2+ε^2))
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun (trial_continuous r V).measurable (vector_continuous V).measurable).compl
  have h₁ := (gaussian_sq_integrable a).div_const (s^2+ε^2)
  have h₂ := (integrable_const (μ := law m) (1:ℝ)).indicator hE
  have hb (g) : f g ≤ (gaussian a g)^2/(s^2+ε^2) + E.indicator (fun _ => (1:ℝ)) g := by
    by_cases hg : g ∈ E
    · rw [Set.indicator_of_mem hg]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (by positivity))
    have h : trial r V g = vector V g := not_not.mp hg
    unfold f
    rw [Set.indicator_of_notMem hg,add_zero,h,dot_vector_eq]
    exact min_le_right _ _
  have hc : Continuous f := by
    have ht := trial_continuous r V
    unfold f dotProduct
    fun_prop
  have hi : Integrable f (law m) := by
    refine Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
    have hn : 0 ≤ f g := le_min zero_le_one (by positivity)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact min_le_left _ _
  refine (integral_mono hi (h₁.add h₂) hb).trans ?_
  simp only [Pi.add_apply,integral_add h₁ h₂,integral_indicator_const (1:ℝ) hE,
    smul_eq_mul,mul_one,integral_div,gaussian_sq_mean]
  rw [show ∑ j, a j^2 = quad (cov V) v from vector_variance V v]
  exact add_le_add le_rfl hδ

theorem baseline_phi_integrable (r : ℝ) (he : 0 < ε) (hL : 0 < L) (hp : 0 < p)
    (ht : 0 ≤ τ) :
    Integrable (fun g => phiSummand L p ε τ (s + v ⬝ᵥ trial r V g)) (law m) := by
  have hc : Continuous (fun g => s + v ⬝ᵥ trial r V g) := by
    have ht' := trial_continuous r V
    unfold dotProduct
    fun_prop
  refine Integrable.of_bound
    ((phiSummand_smooth (τ:=τ) hL hp he).continuous.comp hc).aestronglyMeasurable
    τ (ae_of_all _ fun g => ?_)
  obtain ⟨hn,hb⟩ := phiSummand_bounds (ε:=ε) hL hp ht (s + v ⬝ᵥ trial r V g)
  change ‖phiSummand L p ε τ (s + v ⬝ᵥ trial r V g)‖ ≤ τ
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact hb

theorem baseline_phi (hr : 0 ≤ r) (he : 0 < ε) (hL : 0 < L) (hp : 0 < p)
    (ht : 0 ≤ τ) (hδ : (law m).real {g | trial r V g ≠ vector V g} ≤ δ) :
    (∫ g, phiSummand L p ε τ (s + v ⬝ᵥ trial r V g) ∂law m) - phiSummand L p ε τ s ≤
      (4*phiConstant)*τ*(quad (cov V) v/(s^2+ε^2)+δ) :=
  (eq7 hL hp he ht s (trial_dot_symmetric v V hr)).trans
    (mul_le_mul_of_nonneg_left (trial_min_mean v V s he hδ)
      (mul_nonneg (mul_nonneg (by norm_num) phiConstant_pos.le) ht))

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, page 9. The increase of the frozen penalty at the baseline -/
noncomputable section
namespace Slicing.Paper.MaxInput
open Finset Matrix MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)
open Slicing.RealMove (phiConstant phiConstant_pos)
variable {N n m k : ℕ} {ι : Type*} (s : MaxInput N n k ι) (V : Rows n m)
    {δ : ℝ}

theorem baseline_phi_sum
    (hd : (law m).real {g | trial s.d.r V g ≠ vector V g} ≤ δ) :
    (∫ g, s.Phi (s.x + trial s.d.r V g) ∂law m) - s.Phi s.x ≤
      4*phiConstant*s.τ*(s.d.weightSum (cov V) + k*δ) := by
  let f (j : Fin k) := quad (cov V) (s.d.v j) / ((s.d.ell j)^2+s.d.ε^2)
  have hf (j : Fin k) : 0 ≤ f j := by
    unfold f
    rw [← vector_variance]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hδ : 0 ≤ δ := measureReal_nonneg.trans hd
  have hτ : 0 ≤ 4*phiConstant*s.τ := mul_nonneg
    (mul_nonneg (by norm_num) phiConstant_pos.le) s.ht
  have hs : (∑ j ∈ s.d.frozenI, (f j+δ)) ≤ s.d.weightSum (cov V) + k*δ := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    apply add_le_add
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hf j)
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_finset_fin_le _)) hδ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hτ)
  have hL := zero_lt_one.trans_le s.d.L_ge
  have he := s.d.eps_pos
  have hp := s.d.p_pos
  simp only [Phi,add_sub_cancel_left,sub_self,LogData.phiPenalty,dotProduct_zero,add_zero]
  by_cases ha : s.late = true ∧ ⌈100*s.d.T⌉₊ ≤ s.q.lateSteps
  · simp only [ite_eq_left ha,Φ]
    rw [integral_finsetSum _ (fun j _ =>
      baseline_phi_integrable (s.d.v j) V (s.d.ell j) s.d.r he hL hp s.ht),
      ← sum_sub_distrib,mul_sum]
    exact sum_le_sum fun j _ => baseline_phi (s.d.v j) V (s.d.ell j) s.d.r_nn he hL hp s.ht hd
  · simp only [ite_eq_right ha,integral_zero,sub_zero]
    exact mul_nonneg hτ (sum_nonneg fun j _ => add_nonneg (hf j) hδ)

end Slicing.Paper.MaxInput
end
end

@[expose] public section

/-! # §5, page 9. The penalty (8) at the clipped Gaussian baseline trial

At an active row the summand is initially zero. The square-root
Lipschitz estimate controls it by the squared change of logarithm.
The exceptional event of a clipped coordinate uses the fixed cap. -/
noncomputable section
namespace Slicing.Paper.MaxInput
open MeasureTheory Finset Matrix Slicing.Frame Slicing.Paper.Clip
open Slicing.Body (law)
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {C d δ : ℝ}
  (s : MaxInput N n k ι) (V : Clip.Rows n m)
  (h : s.q.Rows s.rows s.c₁ C d) (ha : 0 ≤ s.d.a) (hcp : 0 ≤ s.cp)

private def trialActive := piRows s.d.L s.d.T s.q.ordinary s.q.rowRatio s.finalRange

private def onePi (j : Fin k) (g : ℝ) :=
  piRow s.d.L s.d.T s.d.a s.c₁ s.cp s.d.ε (s.target j) (s.q.rowRatio j) g

private theorem active_mem {j : Fin k} (hj : j ∈ s.trialActive) :
    j ∈ s.q.ordinary ∧ 0 < s.q.rowRatio j ∧ s.q.rowRatio j < 1 ∧
      s.d.a ≤ s.d.T / s.d.L := by
  have hL : 0 < s.d.L := by rw [s.hL]; exact zero_lt_one.trans_le s.q.hl
  have hT := s.T_pos
  rw [trialActive,piRows] at hj
  split at hj
  · rename_i hf
    obtain ⟨ho,hl,hu⟩ := mem_filter.mp hj
    refine ⟨ho,(by positivity : 0 < 1/(s.d.L*s.d.T)).trans_le hl,hu,?_⟩
    rw [s.hL,s.hT]
    exact (s.final_iff.mp hf).2
  · exact (notMem_empty _ hj).elim

include h ha hcp in
private theorem onePi_bounds {j : Fin k} (hj : j ∈ s.trialActive) (g : ℝ) :
    0 ≤ s.onePi j g ∧ s.onePi j g ≤ s.cp*(4*s.d.T^2) ∧
    s.onePi j g ≤ s.cp*(Real.log (g^2+s.d.ε^2) - Real.log ((s.d.ell j)^2+s.d.ε^2))^2 := by
  obtain ⟨ho,hf,hf',ha'⟩ := s.active_mem hj
  obtain ⟨i,hi,hj'⟩ := mem_biUnion.mp ho
  have ht : 0 < s.target j := (h.eq1 i hi).positive j hj'
  have hgap : s.c₁*s.target j ≤ |s.d.ell j| := (h.eq1 i hi).gap j hj'
  have hL : 0 < s.d.L := by rw [s.hL]; exact zero_lt_one.trans_le s.q.hl
  have hT : 1 ≤ s.d.T := by rw [s.hT]; exact s.q.tg
  obtain ⟨hb,hb'⟩ := piB_bounds hL hT ha ha' hf
  have hn : 0 ≤ s.onePi j g := by
    unfold onePi piRow psi
    exact mul_nonneg (mul_nonneg hcp hb) (le_min (sq_nonneg _) (by positivity))
  refine ⟨hn,?_,?_⟩
  · unfold onePi piRow psi
    exact mul_le_mul (mul_le_of_le_one_right hcp
      (hb'.trans (div_le_self zero_le_one hT))) (min_le_right _ _)
      (le_min (sq_nonneg _) (by positivity)) hcp
  · have hl := piRow_lipschitz hL hT ha ha' h.constants.1 hcp s.d.eps_pos ht hf hf' g (s.d.ell j)
    rw [piRow_zero hT h.constants.1 s.d.eps_pos ht hf hf' hgap,Real.sqrt_zero,sub_zero,
      Real.log_sqrt (by positivity),Real.log_sqrt (by positivity),← sub_div] at hl
    have hq := pow_le_pow_left₀ (abs_nonneg _) hl 2
    unfold onePi at hn
    rw [sq_abs,Real.sq_sqrt hn,mul_pow,sq_abs,Real.sq_sqrt (div_nonneg hcp s.T_pos.le),div_pow] at hq
    exact hq.trans (mul_le_mul (div_le_self hcp hT)
      (div_le_self (sq_nonneg _) (by norm_num)) (by positivity) hcp)

private def trialRow (j : Fin k) (g : Fin m → ℝ) :=
  s.onePi j (s.d.ell j + s.d.v j ⬝ᵥ trial s.d.r V g)

private theorem trialPi_eq (g : Fin m → ℝ) :
    s.Pi (s.x + trial s.d.r V g) = ∑ j ∈ s.trialActive, s.trialRow V j g := by
  rw [s.Pi_move]
  rfl

include h ha hcp in
private theorem trialRow_integrable (j : Fin k) (hj : j ∈ s.trialActive) :
    Integrable (s.trialRow V j) (law m) := by
  have ht := trial_continuous s.d.r V
  have hc : Continuous (s.trialRow V j) := by
    refine (piRow_continuous s.d.eps_pos _ _ _ _ _ _ _).comp
      (show Continuous (fun g => s.d.ell j + s.d.v j ⬝ᵥ trial s.d.r V g) from ?_)
    unfold dotProduct
    fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable (s.cp*(4*s.d.T^2)) (ae_of_all _ ?_)
  intro g
  obtain ⟨hn,hb,_⟩ := s.onePi_bounds h ha hcp hj (s.d.ell j + s.d.v j ⬝ᵥ trial s.d.r V g)
  rw [Real.norm_eq_abs,trialRow,abs_of_nonneg hn]
  exact hb

include h ha hcp in
theorem baseline_pi_integrable :
    Integrable (fun g => s.Pi (s.x + trial s.d.r V g)) (law m) := by
  simp_rw [s.trialPi_eq V]
  exact integrable_finsetSum _ (s.trialRow_integrable V h ha hcp)

variable (hδ : (law m).real {g | trial s.d.r V g ≠ vector V g} ≤ δ)
include h ha hcp hδ

private theorem trialRow_mean (j : Fin k) (hj : j ∈ s.trialActive) :
    (∫ g, s.trialRow V j g ∂law m) ≤ s.cp *
      (5000000 * (quad (cov V) (s.d.v j) / ((s.d.ell j)^2+s.d.ε^2)) + (4*s.d.T^2)*δ) := by
  let E := {g | trial s.d.r V g ≠ vector V g}
  let a (l : Fin m) := ∑ i, s.d.v j i * V i l
  let D (g : Fin m → ℝ) := (Real.log ((s.d.ell j+gaussian a g)^2+s.d.ε^2) -
    Real.log ((s.d.ell j)^2+s.d.ε^2))^2
  let K := 4*s.d.T^2
  have hK : 0 ≤ K := by unfold K; positivity
  have hE : MeasurableSet E := (measurableSet_eq_fun
    (trial_continuous s.d.r V).measurable (vector_continuous V).measurable).compl
  have hg := baseline_gaussian (s.d.ell j) a s.d.eps_pos
  have hi : Integrable D (law m) := hg.2.1
  have hu := (integrable_const (μ := law m) K).indicator hE
  have hd : (∫ g, D g ∂law m) ≤
      5000000 * (quad (cov V) (s.d.v j) / ((s.d.ell j)^2+s.d.ε^2)) := by
    rw [← vector_variance,← mul_div_assoc]
    exact hg.2.2.2.2
  have hb (g) : s.trialRow V j g ≤ s.cp * (D g + E.indicator (fun _ => K) g) := by
    by_cases hmem : g ∈ E
    · rw [Set.indicator_of_mem hmem]
      exact (s.onePi_bounds h ha hcp hj _).2.1.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hcp)
    have hh : trial s.d.r V g = vector V g := not_not.mp hmem
    rw [Set.indicator_of_notMem hmem,add_zero,trialRow,hh,vector_dot]
    exact (s.onePi_bounds h ha hcp hj _).2.2
  refine (integral_mono (s.trialRow_integrable V h ha hcp j hj)
    ((hi.add hu).const_mul s.cp) hb).trans ?_
  simp only [_root_.Pi.add_apply,integral_const_mul,integral_add hi hu,
    integral_indicator_const K hE,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add hd ((mul_le_mul_of_nonneg_right hδ hK).trans_eq (mul_comm _ _))) hcp

theorem baseline_pi (hd : 0 ≤ δ) :
    (∫ g, s.Pi (s.x + trial s.d.r V g) ∂law m) ≤ s.cp *
      (5000000 * (∑ j ∈ s.q.ordinary, quad (cov V) (s.d.v j) / ((s.d.ell j)^2+s.d.ε^2)) +
        k*(4*s.d.T^2)*δ) := by
  simp_rw [s.trialPi_eq V]
  rw [integral_finsetSum _ (s.trialRow_integrable V h ha hcp)]
  refine (sum_le_sum (s.trialRow_mean V h ha hcp hδ)).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_) hcp
  · refine sum_le_sum_of_subset_of_nonneg (fun _ hj => (s.active_mem hj).1) ?_
    intro j _ _
    rw [← vector_variance]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  · rw [mul_assoc (k:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_finset_fin_le _)) (by positivity)

end Slicing.Paper.MaxInput
end
end

@[expose] public section

/-! # Section 5, p. 9. Numerical bounds for clipping at the baseline

N is the original dimension. The cap Λ ≤ 9pr permits using L/2 as
the tail parameter. The resulting clipping probability and the trace
estimate give the logarithm error with M₀ = N¹². -/
noncomputable section
namespace Slicing.Paper.LogData
open Finset Matrix MeasureTheory Clip
open Slicing.Body (law)
variable {N n m k : ℕ} (d : LogData n k) (V : Clip.Rows n m)

theorem trial_row_cap (hΛ₀ : 0 ≤ d.Λ) (hΛ : d.Λ ≤ 9*d.p*d.r)
    (hv : d.baseAllowed (cov V)) (i : Fin n) :
    (∑ l, V i l^2) ≤ d.r^2/(d.L/2)^12 := by
  have hp := d.p_pos
  have hl := zero_lt_one.trans_le d.L_ge
  have hi := hv.2 i
  simp only [cov,Matrix.of_apply,← sq] at hi
  refine hi.trans ?_
  field_simp
  nlinarith only [pow_le_pow_left₀ hΛ₀ hΛ 2,sq_nonneg (d.p*d.r)]

theorem trial_trace_le (hn : n ≤ N) (hL' : 100 ≤ d.L) (hr' : d.r ≤ 1)
    (hΛ₀ : 0 ≤ d.Λ) (hΛ : d.Λ ≤ 9*d.p*d.r) (hv : d.baseAllowed (cov V)) :
    (cov V).trace ≤ (N:ℝ) := by
  have h₁ : 1 ≤ d.L/2 := by linarith only [hL']
  have hd : d.r^2/(d.L/2)^12 ≤ 1 := div_le_one_of_le₀
    ((pow_le_one₀ d.r_nn hr').trans (one_le_pow₀ h₁)) (by positivity)
  calc
    _ ≤ ∑ _i : Fin n, (1:ℝ) := by
      rw [trace]
      refine sum_le_sum fun i _ => ?_
      simpa only [Matrix.diag_apply,cov,Matrix.of_apply,← sq] using
        (d.trial_row_cap V hΛ₀ hΛ hv i).trans hd
    _ = n := by simp
    _ ≤ (N:ℝ) := Nat.cast_le.mpr hn

private theorem exponent_le {u : ℝ} (hu : 100 ≤ u) :
    -(u/2)^12/128 ≤ -(14*u) := by
  have hu' : 50 ≤ u/2 := by linarith only [hu]
  have h₁ : 1 ≤ u/2 := by linarith only [hu]
  have hh : (50:ℝ)^3 * (u/2) ≤ (u/2)^12 := by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 50) hu' 3) (zero_le_one.trans h₁)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ h₁ (by decide)
  linarith only [hh,hu]

theorem trial_rare (hN : 100 ≤ N) (hn : n ≤ N)
    (hL : d.L = Slicing.L N) (hL' : 100 ≤ d.L) (hr : 0 < d.r)
    (hΛ₀ : 0 ≤ d.Λ) (hΛ : d.Λ ≤ 9*d.p*d.r) (hv : d.baseAllowed (cov V)) :
    (law m).real {g | trial d.r V g ≠ vector V g} ≤ 1/(N:ℝ)^12 := by
  have hN' : 100 ≤ (N:ℝ) := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ) := by linarith only [hN']
  have h₁ : 1 ≤ d.L/2 := by linarith only [hL']
  have he : Real.exp (-(14*d.L)) = ((N:ℝ)^14)⁻¹ := by
    rw [hL,Slicing.L,Real.exp_neg,show (14:ℝ) = ((14:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
      Real.exp_log hpos]
  refine (trial_tail V hr h₁ (d.trial_row_cap V hΛ₀ hΛ hv)).trans ?_
  calc
    _ ≤ 2*(N:ℝ)*Real.exp (-(14*d.L)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num))
        (Real.exp_le_exp.mpr (exponent_le hL')) (Real.exp_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [he]
      field_simp
      linarith only [hN']

private theorem clipping_log {x : ℝ} (hx : 100 ≤ x) :
    Real.log (2 + 2*x^12 / ((x⁻¹)^10)^2) ≤ 33*x := by
  have h₀ : 0 < x := by linarith only [hx]
  have h₁ : 1 ≤ x := by linarith only [hx]
  have he : 2 + 2*x^12 / ((x⁻¹)^10)^2 ≤ x^33 := by
    rw [show 2*x^12 / ((x⁻¹)^10)^2 = 2*x^32 by field_simp]
    have hm := mul_le_mul_of_nonneg_right hx (show 0 ≤ x^32 by positivity)
    rw [pow_succ x 32]
    linarith only [hm,one_le_pow₀ h₁ (n := 32)]
  refine (Real.log_le_log (by positivity) he).trans ?_
  rw [Real.log_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self h₀.le) (by norm_num)

theorem trial_error_le (hN : 100 ≤ N) (hε : d.ε = ((N:ℝ)⁻¹)^10)
    (htr : (cov V).trace ≤ (N:ℝ)) :
    (1/(N:ℝ)^12)*Real.log (2 + 2*(N:ℝ)^12/d.ε^2) +
      (cov V).trace/(N:ℝ)^12 ≤ 1/(N:ℝ)^4 := by
  have hx : 100 ≤ (N:ℝ) := by exact_mod_cast hN
  have h₀ : 0 < (N:ℝ) := by linarith only [hx]
  have h₁ : 1 ≤ (N:ℝ) := by linarith only [hx]
  have hh : 33*(N:ℝ) + N ≤ (N:ℝ)^8 := by
    refine le_trans ?_ (pow_le_pow_right₀ h₁ (show 2 ≤ 8 by decide))
    nlinarith only [hx]
  rw [hε,div_mul_eq_mul_div,one_mul,← add_div]
  refine (div_le_div_of_nonneg_right
    ((add_le_add (clipping_log hx) htr).trans hh) (by positivity : 0 ≤ (N:ℝ)^12)).trans_eq ?_
  field_simp

end Slicing.Paper.LogData
end
end

@[expose] public section

/-! # §5, page 9. The noninitial estimate for A* -/
noncomputable section
namespace Slicing.Paper.MaxInput
open MeasureTheory Matrix Finset Slicing.Frame Clip
open Slicing.Body (law)
open Slicing.RealMove (phiConstant phiConstant_pos)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {C d : ℝ}

structure Baseline (s : MaxInput N n k ι) (C d : ℝ) : Prop where
  rows : s.q.Rows s.rows s.c₁ C d
  hN : 100 ≤ N
  hn : n ≤ N
  hk : k ≤ N
  norm : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1
  ε : s.d.ε = ((N:ℝ)⁻¹)^10
  hr : 0 < s.d.r
  hr' : s.d.r ≤ 1
  hΛ₀ : 0 ≤ s.d.Λ
  hΛ : s.d.Λ ≤ 9*s.d.p*s.d.r
  ha : 0 ≤ s.d.a
  ha' : s.d.a ≤ 1/100
  hcp : 0 ≤ s.cp
  hcp' : s.cp ≤ 1
  ht : s.τ ≤ 1
  hL : 100 ≤ s.d.L
  large : (1+C/s.c₁^2)*(1+phiConstant)*(1+s.q.M^2) ≤ s.d.L
  hphi : phiConstant ≤ (N:ℝ)

namespace Baseline
variable (b : s.Baseline C d)
include b

theorem absorb {S : Cov n} (hs : S.PosSemidef) :
    3/2*s.d.a*s.d.p*S.trace +
      (19456+4*phiConstant*s.τ+5000000*s.cp)*s.d.weightSum S ≤ s.d.p*s.d.L^6*S.trace := by
  have hc : 0 ≤ 19456+4*phiConstant*s.τ+5000000*s.cp := by
    have := phiConstant_pos
    have := b.hcp
    have := s.ht
    positivity
  have hf : s.d.weightSum S ≤
      (C/s.c₁^2)*(s.q.earlyBound+15*s.q.p*s.q.mStar)*S.trace := by
    rw [s.weightSum_eq]
    exact b.rows.baseline_frame_total s.d.eps_pos hs
  have hp := s.baseline_price b.rows b.ha' b.hcp' b.ht b.hL b.large
  linarith only [mul_le_mul_of_nonneg_left hf hc,mul_le_mul_of_nonneg_right hp hs.trace_nonneg]

set_option maxHeartbeats 1000000 in
theorem test (w : Move s.data) (V : Rows n n) (hv : s.d.baseAllowed (cov V)) :
    s.d.Fx 0 0 + s.d.baseIncrease (cov V) -
      384*s.d.E.card - 1 - s.Phi s.x ≤ w.Astar := by
  have ht := s.d.trial_trace_le V b.hn b.hL b.hr' b.hΛ₀ b.hΛ hv
  have hd := s.d.trial_rare V b.hN b.hn s.hL b.hL b.hr b.hΛ₀ b.hΛ hv
  have he := s.d.trial_error_le V b.hN b.ε ht
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 100) b.hN
  have hf := s.d.trial_log_lower V b.hr (by positivity : 0 < (N:ℝ)^12) b.norm hd he
  have hφ := s.baseline_phi_sum V hd
  have hπ := s.baseline_pi V b.rows b.ha b.hcp hd (by positivity)
  rw [← s.weightSum_eq] at hπ
  have hm := s.baseline_max w V b.ha
  have herr := s.baseline_errors b.hN b.hk b.hcp' b.ht b.hphi
  have hp := b.absorb hv.1
  rw [s.d.baseIncrease_eq hv.1,show s.d.allowance.basePrice = s.d.p*s.d.L^6 from rfl]
  linarith only [hf,hφ,hπ,hm,herr,hp]

/-- The maximizer in (9) is within Φ(x) + 385 e of the baseline.
When e = 0, the test is zero, with no Gaussian error. -/
theorem lower (w : Move s.data) :
    s.d.Fxbase - 385*s.d.E.card - s.Phi s.x ≤ w.Astar := by
  by_cases he : s.d.E = ∅
  · simpa only [he,card_empty,Nat.cast_zero,mul_zero,sub_zero] using
      (show s.d.Fxbase - s.Phi s.x ≤ w.Astar from
        (sub_le_sub (s.d.no_exceptions he) le_rfl).trans (s.lower b.rows w))
  obtain ⟨S,hS,heq,_⟩ := s.d.baseline_attained
  obtain ⟨V,hV⟩ := factor hS.1
  have hc : cov V = S := by
    rw [← hV]
    ext i j
    simp [Frame.gram,cov,Matrix.mul_apply]
  rw [s.d.Fxbase_eq,heq,← hc]
  have hcard : (1:ℝ) ≤ s.d.E.card := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  linarith only [hcard,b.test w V (hc.symm ▸ hS)]

end Baseline
end Slicing.Paper.MaxInput
end
end

@[expose] public section

/-! # §5, page 10. Equations (22) and (23) at a noninitial step -/
noncomputable section
namespace Slicing.Paper.MaxInput
open Finset Matrix Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {C d : ℝ}
    {s : MaxInput N n k ι}

theorem Pi_nonneg (s : MaxInput N n k ι) (ha : 0 ≤ s.d.a) (hcp : 0 ≤ s.cp)
    (Y : Fin n → ℝ) : 0 ≤ s.Pi (s.x + Y) := by
  cases h : s.finalRange with
  | false => rw [s.Pi_before h]
  | true =>
    rw [s.Pi_final h]
    have hT : 1 ≤ s.d.T := s.hT.symm ▸ s.q.tg
    have hL := zero_lt_one.trans_le s.d.L_ge
    apply mul_nonneg hcp
    apply sum_nonneg
    intro j hj
    have hf : 0 < s.q.rowRatio j :=
      lt_of_lt_of_le (by have := s.T_pos; positivity) (mem_filter.mp hj).2.1
    apply mul_nonneg (piB_bounds hL hT ha (by rw [s.hL,s.hT]; exact (s.final_iff.mp h).2) hf).1
    exact le_min (sq_nonneg _) (by positivity)

def gamma (s : MaxInput N n k ι) := s.d.beta + 385*s.d.E.card + s.Phi s.x

theorem gamma_le (s : MaxInput N n k ι) (hB : s.data.d.betaPlus ≤ s.q.B)
    (hC : 385 ≤ s.d.Cf*s.d.T) : s.gamma ≤ s.q.B := by
  rw [s.betaPlus] at hB
  unfold gamma
  linarith only [hB,mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg s.d.E.card),
    mul_nonneg s.hCh (Nat.cast_nonneg s.d.ed)]

theorem Baseline.eq23 (b : s.Baseline C d) (w : Move s.data) :
    w.Eq23 s.gamma s.d.gap := by
  intro Y S _
  change s.d.Fx Y S - s.d.A Y - 3/2*s.d.a*s.d.p*(∑ i, (Y i)^2) ≤
    w.Astar + s.d.p*S.trace + s.gamma - 1/2*s.d.a*s.d.p*(∑ i, (Y i)^2) - s.d.gap Y S
  unfold gamma LogData.gap
  linarith only [b.lower w]

theorem Baseline.eq22 (b : s.Baseline C d) (w : Move s.data)
    (hB : s.data.d.betaPlus ≤ s.q.B) (hC : 385 ≤ s.d.Cf*s.d.T)
    (hb : 0 < s.q.B) (ha : 0 < s.d.a) : w.Eq22 := by
  refine w.eq22_of_eq23 (b.eq23 w) (fun _ _ ht => s.d.gap_nonneg ht)
    (s.gamma_le hB hC) hb b.hr ha s.T_pos ?_ (s.Pi_nonneg ha.le b.hcp _)
  change 0 ≤ s.Phi (s.x+w.Dstar)
  rw [s.Phi_move]
  exact (s.d.phiPenalty_bounds s.ht _ _ _).1

end Slicing.Paper.MaxInput
end
end

@[expose] public section

/-! # Section 5, p. 10. Trial at the initial input

Scale the outer product and the test covariance together before applying
Lemma 2. The same scale controls the logarithmic comparison, the radius
of the trial and its mean squared length. -/
noncomputable section
namespace Slicing.Paper.Clip
open Finset Matrix MeasureTheory Slicing.Frame
variable {n k : ℕ} {S : Cov n} {ε : ℝ}

def initialCov (Y : Fin n → ℝ) (S : Cov n) : Cov n :=
  ((32:ℝ)^2)⁻¹ • (vecMulVec Y Y + S)

theorem initialCov_psd (Y : Fin n → ℝ) (hs : S.PosSemidef) :
    (initialCov Y S).PosSemidef := by
  have h : (vecMulVec Y Y).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star Y
  exact (h.add hs).smul (by positivity)

theorem initialCov_trace (Y : Fin n → ℝ) (S : Cov n) :
    (initialCov Y S).trace = ((∑ i, (Y i)^2) + S.trace)/(32:ℝ)^2 := by
  simp only [initialCov,trace_smul,smul_eq_mul,trace_add,trace_vecMulVec,dotProduct,← sq,
    inv_mul_eq_div]

theorem initialCov_quad (Y : Fin n → ℝ) (S : Cov n) (v : Fin n → ℝ) :
    quad (initialCov Y S) v = ((v ⬝ᵥ Y)^2 + quad S v)/(32:ℝ)^2 := by
  rw [← outer_quad]
  simp only [initialCov,quad,smul_mulVec,add_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul,inv_mul_eq_div]

theorem initialCov_score (Y : Fin n → ℝ) (hs : S.PosSemidef) (v : Fin n → ℝ)
    (g : ℝ) (he : 0 < ε) :
    Real.log ((g + v ⬝ᵥ Y)^2 + quad S v + ε^2) ≤
      Real.log (g^2 + quad (initialCov Y S) v + ε^2) + 12 := by
  have hq := quad_nn hs v
  have h₂ : Real.log ((2:ℝ)^12) ≤ 12 := by
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [initialCov_quad]
  refine le_trans ?_ (add_le_add le_rfl h₂)
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  linarith only [hq, sq_nonneg (g - v ⬝ᵥ Y), sq_nonneg g, sq_nonneg (v ⬝ᵥ Y), sq_nonneg ε]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Fin n → ℝ} {Y : Fin n → ℝ} {d : LogData n k}

theorem initialCov_cap (had : d.allowed Y S) (hcap : d.Γ/d.p^2 ≤ d.r^2) (i : Fin n) :
    8*Real.sqrt (initialCov Y S i i) ≤ d.r/2 := by
  have hy : |Y i| ≤ d.r := by
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg d.r_nn).mp had.1 i
  have hy' : Y i^2 ≤ d.r^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg d.r_nn])
  have hs := (had.2.2 i).trans hcap
  have hb : initialCov Y S i i ≤ (d.r/16)^2 := by
    simp only [initialCov,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,
      vecMulVec_apply,← sq]
    linarith only [hy',hs,sq_nonneg d.r]
  have hr := d.r_nn
  have h := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq (by positivity)] at h
  linarith only [h]

namespace Good

theorem initial_Z_norm (h : Good (initialCov Y S) P Z) (had : d.allowed Y S)
    (hcap : d.Γ/d.p^2 ≤ d.r^2) (x : Ω) : ‖Z x‖ ≤ d.r/2 := by
  have hr := d.r_nn
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ d.r/2)).mpr
  exact fun i => (Real.norm_eq_abs _).trans_le
    ((h.bound x i).trans (initialCov_cap had hcap i))

theorem initial_norm (h : Good (initialCov Y S) P Z) (had : d.allowed Y S)
    (hcap : d.Γ/d.p^2 ≤ d.r^2) (t : Ω × ℝ) : ‖coef Z t‖ ≤ d.r/2 := by
  have hr := d.r_nn
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ d.r/2)).mpr
  exact fun i => (Real.norm_eq_abs _).trans_le
    ((coef_bound h.bound t i).trans (initialCov_cap had hcap i))

variable [IsProbabilityMeasure P]

theorem initial_moment (h : Good (initialCov Y S) P Z) :
    Integrable (fun t => ∑ i, (coef Z t i)^2) (P.prod unif) ∧
    (∫ t, ∑ i, (coef Z t i)^2 ∂P.prod unif) ≤ ((∑ i, (Y i)^2) + S.trace)/512 := by
  have hi (i : Fin n) (_ : i ∈ univ) :
      Integrable (fun t => (coef Z t i)^2) (P.prod unif) :=
    bounded_sq_integrable ((measurable_pi_apply i).comp (coef_measurable h.meas))
      (fun t => coef_bound h.bound t i) _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  calc
    _ ≤ ∑ i, 2 * initialCov Y S i i := sum_le_sum fun i _ =>
      (coef_moment h.meas h.bound P i).trans (h.moment i)
    _ = 2 * (initialCov Y S).trace := by rw [← mul_sum]; rfl
    _ = _ := by rw [initialCov_trace]; ring

end Good
end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # Section 5, p. 10. Comparison at initialization

Use Lemma 2 at the scaled covariance of the whole test. For every
realization the displacement belongs to the half-radius box, so all
three penalties in (9) vanish. Integration then gives the comparison. -/
noncomputable section
namespace Slicing.Paper
open Finset MeasureTheory Matrix Slicing.Frame Clip
variable {N n k : ℕ} {ι : Type*} {Y : Fin n → ℝ} {S : Cov n}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Fin n → ℝ}

namespace MaxInput
variable (s : MaxInput N n k ι)

theorem initial_P_zero (D : Fin n → ℝ) (hd : ‖D‖ ≤ s.d.r/2) :
    s.data.P D = 0 := by
  have hi : ‖D‖ / s.data.d.r ≤ 3/4 := by
    change ‖D‖ / s.d.r ≤ _
    rcases s.d.r_nn.eq_or_lt with h|h
    · rw [← h,div_zero]
      norm_num
    · exact (div_le_iff₀ h).mpr (hd.trans (by linarith only [h]))
  have ht : 0 < s.data.d.T := s.T_pos
  rw [MoveData.P,max_eq_right (sub_nonpos.mpr hi)]
  split
  · rw [mul_zero,Real.zero_rpow (by positivity),mul_zero]
  · simp

theorem initial_max (w : Move s.data) (he : s.q.now < s.q.lateStart)
    (hA : s.d.A = 0) (D : Fin n → ℝ) (hd : ‖D‖ ≤ s.d.r/2) :
    s.d.Fx D 0 ≤ w.Astar + 3/2*s.d.a*s.d.p*(∑ i, (D i)^2) := by
  have hf : s.finalRange = false := by simp [finalRange,not_le.mpr he]
  have hm := s.eq9 w D (hd.trans (by linarith only [s.d.r_nn]))
  rw [hA,LinearMap.zero_apply,sub_zero,s.initial_P_zero D hd,sub_zero,
    ← s.Phi_move,← s.Pi_move,s.Phi_early he,s.Pi_before hf,sub_zero,sub_zero] at hm
  exact sub_le_iff_le_add.mp hm

theorem initial_mean_le (w : Move s.data) (he : s.q.now < s.q.lateStart)
    (hA : s.d.A = 0) (hcap : s.d.Γ/s.d.p^2 ≤ s.d.r^2)
    (ha : 0 ≤ s.d.a) (had : s.d.allowed Y S) (h : Good (initialCov Y S) P Z)
    (hi : Integrable (fun t => s.d.Fx (coef Z t) 0) (P.prod unif)) :
    (∫ t, s.d.Fx (coef Z t) 0 ∂P.prod unif) ≤
      w.Astar + 3*s.d.a*s.d.p/1024*((∑ i, (Y i)^2) + S.trace) := by
  obtain ⟨hj,hm⟩ := h.initial_moment
  have hu := integral_mono hi ((integrable_const w.Astar).add
    (hj.const_mul (3/2*s.d.a*s.d.p)))
    (fun t => s.initial_max w he hA _ (h.initial_norm had hcap t))
  rw [integral_add' (integrable_const _) (hj.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul] at hu
  have hp := s.d.p_pos
  refine hu.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left hm (show 0 ≤ 3/2*s.d.a*s.d.p by positivity)).trans_eq
    (by ring)

end MaxInput

theorem LogData.initial_mean_ge (d : LogData n k) (hs : S.PosSemidef)
    (h : Good (initialCov Y S) P Z) :
    Integrable (fun t => d.Fx (coef Z t) 0) (P.prod unif) ∧
      d.Fx Y S ≤ (∫ t, d.Fx (coef Z t) 0 ∂P.prod unif) + 85*k := by
  have hi (j : Fin k) (_ : j ∈ univ) :
      Integrable (fun t => d.realLog j (coef Z t)) (P.prod unif) :=
    h.initial_log_integrable (d.v j) (d.ell j) d.eps_pos
  simp_rw [d.Fx_real]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,
    show 85*(k:ℝ) = ∑ _j : Fin k, (85:ℝ) by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm],← sum_add_distrib]
  unfold LogData.Fx
  apply sum_le_sum
  intro j _
  have hq := quad_nn (initialCov_psd Y hs) (d.v j)
  have h₁ := initialCov_score Y hs (d.v j) (d.ell j) d.eps_pos
  have h₂ := h.initial_log (d.v j) (d.ell j) d.eps_pos hq
  unfold LogData.realLog
  linarith only [h₁,h₂]

namespace MaxInput
variable (s : MaxInput N n k ι)

/-- The estimate before relaxing the two quadratic coefficients. -/
theorem initialization_sharp (w : Move s.data) (he : s.q.now < s.q.lateStart)
    (hA : s.d.A = 0) (hcap : s.d.Γ/s.d.p^2 ≤ s.d.r^2)
    (ha : 0 ≤ s.d.a) (had : s.d.allowed Y S) :
    s.d.Fx Y S ≤ w.Astar + 3*s.d.a*s.d.p/1024*((∑ i, (Y i)^2) + S.trace) + 85*k := by
  obtain ⟨Z,h⟩ := lemma_two (initialCov_psd Y had.2.1)
  obtain ⟨hi,hl⟩ := s.d.initial_mean_ge had.2.1 h
  exact hl.trans (add_le_add (s.initial_mean_le w he hA hcap ha had h hi) le_rfl)

theorem initialization (w : Move s.data) (he : s.q.now < s.q.lateStart)
    (hA : s.d.A = 0) (hcap : s.d.Γ/s.d.p^2 ≤ s.d.r^2)
    (ha : 0 ≤ s.d.a) (had : s.d.allowed Y S) :
    s.d.Fx Y S ≤ w.Astar + (3*s.d.a*s.d.p/8)*(∑ i, (Y i)^2) +
      3*s.d.a*s.d.p*S.trace + 85*k := by
  have hp := mul_nonneg ha s.d.p_pos.le
  have hY : 0 ≤ ∑ i, (Y i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [s.initialization_sharp w he hA hcap ha had,
    mul_nonneg hp hY,mul_nonneg hp had.2.1.trace_nonneg]

end MaxInput
end Slicing.Paper
end
end

@[expose] public section

/-! # §5, page 10. Equations (22) and (23) at the initial input -/
noncomputable section
namespace Slicing.Paper.MaxInput
open Finset Matrix Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}

structure Initial (s : MaxInput N n k ι) : Prop where
  early : s.q.now < s.q.lateStart
  slope : s.d.A = 0
  cap : s.d.Γ/s.d.p^2 ≤ s.d.r^2
  radius : 0 < s.d.r
  ha : 0 < s.d.a
  ha' : s.d.a ≤ 1/100
  budget : 0 < s.q.B
  large : 170*k ≤ s.q.B

namespace Initial
variable (h : Initial s)
include h

theorem eq23 (w : Move s.data) : w.Eq23 (s.q.B/2) (fun _ _ => 0) := by
  intro Y S had
  change s.d.allowed Y S at had
  change s.d.Fx Y S - s.d.A Y - 3/2*s.d.a*s.d.p*(∑ i, (Y i)^2) ≤
    w.Astar + s.d.p*S.trace + s.q.B/2 - 1/2*s.d.a*s.d.p*(∑ i, (Y i)^2) - 0
  rw [h.slope,LinearMap.zero_apply]
  have hp := mul_nonneg s.d.p_pos.le had.2.1.trace_nonneg
  have hn : 0 ≤ ∑ i, (Y i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [s.initialization w h.early h.slope h.cap h.ha.le had, h.large,
    mul_nonneg (mul_nonneg h.ha.le s.d.p_pos.le) hn,
    hp,mul_le_mul_of_nonneg_right h.ha' hp]

theorem eq22 (w : Move s.data) : w.Eq22 := by
  refine w.eq22_of_eq23 (h.eq23 w) (fun _ _ _ => le_rfl)
    (half_le_self h.budget.le) h.budget h.radius h.ha s.T_pos ?_ ?_
  · exact (s.Phi_early h.early _).symm.le
  · have hf : s.finalRange = false := by simp [finalRange,not_le.mpr h.early]
    exact (s.Pi_before hf _).symm.le

end Initial
end Slicing.Paper.MaxInput
end
end

@[expose] public section

/-! # §6. Applying the radial estimates to the maximizer of (9)

At early inputs both activated penalties vanish identically. In particular
the maximizer in the simultaneous row bounds is the same maximizer as in
the comparison for the budget. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Frame RealMove
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {P : Height.Params s.data}

/-- The data at the start of §6. In the initial case (5) is not assumed. -/
structure EarlyInput (s : MaxInput N n k ι) : Prop where
  before : s.q.now < s.q.lateStart
  initial : s.q.now = 0 → s.Initial
  ordinary : s.q.now ≠ 0 → (∃ C d, s.Baseline C d) ∧ s.data.d.betaPlus ≤ s.q.B
  cf : 385 ≤ s.d.Cf*s.d.T
  positive : 0 < s.q.B

namespace EarlyInput
variable (h : EarlyInput s)

include h in
theorem before_final : s.finalRange = false := by
  have hb := h.before
  simp [MaxInput.finalRange,not_le.mpr hb]

include h in
theorem penalties : s.data.penalties = radial s.q.B s.d.r 16 2 := by
  ext Y
  rw [MoveData.penalties,s.data.P_before h.before_final]
  change radial s.q.B s.d.r 16 2 Y + s.Phi _ + s.Pi _ = _
  rw [s.Phi_early h.before,s.Pi_before h.before_final,add_zero,add_zero]

def radialOpt (w : Move s.data) : Optimum s.data.d.allowance (radial s.q.B s.d.r 16 2) where
  D := w.Dstar
  feasible := w.optimum.feasible
  maximal := by
    intro Y hY
    rw [← h.penalties]
    exact w.optimum.maximal Y hY

include h

theorem exceptions : (s.d.E.card:ℝ) ≤ s.q.B := by
  by_cases hi : s.q.now = 0
  · have hh : (s.d.E.card:ℝ) ≤ k := by exact Nat.cast_le.mpr (by simpa using card_le_univ s.d.E)
    linarith only [hh,(h.initial hi).large,Nat.cast_nonneg (α:=ℝ) k]
  exact (s.data.d.exception_count (h.ordinary hi).2).2

theorem eq23 (w : Move s.data) : w.Eq23 s.q.B (fun _ _ => 0) := by
  intro Y S ha
  by_cases hi : s.q.now = 0
  · linarith only [(h.initial hi).eq23 w Y S ha,s.q.bn]
  obtain ⟨⟨C,d,b⟩,hb⟩ := h.ordinary hi
  linarith only [b.eq23 w Y S ha,s.gamma_le hb h.cf,s.d.gap_nonneg ha]

theorem eq22 (w : Move s.data) (P : Height.Params s.data) : w.Eq22 := by
  have hr : 0 < s.data.d.r := by
    have := P.hΛ
    have := P.drad_pos
    have := s.data.d.p_pos
    rw [P.hr]
    positivity
  exact w.eq22_of_eq23 (h.eq23 w) (fun _ _ _ => le_rfl) le_rfl
    h.positive hr P.ha P.T_pos (s.Phi_early h.before _).symm.le
    (s.Pi_before h.before_final _).symm.le

theorem delta (w : Move s.data) : (h.radialOpt w).delta ≤ s.q.B := by
  obtain ⟨D,U,ha,he⟩ := s.data.d.test.attained
  have h₁ : (h.radialOpt w).delta = s.data.d.test.best - w.Astar := by
    rw [← w.optimum_delta,Optimum.delta,Optimum.delta,w.optimum_D,h.penalties]
    rfl
  rw [h₁,he,s.data.d.payoff_eq]
  have ht := h.eq23 w D (gram U) ((s.data.d.allowed_gram_iff _ _).mpr ha)
  linarith only [ht]

end EarlyInput
end Slicing.Paper
end
end

@[expose] public section

/-! # §6. The two covariance scales used in the radial argument -/
noncomputable section
namespace Slicing.Paper
open Finset Slicing.Frame RealMove
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data}

namespace Height.Params
variable {m : MoveData n k} (P : Params m)

include P in
theorem early_radius : 0 < m.d.r := by
  have := P.hΛ
  have := P.drad_pos
  have := m.d.p_pos
  rw [P.hr]
  positivity

include P in
theorem early_ap : 0 ≤ m.d.test.ap ∧ m.d.test.ap ≤ m.d.test.p :=
  ⟨mul_nonneg P.ha.le m.d.p_pos.le, mul_le_of_le_one_left m.d.p_pos.le
    (P.ha'.trans (by norm_num))⟩

theorem cap_upper (hc : P.cR ≤ 1/324) : m.d.Γ/m.d.p^2 ≤ (m.d.r/2)^2 := by
  have ht : 1 ≤ m.d.T := by linarith only [P.ht]
  have hg : m.d.Γ ≤ P.cR*m.d.Λ^2 := by
    rcases P.hΓ with he|he
    · exact he.le
    rw [he]
    exact div_le_self (mul_nonneg P.hR.le (sq_nonneg _)) (one_le_pow₀ ht)
  rw [P.hr]
  calc
    _ ≤ 1/324*m.d.Λ^2/m.d.p^2 :=
      div_le_div_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))
        (sq_nonneg _)
    _ = (1*m.d.Λ/(9*m.d.p)/2)^2 := by ring
    _ ≤ _ := by
      have := m.d.p_pos
      have := P.hΛ
      gcongr
      exact P.hd

theorem cap_lower (hs : P.scheduled) (ha : 1/P.α ≤ m.d.T) :
    (m.d.r/m.d.T^2)^2 ≤ m.d.Γ/m.d.p^2 := by
  have ht := P.T_pos
  have hp := m.d.p_pos
  have ht₁ : 1 ≤ m.d.T := by linarith only [P.ht]
  have h₀ : 1 ≤ P.α*m.d.T := (div_le_iff₀' P.hα).mp ha
  have h₁ : 1 ≤ 81*P.cR*m.d.T^2 := by
    have hg := mul_le_mul_of_nonneg_right P.hα' ht.le
    have he := mul_le_mul_of_nonneg_left (le_self_pow₀ ht₁ (by decide : 2 ≠ 0)) P.hR.le
    linarith only [h₀,hg,he]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg m.d.Λ)
  rw [P.hr]
  rcases hs with ⟨hg,hd⟩|⟨hg,hd⟩
  · have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ P.drad_pos.le hd 2)
      (sq_nonneg m.d.Λ)
    have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg m.d.T)
    rw [hg]
    field_simp
    linarith only [h₃,h₄]
  rw [hg,hd]
  field_simp
  linarith only [h₂]

end Height.Params

namespace EarlyInput
variable (h : EarlyInput s) (w : Move s.data) (P : Height.Params s.data)
include h

theorem covariance (hc : P.cR ≤ 1/324) :
    CovarianceAt s.d.test w.Dstar w.J₀ (dyadicLevels s.q.mStar) s.q.B := by
  intro t ht S hS
  rw [show 167772160*s.q.B = 41943040*(4*s.q.B) by ring]
  exact radial_covariance (h.radialOpt w) s.q.bn (by norm_num) (by norm_num)
    P.early_radius P.early_ap.1 P.early_ap.2 (P.cap_upper hc) (h.delta w)
    ((dyadic_bounds s.q.star_ge ht).1.trans (le_max_right _ _)) hS

end EarlyInput
end Slicing.Paper
end
end

@[expose] public section

/-! # §12. Retaining the optimizer at height one

At a restart keep the ratios between the regularized denominators at
the level-one optimizer and their original values. Their logarithms
have bounded sum. With these ratios included, the frame bound applies
to *all* rows and has no diagonal constraint on the testing covariance.
-/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.Frame
variable {n k : ℕ} {x : LogTest n k} {D : Fin n → ℝ} {J₀ : Finset (Fin n)}
  {H : Finset ℝ} {d : ℝ → ℝ} {B Γ : ℝ}

def RestartFrame (x : LogTest n k) (D : Fin n → ℝ) (F : Finset (Fin n)) (B : ℝ) : Prop :=
  ∃ e : Fin k → ℝ, (∀ j, 1 ≤ e j) ∧ (∑ j, Real.log (e j)) ≤ 167772160*B ∧
    ∀ z : Fin n → ℝ, (∀ i ∉ F, z i = 0) →
      (∑ j, (response x z j)^2 / regular x D j / e j) ≤ 18*x.p*sqLen z

private theorem restart_height (hp : 0 < x.p) (hΓ : 0 < Γ)
    (hcap : x.cap = Γ/x.p^2) (hcov : CovarianceAt x D J₀ H B) (h₁ : 1 ∈ H) :
    ∃ (J : Finset (Fin n)) (I : Finset (Fin k)), Disjoint J₀ J ∧
      (J.card:ℝ) ≤ 167772160*x.p*B/Γ ∧ (I.card:ℝ) ≤ 671088640*B ∧
      RestartFrame x D ((univ \ J₀) \ J) B ∧
      ∀ z : Fin n → ℝ, (∀ i ∈ J₀ ∪ J, z i = 0) →
        (∑ j ∈ univ \ I, (response x z j)^2 / regular x D j) ≤ 36*x.p*sqLen z := by
  let d i := cutCap J₀ x.cap i / 2^2
  have hc : 0 < x.cap := hcap.symm ▸ div_pos hΓ (sq_pos_of_pos hp)
  have hd (i) : 0 ≤ d i := by
    unfold d cutCap
    split <;> positivity
  have hf (i) (hi : i ∈ univ \ J₀) : x.cap / 2^2 ≤ d i := by
    simp [d,cutCap,(mem_sdiff.mp hi).2]
  have hb (T : Cov n) (ht : feasible d T) :
      logGain x.normal (regular x D) T ≤ 167772160*B/2 + 4*2*x.p*T.trace := by
    have h := hcov 1 h₁ T
    rw [max_eq_left (by norm_num : (1:ℝ) ≤ 2)] at h
    exact h ht
  obtain ⟨S,hs,hmax⟩ := attained (reg_pos x D) hd x.normal (2*(4*2*x.p))
  have hn : 0 ≤ logGain x.normal (regular x D) S - 2*(4*2*x.p)*S.trace := by
    rw [logGain_eq (reg_pos x D) hs.1]
    exact sub_nonneg.mpr (hmax 0 ⟨Matrix.PosSemidef.zero,hd⟩)
  have hlog : logGain x.normal (regular x D) S ≤ 167772160*B := by
    linarith only [hn,hb S hs]
  have hpair := pairing_le_logGain (reg_pos x D) hs.1 x.normal
  have ht (T : Cov n) (hT : feasible d T) :
      pairing x.normal (regular x D) S T - 2*(4*2*x.p)*T.trace ≤ 167772160*B/2 :=
    (support (reg_pos x D) hs hmax hT).trans
      (by linarith only [hpair,hb S hs,mul_nonneg hp.le hs.1.trace_nonneg])
  obtain ⟨J,hsub,hJ,hz⟩ := pack_on (l := 2*x.p) (univ \ J₀) hd hf
    (by positivity) (by positivity) ht
  obtain ⟨I,hI,hi⟩ := omit_rows (B := 167772160*B/2) (reg_pos x D) hs.1
    (hpair.trans (hlog.trans_eq (by ring)))
  refine ⟨J,I,disjoint_left.mpr (fun _ hu hv => (mem_sdiff.mp (hsub hv)).2 hu),
    hJ.trans_eq ?_,by linarith only [hI],?_,?_⟩
  · rw [hcap]
    field_simp
  · refine ⟨fun j => 1 + quad S (x.normal j) / regular x D j,
      fun j => le_add_of_nonneg_right (div_nonneg (quad_nn hs.1 _) (reg_pos x D j).le),
      hlog,fun z hout => ?_⟩
    have hh := hz z (fun i h => hout i (fun hi => h (mem_sdiff.mp hi).1))
      (fun i h => hout i (fun hi => (mem_sdiff.mp hi).2 h))
    have he (j) : regular x D j * (1 + quad S (x.normal j) / regular x D j) =
        regular x D j + quad S (x.normal j) := by
      rw [mul_add,mul_one,mul_div_cancel₀ _ (reg_pos x D j).ne']
    simp_rw [div_div,he]
    rw [show 2*(4*2*x.p) + 2*x.p = 18*x.p by ring] at hh
    simpa only [response,sqLen,dotProduct,sq] using hh
  intro z hz₀
  have hh := hz z (fun i h => hz₀ i (mem_union_left _ (by simpa using h)))
    (fun i h => hz₀ i (mem_union_right _ h))
  have h := (hi z).trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_assoc,show 2*(2*(4*2*x.p) + 2*x.p) = 36*x.p by ring] at h
  simpa only [response,sqLen,dotProduct,sq] using h

theorem restart_levels (hB : 0 ≤ B) (hp : 0 < x.p) (hΓ : 0 < Γ)
    (hcap : x.cap = Γ/x.p^2) (hcov : CovarianceAt x D J₀ H B)
    (hh : ∀ h ∈ H, 1 ≤ h) (hd : ∀ h ∈ H, 1 ≤ d h) (h₁ : 1 ∈ H) (hd₁ : d 1 = 1) :
    ∃ J : Finset (Fin n), Disjoint J₀ J ∧
      (J.card:ℝ) ≤ 167772160*x.p*B/Γ * ∑ h ∈ H, 1/d h ∧
      RestartFrame x D ((univ \ J₀) \ J) B ∧
      ∀ h ∈ H, ∃ I : Finset (Fin k), (I.card:ℝ) ≤ 671088640*B/h ∧
        ∀ z : Fin n → ℝ, (∀ i ∈ J₀ ∪ J, z i = 0) →
          (∑ j ∈ univ \ I, (response x z j)^2 / regular x D j) ≤
            36*d h*h*x.p*sqLen z := by
  obtain ⟨J,I,hJ,hc,hI,⟨e,he,hl,hf⟩,hz⟩ := restart_height hp hΓ hcap hcov h₁
  obtain ⟨K,hK,hc',hk⟩ := levels_of_covariance (H := H.erase 1) (d := d) hB hp hΓ hcap
    (fun h ht => hcov h (mem_erase.mp ht).2)
    (fun h ht => hh h (mem_erase.mp ht).2)
    (fun h ht => hd h (mem_erase.mp ht).2)
  refine ⟨J ∪ K,disjoint_union_right.mpr ⟨hJ,hK⟩,?_,⟨e,he,hl,?_⟩,?_⟩
  · rw [← add_sum_erase _ _ h₁,hd₁,div_one,mul_add,mul_one]
    have hc₀ : ((J ∪ K).card : ℝ) ≤ (J.card:ℝ) + K.card := by
      exact_mod_cast card_union_le J K
    exact hc₀.trans (add_le_add hc hc')
  · intro z hout
    exact hf z (fun i h => hout i (fun hi => h
      (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun hj =>
        (mem_sdiff.mp hi).2 (mem_union_left _ hj)⟩)))
  intro h ht
  by_cases h₀ : h = 1
  · subst h
    rw [div_one,hd₁,mul_one,mul_one]
    exact ⟨I,hI,fun z h₀ => hz z fun i hi =>
      h₀ i (mem_union.mpr ((mem_union.mp hi).imp_right (mem_union_left _)))⟩
  obtain ⟨I',hI',hz'⟩ := hk h (mem_erase.mpr ⟨h₀,ht⟩)
  exact ⟨I',hI',fun z h₀ => hz' z fun i hi =>
    h₀ i (mem_union.mpr ((mem_union.mp hi).imp_right (mem_union_right _)))⟩

end Slicing.RealMove
end
end

@[expose] public section

/-! # §6 (30)–(31). One set of coordinates for all frame tests -/
noncomputable section
namespace Slicing.Paper.EarlyInput
open Finset Slicing.Frame RealMove
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {P : Height.Params s.data}

def d₀ (P : Height.Params s.data) := min P.drad ((T N)^(1/4:ℝ))

theorem d₀_ge (P : Height.Params s.data) : 1 ≤ d₀ P :=
  le_min P.hd (Real.one_le_rpow s.q.tg (by norm_num))

def cut (P : Height.Params s.data) (one last : Bool) :=
  167772160*s.d.p*s.q.B/s.d.Γ *
    (if one then 17/d₀ P + (if last then 1 else 0) else 6*T N)

theorem atLevels (h : EarlyInput s) (w : Move s.data) (P : Height.Params s.data)
    (hc : P.cR ≤ 1/324) (one last : Bool) :
    AtLevels s.d.test w.Dstar w.J₀ (dyadicLevels s.q.mStar)
      (levelFactor N P.drad one last) s.q.B (cut P one last) := by
  cases one
  · exact phase_two_levels s.q.bn s.d.p_pos P.Γ_pos rfl (h.covariance w P hc)
      s.q.star_ge s.q.tg s.q.star_le
  exact phase_one_levels s.q.bn s.d.p_pos P.Γ_pos rfl (h.covariance w P hc)
    s.q.star_ge (d₀_ge P) last

private theorem atLevels_restart (h : EarlyInput s) (w : Move s.data) (P : Height.Params s.data)
    (hc : P.cR ≤ 1/324) (one last : Bool) :
    ∃ J : Finset (Fin n), (J.card:ℝ) ≤ cut P one last ∧
      (one = true → last = true → RestartFrame s.d.test w.Dstar (w.F₀ \ J) s.q.B) ∧
      ∀ t ∈ dyadicLevels s.q.mStar, ∃ I : Finset (Fin k), (I.card:ℝ) ≤ 671088640*s.q.B/t ∧
        ∀ z : Fin n → ℝ, (∀ i ∈ w.J₀ ∪ J, z i = 0) →
          (∑ j ∈ univ \ I, (response s.d.test z j)^2 / regular s.d.test w.Dstar j) ≤
            36*levelFactor N P.drad one last t*t*s.d.p*sqLen z := by
  by_cases hr : one = true ∧ last = true
  · obtain ⟨rfl,rfl⟩ := hr
    have ht (t) (hm : t ∈ dyadicLevels s.q.mStar) := (dyadic_bounds s.q.star_ge hm).1
    obtain ⟨J,_,hJ,hf,hs⟩ := restart_levels (d := phaseOneFactor (d₀ P) true)
      s.q.bn s.d.p_pos P.Γ_pos rfl (h.covariance w P hc) ht
      (fun t hm => phaseOneFactor_ge (d₀_ge P) true (ht t hm)) (unit_mem _)
      (by simp [phaseOneFactor])
    exact ⟨J,hJ.trans (mul_le_mul_of_nonneg_left (phase_one_sum s.q.star_ge (d₀_ge P) true)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) s.d.p_pos.le) s.q.bn) P.Γ_pos.le)),
      fun _ _ => hf,hs⟩
  obtain ⟨J,_,hJ,hs⟩ := h.atLevels w P hc one last
  exact ⟨J,hJ,fun h₁ h₂ => (hr ⟨h₁,h₂⟩).elim,hs⟩

theorem cut_two (P : Height.Params s.data) {G : ℝ}
    (hg : 1006632960/P.cR ≤ G) (last : Bool) :
    cut P false last ≤ G*s.d.p*T N^3*s.q.B/s.d.Λ^2 := by
  have hp := s.d.p_pos
  have ht := s.q.tp
  have hc := P.hR
  have hl : 0 < s.d.Λ := P.hΛ
  have hΓ : 0 < s.d.Γ := P.Γ_pos
  have h₁ : P.cR*s.d.Λ^2 ≤ T N^2*s.d.Γ := by
    rw [← s.hT]
    exact P.Γ_scaled
  have h₂ := mul_le_mul_of_nonneg_left hg hc.le
  rw [mul_div_cancel₀ _ hc.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg s.d.Λ)
  have h₄ := mul_le_mul_of_nonneg_left h₁
    ((div_nonneg (by norm_num) hc.le).trans hg)
  have h₅ := mul_le_mul_of_nonneg_right
    (show 1006632960*s.d.Λ^2 ≤ G*(T N^2*s.d.Γ) by linarith only [h₃,h₄])
    s.q.bn
  rw [cut,ite_eq_right (by decide)]
  field_simp
  linarith only [h₅]

structure Levels (w : Move s.data) (P : Height.Params s.data) (one last : Bool)
    (C d : ℝ) (r : Proposal s.q s.rows) : Prop where
  move : r.Dstar = w.Dstar
  phase : r.phaseOne = one
  restart : r.lastStep = last
  rad : r.dRad = P.drad
  upper : r.C = C
  lower : r.c₁ = s.c₁
  factor : r.multiplier = d
  sub : r.F₁ ⊆ w.F₀
  tight : ∀ t ∈ dyadicLevels s.q.mStar, ((r.I t).card:ℝ) ≤ 671088640*s.q.B/t
  first : ∀ z : Fin n → ℝ, (∀ i ∉ r.F₁, z i = 0) →
      (∑ j ∈ univ \ r.I 1, (∑ i, s.rows.v j i*z i)^2 /
        ((s.rows.g w.Dstar j)^2+(1/(N:ℝ)^10)^2)) ≤
      36*s.q.p*levelFactor N P.drad one last 1 * ∑ i, (z i)^2
  count : ((w.F₀ \ r.F₁).card:ℝ) ≤ cut P one last
  tangent : one = true → last = true → RestartFrame s.d.test w.Dstar r.F₁ s.q.B

set_option maxHeartbeats 1000000 in
theorem eq31 (h : EarlyInput s) (w : Move s.data) (P : Height.Params s.data)
    (hc : P.cR ≤ 1/324) (one last : Bool) {C d : ℝ}
    (he : s.d.ε = 1/(N:ℝ)^10) (hC : 671088640 ≤ C)
    (hrows : s.q.Rows s.rows s.c₁ C d) :
    ∃ r : Proposal s.q s.rows, Levels w P one last C d r := by
  obtain ⟨J,hcJ,hfJ,hs⟩ := h.atLevels_restart w P hc one last
  let I (t : ℝ) := if ht : t ∈ dyadicLevels s.q.mStar then (hs t ht).choose else ∅
  let F := w.F₀ \ J
  have hcount (t) (ht : t ∈ dyadicLevels s.q.mStar) :
      ((I t).card:ℝ) ≤ C*s.q.B/t := by
    have ht₁ := (dyadic_bounds s.q.star_ge ht).1
    rw [show I t = (hs t ht).choose by simp [I,ht]]
    exact (hs t ht).choose_spec.1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC s.q.bn) (zero_le_one.trans ht₁))
  have hframe (t) (ht : t ∈ dyadicLevels s.q.mStar) (z : Fin n → ℝ)
      (hz : ∀ i ∉ F, z i = 0) :
      (∑ j ∈ univ \ I t, (∑ i, s.rows.v j i*z i)^2 /
        ((s.rows.g w.Dstar j)^2+(1/(N:ℝ)^10)^2)) ≤
      C*s.q.p*t*levelFactor N P.drad one last t * ∑ i, (z i)^2 := by
    have hz' (i : Fin n) (hi : i ∈ w.J₀ ∪ J) : z i = 0 := by
      apply hz
      intro hi'
      obtain ⟨hf,hj⟩ := mem_sdiff.mp hi'
      exact (mem_sdiff.mp hf).2 ((mem_union.mp hi).resolve_right hj)
    rw [show I t = (hs t ht).choose by simp [I,ht],← he,← s.hp]
    have hf := (hs t ht).choose_spec.2 z hz'
    have ht₁ := (dyadic_bounds s.q.star_ge ht).1
    have hd : 1 ≤ levelFactor N P.drad one last t := by
      cases one
      · exact le_rfl
      exact phaseOneFactor_ge (d₀_ge P) last ht₁
    have hnn := mul_nonneg (mul_nonneg (mul_nonneg s.d.p_pos.le (zero_le_one.trans ht₁))
      (zero_le_one.trans hd)) (sqLen_nonneg z)
    refine hf.trans ?_
    change 36*_ *t*s.d.p*sqLen z ≤ C*s.d.p*t*_ *sqLen z
    linarith only [mul_le_mul_of_nonneg_right (show 36 ≤ C by linarith only [hC]) hnn]
  let r : Proposal s.q s.rows :=
    ⟨w.Dstar,one,P.drad,last,F,univ,I,C,s.c₁,d,hrows,hcount,subset_univ _,
      fun j hj => (hj (mem_univ _)).elim,hframe⟩
  refine ⟨r,rfl,rfl,rfl,rfl,rfl,rfl,rfl,sdiff_subset,?_,?_,?_,hfJ⟩
  · intro t ht
    change ((I t).card:ℝ) ≤ _
    rw [show I t = (hs t ht).choose by simp [I,ht]]
    exact (hs t ht).choose_spec.1
  · intro z hz
    have ht := unit_mem s.q.mStar
    have hz' (i : Fin n) (hi : i ∈ w.J₀ ∪ J) : z i = 0 := by
      apply hz
      intro hi'
      obtain ⟨hf,hj⟩ := mem_sdiff.mp hi'
      exact (mem_sdiff.mp hf).2 ((mem_union.mp hi).resolve_right hj)
    rw [show r.I 1 = (hs 1 ht).choose by change I 1 = _; simp [I,ht],← he,← s.hp]
    refine ((hs 1 ht).choose_spec.2 z hz').trans_eq ?_
    change 36*_*1*s.d.p*sqLen z = 36*s.d.p*_*sqLen z
    ring
  have hsub : w.F₀ \ F ⊆ J := by
    intro i hi
    exact by_contra fun hj => (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,hj⟩)
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans hcJ

end Slicing.Paper.EarlyInput
end
end

@[expose] public section

/-! # §11, page 32. Coefficients of the marked and failed rows

K includes the exceptional logarithms in (21) and the 385 in γ. The
remaining coefficient depends only on the absolute constants, so it
can be fixed before M and the threshold in the dimension. -/
noncomputable section
namespace Slicing.Paper
open Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} {d : LogData n k}

namespace Signing

private theorem weight_arith {T e ed X m f x y ε K A Cf Ch : ℝ}
    (hT : 1 ≤ T) (he : 0 ≤ e) (hd : 0 ≤ ed) (hX : 0 ≤ X) (hf : 0 ≤ f)
    (ha : 0 ≤ A) (hk : A+400 ≤ K) (hc : 4*K ≤ Cf) (hh : 8*(K+2*Cf) ≤ Ch)
    (hε : ε ≤ 1/8)
    (hm : X ≤ ed + m) (hx : x ≤ 2*X + f) (hy : y ≤ ε*X + f) :
    385*e/2 + A*T*(e+X+f) + (15+Cf)*T*x + Ch*T*y + T*e ≤
      Cf*T*e/2 + Ch*T*ed/2 + Ch/4*T*m + (K+Cf+Ch)*T*f := by
  have ht := zero_le_one.trans hT
  have ck : 0 ≤ K := by linarith only [ha,hk]
  have cf : 0 ≤ Cf := by linarith only [ck,hc]
  have ch : 0 ≤ Ch := by linarith only [ck,cf,hh]
  have h₁ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (15+Cf)*T)
  have h₂ := mul_le_mul_of_nonneg_left
    (hy.trans (add_le_add_left (mul_le_mul_of_nonneg_right hε hX) _))
    (by positivity : 0 ≤ Ch*T)
  have h₃ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ Ch/4*T)
  have h₄ := mul_le_mul_of_nonneg_left (show A + 194 ≤ Cf/2 by linarith only [hk,hc,ha])
    (mul_nonneg ht he)
  have h₅ := mul_le_mul_of_nonneg_left
    (show A+2*(15+Cf)+Ch/8 ≤ Ch/4 by linarith only [hk,hh]) (mul_nonneg ht hX)
  have h₆ := mul_le_mul_of_nonneg_left (show A+15 ≤ K by linarith only [hk])
    (mul_nonneg ht hf)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,mul_le_mul_of_nonneg_right hT he,
    mul_nonneg ht he,mul_nonneg ch (mul_nonneg ht hd)]

variable {u : Signing s w r} {o : OrderData N n k} {b : RowWidths N}
    {ε K A G F : ℝ}

theorem W_nn (ha : 0 < s.d.a) (hcp : 0 ≤ s.cp) (w : Move s.data) (o : OrderData N n k) :
    0 ≤ s.W w o := by
  have hq : 0 ≤ o.Q := sum_nonneg fun _ hj => (o.q_pos hj).le
  have hh : 0 ≤ o.H := sum_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _)
  have hQ : 0 ≤ s.Qs o := by rw [MaxInput.Qs]; split <;> first | assumption | exact le_rfl
  have hH : 0 ≤ s.Hs o := by rw [MaxInput.Hs]; split <;> first | assumption | exact le_rfl
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have hv : 0 ≤ w.V := add_nonneg (add_nonneg s.q.bn w.energy_nn) (div_nonneg w.star_nn ha.le)
  have hp := s.Pi_nn ha.le hcp w.z
  unfold MaxInput.W
  positivity

theorem weighted_counts (h : u.Estimates o b ε G F)
    (hnow : s.q.now ≠ 0) (hcp : 0 ≤ s.cp) (hf : 0 ≤ F)
    (ha : 0 ≤ A) (hk : A+400 ≤ K)
    (hc : 4*K ≤ s.d.Cf) (hh : 8*(K+2*s.d.Cf) ≤ s.d.Ch) (hε : ε ≤ 1/8) :
    s.gamma/2 + A*T N*(s.d.E.card+u.X+s.dFail w o b.D F) +
        (15+s.d.Cf)*T N*u.eNext + s.d.Ch*T N*u.edNext + T N*s.d.E.card ≤
      s.joint/2 + s.d.Ch/4*T N*u.markBound o b G F +
        (K+s.d.Cf+s.d.Ch)*T N*s.dFail w o b.D F := by
  have hfail : 0 ≤ s.dFail w o b.D F := by
    have ht := s.q.tp
    have hw := W_nn h.ha hcp w o
    unfold MaxInput.dFail
    split <;> positivity
  obtain ⟨hm,hd,he⟩ := u.bookkeeping h
  have hw := weight_arith s.q.tg (Nat.cast_nonneg s.d.E.card)
    (Nat.cast_nonneg s.d.ed) (show 0 ≤ u.X from Nat.cast_nonneg _) hfail ha hk hc hh hε hm he hd
  rw [MaxInput.joint,if_neg hnow,s.betaPlus,s.hT,MaxInput.gamma]
  linarith only [hw]

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §11. Substitution of (42) into (61) at late steps -/
noncomputable section
namespace Slicing.Paper
open Finset Filter
open scoped Topology
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} {d : LogData n k}

namespace MaxInput
variable (s : MaxInput N n k ι) (w : Move s.data) (o : OrderData N n k)

def smallRows := s.Qs o/T N + s.Hs o/L N

theorem smallRows_nn : 0 ≤ s.smallRows o := by
  have hq : 0 ≤ o.Q := sum_nonneg fun _ hj => (o.q_pos hj).le
  have hh : 0 ≤ o.H := sum_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _)
  have hQ : 0 ≤ s.Qs o := by rw [Qs]; split <;> first | assumption | exact le_rfl
  have hH : 0 ≤ s.Hs o := by rw [Hs]; split <;> first | assumption | exact le_rfl
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  unfold smallRows
  positivity

def mainRows := s.d.a*w.V + s.Pi w.z + T N*s.d.E.card

theorem aV (ha : 0 < s.d.a) :
    s.d.a*w.V = s.d.a*(s.q.B+w.E) + w.Pstar := by
  change s.d.a*(s.q.B + w.E + w.Pstar/s.d.a) = _
  rw [mul_add,mul_div_cancel₀ _ ha.ne']

theorem mainRows_le (ha : 0 < s.d.a) :
    s.mainRows w ≤ s.d.a*s.q.B + w.stepTerms + T N*s.d.E.card := by
  rw [mainRows,s.aV w ha,Move.stepTerms]
  linarith only [s.Phi_nn w.z]

theorem W_eq : s.W w o = T N^2*(s.mainRows w + s.smallRows o) := by
  unfold W mainRows smallRows
  have ht := s.q.tp
  field_simp
  ring

theorem weighted_W (D : ℝ) :
    T N^(-2-varsigma N D)*s.W w o =
    T N^(-varsigma N D)*(s.mainRows w + s.smallRows o) := by
  rw [s.W_eq w o,← mul_assoc,← Real.rpow_ofNat,← Real.rpow_add s.q.tp,
    show -2-varsigma N D + 2 = -varsigma N D by ring]

theorem weighted_failure (D C : ℝ) (hl : s.late = true) :
    T N*s.dFail w o D C = C*(T N^(-2-varsigma N D)*s.W w o) := by
  have ht := s.q.tp
  rw [dFail,ite_eq_left hl,show (-3-varsigma N D) = (-2-varsigma N D)+(-1) by ring,
    Real.rpow_add ht,Real.rpow_neg_one]
  field_simp

end MaxInput

namespace Signing

def failCoeff (Cf Ch A K G F : ℝ) := (Ch/4*G+K+Cf+Ch)*F + A

theorem eventual_failCoeff {α : Type*} {fl : Filter α} {n : α → ℕ} {D : α → ℝ}
    (hn : Tendsto n fl atTop) (hD : Tendsto D fl atTop) (R : ℝ) :
    ∀ᶠ i in fl, R*T (n i)^(-varsigma (n i) (D i)) ≤ 1/2000 := by
  have hv := (slack_grows hn hD).inv_tendsto_atTop.const_mul R
  rw [mul_zero] at hv
  filter_upwards [hv.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2000)),
    (tendsto_T.comp hn).eventually (eventually_gt_atTop 1),
    hD.eventually (eventually_gt_atTop 1)] with i hi ht hd
  change 1 < T (n i) at ht
  rw [Real.rpow_neg (zero_le_one.trans ht.le), rpow_varsigma ht hd]
  exact hi

theorem late_mark_identity (u : Signing s w r) (o : OrderData N n k)
    (b : RowWidths N) (A K G F : ℝ) (hl : s.late = true) :
    s.d.Ch/4*T N*u.markBound o b G F + (K+s.d.Cf+s.d.Ch)*T N*s.dFail w o b.D F +
        A*(T N^(-2-varsigma N b.D)*s.W w o) =
      s.d.Ch/4*G/s.q.M*(s.d.a*w.V) +
        failCoeff s.d.Cf s.d.Ch A K G F*T N^(-varsigma N b.D)*
          (s.mainRows w+s.smallRows o) := by
  have ht := s.q.tp
  have hM := zero_lt_one.trans_le s.q.hm
  rw [markBound,ite_eq_left hl,mul_add G,mul_add,mul_assoc (K+_+_),
    mul_assoc (_/4) _ (G*s.dFail w o b.D F),mul_left_comm (T N) G (s.dFail w o b.D F),
    s.weighted_failure w o _ _ hl,s.weighted_W]
  unfold failCoeff
  field_simp
  ring

end Signing
end Slicing.Paper
end
end

@[expose] public section

noncomputable section
namespace Slicing.Paper
open Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} {d : LogData n k}
namespace Signing
variable {u : Signing s w r} {o : OrderData N n k} {b : RowWidths N}
    {ε K A G F R C : ℝ}

/-- Substituting (42), (61) leaves no outgoing row counts. -/
theorem late_weighted_counts (h : u.Estimates o b ε G F)
    (hl : s.late = true) (hnow : s.q.now ≠ 0) (hcp : 0 ≤ s.cp) (hf : 0 ≤ F)
    (ha : 0 ≤ A) (hk : A+400 ≤ K)
    (hc : 4*K ≤ s.d.Cf) (hh : 8*(K+2*s.d.Cf) ≤ s.d.Ch) (hε : ε ≤ 1/8)
    (hM : s.d.Ch/4*G/s.q.M ≤ 1/2000)
    (hR : failCoeff s.d.Cf s.d.Ch R K G F ≤ C)
    (hsmall : failCoeff s.d.Cf s.d.Ch R K G F*T N^(-varsigma N b.D) ≤ 1/2000) :
    s.gamma/2 + A*T N*(s.d.E.card+u.X+s.dFail w o b.D F) +
        (15+s.d.Cf)*T N*u.eNext + s.d.Ch*T N*u.edNext +
        R*(T N^(-2-varsigma N b.D)*s.W w o) ≤
      s.joint/2 + (s.d.a*s.q.B + w.stepTerms)/1000 +
        C*T N^(-varsigma N b.D)*s.smallRows o := by
  have hm := weighted_counts h hnow hcp hf ha hk hc hh hε
  have ht := s.q.tp
  have hv : 0 ≤ w.V := add_nonneg (add_nonneg s.q.bn w.energy_nn) (div_nonneg w.star_nn h.ha.le)
  have hv' := mul_nonneg h.ha.le hv
  have ht' := mul_nonneg ht.le (Nat.cast_nonneg s.d.E.card)
  have hv₁ : s.d.a*w.V ≤ s.mainRows w :=
    le_trans (le_add_of_nonneg_right (s.Pi_nn h.ha.le hcp w.z)) (le_add_of_nonneg_right ht')
  have hx := mul_le_mul_of_nonneg_right hM hv'
  have hr := mul_le_mul_of_nonneg_right hsmall (hv'.trans hv₁)
  have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR
    (Real.rpow_nonneg ht.le (-varsigma N b.D))) (s.smallRows_nn o)
  have hi := u.late_mark_identity o b R K G F hl
  linarith only [hm,ht',hv₁,hx,hr,hz,hi,s.mainRows_le w h.ha]

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §11. Realizing the two-height comparison for supported outgoing tests -/
noncomputable section
namespace Slicing.Paper
open Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} {d : LogData n k}
    {u : Signing s w r} {P : Height.Params s.data}
namespace Signing

structure Scales (u : Signing s w r) (P : Height.Params s.data) (d : LogData n k)
    : Prop extends u.Normalized d where
  fixed : w.J₀ ⊆ u.J
  alpha : P.α ≤ 1
  price : d.p = 2*s.d.p
  rate : 19/20*s.d.a ≤ d.a
  lower : 1/s.d.L ≤ s.d.a
  radius : d.r ≤ 52/100*s.d.r
  cap : d.Γ ≤ P.Γnext
  large : d.L = s.d.L
  small : d.T = T N
  positive : 0 ≤ d.Λ
  baseline : d.Γ ≤ d.Λ^2
  rbound : d.r ≤ d.T*d.Λ/d.p
  deferred : (d.ed:ℝ) = u.edNext
  Cf : d.Cf = s.d.Cf
  Ch : d.Ch = s.d.Ch

namespace Scales
variable (h : u.Scales P d) {o : OrderData N n k} {I : Finset (Fin k)} {Yb : Fin n → ℝ}
include h

theorem withLinear (o : OrderData N n k) (I : Finset (Fin k)) (Yb : Fin n → ℝ) :
    u.Scales P (u.withLinear63 o I Yb d) :=
  { h with toNormalized := h.toNormalized.withLinear o I Yb }

theorem theta : P.θ ≤ s.d.a/10000 := by
  have ht := le_mul_of_one_le_right P.T_pos.le P.hd
  have hT : 10000 ≤ (s.data.d.T*P.drad)^2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (P.ht.trans ht) 2)
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left P.ha.le h.alpha)
    (sq_nonneg _)).trans (div_le_div_of_nonneg_left P.ha.le (by norm_num) hT)

theorem a_pos : 0 < d.a :=
  (mul_pos (by norm_num) P.ha).trans_le h.rate

omit h in
theorem large_L : 100 ≤ s.d.L := by
  rw [s.hL]
  exact s.q.ht.trans ((le_self_pow₀ s.q.tg (by norm_num : (3:ℕ) ≠ 0)).trans s.q.hcube)

def input (t : d.Test) (hf : t.Free u.J) (Y : Fin n → ℝ) (hy : ‖Y‖ ≤ s.d.r/s.d.L^10) :
    Height.Input w :=
  Height.Input.ofOutgoing w P t.D Y t.S
    (fun i _ => by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm t.D i).trans (t.ok.1.trans h.radius))
    (fun i hi => hf.1 i (h.fixed (by simpa [Move.F₀] using hi)))
    hy t.ok.2.1
    (fun i hi => hf.2 i (h.fixed (by simpa [Move.F₀] using hi)))
    (fun i => by
      have hc := t.ok.2.2 i
      rw [h.price] at hc
      exact hc.trans (div_le_div_of_nonneg_right h.cap (sq_nonneg _)))

theorem transfer (hA : d.A = u.linear63 o I Yb)
    (t : d.Test) (hf : t.Free u.J) (Y : Fin n → ℝ) (hy : ‖Y‖ ≤ s.d.r/s.d.L^10)
    {K H B D E : ℝ}
    (hc : 4*B*T N^(-2*varsigma N D) ≤ 1/1000)
    (h58 : s.d.a*s.d.p*(∑ i, (Y i)^2) ≤
      4*B*(T N^(-2-2*varsigma N D)*E + T N^(-2*varsigma N D)*(s.d.a*s.d.p*t.N)))
    (hK : (h.input t hf Y hy).ExitEstimate K)
    (hH : u.RowEstimate o I Yb t (h.input t hf Y hy) H) :
    d.betaPlus - t.gap + s.d.a*w.E/100 + w.Pstar/4 + s.Phi w.z + s.Pi w.z +
        9/100*s.d.a*s.d.p*t.N ≤
      K + H + 112*B*(T N^(-2-2*varsigma N D)*E) + d.Φ +
        (15+s.d.Cf)*T N*u.eNext + s.d.Ch*T N*u.edNext := by
  have h₁ := retained_test (x := h.input t hf Y hy) h.toNormalized hA h.price h.rate
    h.large (large_L (s := s)) h.lower (by rw [h.large,s.hL,h.small]; rfl) (by rw [h.small]; exact s.q.tg)
    h.baseline h.rbound h.positive hf rfl rfl h.theta hc h58 hK hH
  rw [h.small,h.exception] at h₁
  rw [LogData.betaPlus,h.small,h.exception,h.Cf,h.Ch,h.deferred,eNext]
  linarith only [h₁]

end Scales
end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §§1, 10. The actual outgoing row data on the signed face

Use the parent coordinates, extending by zero off the surviving face.
The new price is twice the incoming one. The allowance is recomputed
from these data after insertion of the functional in (63). -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix
open Manuscript (massFree onFace onFace_unit)
open Manuscript.Transfer (project)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows}
    {P : Height.Params s.data}

/-- Only the scalar schedule, independent of the signing. -/
structure NextRates (P : Height.Params s.data) where
  a : ℝ
  Λ : ℝ
  Γ : ℝ
  r : ℝ
  alpha : P.α ≤ 1
  rate : 19/20*s.d.a ≤ a
  lower : 1/s.d.L ≤ s.d.a
  radius : r ≤ 52/100*s.d.r
  cap : Γ ≤ P.Γnext
  nonneg : 0 ≤ r
  positive : 0 ≤ Λ
  baseline : Γ ≤ Λ^2
  floor : Λ^2/s.d.L^12 ≤ Γ
  rbound : r ≤ s.d.T*Λ/(2*s.d.p)

variable (u : Signing s w r) (a : NextRates P)

def parentData : LogData n k where
  v j := onFace (s.d.v j) u.J
  ell j := u.after j / massFree (s.d.v j) u.J
  A := 0
  p := 2*s.d.p
  a := a.a
  Λ := a.Λ
  Γ := a.Γ
  r := a.r
  ε := s.d.ε
  L := s.d.L
  T := s.d.T
  E := u.exceptions
  ed := u.deferred.card
  Cf := s.d.Cf
  Ch := s.d.Ch
  Φ := 0
  p_pos := mul_pos (by norm_num) s.d.p_pos
  r_nn := a.nonneg
  eps_pos := s.d.eps_pos
  L_ge := s.d.L_ge
  cap_le := a.floor
  ed_le := card_le_card u.deferred_sub
  unit_ge := s.d.unit_ge
  extra_nn := add_nonneg (mul_nonneg s.hCh (Nat.cast_nonneg _)) le_rfl

def nextData :=
  (u.parentData a).withPhi s.τ (decide (s.q.lateStart ≤ s.q.now+1))
    (s.q.now+1-s.q.lateStart) s.ht s.hCh

theorem next_phi :
    (u.nextData a).Φ =
    (u.nextData a).phiPenalty s.τ (decide (s.q.lateStart ≤ s.q.now+1))
      (s.q.now+1-s.q.lateStart) 0 := rfl

theorem next_price : (u.nextData a).p = 2*s.q.p := by
  change 2*s.d.p = _
  rw [s.hp]

theorem next_normalized (hp : ∀ j, 0 < massFree (s.d.v j) u.J) :
    u.Normalized (u.nextData a) := by
  refine ⟨hp,?_,?_,rfl,rfl⟩
  · intro j
    change project u.J (s.d.v j) =
      massFree (s.d.v j) u.J • onFace (s.d.v j) u.J
    funext i
    by_cases hi : i ∈ u.J
    · simp [project,onFace,hi]
    simp [project,onFace,hi,mul_div_cancel₀ _ (hp j).ne']
  · intro j
    exact (mul_div_cancel₀ _ (hp j).ne').symm

theorem next_scales (hJ : w.J₀ ⊆ u.J) (hp : ∀ j, 0 < massFree (s.d.v j) u.J) :
    u.Scales P (u.nextData a) :=
  ⟨u.next_normalized a hp,hJ,a.alpha,rfl,a.rate,a.lower,a.radius,a.cap,rfl,s.hT,
    a.positive,a.baseline,a.rbound,rfl,rfl,rfl⟩

theorem next_unit (hp : ∀ j, 0 < massFree (s.d.v j) u.J) (j : Fin k) :
    ∑ i, ((u.nextData a).v j i)^2 = 1 := onFace_unit (hp j)

theorem next_dense (hp : ∀ j, 0 < massFree (s.d.v j) u.J) (j : Fin k)
    (i : Fin n) (hi : i ∉ u.J) (hv : s.d.v j i ≠ 0) :
    (u.nextData a).v j i ≠ 0 := by
  change onFace (s.d.v j) u.J i ≠ 0
  simpa only [onFace,ite_eq_right hi] using div_ne_zero hv (hp j).ne'

theorem survivor (i : Fin n) (hi : i ∉ u.J) (hv : ∀ j, s.d.v j i ≠ 0) :
    ∀ j, 0 < massFree (s.d.v j) u.J := by
  intro j
  exact Real.sqrt_pos.mpr ((sq_pos_of_ne_zero (hv j)).trans_le
    (single_le_sum (f := fun l => s.d.v j l ^ 2) (fun _ _ => sq_nonneg _)
      (mem_sdiff.mpr ⟨mem_univ i,hi⟩)))

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §§1,9. Advancing the history on the successful rows

Retained indices and newly assigned levels have disjoint index types.
The price and budget may be changed at the transition to a new run. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset RealMove
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)

structure Advance (r : Proposal s.q s.rows) where
  p : ℝ
  B : ℝ
  plateau : Bool
  hp : 2*s.q.p ≤ p
  hb : 0 ≤ B
  product : s.q.p*s.q.B ≤ p*B
  prior : s.q.throughPlateau = false → plateau = false ∧ r.phaseOne = false
  wait : r.phaseOne = true → s.q.now + 1 + ⌈150*T N⌉₊ ≤ s.q.lateStart

namespace Advance
variable (a : Advance r)

def prices (i : ℕ) := if i ≤ s.q.now then s.q.pAt i else a.p
def budgets (i : ℕ) := if i ≤ s.q.now then s.q.BAt i else a.B

theorem pp : 0 < a.p := (mul_pos (by norm_num) s.q.pp).trans_le a.hp

theorem price_step (i : ℕ) (hi : i < s.q.now+1) : 2*a.prices i ≤ a.prices (i+1) := by
  rw [prices,ite_eq_left (by omega : i ≤ s.q.now),prices]
  split
  next h => exact s.q.double _ h
  next h =>
    rw [show i = s.q.now by omega]
    exact a.hp

theorem budget_step (i : ℕ) (hi : i < s.q.now+1) :
    a.prices i*a.budgets i ≤ a.prices (i+1)*a.budgets (i+1) := by
  unfold prices budgets
  have hh : i ≤ s.q.now := by omega
  simp only [ite_eq_left hh]
  split
  next h => exact s.q.product _ h
  next h =>
    rw [show i = s.q.now by omega]
    exact a.product

end Advance

def successGroup (G : Group k) : Group k := { G with rows := G.rows ∩ u.ordinary }

def updated : ι ⊕ ℝ → Group k
  | .inl i => u.successGroup (r.retained i)
  | .inr t => u.successGroup (r.newGroup t)

variable (a : Advance r)

set_option maxHeartbeats 900000 in
def groups : Groups N k (ι ⊕ ℝ) where
  I := s.q.I.disjSum (dyadicLevels s.q.mStar)
  G := u.updated
  now := s.q.now+1
  lateStart := s.q.lateStart
  throughPlateau := a.plateau
  pAt := a.prices
  BAt := a.budgets
  M := s.q.M
  Cd := s.q.Cd
  ht := s.q.ht
  hl := s.q.hl
  hcube := s.q.hcube
  hm := s.q.hm
  hm' := s.q.hm'
  grow := s.q.grow
  grow_le := s.q.grow_le
  price_pos := by
    intro i _
    rw [Advance.prices]
    split
    next h => exact s.q.price_pos _ h
    exact a.pp
  budget_nn := by
    intro i _
    rw [Advance.budgets]
    split
    next h => exact s.q.budget_nn _ h
    exact a.hb
  double := a.price_step
  product := a.budget_step
  born := by
    rintro (i|t) hi
    · have h := s.q.born i (inl_mem_disjSum.mp hi)
      change (s.q.G i).birth.step + 1 + ((s.q.G i).age+1) = _
      omega
    rfl
  prices := by
    rintro (i|t) hi
    · have h := s.q.born i (inl_mem_disjSum.mp hi)
      change (s.q.G i).birth.p = a.prices (s.q.G i).birth.step
      rw [Advance.prices,ite_eq_left (by omega)]
      exact s.q.prices i (inl_mem_disjSum.mp hi)
    exact (ite_eq_left (le_refl s.q.now)).symm
  budgets := by
    rintro (i|t) hi
    · have h := s.q.born i (inl_mem_disjSum.mp hi)
      change (s.q.G i).birth.B = a.budgets (s.q.G i).birth.step
      rw [Advance.budgets,ite_eq_left (by omega)]
      exact s.q.budgets i (inl_mem_disjSum.mp hi)
    exact (ite_eq_left (le_refl s.q.now)).symm
  unique := by
    rintro (i|t) hi (j|l) hj he ht
    · exact congrArg Sum.inl (s.q.unique i (inl_mem_disjSum.mp hi)
        j (inl_mem_disjSum.mp hj) he ht)
    · have hh := s.q.born i (inl_mem_disjSum.mp hi)
      change (s.q.G i).birth.step = s.q.now at he
      omega
    · have hh := s.q.born j (inl_mem_disjSum.mp hj)
      change s.q.now = (s.q.G j).birth.step at he
      omega
    exact congrArg Sum.inr (show t = l from ht)
  plateau := by
    rintro (i|t) hi
    · exact s.q.plateau i (inl_mem_disjSum.mp hi)
    exact a.wait
  levels := by
    rintro (i|t) hi
    · rcases s.q.levels i (inl_mem_disjSum.mp hi) with h|⟨hf,hp,h⟩
      · exact Or.inl h
      exact Or.inr ⟨hf,(a.prior hp).1,h⟩
    have ht := inr_mem_disjSum.mp hi
    cases hp : s.q.throughPlateau
    · exact Or.inr ⟨(a.prior hp).2,(a.prior hp).1,by simpa [Groups.mStar,hp] using! ht⟩
    exact Or.inl (by simpa [Groups.mStar,hp] using! ht)

theorem groups_price : (u.groups a).p = a.p := by
  change a.prices (s.q.now+1) = _
  simp [Advance.prices]

theorem groups_budget : (u.groups a).B = a.B := by
  change a.budgets (s.q.now+1) = _
  simp [Advance.budgets]

@[simp] theorem groups_left {i : ι} : Sum.inl i ∈ (u.groups a).I ↔ i ∈ s.q.I :=
  inl_mem_disjSum

@[simp] theorem groups_right {t : ℝ} : Sum.inr t ∈ (u.groups a).I ↔ t ∈ dyadicLevels s.q.mStar :=
  inr_mem_disjSum

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §9. The ordinary and exceptional lists after restriction -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset RealMove Slicing.Manuscript
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (a : Advance r) {i : ι} {t : ℝ} {j : Fin k}

theorem advanced_left :
    j ∈ ((u.groups a).G (.inl i)).rows ↔ j ∈ (r.retained i).rows ∧ j ∈ u.ordinary :=
  mem_inter

theorem advanced_right :
    j ∈ ((u.groups a).G (.inr t)).rows ↔ j ∈ r.newRows t ∧ j ∈ u.ordinary :=
  mem_inter

theorem groups_ordinary : (u.groups a).ordinary = u.ordinary := by
  ext j
  rw [Groups.ordinary,mem_biUnion]
  constructor
  · rintro ⟨i,_,hj⟩
    cases i
    · exact ((u.advanced_left a).mp hj).2
    exact ((u.advanced_right a).mp hj).2
  intro hj
  have hh : j ∈ univ \ r.X := mem_sdiff.mpr ⟨mem_univ _,(u.mem_ordinary.mp hj).1⟩
  rw [← r.proposals_cover,mem_union,mem_biUnion,mem_biUnion] at hh
  rcases hh with ⟨t,ht,h₁⟩|⟨i,hi,h₁⟩
  · exact ⟨.inr t,(u.groups_right a).mpr ht,(u.advanced_right a).mpr ⟨h₁,hj⟩⟩
  exact ⟨.inl i,(u.groups_left a).mpr hi,(u.advanced_left a).mpr ⟨h₁,hj⟩⟩

theorem groups_exceptional : (u.groups a).exceptional = u.exceptions := by
  rw [Groups.exceptional,u.groups_ordinary,ordinary]
  ext
  simp

theorem groups_disjoint (i) (hi : i ∈ (u.groups a).I)
    (l) (hl : l ∈ (u.groups a).I) (hn : i ≠ l) :
    Disjoint ((u.groups a).G i).rows ((u.groups a).G l).rows := by
  rw [disjoint_left]
  intro j hj hj'
  cases i <;> cases l
  · exact disjoint_left.mp (r.rows.disjoint _ ((u.groups_left a).mp hi)
      _ ((u.groups_left a).mp hl) (fun h => hn (congrArg Sum.inl h)))
      (r.mem_retained.mp ((u.advanced_left a).mp hj).1).1
      (r.mem_retained.mp ((u.advanced_left a).mp hj').1).1
  · exact (r.mem_retained.mp ((u.advanced_left a).mp hj).1).2.2
      (r.mem_new.mp ((u.advanced_right a).mp hj').1).1
  · exact (r.mem_retained.mp ((u.advanced_left a).mp hj').1).2.2
      (r.mem_new.mp ((u.advanced_right a).mp hj).1).1
  exact disjoint_left.mp (r.new_disjoint (fun h => hn (congrArg Sum.inr h)))
    ((u.advanced_right a).mp hj).1 ((u.advanced_right a).mp hj').1

def ρ (j : Fin k) := massFree (s.d.v j) u.J

def restricted : RowData n k where
  v j := onFace (s.d.v j) u.J
  ell j := u.after j / u.ρ j
  target j := u.nextTarget j / u.ρ j

def exceptionalRows (hp : ∀ j, 0 < u.ρ j)
    (hr : ∀ j ∈ u.stopped, u.ρ j / Real.sqrt a.p ≤ u.reserve j) :
    (u.groups a).Exceptions u.restricted :=
  u.outgoing _ _ u.ρ hp (u.groups_exceptional a) (fun _ => rfl) (fun _ => rfl)
    (by rw [u.groups_price a]; exact hr)

theorem exceptionsMatch {P : Height.Params s.data} (next : NextRates P)
    (hp : ∀ j, 0 < u.ρ j) (hr : ∀ j ∈ u.stopped, u.ρ j / Real.sqrt a.p ≤ u.reserve j)
    (hprice : a.p = 2*s.q.p) : (u.exceptionalRows a hp hr).Matches (u.nextData next) :=
  ⟨rfl,rfl,(u.next_price next).trans (hprice.symm.trans (u.groups_price a).symm),
    s.hL,s.hT,(u.groups_exceptional a).symm,rfl⟩

theorem early_target (he : s.q.now < s.q.lateStart) (hj : j ∈ u.ordinary) :
    u.nextTarget j = r.target j := by
  rw [u.success_target hj,ite_eq_right (fun h => (not_le.mpr he) h.2.1)]

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §1 (1). Restriction and normalization of successful groups -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset RealMove Slicing.Manuscript
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (a : Advance r) {j : Fin k}

def Surviving : Prop :=
  (∀ j, 0 < u.ρ j) ∧ ∀ j i, i ∉ u.J → i ∉ r.F₁ → s.d.v j i = 0

def part (z : Fin n → ℝ) (i : Fin n) :=
  if i ∈ u.J ∨ i ∉ r.F₁ then 0 else z i

theorem part_off (z : Fin n → ℝ) : ∀ i ∉ r.F₁, u.part z i = 0 :=
  fun _ hi => ite_eq_left (Or.inr hi)

theorem part_sq (z : Fin n → ℝ) : (∑ i, u.part z i^2) ≤ ∑ i, z i^2 := by
  apply sum_le_sum
  intro i _
  unfold part
  split
  · simpa using sq_nonneg (z i)
  exact le_rfl

theorem part_sum (h : u.Surviving) (z : Fin n → ℝ) (t : ℝ) (j) :
    (∑ i, u.restricted.v j i / (t/u.ρ j) * z i) =
      ∑ i, s.rows.v j i / t * u.part z i := by
  apply sum_congr rfl
  intro i _
  change onFace (s.d.v j) u.J i / _ * _ = s.d.v j i / _ * _
  by_cases hi : i ∈ u.J
  · simp [onFace,hi,part]
  rw [onFace,ite_eq_right hi,← show u.ρ j = massFree (s.d.v j) u.J from rfl,
    div_div_div_cancel_right₀ (h.1 j).ne']
  by_cases hf : i ∈ r.F₁
  · simp [part,hi,hf]
  simp [h.2 j i hi hf]

theorem next_frame (h : u.Surviving) (he : s.q.now < s.q.lateStart)
    {S : Finset (Fin k)} {A : ℝ} (hA : 0 ≤ A) (hf : s.rows.frameOn r.F₁ S r.target A) :
    u.restricted.frame (S ∩ u.ordinary) u.restricted.target A := by
  intro z
  have ht (j) (hj : j ∈ S ∩ u.ordinary) :
      (∑ i, u.restricted.v j i / u.restricted.target j * z i)^2 =
      (∑ i, s.rows.v j i / r.target j * u.part z i)^2 := by
    rw [show u.restricted.target j = u.nextTarget j / u.ρ j from rfl,
      u.early_target he (mem_inter.mp hj).2,u.part_sum h]
  rw [sum_congr rfl ht]
  exact (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => sq_nonneg _)).trans
    ((hf _ (u.part_off z)).trans (mul_le_mul_of_nonneg_left (u.part_sq z) hA))

theorem groups_matrix (h : u.Surviving) (he : s.q.now < s.q.lateStart)
    (i) (hi : i ∈ (u.groups a).I) :
    u.restricted.frame ((u.groups a).G i).rows u.restricted.target
      (r.C*(u.groups a).w i) := by
  have hnn := (mul_pos r.rows.constants.2 ((u.groups a).weight_pos _ hi)).le
  cases i
  · exact u.next_frame h he hnn (r.proposed_retain_matrix ((u.groups_left a).mp hi))
  exact u.next_frame h he hnn (r.proposed_new_matrix ((u.groups_right a).mp hi))

theorem groups_target (h : u.Surviving) (he : s.q.now < s.q.lateStart)
    (hc : 1 ≤ r.C) (i) (hi : i ∈ (u.groups a).I) (j)
    (hj : j ∈ ((u.groups a).G i).rows) :
    0 < u.restricted.target j ∧
      1 / Real.sqrt ((u.groups a).w i) ≤ r.C*u.restricted.target j := by
  have ho : j ∈ u.ordinary := (u.groups_ordinary a) ▸
    (show j ∈ (u.groups a).ordinary from mem_biUnion.mpr ⟨i,hi,hj⟩)
  have ht : 0 < u.restricted.target j := by
    change 0 < u.nextTarget j/u.ρ j
    rw [u.early_target he ho]
    exact div_pos (r.target_pos (u.mem_ordinary.mp ho).1) (h.1 j)
  refine ⟨ht,?_⟩
  have hw := (u.groups a).weight_pos i hi
  have hu : (∑ l, (u.restricted.v j l)^2) = 1 := onFace_unit (h.1 j)
  have hrow : (∑ l, u.restricted.v j l / u.restricted.target j * u.restricted.v j l) =
      1/u.restricted.target j := by
    simp_rw [div_mul_eq_mul_div,← sq,← sum_div,hu]
  have hh := (single_le_sum (f:=fun p =>
      (∑ l, u.restricted.v p l/u.restricted.target p * u.restricted.v j l)^2)
      (fun _ _ => sq_nonneg _) hj).trans (u.groups_matrix a h he i hi (u.restricted.v j))
  rw [hu,hrow,mul_one,div_pow,one_pow,div_le_iff₀ (sq_pos_of_pos ht)] at hh
  have hc' := r.rows.constants.2
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,one_pow,Real.sq_sqrt hw.le,mul_pow,div_le_iff₀ hw]
  exact hh.trans (by
    rw [mul_right_comm, mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by decide : 2 ≠ 0))
      (mul_nonneg (sq_nonneg _) hw.le)).trans_eq (by ring))

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §9. Matrix estimate (3) and counts after the signing

At level one a row outside I₁ has |g'| ≥ 3|g|/4 and ε ≤ |g|.
Thus its squared evaluation in score units grows by at most four
relative to the regularized evaluation at the optimizer. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset RealMove Slicing.Manuscript.Assign
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (a : Advance r) {j : Fin k}
  {P : Height.Params s.data} {one last : Bool} {C d d' : ℝ}

theorem groups_count (l : EarlyInput.Levels w P one last C d r) (hc : 1342177280 ≤ r.C)
    (i) (hi : i ∈ (u.groups a).I) :
    1 < ((u.groups a).G i).birth.h →
    (((u.groups a).G i).rows.card:ℝ) ≤
      r.C*((u.groups a).G i).birth.B/((u.groups a).G i).birth.h := by
  intro hh
  cases i with
  | inl i =>
    have hs : ((u.groups a).G (.inl i)).rows ⊆ (s.q.G i).rows :=
      fun _ hj => (r.mem_retained.mp ((u.advanced_left a).mp hj).1).1
    exact (Nat.cast_le.mpr (card_le_card hs)).trans
      ((r.rows.eq1 _ ((u.groups_left a).mp hi)).count hh)
  | inr t =>
    change 1 < t at hh
    have ht := (u.groups_right a).mp hi
    obtain ⟨v,hv,hvt,htv⟩ := Manuscript.FirstLevels.predecessor s.q.star_ge ht hh.ne'
    have hp := zero_lt_one.trans_le (dyadic_bounds s.q.star_ge hv).1
    have hs : ((u.groups a).G (.inr t)).rows ⊆ r.I v :=
      fun _ hj => (r.mem_new.mp ((u.advanced_right a).mp hj).1).2.2.2 v hv hvt
    exact (previous_list (hp.trans hvt) hp htv s.q.bn (by norm_num) hs (l.tight v hv)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hc] : 2*671088640 ≤ r.C) s.q.bn) (hp.trans hvt).le)

theorem score_square (hj : j ∈ u.ordinary) :
    (s.rows.g w.Dstar j)^2+(1/(N:ℝ)^10)^2 ≤ 4*(u.after j)^2 := by
  have hh : s.rows.g w.Dstar j = w.g j := (w.g_eq j).symm
  have hn : 1 ≤ (N:ℝ) := by
    have h₀ : N ≠ 0 := by
      intro h
      have hL := s.q.hl
      norm_num [L,h] at hL
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₀
  have he : 1/(N:ℝ)^10 ≤ |w.g j| := by
    rw [← u.score_eq]
    exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn (by decide))).trans
      (r.floor _ (u.mem_ordinary.mp hj).1)
  have h₁ := pow_le_pow_left₀ (by positivity) he 2
  have h₂ := pow_le_pow_left₀ (by positivity) (u.success_gap hj) 2
  rw [hh]
  rw [sq_abs] at h₁
  rw [mul_pow,sq_abs,sq_abs] at h₂
  linarith only [h₁,h₂,sq_nonneg (w.g j)]

theorem score_row (hs : u.Surviving) (hj : j ∈ u.ordinary) (z : Fin n → ℝ) :
    (∑ i, u.restricted.v j i / u.restricted.ell j * z i)^2 ≤
      4*((∑ i, s.rows.v j i*u.part z i)^2 /
        ((s.rows.g w.Dstar j)^2+(1/(N:ℝ)^10)^2)) := by
  have hp : 0 < |u.after j| := (mul_pos (by norm_num)
    (u.unmarked_pos (u.mem_ordinary.mp hj).1)).trans_le (u.success_gap hj)
  have hh : 0 < (s.rows.g w.Dstar j)^2+(1/(N:ℝ)^10)^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_pos.mp (by
      rw [show s.rows.g w.Dstar j = w.g j from (w.g_eq j).symm]
      exact u.unmarked_pos (u.mem_ordinary.mp hj).1))) (sq_nonneg _)
  rw [show u.restricted.ell j = u.after j / u.ρ j from rfl,u.part_sum hs]
  simp_rw [div_mul_eq_mul_div,← sum_div]
  rw [div_pow]
  rw [← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hp)) hh]
  exact (mul_le_mul_of_nonneg_left (u.score_square hj)
    (sq_nonneg _)).trans_eq (by ring)

theorem groups_frame (hs : u.Surviving) (l : EarlyInput.Levels w P one last C d r)
    (hc : 1342177280 ≤ r.C) (hb : s.q.B ≤ 2*a.B)
    (hd : levelFactor N P.drad one last 1 ≤ d') :
    ∃ Y₀ : Finset (Fin k), (Y₀.card:ℝ) ≤ r.C*(u.groups a).B ∧
      u.restricted.frame ((u.groups a).ordinary \ Y₀) u.restricted.ell
        (r.C*d'*(u.groups a).p) := by
  rw [u.groups_ordinary,u.groups_budget,u.groups_price]
  refine ⟨r.I 1,?_,?_⟩
  · have h₀ := l.tight 1 (unit_mem _)
    linarith only [h₀,hb,mul_le_mul_of_nonneg_right hc a.hb]
  intro z
  have h₀ := sum_le_sum (s:=u.ordinary \ r.I 1)
    (fun _ hj => u.score_row hs (mem_sdiff.mp hj).1 z)
  rw [← mul_sum] at h₀
  have ht := l.first (u.part z) (u.part_off z)
  have hh := (sum_le_sum_of_subset_of_nonneg
    (show u.ordinary \ r.I 1 ⊆ univ \ r.I 1 from sdiff_subset_sdiff (subset_univ _) Subset.rfl)
      (fun _ _ _ => by positivity)).trans ht
  have h₁ : 0 ≤ levelFactor N P.drad one last 1 := by
    cases one
    · exact zero_le_one
    exact zero_le_one.trans (phaseOneFactor_ge (EarlyInput.d₀_ge P) last le_rfl)
  have h₂ := mul_le_mul (mul_le_mul (by linarith only [hc] : 4*36 ≤ r.C) hd
    h₁ r.rows.constants.2.le) ((le_mul_of_one_le_left s.q.pp.le
      (by norm_num : (1:ℝ) ≤ 2)).trans a.hp) s.q.pp.le (mul_nonneg r.rows.constants.2.le
        (h₁.trans hd))
  refine h₀.trans ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  exact (show 4*(36*s.q.p*levelFactor N P.drad one last 1 * ∑ i, u.part z i^2) =
    4*36*levelFactor N P.drad one last 1*s.q.p*(∑ i, u.part z i^2) by ring).trans_le
    (mul_le_mul h₂ (u.part_sq z) (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (mul_nonneg r.rows.constants.2.le (h₁.trans hd)) a.pp.le))

end Slicing.Paper.Signing
end
end
