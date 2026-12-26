module

public import Slicing.PaperEarlyColumnCharge
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! # A strip estimate on the entire input face for (33)
The radial penalty can increase on large coordinates. Its variation is
bounded by a constant and a quadratic in the horizontal variable.
The quadratic extends harmonically as s²−t² in the strip. -/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.Frame
variable {n k : ℕ} {x : Allowance n k} {B T : ℝ}

theorem radial_shift {r : ℝ} {D v : Fin n → ℝ} (hr : 0 < r)
    (hD : ‖D‖ ≤ 7*r/8) (hB : 0 ≤ B) (hT : 100 ≤ T)
    (hv : ∀ i, |v i| ≤ r / T^6) {s : ℝ} (hs : |s| ≤ T^4) :
    (∀ i, |(D + s • v) i| ≤ r) ∧
    radial B r 16 2 (D + s • v) - radial B r 16 2 D ≤
      128*B/T^4 + 128*B/T^8 * s^2 := by
  have ht : 0 < T := by linarith
  have hy : ‖v‖ ≤ r / T^6 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    fun i => by simpa only [Real.norm_eq_abs] using hv i
  have hn : ‖D + s • v‖ ≤ ‖D‖ + |s| * (r / T^6) := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  have hy' : ‖D + s • v‖ ≤ r := by
    have hp : 8 ≤ T^2 := by nlinarith
    have he : T^4 * (r / T^6) = r / T^2 := by field_simp
    have hw : r / T^2 ≤ r/8 := by gcongr
    exact hn.trans ((add_le_add hD ((mul_le_mul_of_nonneg_right hs (by positivity :
      0 ≤ r / T^6)).trans (he.trans_le hw))).trans (by linarith))
  refine ⟨fun i => by simpa only [Real.norm_eq_abs] using
    (norm_le_pi_norm (D + s • v) i).trans hy', ?_⟩
  let A := 16 * max (‖D + s • v‖ / r - 3/4) 0
  let C := 16 * max (‖D‖ / r - 3/4) 0
  have hA : A ≤ 4 := by
    have h := (div_le_one hr).mpr hy'
    unfold A
    rcases max_choice (‖D + s • v‖ / r - 3/4) 0 with he|he <;> rw [he] <;> linarith
  have hC : C ≤ 4 := by
    have h := (div_le_one hr).mpr (show ‖D‖ ≤ r by linarith)
    unfold C
    rcases max_choice (‖D‖ / r - 3/4) 0 with he|he <;> rw [he] <;> linarith
  have hdiff : A - C ≤ 16 * (|s|/T^6) := by
    have hb : ‖D + s • v‖/r ≤ ‖D‖/r + |s|/T^6 := by
      rw [div_le_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne']
      exact hn.trans_eq (by ring)
    have he := le_max_left (‖D‖ / r - 3/4) 0
    have hh := le_max_right (‖D‖ / r - 3/4) 0
    unfold A C
    rcases max_choice (‖D + s • v‖ / r - 3/4) 0 with h|h <;> rw [h] <;>
      linarith only [he,hh,hb,show 0 ≤ |s|/T^6 by positivity]
  have hq : A^2 - C^2 ≤ 128 * (|s|/T^6) := by
    rw [sq_sub_sq]
    have hsum : 0 ≤ A+C := by unfold A C; positivity
    exact (mul_le_mul_of_nonneg_left hdiff hsum).trans
      ((mul_le_mul_of_nonneg_right (show A+C ≤ 8 by linarith) (by positivity :
        0 ≤ 16 * (|s|/T^6))).trans_eq (by ring))
  have hquad : |s|/T^6 ≤ 1/T^4 + s^2/T^8 := by
    field_simp
    nlinarith only [sq_nonneg (|s| - T^2),sq_abs s,sq_nonneg s,sq_nonneg (T^2)]
  simp only [radial,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  change B*A^2 - B*C^2 ≤ _
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left hquad
    (by norm_num))) hB).trans_eq (by ring)

theorem Optimum.quadratic_strip {P : (Fin n → ℝ) → ℝ} (w : Optimum x P) (v : Fin n → ℝ) {m B K Q : ℝ}
    (hm : 1 ≤ m) (ha : 0 ≤ x.test.ap) (hp : x.test.ap ≤ x.test.p)
    (hn : 0 ≤ P w.D) (hδ : w.delta ≤ B)
    (hv : ∀ i, m^2 * (v i)^2 ≤ x.test.cap)
    (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hpos : ∀ s : ℝ, |s| ≤ m →
      (∀ i, |(w.D + s • v) i| ≤ x.test.rad) ∧ P (w.D + s • v) - P w.D ≤ K + Q*s^2) :
    (∑ j, Real.log (1 + (response x.test v j)^2 / regular x.test w.D j)) ≤
      K + 4*(B+Q*m^2)/m + 10*m*x.test.p*sqLen v := by
  have hB : 0 ≤ B :=
    (add_nonneg (mul_nonneg (div_nonneg ha (by norm_num)) (sqLen_nonneg _)) hn).trans
      (w.energy_penalty.trans hδ)
  have hpp := ha.trans hp
  let B' := B + Q*m^2 + (5/2)*x.test.p*m^2*sqLen v
  have hB' : 0 ≤ B' := add_nonneg (add_nonneg hB (by positivity)) (mul_nonneg (by positivity) (sqLen_nonneg _))
  let f := Strip.f (eval x.test w.D) (response x.test v) x.test.eps
    (oriented x.test w.D v) (3/2*x.test.ap*sqLen v + Q)
  have he (s t) : f s t = plane x.test w.D v s t - Q*(s^2-t^2) := by
    unfold f Strip.f plane
    rw [add_mul, ← sub_sub]
    rfl
  have h0 (s : ℝ) (hs : |s| ≤ m) : f s 0 ≤ K := by
    rw [he]
    linarith only [(w.line_zero v (hpos s hs).1).trans (hpos s hs).2]
  have h1 (s t : ℝ) (hs : |s| ≤ m) (ht : 0 ≤ t) (ht' : t ≤ m) :
      f s t ≤ K+B' := by
    have hsq := pow_le_pow_left₀ ht ht' 2
    have h := (w.line_upper v (t := t) (hpos s hs).1 (fun i =>
      (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans (hv i)) ha hn).trans
      (add_le_add hδ (mul_le_mul_of_nonneg_right
        (mul_le_mul (show x.test.p + 3/2*x.test.ap ≤ (5/2)*x.test.p by linarith only [hp])
          hsq (sq_nonneg _) (by positivity)) (sqLen_nonneg _)))
    rw [he]
    unfold B'
    linarith only [h,hK,mul_le_mul_of_nonneg_left hsq hQ,mul_nonneg hQ (sq_nonneg s)]
  have h : f 0 1 ≤ K + 4*B'/m :=
    Strip.with_bottom _ _ _ _ x.test.eps_pos hm hB' h0 (fun s t hs ht ht' _ => h1 s t hs ht ht')
  rw [he,plane_one] at h
  have hmp := zero_lt_one.trans_le hm
  have hB'' : K+4*B'/m = K+4*(B+Q*m^2)/m + 10*m*x.test.p*sqLen v := by
    unfold B'
    field_simp
    ring
  rw [hB''] at h
  linarith only [h,mul_nonneg ha (sqLen_nonneg v),hQ]

theorem small_strip (w : Optimum x (radial B x.test.rad 16 2))
    (hT : 100 ≤ T) (hr : 0 < x.test.rad) (ha : 0 ≤ x.test.ap)
    (hp : x.test.ap ≤ x.test.p) (hB : 0 ≤ B) (hδ : w.delta ≤ B)
    (hD : ‖w.D‖ ≤ 7*x.test.rad/8)
    (hcap : (x.test.rad / T^2)^2 ≤ x.test.cap)
    (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ x.test.rad / T^6) :
    (∑ j, Real.log (1 + (response x.test v j)^2 / regular x.test w.D j)) ≤
      644*B/T^4 + 10*T^4*x.test.p*sqLen v := by
  have ht : 0 < T := by linarith
  have hc (i) : (T^4)^2 * (v i)^2 ≤ x.test.cap := by
    rw [← sq_abs (v i)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hv i) 2)
      (sq_nonneg (T^4))).trans ((show (T^4)^2 * (x.test.rad / T^6)^2 =
      (x.test.rad / T^2)^2 by field_simp).trans_le hcap)
  refine (w.quadratic_strip v (one_le_pow₀ (by linarith : 1 ≤ T)) ha hp
    (radial_nonneg hB (by norm_num) _) hδ hc (K := 128*B/T^4) (Q := 128*B/T^8)
    (by positivity) (by positivity) (fun _ hs => radial_shift hr hD hB hT hv hs)).trans_eq ?_
  field_simp
  ring

end Slicing.RealMove
end
end

@[expose] public section

/-! # A covariance detecting small scores in (33)
Add ρ times the rank-one form of each selected unit row. Its own
summand contributes at least ρ to that row's quadratic evaluation. -/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.Frame

theorem small_moment {n k : ℕ} (x : LogTest n k) (D : Fin n → ℝ) (H : Finset (Fin k))
    {ρ : ℝ} (hr : 0 < ρ) (hu : ∀ j ∈ H, ∑ i, (x.normal j i)^2 = 1)
    (hH : ∀ j ∈ H, regular x D j ≤ 2*ρ) :
    ∃ S : Cov n, S.PosSemidef ∧
      (∀ i, S i i = ρ * ∑ j ∈ H, (x.normal j i)^2) ∧
      S.trace = ρ * (H.card:ℝ) ∧ (H.card:ℝ) / 4 ≤ logGain x.normal (regular x D) S := by
  let w (j : Fin k) := if j ∈ H then ρ else 0
  let S := moment w x.normal
  have hw (j) : 0 ≤ w j := by
    unfold w
    split
    · exact hr.le
    · exact le_rfl
  have hS : S.PosSemidef := moment_psd hw _
  have hd (i) : S i i = ρ * ∑ j ∈ H, (x.normal j i)^2 := by
    rw [show S = moment w x.normal by rfl, moment_diag, mul_sum]
    simp only [w, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  refine ⟨S,hS,hd,?_,?_⟩
  · change (∑ i, S i i) = _
    simp only [hd, ← mul_sum]
    rw [sum_comm]
    have h : ∑ j ∈ H, ∑ i, (x.normal j i)^2 = ∑ _j ∈ H, (1:ℝ) :=
      sum_congr rfl hu
    rw [h,sum_const,nsmul_eq_mul,mul_one]
  have hq (j) (hj : j ∈ H) : ρ ≤ quad S (x.normal j) := by
    rw [show S = moment w x.normal by rfl, moment_quad]
    have hdot : x.normal j ⬝ᵥ x.normal j = 1 := by
      simpa only [dotProduct, sq] using hu j hj
    apply le_trans _ (single_le_sum (f := fun l => w l * (x.normal j ⬝ᵥ x.normal l)^2)
      (fun l _ => mul_nonneg (hw l) (sq_nonneg _)) (mem_univ j))
    simp [w,hj,hdot]
  have hlog : (1:ℝ)/4 ≤ Real.log (3/2) := by
    exact le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/2))
  unfold logGain
  calc
    _ = ∑ _j ∈ H, (1:ℝ)/4 := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ ∑ j ∈ H, Real.log (1 + quad S (x.normal j) / regular x D j) := by
      refine sum_le_sum fun j hj => hlog.trans (Real.log_le_log (by norm_num) ?_)
      have h : (1:ℝ)/2 ≤ quad S (x.normal j) / regular x D j :=
        (le_div_iff₀ (reg_pos x D j)).mpr (by linarith only [hq j hj,hH j hj])
      linarith only [h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ H) fun j _ _ =>
      Real.log_nonneg (le_add_of_nonneg_right
        (div_nonneg (quad_nn hS _) (reg_pos x D j).le))

end Slicing.RealMove
end
end

@[expose] public section

/-! # Unprotected rows of small score on the entire face, (33) -/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.Frame
variable {n k : ℕ} {x : Allowance n k} {B T : ℝ}

theorem unprotected_small (w : Optimum x (radial B x.test.rad 16 2))
    (hT : 100 ≤ T) (hr : 0 < x.test.rad) (ha : 0 ≤ x.test.ap)
    (hp : x.test.ap ≤ x.test.p) (hp' : 0 < x.test.p)
    (hB : 0 ≤ B) (hδ : w.delta ≤ B) (hD : ‖w.D‖ ≤ 7*x.test.rad/8)
    (hcap : (x.test.rad / T^2)^2 ≤ x.test.cap)
    (H : Finset (Fin k))
    (hu : ∀ j ∈ H, ∑ i, (x.test.normal j i)^2 = 1)
    (hH : ∀ j ∈ H, regular x.test w.D j ≤ 2*(1/(x.test.p * T^14)))
    (hc : ∀ i, 1024 * (∑ j ∈ H, (x.test.normal j i)^2) ≤
      x.test.p * T^2 * x.test.rad^2) :
    (H.card:ℝ) ≤ 659456*B/T^4 := by
  have ht : 0 < T := by linarith
  obtain ⟨S, hS, hd, htrace, hlow⟩ := small_moment x.test w.D H
    (by positivity : 0 < 1/(x.test.p * T^14)) hu hH
  have hfeas : feasible (fun _ => (x.test.rad / T^6)^2 / 1024) S := by
    refine ⟨hS,fun i => ?_⟩
    rw [hd]
    field_simp
    linarith only [hc i]
  have hup : logGain x.test.normal (regular x.test w.D) S ≤
      128*(644*B)/T^4 + 1310720*T^4*x.test.p*S.trace := by
    apply gain_of_scalar_strip _ _ (reg_pos _ _) hfeas (by positivity) hp'.le
    intro v hv
    apply small_strip w hT hr ha hp hB hδ hD hcap
    intro i
    exact abs_le_of_sq_le_sq ((hv i).trans_eq (by ring)) (by positivity)
  rw [htrace] at hup
  have htr : 1310720*T^4*x.test.p*(1/(x.test.p*T^14)*(H.card:ℝ)) ≤ (H.card:ℝ)/8 := by
    have hq : (10485760:ℝ) ≤ T^10 := by
      exact le_trans (by norm_num : (10485760:ℝ) ≤ 100^10)
        (pow_le_pow_left₀ (by norm_num) hT _)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) H.card)]
  rw [mul_div_assoc] at hup ⊢
  rw [mul_div_assoc] at hup
  linarith only [hlow,hup,htr]

end Slicing.RealMove
end
end

@[expose] public section

/-! # The actual assignment weights in the first restriction
Every incoming row is exceptional. The level-one group uses the initial
count k and all higher groups use the preceding exceptional list. -/

noncomputable section
namespace Slicing.Manuscript
open Finset RealMove Assign

def Assign.Band.empty {K b t E B : ℝ} : Band K b t E B where
  n := 0
  f := Fin.elim0
  N := Fin.elim0
  pos := fun i => Fin.elim0 i
  nn := fun i => Fin.elim0 i
  geom := fun i => Fin.elim0 i
  small := fun i => Fin.elim0 i
  large := fun i => Fin.elim0 i

@[simp] theorem Assign.Band.empty_total {K b t E B : ℝ} :
    (Band.empty (K:=K) (b:=b) (t:=t) (E:=E) (B:=B)).total = 0 := by
  exact sum_eq_zero (fun i _ => Fin.elim0 i)

namespace FirstLevels
variable {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
  {f : FirstInput a b c} (g : FirstLevels f) (X : Finset (Fin k))

theorem card_level (h : ℝ) (hh : h ∈ dyadicLevels (c.M*T n^4)) :
    ((g.group X h).card:ℝ) ≤ 2*671088640*f.o.budget/h := by
  by_cases he : h = 1
  · rw [he,div_one]
    have hk : ((g.group X 1).card:ℝ) ≤ k := by exact Nat.cast_le.mpr (by simpa using card_le_univ (g.group X 1))
    linarith only [hk,f.o.budget_ge,Nat.cast_nonneg (α:=ℝ) k]
  exact g.higher hh he

theorem four (t : ℝ) (ht : 0 ≤ t) : (t^(1/4:ℝ))^4 = t := by
  rw [← Real.rpow_mul_natCast ht,show (1/4:ℝ)*((4:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]

/-- The elementary state of the first input, valid for every nonnegative
energy since no incoming ordinary rows have to be reassigned. -/
def incoming {E : ℝ} (he : 0 ≤ E) :
    Incoming (2*671088640) c.M (c.M*T n^4) (T n^(1/4:ℝ)) f.o.budget E where
  old := fun _ => Band.empty
  unit := Band.empty
  unit_ratio := fun i => Fin.elim0 i
  exceptions := k
  exc := by linarith only [f.o.budget_ge,Nat.cast_nonneg (α:=ℝ) k]
  high := 1
  high_ge := le_rfl
  forced := fun _ => 0
  prev := by
    intro h hh
    have hn := zero_le_one.trans (dyadic_bounds le_rfl hh).1
    have hb := f.o.budget_pos
    positivity
  new := (g.group X 1).card
  partition := by
    simp only [sum_const_zero,Band.empty_total,add_zero]
    exact Nat.cast_le.mpr (by simpa using card_le_univ (g.group X 1))
  hk := by norm_num
  hm := c.M_ge
  hx := Real.one_le_rpow f.o.large.T_ge (by norm_num)
  hd := one_le_mul_of_one_le_of_one_le c.M_ge (one_le_pow₀ f.o.large.T_ge)
  hD := by
    rw [mul_pow,← pow_mul,show (2:ℕ)*8 = 4*4 by decide,pow_mul _ 4 4,four _ f.o.large.tp.le]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ c.M_ge (by decide)) (by positivity)
  hb := f.o.budget_pos.le
  he := he

def mass :=
  ∑ h ∈ dyadicLevels (c.M*T n^4),
    2 * lam n k * T n^(1/4:ℝ) * h * eighth h * ((g.group X h).card:ℝ)

theorem mass_eq {E : ℝ} (he : 0 ≤ E) :
    g.mass X = (g.incoming X he).massOne (lam n k) (fun h => (g.group X h).card) := by
  unfold mass
  rw [← add_sum_erase _ _ (unit_mem _)]
  simp only [Incoming.massOne,incoming,eighth,Real.one_rpow,mul_one]

theorem eq10 :
    g.mass X ≤ 550*(2*671088640)*c.M*T n^(3/4:ℝ)*(lam n k*f.o.budget) := by
  rw [g.mass_eq X (le_refl 0)]
  exact (g.incoming X (le_refl 0)).eq10_one f.o.large.price_pos.le (add_zero _).le
    (four _ f.o.large.tp.le) (fun h hh => g.higher (mem_erase.mp hh).2 (mem_erase.mp hh).1)

end FirstLevels
end Slicing.Manuscript
end
end

@[expose] public section

/-! # Protected small scores at the first restriction, §6
Take a single strip in the direction D/T⁶. For every protected input
with a small final score, the response in that direction dominates the
regularized score. The strip inequality then counts these rows together. -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove
variable {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

namespace FirstInput

theorem protected_value (f : FirstInput a b c) (j : Fin k)
    (hj : j ∈ f.o.prepared.H \ f.o.deferred) :
    1 ≤ lam n k * (f.o.data.test.value j)^2 := by
  have hm : 0 < massFree (a j) f.o.prepared.J := by
    have hne : massFree (a j) f.o.prepared.J ≠ 0 := by
      intro h₀
      have hu := f.unit j
      simp [Opening.data,onFace,h₀] at hu
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
  have hp := f.o.large.price_pos
  have ht := (f.target j (mem_sdiff.mp hj).1).trans (f.o.protect j hj)
  have h : 1 / Real.sqrt (lam n k) ≤ |f.o.data.test.value j| := by
    change 1 / Real.sqrt (lam n k) ≤
      |score (a j) (b j) f.o.point₀ / massFree (a j) f.o.prepared.J|
    rw [abs_div,abs_of_pos hm,le_div_iff₀ hm,one_div,inv_mul_eq_div]
    exact ht
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow,one_pow,Real.sq_sqrt hp.le,sq_abs,div_le_iff₀ hp,mul_comm] at hsq
  exact hsq

private theorem small_log {p t y d e : ℝ}
    (hp : 0 < p) (ht : 100 ≤ t) (hv : 1 ≤ p*y^2)
    (hg : |y+d|^2 < 1/(p*t^14)) (he : e^2 ≤ 1/(p*t^14)) (he' : 0 < e) :
    1/4 ≤ Real.log (1 + (d/t^6)^2 / ((y+d)^2+e^2)) := by
  have ht' : 0 < t := by linarith
  have ht₂ : 8 ≤ t^2 := by nlinarith
  have ht₁₄ : 8 ≤ t^14 := ht₂.trans (pow_le_pow_right₀ (by linarith) (by decide))
  rw [sq_abs] at hg
  have hgg : p*(y+d)^2 ≤ 1/4 := by
    have hx := (lt_div_iff₀ (by positivity : 0 < p*t^14)).mp hg
    linarith only [hx,mul_le_mul_of_nonneg_right ht₁₄ (mul_nonneg hp.le (sq_nonneg (y+d)))]
  have hd : 1/4 ≤ p*d^2 := by
    linarith only [hv,hgg,mul_nonneg hp.le (sq_nonneg (y+2*d))]
  have hlen : (y+d)^2 + e^2 ≤ (d/t^6)^2 := by
    refine (add_le_add hg.le he).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg t),ht₂]
  have hdiv := (one_le_div (show 0 < (y+d)^2 + e^2 by positivity)).mpr hlen
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  exact le_trans (by norm_num at hlog; linarith only [hlog] : (1:ℝ)/4 ≤ Real.log 2)
    (Real.log_le_log (by norm_num) (by linarith only [hdiv]))

theorem few_protected (f : FirstInput a b c)
    (he : f.o.data.test.eps^2 ≤ 1/(lam n k * T n ^14))
    (hc : 1/(T n)^4 ≤ c.cR) :
    (((f.o.prepared.H \ f.o.deferred).filter
      (fun j => |RealMove.eval f.o.data.test f.w.D j|^2 < 1/(lam n k * T n^14))).card:ℝ) ≤
        1000000*f.o.budget / (T n)^4 := by
  let v (i : Fin n) := f.w.D i / (T n)^6
  let S := (f.o.prepared.H \ f.o.deferred).filter
    (fun j => |RealMove.eval f.o.data.test f.w.D j|^2 < 1/(lam n k * T n^14))
  let L (j) := Real.log (1 + (response f.o.data.test v j)^2 /
    regular f.o.data.test f.w.D j)
  have hp := f.o.large.price_pos
  have ht := f.o.large.tp
  have ht₄ := one_le_pow₀ f.o.large.T_ge (n := 4)
  have hb := f.o.budget_pos
  have hresp (j) : response f.o.data.test v j =
      response f.o.data.test f.w.D j / T n ^ 6 := by
    simp only [v,response,← mul_div_assoc,← sum_div]
  have hl (j) (hj : j ∈ S) : 1/4 ≤ L j := by
    obtain ⟨hj,hg⟩ := mem_filter.mp hj
    unfold L
    rw [hresp]
    exact small_log hp f.o.large.ht (f.protected_value j hj)
      (d := response f.o.data.test f.w.D j) hg he f.o.data.test.eps_pos
  have hsum : (S.card:ℝ) / 4 ≤ ∑ j, L j := by
    have h := sum_le_sum hl
    rw [sum_const,nsmul_eq_mul,mul_one_div] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun j _ _ =>
      Real.log_nonneg (le_add_of_nonneg_right
        (div_nonneg (sq_nonneg _) (reg_pos f.o.data.test f.w.D j).le)))
  have hcap : (f.o.data.test.rad / T n ^ 2)^2 ≤ f.o.data.test.cap := by
    change ((1/9:ℝ) / T n ^ 2)^2 ≤ c.cR
    rw [div_pow, ← pow_mul,show (2:ℕ)*2 = 4 by decide]
    exact (div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans hc
  have hv (i) : |v i| ≤ f.o.data.test.rad / T n ^ 6 := by
    unfold v
    rw [abs_div,abs_of_pos (by positivity : 0 < T n ^ 6)]
    exact div_le_div_of_nonneg_right (f.w.feasible i) (by positivity)
  have hu := hsum.trans (small_strip f.w f.o.large.ht (by norm_num [Opening.data])
    (show 0 ≤ lam n k/100 by positivity)
    (show lam n k/100 ≤ lam n k by linarith) hb.le f.delta f.norm hcap v hv)
  have hv₂ : sqLen v = sqLen f.w.D / T n ^ 12 := by
    simp only [sqLen,v,div_pow,← pow_mul,show (6:ℕ)*2 = 12 by decide,← sum_div]
  have henergy := f.energy
  change lam n k/100 * sqLen f.w.D ≤ _ at henergy
  have hcost : 10*T n^4*f.o.data.test.p*sqLen v ≤ 2000*f.o.budget / T n^4 := by
    rw [hv₂,show f.o.data.test.p = lam n k from rfl]
    field_simp
    linarith only [henergy,mul_le_mul_of_nonneg_left ht₄ hb.le]
  change (S.card:ℝ) ≤ _
  rw [mul_div_assoc (644:ℝ) f.o.budget] at hu
  rw [mul_div_assoc (2000:ℝ) f.o.budget] at hcost
  rw [mul_div_assoc (1000000:ℝ) f.o.budget]
  linarith only [hu,hcost,div_nonneg hb.le (pow_nonneg ht.le 4)]

end FirstInput
end Slicing.Manuscript
end
end

@[expose] public section

/-! # The first application of (33) before any prescribed deletion -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove
variable {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

namespace Large
variable (h : Large c n k)
include h

theorem T_cube : T n ^ 3 ≤ L n := by
  have ht := h.tp
  have hsq := Real.sq_sqrt ht.le
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  have h₁ : 10 ≤ Real.sqrt (T n) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [h.ht]
  rw [← Real.log_le_log_iff (pow_pos ht 3) h.lp, Real.log_pow]
  change ((3:ℕ):ℝ) * Real.log (T n) ≤ T n
  have he : Real.log (T n) = 2 * Real.log (Real.sqrt (T n)) := by
    simpa only [hsq,Nat.cast_ofNat] using Real.log_pow (Real.sqrt (T n)) 2
  rw [he]
  push_cast
  nlinarith only [hl,h₁,hsq]

theorem threshold : 1/((n:ℝ)^3)^2 ≤ 1/(lam n k * T n^14) := by
  have ht := h.tp
  have hp := h.price_pos
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.hn
  have hL : L n ≤ n := (Real.log_le_sub_one_of_pos (by linarith : 0 < (n:ℝ))).trans
    (by linarith)
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ T n^14 := mul_le_of_le_one_left (by positivity) h.price_le
    _ ≤ T n^(3*6) := pow_le_pow_right₀ h.T_ge (by decide)
    _ ≤ _ := by rw [pow_mul,← pow_mul (n:ℝ)]; exact pow_le_pow_left₀ (by positivity) (h.T_cube.trans hL) 6

theorem eps_small : (1/(n:ℝ)^10)^2 ≤ 1/(lam n k * T n^14) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.hn
  rw [div_pow,one_pow]
  apply le_trans _ h.threshold
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hn (by decide)) _)

end Large

namespace FirstInput
variable (f : FirstInput a b c)

def tiny (j : Fin k) : Prop :=
  |eval f.o.data.test f.w.D j|^2 < 1/(lam n k * T n^14)

open scoped Classical in
def vulnerable := (univ \ f.o.prepared.H).filter f.tiny

theorem moving (i : Fin n) :
    lam n k * (∑ j ∈ univ \ f.o.prepared.H, (f.o.data.test.normal j i)^2) ≤
      (c.Wu n k)^2 := by
  by_cases hi : i ∈ f.o.prepared.J
  · simp [Opening.data,onFace,hi]
    exact sq_nonneg _
  rw [mul_sum]
  apply le_trans _ (f.o.prepared.moving i hi)
  refine sum_le_sum fun j _ => ?_
  simp only [Opening.data,onFace,ite_eq_right hi,div_pow,massFree,
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_div_assoc]
  exact le_rfl

open scoped Classical

theorem few_unprotected (hc : 1/(T n)^4 ≤ c.cR)
    (hu : 82944*(c.cu / Real.sqrt c.J)^2 ≤ T n) :
    (f.vulnerable.card:ℝ) ≤ 659456*f.o.budget/T n^4 := by
  have h := f.o.large
  have ht := h.tp
  have hp := h.price_pos
  refine unprotected_small f.w h.ht (by norm_num [Opening.data])
    (show 0 ≤ lam n k/100 by positivity) (show lam n k/100 ≤ lam n k by linarith)
    hp f.o.budget_pos.le f.delta f.norm ?_ _ (fun j _ => f.unit j) ?_ ?_
  · change ((1/9:ℝ) / T n^2)^2 ≤ c.cR
    rw [div_pow,← pow_mul]
    exact (div_le_div_of_nonneg_right (by norm_num : ((1:ℝ)/9)^2 ≤ 1)
      (by positivity : 0 ≤ T n^4)).trans hc
  · intro j hj
    have hh := (mem_filter.mp hj).2
    unfold tiny at hh
    rw [sq_abs] at hh
    change (eval f.o.data.test f.w.D j)^2 + (1/(n:ℝ)^10)^2 ≤ 2*(1/(lam n k*T n^14))
    linarith only [hh,h.eps_small]
  · intro i
    have hv : lam n k * (∑ j ∈ f.vulnerable, (f.o.data.test.normal j i)^2) ≤
        (c.Wu n k)^2 := by
      refine le_trans ?_ (f.moving i)
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) hp.le
    rw [Constants.Wu,mul_pow,mul_pow,Real.sq_sqrt ht.le] at hv
    change 1024 * _ ≤ lam n k * T n^2 * (1/9)^2
    apply le_of_mul_le_mul_left _ hp
    linarith only [hv,mul_le_mul_of_nonneg_right hu (show 0 ≤ lam n k^2*T n by positivity)]

end FirstInput
end Slicing.Manuscript
end
end

@[expose] public section

/-! # A radial proof of the phase one tail bound in (32)

Along D the norm of (1 + s u/m)D is affine in s. The squared positive
part has a global tangent upper bound with quadratic remainder. Subtract
both terms harmonically in the strip so the bottom allowance is zero. -/

noncomputable section
namespace Slicing.RealMove
open Finset Slicing.Frame
variable {n k : ℕ} {x : Allowance n k} {B r m u : ℝ}

private theorem pos_part_sq (a z : ℝ) :
    (max (a+z) 0)^2 - (max a 0)^2 ≤ 2*max a 0*z + z^2 := by
  rcases le_total 0 a with h|h
  · rw [max_eq_left h]
    rcases max_choice (a+z) 0 with hz|hz <;> rw [hz] <;> nlinarith [sq_nonneg (a+z)]
  · rw [max_eq_right h]
    rcases le_total 0 (a+z) with hz|hz
    · rw [max_eq_left hz]
      simpa using pow_le_pow_left₀ hz (show a+z ≤ z by linarith) 2
    · rw [max_eq_right hz]
      simpa using sq_nonneg z

private theorem tangent_radial {D : Fin n → ℝ} (hr : 0 < r)
    (hD : ‖D‖ ≤ 7*r/8) (hB : 0 ≤ B) (hm : 1 ≤ m)
    (hu : 0 < u) (hu' : u ≤ 1/8) :
    ∃ c q : ℝ, 0 ≤ q ∧ q*m^2 ≤ 4*B ∧ ∀ s : ℝ, |s| ≤ m →
      (∀ i, |(D + s • ((u/m) • D)) i| ≤ r) ∧ -8*B ≤ c*s ∧
      radial B r 16 2 (D + s • ((u/m) • D)) - radial B r 16 2 D ≤ c*s + q*s^2 := by
  have hm' := zero_lt_one.trans_le hm
  let a := ‖D‖/r
  let b := max (a-3/4) 0
  let d := u/m*a
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 7/8 := (div_le_iff₀ hr).mpr (by linarith only [hD])
  have hb : 0 ≤ b := le_max_right _ _
  have hb' : b ≤ 1/8 := max_le (by linarith only [ha']) (by norm_num)
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : d*m ≤ 1/8 := by
    have h : d*m = u*a := by unfold d; field_simp
    rw [h]
    exact (mul_le_of_le_one_right hu.le (by linarith only [ha'])).trans hu'
  refine ⟨512*B*b*d,256*B*d^2,by positivity,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hd hm'.le) hd' 2) hB
    linarith only [h]
  intro s hs
  have ht : |s * (u/m)| ≤ 1/8 := by
    rw [abs_mul, abs_of_pos (div_pos hu hm')]
    apply (mul_le_mul_of_nonneg_right hs (div_pos hu hm').le).trans
    rw [mul_div_cancel₀ _ hm'.ne']
    exact hu'
  have hpos : 0 ≤ 1 + s*(u/m) := by linarith only [(abs_le.mp ht).1]
  have he : ‖D + s • ((u/m) • D)‖ = (1+s*(u/m))*‖D‖ := by
    rw [smul_smul]
    rw [show D + (s*(u/m)) • D = (1+s*(u/m)) • D by rw [add_smul,one_smul],
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hpos]
  refine ⟨?_,?_,?_⟩
  · have hn : ‖D + s • ((u/m) • D)‖ ≤ r := by
      rw [he]
      have hleft : 1+s*(u/m) ≤ 9/8 := by linarith only [(abs_le.mp ht).2]
      exact (mul_le_mul hleft hD (norm_nonneg _) (by norm_num)).trans (by linarith)
    exact fun i => by simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm (D + s • ((u/m) • D)) i).trans hn
  · have hd'' : -1/8 ≤ d*s := by
      linarith only [hd',mul_le_mul_of_nonneg_left (abs_le.mp hs).1 hd]
    have h := mul_le_mul_of_nonneg_left hd'' (mul_nonneg hB hb)
    linarith only [h,mul_le_mul_of_nonneg_left hb' hB]
  · have ha'' : ‖D + s • ((u/m) • D)‖/r - 3/4 = a-3/4+d*s := by
      rw [he]
      unfold d a
      ring
    simp only [radial,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,ha'']
    change B*(16*max (a-3/4+d*s) 0)^2 - B*(16*b)^2 ≤ _
    have h : (max (a-3/4+d*s) 0)^2 - b^2 ≤ 2*b*(d*s) + (d*s)^2 :=
      pos_part_sq _ _
    linarith only [mul_le_mul_of_nonneg_left h hB]

private theorem log_scale_down {a z : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hz : 0 ≤ z) :
    a*Real.log (1+z) ≤ Real.log (1+a*z) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 0 < 1+z by positivity) (show (0:ℝ) < 1 by norm_num)
    ha (sub_nonneg.mpr ha') (show a+(1-a) = 1 by ring)
  simpa only [smul_eq_mul,Real.log_one,mul_zero,add_zero,
    show a*(1+z)+(1-a)*1 = 1+a*z by ring] using h

private theorem response_line (t : LogTest n k) (D : Fin n → ℝ) (z : ℝ) (j : Fin k) :
    response t (z • D) j = z * response t D j := by
  simp only [response,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm (t.normal j _) z]

private theorem length_line (D : Fin n → ℝ) (z : ℝ) :
    sqLen (z • D) = z^2 * sqLen D := by
  simp only [sqLen,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]

/-- The strip with the tangent and quadratic part of the penalty removed.
The penalty vanishes from the bottom estimate. -/
theorem radial_tail_strip (w : Optimum x (radial B x.test.rad 16 2))
    (hr : 0 < x.test.rad) (ha : 0 ≤ x.test.ap)
    (hp : x.test.ap ≤ x.test.p) (hB : 0 ≤ B) (hδ : w.delta ≤ B)
    (hD : ‖w.D‖ ≤ 7*x.test.rad/8) (hu : 0 < u) (hu' : u ≤ 1/8)
    (hcap : (u*x.test.rad)^2 ≤ x.test.cap) (hm : 1 ≤ m) :
    (∑ j, Real.log (1 + (response x.test ((u/m) • w.D) j)^2 / regular x.test w.D j)) ≤
      (52*B + 10*u^2*x.test.p*sqLen w.D) / m := by
  have hm' := zero_lt_one.trans_le hm
  have hpp := ha.trans hp
  let v := (u/m) • w.D
  have hv (i) : m^2*(v i)^2 ≤ x.test.cap := by
    have he : m * v i = u * w.D i := by
      rw [show v i = (u/m)*w.D i from rfl, ← mul_assoc, mul_div_cancel₀ _ hm'.ne']
    rw [← mul_pow,he,← sq_abs,abs_mul,abs_of_pos hu]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (w.feasible i) hu.le) 2).trans hcap
  obtain ⟨c,q,hq,hqm,hpos⟩ := tangent_radial hr hD hB hm hu hu'
  let B' := 13*B + (5/2)*x.test.p*m^2*sqLen v
  have hB' : 0 ≤ B' :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (sqLen_nonneg v))
  let f := Strip.f (eval x.test w.D) (response x.test v) x.test.eps
    (oriented x.test w.D v + c) (3/2*x.test.ap*sqLen v + q)
  have he (s t) : f s t = plane x.test w.D v s t - c*s - q*(s^2-t^2) := by
    unfold f Strip.f plane logs eval
    ring
  have h0 (s : ℝ) (hs : |s| ≤ m) : f s 0 ≤ 0 := by
    rw [he]
    linarith only [(w.line_zero v (hpos s hs).1).trans (hpos s hs).2.2]
  have h1 (s t : ℝ) (hs : |s| ≤ m) (ht : 0 ≤ t) (ht' : t ≤ m) :
      f s t ≤ B' := by
    have hsq := pow_le_pow_left₀ ht ht' 2
    have h := (w.line_upper v (t := t) (hpos s hs).1 (fun i =>
      (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans (hv i)) ha
      (radial_nonneg hB (by norm_num) _)).trans
      (add_le_add hδ (mul_le_mul_of_nonneg_right
        (mul_le_mul (show x.test.p + 3/2*x.test.ap ≤ (5/2)*x.test.p by linarith only [hp])
          hsq (sq_nonneg _) (by positivity)) (sqLen_nonneg _)))
    rw [he]
    unfold B'
    linarith only [h,(hpos s hs).2.1,hqm,mul_le_mul_of_nonneg_left hsq hq,
      mul_nonneg hq (sq_nonneg s)]
  have h : f 0 1 ≤ 4*B'/m :=
    Strip.strip _ _ _ _ x.test.eps_pos hm hB' h0 h1
  rw [he,plane_one] at h
  have hB'' : 4*B'/m = (52*B + 10*u^2*x.test.p*sqLen w.D)/m := by
    unfold B' v
    rw [length_line]
    field_simp
    ring
  rw [hB''] at h
  change (∑ j, Real.log (1 + (response x.test v j)^2 / regular x.test w.D j)) ≤ _
  linarith only [h,mul_nonneg ha (sqLen_nonneg v),hq]

/-- Phase one of (32), with an absolute coefficient on the energy term. -/
theorem radial_tail_precise (w : Optimum x (radial B x.test.rad 16 2))
    (hr : 0 < x.test.rad) (ha : 0 ≤ x.test.ap)
    (hp : x.test.ap ≤ x.test.p) (hB : 0 ≤ B) (hδ : w.delta ≤ B)
    (hD : ‖w.D‖ ≤ 7*x.test.rad/8) (hu : 0 < u) (hu' : u ≤ 1/8)
    (hcap : (u*x.test.rad)^2 ≤ x.test.cap) (hm : 1 ≤ m) :
    (∑ j, Real.log (1 + (response x.test w.D j)^2 / regular x.test w.D j / m^2)) ≤
      (52/u^2*B + 10*x.test.p*sqLen w.D) / m := by
  have hm' := zero_lt_one.trans_le hm
  have hu2 : u^2 ≤ 1 := pow_le_one₀ hu.le (by linarith only [hu'])
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
  rw [mul_sum]
  refine le_trans ?_ ((radial_tail_strip w hr ha hp hB hδ hD hu hu' hcap hm).trans_eq ?_)
  · apply sum_le_sum
    intro j _
    have hj := reg_pos x.test w.D j
    rw [response_line,show (u/m * response x.test w.D j)^2 / regular x.test w.D j =
      u^2 * ((response x.test w.D j)^2 / regular x.test w.D j / m^2) by ring]
    exact log_scale_down (sq_nonneg u) hu2 (by positivity)
  · field_simp

/-- The uniform form with coefficient C(u) = 52/u². -/
theorem radial_tail (w : Optimum x (radial B x.test.rad 16 2))
    (hr : 0 < x.test.rad) (ha : 0 ≤ x.test.ap)
    (hp : x.test.ap ≤ x.test.p) (hB : 0 ≤ B) (hδ : w.delta ≤ B)
    (hD : ‖w.D‖ ≤ 7*x.test.rad/8) (hu : 0 < u) (hu' : u ≤ 1/8)
    (hcap : (u*x.test.rad)^2 ≤ x.test.cap) (hm : 1 ≤ m) :
    (∑ j, Real.log (1 + (response x.test w.D j)^2 / regular x.test w.D j / m^2)) ≤
      (52/u^2)*(B+x.test.p*sqLen w.D)/m := by
  apply (radial_tail_precise w hr ha hp hB hδ hD hu hu' hcap hm).trans
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans hm)
  have hc : 10 ≤ 52/u^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hu)).mpr
    linarith only [pow_le_pow_left₀ hu.le hu' 2]
  rw [mul_add, mul_assoc 10]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (ha.trans hp) (sqLen_nonneg _)))

end Slicing.RealMove
end
end

@[expose] public section

/-! # Summing the weighted recurrence of §§3 and 13

The chronology includes each restart as a separate index. On other
indices p doubles and both (15) and the recurrence for B are exact.
The arguments of BudgetRun are the three terms of (74), the absolute
constant of (75), and the final product p B. The variable q stands for
T^(-ς) (Q/T + H/L). Its sum may include an unfinished preparation.
The error e on completed steps is the positive supremum (14).
The function β records β⁺, including the exceptional and deferred rows.
-/
noncomputable section
namespace Slicing.Manuscript
open Finset

def stepInd (s : Finset ℕ) (i : ℕ) : ℝ := if i ∈ s then 1 else 0

structure BudgetRun (initial extra err C pB : ℝ) where
  n : ℕ
  p : ℕ → ℝ
  B : ℕ → ℝ
  β : ℕ → ℝ
  a : ℕ → ℝ
  q : ℕ → ℝ
  e : ℕ → ℝ
  Cs : ℕ → ℝ
  E : ℕ → ℝ
  Φ : ℕ → ℝ
  PiPenalty : ℕ → ℝ
  star : ℕ → ℝ
  restart : Finset ℕ
  transition : Finset ℕ
  K : ℝ
  c : ℝ
  A : ℝ
  J : ℝ
  K₀ : ℝ
  K_ge : 1 ≤ K
  c_pos : 0 < c
  J_nn : 0 ≤ J
  K₀_ge : 2*K ≤ K₀
  scale : Real.exp (2*K*A + 2 + 2*J) * K₀ ≤ C
  twice : restart.card ≤ 2
  once : transition.card ≤ 1
  a_sum : ∑ i ∈ range n, a i ≤ A
  q_sum : ∑ i ∈ range n, p i * q i ≤ extra
  e_sum : ∑ i ∈ range n, p i * e i = err
  p_pos : ∀ i ≤ n, 0 < p i
  B_nn : ∀ i ≤ n, 0 ≤ B i
  β_nn : ∀ i ≤ n, 0 ≤ β i
  a_nn : ∀ i < n, 0 ≤ a i
  q_nn : ∀ i < n, 0 ≤ q i
  e_nn : ∀ i < n, 0 ≤ e i
  init : p 0 * B 0 ≤ K₀ * initial
  init_β : β 0 = B 0
  step : ∀ i < n, i ∉ restart →
    p (i+1) = 2*p i ∧
    B (i+1) = B i/2 + (K*a i + stepInd transition i)*B i + K*q i + e i ∧
    Cs i = β i/2 + (K*a i + stepInd transition i)*B i + K*q i + e i - β (i+1)
  reset : ∀ i < n, i ∈ restart →
    p (i+1)*B (i+1) ≤ Real.exp J * (p i*B i) ∧ β (i+1) ≤ B (i+1) ∧ Cs i = 0
  eq16 : ∀ i < n, 0 ≤ Cs i ∧ c*(a i*E i + Φ i + PiPenalty i + star i) ≤ Cs i
  last : p n * B n = pB

namespace BudgetRun
variable {initial extra err C pB Z : ℝ} (u : BudgetRun initial extra err C pB)

private theorem ind_nn (s : Finset ℕ) (i : ℕ) : 0 ≤ stepInd s i := by
  unfold stepInd
  split <;> norm_num

private theorem ind_sum (s : Finset ℕ) (m : ℕ) :
    ∑ i ∈ range m, stepInd s i ≤ (s.card:ℝ) := by
  unfold stepInd
  rw [sum_boole]
  exact Nat.cast_le.mpr (card_le_card (fun i hi => (mem_filter.mp hi).2))

def growth (i : ℕ) :=
  2*u.K*u.a i + 2*stepInd u.transition i + u.J*stepInd u.restart i

def increment (i : ℕ) := 2*u.p i*(u.K*u.q i + u.e i)

def reserve (i : ℕ) := u.p i * (u.B i - u.β i)

theorem K_nn : 0 ≤ u.K := zero_le_one.trans u.K_ge

theorem growth_nn (i : ℕ) (hi : i < u.n) : 0 ≤ u.growth i :=
  add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) u.K_nn) (u.a_nn i hi))
    (mul_nonneg (by norm_num) (ind_nn _ _))) (mul_nonneg u.J_nn (ind_nn _ _))

theorem increment_nn (i : ℕ) (hi : i < u.n) : 0 ≤ u.increment i :=
  mul_nonneg (mul_nonneg (by norm_num) (u.p_pos i hi.le).le)
    (add_nonneg (mul_nonneg u.K_nn (u.q_nn i hi)) (u.e_nn i hi))

theorem weighted_step (i : ℕ) (hi : i < u.n) (hr : i ∉ u.restart) :
    u.p (i+1)*u.B (i+1) =
      (1 + 2*u.K*u.a i + 2*stepInd u.transition i)*(u.p i*u.B i) + u.increment i ∧
    2*u.p i*u.Cs i = u.reserve (i+1) - u.reserve i := by
  obtain ⟨hp,hb,hc⟩ := u.step i hi hr
  unfold reserve increment
  rw [hp,hb,hc]
  constructor <;> ring

theorem beta_bound (i : ℕ) (hi : i ≤ u.n) : u.β i ≤ u.B i := by
  induction i with
  | zero => exact u.init_β.le
  | succ i ih =>
    by_cases hr : i ∈ u.restart
    · exact (u.reset i hi hr).2.1
    obtain ⟨_,hb,hc⟩ := u.step i hi hr
    linarith only [hb,hc,(u.eq16 i hi).1,ih (Nat.le_of_succ_le hi)]

theorem weighted_growth (i : ℕ) (hi : i < u.n) :
    u.p (i+1)*u.B (i+1) ≤ Real.exp (u.growth i)*(u.p i*u.B i) + u.increment i := by
  have hprod := mul_nonneg (u.p_pos i hi.le).le (u.B_nn i hi.le)
  by_cases hr : i ∈ u.restart
  · have hg : u.J ≤ u.growth i := by
      simp only [growth,stepInd,hr,ite_true,mul_one]
      exact le_add_of_nonneg_left (add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) u.K_nn) (u.a_nn i hi))
        (mul_nonneg (by norm_num) (ind_nn _ _)))
    exact (u.reset i hi hr).1.trans ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hg)
      hprod).trans (le_add_of_nonneg_right (u.increment_nn i hi)))
  have hg : 1+2*u.K*u.a i+2*stepInd u.transition i = u.growth i + 1 := by
    unfold growth
    rw [show stepInd u.restart i = 0 from ite_eq_right hr]
    ring
  rw [(u.weighted_step i hi hr).1,hg]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ hprod
  exact Real.add_one_le_exp _

theorem total_growth (m : ℕ) (hm : m ≤ u.n) :
    ∑ i ∈ range m, u.growth i ≤ 2*u.K*u.A + 2 + 2*u.J := by
  have ha := (sum_le_sum_of_subset_of_nonneg (range_mono hm)
    (fun i hi _ => u.a_nn i (mem_range.mp hi))).trans u.a_sum
  have h1 : ∑ i ∈ range m, stepInd u.transition i ≤ 1 :=
    (ind_sum u.transition m).trans (by exact_mod_cast u.once)
  have h2 : ∑ i ∈ range m, stepInd u.restart i ≤ 2 :=
    (ind_sum u.restart m).trans (by exact_mod_cast u.twice)
  unfold growth
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left ha u.K_nn,h1,
    mul_le_mul_of_nonneg_left h2 u.J_nn]

theorem total_increment (m : ℕ) (hm : m ≤ u.n) (hZ : Z = initial + extra + err) :
    u.p 0*u.B 0 + ∑ i ∈ range m, u.increment i ≤ u.K₀ * Z := by
  have hn := sum_le_sum_of_subset_of_nonneg (range_mono hm)
    (fun i hi _ => u.increment_nn i (mem_range.mp hi))
  have hq : 0 ≤ ∑ i ∈ range u.n, u.p i*u.q i :=
    sum_nonneg fun i hi => mul_nonneg (u.p_pos i (mem_range.mp hi).le).le
      (u.q_nn i (mem_range.mp hi))
  have he : 0 ≤ ∑ i ∈ range u.n, u.p i*u.e i :=
    sum_nonneg fun i hi => mul_nonneg (u.p_pos i (mem_range.mp hi).le).le
      (u.e_nn i (mem_range.mp hi))
  have heq : (∑ i ∈ range u.n, u.increment i) =
      2*u.K*(∑ i ∈ range u.n, u.p i*u.q i) + 2*(∑ i ∈ range u.n, u.p i*u.e i) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold increment; ring
  rw [hZ]
  conv_rhs => arg 2; arg 2; rw [← u.e_sum]
  have h₂ : 2 ≤ u.K₀ := by linarith only [u.K₀_ge,u.K_ge]
  linarith only [u.init,hn,heq,mul_le_mul_of_nonneg_left u.q_sum u.K_nn,
    mul_le_mul_of_nonneg_right u.K₀_ge (hq.trans u.q_sum),mul_le_mul_of_nonneg_right h₂ he]

theorem accumulated (m : ℕ) (hm : m ≤ u.n) :
    u.p m*u.B m ≤ Real.exp (∑ i ∈ range m, u.growth i) *
      (u.p 0*u.B 0 + ∑ i ∈ range m, u.increment i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := ih (Nat.le_of_succ_le hm)
    have h₂ : 1 ≤ Real.exp (∑ i ∈ range (m+1), u.growth i) :=
      Real.one_le_exp (sum_nonneg fun i hi => u.growth_nn i ((mem_range.mp hi).trans_le hm))
    have h₃ := mul_le_mul_of_nonneg_right h₂ (u.increment_nn m hm)
    rw [one_mul] at h₃
    refine (u.weighted_growth m hm).trans ?_
    rw [sum_range_succ u.increment,← add_assoc,mul_add]
    refine add_le_add ?_ h₃
    rw [sum_range_succ,add_comm _ (u.growth m),Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (Real.exp_nonneg _)

include u in
theorem Z_nn (hZ : Z = initial + extra + err) : 0 ≤ Z := by
  have h := u.total_increment 0 (Nat.zero_le _) hZ
  have h₀ := mul_nonneg (u.p_pos 0 (Nat.zero_le _)).le (u.B_nn 0 (Nat.zero_le _))
  have hk : 0 < u.K₀ := by linarith only [u.K₀_ge,u.K_ge]
  simp only [range_zero,sum_empty,add_zero] at h
  exact nonneg_of_mul_nonneg_right (h₀.trans h) hk

theorem weighted_bound (m : ℕ) (hm : m ≤ u.n) (hZ : Z = initial + extra + err) :
    u.p m*u.B m ≤ C*Z := by
  have hk : 0 ≤ u.K₀ := by linarith only [u.K₀_ge,u.K_ge]
  have hz := u.Z_nn hZ
  apply (u.accumulated m hm).trans
  refine (mul_le_mul_of_nonneg_left (u.total_increment m hm hZ) (Real.exp_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (u.total_growth m hm)) hk).trans u.scale) hz

include u in
theorem eq75 (hZ : Z = initial + extra + err) : pB ≤ C*Z :=
  u.last.symm.trans_le (u.weighted_bound u.n le_rfl hZ)

theorem reserve_nonneg (m : ℕ) (hm : m ≤ u.n) : 0 ≤ u.reserve m :=
  mul_nonneg (u.p_pos m hm).le (sub_nonneg.mpr (u.beta_bound m hm))

theorem reserve_le (m : ℕ) (hm : m ≤ u.n) (hZ : Z = initial + extra + err) :
    u.reserve m ≤ C*Z :=
  (mul_le_mul_of_nonneg_left (sub_le_self _ (u.β_nn m hm)) (u.p_pos m hm).le).trans
    (u.weighted_bound m hm hZ)

theorem local_reserve (i : ℕ) (hi : i < u.n) (hZ : Z = initial + extra + err) :
    2*u.p i*u.Cs i ≤ u.reserve (i+1) - u.reserve i + C*Z*stepInd u.restart i := by
  by_cases hr : i ∈ u.restart
  · rw [(u.reset i hi hr).2.2,mul_zero,show stepInd u.restart i = 1 from ite_eq_left hr,mul_one]
    linarith only [u.reserve_le i hi.le hZ,u.reserve_nonneg (i+1) hi]
  · rw [(u.weighted_step i hi hr).2,show stepInd u.restart i = 0 from ite_eq_right hr,
      mul_zero,add_zero]

/-- The sum telescopes within each run. Each of the two restarts discards
at most C Z in the weighted reserve p(B − β⁺). -/
theorem Cs_sum (m : ℕ) (hm : m ≤ u.n) (hZ : Z = initial + extra + err) :
    2 * ∑ i ∈ range m, u.p i * u.Cs i ≤ 3 * (C*Z) := by
  have hsum := sum_le_sum (s := range m) fun i hi =>
    u.local_reserve i ((mem_range.mp hi).trans_le hm) hZ
  simp only [mul_assoc (2:ℝ)] at hsum
  rw [sum_add_distrib,sum_range_sub,← mul_sum,← mul_sum] at hsum
  have hr : ∑ i ∈ range m, stepInd u.restart i ≤ 2 :=
    (ind_sum u.restart m).trans (by exact_mod_cast u.twice)
  have hb := u.reserve_le m hm hZ
  linarith only [hsum,hb,u.reserve_nonneg 0 (Nat.zero_le _),
    mul_le_mul_of_nonneg_left hr ((u.reserve_nonneg m hm).trans hb)]

def moved (i : ℕ) := u.a i*u.E i + u.Φ i + u.PiPenalty i + u.star i

theorem moved_sum (m : ℕ) (hm : m ≤ u.n) (hZ : Z = initial + extra + err) :
    2*u.c * ∑ i ∈ range m, u.p i * u.moved i ≤ 3*(C*Z) := by
  have h (i : ℕ) (hi : i ∈ range m) : u.c * (u.p i * u.moved i) ≤ u.p i * u.Cs i := by
    have hin := (mem_range.mp hi).trans_le hm
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (u.eq16 i hin).2 (u.p_pos i hin.le).le
  have h' := sum_le_sum h
  rw [← mul_sum] at h'
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 2)).trans (u.Cs_sum m hm hZ)

/-- Equation (75) for every input j, hence also the maximum. The displayed
constant is uniform in the prefix and in the number of completed steps. -/
theorem weighted_sum (m : ℕ) (hm : m ≤ u.n) (j : ℕ) (hj : j ≤ u.n)
    (hZ : Z = initial + extra + err) :
    2*u.c * (u.p j*u.B j + ∑ i ∈ range m, u.p i * (u.Cs i + u.moved i)) ≤
      (5*u.c+3)*(C*Z) := by
  simp only [mul_add (u.p _) (u.Cs _),sum_add_distrib]
  linarith only [u.moved_sum m hm hZ,
    mul_le_mul_of_nonneg_left (u.weighted_bound j hj hZ) u.c_pos.le,
    mul_le_mul_of_nonneg_left (u.Cs_sum m hm hZ) u.c_pos.le]

/-- At an unfinished last move, (9) and (23) give aE ≤ 2B and the
penalty bound, with no outgoing test required. -/
theorem unfinished_sum (m : ℕ) (hm : m ≤ u.n) (j : ℕ) (hj : j ≤ u.n)
    (hZ : Z = initial + extra + err)
    (he : u.a m * u.E m ≤ 2*u.B m)
    (hp : u.Φ m + u.PiPenalty m + u.star m ≤ u.B m) :
    2*u.c * (u.p j*u.B j + (∑ i ∈ range m, u.p i * (u.Cs i + u.moved i)) +
      u.p m*u.moved m) ≤ (11*u.c+3)*(C*Z) := by
  have h : u.moved m ≤ 3*u.B m := by unfold moved; linarith only [he,hp]
  have h' : u.p m*u.moved m ≤ 3*(C*Z) := by
    linarith only [mul_le_mul_of_nonneg_left h (u.p_pos m hm).le,u.weighted_bound m hm hZ]
  linarith only [u.weighted_sum m hm j hj hZ,mul_le_mul_of_nonneg_left h' u.c_pos.le]

end BudgetRun
end Slicing.Manuscript
end
end

@[expose] public section

/-! # The exceptional and deferred row sums in (76)

Use (34), (42) and (61) before summing. The last index can be an
unfinished preparation. Its incoming counts are included, but no bound
on an outgoing count is required there. Here s denotes T^ς. -/
noncomputable section
namespace Slicing.Manuscript.BudgetRun
open Finset

/-- The three cases of the marking bound from §3. In the second case
w = Wᵤ² / Λ². In the third case H denotes Hᵢ/L and q is the contribution
(Qᵢ/T + Hᵢ/L) / T^ς to (74), before multiplication by pᵢ. -/
def MarkCases (K T s a B E P V q e ed X d : ℝ) : Prop :=
  (∃ m, T^4 ≤ m ∧ 1/T ≤ a ∧ d = 0 ∧
    X ≤ ed + K*(V/m + B/T^4 + T*V/m)) ∨
  (∃ m w, T^4 ≤ m ∧ 1/T ≤ a ∧ w ≤ 1/T^4 ∧ d = 0 ∧
    X ≤ ed + K*(V/m + w*(E+T^3*B))) ∨
  (∃ M Q H, 1 ≤ M ∧ q = (Q/T + H)/s ∧
    d ≤ K/(T^3*s)*(T^2*(a*V+P+T*e+H) + T*Q) ∧
    X ≤ ed + K*(a*V/(M*T) + d))

private theorem early_terms {T a V B E m : ℝ} (ht : 1 ≤ T) (ha : 1/T ≤ a)
    (hv : E+B ≤ V) (hb : 0 ≤ B) (he : 0 ≤ E) (hm : T^4 ≤ m) :
    V/m ≤ a*V ∧ T*V/m ≤ a*V ∧ B/T^4 ≤ a*V ∧
    1/T^4*(E+T^3*B) ≤ a*V := by
  have ht' := zero_lt_one.trans_le ht
  have hm' := (pow_pos ht' 4).trans_le hm
  have tv : 0 ≤ V := (add_nonneg he hb).trans hv
  have hsq : T*T ≤ T^4 := by
    rw [← sq]
    exact pow_le_pow_right₀ ht (by decide)
  have hv' : T*V / m ≤ a*V := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha tv)
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hm' ht']
    linarith only [mul_le_mul_of_nonneg_right (hsq.trans hm) tv]
  have ht3 : 1 ≤ T^3 := one_le_pow₀ ht
  have hsmall : 1/T^4*(E+T^3*B) ≤ a*V := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha tv)
    rw [one_div, inv_mul_eq_div, one_div, inv_mul_eq_div,div_le_div_iff₀ (by positivity) ht']
    linarith only [mul_le_mul_of_nonneg_right hv (pow_nonneg ht'.le 4),
      mul_le_mul_of_nonneg_right ht3 (mul_nonneg ht'.le he)]
  refine ⟨(div_le_div_of_nonneg_right (le_mul_of_one_le_left tv ht) hm'.le).trans hv',
    hv',?_,hsmall⟩
  rw [show B / T^4 = 1/T^4*B by ring]
  exact (mul_le_mul_of_nonneg_left (by linarith only [he, le_mul_of_one_le_left hb ht3])
    (show 0 ≤ 1/T^4 by positivity)).trans hsmall

theorem MarkCases.reduce {K T s a B E P V q e ed X d : ℝ}
    (h : MarkCases K T s a B E P V q e ed X d) (hk : 0 ≤ K)
    (ht : 1 ≤ T) (hs : 1 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ B) (he : 0 ≤ E)
    (hp : 0 ≤ P) (hv : E+B ≤ V) (hq : 0 ≤ q) (he' : 0 ≤ e) (hδ : 0 ≤ d) :
    X ≤ ed + 3*K*(a*V+P+q) + 3*K*d ∧
    d ≤ 3*K*(a*V+P+q) + (K/s)*e := by
  have ht' := zero_lt_one.trans_le ht
  have hs' := zero_lt_one.trans_le hs
  have hv' : 0 ≤ V := (add_nonneg he hb).trans hv
  have av := mul_nonneg ha hv'
  have gd : 0 ≤ 3*K*(a*V+P+q) + (K/s)*e := by positivity
  rcases h with ⟨m,hm,hA,rfl,hX⟩|⟨m,w,hm,hA,hw,rfl,hX⟩|⟨M,Q,H,hM,hq',hd,hX⟩
  · obtain ⟨h₁,h₂,h₃,_⟩ := early_terms ht hA hv hb he hm
    refine ⟨hX.trans ?_,gd⟩
    have hs₁ : V/m+B/T^4+T*V/m ≤ 3*(a*V+P+q) := by linarith
    linarith only [mul_le_mul_of_nonneg_left hs₁ hk]
  · obtain ⟨h₁,_,_,h₄⟩ := early_terms ht hA hv hb he hm
    refine ⟨hX.trans ?_,gd⟩
    have h₂ := (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ E+T^3*B)).trans h₄
    have hs₁ : V/m+w*(E+T^3*B) ≤ 3*(a*V+P+q) := by linarith
    linarith only [mul_le_mul_of_nonneg_left hs₁ hk]
  · have hm' : 1 ≤ M*T := one_le_mul_of_one_le_of_one_le hM ht
    have h₁ : a*V/(M*T) ≤ a*V :=
      div_le_self av hm'
    have heq : K/(T^3*s)*(T^2*(a*V+P+T*e+H) + T*Q) =
        K/T*((a*V+P)/s + q) + K/s*e := by
      rw [hq']
      field_simp
      ring
    refine ⟨hX.trans ?_,hd.trans (heq.trans_le ?_)⟩
    · have h₂ : a*V/(M*T)+d ≤ 3*(a*V+P+q+d) := by linarith
      linarith only [mul_le_mul_of_nonneg_left h₂ hk]
    · have h₂ : (a*V+P)/s + q ≤ 3*(a*V+P+q) := by
        linarith only [div_le_self (add_nonneg av hp) hs,av,hp,hq]
      linarith only [mul_le_mul (div_le_self hk ht) h₂ (by positivity) hk]

variable {initial extra err C pB Z : ℝ} (u : BudgetRun initial extra err C pB)

/-- Sum over inputs, including the last input. -/
def wt (f : ℕ → ℝ) := ∑ i ∈ range (u.n+1), u.p i*f i

theorem wt_nonneg {f : ℕ → ℝ} (hf : ∀ i ≤ u.n, 0 ≤ f i) : 0 ≤ u.wt f :=
  sum_nonneg fun i hi => mul_nonneg (u.p_pos i (Nat.le_of_lt_succ (mem_range.mp hi))).le
    (hf i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem wt_mono {f g : ℕ → ℝ} (h : ∀ i ≤ u.n, f i ≤ g i) : u.wt f ≤ u.wt g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (u.p_pos i (Nat.le_of_lt_succ (mem_range.mp hi))).le

theorem wt_add (f g : ℕ → ℝ) :
    u.wt (fun i => f i + g i) = u.wt f + u.wt g := by
  simp only [wt,mul_add,sum_add_distrib]

theorem wt_scale (b : ℝ) (f : ℕ → ℝ) :
    u.wt (fun i => b * f i) = b * u.wt f := by
  rw [wt,wt,mul_sum]
  exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)

include u in
theorem initial_nn : 0 ≤ initial := by
  have h := (mul_nonneg (u.p_pos 0 (Nat.zero_le _)).le (u.B_nn 0 (Nat.zero_le _))).trans u.init
  exact nonneg_of_mul_nonneg_right h (by linarith only [u.K_ge,u.K₀_ge])

include u in
theorem extra_le (hZ : Z = initial + extra + err) : extra ≤ Z := by
  have he : 0 ≤ err := (sum_nonneg fun i hi =>
    mul_nonneg (u.p_pos i (mem_range.mp hi).le).le (u.e_nn i (mem_range.mp hi))).trans_eq u.e_sum
  linarith only [hZ,he,u.initial_nn]

/-- One use for each of the initial input and the two restarts. Every
ordinary successor has twice the previous price. -/
theorem wt_successor {f g : ℕ → ℝ} (hZ : Z = initial + extra + err)
    (hf : ∀ i ≤ u.n, f i ≤ u.B i) (hg : ∀ i ≤ u.n, 0 ≤ g i)
    (hout : ∀ i < u.n, i ∉ u.restart → f (i+1) ≤ g i) :
    u.wt f ≤ 3*(C*Z) + 2*u.wt g := by
  have hb (i) (hi : i ≤ u.n) : u.p i * f i ≤ C*Z :=
    (mul_le_mul_of_nonneg_left (hf i hi) (u.p_pos i hi).le).trans (u.weighted_bound i hi hZ)
  have hh (i) (hi : i ∈ range u.n) : u.p (i+1)*f (i+1) ≤
      C*Z*stepInd u.restart i + 2*(u.p i*g i) := by
    have hin := mem_range.mp hi
    have hp := u.p_pos i hin.le
    by_cases hr : i ∈ u.restart
    · rw [show stepInd u.restart i = 1 from ite_eq_left hr,mul_one]
      exact (hb _ hin).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (mul_nonneg hp.le (hg i hin.le))))
    rw [show stepInd u.restart i = 0 from ite_eq_right hr,mul_zero,zero_add,
      (u.step i hin hr).1,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hout i hin hr) hp.le)
      (by norm_num)
  have hsum := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hsum
  have hr : (∑ i ∈ range u.n, stepInd u.restart i) ≤ 2 := by
    unfold stepInd
    rw [sum_boole]
    exact_mod_cast (card_le_card (show {i ∈ range u.n | i ∈ u.restart} ⊆ u.restart from
      (fun _ hi => (mem_filter.mp hi).2))).trans u.twice
  have h₀ : 0 ≤ C*Z := (u.reserve_nonneg _ le_rfl).trans (u.reserve_le _ le_rfl hZ)
  have he : u.wt f = (∑ i ∈ range u.n, u.p (i+1)*f (i+1)) + u.p 0*f 0 :=
    sum_range_succ' (fun i => u.p i*f i) u.n
  have hgn : (∑ i ∈ range u.n, u.p i*g i) ≤ u.wt g := by
    rw [wt,sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (u.p_pos _ le_rfl).le (hg _ le_rfl))
  linarith only [he,hgn,hb 0 (Nat.zero_le _),hsum,mul_le_mul_of_nonneg_left hr h₀]

/-- Bounds for the incoming exceptions, the marks X and the signing
failures d. The estimates at n can use the unfinished move bounds. -/
structure MarkData where
  K : ℝ
  T : ℝ
  s : ℝ
  ε : ℝ
  V : ℕ → ℝ
  exceptional : ℕ → ℝ
  deferred : ℕ → ℝ
  X : ℕ → ℝ
  fail : ℕ → ℝ
  K_nn : 0 ≤ K
  T_ge : 1 ≤ T
  s_ge : 1 ≤ s
  small : 14*(3*K+3)*K ≤ s
  eps : ε ≤ 1/8
  X_nn : ∀ i ≤ u.n, 0 ≤ X i
  fail_nn : ∀ i ≤ u.n, 0 ≤ fail i
  exceptional_nn : ∀ i ≤ u.n, 0 ≤ exceptional i
  subset : ∀ i ≤ u.n, deferred i ≤ exceptional i
  eq5 : ∀ i ≤ u.n, exceptional i ≤ u.β i
  E_nn : ∀ i ≤ u.n, 0 ≤ u.E i
  phi_nn : ∀ i ≤ u.n, 0 ≤ u.Φ i
  pi_nn : ∀ i ≤ u.n, 0 ≤ u.PiPenalty i
  star_nn : ∀ i ≤ u.n, 0 ≤ u.star i
  V_def : ∀ i ≤ u.n, u.a i*V i = u.a i*(u.E i+u.B i) + u.star i
  V_ge : ∀ i ≤ u.n, u.E i+u.B i ≤ V i
  last_a : 0 ≤ u.a u.n ∧ u.a u.n ≤ 1
  last_move : u.moved u.n ≤ 3*u.B u.n
  last_q : 0 ≤ u.q u.n
  prefix_q : u.wt u.q ≤ extra
  local_bounds : ∀ i ≤ u.n, MarkCases K T s (u.a i) (u.B i) (u.E i)
    (u.PiPenalty i) (V i) (u.q i) (exceptional i) (deferred i) (X i) (fail i)
  eq61 : ∀ i < u.n, i ∉ u.restart →
    deferred (i+1) ≤ ε*X i + fail i ∧ exceptional (i+1) ≤ 2*X i + fail i

namespace MarkData
variable {u} (z : MarkData u)

include z in
theorem a_nonneg (i : ℕ) (hi : i ≤ u.n) : 0 ≤ u.a i := by
  rcases hi.eq_or_lt with rfl|hi
  · exact z.last_a.1
  · exact u.a_nn i hi

include z in
theorem q_nonneg (i : ℕ) (hi : i ≤ u.n) : 0 ≤ u.q i := by
  rcases hi.eq_or_lt with rfl|hi
  · exact z.last_q
  · exact u.q_nn i hi

def base (i : ℕ) := u.a i*z.V i + u.PiPenalty i + u.q i

theorem base_sum (hZ : Z = initial + extra + err) :
    u.wt z.base ≤ ((u.A + 4 + 3/(2*u.c))*C + 1)*Z := by
  have hcz := (u.reserve_nonneg _ le_rfl).trans (u.reserve_le _ le_rfl hZ)
  have hA : u.wt (fun i => u.a i*u.B i) ≤ (u.A+1)*(C*Z) := by
    have h₁ (i : ℕ) (hi : i ∈ range (u.n+1)) : u.p i*(u.a i*u.B i) ≤ u.a i*(C*Z) := by
      have hii := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (u.weighted_bound i hii hZ) (z.a_nonneg i hii)
    have hh := sum_le_sum h₁
    rw [← sum_mul,sum_range_succ u.a] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (add_le_add u.a_sum z.last_a.2) hcz)
  have hB : u.wt u.moved ≤ (3/(2*u.c) + 3)*(C*Z) := by
    have hc := u.c_pos
    have h₁ : (∑ i ∈ range u.n, u.p i*u.moved i) ≤ 3/(2*u.c)*(C*Z) := by
      rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
      exact u.moved_sum _ le_rfl hZ
    have h₂ := mul_le_mul_of_nonneg_left z.last_move (u.p_pos _ le_rfl).le
    rw [wt,sum_range_succ]
    linarith only [h₁,h₂,u.weighted_bound _ le_rfl hZ]
  have hh : u.wt z.base ≤
      u.wt (fun i => u.a i*u.B i) + u.wt u.moved + u.wt u.q := by
    rw [← wt_add,← wt_add]
    apply wt_mono
    intro i hi
    unfold base moved
    linarith only [z.V_def i hi,z.phi_nn i hi]
  linarith only [hh,hA,hB,z.prefix_q,u.extra_le hZ]

theorem reduction (i : ℕ) (hi : i ≤ u.n) :
    z.X i ≤ z.deferred i + 3*z.K*z.base i + 3*z.K*z.fail i ∧
    z.fail i ≤ 3*z.K*z.base i + (z.K/z.s)*z.exceptional i :=
  (z.local_bounds i hi).reduce z.K_nn z.T_ge z.s_ge (z.a_nonneg i hi) (u.B_nn i hi)
    (z.E_nn i hi) (z.pi_nn i hi) (z.V_ge i hi) (z.q_nonneg i hi)
    (z.exceptional_nn i hi) (z.fail_nn i hi)

theorem marked_sum :
    u.wt z.X ≤ u.wt z.deferred + 3*z.K*u.wt z.base + 3*z.K*u.wt z.fail := by
  rw [← wt_scale,← wt_scale,← wt_add,← wt_add]
  exact wt_mono u (fun i hi => (z.reduction i hi).1)

theorem failure_sum :
    u.wt z.fail ≤ 3*z.K*u.wt z.base + (z.K/z.s)*u.wt z.exceptional := by
  rw [← wt_scale,← wt_scale,← wt_add]
  exact wt_mono u (fun i hi => (z.reduction i hi).2)

theorem exception_sum (hZ : Z = initial + extra + err) :
    u.wt z.exceptional ≤ 3*(C*Z) + 2*(2*u.wt z.X + u.wt z.fail) := by
  rw [← wt_scale,← wt_add]
  exact u.wt_successor hZ (fun i hi => (z.eq5 i hi).trans (u.beta_bound i hi))
    (fun i hi => add_nonneg (mul_nonneg (by norm_num) (z.X_nn i hi)) (z.fail_nn i hi))
    (fun i hi hr => (z.eq61 i hi hr).2)

theorem deferred_sum (hZ : Z = initial + extra + err) :
    u.wt z.deferred ≤ 3*(C*Z) + 2*(1/8*u.wt z.X + u.wt z.fail) := by
  rw [← wt_scale,← wt_add]
  refine u.wt_successor hZ (fun i hi =>
    ((z.subset i hi).trans (z.eq5 i hi)).trans (u.beta_bound i hi))
    (fun i hi => add_nonneg (mul_nonneg (by norm_num) (z.X_nn i hi)) (z.fail_nn i hi)) ?_
  exact fun i hi hr => (z.eq61 i hi hr).1.trans
    (add_le_add (mul_le_mul_of_nonneg_right z.eps (z.X_nn i hi.le)) le_rfl)

/-- Eliminate both feedback terms. The coefficient 1/8 goes into the
deferred count and the scale s makes the coefficient of e small. -/
private theorem absorb {X D E F G A K δ : ℝ}
    (hx : X ≤ F + A + K*D) (hd : D ≤ A + δ*E)
    (he : E ≤ 3*G + 2*(2*X+D)) (hf : F ≤ 3*G + 2*(1/8*X+D))
    (hx₀ : 0 ≤ X) (hd₀ : 0 ≤ D) (he₀ : 0 ≤ E)
    (ha : 0 ≤ A) (hk : 0 ≤ K) (hs : 14*(K+3)*δ ≤ 1) :
    X+D+E ≤ 46*G + 14*(K+4)*A := by
  have hh : X+D+E ≤ 23*G + 7*A + 7*(K+3)*D := by
    linarith only [hx,he,hf,ha,mul_nonneg hk hd₀,hd₀]
  linarith only [hh,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ K+3),
    mul_le_mul_of_nonneg_right hs he₀,hx₀,hd₀]

def constant := 46*C + 14*(3*z.K+4)*(3*z.K)*((u.A+4+3/(2*u.c))*C+1)

/-- Last bound of (76), including the incoming counts at an unfinished
last preparation. The constant depends only on the absolute constants
of (16), (34), (42), (61), (75) and the sum of the aᵢ. -/
theorem eq76 (hZ : Z = initial + extra + err) :
    (∑ i ∈ range (u.n+1), u.p i * (z.X i + z.fail i + z.exceptional i)) ≤ z.constant * Z := by
  have hk := z.K_nn
  have hb : 0 ≤ u.wt z.base := by
    apply wt_nonneg
    intro i hi
    have hv := (add_nonneg (z.E_nn i hi) (u.B_nn i hi)).trans (z.V_ge i hi)
    exact add_nonneg (add_nonneg (mul_nonneg (z.a_nonneg i hi) hv) (z.pi_nn i hi))
      (z.q_nonneg i hi)
  have hs : 14*(3*z.K+3)*(z.K/z.s) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (zero_lt_one.trans_le z.s_ge)]
    exact z.small
  have h := absorb z.marked_sum z.failure_sum (z.exception_sum hZ) (z.deferred_sum hZ)
    (u.wt_nonneg z.X_nn) (u.wt_nonneg z.fail_nn) (u.wt_nonneg z.exceptional_nn)
    (by positivity) (by positivity) hs
  change u.wt (fun i => z.X i + z.fail i + z.exceptional i) ≤ _
  rw [wt_add,wt_add]
  apply h.trans
  unfold constant
  linarith only [mul_le_mul_of_nonneg_left (z.base_sum hZ)
    (by positivity : 0 ≤ 14*(3*z.K+4)*(3*z.K))]

end MarkData
end Slicing.Manuscript.BudgetRun
end
end

@[expose] public section

/-! # The first marking bound (34) -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove
variable {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

def Constants.markFactor (c : Constants) := 673000000 + 104/c.cR

namespace FirstInput
variable (f : FirstInput a b c)

def mStar (_f : FirstInput a b c) := c.M*T n^4
def E := lam n k*sqLen f.w.D
def V := f.o.budget + f.E
def Zsq (j : Fin k) :=
  (response f.o.data.test f.w.D j)^2 / regular f.o.data.test f.w.D j
def steep := univ.filter fun j => f.mStar^2 ≤ f.Zsq j

theorem m_ge : 1 ≤ f.mStar :=
  one_le_mul_of_one_le_of_one_le c.M_ge (one_le_pow₀ f.o.large.T_ge)

theorem V_pos : 0 < f.V := add_pos_of_pos_of_nonneg f.o.budget_pos
  (mul_nonneg f.o.large.price_pos.le (sqLen_nonneg _))

theorem tail {m : ℝ} (hm : 1 ≤ m) :
    (∑ j, Real.log (1 + f.Zsq j/m^2)) ≤ (52/c.cR)*f.V/m := by
  have hp := f.o.large.price_pos
  have hu := Real.sqrt_pos.mpr c.cR_pos
  have hu' : Real.sqrt c.cR ≤ 1/8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,c.cR_le.trans (by norm_num)⟩
  have hc : (Real.sqrt c.cR*f.o.data.test.rad)^2 ≤ f.o.data.test.cap := by
    rw [mul_pow,Real.sq_sqrt c.cR_pos.le]
    exact mul_le_of_le_one_right c.cR_pos.le (by norm_num [Opening.data])
  have h := radial_tail f.w (by norm_num [Opening.data]) (show 0 ≤ lam n k / 100 by positivity)
    (show lam n k/100 ≤ lam n k by linarith) f.o.budget_pos.le f.delta f.norm hu hu' hc hm
  rw [Real.sq_sqrt c.cR_pos.le] at h
  exact h

theorem steep_count :
    (f.steep.card:ℝ) ≤ (104/c.cR)*(f.V/f.mStar) := by
  let val (j) := Real.log (1 + f.Zsq j/f.mStar^2)
  have hlo (j) (hj : j ∈ f.steep) : 1/2 ≤ val j := by
    have h := (one_le_div (sq_pos_of_pos (zero_lt_one.trans_le f.m_ge))).mpr
      (show f.mStar^2 ≤ f.Zsq j from (mem_filter.mp hj).2)
    have h' := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    exact le_trans (by linarith : (1:ℝ)/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) (by linarith))
  have hu : (∑ j ∈ f.steep, val j) ≤ ∑ j, val j := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    exact Real.log_nonneg (le_add_of_nonneg_right (div_nonneg
      (div_nonneg (sq_nonneg _) (reg_pos _ _ _).le) (sq_nonneg _)))
  have h := (sum_le_sum hlo).trans (hu.trans (f.tail f.m_ge))
  rw [sum_const,nsmul_eq_mul] at h
  calc
    _ ≤ 2*((52/c.cR)*f.V/f.mStar) := by linarith only [h]
    _ = _ := by ring

open scoped Classical

def marks (I : Finset (Fin k)) := f.o.deferred ∪ I ∪ f.vulnerable ∪
    ((f.o.prepared.H \ f.o.deferred).filter f.tiny) ∪ f.steep

theorem marks_count {I : Finset (Fin k)}
    (hi : (I.card:ℝ) ≤ 671088640*f.o.budget/f.mStar)
    (hc : 1/(T n)^4 ≤ c.cR) (hu : 82944*(c.cu / Real.sqrt c.J)^2 ≤ T n) :
    ((f.marks I).card:ℝ) ≤ f.o.deferred.card + c.markFactor*(f.V/f.mStar +
      f.o.budget/T n^4 + T n*f.V/f.mStar) := by
  have ht := f.o.large.tp
  have hm := zero_lt_one.trans_le f.m_ge
  have hb := f.o.budget_pos
  have hv := f.V_pos
  have hC := c.cR_pos
  have hcard (X Y : Finset (Fin k)) : ((X ∪ Y).card:ℝ) ≤ (X.card:ℝ) + Y.card :=
    by exact_mod_cast card_union_le X Y
  have h₁ := f.few_unprotected hc hu
  have h₂ : (((f.o.prepared.H \ f.o.deferred).filter f.tiny).card:ℝ) ≤
      1000000*f.o.budget / (T n)^4 := f.few_protected f.o.large.eps_small hc
  have h₃ := f.steep_count
  have h₄ : f.o.budget / f.mStar ≤ f.V / f.mStar :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg f.o.large.price_pos.le (sqLen_nonneg _))) hm.le
  rw [mul_div_assoc] at h₁ h₂ hi
  unfold marks
  refine (hcard _ _).trans ((add_le_add ((hcard _ _).trans
    (add_le_add ((hcard _ _).trans (add_le_add ((hcard _ _).trans
    (add_le_add le_rfl hi)) h₁)) h₂)) h₃).trans ?_)
  unfold Constants.markFactor
  linarith only [h₄, show 0 ≤ f.V/f.mStar by positivity,
    show 0 ≤ f.o.budget/T n^4 by positivity,
    show 0 ≤ 104/c.cR * (f.o.budget/T n^4) by positivity,
    show 0 ≤ (673000000+104/c.cR)*(T n*f.V/f.mStar) by positivity]

end FirstInput
end Slicing.Manuscript
end
end

@[expose] public section

/-! # The first list of targets, before choosing any signs -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove
variable {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {f : FirstInput a b c}

namespace FirstLevels
variable (g : FirstLevels f)

def X := f.marks (g.I f.mStar)

theorem end_sub : g.I f.mStar ⊆ g.X := by
  intro j hj
  simp only [X,FirstInput.marks,mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr hj)))

theorem unmarked {j} (hj : j ∉ g.X) :
    j ∉ f.o.deferred ∧ f.Zsq j < f.mStar^2 ∧
      1/(lam n k*T n^14) ≤ (eval f.o.data.test f.w.D j)^2 := by
  classical
  simp only [X,FirstInput.marks,FirstInput.steep,FirstInput.vulnerable,
    mem_union,mem_filter,mem_sdiff,mem_univ,true_and,not_or,not_le] at hj
  obtain ⟨⟨⟨⟨hd,_⟩,hv⟩,hh⟩,hz⟩ := hj
  refine ⟨hd,hz,le_of_not_gt (fun h => ?_)⟩
  have ht : f.tiny j := by simpa only [FirstInput.tiny,sq_abs] using h
  by_cases hp : j ∈ f.o.prepared.H
  · exact hh ⟨⟨hp,hd⟩,ht⟩
  · exact hv ⟨hp,ht⟩

theorem eps {j} (hj : j ∉ g.X) :
    f.o.data.test.eps^2 ≤ (eval f.o.data.test f.w.D j)^2 :=
  f.o.large.eps_small.trans (g.unmarked hj).2.2

theorem separated {j} (hj : j ∉ g.X) :
    1/(n:ℝ)^3 ≤ |eval f.o.data.test f.w.D j| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs,div_pow,one_pow]
  exact f.o.large.threshold.trans (g.unmarked hj).2.2

theorem eq34 (hc : 1/(T n)^4 ≤ c.cR) (hu : 82944*(c.cu / Real.sqrt c.J)^2 ≤ T n) :
    BudgetRun.MarkCases c.markFactor (T n) (slack n k) (1/100) f.o.budget
      f.E 0 f.V 0 k f.o.deferred.card g.X.card 0 := by
  refine Or.inl ⟨f.mStar,le_mul_of_one_le_left (by positivity) c.M_ge, ?_,rfl,
    f.marks_count (g.count _ (endpoint_mem _)) hc hu⟩
  exact one_div_le_one_div_of_le (by norm_num) f.o.large.ht

theorem actual_frame {h : ℝ} (hh : h ∈ dyadicLevels f.mStar)
    (z : Fin n → ℝ) (hz : ∀ i ∈ f.w.large ∪ f.J₁, z i = 0) :
    (∑ j ∈ g.group g.X h, (response f.o.data.test z j / eval f.o.data.test f.w.D j)^2)
      ≤ 72*phaseOneFactor 1 false h*h*lam n k*sqLen z := by
  have hsm := g.bound h hh z hz
  have hl := sum_le_sum_of_subset_of_nonneg
    (f := fun j => (response f.o.data.test z j)^2 / regular f.o.data.test f.w.D j) (show g.group g.X h ⊆ univ \ g.I h from
    fun _ hj => (mem_inter.mp (g.sub hj)).2)
    (fun j _ _ => div_nonneg (sq_nonneg _) (reg_pos _ _ _).le)
  have h' := mul_le_mul_of_nonneg_left (hl.trans hsm) (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_sum] at h'
  refine le_trans (sum_le_sum ?_) (h'.trans_eq ?_)
  · intro j hj
    have he := g.eps (g.mem_group.mp hj).1
    have hp := (sq_pos_of_pos f.o.data.test.eps_pos).trans_le he
    rw [div_pow,← mul_div_assoc,div_le_div_iff₀ hp (reg_pos _ _ _),regular]
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (response f.o.data.test z j))]
  · rw [show f.o.data.test.p = lam n k from rfl]
    ring

end FirstLevels
end Slicing.Manuscript
end
end

@[expose] public section

/-! # Mark preparation on a restricted face

Enumerate the free coordinates before running the deletion procedure.
Transport every halving block back along the enumeration. Coordinates
outside the face have coefficient zero and contribute to neither test. -/
noncomputable section
namespace Slicing.Manuscript.Marks
open Finset
variable {n m k : ℕ} {l₀ t : ℕ} {p Wu W₀ κ : ℝ}

private theorem transport_blocks {a : Fin n → ℝ} {J : Finset (Fin m)} {b : ℝ}
    (e : Fin m ↪ Fin n) (h : Blocks (fun i => a (e i)) J l₀ κ b) :
    Blocks a (J.map e) l₀ κ b := by
  obtain ⟨S,s,hsub,hdis,hpos,hb,hdec,hlo,hhi⟩ := h
  refine ⟨fun i => (S i).map e,s,fun i hi => map_subset_map.mpr (hsub i hi),
    fun i hi j hj hne => (disjoint_map e).mpr (hdis i hi j hj hne),
    hpos,hb,hdec,?_,?_⟩
  · intro i hi
    rw [sum_map]
    exact hlo i hi
  · intro i hi
    rw [sum_map]
    exact hhi i hi

theorem prepare_face (a : Fin k → Fin n → ℝ) (F P : Finset (Fin n))
    {l₀ t : ℕ} {p Wu W₀ κ : ℝ}
    (ha : ∀ j i, i ∈ F → a j i ≠ 0) (hz : ∀ j i, i ∉ F → a j i = 0)
    (hP : P ⊆ F)
    (hl : 0 < l₀) (hp : 0 < p) (hu : 0 < Wu) (h₀ : 0 < W₀) (hκ : 0 < κ) :
    ∃ u : Prepared a P l₀ t p Wu W₀ κ, u.J ⊆ F := by
  let e : Fin F.card ↪ Fin n := (F.orderEmbOfFin rfl).toEmbedding
  have he (i : Fin F.card) : e i ∈ F := F.orderEmbOfFin_mem rfl i
  have heq : univ.map e = F := by
    apply eq_of_subset_of_card_le _ (by simp)
    intro i hi
    obtain ⟨r,_,rfl⟩ := mem_map.mp hi
    exact he r
  let Q := univ.filter ((fun i => i ∈ P) ∘ e)
  have hQ : Q.map e = P := by
    unfold Q
    rw [← filter_map,heq,filter_mem_eq_of_subset hP]
  let c (j : Fin k) (i : Fin F.card) := a j (e i)
  obtain ⟨u⟩ := prepare (t:=t) c Q (fun j i => ha j _ (he i)) hl hp hu h₀ hκ
  have hm (j) : (∑ i ∈ univ \ u.J.map e, (a j i)^2) =
      ∑ i ∈ univ \ u.J, (c j i)^2 := by
    calc
      _ = ∑ i ∈ F \ u.J.map e, (a j i)^2 := by
        symm
        apply sum_subset (sdiff_subset_sdiff_left _ (subset_univ F))
        intro i hi hi'
        have ho : i ∉ F := fun h => hi' (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hi).2⟩)
        simp [hz j i ho]
      _ = _ := by
        conv_lhs => arg 1; lhs; rw [← heq]
        rw [← Finset.map_sdiff,sum_map]
  refine ⟨{
    J := u.J.map e
    H := u.H
    b := u.b
    prescribed := hQ ▸ map_subset_map.mpr u.prescribed
    count := ?_
    positive := u.positive
    blocks := fun j hj => transport_blocks e (u.blocks j hj)
    small := fun j hj => (hm j).trans_le (u.small j hj)
    moving := ?_
    stopped := ?_ },?_⟩
  · have hcard : Q.card = P.card := (card_map e).symm.trans (congrArg card hQ)
    rw [card_map,← hcard]
    exact u.count
  · intro i hi
    by_cases hiF : i ∈ F
    · rw [← heq] at hiF
      obtain ⟨r,_,rfl⟩ := mem_map.mp hiF
      have hr : r ∉ u.J := fun h => hi (mem_map.mpr ⟨r,h,rfl⟩)
      simp only [hm]
      exact u.moving r hr
    · simpa [fun j => hz j i hiF] using sq_nonneg Wu
  · intro i hi
    by_cases hiF : i ∈ F
    · rw [← heq] at hiF
      obtain ⟨r,_,rfl⟩ := mem_map.mp hiF
      have hr : r ∉ u.J := fun h => hi (mem_map.mpr ⟨r,h,rfl⟩)
      exact u.stopped r hr
    · simpa [fun j => hz j i hiF] using sq_nonneg W₀
  · exact (map_subset_map.mpr (subset_univ u.J)).trans_eq heq

end Slicing.Manuscript.Marks
end
end

@[expose] public section

/-! # The first ordinary column deletion
The exceptional columns at the first preparation are selected by the
column norms in actual score units. The trace estimate is taken on the
complement of the two prescribed deletion sets before any signing. -/

noncomputable section
namespace Slicing.Manuscript.FirstLevels
open Finset RealMove Assign
variable {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
  {f : FirstInput a b c} (g : FirstLevels f) {X : Finset (Fin k)} {h W : ℝ}

theorem sum_rows {α : Type*} [AddCommMonoid α] (hX : g.I (c.M*T n^4) ⊆ X)
    (w : Fin k → α) :
    ∑ j ∈ univ \ X, w j =
      ∑ h ∈ dyadicLevels (c.M*T n^4), ∑ j ∈ g.group X h, w j := by
  rw [← g.cover hX,sum_biUnion (fun _ _ _ _ hne => g.disjoint hne)]

theorem mass_rows (hX : g.I (c.M*T n^4) ⊆ X) {w : Fin k → ℝ}
    (hw : ∀ h ∈ dyadicLevels (c.M*T n^4), ∀ j ∈ g.group X h,
      w j = 2*lam n k*T n^(1/4:ℝ)*h*eighth h) :
    ∑ j ∈ univ \ X, w j = g.mass X := by
  rw [g.sum_rows hX,mass]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_congr rfl (hw h hh),sum_const,nsmul_eq_mul,mul_comm]

theorem sum_rows_le (hX : g.I (c.M*T n^4) ⊆ X) {w : Fin k → ℝ} {r : ℝ}
    (hw : ∀ h ∈ dyadicLevels (c.M*T n^4), ∀ j ∈ g.group X h,
      w j ≤ r*(2*lam n k*T n^(1/4:ℝ)*h*eighth h)) :
    ∑ j ∈ univ \ X, w j ≤ r*g.mass X := by
  rw [g.sum_rows hX,mass,mul_sum]
  refine sum_le_sum fun h hh => (sum_le_sum (hw h hh)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_comm,mul_assoc]

theorem group_bound (hh : h ∈ dyadicLevels (c.M*T n^4))
    (he : ∀ j ∉ X, f.o.data.test.eps^2 ≤ (eval f.o.data.test f.w.D j)^2)
    (z : Fin n → ℝ) (hz : ∀ i ∈ f.w.large ∪ f.J₁, z i = 0) :
    ∑ j ∈ g.group X h, (response f.o.data.test z j)^2 / (eval f.o.data.test f.w.D j)^2 ≤
      36 * (2*lam n k*T n^(1/4:ℝ)*h*eighth h) * sqLen z := by
  have hs : g.group X h ⊆ univ \ g.I h := fun _ hj => (mem_inter.mp (g.sub hj)).2
  have hcomp (j) (hj : j ∈ g.group X h) :
      (response f.o.data.test z j)^2 / (eval f.o.data.test f.w.D j)^2 ≤
        2 * ((response f.o.data.test z j)^2 / regular f.o.data.test f.w.D j) := by
    have hg := he j (g.mem_group.mp hj).1
    have hp := (sq_pos_of_pos f.o.data.test.eps_pos).trans_le hg
    rw [← mul_div_assoc,div_le_div_iff₀ hp (reg_pos _ _ _),regular]
    linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg (response f.o.data.test z j))]
  apply (sum_le_sum hcomp).trans
  rw [← mul_sum]
  have hne := sum_le_sum_of_subset_of_nonneg (f := fun j =>
    (response f.o.data.test z j)^2 / regular f.o.data.test f.w.D j) hs (fun _ _ _ =>
      div_nonneg (sq_nonneg _) (reg_pos _ _ _).le)
  apply (mul_le_mul_of_nonneg_left (hne.trans (g.bound h hh z hz)) (by norm_num : (0:ℝ) ≤ 2)).trans
  have hm := one_le_mul_of_one_le_of_one_le c.M_ge (one_le_pow₀ f.o.large.T_ge (n:=4))
  have hp := zero_lt_one.trans_le (dyadic_bounds hm hh).1
  have ht := f.o.large.price_pos
  have hl := Real.one_le_rpow f.o.large.T_ge (show (0:ℝ) ≤ 1/4 by norm_num)
  have hn := sqLen_nonneg z
  have hu : phaseOneFactor 1 false h = eighth h := by simp [phaseOneFactor,eighth]
  rw [hu,show f.o.data.test.p = lam n k by rfl]
  have hd : 0 ≤ eighth h := Real.rpow_nonneg hp.le _
  linarith only [mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ lam n k*h*eighth h*sqLen z)]

/-- Test the group bound on the normal of the selected row, with
the prescribed coordinates set to zero. -/
theorem row_bound (hh : h ∈ dyadicLevels (c.M*T n^4))
    (he : ∀ j ∉ X, f.o.data.test.eps^2 ≤ (eval f.o.data.test f.w.D j)^2)
    (j) (hj : j ∈ g.group X h) :
    ∑ i ∈ univ \ (f.w.large ∪ f.J₁),
      (f.o.data.test.normal j i / eval f.o.data.test f.w.D j)^2 ≤
      36 * (2*lam n k*T n^(1/4:ℝ)*h*eighth h) := by
  let z (i : Fin n) := if i ∈ f.w.large ∪ f.J₁ then (0:ℝ) else f.o.data.test.normal j i
  have hz (i) (hi : i ∈ f.w.large ∪ f.J₁) : z i = 0 := ite_eq_left hi
  have hr : response f.o.data.test z j = sqLen z := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ f.w.large ∪ f.J₁ <;> simp only [z,hi,ite_true,ite_false,sq,mul_zero]
  have hsq : (∑ i ∈ univ \ (f.w.large ∪ f.J₁), (f.o.data.test.normal j i)^2) = sqLen z := by
    rw [sdiff_eq_filter,sum_filter,sqLen]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ f.w.large ∪ f.J₁ <;> simp only [z,hi,ite_true,ite_false,not_true_eq_false,not_false_eq_true,sq,mul_zero]
  simp_rw [div_pow]
  rw [← sum_div,hsq]
  have hs := (single_le_sum (f := fun j =>
    (response f.o.data.test z j)^2 / (eval f.o.data.test f.w.D j)^2)
    (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) hj).trans (g.group_bound hh he z hz)
  rw [hr] at hs
  rcases (sqLen_nonneg z).eq_or_lt with hz₀|hz₀
  · rw [← hz₀,zero_div]
    have hm := one_le_mul_of_one_le_of_one_le c.M_ge (one_le_pow₀ f.o.large.T_ge (n:=4))
    have hp := zero_lt_one.trans_le (dyadic_bounds hm hh).1
    have ht := f.o.large.price_pos
    have hn := f.o.large.tp
    unfold eighth
    positivity
  · apply le_of_mul_le_mul_right _ hz₀
    rw [div_mul_eq_mul_div,← sq]
    exact hs

/-- Squared length of an ordinary column, in actual score units. -/
def column (_g : FirstLevels f) (X : Finset (Fin k)) (i : Fin n) :=
  ∑ j ∈ univ \ X, (f.o.data.test.normal j i / eval f.o.data.test f.w.D j)^2

theorem trace (hX : g.I (c.M*T n^4) ⊆ X)
    (he : ∀ j ∉ X, f.o.data.test.eps^2 ≤ (eval f.o.data.test f.w.D j)^2) :
    ∑ i ∈ univ \ (f.w.large ∪ f.J₁), g.column X i ≤ 36*g.mass X := by
  unfold column
  rw [sum_comm]
  exact g.sum_rows_le hX (fun _ hh => g.row_bound hh he)

def bad (X : Finset (Fin k)) (W : ℝ) : Finset (Fin n) :=
  (univ \ (f.w.large ∪ f.J₁)).filter fun i => W^2 < g.column X i

theorem bad_disjoint : Disjoint (f.w.large ∪ f.J₁) (g.bad X W) := by
  rw [disjoint_left]
  exact fun _ hi hj => (mem_sdiff.mp (mem_filter.mp hj).1).2 hi

theorem remaining {i : Fin n} (hi : i ∉ (f.w.large ∪ f.J₁) ∪ g.bad X W) :
    ∑ j ∈ univ \ X, (f.o.data.test.normal j i / eval f.o.data.test f.w.D j)^2 ≤ W^2 := by
  by_contra! ha
  have hn : i ∉ f.w.large ∪ f.J₁ := fun h => hi (mem_union_left _ h)
  exact hi (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,ha⟩))

theorem bad_trace (hX : g.I (c.M*T n^4) ⊆ X)
    (he : ∀ j ∉ X, f.o.data.test.eps^2 ≤ (eval f.o.data.test f.w.D j)^2) :
    ((g.bad X W).card:ℝ)*W^2 ≤ 36*g.mass X := by
  have h (i) (hi : i ∈ g.bad X W) : W^2 ≤ g.column X i := (mem_filter.mp hi).2.le
  have hsum := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at hsum
  have hsub : g.bad X W ⊆ univ \ (f.w.large ∪ f.J₁) := filter_subset _ _
  exact (hsum.trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))).trans (g.trace hX he)

theorem bad_count (hX : g.I (c.M*T n^4) ⊆ X)
    (he : ∀ j ∉ X, f.o.data.test.eps^2 ≤ (eval f.o.data.test f.w.D j)^2) :
    ((g.bad X W).card:ℝ)*W^2 ≤ 100*g.mass X := by
  linarith only [g.bad_trace (W:=W) hX he,
    show 0 ≤ ((g.bad X W).card:ℝ)*W^2 by positivity]

theorem card_bad (hX : g.I (c.M*T n^4) ⊆ X)
    (he : ∀ j ∉ X, f.o.data.test.eps^2 ≤ (eval f.o.data.test f.w.D j)^2) (hW : 0 < W) :
    ((g.bad X W).card:ℝ) ≤ 100*g.mass X/W^2 :=
  (le_div_iff₀ (sq_pos_of_pos hW)).mpr (g.bad_count hX he)

end Slicing.Manuscript.FirstLevels
end
end

@[expose] public section

/-! # Preparing all the rows of the first restriction -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {f : FirstInput a b c}

def Constants.W₁ (c : Constants) (n k : ℕ) :=
  c.cw*c.ce*lam n k*Real.sqrt (T n^3)

def Constants.pinFactor (c : Constants) :=
  1036800 + 167772160*17/c.cR + 100*(550*(2*671088640))*c.M/(c.cw*c.ce)^2

def Constants.firstTotal (c : Constants) := 3*c.initialFactor + c.pinFactor*c.C₀

namespace FirstLevels
variable (g : FirstLevels f)

def markRow (j : Fin g.X.card) := f.o.data.test.normal (g.X.orderEmbOfFin rfl j)
def F (_g : FirstLevels f) := univ \ f.o.prepared.J

abbrev Prepared (P : Finset (Fin n)) (l : ℕ) :=
  Marks.Prepared g.markRow P l (extraLength n) (2*lam n k)
    (c.Wu n k) (c.W₀ n) (c.κ n k)

theorem prepare_marks (ha : ∀ j i, a j i ≠ 0) {P : Finset (Fin n)} (hP : P ⊆ g.F)
    (hl : 0 < l) : ∃ u : g.Prepared P l, u.J ⊆ g.F := by
  have h := f.o.large
  have hW : 0 < c.W₀ n := div_pos (mul_pos c.cw_pos c.ce_pos) (mul_pos h.lp h.tp)
  have hU : 0 < c.Wu n k :=
    mul_pos (mul_pos (div_pos c.cu_pos (Real.sqrt_pos.mpr (zero_lt_one.trans_le c.J_ge)))
      h.price_pos) (Real.sqrt_pos.mpr h.tp)
  refine Marks.prepare_face g.markRow g.F P ?_ ?_ hP hl
    (mul_pos (by norm_num) h.price_pos) hU hW h.kappa_pos
  · intro j i hi
    simp only [markRow, Opening.data, onFace, ite_eq_right (mem_sdiff.mp hi).2]
    exact div_ne_zero (ha _ _) (free_pos (ha _) f.free).ne'
  · intro j i hi
    simp only [F,mem_sdiff,mem_univ,true_and,not_not] at hi
    simp [markRow,Opening.data,onFace,hi]

theorem pins_le {P : Finset (Fin n)} (u : g.Prepared P l) (hl : (l:ℝ) ≤ T n) :
    (u.J.card:ℝ) ≤ P.card + 2*(k*c.initialFactor / lam n k) := by
  have h := f.o.large
  have hp := h.price_pos
  have hc := mul_pos c.cw_pos c.ce_pos
  have hu := div_pos c.cu_pos (Real.sqrt_pos.mpr (zero_lt_one.trans_le c.J_ge))
  have hm : 4*(lam n k/(c.Wu n k)^2)*((l:ℝ)+extraLength n) ≤
      (172/(c.cu/Real.sqrt c.J)^2)/lam n k := by
    apply le_trans _ (Marks.initial_moving_bound h.T_ge hp hu)
    exact mul_le_mul_of_nonneg_left
      (add_le_add (hl.trans (Nat.le_ceil _)) le_rfl) (by positivity)
  have hs : 1/(c.W₀ n*(c.κ n k * 2^extraLength n))^2 ≤
      (1/(c.δ*(c.cw*c.ce))^2)/lam n k :=
    Marks.initial_stopped_bound h.hl h.T_ge hp h.price_le c.δ_pos hc
  have hle : 4*(2*lam n k/(c.Wu n k)^2)*((l:ℝ)+extraLength n) +
      1/(c.W₀ n*(c.κ n k * 2^extraLength n))^2 ≤ 2*(c.initialFactor / lam n k) := by
    rw [Constants.initialFactor,add_div,mul_div_assoc 2]
    linarith only [hm,hs, show 0 ≤ (1/(c.δ*(c.cw*c.ce))^2)/lam n k by positivity]
  refine u.count.trans (add_le_add le_rfl ?_)
  rw [mul_div_assoc (k:ℝ), mul_left_comm 2]
  exact mul_le_mul (Nat.cast_le.mpr (by simpa using card_le_univ g.X)) hle
    (by positivity) (Nat.cast_nonneg _)

theorem prescribed_count (f : FirstInput a b c) :
    ((f.w.large ∪ f.J₁).card:ℝ) ≤
      (1036800 + 167772160*17/c.cR)*f.o.budget/lam n k := by
  have hp := f.o.large.price_pos
  have hc := c.cR_pos
  have h₀ : (f.w.large.card:ℝ) ≤ 1036800*f.o.budget/lam n k := by
    rw [le_div_iff₀ hp]
    have hh := f.count
    change lam n k / 100 * ((f.w.large.card:ℝ) * (1/9)^2) ≤ _ at hh
    linarith only [hh]
  have h := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le f.w.large f.J₁)
  rw [Nat.cast_add] at h
  refine h.trans ((add_le_add h₀ f.count₁).trans_eq ?_)
  field_simp


def prescribed := (f.w.large ∪ f.J₁ ∪ g.bad g.X (c.W₁ n k)) ∩ g.F

theorem prescribed_le :
    (g.prescribed.card:ℝ) ≤ c.pinFactor*f.o.budget / lam n k := by
  have ht := f.o.large.tp
  have hp := f.o.large.price_pos
  have hw := c.cw_pos
  have he := c.ce_pos
  have hm := zero_lt_one.trans_le c.M_ge
  have hb := f.o.budget_pos
  have hW : 0 < c.W₁ n k := by unfold Constants.W₁; positivity
  have hbad := g.card_bad g.end_sub (fun _ hj => g.eps hj) hW
  have hT : T n^(3/4:ℝ) ≤ T n^3 := by
    rw [← Real.rpow_natCast (T n) 3]
    exact Real.rpow_le_rpow_of_exponent_le f.o.large.T_ge (by norm_num)
  have hu : (g.prescribed.card:ℝ) ≤ ((f.w.large ∪ f.J₁).card:ℝ) +
      (g.bad g.X (c.W₁ n k)).card := by
    exact_mod_cast (card_le_card (inter_subset_left (s₁:=f.w.large ∪ f.J₁ ∪
      g.bad g.X (c.W₁ n k)) (s₂:=g.F))).trans (card_union_le _ _)
  refine hu.trans ((add_le_add (prescribed_count f) (hbad.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((g.eq10 g.X).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by positivity))
        (by positivity))) (by norm_num)) (sq_nonneg _)))).trans_eq ?_)
  rw [Constants.W₁, mul_pow,Real.sq_sqrt (by positivity : 0 ≤ T n^3),Constants.pinFactor]
  field_simp


theorem total_le (u : g.Prepared g.prescribed l) (hl : (l:ℝ) ≤ T n) :
    ((f.o.prepared.J ∪ u.J).card:ℝ) ≤ c.firstTotal*k/lam n k := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le f.o.prepared.J u.J)
  rw [Nat.cast_add] at h
  refine h.trans ((add_le_add f.o.pin_count ((g.pins_le u hl).trans
    (add_le_add g.prescribed_le le_rfl))).trans_eq ?_)
  unfold Constants.firstTotal Opening.budget
  ring

end FirstLevels
end Slicing.Manuscript
end
end

@[expose] public section

/-! # The face immediately before the first signing in §9
Fix one level assignment, all the marks, and the entire set of columns.
No outcome of the signing or future logarithmic test has been used. -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

structure FirstPrepared (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (c : Constants) (l : ℕ) where
  f : FirstInput a b c
  g : FirstLevels f
  u : g.Prepared g.prescribed l
  fresh : u.J ⊆ g.F
  eq34 : BudgetRun.MarkCases c.markFactor (T n) (slack n k) (1/100) f.o.budget
    f.E 0 f.V 0 k f.o.deferred.card g.X.card 0
  pins : ((f.o.prepared.J ∪ u.J).card:ℝ) ≤ c.firstTotal*k/lam n k
  free : f.o.prepared.J ∪ u.J ≠ univ

theorem first_prepared (b : Fin k → ℝ) (ha : ∀ j i, a j i ≠ 0)
    (h : Large c n k) (hs : c.initialFactor < slack n k)
    (hl : 0 < l) (hl' : (l:ℝ) ≤ T n) (hc : 1/c.cR ≤ T n)
    (hu : 82944*(c.cu/Real.sqrt c.J)^2 ≤ T n) (hs' : c.firstTotal < slack n k) :
    Nonempty (FirstPrepared a b c l) := by
  obtain ⟨f⟩ := first_input b ha h hs
  obtain ⟨g⟩ := first_levels f
  obtain ⟨u,hj⟩ := g.prepare_marks ha (P:=g.prescribed) inter_subset_right hl
  have hp : 1/T n^4 ≤ c.cR := by
    rw [div_le_iff₀ (pow_pos h.tp _)]
    exact (div_le_iff₀' c.cR_pos).mp (hc.trans (le_self_pow₀ h.T_ge (by decide)))
  have hcnt := g.total_le u hl'
  refine ⟨⟨f,g,u,hj,g.eq34 hp hu,hcnt,?_⟩⟩
  have hpos : 0 < c.firstTotal := by
    have := c.ce_pos
    have := c.cw_pos
    have := c.cu_pos
    have := c.cR_pos
    have := c.δ_pos
    have := zero_lt_one.trans_le c.J_ge
    have := zero_lt_one.trans_le c.M_ge
    have := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1344) c.C₀_ge
    unfold Constants.firstTotal Constants.pinFactor Constants.initialFactor
    positivity
  have hh := hcnt.trans_lt (budget_lt_dimension h.hn h.hk (H_pos h.lp h.tp) hpos hs')
  intro he
  simp [he] at hh

namespace FirstPrepared
variable (q : FirstPrepared a b c l)

def fixed := q.f.o.prepared.J ∪ q.u.J

theorem prescribed_sub : q.f.w.large ∪ q.f.J₁ ∪ q.g.bad q.g.X (c.W₁ n k) ⊆ q.fixed := by
  intro i hi
  by_cases hi' : i ∈ q.f.o.prepared.J
  · exact mem_union_left _ hi'
  · exact mem_union_right _ (q.u.prescribed (mem_inter.mpr
      ⟨hi,mem_sdiff.mpr ⟨mem_univ _,hi'⟩⟩))

theorem ordinary (i) (hi : i ∉ q.fixed) :
    (∑ j ∈ univ \ q.g.X,
      (q.f.o.data.test.normal j i / eval q.f.o.data.test q.f.w.D j)^2) ≤ (c.W₁ n k)^2 :=
  q.g.remaining (fun h => hi (q.prescribed_sub h))

theorem small (i) (hi : i ∉ q.fixed) :
    |q.f.o.point₀ i + q.f.w.D i| ≤ 1/72 := by
  have h₀ : i ∉ q.f.o.prepared.J := fun h => hi (mem_union_left _ h)
  have h₁ : i ∉ q.f.w.large := fun h =>
    hi (q.prescribed_sub (mem_union_left _ (mem_union_left _ h)))
  have he : |q.f.w.D i| ≤ q.f.o.data.test.rad/8 :=
    le_of_not_gt fun h => h₁ (mem_filter.mpr ⟨mem_univ _,h⟩)
  simp only [Opening.point₀,pinnedPoint,ite_eq_right h₀,zero_add]
  exact he.trans_eq (by norm_num [Opening.data])

end FirstPrepared
end Slicing.Manuscript
end
end

@[expose] public section

/-! # The unmarked rows at the first signing in §9

The protected rows use their incoming targets. For the other rows
the tolerance in score units is δ₁/√λ. All marked rows have zero
coefficients in this matrix. -/

noncomputable section
namespace Slicing.Manuscript
open Finset RealMove

def Constants.δ₀ (c : Constants) (n : ℕ) := c.ce/(L n*T n)
def Constants.δ₁ (c : Constants) (n k : ℕ) := c.ce*lam n k*Real.sqrt (T n^3)

namespace FirstPrepared
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
  (q : FirstPrepared a b c l)

def z (i : Fin n) := q.f.o.point₀ i + q.f.w.D i

def t (j : Fin k) :=
  if j ∈ q.f.o.prepared.H then
    c.δ₀ n * (q.f.o.prepared.b j / massFree (a j) q.f.o.prepared.J)
  else c.δ₁ n k / Real.sqrt (lam n k)

def A (j : Fin k) (i : Fin n) :=
  if j ∈ q.g.X then 0 else q.f.o.data.test.normal j i / q.t j

def ρ := c.δ₀ n * (1+2*q.f.mStar) + c.δ₁ n k * T n^7

theorem z_bound (i : Fin n) (hi : i ∈ q.u.J) : |q.z i| ≤ 1/2 := by
  have hn := (mem_sdiff.mp (q.fresh hi)).2
  simp only [z,Opening.point₀,pinnedPoint,ite_eq_right hn,zero_add]
  exact (q.f.w.feasible i).trans (by norm_num [Opening.data])

theorem free_mass_pos (j : Fin k) : 0 < massFree (a j) q.f.o.prepared.J := by
  have hne : massFree (a j) q.f.o.prepared.J ≠ 0 := by
    intro h₀
    have hu := q.f.unit j
    simp [Opening.data,onFace,h₀] at hu
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)

include q in
theorem δ₀_pos : 0 < c.δ₀ n :=
  div_pos c.ce_pos (mul_pos q.f.o.large.lp q.f.o.large.tp)

include q in
theorem δ₁_pos : 0 < c.δ₁ n k :=
  mul_pos (mul_pos c.ce_pos q.f.o.large.price_pos)
    (Real.sqrt_pos.mpr (pow_pos q.f.o.large.tp 3))

theorem t_pos (j : Fin k) : 0 < q.t j := by
  have hp := Real.sqrt_pos.mpr q.f.o.large.price_pos
  unfold t
  split
  · rename_i hj
    have hm := q.free_mass_pos j
    exact mul_pos q.δ₀_pos (div_pos ((div_pos hm hp).trans_le (q.f.target j hj)) hm)
  · exact div_pos q.δ₁_pos hp

theorem ρ_pos : 0 < q.ρ :=
  add_pos (mul_pos q.δ₀_pos (add_pos one_pos
    (mul_pos (by norm_num) (zero_lt_one.trans_le q.f.m_ge))))
    (mul_pos q.δ₁_pos (pow_pos q.f.o.large.tp 7))

theorem protected_column (i : Fin n) (hi : i ∈ q.u.J) :
    ∑ j ∈ q.f.o.prepared.H, (q.A j i)^2 ≤ c.cw^2 := by
  have hn := (mem_sdiff.mp (q.fresh hi)).2
  have h (j) (hj : j ∈ q.f.o.prepared.H) :
      (q.A j i)^2 ≤ (a j i / q.f.o.prepared.b j)^2 / (c.δ₀ n)^2 := by
    by_cases hx : j ∈ q.g.X
    · rw [A,ite_eq_left hx,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact div_nonneg (sq_nonneg _) (sq_nonneg _)
    simp only [A,ite_eq_right hx,t,ite_eq_left hj,Opening.data,onFace,ite_eq_right hn]
    rw [div_mul_eq_div_div_swap,div_div_div_cancel_right₀ (q.free_mass_pos j).ne',div_pow]
  apply (sum_le_sum h).trans
  rw [← sum_div,div_le_iff₀ (sq_pos_of_pos q.δ₀_pos)]
  exact (q.f.o.prepared.stopped i hn).trans_eq (by rw [← mul_pow,Constants.δ₀,Constants.W₀,mul_div_assoc])

theorem moving_column (i : Fin n) :
    ∑ j ∈ univ \ q.f.o.prepared.H, (q.A j i)^2 ≤ (c.cu/Real.sqrt c.J/c.ce)^2 := by
  have hp := q.f.o.large.price_pos
  have ht := q.f.o.large.tp
  have hc := c.ce_pos
  have h (j) (hj : j ∈ univ \ q.f.o.prepared.H) :
      (q.A j i)^2 ≤ lam n k * (q.f.o.data.test.normal j i)^2 / (c.δ₁ n k)^2 := by
    by_cases hx : j ∈ q.g.X
    · rw [A,ite_eq_left hx,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact div_nonneg (mul_nonneg hp.le (sq_nonneg _)) (sq_nonneg _)
    rw [A,ite_eq_right hx,t,ite_eq_right (mem_sdiff.mp hj).2,
      div_div_eq_mul_div,div_pow,mul_pow,Real.sq_sqrt hp.le,mul_comm]
  apply (sum_le_sum h).trans
  rw [← sum_div,← mul_sum,div_le_iff₀ (sq_pos_of_pos q.δ₁_pos)]
  apply (q.f.moving i).trans
  rw [Constants.Wu,Constants.δ₁,mul_pow,Real.sq_sqrt ht.le,
    mul_pow (c.ce*lam n k),Real.sq_sqrt (pow_nonneg ht.le 3)]
  apply (mul_le_mul_of_nonneg_left (le_self_pow₀ q.f.o.large.T_ge (by decide : (3:ℕ) ≠ 0))
    (sq_nonneg _)).trans_eq
  field_simp

theorem column_bound (i : Fin n) (hi : i ∈ q.u.J) :
    ∑ j, (q.A j i)^2 ≤ c.cw^2 + (c.cu/Real.sqrt c.J/c.ce)^2 := by
  rw [← sum_sdiff (subset_univ q.f.o.prepared.H),add_comm]
  exact add_le_add (q.protected_column i hi) (q.moving_column i)

theorem response_bound {j : Fin k} (hj : j ∉ q.g.X) :
    |response q.f.o.data.test q.f.w.D j| ≤ 2*q.f.mStar*|eval q.f.o.data.test q.f.w.D j| := by
  have hm := zero_lt_one.trans_le q.f.m_ge
  have he := q.g.eps hj
  have h₀ := (div_lt_iff₀ (reg_pos _ _ _)).mp (q.g.unmarked hj).2.1
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_abs,mul_pow]
  unfold regular at h₀
  linarith only [h₀,mul_le_mul_of_nonneg_left he (sq_nonneg q.f.mStar),
    mul_nonneg (sq_nonneg q.f.mStar) (sq_nonneg (eval q.f.o.data.test q.f.w.D j))]

theorem value_bound {j : Fin k} (hj : j ∉ q.g.X) :
    |q.f.o.data.test.value j| ≤ (1+2*q.f.mStar)*|eval q.f.o.data.test q.f.w.D j| := by
  have h : q.f.o.data.test.value j = eval q.f.o.data.test q.f.w.D j -
      response q.f.o.data.test q.f.w.D j := by rw [eval,response,add_sub_cancel_right]
  rw [h,add_mul,one_mul]
  exact (abs_sub _ _).trans (add_le_add le_rfl (q.response_bound hj))

theorem threshold_bound {j : Fin k} (hj : j ∉ q.g.X) :
    1/Real.sqrt (lam n k) ≤ T n^7*|eval q.f.o.data.test q.f.w.D j| := by
  have hp := q.f.o.large.price_pos
  have ht := q.f.o.large.tp
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,one_pow,Real.sq_sqrt hp.le,mul_pow,sq_abs,← pow_mul]
  calc
    _ = T n^14 * (1/(lam n k*T n^14)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (q.g.unmarked hj).2.2 (by positivity)

theorem tolerance {j : Fin k} (hj : j ∉ q.g.X) :
    q.t j ≤ q.ρ*|eval q.f.o.data.test q.f.w.D j| := by
  have h₀ := q.δ₀_pos
  have h₁ := q.δ₁_pos
  have hm := zero_lt_one.trans_le q.f.m_ge
  have ht := q.f.o.large.tp
  rw [ρ,add_mul]
  unfold t
  split
  · rename_i hh
    have hh' := q.f.o.protect j (mem_sdiff.mpr ⟨hh,(q.g.unmarked hj).1⟩)
    have hc : q.f.o.prepared.b j / massFree (a j) q.f.o.prepared.J ≤ |q.f.o.data.test.value j| := by
      change _ ≤ |score (a j) (b j) q.f.o.point₀ / massFree (a j) q.f.o.prepared.J|
      rw [abs_div,abs_of_pos (q.free_mass_pos j)]
      exact div_le_div_of_nonneg_right hh' (q.free_mass_pos j).le
    rw [mul_assoc]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (hc.trans (q.value_bound hj)) h₀.le) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [mul_assoc,← mul_one_div]
    exact mul_le_mul_of_nonneg_left (q.threshold_bound hj) h₁.le

theorem success {j : Fin k} (hj : j ∉ q.g.X) (v : Vertex n)
    (hv : |∑ i ∈ q.u.J, q.A j i * (point v i-q.z i)| ≤ 1) :
    |∑ i ∈ q.u.J, q.f.o.data.test.normal j i * (point v i-q.z i)| ≤
      q.ρ*|eval q.f.o.data.test q.f.w.D j| := by
  simp only [A,ite_eq_right hj,div_mul_eq_mul_div,← sum_div,
    abs_div,abs_of_pos (q.t_pos j),div_le_one (q.t_pos j)] at hv
  exact hv.trans (q.tolerance hj)

include q in
/-- An explicit sufficient lower threshold for T. It is independent of
the number of rows. -/
theorem ninth_le_sqrt (hn : 1296 ≤ T n) : T n^9 ≤ Real.sqrt (L n) := by
  have ht := q.f.o.large.tp
  have hl := q.f.o.large.lp
  have hr := Real.sqrt_pos.mpr ht
  have h₁ : 36 ≤ Real.sqrt (T n) := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have h₂ := Real.log_le_sub_one_of_pos hr
  rw [Real.log_sqrt ht.le] at h₂
  rw [← Real.log_le_log_iff (pow_pos ht _) (Real.sqrt_pos.mpr hl),
    Real.log_pow,Real.log_sqrt hl.le]
  change ((9:ℕ):ℝ)*Real.log (T n) ≤ T n/2
  push_cast
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hr.le,Real.sq_sqrt ht.le]

theorem ρ_bound (hn : 1296 ≤ T n) :
    q.ρ ≤ c.ce*(2+2*c.M)/T n := by
  have ht := q.f.o.large.tp
  have ht' := q.f.o.large.T_ge
  have hl := q.f.o.large.lp
  have hs := q.f.o.large.sp
  have hm := zero_lt_one.trans_le c.M_ge
  have hc := c.ce_pos
  have h₀ : T n^4 ≤ L n :=
    (pow_le_pow_right₀ ht' (show (4:ℕ) ≤ 9 by decide)).trans
      ((q.ninth_le_sqrt hn).trans (Real.sqrt_le_iff.mpr
        ⟨hl.le,le_self_pow₀ q.f.o.large.hl (by decide)⟩))
  have h₁ : Real.sqrt (T n^3) * T n^7 ≤ Real.sqrt (L n)*slack n k := by
    calc
      _ ≤ T n^2 * T n^7 := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_iff.mpr ⟨sq_nonneg _,by
          rw [← pow_mul]
          exact pow_le_pow_right₀ ht' (by decide)⟩) (by positivity)
      _ = T n^9 := by ring
      _ ≤ _ := (q.ninth_le_sqrt hn).trans
        (le_mul_of_one_le_right (by positivity) q.f.o.large.hs)
  have h₂ : c.δ₀ n*(1+2*q.f.mStar) ≤ c.ce*(1+2*c.M)/T n := by
    rw [Constants.δ₀,FirstInput.mStar,div_mul_eq_mul_div,mul_comm (L n),
      div_le_div_iff₀ (by positivity) ht]
    linarith only [mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ c.ce*c.M*T n),
      mul_le_mul_of_nonneg_left q.f.o.large.hl (by positivity : 0 ≤ c.ce*T n)]
  have h₃ : c.δ₁ n k*T n^7 ≤ c.ce/T n := by
    unfold Constants.δ₁ lam H
    field_simp
    simpa only [mul_comm (T n^7)] using h₁
  unfold ρ
  exact (add_le_add h₂ h₃).trans_eq (by ring)

theorem ρ_quarter (hn : 1296 ≤ T n) (hc : 4*c.ce*(2+2*c.M) ≤ T n) :
    q.ρ ≤ 1/4 :=
  (q.ρ_bound hn).trans ((div_le_iff₀ q.f.o.large.tp).mpr (by linarith only [hc]))

theorem quarter {j : Fin k} (hj : j ∉ q.g.X) (v : Vertex n)
    (hv : |∑ i ∈ q.u.J, q.A j i * (point v i-q.z i)| ≤ 1)
    (hr : q.ρ ≤ 1/4) :
    |∑ i ∈ q.u.J, q.f.o.data.test.normal j i * (point v i-q.z i)| ≤
      |eval q.f.o.data.test q.f.w.D j|/4 :=
  (q.success hj v hv).trans ((mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans_eq (by ring))

end FirstPrepared
end Slicing.Manuscript
end
end
