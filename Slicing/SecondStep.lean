module

public import Slicing.SecondTest
public import Slicing.FollowLaws

@[expose] public section

/-! # Nonvacuity of the first restriction
These numerical constants witness compatibility for the first step
alone. Subsequent steps may choose different absolute constants. -/
noncomputable section
namespace Slicing.Manuscript
open Filter

theorem compatible_start :
    ∃ (c : Constants) (l : ℕ), Nonempty (SigningScale c l) ∧ c.startSize ≤ c.C₀ := by
  let C₀ := max 1344 (8*(1344 + Real.log (100/((1:ℝ)/1024))))
  let c : Constants := {
    ce := 1/100
    cw := 1/1000000
    cu := 1/100000000
    δ := 1/1000
    cR := 1/1024
    J := 1
    M := 100
    C₀ := C₀
    Cf := 1400
    Ch := 10000
    C := 1
    ce_pos := by norm_num
    cw_pos := by norm_num
    cu_pos := by norm_num
    δ_pos := by norm_num
    δ_le := by norm_num
    cR_pos := by norm_num
    cR_le := by norm_num
    J_ge := by norm_num
    M_ge := by norm_num
    C₀_ge := le_max_left _ _
    Cf_ge := by norm_num
    Ch_pos := by norm_num
    C_ge := by norm_num }
  refine ⟨c,125000,⟨⟨1/100000,?_,?_,?_,?_,?_,?_,?_⟩⟩,le_max_right _ _⟩ <;>
    norm_num [c,signedRate]

/-- For every sequence in the contradiction argument the first signed
face exists, for all the families at once, without a continuation assumption. -/
theorem first_restriction_along {d k : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hk : ∀ i, 0 < k i) (hD : Tendsto (fun i => deficit (d i) (k i)) atTop atTop) :
    ∃ (c : Constants) (l : ℕ), ∀ᶠ i in atTop,
      ∀ (a : Fin (k i) → Fin (d i) → ℝ) (b : Fin (k i) → ℝ),
        (∀ j r, a j r ≠ 0) → Nonempty (FirstStep a b c l) := by
  obtain ⟨c,l,⟨s⟩,hc⟩ := compatible_start
  refine ⟨c,l,?_⟩
  filter_upwards [eventually_ready hd hk hD c l] with i hi
  exact fun _ b ha => first_step b ha hi s hc

end Slicing.Manuscript
end
end

@[expose] public section

/-! # The second input
A single move on the first signed face, with (31) at all prescribed
heights and the same linear functional in (27) for every free test. -/
noncomputable section
namespace Slicing.Manuscript
open Finset Filter RealMove StopLog
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

structure SecondInput (s : FirstStep a b c l) (K : ℝ) where
  u : s.Movement K
  pinned : ∀ i ∈ s.q.fixed, u.w.D i = 0
  J₁ : Finset (Fin n)
  disjoint : Disjoint u.w.large J₁
  count : (J₁.card:ℝ) ≤
    167772160*s.d.test.p*s.budget K/(c.cR*lam n k^2) * (17/1.04)
  levels : ∀ h ∈ dyadicLevels (c.M*T n^4), ∃ I : Finset (Fin k),
    (I.card:ℝ) ≤ 671088640*s.budget K/h ∧
    ∀ z : Space n, (∀ i ∈ u.w.large ∪ J₁, z i = 0) →
      (∑ j ∈ univ \ I, (response s.d.test z j)^2 / regular s.d.test u.w.D j) ≤
        36*phaseOneFactor 1.04 false h*h*s.d.test.p*sqLen z
  compare : ∀ (D : Space n) (U : Factor n n),
    (∀ i ∈ u.w.large, D i = 0 ∧ power U i = 0) →
    (∀ i, |D i| ≤ (11/20)*s.d.test.rad) →
    (∀ i, power U i ≤ s.d.test.cap/4) →
    Exit.gain s.d.test U u.w.D D 1 ≤
      oriented s.d.test u.w.D D + (8/5)*s.d.test.ap*sqLen D +
      (199/100)*s.d.test.p*total U +
      (s.d.joint - s.d.test.ap*sqLen u.w.D/40)/(39/20) +
      s.budget K/10^14

theorem second_input (s : FirstStep a b c l) {K : ℝ} (hK : 0 ≤ K)
    (hc : c.cR ≤ 1/10^15) (hM : 1000000*c.M^2 ≤ T n) :
    Nonempty (SecondInput s K) := by
  obtain ⟨u⟩ := s.move hK hM
  obtain ⟨J,hJ,hN,hf⟩ := s.next_levels u hK
  exact ⟨⟨u,s.preserve u,J,hJ,hN,hf,fun _ _ => FirstStep.second_test u hc hK⟩⟩

theorem compatible_second :
    ∃ (c : Constants) (l : ℕ), Nonempty (SigningScale c l) ∧ c.startSize ≤ c.C₀ ∧ c.cR ≤ 1/10^15 := by
  let C₀ := max 1344 (8*(1344 + Real.log (100/((1:ℝ)/10^16))))
  let c : Constants := {
    ce := 1/100
    cw := 1/1000000
    cu := 1/100000000
    δ := 1/1000
    cR := 1/10^16
    J := 1
    M := 100
    C₀ := C₀
    Cf := 1400
    Ch := 10000
    C := 1
    ce_pos := by norm_num
    cw_pos := by norm_num
    cu_pos := by norm_num
    δ_pos := by norm_num
    δ_le := by norm_num
    cR_pos := by norm_num
    cR_le := by norm_num
    J_ge := by norm_num
    M_ge := by norm_num
    C₀_ge := le_max_left _ _
    Cf_ge := by norm_num
    Ch_pos := by norm_num
    C_ge := by norm_num }
  refine ⟨c,125000,⟨⟨1/100000,?_,?_,?_,?_,?_,?_,?_⟩⟩,le_max_right _ _,?_⟩ <;>
    norm_num [c,signedRate]

theorem second_input_along {d k : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hk : ∀ i, 0 < k i) (hD : Tendsto (fun i => deficit (d i) (k i)) atTop atTop) :
    ∃ (c : Constants) (l : ℕ), ∀ᶠ i in atTop,
      ∀ (a : Fin (k i) → Fin (d i) → ℝ) (b : Fin (k i) → ℝ),
        (∀ j r, a j r ≠ 0) → ∃ s : FirstStep a b c l, ∀ K, 0 ≤ K → Nonempty (SecondInput s K) := by
  obtain ⟨c,l,⟨scale⟩,hc,hr⟩ := compatible_second
  refine ⟨c,l,?_⟩
  filter_upwards [eventually_ready hd hk hD c l,
    (tendsto_T.comp hd).eventually (eventually_ge_atTop (1000000*c.M^2))] with i hi hM
  intro a b ha
  obtain ⟨s⟩ := first_step b ha hi scale hc
  exact ⟨s,fun _ hK => second_input s hK hr hM⟩

end Slicing.Manuscript
end
end

@[expose] public section

/-! # Prescribed covariance for a test at the second input

The rank-one addition θ D Dᵀ fits in the extra diagonal room at strip
height 39/20. Its trace contributes at most one tenth of the real
quadratic coefficient, without changing the joint saving.
-/

noncomputable section
namespace Slicing.Manuscript.SecondInput
open Finset RealMove StopLog Slicing.Frame FirstStep FirstStep.SecondLaw
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K θ : ℝ} (q : SecondInput s K)
  {D : Space n} {U : Factor n n}

set_option exponentiation.threshold 500 in
private theorem caps (hc : c.cR ≤ 1/10^15)
    (hs : ∀ i ∈ q.u.w.large, D i = 0 ∧ power U i = 0)
    (hD : ∀ i, |D i| ≤ (1.04/2)*s.d.test.rad)
    (hU : ∀ i, power U i ≤ (51/200)*s.d.test.cap) :
    capTest s.d.test D (power U) q.u.w.large (39/20) 4096 (1/10^300) := by
  have hp (i) : 0 ≤ power U i := sum_nonneg fun _ _ => sq_nonneg _
  have he : (1:ℝ)/10^300 ≤ 1/10^12 := by norm_num
  have hq : (1:ℝ)/10^300 * (1+(2*4096*(39/20))^2) ≤ 1/100 :=
    (mul_le_mul_of_nonneg_right he (by positivity)).trans (by norm_num)
  refine ⟨hp,hs,fun i => ?_,fun i => ?_⟩
  · have hv : power U i ≤ 1/10^14 := by
      change ∀ i, power U i ≤ (51/200)*(c.cR/4) at hU
      linarith only [hU i,hc]
    have hv' : Real.sqrt (power U i) ≤ 1/10^7 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by convert hv using 1; norm_num⟩
    have hh : Real.sqrt ((1:ℝ)/10^300 * (1+(2*4096*(39/20))^2)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith only [hq]⟩
    exact (add_le_add (hD i) (mul_le_mul (add_le_add le_rfl hh) hv' (by positivity)
      (by norm_num))).trans (by change (1.04/2)*((1.04:ℝ)/18) + _ ≤ 5*(1.04/18)/8; norm_num)
  · have h : (39/20:ℝ)^2 + 1/10^300*(1+(2*4096*(39/20))^2) ≤ 39/10 := by linarith only [hq]
    exact (mul_le_mul_of_nonneg_right h (hp i)).trans (by linarith only [hU i,hp i])


set_option exponentiation.threshold 500 in
private theorem price_aux {p : ℝ} (hp : 0 ≤ p) :
    (p+2*(p/104))*(39/20)*(1+1/10^300) - 2*(p/104) ≤ (199/100)*p := by
  have he : (1:ℝ)/10^300 ≤ 1/10^6 := one_div_le_one_div_of_le (by norm_num)
    (pow_le_pow_right₀ (by norm_num) (by decide))
  linarith only [hp,mul_le_mul_of_nonneg_left he hp]

set_option exponentiation.threshold 500 in
theorem prescribed (hc : c.cR ≤ 1/10^15) (hK : 0 ≤ K)
    (hθ : 0 < θ) (hθ' : θ ≤ c.cR/1000)
    (hs : ∀ i ∈ q.u.w.large, D i = 0 ∧ power U i = 0)
    (hD : ∀ i, |D i| ≤ (1.04/2)*s.d.test.rad)
    (hU : ∀ i, power U i ≤ s.d.test.cap/4) :
    ∃ V : Factor n n,
      (∀ v, variance V v = variance U v + θ*(lin v D)^2) ∧
      Exit.gain s.d.test V q.u.w.D D 1 ≤
        oriented s.d.test q.u.w.D D + (17/10)*s.d.test.ap*sqLen D +
        (199/100)*s.d.test.p*total U +
        (s.d.joint - s.d.test.ap*sqLen q.u.w.D/40)/(39/20) +
        s.budget K/10^14 := by
  have hθ₀ : θ ≤ 1/10000 := by linarith only [hθ',hc]
  obtain ⟨V,hv,htr,hvar⟩ := Exit.softFactor U D
    (show 0 ≤ 1-θ by linarith only [hθ₀]) hθ.le
  refine ⟨V,fun v => (hvar v).trans (by ring),?_⟩
  have hzero (i) (hi : i ∈ q.u.w.large) : D i = 0 ∧ power V i = 0 := by
    obtain ⟨hd,hu⟩ := hs i hi
    exact ⟨hd,by simp only [hv,hd,hu]; ring⟩
  have hcap (i) : power V i ≤ (51/200)*s.d.test.cap := by
    have hsq : (D i)^2 ≤ 1 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hD i) 2
      rw [sq_abs] at h
      exact h.trans (by norm_num [FirstSigned.d])
    rw [hv]
    have hc' : s.d.test.cap = c.cR/4 := rfl
    linarith only [hU i,hc',hθ',hθ,mul_le_of_le_one_right hθ.le hsq]
  have hf : feasible (power V) (gram V) := ⟨gram_psd V,fun i => (gram_diag V i).le⟩
  have h := compare_free q.u hK (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by norm_num)
    (by positivity : (0:ℝ) < 1/10^30) (by norm_num)
    (by positivity : (0:ℝ) < 1/10^220) (caps q hc hzero hD hcap) hf
  have hp₀ : 0 ≤ s.d.test.p := mul_nonneg (by norm_num) s.q.f.o.large.price_pos.le
  have hp : stripPrice s.d.test (39/20) (1/10^300) ≤ (199/100)*s.d.test.p :=
    price_aux hp₀
  have hθp : (199/100)*s.d.test.p*θ ≤ (1/10)*s.d.test.ap := by
    change _ ≤ (1/10)*(s.d.test.p/104)
    linarith only [hp₀,mul_le_mul_of_nonneg_left hθ₀ hp₀]
  have hn := second_numbers (by norm_num : (39/20:ℝ)^2 ≤ 4)
  have hb := s.budget_pos hK
  have ht := mul_le_mul_of_nonneg_right hp (total_nn V)
  rw [htr] at h ht
  linarith only [h,q.u.delta,hb,ht,mul_le_mul_of_nonneg_right hθp (sqLen_nonneg D),
    mul_le_mul_of_nonneg_right hn (show 0 ≤ s.budget K/672 by positivity)]

/-- Rowwise version of the comparison with the prescribed incoming variance. -/
theorem incoming_gain (hc : c.cR ≤ 1/10^15) (hK : 0 ≤ K)
    (hθ : 0 < θ) (hθ' : θ ≤ c.cR/1000)
    (hs : ∀ i ∈ q.u.w.large, D i = 0 ∧ power U i = 0)
    (hD : ∀ i, |D i| ≤ (1.04/2)*s.d.test.rad)
    (hU : ∀ i, power U i ≤ s.d.test.cap/4) :
    (∑ j, (Real.log ((eval s.d.test q.u.w.D j + response s.d.test D j)^2 +
        variance U (s.d.test.normal j) + θ*(response s.d.test D j)^2 + s.d.test.eps^2) -
      Real.log (regular s.d.test q.u.w.D j))) ≤
      oriented s.d.test q.u.w.D D + (17/10)*s.d.test.ap*sqLen D +
      (199/100)*s.d.test.p*total U +
      (s.d.joint - s.d.test.ap*sqLen q.u.w.D/40)/(39/20) +
      s.budget K/10^14 := by
  obtain ⟨V,hV,h⟩ := q.prescribed hc hK hθ hθ' hs hD hU
  rw [sum_sub_distrib]
  refine le_trans (le_of_eq ?_) h
  apply congrArg (fun x => x - RealMove.logs s.d.test q.u.w.D)
  refine sum_congr rfl fun j _ => ?_
  simp only [row,scoreSq,one_pow,one_mul,hV,← add_assoc]
  rfl

end Slicing.Manuscript.SecondInput
end
end

@[expose] public section

/-! # The next allowance, after signing
Comparing at the actual common displacement removes the linear part
of the change of each ordinary increment. -/
noncomputable section
namespace Slicing.Manuscript.SecondInput
open Finset RealMove StopLog Slicing.Frame Transfer
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K θ : ℝ} (q : SecondInput s K)
variable {y : Allowance n k} {J : Finset (Fin n)}
  (t : Transfer.Change s.d.test y.test J)

def remainder (θ : ℝ) (E : Finset (Fin k)) :=
  (s.d.joint - s.d.test.ap*sqLen q.u.w.D/40)/(39/20) +
  s.budget K/10^14 + Real.log (100/θ)*E.card

structure Outgoing (θ : ℝ) : Prop where
  large : q.u.w.large ⊆ J
  rad : y.test.rad ≤ (1.04/2)*s.d.test.rad
  cap : y.test.cap ≤ s.d.test.cap/4
  price : y.test.p = 2*s.d.test.p
  ap : s.d.test.p/55 ≤ y.test.ap
  slope : y.test.slope = t.slope q.u.w.D y.exceptional
  base : y.test.rad^2 + y.test.cap ≤ L n^14*y.baseCap
  basePrice : y.basePrice ≤ y.test.p * L n^6
  ordinary : t.Controlled q.u.w.D y.exceptional θ (s.d.test.ap/100)

theorem incoming_projected (hc : c.cR ≤ 1/10^15) (hK : 0 ≤ K)
    (hθ : 0 < θ) (hθ' : θ ≤ c.cR/1000) (h : q.Outgoing t θ)
    {D : Space n} {U : Factor n n} (had : y.test.admissible D U) :
    (∑ j, rowIn s.d.test q.u.w.D (project J D) (restrictU J U) θ j) ≤
      oriented s.d.test q.u.w.D (project J D) + (17/10)*s.d.test.ap*sqLen (project J D) +
      (199/100)*s.d.test.p*total (restrictU J U) +
      (s.d.joint - s.d.test.ap*sqLen q.u.w.D/40)/(39/20) + s.budget K/10^14 := by
  apply q.incoming_gain hc hK hθ hθ'
  · intro i hi
    simp [project,restrictU,h.large hi,power]
  · exact fun i => (proj_abs J D i).trans ((had i).1.trans h.rad)
  · exact fun i => (proj_power J U i).trans ((had i).2.trans h.cap)

private theorem prices (h : q.Outgoing t θ) :
    (17/10)*s.d.test.ap + s.d.test.ap/100 ≤ y.test.ap - y.test.p / L n^8 ∧
    (199/100)*s.d.test.p + s.d.test.ap/100 ≤ y.test.p - y.test.p / L n^8 := by
  have hp : 0 ≤ s.d.test.p := mul_nonneg (by norm_num) s.q.f.o.large.price_pos.le
  have hL : 100 ≤ L n := s.q.f.o.large.ht.trans s.q.f.o.large.T_le
  have hl : (100:ℝ)^8 ≤ L n^8 := pow_le_pow_left₀ (by norm_num) hL _
  have hb := div_le_div_of_nonneg_left (show 0 ≤ 2*s.d.test.p by positivity)
    (by norm_num : (0:ℝ) < 100^8) hl
  have ha : s.d.test.ap = s.d.test.p/104 := rfl
  rw [h.price,ha]
  constructor <;> linarith only [hb,h.ap,hp]


set_option maxHeartbeats 800000 in
theorem beta (hc : c.cR ≤ 1/10^15) (hK : 0 ≤ K)
    (hθ : 0 < θ) (hθ' : θ ≤ c.cR/1000) (h : q.Outgoing t θ) :
    y.beta ≤ q.remainder θ y.exceptional + 15*T n*y.exceptional.card := by
  have hL := s.q.f.o.large.ht.trans s.q.f.o.large.T_le
  refine first_beta y (L:=L n) (by linarith only [hL]) h.base h.basePrice ?_
  intro D U had
  have hθ₁ : θ ≤ 1 := by linarith only [hθ',c.cR_le]
  have ho := t.ordinary q.u.w.D y.exceptional h.ordinary hθ hθ₁ D U
  have hi := q.incoming_projected t hc hK hθ hθ' h had
  have hp : 0 ≤ s.d.test.p := mul_nonneg (by norm_num) s.q.f.o.large.price_pos.le
  have ha : 0 ≤ s.d.test.ap := div_nonneg hp (by norm_num)
  have hprice := q.prices t h
  have h₁ := mul_le_mul hprice.1 (proj_sq J D) (sqLen_nonneg _) (le_trans (by positivity) hprice.1)
  have h₂ := mul_le_mul hprice.2 (proj_trace J U) (total_nn _) (le_trans (by positivity) hprice.2)
  rw [h.slope]
  unfold remainder
  exact ho.trans (by linarith only [hi,h₁,h₂])

end Slicing.Manuscript.SecondInput
end
end

@[expose] public section

/-! # The next allowance, after signing
Comparing at the actual common displacement removes the linear part
of the change of each ordinary increment. -/
noncomputable section
namespace Slicing.Manuscript.SecondInput
open Finset RealMove StopLog Slicing.Frame Transfer
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K θ : ℝ} (q : SecondInput s K)
variable {y : LogTest n k} {J : Finset (Fin n)}
  (t : Transfer.Change s.d.test y J)

private theorem rel_error {r g e H : ℝ} (hh : 1 ≤ H) (hθ : 1/H ≤ θ)
    (hr : |r| ≤ 1/H) (he : 0 < e) (hg : e*H ≤ |g|) :
    e^2 ≤ g^2 ∧ 1000*(|r|+(e/g)^2+r^2/θ)/g^2 ≤
      6000/H * (1/(g^2+e^2)) := by
  have hH := zero_lt_one.trans_le hh
  have hp := (mul_pos he hH).trans_le hg
  have ht := (one_div_pos.mpr hH).trans_le hθ
  have h1 : 1/H ≤ 1 := (div_le_one hH).mpr hh
  have h2 : |e/g| ≤ 1/H := by
    rw [abs_div,abs_of_pos he,div_le_div_iff₀ hp hH,one_mul]
    exact hg
  have h4 : (e/g)^2 ≤ 1/H :=
    (sq_le_sq.mpr (h2.trans (le_abs_self _))).trans
      (by rw [sq]; exact mul_le_of_le_one_right (by positivity) h1)
  have h5 : r^2/θ ≤ 1/H := by
    rw [div_le_iff₀ ht]
    exact (sq_le_sq.mpr (hr.trans (le_abs_self _))).trans (by
      rw [sq]; exact mul_le_mul_of_nonneg_left hθ (by positivity))
  have hs : e^2 ≤ g^2 := sq_le_sq.mpr (by
    rw [abs_of_pos he]
    exact (le_mul_of_one_le_right he.le hh).trans hg)
  refine ⟨hs,?_⟩
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hp)) (by positivity)]
  have h6 : 1000*(|r|+(e/g)^2+r^2/θ) ≤ 3000/H := by
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hr h4) h5) (by norm_num : (0:ℝ) ≤ 1000)).trans_eq (by ring)
  exact (mul_le_mul h6 (show g^2+e^2 ≤ 2*g^2 by linarith only [hs])
    (by positivity) (by positivity)).trans_eq (by ring)

private theorem level_coeff (hM : 10^11*c.M^2 ≤ T n) (h : Large c n k) :
    6000/T n^15 * (36*phaseOneFactor 1.04 false (c.M*T n^4)*(c.M*T n^4)*s.d.test.p) ≤
      s.d.test.ap/100 := by
  have ht := h.tp
  have h1 := h.T_ge
  have hp : 0 < s.d.test.p := mul_pos (by norm_num) h.price_pos
  let m := c.M*T n^4
  have hm : 1 ≤ m := one_le_mul_of_one_le_of_one_le c.M_ge (one_le_pow₀ h1)
  have hf : phaseOneFactor 1.04 false m ≤ 1.04*m :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hm (by norm_num)) (by norm_num)
  have h7 := hM.trans (le_self_pow₀ h1 (by decide : (7:ℕ) ≠ 0))
  have h8 : 10^11*m^2 ≤ T n^15 := by
    unfold m
    rw [mul_pow,← pow_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h7 (by positivity)).trans_eq (by ring)
  have hb := mul_le_mul_of_nonneg_right hf (zero_le_one.trans hm)
  rw [show s.d.test.ap = s.d.test.p/104 by rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold m at *
  linarith only [mul_le_mul_of_nonneg_right h8 hp.le,mul_le_mul_of_nonneg_right hb hp.le,
    mul_nonneg (sq_nonneg (c.M*T n^4)) hp.le]


theorem control {E I : Finset (Fin k)} (hM : 10^11*c.M^2 ≤ T n)
    (hθ : 1/T n^15 ≤ θ) (hpins : q.u.w.large ∪ q.J₁ ⊆ J)
    (hI : I ⊆ E)
    (hf : ∀ v : Space n, (∀ i ∈ q.u.w.large ∪ q.J₁, v i = 0) →
      (∑ j ∈ univ \ I, (response s.d.test v j)^2 / regular s.d.test q.u.w.D j) ≤
      36*phaseOneFactor 1.04 false (c.M*T n^4)*(c.M*T n^4)*s.d.test.p*sqLen v)
    (hr : ∀ j ∉ E, |t.after j/eval s.d.test q.u.w.D j - 1| ≤ 1/T n^15)
    (hg : ∀ j ∉ E, s.d.test.eps*T n^15 ≤ |eval s.d.test q.u.w.D j|) :
    t.Controlled q.u.w.D E θ (s.d.test.ap/100) := by
  have h := s.q.f.o.large
  have ht := h.tp
  have h1 : 1 ≤ T n^15 := one_le_pow₀ h.T_ge
  have hh (j) (hj : j ∉ E) := rel_error h1 hθ (hr j hj) s.d.test.eps_pos (hg j hj)
  have h4 : 4 ≤ T n^15 := (le_trans (by norm_num : (4:ℝ) ≤ 100) h.ht).trans
    (le_self_pow₀ h.T_ge (by decide))
  refine ⟨fun j hj => ⟨(hr j hj).trans (one_div_le_one_div_of_le (by norm_num) h4),
    (hh j hj).1⟩,fun v hv => ?_⟩
  have hs : univ \ E ⊆ univ \ I := sdiff_subset_sdiff Subset.rfl hI
  have ho := (sum_le_sum_of_subset_of_nonneg hs
    (fun j _ _ => div_nonneg (sq_nonneg _) (reg_pos _ _ _).le)).trans
      (hf v fun i hi => hv i (hpins hi))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (level_coeff (s:=s) hM h) (sqLen_nonneg v))
  rw [mul_assoc (6000/_)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ 6000/T n^15))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  refine (mul_le_mul_of_nonneg_right (hh j (mem_sdiff.mp hj).2).2 (sq_nonneg _)).trans_eq ?_
  unfold regular
  ring

end Slicing.Manuscript.SecondInput
end
end

@[expose] public section

/-! # The normalized test on the second signed face
The slope of the new test is computed in the coordinates of the first
face. All exceptional rows are counted as deferred here. -/
noncomputable section
namespace Slicing.Manuscript.SecondInput
open Finset RealMove StopLog Slicing.Frame Transfer
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K θ : ℝ} (q : SecondInput s K)

def blankFace (s : FirstStep a b c l) (J : Finset (Fin n)) (x : Space n) :
    LogTest n k where
  normal := fun j => onFace (a j) J
  value := fun j => score (a j) (b j) x / massFree (a j) J
  slope := 0
  ap := 4*lam n k / 1.04^2 / 100
  p := 4*lam n k
  eps := s.d.test.eps
  eps_pos := s.d.test.eps_pos
  rad := (1.04:ℝ)^2/36
  cap := c.cR/16
  rad_nn := by norm_num
  cap_nn := div_nonneg c.cR_pos.le (by norm_num)

def faceSlope (J : Finset (Fin n)) (x : Space n) (e : Finset (Fin k)) : Space n :=
  if h : s.q.fixed ⊆ J ∧ J ≠ univ then
    let t : Transfer.Change s.d.test (blankFace s J x) J :=
      Transfer.Change.faces h.1 h.2 s.nonzero (fun _ => rfl) (fun _ => rfl) rfl
    t.slope q.u.w.D e
  else 0

def face (J : Finset (Fin n)) (x : Space n) (e : Finset (Fin k)) : Allowance n k where
  test := {blankFace s J x with slope := q.faceSlope J x e}
  exceptional := e
  baseCap := 1/L n^12/16
  basePrice := 4*lam n k*L n^6
  cap_nn := by positivity
  cap_le := div_le_div_of_nonneg_right s.cap (by norm_num)
  price_ge := le_mul_of_one_le_right (mul_nonneg (by norm_num) s.q.f.o.large.price_pos.le)
    (one_le_pow₀ s.q.f.o.large.hl)
  unit := c.Cf*T n
  unit_ge := one_le_mul_of_one_le_of_one_le (by linarith only [c.Cf_ge]) s.q.f.o.large.T_ge
  extra := c.Ch*T n*e.card
  extra_nn := mul_nonneg (mul_nonneg c.Ch_pos.le s.q.f.o.large.tp.le) (Nat.cast_nonneg _)

variable {J : Finset (Fin n)} (x : Space n) (e : Finset (Fin k))
  (h : s.q.fixed ⊆ J) (hj : J ≠ univ)

def faceChange (h : s.q.fixed ⊆ J) (hj : J ≠ univ) :
    Transfer.Change s.d.test (q.face J x e).test J :=
  Transfer.Change.faces h hj s.nonzero (fun _ => rfl) (fun _ => rfl) rfl

theorem after_face (j : Fin k) :
    (q.faceChange x e h hj).after j = score (a j) (b j) x / massFree (a j) s.q.fixed := by
  change massFree (a j) J / massFree (a j) s.q.fixed *
    (score (a j) (b j) x / massFree (a j) J) = _
  have hp := free_pos (s.nonzero j) hj
  have hp₀ := s.q.face_mass_pos s.nonzero j
  field_simp

theorem outgoing_face (large : q.u.w.large ⊆ J)
    (ordinary : (q.faceChange x e h hj).Controlled q.u.w.D e θ (s.d.test.ap/100)) :
    q.Outgoing (y := q.face J x e) (q.faceChange x e h hj) θ := by
  refine ⟨large, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, ordinary⟩
  · change (1.04:ℝ)^2/36 ≤ (1.04/2)*(1.04/18)
    norm_num
  · change c.cR/16 ≤ c.cR/4/4
    exact le_of_eq (by ring)
  · change 4*lam n k = 2*(2*lam n k)
    ring
  · change 2*lam n k/55 ≤ 4*lam n k/1.04^2/100
    norm_num
    linarith only [s.q.f.o.large.price_pos]
  · change q.faceSlope J x e = _
    unfold faceSlope
    rw [dite_eq_left (And.intro h hj)]
    rfl
  · have hl := s.q.f.o.large.lp
    change ((1.04:ℝ)^2/36)^2 + c.cR/16 ≤ L n^14*(1/L n^12/16)
    rw [show L n^14*(1/L n^12/16) = L n^2/16 by field_simp]
    linarith only [c.cR_le,one_le_pow₀ s.q.f.o.large.hl (n:=2)]

end Slicing.Manuscript.SecondInput
end
end

@[expose] public section

/-! # A common sign choice on any extension of the first fixed set
Use the actual column bound of the first signed face to round the fresh
coordinates. The discrepancy is measured relative to the first signed
scores, so the choice is independent of the outgoing test. -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove StopLog
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

namespace FirstPrepared
variable (q : FirstPrepared a b c l)
theorem signed_columns_sharp (v : Vertex n) (hr : q.ρ ≤ 1/4)
    (i : Fin n) (hi : i ∉ q.fixed) :
    (∑ j ∈ univ \ q.exceptions v,
      (a j i)^2 / (score (a j) (b j) (q.newPoint v))^2) ≤ 4 * (c.W₁ n k)^2 := by
  have hu : i ∉ q.f.o.prepared.J := fun h => hi (mem_union_left _ h)
  have hm (j) (hj : j ∈ univ \ q.exceptions v) :
      (a j i)^2 / (score (a j) (b j) (q.newPoint v))^2 ≤
      4*(q.f.o.data.test.normal j i / q.before j)^2 := by
    have hn := (mem_sdiff.mp hj).2
    have hp := q.surviving hn hr
    have hx := abs_pos.mp (q.outside_sep hn hr)
    have hd := q.free_mass_pos j
    have hz : 0 < |q.before j| := by
      have hh : 0 < (n:ℝ) := Nat.cast_pos.mpr q.f.o.large.hn
      exact (by positivity : (0:ℝ) < 1/(n:ℝ)^3).trans_le
        (q.g.separated (fun h => hn (mem_union_left _ h)))
    have hq : 0 < |q.after v j| := (mul_pos (by norm_num) hz).trans_le hp.1
    have he : q.f.o.data.test.normal j i / q.after v j =
        a j i / score (a j) (b j) (q.newPoint v) := by
      rw [← q.score_id]
      simp only [Opening.data,onFace,ite_eq_right hu]
      field_simp
    rw [← div_pow,← he,div_pow,div_pow,← mul_div_assoc,
      div_le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hq)) (sq_pos_of_ne_zero (abs_pos.mp hz))]
    have hh := pow_le_pow_left₀ hz.le (show |q.before j| ≤ 2*|q.after v j| by
      linarith only [hp.1,hq]) 2
    rw [sq_abs,mul_pow,sq_abs] at hh
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)
  have hsum := sum_le_sum hm
  rw [← mul_sum] at hsum
  have hsub : univ \ q.exceptions v ⊆ univ \ q.g.X :=
    sdiff_subset_sdiff Subset.rfl subset_union_left
  have hbound := (sum_le_sum_of_subset_of_nonneg
    (f:=fun j => (q.f.o.data.test.normal j i / q.before j)^2) hsub
    (fun _ _ _ => sq_nonneg _)).trans (q.ordinary i hi)
  exact hsum.trans (mul_le_mul_of_nonneg_left hbound (by norm_num))

end FirstPrepared

private theorem round_fresh (F : Finset (Fin n)) (E : Finset (Fin k)) (A : Fin k → Space n)
    (z : Space n) {w : ℝ} (hw : 0 < w) (hz : ∀ i ∈ F, |z i| ≤ 1)
    (hc : ∀ i ∈ F, (∑ j ∈ univ \ E, (A j i)^2) ≤ w^2) :
    ∃ v : Vertex n, ∀ j ∉ E, |∑ i ∈ F, A j i * (point v i - z i)| ≤ 72*w := by
  let y (i : Fin n) := if i ∈ F then z i else 0
  let B (j : Fin k) (i : Fin n) := if i ∈ F ∧ j ∉ E then A j i / w else 0
  have hy (i) : |y i| ≤ 1 := by
    by_cases h : i ∈ F
    · simpa only [y,ite_eq_left h] using hz i h
    · simp [y,h]
  have hB (i) : ∑ j, (B j i)^2 ≤ 1 := by
    by_cases h : i ∈ F
    · rw [← sum_subset (subset_univ (univ \ E)) (fun j _ hj => by
        have he : j ∈ E := by simpa using hj
        simp [B,he])]
      have hh := (div_le_one (sq_pos_of_pos hw)).mpr (hc i h)
      rw [sum_div] at hh
      refine le_trans (sum_le_sum fun j hj => le_of_eq ?_) hh
      simp [B,h,(mem_sdiff.mp hj).2,div_pow]
    · simp [B,h]
  obtain ⟨v,hv⟩ := linear72 B y hy hB
  refine ⟨v,fun j hj => ?_⟩
  have he : (∑ i, B j i * (point v i - y i)) =
      (∑ i ∈ F, A j i * (point v i - z i)) / w := by
    rw [← sum_subset (subset_univ F) (fun i _ hi => by simp [B,hi]),sum_div]
    exact sum_congr rfl fun i hi => by simp [B,y,hi,hj,div_mul_eq_mul_div]
  have hh := hv j
  rw [he,abs_div,abs_of_pos hw,div_le_iff₀ hw] at hh
  exact hh

namespace SecondInput
variable {s : FirstStep a b c l} {K : ℝ} (q : SecondInput s K)

theorem small (i : Fin n) (hi : i ∉ s.q.fixed) :
    |s.q.newPoint s.v i + q.u.w.D i| ≤ 1/10 := by
  rw [s.q.outside s.v i hi]
  have h : |s.q.z i| ≤ 1/72 := s.q.small i hi
  have h' : |q.u.w.D i| ≤ 1.04/18 := q.u.w.feasible i
  exact (abs_add_le _ _).trans ((add_le_add h h').trans (by norm_num))

theorem translated_score (j : Fin k) :
    score (a j) (b j) (s.q.newPoint s.v + q.u.w.D) / massFree (a j) s.q.fixed =
      eval s.d.test q.u.w.D j := by
  let m := massFree (a j) s.q.fixed
  have he (i) : a j i * q.u.w.D i / m = s.d.test.normal j i * q.u.w.D i := by
    change _ = onFace (a j) s.q.fixed i * _
    by_cases hi : i ∈ s.q.fixed
    · simp [q.pinned i hi]
    · simp [onFace,hi,m,div_mul_eq_mul_div]
  unfold eval
  change score _ _ _ / m = score (a j) (b j) (s.q.newPoint s.v) / m + _
  simp only [score,Pi.add_apply,mul_add,sum_add_distrib,sub_div,add_div,sum_div,he]
  ring

theorem sign (J : Finset (Fin n)) (hJ : s.q.fixed ⊆ J) :
    ∃ x : Space n, (∀ i ∈ s.q.fixed, x i = s.q.newPoint s.v i) ∧
      (∀ i ∈ J, |x i| = 1) ∧ (∀ i ∉ J, x i = s.q.newPoint s.v i + q.u.w.D i) ∧
      (∀ i ∉ J, |x i| ≤ 1/10) ∧
      (∀ j ∉ s.d.exceptional,
        |score (a j) (b j) x / massFree (a j) s.q.fixed - eval s.d.test q.u.w.D j| ≤
          (144*c.W₁ n k)*|s.d.test.value j|) := by
  let F := J \ s.q.fixed
  let z := s.q.newPoint s.v + q.u.w.D
  let d (j) := score (a j) (b j) (s.q.newPoint s.v)
  let A (j i) := a j i / d j
  have hw : 0 < 2*c.W₁ n k := by
    have := c.cw_pos
    have := c.ce_pos
    have := s.q.f.o.large.price_pos
    have := s.q.f.o.large.tp
    unfold Constants.W₁
    positivity
  have hz (i) (hi : i ∈ F) : |z i| ≤ 1 :=
    (q.small i (mem_sdiff.mp hi).2).trans (by norm_num)
  have hc (i) (hi : i ∈ F) : (∑ j ∈ univ \ s.d.exceptional, (A j i)^2) ≤ (2*c.W₁ n k)^2 := by
    simp only [A,d,div_pow,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
    exact s.q.signed_columns_sharp s.v s.rel i (mem_sdiff.mp hi).2
  obtain ⟨v,hv⟩ := round_fresh F s.d.exceptional A z hw hz hc
  let x (i) := if i ∈ F then point v i else z i
  have h₀ (i) (hi : i ∈ s.q.fixed) : x i = s.q.newPoint s.v i := by
    simp [x,F,z,hi,q.pinned i hi]
  have h₁ (i) (hi : i ∉ J) : x i = z i := by simp [x,F,hi]
  refine ⟨x,h₀,fun i hi => ?_,h₁,fun i hi => (h₁ i hi).symm ▸ q.small i
    (fun h => hi (hJ h)),fun j hj => ?_⟩
  · by_cases h : i ∈ s.q.fixed
    · rw [h₀ i h]
      exact s.q.pinned s.v i h
    · cases hv' : v i <;> simp [x,F,hi,h,point,hv']
  · have hd : d j ≠ 0 := abs_pos.mp (s.q.outside_sep hj s.rel)
    have he : (∑ i ∈ F, A j i * (point v i - z i)) =
        (score (a j) (b j) x - score (a j) (b j) z) / d j := by
      simp only [score,sub_sub_sub_cancel_right,← sum_sub_distrib,sum_div]
      rw [← sum_subset (subset_univ F) (fun i _ hi => by simp [x,hi])]
      exact sum_congr rfl fun i hi => by simp [A,x,hi,div_mul_eq_mul_div,mul_sub,sub_div]
    have hh := hv j hj
    rw [he,abs_div,div_le_iff₀ (abs_pos.mpr hd)] at hh
    rw [← q.translated_score,← sub_div,abs_div]
    change _ ≤ 144*c.W₁ n k*|d j / massFree (a j) s.q.fixed|
    rw [abs_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hh.trans_eq (by ring)) (abs_nonneg _)

end SecondInput
end Slicing.Manuscript
end
end

@[expose] public section

/-! # Prescribed deletions at the second restriction
Count the first fixed directions together with the two new prescribed lists.
-/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

def Constants.secondFactor (c : Constants) :=
  128*104/(2*((1.04:ℝ)/18)^2) + 167772160*2/c.cR*(17/1.04)

def Constants.secondTotal (c : Constants) :=
  c.firstTotal + c.secondFactor*(3/2)*c.C₀

namespace SecondInput
variable {s : FirstStep a b c l} {K : ℝ} (q : SecondInput s K)

def pins := s.q.fixed ∪ (q.u.w.large ∪ q.J₁)

theorem fresh_count :
    ((q.u.w.large ∪ q.J₁).card:ℝ) ≤ c.secondFactor*s.budget K/lam n k := by
  have hp := s.q.f.o.large.price_pos
  have hr := c.cR_pos
  have h₀ : (q.u.w.large.card:ℝ) ≤
      128*104/(2*((1.04:ℝ)/18)^2)*s.budget K/lam n k := by
    rw [le_div_iff₀ hp]
    have hu := q.u.count
    change 2*lam n k / 104 * ((q.u.w.large.card:ℝ) * ((1.04:ℝ)/18)^2) ≤ _ at hu
    linarith only [hu]
  have h : ((q.u.w.large ∪ q.J₁).card:ℝ) ≤
      (q.u.w.large.card:ℝ) + q.J₁.card := by exact_mod_cast card_union_le _ _
  refine h.trans ((add_le_add h₀ q.count).trans_eq ?_)
  rw [show s.d.test.p = 2*lam n k by rfl,Constants.secondFactor]
  field_simp

theorem pins_le (hK : K ≤ 100) : (q.pins.card:ℝ) ≤ c.secondTotal*k/lam n k := by
  have hb : s.budget K ≤ 3/2*(c.C₀*k) := by
    change s.q.f.o.budget/2 + K*(1/100)*s.q.f.o.budget ≤ 3/2*s.q.f.o.budget
    linarith only [mul_le_mul_of_nonneg_right hK s.q.f.o.budget_pos.le]
  have hp := s.q.f.o.large.price_pos
  have hr := c.cR_pos
  have hF : 0 ≤ c.secondFactor := by unfold Constants.secondFactor; positivity
  have h : (q.pins.card:ℝ) ≤ (s.q.fixed.card:ℝ) + (q.u.w.large ∪ q.J₁).card := by
    unfold pins
    exact_mod_cast card_union_le _ _
  refine h.trans ((add_le_add s.q.pins (q.fresh_count.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hF) hp.le))).trans_eq ?_)
  unfold Constants.secondTotal
  ring

theorem free (hK : K ≤ 100) (hs : c.secondTotal < slack n k) : q.pins ≠ univ := by
  have h := s.q.f.o.large
  have hpos : 0 < c.secondTotal := by
    have := c.ce_pos
    have := c.cw_pos
    have := c.cu_pos
    have := c.cR_pos
    have := c.δ_pos
    have := zero_lt_one.trans_le c.J_ge
    have := zero_lt_one.trans_le c.M_ge
    have := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1344) c.C₀_ge
    unfold Constants.secondTotal Constants.secondFactor Constants.firstTotal
      Constants.pinFactor Constants.initialFactor
    positivity
  have hh := (q.pins_le hK).trans_lt (budget_lt_dimension h.hn h.hk (H_pos h.lp h.tp) hpos hs)
  intro he
  simp [he] at hh

end SecondInput
end Slicing.Manuscript
end
end

@[expose] public section

/-! The relative tolerance for the ordinary rows of the second signing. -/
noncomputable section
namespace Slicing.Manuscript
open Filter

def Constants.secondTol (c : Constants) (n k : ℕ) :=
  (144*c.W₁ n k)*(1+2*c.M*T n^4)

theorem Large.secondTol_le {c : Constants} {n k : ℕ} (h : Large c n k)
    (hn : 7056 ≤ T n) (hc : 144*c.cw*c.ce*(1+2*c.M) ≤ T n) :
    c.secondTol n k ≤ 1/T n^15 := by
  have ht := h.tp
  have hl := h.lp
  have hs := h.sp
  have hm := zero_lt_one.trans_le c.M_ge
  have he := c.ce_pos
  have hw := c.cw_pos
  have htL : T n^21 ≤ Real.sqrt (L n) := by
    have hr := Real.sqrt_pos.mpr ht
    have h₁ : 84 ≤ Real.sqrt (T n) := Real.le_sqrt_of_sq_le (by linarith only [hn])
    have h₂ := Real.log_le_sub_one_of_pos hr
    rw [Real.log_sqrt ht.le] at h₂
    rw [← Real.log_le_log_iff (pow_pos ht _) (Real.sqrt_pos.mpr hl),
      Real.log_pow,Real.log_sqrt hl.le]
    change ((21:ℕ):ℝ)*Real.log (T n) ≤ T n/2
    push_cast
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hr.le,Real.sq_sqrt ht.le]
  have h₁ : Real.sqrt (T n^3) ≤ T n^2 := by
    refine Real.sqrt_le_iff.mpr ⟨sq_nonneg _,?_⟩
    rw [← pow_mul]
    exact pow_le_pow_right₀ h.T_ge (by decide)
  have h₂ : 1+2*c.M*T n^4 ≤ (1+2*c.M)*T n^4 := by
    rw [add_mul,one_mul]
    exact add_le_add_left (one_le_pow₀ h.T_ge) _
  have h₃ : 144*c.cw*c.ce*Real.sqrt (T n^3)*(1+2*c.M*T n^4)*T n^15 ≤
      Real.sqrt (L n)*T n*slack n k := by
    calc
      _ ≤ 144*c.cw*c.ce*T n^2*((1+2*c.M)*T n^4)*T n^15 := by gcongr
      _ = 144*c.cw*c.ce*(1+2*c.M)*T n^21 := by ring
      _ ≤ T n*Real.sqrt (L n) := by gcongr
      _ ≤ _ := by rw [mul_comm (T n)]; exact le_mul_of_one_le_right (by positivity) h.hs
  unfold Constants.secondTol Constants.W₁ lam H
  field_simp
  apply le_of_mul_le_mul_right _ ht
  linarith only [h₃]

theorem eventually_secondTol {d k : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hk : ∀ i, 0 < k i) (hD : Tendsto (fun i => deficit (d i) (k i)) atTop atTop)
    (c : Constants) :
    ∀ᶠ i in atTop, c.secondTol (d i) (k i) ≤ 1/T (d i)^15 := by
  have t := tendsto_T.comp hd
  filter_upwards [eventually_ready hd hk hD c 0, t.eventually (eventually_ge_atTop 7056),
    t.eventually (eventually_ge_atTop (144*c.cw*c.ce*(1+2*c.M)))] with i hr hn hc
  exact hr.large.secondTol_le hn hc

end Slicing.Manuscript
end
end

@[expose] public section

/-! # Joint budget on the next signed face -/
noncomputable section
namespace Slicing.Manuscript.SecondInput
open Finset RealMove StopLog Transfer
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K θ : ℝ} (q : SecondInput s K)
variable {x : Space n} {E I : Finset (Fin k)}

theorem rel_bound (hδ : c.secondTol n k ≤ 1/T n^15) (j : Fin k)
    (hg : s.d.test.eps*T n^15 ≤ |eval s.d.test q.u.w.D j|)
    (hv : |s.d.test.value j| ≤ (1+2*c.M*T n^4)*|eval s.d.test q.u.w.D j|)
    (hx : |score (a j) (b j) x / massFree (a j) s.q.fixed - eval s.d.test q.u.w.D j| ≤
          (144*c.W₁ n k)*|s.d.test.value j|) :
    |(score (a j) (b j) x / massFree (a j) s.q.fixed) / eval s.d.test q.u.w.D j-1| ≤
      1/T n^15 := by
  have ht := s.q.f.o.large.tp
  have hg' := (mul_pos s.d.test.eps_pos (pow_pos ht 15)).trans_le hg
  have hw : 0 ≤ 144*c.W₁ n k := by
    have := s.q.f.o.large.price_pos
    have := c.cw_pos
    have := c.ce_pos
    unfold Constants.W₁
    positivity
  rw [div_sub_one (abs_pos.mp hg'),abs_div,div_le_iff₀ hg']
  exact (hx.trans (mul_le_mul_of_nonneg_left hv hw)).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hδ hg'.le))

private theorem joint_calc {b C d e f g P Q t : ℝ} (hb : 0 ≤ b) (ht : 1 ≤ t)
    (hf : 0 < f) (hg : 0 < g) (he : 0 ≤ e) (hd : d ≤ b/2) (hp : 0 ≤ P)
    (hm : (16+f+g)*C*10 ≤ t) (hQ : Q ≤ t) (he' : e ≤ C*(b/t^3)) :
    (d-P/40)/(39/20) + b/10^14 + Q*e + 15*t*e + f*t*e + g*t*e ≤ b/2 := by
  have nt := zero_lt_one.trans_le ht
  have hh : (16+f+g)*t*e ≤ b/10 := by
    refine (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ (16+f+g)*t)).trans ?_
    field_simp
    have h : (16+f+g)*C*10 ≤ t^2 := hm.trans (le_self_pow₀ ht (by decide))
    linarith only [mul_le_mul_of_nonneg_right h hb]
  linarith only [hh,hb,mul_le_mul_of_nonneg_right hQ he,hd,hp]

theorem joint (hK : 0 ≤ K) (hc : c.cR ≤ 1/10^15)
    (hθ : 0 < θ) (hθ' : θ ≤ c.cR/1000)
    (hlog : Real.log (100/θ) ≤ T n)
    {C : ℝ} (hm : (16+c.Cf+c.Ch)*C*10 ≤ T n)
    (he : (E.card:ℝ) ≤ C*(s.budget K/T n^3))
    (hj : q.pins ≠ univ)
    (ho : q.Outgoing (q.faceChange x E (J:=q.pins) subset_union_left hj) θ) :
    (q.face q.pins x E).joint ≤ s.budget K/2 := by
  have h := q.beta (q.faceChange x E subset_union_left hj) hc hK hθ hθ' ho
  have hd : s.d.joint ≤ s.budget K/2 := by
    unfold FirstStep.budget
    linarith only [s.joint,mul_nonneg hK s.q.f.o.budget_pos.le]
  have ha : 0 ≤ s.d.test.ap :=
    div_nonneg (mul_nonneg (by norm_num) s.q.f.o.large.price_pos.le) (by norm_num)
  have hq := joint_calc (s.budget_pos hK).le s.q.f.o.large.T_ge
    (show 0 < c.Cf by linarith only [c.Cf_ge]) c.Ch_pos (Nat.cast_nonneg _) hd
    (mul_nonneg ha (sqLen_nonneg q.u.w.D)) hm hlog he
  exact (add_le_add (add_le_add h le_rfl) le_rfl).trans hq

end Slicing.Manuscript.SecondInput
end
end

@[expose] public section

/-! # Very small scores at the second optimizer

At height L¹² the diagonal cap is still available by the first step's
bound on cR. Every row has unit length before the next deletions. The
covariance in (33), with weight n⁻⁶, has trace at most n⁻⁵. This controls
each diagonal separately and avoids any further assumptions on columns.
-/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove Slicing.Frame
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

namespace Large
variable (h : Large c n k)
include h

theorem L_twelve_le : L n^12 ≤ (n:ℝ) := by
  rw [← Real.log_le_log_iff (pow_pos h.lp _) (Nat.cast_pos.mpr h.hn),Real.log_pow]
  change ((12:ℕ):ℝ)*T n ≤ L n
  push_cast
  refine le_trans ?_ h.T_cube
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (12:ℝ) ≤ 100^2).trans
    (pow_le_pow_left₀ (by norm_num) h.ht _)) h.tp.le

private theorem small_diagonal :
    (1/(n:ℝ)^6)*n ≤ ((1.04/18)/(L n^3)^6)^2/1024 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.hn
  have hl := h.lp
  have h₁ : (100:ℝ)^4 ≤ (n:ℝ)^2 := by
    rw [show 4=2*2 from rfl,pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (((pow_le_pow_left₀ (by norm_num) (h.ht.trans h.T_le) 2).trans
        (pow_le_pow_right₀ h.hl (by decide : 2 ≤ 12))).trans h.L_twelve_le) 2
  have h₂ : L n^36 ≤ (n:ℝ)^3 := by
    rw [show 36=12*3 from rfl,pow_mul]
    exact pow_le_pow_left₀ (by positivity) h.L_twelve_le 3
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  field_simp
  linarith only [h₃,show 0 ≤ (L n)^36 by positivity]

private theorem small_trace :
    1310720*(L n^3)^4*(2*lam n k)*(1/(n:ℝ)^6) ≤ 1/8 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.hn
  have hl := h.lp
  have hb : (100:ℝ) ≤ n :=
    (h.ht.trans h.T_le).trans ((le_self_pow₀ h.hl (by decide : 12 ≠ 0)).trans h.L_twelve_le)
  have hp : 20971520 ≤ (n:ℝ)^5 :=
    (by norm_num : (20971520:ℝ) ≤ 100^5).trans (pow_le_pow_left₀ (by norm_num) hb _)
  have hm : (L n^3)^4*lam n k ≤ n := (mul_le_of_le_one_right (by positivity)
    h.price_le).trans (by rw [← pow_mul]; exact h.L_twelve_le)
  field_simp
  linarith only [hm,mul_le_mul_of_nonneg_right hp hn.le]

theorem eps_fifteen : (1/(n:ℝ)^10)*T n^15 ≤ 1/(n:ℝ)^3 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.hn
  have hl := h.lp
  have hh : T n^15 ≤ (n:ℝ)^7 := by
    refine (pow_le_pow_left₀ h.tp.le h.T_le 15).trans ?_
    apply le_trans _ (pow_le_pow_left₀ (by positivity) h.L_twelve_le 7)
    rw [← pow_mul]
    exact pow_le_pow_right₀ h.hl (by decide)
  field_simp
  exact hh

end Large

namespace SecondInput
variable {s : FirstStep a b c l} {K : ℝ} (q : SecondInput s K)

def tiny : Finset (Fin k) :=
  univ.filter fun j => |eval s.d.test q.u.w.D j| ≤ 1/(n:ℝ)^3

private theorem small_cap : (s.d.test.rad / (L n^3)^2)^2 ≤ s.d.test.cap := by
  change ((1.04:ℝ)/18 / (L n^3)^2)^2 ≤ c.cR/4
  rw [div_pow,← pow_mul,← pow_mul]
  refine le_trans ?_ (div_le_div_of_nonneg_right s.cap (by norm_num : (0:ℝ) ≤ 4))
  rw [div_right_comm]
  have := s.q.f.o.large.lp
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

private theorem tiny_reg (j) (hj : j ∈ q.tiny) :
    regular s.d.test q.u.w.D j ≤ 2*(1/(n:ℝ)^6) := by
  have h := s.q.f.o.large
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.hn
  have hv := pow_le_pow_left₀ (abs_nonneg _) (mem_filter.mp hj).2 2
  rw [sq_abs,div_pow,one_pow,← pow_mul] at hv
  change (eval s.d.test q.u.w.D j)^2 + (1/(n:ℝ)^10)^2 ≤ _
  rw [div_pow,one_pow,← pow_mul]
  have he : 1/(n:ℝ)^(10*2) ≤ 1/(n:ℝ)^6 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn (by decide))
  linarith only [hv,he]

theorem few_tiny (hK : 0 ≤ K) :
    (q.tiny.card:ℝ) ≤ 659456*s.budget K/L n^12 := by
  have h := s.q.f.o.large
  have hl := h.lp
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.hn
  have hp : 0 < s.d.test.p := mul_pos (by norm_num) h.price_pos
  have hT : 100 ≤ L n^3 := (h.ht.trans h.T_le).trans (le_self_pow₀ h.hl (by decide))
  have hk : (k:ℝ) ≤ n := (le_div_self (Nat.cast_nonneg _) h.price_pos h.price_le).trans
    ((deletion_bound h.hk (H_pos h.lp h.tp) h.sp).trans (div_le_self hn.le h.hs))
  obtain ⟨S,hS,_,htrace,hlow⟩ := small_moment s.d.test q.u.w.D q.tiny
    (by positivity : 0 < 1/(n:ℝ)^6) (fun j _ => onFace_unit (s.q.face_mass_pos s.nonzero j))
    q.tiny_reg
  have hfeas : feasible (fun _ => (s.d.test.rad / (L n^3)^6)^2 / 1024) S := by
    refine ⟨hS,fun i => ?_⟩
    have hi : S i i ≤ S.trace := single_le_sum (f:=fun j => S j j)
      (fun _ _ => hS.diag_nonneg) (mem_univ i)
    have hcard : (q.tiny.card:ℝ) ≤ n := (Nat.cast_le.mpr (card_finset_fin_le _)).trans hk
    rw [htrace] at hi
    exact hi.trans ((mul_le_mul_of_nonneg_left hcard (by positivity)).trans h.small_diagonal)
  have hup : logGain s.d.test.normal (regular s.d.test q.u.w.D) S ≤
      128*(644*s.budget K)/(L n^3)^4 + 1310720*(L n^3)^4*s.d.test.p*S.trace := by
    apply gain_of_scalar_strip _ _ (reg_pos _ _) hfeas (by positivity) hp.le
    intro v hv
    have hap : s.d.test.ap = s.d.test.p/104 := rfl
    apply small_strip q.u.w hT (by norm_num [FirstSigned.d]) (by rw [hap]; positivity)
      (by rw [hap]; linarith) (s.budget_pos hK).le
      (q.u.delta.trans (s.admissible_budget hK)) q.u.norm (small_cap (s:=s))
    intro i
    have := s.d.test.rad_nn
    exact abs_le_of_sq_le_sq ((hv i).trans_eq (by ring)) (by positivity)
  rw [htrace] at hup
  have htr : 1310720*(L n^3)^4*s.d.test.p*(1/(n:ℝ)^6*(q.tiny.card:ℝ)) ≤
      (q.tiny.card:ℝ)/8 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h.small_trace (Nat.cast_nonneg _)).trans_eq (by ring)
  rw [← pow_mul (L n) 3 4,mul_div_assoc,mul_div_assoc] at hup
  rw [mul_div_assoc]
  rw [← pow_mul (L n) 3 4] at htr
  linarith only [hlow,hup,htr]

theorem few_tiny_T (hK : 0 ≤ K) :
    (q.tiny.card:ℝ) ≤ 659456*s.budget K/T n^3 := by
  have h := s.q.f.o.large
  have := s.budget_pos hK
  exact (q.few_tiny hK).trans (div_le_div_of_nonneg_left (by positivity)
    (pow_pos h.tp _) (h.T_cube.trans (le_self_pow₀ h.hl (by decide))))

end SecondInput
end Slicing.Manuscript
end
end

@[expose] public section

/-! # The second input before signing

On the complement of X both the original score and the regularizer
are controlled by the score at the real optimizer.
-/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

def Constants.secondMarks (c : Constants) :=
  4*c.firstMarks + 659456 + (104/c.cR + 4160)

namespace SecondInput
variable {s : FirstStep a b c l} {K : ℝ} (q : SecondInput s K)

def steep := univ.filter fun j =>
  (c.M*T n^4)^2 ≤ (response s.d.test q.u.w.D j)^2 / regular s.d.test q.u.w.D j

def X := s.d.exceptional ∪ q.tiny ∪ q.steep

theorem exceptional_sub : s.d.exceptional ⊆ q.X := subset_union_left.trans subset_union_left

theorem steep_count (hK : 0 ≤ K) :
    (q.steep.card:ℝ) ≤ (104/c.cR+4160) * (s.budget K/T n^3) := by
  let m := c.M*T n^4
  have ht := s.q.f.o.large.tp
  have hm : 1 ≤ m := s.q.f.m_ge
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have hb := s.budget_pos hK
  have hp : 0 < s.d.test.p := mul_pos (by norm_num) s.q.f.o.large.price_pos
  have hap : s.d.test.ap = s.d.test.p/104 := rfl
  have hu := Real.sqrt_pos.mpr c.cR_pos
  have hu' : Real.sqrt c.cR ≤ 1/8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,c.cR_le.trans (by norm_num)⟩
  have hc : (Real.sqrt c.cR*s.d.test.rad)^2 ≤ s.d.test.cap := by
    rw [mul_pow,Real.sq_sqrt c.cR_pos.le]
    change c.cR * _ ≤ c.cR / 4
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by norm_num [FirstSigned.d]) c.cR_pos.le
  have htail := radial_tail_precise q.u.w (by norm_num [FirstSigned.d])
    (by rw [hap]; positivity) (by rw [hap]; linarith) hb.le
    (q.u.delta.trans (s.admissible_budget hK)) q.u.norm hu hu' hc hm
  rw [Real.sq_sqrt c.cR_pos.le] at htail
  let v (j) := Real.log (1+(response s.d.test q.u.w.D j)^2 / regular s.d.test q.u.w.D j / m^2)
  have hlo (j) (hj : j ∈ q.steep) : 1/2 ≤ v j := by
    have h := (one_le_div (sq_pos_of_pos hm')).mpr
      (show m^2 ≤ (response s.d.test q.u.w.D j)^2 / regular s.d.test q.u.w.D j from
        (mem_filter.mp hj).2)
    have h' := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    exact le_trans (by linarith : (1:ℝ)/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) (by linarith))
  have hsub : (∑ j ∈ q.steep, v j) ≤ ∑ j, v j := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    exact Real.log_nonneg (le_add_of_nonneg_right (div_nonneg
      (div_nonneg (sq_nonneg _) (reg_pos _ _ _).le) (sq_nonneg _)))
  have h := (sum_le_sum hlo).trans (hsub.trans htail)
  rw [sum_const,nsmul_eq_mul] at h
  have he := q.u.energy
  rw [hap] at he
  have h₁ : (q.steep.card:ℝ) ≤ (104/c.cR+4160) * (s.budget K/m) := by
    rw [← mul_div_assoc,le_div_iff₀ hm']
    rw [le_div_iff₀ hm'] at h
    rw [div_eq_mul_inv 52 c.cR] at h
    rw [div_eq_mul_inv 104 c.cR]
    linarith only [he,h]
  have h₂ : T n^3 ≤ m := (pow_le_pow_right₀ s.q.f.o.large.T_ge (by decide : 3 ≤ 4)).trans
    (le_mul_of_one_le_left (by positivity) c.M_ge)
  have := c.cR_pos
  exact h₁.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hb.le (pow_pos ht _) h₂) (by positivity))

theorem X_count (hK : 0 ≤ K)
    (hE : (s.d.exceptional.card:ℝ) ≤ 2*c.firstMarks*(s.q.f.o.budget/T n^3)) :
    (q.X.card:ℝ) ≤ c.secondMarks*(s.budget K/T n^3) := by
  have hc : 0 ≤ c.firstMarks := by
    have := c.cR_pos
    unfold Constants.firstMarks Constants.markFactor
    positivity
  have hb : s.q.f.o.budget ≤ 2*s.budget K := by
    unfold FirstStep.budget
    linarith only [mul_nonneg hK s.q.f.o.budget_pos.le]
  have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb
      (pow_pos s.q.f.o.large.tp 3).le) (show 0 ≤ 2*c.firstMarks by positivity)
  rw [mul_div_assoc] at hh
  have hu (A B : Finset (Fin k)) : ((A ∪ B).card:ℝ) ≤ A.card + (B.card:ℝ) :=
    by exact_mod_cast card_union_le A B
  have ht := q.few_tiny_T hK
  rw [mul_div_assoc] at ht
  refine (hu _ _).trans ((add_le_add (hu _ _) le_rfl).trans ?_)
  unfold Constants.secondMarks
  linarith only [hE,hh,ht,q.steep_count hK]

theorem X_count_ready (hK : 0 ≤ K) (hr : Ready c l n k) :
    (q.X.card:ℝ) ≤ c.secondMarks*(s.budget K/T n^3) := by
  refine q.X_count hK ?_
  exact s.eq61.2.trans ((mul_le_mul_of_nonneg_left (s.mark_decay hr.hs' hr.hc hr.hu)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_assoc _ _ _).symm)

theorem regular_rows (j : Fin k) (hj : j ∉ q.X) :
    |s.d.test.value j| ≤ (1+2*c.M*T n^4)*|eval s.d.test q.u.w.D j| ∧
    s.d.test.eps*T n^15 ≤ |eval s.d.test q.u.w.D j| := by
  let m := c.M*T n^4
  let g := eval s.d.test q.u.w.D j
  let r := response s.d.test q.u.w.D j
  have ht : j ∉ q.tiny := fun h => hj (mem_union_left _ (mem_union_right _ h))
  have hs : j ∉ q.steep := fun h => hj (mem_union_right _ h)
  have he : s.d.test.eps*T n^15 ≤ |g| := s.q.f.o.large.eps_fifteen.trans
    (le_of_not_ge fun h => ht (mem_filter.mpr ⟨mem_univ _, h⟩))
  refine ⟨?_,he⟩
  have hε := (le_mul_of_one_le_right s.d.test.eps_pos.le
    (one_le_pow₀ s.q.f.o.large.T_ge (n:=15))).trans he
  have hr : r^2 ≤ m^2 * (g^2+s.d.test.eps^2) := (div_le_iff₀ (reg_pos s.d.test q.u.w.D j)).mp
    (le_of_not_ge fun h => hs (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hm : 0 < m := zero_lt_one.trans_le s.q.f.m_ge
  have hsq := pow_le_pow_left₀ s.d.test.eps_pos.le hε 2
  rw [sq_abs] at hsq
  have hb : |r| ≤ 2*m*|g| := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs]
    linarith only [hr,mul_le_mul_of_nonneg_left hsq (sq_nonneg m),
      mul_nonneg (sq_nonneg m) (sq_nonneg g)]
  have hg : s.d.test.value j = g-r := (add_sub_cancel_right _ r).symm
  rw [hg]
  refine (abs_sub _ _).trans ?_
  change |g| + |r| ≤ (1+2*c.M*T n^4)*|g|
  unfold m at hb
  linarith only [hb]

end SecondInput
end Slicing.Manuscript
end
end

@[expose] public section

/-! # A second signed restriction with a single outgoing allowance -/
noncomputable section
namespace Slicing.Manuscript
open Finset Filter RealMove StopLog Transfer
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

def Constants.secondCut (c : Constants) := c.cR/1000
def Constants.secondCount (c : Constants) := c.secondMarks + 671088640

structure SecondReady (c : Constants) (l n k : ℕ) : Prop where
  first : Ready c l n k
  slack_gt : c.secondTotal < slack n k
  hM : 10^11*c.M^2 ≤ T n
  tol : c.secondTol n k ≤ 1/T n^15
  cut : 1/T n^15 ≤ c.secondCut
  log : Real.log (100/c.secondCut) ≤ T n
  count : (16+c.Cf+c.Ch)*c.secondCount*10 ≤ T n

theorem eventually_second {d k : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hk : ∀ i, 0 < k i) (hD : Tendsto (fun i => deficit (d i) (k i)) atTop atTop)
    (c : Constants) (l : ℕ) : ∀ᶠ i in atTop, SecondReady c l (d i) (k i) := by
  have h := tendsto_T.comp hd
  filter_upwards [eventually_ready hd hk hD c l,
    (slack_grows hd hD).eventually (eventually_gt_atTop c.secondTotal),
    h.eventually (eventually_ge_atTop (10^11*c.M^2)),eventually_secondTol hd hk hD c,
    h.eventually (eventually_ge_atTop (1/c.secondCut)),
    h.eventually (eventually_ge_atTop (Real.log (100/c.secondCut))),
    h.eventually (eventually_ge_atTop ((16+c.Cf+c.Ch)*c.secondCount*10))]
    with i h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hp : 0 < c.secondCut := div_pos c.cR_pos (by norm_num)
  refine ⟨h₁,h₂,h₃,h₄,?_,h₆,h₇⟩
  rw [div_le_iff₀ (pow_pos h₁.large.tp 15)]
  exact (div_le_iff₀' hp).mp (h₅.trans (le_self_pow₀ h₁.large.T_ge (by decide)))

variable {s : FirstStep a b c l} {K : ℝ}
structure SecondSigned (q : SecondInput s K) where
  x : Space n
  old : ∀ i ∈ s.q.fixed, x i = s.q.newPoint s.v i
  pinned : ∀ i ∈ q.pins, |x i| = 1
  outside : ∀ i ∉ q.pins, x i = s.q.newPoint s.v i + q.u.w.D i
  small : ∀ i ∉ q.pins, |x i| ≤ 1/10
  free : q.pins ≠ univ
  I : Finset (Fin k)
  E : Finset (Fin k)
  sub : I ⊆ E
  count : (E.card:ℝ) ≤ c.secondCount*(s.budget K/T n^3)
  frame : ∀ v : Space n, (∀ i ∈ q.u.w.large ∪ q.J₁, v i = 0) →
      (∑ j ∈ univ \ I, (response s.d.test v j)^2 / regular s.d.test q.u.w.D j) ≤
      36*phaseOneFactor 1.04 false (c.M*T n^4)*(c.M*T n^4)*s.d.test.p*sqLen v
  rel : ∀ j ∉ E, |(score (a j) (b j) x / massFree (a j) s.q.fixed) /
    eval s.d.test q.u.w.D j - 1| ≤ 1/T n^15
  floor : ∀ j ∉ E, s.d.test.eps*T n^15 ≤ |eval s.d.test q.u.w.D j|
  joint : (q.face q.pins x E).joint ≤ s.budget K/2


set_option maxHeartbeats 800000 in
theorem second_signed (q : SecondInput s K) (hK : 0 ≤ K) (hK' : K ≤ 100)
    (hc : c.cR ≤ 1/10^15) (hr : SecondReady c l n k) : Nonempty (SecondSigned q) := by
  have h := s.q.f.o.large
  have hp := h.tp
  have hb := s.budget_pos hK
  have hj := q.free hK' hr.slack_gt
  have hs : s.q.fixed ⊆ q.pins := subset_union_left
  have hpins : q.u.w.large ∪ q.J₁ ⊆ q.pins := subset_union_right
  obtain ⟨x,old,pin,out,sm,hx⟩ := q.sign q.pins hs
  obtain ⟨I,hI,hf⟩ := q.levels _ (endpoint_mem _)
  let E := q.X ∪ I
  have he : (E.card:ℝ) ≤ c.secondCount*(s.budget K/T n^3) := by
    have ht : T n^3 ≤ c.M*T n^4 :=
      (pow_le_pow_right₀ h.T_ge (by decide : 3 ≤ 4)).trans
        (le_mul_of_one_le_left (by positivity) c.M_ge)
    rw [Constants.secondCount,add_mul]
    have hcard : (E.card:ℝ) ≤ (q.X.card:ℝ)+I.card := by exact_mod_cast card_union_le q.X I
    refine hcard.trans (add_le_add (q.X_count_ready hK hr.first) (hI.trans ?_))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) ht
  have nx (j) (hj : j ∉ E) : j ∉ q.X := fun h => hj (mem_union_left _ h)
  have hg (j) (hj : j ∉ E) := (q.regular_rows j (nx j hj)).2
  have hrel (j) (hj : j ∉ E) := q.rel_bound hr.tol j (hg j hj) (q.regular_rows j (nx j hj)).1
    (hx j (fun h => nx j hj (q.exceptional_sub h)))
  refine ⟨⟨x,old,pin,out,sm,hj,I,E,subset_union_right,he,hf,hrel,hg,?_⟩⟩
  apply q.joint hK hc (div_pos c.cR_pos (by norm_num) : 0 < c.secondCut) le_rfl
    hr.log hr.count he hj
  apply q.outgoing_face x E hs hj (subset_union_left.trans hpins)
  apply q.control _ hr.hM hr.cut hpins subset_union_right hf _ hg
  intro j hh
  rw [q.after_face]
  exact hrel j hh

end Slicing.Manuscript
end
end

@[expose] public section

/-! The largest height in (31), tested on a coordinate vector,
bounds each free column of the second signed face. -/
noncomputable section
namespace Slicing.Manuscript.SecondInput
open Finset RealMove StopLog
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K : ℝ} (q : SecondInput s K)
variable {x : Space n} {E I : Finset (Fin k)}

private theorem after_div {A y g e m H : ℝ} (hm : 0 < m) (he : 0 < e)
    (hH : 2 ≤ H) (hg : e*H ≤ |g|) (hr : |(y/m)/g-1| ≤ 1/H) :
    A^2/y^2 ≤ 8*((A/m)^2/(g^2+e^2)) := by
  have H1 : 1 ≤ H := by linarith only [hH]
  have he' := (le_mul_of_one_le_right he.le H1).trans hg
  have hg' := he.trans_le he'
  have hh := abs_le.mp (hr.trans (one_div_le_one_div_of_le (by norm_num) hH))
  have hy : 1/2 ≤ |(y/m)/g| :=
    (show (1:ℝ)/2 ≤ (y/m)/g by linarith only [hh.1]).trans (le_abs_self _)
  rw [abs_div,le_div_iff₀ hg'] at hy
  have ht : 0 < |y/m| := (mul_pos (by norm_num) hg').trans_le hy
  have hs := pow_le_pow_left₀ (by positivity) hy 2
  rw [mul_pow,sq_abs,sq_abs] at hs
  have he2 : e^2 ≤ g^2 := sq_le_sq.mpr ((abs_of_pos he).trans_le he')
  have hb : g^2+e^2 ≤ 8*(y/m)^2 := by linarith only [hs,he2]
  rw [← div_pow,← div_div_div_cancel_right₀ hm.ne' A y,div_pow,← mul_div_assoc,
    div_le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp ht)) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by ring)

private theorem height_bound (h : Large c n k) (hM : 10^11*c.M^2 ≤ T n) :
    8*(36*phaseOneFactor 1.04 false (c.M*T n^4)*(c.M*T n^4)*(2*lam n k)) ≤
      c.C*eta2 n k := by
  have ht := h.tp
  have hl := h.lp
  have hs := h.sp
  have hp := h.price_pos
  have hM2 := one_le_pow₀ c.M_ge (n:=2)
  have htL : T n^10 ≤ Real.sqrt (L n) := by
    have hr := Real.sqrt_pos.mpr ht
    have h₁ : 40 ≤ Real.sqrt (T n) := Real.le_sqrt_of_sq_le (by linarith only [hM,hM2])
    have h₂ := Real.log_le_sub_one_of_pos hr
    rw [Real.log_sqrt ht.le] at h₂
    rw [← Real.log_le_log_iff (pow_pos ht _) (Real.sqrt_pos.mpr hl),
      Real.log_pow,Real.log_sqrt hl.le]
    change ((10:ℕ):ℝ)*Real.log (T n) ≤ T n/2
    push_cast
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hr.le,Real.sq_sqrt ht.le]
  have hst : slack n k ≤ T n :=
    (le_self_pow₀ h.hs (by decide : (8:ℕ) ≠ 0)).trans (slack_eight ht.le)
  have h₁ : T n^9*lam n k ≤ eta2 n k := by
    unfold lam H eta2
    field_simp
    exact (mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ T n^9)).trans htL
  have hm : 1 ≤ c.M*T n^4 := one_le_mul_of_one_le_of_one_le c.M_ge (one_le_pow₀ h.T_ge)
  have hf : phaseOneFactor 1.04 false (c.M*T n^4) ≤ 1.04*(c.M*T n^4) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hm (by norm_num)) (by norm_num)
  have hm' := zero_lt_one.trans_le hm
  have h₂ : 8*36*1.04*2*c.M^2 ≤ T n := by linarith only [hM,hM2]
  calc
    _ ≤ 8*(36*(1.04*(c.M*T n^4))*(c.M*T n^4)*(2*lam n k)) := by gcongr
    _ = (8*36*1.04*2*c.M^2)*(T n^8*lam n k) := by ring
    _ ≤ T n*(T n^8*lam n k) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = T n^9*lam n k := by ring
    _ ≤ _ := h₁.trans (le_mul_of_one_le_left (by unfold eta2; positivity) c.C_ge)

theorem columns (hM : 10^11*c.M^2 ≤ T n) (hI : I ⊆ E)
    (hf : ∀ v : Space n, (∀ i ∈ q.u.w.large ∪ q.J₁, v i = 0) →
      (∑ j ∈ univ \ I, (response s.d.test v j)^2 / regular s.d.test q.u.w.D j) ≤
      36*phaseOneFactor 1.04 false (c.M*T n^4)*(c.M*T n^4)*s.d.test.p*sqLen v)
    (hg : ∀ j ∉ E, s.d.test.eps*T n^15 ≤ |eval s.d.test q.u.w.D j|)
    (hr : ∀ j ∉ E, |(score (a j) (b j) x / massFree (a j) s.q.fixed) /
                    eval s.d.test q.u.w.D j - 1| ≤ 1/T n^15)
    (i : Fin n) (hi : i ∉ q.pins) :
    (∑ j ∈ univ \ E, (a j i)^2 / (score (a j) (b j) x)^2) ≤ c.C*eta2 n k := by
  have h := s.q.f.o.large
  have hu : i ∉ s.q.fixed := fun e => hi (mem_union_left _ e)
  let v : Space n := fun t => if t = i then 1 else 0
  have hv : ∀ t ∈ q.u.w.large ∪ q.J₁, v t = 0 := by
    intro t ht
    have hne : t ≠ i := fun he => hi (mem_union_right _ (he ▸ ht))
    exact ite_eq_right hne
  have hv1 : sqLen v = 1 := by simp [sqLen,v,ite_pow]
  have hv2 (j) : response s.d.test v j = a j i / massFree (a j) s.q.fixed := by
    have hv3 : response s.d.test v j = s.d.test.normal j i := by
      simp [response,v]
    rw [hv3]
    change onFace (a j) s.q.fixed i = _
    exact ite_eq_right hu
  have h₂ : 2 ≤ T n^15 := (le_trans (by norm_num : (2:ℝ) ≤ 100) h.ht).trans
    (le_self_pow₀ h.T_ge (by decide))
  have hs : univ \ E ⊆ univ \ I := sdiff_subset_sdiff Subset.rfl hI
  have ho := (sum_le_sum_of_subset_of_nonneg hs
    (fun j _ _ => div_nonneg (sq_nonneg _) (reg_pos _ _ _).le)).trans (hf v hv)
  rw [hv1,mul_one] at ho
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ho (by norm_num : (0:ℝ) ≤ 8)).trans
    (height_bound h hM))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [hv2]
  have hj' := (mem_sdiff.mp hj).2
  exact after_div (s.q.face_mass_pos s.nonzero j) s.d.test.eps_pos h₂ (hg j hj') (hr j hj')

end Slicing.Manuscript.SecondInput
end
end

@[expose] public section

/-! # Prescribed deletions at each of the three runs on page 38

Keep pE and pB as single products to use (75) directly. The estimates
on J₀ come from the radial threshold. In the two runs of phase one a
separate term allows for the level-one frame at the restart. -/
noncomputable section
namespace Slicing.Manuscript.Deletion
open Finset

variable {K L T Z lam : ℝ}

/-- The large coordinates have magnitude greater than r/8, where
r = d Λ/(9p). Here e = ‖D‖². -/
theorem radial_count {p d lam' e j : ℝ} (hp : 0 < p)
    (h : j*(d*lam'/(9*p))^2 ≤ 64*e) :
    j*(d^2*lam'^2) ≤ 5184*p*(p*e) := by
  rw [div_pow,mul_pow,(show j * (d ^ 2 * lam' ^ 2 / (9 * p) ^ 2) =
    j * (d ^ 2 * lam' ^ 2) / (9 * p) ^ 2 by ring),div_le_iff₀ (by positivity)] at h
  linarith only [h]

theorem first_geometric (m : ℕ) : (∑ i ∈ range m, 1 / ((26/25:ℝ)^i)) ≤ 26 := by
  have h (i : ℕ) : 1 / ((26/25:ℝ)^i) =
      -(26 / ((26/25:ℝ)^(i+1))) - -(26 / ((26/25:ℝ)^i)) := by
    rw [pow_succ]
    field_simp
    ring
  simp_rw [h]
  rw [sum_range_sub (fun i => -(26 / ((26/25:ℝ)^i))),pow_zero,div_one]
  have he : 0 ≤ 26 / ((26/25:ℝ)^m) := by positivity
  linarith

structure PhaseOne (K T Z lam : ℝ) where
  m : ℕ
  scale : ℝ
  a : ℕ → ℝ
  d : ℕ → ℝ
  d₀ : ℕ → ℝ
  pE : ℕ → ℝ
  pB : ℕ → ℝ
  j₀ : ℕ → ℝ
  j₁ : ℕ → ℝ
  extra : ℝ
  extra_nn : 0 ≤ extra
  extra_bound : extra * scale^2 ≤ K*(K*Z)
  runs : (scale = lam ∧ ∀ i < m, d₀ i = (26/25:ℝ)^i) ∨
    (lam*T^3 ≤ scale ∧ (m:ℝ) ≤ K*T)
  coeff : ∀ i < m, 1 ≤ d i ∧ 1 ≤ d₀ i ∧ 1/(100*d i) ≤ a i
  move : ∀ i < m, 0 ≤ pE i
  eq75 : (∑ i ∈ range m, a i * pE i) ≤ K*Z
  budget : ∀ i < m, pB i ≤ K*Z
  nonnegative : ∀ i < m, 0 ≤ j₀ i ∧ 0 ≤ j₁ i
  large : ∀ i < m, j₀ i * (d i ^ 2 * scale^2) ≤ 5184 * pE i
  eq31 : ∀ i < m, j₁ i * scale^2 ≤ K * pB i / d₀ i

namespace PhaseOne
variable (u : PhaseOne K T Z lam)

def total := (∑ i ∈ range u.m, (u.j₀ i + u.j₁ i)) + u.extra

theorem scale_ge (ht : 1 ≤ T) (hp : 0 < lam) : lam ≤ u.scale := by
  rcases u.runs with h|h
  · exact h.1.ge
  · exact (le_mul_of_one_le_right hp.le (one_le_pow₀ ht)).trans h.1

/-- The first run has a geometric sum at most 26. In the second run
the larger initial price compensates the full length O(T). -/
theorem frame_sum (hk : 0 ≤ K) (ht : 1 ≤ T) (hp : 0 < lam) :
    (∑ i ∈ range u.m, 1/u.d₀ i) * lam^2 ≤ (26+K) * u.scale^2 := by
  rcases u.runs with h|h
  · have hsum : (∑ i ∈ range u.m, 1/u.d₀ i) ≤ 26 := by
      apply le_trans _ (first_geometric u.m)
      exact (sum_congr rfl fun i hi => by rw [h.2 i (mem_range.mp hi)]).le
    exact (mul_le_mul_of_nonneg_right hsum (sq_nonneg _)).trans
      (by rw [h.1]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk) (sq_nonneg _))
  have ht' := zero_lt_one.trans_le ht
  have hs : (∑ i ∈ range u.m, 1/u.d₀ i) ≤ K*T := by
    apply le_trans _ h.2
    calc
      _ ≤ ∑ _i ∈ range u.m, (1:ℝ) := by
        apply sum_le_sum
        intro i hi
        have he := (u.coeff i (mem_range.mp hi)).2.1
        exact (div_le_one (zero_lt_one.trans_le he)).mpr he
      _ = _ := by simp
  calc
    _ ≤ K*T*lam^2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ ≤ K*T^6*lam^2 := by gcongr; exact le_self_pow₀ ht (by decide)
    _ = K*(lam*T^3)^2 := by ring
    _ ≤ (26+K)*u.scale^2 := mul_le_mul (by linarith) (pow_le_pow_left₀
      (by positivity) h.1 2) (sq_nonneg _) (by positivity)

theorem total_bound (hk : 0 ≤ K) (ht : 1 ≤ T) (hz : 0 ≤ Z) (hp : 0 < lam) :
    u.total * lam^2 ≤ (518400*K + (27+K)*K^2)*Z := by
  have hscale := u.scale_ge ht hp
  have hs : 0 < u.scale := hp.trans_le hscale
  have hsq := pow_le_pow_left₀ hp.le hscale 2
  have h₀ : (∑ i ∈ range u.m, u.j₀ i)*lam^2 ≤ 518400*(K*Z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left u.eq75 (by norm_num : (0:ℝ) ≤ 518400))
    rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro i hi
    have hh := mem_range.mp hi
    obtain ⟨h₁,_,ha⟩ := u.coeff i hh
    have hd := zero_lt_one.trans_le h₁
    have hnn : 0 ≤ u.a i := (by positivity : 0 ≤ 1/(100*u.d i)).trans ha
    have h₂ : 1 ≤ 100*u.a i*(u.d i)^2 := by
      have h₃ := (div_le_iff₀ (by positivity : 0 < 100*u.d i)).mp ha
      linarith only [mul_le_mul_of_nonneg_right h₃ hd.le,h₁]
    have hn := (u.nonnegative i hh).1
    calc
      _ ≤ u.j₀ i*u.scale^2 := mul_le_mul_of_nonneg_left hsq hn
      _ ≤ (100*u.a i*u.d i^2)*(u.j₀ i*u.scale^2) :=
        le_mul_of_one_le_left (by positivity) h₂
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left (u.large i hh) hnn]
  have h₁ : (∑ i ∈ range u.m, u.j₁ i)*lam^2 ≤ (26+K)*(K*(K*Z)) := by
    have hi : (∑ i ∈ range u.m, u.j₁ i)*u.scale^2 ≤
        (∑ i ∈ range u.m, 1/u.d₀ i)*(K*(K*Z)) := by
      rw [sum_mul,sum_mul]
      apply sum_le_sum
      intro i hi
      have h := mem_range.mp hi
      refine (u.eq31 i h).trans ?_
      rw [one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (u.budget i h) hk)
        (zero_le_one.trans (u.coeff i h).2.1)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
    linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg lam),
      mul_le_mul_of_nonneg_right (u.frame_sum hk ht hp) (by positivity : 0 ≤ K*(K*Z))]
  have hex := (mul_le_mul_of_nonneg_left hsq u.extra_nn).trans u.extra_bound
  rw [total,sum_add_distrib]
  linarith only [h₀,h₁,hex]

end PhaseOne

structure PhaseTwo (K L T Z : ℝ) where
  m : ℕ
  depth : (m:ℝ) ≤ K*L
  scale : ℕ → ℝ
  a : ℕ → ℝ
  pE : ℕ → ℝ
  pB : ℕ → ℝ
  j₀ : ℕ → ℝ
  j₁ : ℕ → ℝ
  start : ∀ i < m, L^200 ≤ scale i
  coeff : ∀ i < m, 1/L ≤ a i
  move : ∀ i < m, 0 ≤ pE i
  eq75 : (∑ i ∈ range m, a i * pE i) ≤ K*Z
  budget : ∀ i < m, pB i ≤ K*Z
  nonnegative : ∀ i < m, 0 ≤ j₀ i ∧ 0 ≤ j₁ i
  large : ∀ i < m, j₀ i * scale i^2 ≤ 5184 * pE i
  eq31 : ∀ i < m, j₁ i * scale i^2 ≤ K*T^3*pB i

namespace PhaseTwo
variable (u : PhaseTwo K L T Z)

def total := ∑ i ∈ range u.m, (u.j₀ i + u.j₁ i)

theorem total_bound (hk : 0 ≤ K) (hl : 1 ≤ L) (ht : 1 ≤ T)
    (htl : T ≤ L) (hz : 0 ≤ Z) :
    u.total ≤ (5184*K + K^3)*(L*T^2)*Z := by
  have hl' := zero_lt_one.trans_le hl
  have ht' := zero_lt_one.trans_le ht
  have hs (i : ℕ) (hi : i < u.m) : T ≤ u.scale i ^ 2 := by
    have h : L ≤ u.scale i := (le_self_pow₀ hl (by decide)).trans (u.start i hi)
    exact (htl.trans h).trans (le_self_pow₀ (hl.trans h) (by decide))
  have h₀ : (∑ i ∈ range u.m, u.j₀ i) ≤ 5184*L*(K*Z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left u.eq75 (by positivity : 0 ≤ 5184*L))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    have ha := (div_le_iff₀ hl').mp (u.coeff i h)
    have hj := (le_mul_of_one_le_right (u.nonnegative i h).1
      (ht.trans (hs i h))).trans (u.large i h)
    linarith only [hj,mul_le_mul_of_nonneg_right ha (u.move i h)]
  have h₁ : (∑ i ∈ range u.m, u.j₁ i) ≤ K*L*(K*T^2*(K*Z)) := by
    calc
      _ ≤ ∑ _i ∈ range u.m, K*T^2*(K*Z) := by
        apply sum_le_sum
        intro i hi
        have h := mem_range.mp hi
        apply le_of_mul_le_mul_right _ ht'
        have hj := (mul_le_mul_of_nonneg_left (hs i h) (u.nonnegative i h).2).trans (u.eq31 i h)
        linarith only [hj,mul_le_mul_of_nonneg_left (u.budget i h) (by positivity : 0 ≤ K*T^3)]
      _ ≤ _ := by rw [sum_const,card_range,nsmul_eq_mul]; gcongr; exact u.depth
  rw [total,sum_add_distrib]
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left (one_le_pow₀ ht (n:=2))
    (by positivity : 0 ≤ K*L*Z)]

end PhaseTwo
end Slicing.Manuscript.Deletion
end
end

@[expose] public section

/-! # The prescribed, early ordinary, moving, and stopped deletions of §15

K includes the reciprocal absolute constants of the squared column caps.
Every inequality is on the current prefix, so the last preparation need not
be signed. -/
noncomputable section
namespace Slicing.Manuscript
open Finset Deletion

structure PreliminaryData (n k : ℕ) (C Z prescribed : ℝ) where
  K : ℝ
  hk : 0 ≤ K
  hl : 1 ≤ L n
  ht : 1 ≤ T n
  hs : 1 ≤ slack n k
  hz : 0 ≤ Z
  first : PhaseOne K (T n) Z (lam n k)
  second : PhaseOne K (T n) Z (lam n k)
  finalPhase : PhaseTwo K (L n) (T n) Z
  ordinary : ℝ
  moving : ℝ
  stopped : ℝ
  assignments : ℝ
  marked : ℝ
  total : prescribed ≤ first.total + second.total + finalPhase.total + ordinary + moving + stopped
  early_mass : assignments ≤ K * (T n)^2 * Z
  early_test : ordinary * W1sq n k ≤ K * assignments
  initial : k * lam n k ≤ Z
  marks : marked ≤ K * Z
  moving_test : moving * ((lam n k)^2*T n) ≤ K*T n*(k*lam n k + marked)
  stopped_test : stopped / ((L n)^2*T n) ≤ K*(Z/(L n)^34)
  phase_one_scale : 2*(518400*K + (27+K)*K^2) + K^2 + K*(1+K) ≤ C
  phase_two_scale : (5184*K + K^3) + K ≤ C

variable {n k : ℕ} {C Z prescribed : ℝ}

namespace PreliminaryData
variable (u : PreliminaryData n k C Z prescribed)
include u

theorem lam_pos : 0 < lam n k := one_div_pos.mpr (mul_pos
  (H_pos (zero_lt_one.trans_le u.hl) (zero_lt_one.trans_le u.ht)) (zero_lt_one.trans_le u.hs))

theorem ordinary_le : u.ordinary * lam n k ^ 2 ≤ u.K^2*Z := by
  have ht := zero_lt_one.trans_le u.ht
  have hm := u.early_test.trans (mul_le_mul_of_nonneg_left u.early_mass u.hk)
  rw [W1sq] at hm
  apply le_of_mul_le_mul_right _ (pow_pos ht 3)
  linarith only [hm,mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ u.ht (by decide : (2:ℕ) ≤ 3)) (mul_nonneg (sq_nonneg u.K) u.hz)]

theorem moving_le : u.moving * lam n k ^ 2 ≤ u.K*(1+u.K)*Z := by
  have ht := zero_lt_one.trans_le u.ht
  apply le_of_mul_le_mul_right _ ht
  have h := add_le_add u.initial u.marks
  linarith only [u.moving_test,mul_le_mul_of_nonneg_left h (mul_nonneg u.hk ht.le)]

theorem stopped_le : u.stopped ≤ u.K*(L n*T n^2)*Z := by
  have ht := zero_lt_one.trans_le u.ht
  have hl := zero_lt_one.trans_le u.hl
  have hk := u.hk
  have hz := u.hz
  have hh := (div_le_iff₀ (by positivity : 0 < L n^2*T n)).mp u.stopped_test
  apply hh.trans
  have h : L n^2 ≤ L n^34 := pow_le_pow_right₀ u.hl (by decide)
  calc
    _ = u.K*T n*Z*(L n^2/L n^34) := by ring
    _ ≤ u.K*T n*Z := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr h)
    _ ≤ _ := by
      have hl' := le_mul_of_one_le_left ht.le u.hl
      have h' := hl'.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ u.ht (by decide : (2:ℕ) ≠ 0)) hl.le)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' hk) hz

theorem bound_pre : prescribed ≤ C*(1/(lam n k)^2+L n*(T n)^2)*Z := by
  have hk := u.hk
  have hz := u.hz
  have ht := zero_lt_one.trans_le u.ht
  have hl := zero_lt_one.trans_le u.hl
  have hp := u.lam_pos
  have h₁ : u.first.total + u.second.total + u.ordinary + u.moving ≤ C*Z/lam n k^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
    linarith only [u.first.total_bound hk u.ht hz hp,u.second.total_bound hk u.ht hz hp,
      u.ordinary_le,u.moving_le,mul_le_mul_of_nonneg_right u.phase_one_scale hz]
  have htl : T n ≤ L n := (le_self_pow₀ u.ht (by decide : (2:ℕ) ≠ 0)).trans (T_sq_le_L u.hl)
  have h₂ : u.finalPhase.total + u.stopped ≤ C*(L n*(T n)^2)*Z := by
    linarith only [u.finalPhase.total_bound hk u.hl u.ht htl hz,u.stopped_le,
      mul_le_mul_of_nonneg_right u.phase_two_scale (by positivity : 0 ≤ L n*(T n)^2*Z)]
  have he : C*(1/lam n k^2+L n*(T n)^2)*Z = C*Z/lam n k^2 + C*(L n*(T n)^2)*Z := by ring
  rw [he]
  linarith only [u.total,h₁,h₂]

end PreliminaryData

/-- Include the empty prefix before any preparation. -/
inductive Preliminary (n k : ℕ) (C Z : ℝ) : ℝ → Type
  | empty (hc : 0 ≤ C) (hz : 0 ≤ Z) (hl : 0 < L n) : Preliminary n k C Z 0
  | active {u : ℝ} (d : PreliminaryData n k C Z u) : Preliminary n k C Z u

theorem Preliminary.bound_pre (u : Preliminary n k C Z prescribed) :
    prescribed ≤ C*(1/(lam n k)^2+L n*(T n)^2)*Z := by
  cases u with
  | empty hc hz hl => positivity
  | active d => exact d.bound_pre

end Slicing.Manuscript
end
end

@[expose] public section

/-! # Recent proposals in §§2, 7, 15

Index a row by its occurrence in a preparation, before the optional deletions.
The entries remain present after a failed signing.  Keep the scale of Q, J⁰,
D⁰, Dˡᵒʷ separate from the scale of H. -/

noncomputable section
namespace Slicing.Manuscript.Deletion
open Finset

/-- One proposal with the scalar parameters fixed as in (13).  Here b is b*,
first is f* and last is the terminal cutoff.  The square bound d ≤ L²
follows for large L from d = O(M L T). -/
structure Row (L T : ℝ) where
  p : ℝ
  a : ℝ
  d : ℝ
  f : ℝ
  b : ℝ
  first : ℝ
  last : ℝ
  hp : 0 ≤ p
  ha : 0 < a
  ha₀ : 1/L ≤ a
  ha₁ : a*T ≤ 1
  hd : 0 ≤ d
  hd₁ : d ≤ L^2
  hf : 0 ≤ f
  hb : b ≤ T

namespace Row
variable {L T : ℝ} (r : Row L T)

def omega := min r.d (min (Real.sqrt (r.d/L)) 1)
def omegaB := if 1/L ≤ r.f then r.omega else 0
def middle := if 1/L ≤ r.f ∧ r.f < 1 ∧ r.a ≤ r.d ∧ r.d < r.b*r.a then r.d else 0
def q := max (r.a*r.f) (max r.omegaB r.middle)
def low := if r.first ≤ r.f ∧ r.f < 1/L then r.d else 0
def alow := if r.last ≤ r.f ∧ r.f < 1/L then r.a else 0
def h := if 1/L ≤ r.f ∧ (1 ≤ r.f ∨ r.b*r.a ≤ r.d) then max 1 (r.a/r.q) else 0
def d0 := if 1/L ≤ r.f ∧ r.f < 1 ∧ r.d < r.b*r.a ∧ r.a ≤ r.f then r.d else 0
def j0 := if 1/L ≤ r.f ∧ r.a ≤ r.f then r.a*Real.log (1 + r.d/r.a) else 0

theorem omega_nn : 0 ≤ r.omega :=
  le_min r.hd (le_min (Real.sqrt_nonneg _) zero_le_one)
theorem omegaB_nn : 0 ≤ r.omegaB := by
  unfold omegaB
  split
  · exact r.omega_nn
  · exact le_rfl
theorem middle_nn : 0 ≤ r.middle := by
  unfold middle
  split
  · exact r.hd
  · exact le_rfl
theorem q_nn : 0 ≤ r.q := (mul_nonneg r.ha.le r.hf).trans (le_max_left _ _)
theorem low_nn : 0 ≤ r.low := by
  unfold low
  split
  · exact r.hd
  · exact le_rfl
theorem j0_nn : 0 ≤ r.j0 := by
  unfold j0
  split
  · exact mul_nonneg r.ha.le (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg r.hd r.ha.le)))
  · exact le_rfl

theorem q_le : r.q ≤ r.a*r.f + r.omegaB + r.middle := by
  unfold q
  have ha := mul_nonneg r.ha.le r.hf
  have h₁ := r.middle_nn
  have h₂ := r.omegaB_nn
  exact max_le (by linarith only [h₁,h₂]) (max_le (by linarith only [ha,h₁]) (by linarith only [ha,h₂]))

theorem middle_le : r.middle ≤ min 1 r.d := by
  unfold middle
  split
  · rename_i h
    exact le_min (h.2.2.2.le.trans ((mul_le_mul_of_nonneg_right r.hb r.ha.le).trans
      ((mul_comm _ _).trans_le r.ha₁))) le_rfl
  · exact le_min zero_le_one r.hd

/-- For d < a keep the lower bound log(1+d/a) ≥ d/(a+d). -/
theorem small_log (hd : r.d ≤ r.a) : r.d ≤ 2*(r.a*Real.log (1 + r.d/r.a)) := by
  have ha := r.ha
  have hn := r.hd
  have ht : 0 < 1 + r.d/r.a := by positivity
  have h₁ := Real.one_sub_inv_le_log_of_pos ht
  have h₂ : 1 - (1 + r.d/r.a)⁻¹ = r.d/(r.a+r.d) := by
    rw [show 1 + r.d/r.a = (r.a+r.d)/r.a by field_simp, inv_div]
    field_simp
    ring
  rw [h₂] at h₁
  have h₃ : r.d ≤ (2*r.a)*(r.d/(r.a+r.d)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hd hn]
  exact h₃.trans (by rw [mul_assoc]; gcongr)

/-- The first-stage insertion estimate immediately following (79). -/
theorem d0_le : r.d0 ≤ 2*r.j0 + r.q := by
  unfold d0
  split
  · rename_i hi
    rcases le_total r.d r.a with h|h
    · have he : r.j0 = r.a*Real.log (1 + r.d/r.a) :=
        ite_eq_left ⟨hi.1,hi.2.2.2⟩
      rw [he]
      linarith only [r.small_log h,r.q_nn]
    · have he : r.middle = r.d := ite_eq_left ⟨hi.1,hi.2.1,h,hi.2.2.1⟩
      have hq : r.middle ≤ r.q := (le_max_right _ _).trans (le_max_right _ _)
      linarith only [he,hq,r.j0_nn]
  · exact add_nonneg (mul_nonneg (by norm_num) r.j0_nn) r.q_nn

theorem j0_le (hl : 2 ≤ L) (ht : T = Real.log L) : r.j0 ≤ 4*min 1 r.d := by
  have ha := r.ha
  have hd := r.hd
  have hl' : 0 < L := by linarith only [hl]
  have ht' : 0 < 1 + r.d/r.a := by positivity
  unfold j0
  split
  · rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    apply le_min
    · have hratio : r.d/r.a ≤ L^3 := by
        calc
          _ ≤ L^2/(1/L) := (div_le_div_of_nonneg_right r.hd₁ ha.le).trans
            (div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) r.ha₀)
          _ = L^3 := by rw [one_div,div_inv_eq_mul]; ring
      have hm : 1 + r.d/r.a ≤ L^4 := by
        have hl₁ : 1 ≤ L := by linarith only [hl]
        have hm := one_le_pow₀ hl₁ (n := 3)
        linarith only [hm,hratio,mul_le_mul_of_nonneg_right hl (pow_nonneg hl'.le 3)]
      have hlog := Real.log_le_log ht' hm
      rw [Real.log_pow,Nat.cast_ofNat,← ht] at hlog
      linarith only [mul_le_mul_of_nonneg_left hlog ha.le,r.ha₁]
    · have hs := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht') ha.le
      rw [add_sub_cancel_left,mul_div_cancel₀ _ ha.ne'] at hs
      linarith only [hs,hd]
  · exact mul_nonneg (by norm_num) (le_min zero_le_one hd)


theorem q_ge_inv (hl : 1 ≤ L) (hf : 1/L ≤ r.f) (hd : 1/L ≤ r.d) : 1/L ≤ r.q := by
  have hl' := zero_lt_one.trans_le hl
  have hs : 1/L ≤ Real.sqrt (r.d/L) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq,one_div,mul_comm]
    have h₀ := div_le_div_of_nonneg_right hd hl'.le
    simpa [div_eq_mul_inv] using h₀
  have hw : 1/L ≤ r.omega :=
    le_min hd (le_min hs ((div_le_one hl').mpr hl))
  have hb : 1/L ≤ r.omegaB := by simpa only [omegaB,ite_eq_left hf] using hw
  exact hb.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- A heavy row with b*=T, below f=1, is controlled by the same
zero-gap comparison as J⁰, with the extra multiplier L/T. -/
theorem h_le (hl : 1 ≤ L) (ht : 1 ≤ T)
    (hf : r.f < 1) (hb : r.b = T) :
    r.h ≤ L/T * min 1 r.d := by
  have hl' := zero_lt_one.trans_le hl
  have ht' := zero_lt_one.trans_le ht
  unfold h
  split
  · rename_i hh
    have hd : T*r.a ≤ r.d := by simpa only [hb] using hh.2.resolve_left (not_le.mpr hf)
    have hq := r.q_ge_inv hl hh.1
      (r.ha₀.trans ((le_mul_of_one_le_left r.ha.le ht).trans hd))
    have hmin : T*r.a ≤ min 1 r.d := le_min (by rw [mul_comm]; exact r.ha₁) hd
    have hmain : L*r.a ≤ L/T * min 1 r.d := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ L/T))
      rw [← mul_assoc,div_mul_cancel₀ _ ht'.ne']
    have h₁ : 1 ≤ L*r.a := by
      rw [mul_comm]
      exact (div_le_iff₀ hl').mp r.ha₀
    have h₂ : r.a/r.q ≤ L*r.a := by
      refine (div_le_div_of_nonneg_left r.ha.le (by positivity) hq).trans_eq ?_
      rw [one_div,div_inv_eq_mul,mul_comm]
    exact (max_le h₁ h₂).trans hmain
  · exact mul_nonneg (div_nonneg hl'.le ht'.le) (le_min zero_le_one r.hd)

end Row
end Slicing.Manuscript.Deletion
end
end

@[expose] public section

/-! # Aggregate the row terms of (40) using the zero-gap comparison of §15 -/
noncomputable section
namespace Slicing.Manuscript.Deletion
open Finset
variable {L T Z K : ℝ} {m : ℕ}

def mass (r : Fin m → Row L T) (g : Row L T → ℝ) (s : Finset (Fin m)) :=
  ∑ i ∈ s, (r i).p * g (r i)

def comparable (r : Row L T) := min 1 r.d

/-- The two price doublings in §15 are absorbed in K.  The list G contains
the rows compared to ν two steps back, and G' the heavy sublist with b*=T.
The complementary sums allow the plateau, the small rows, and the discards.
No upper bound on the number of deletions is assumed in these data. -/
structure RowEstimates (L T Z K : ℝ) where
  m : ℕ
  r : Fin m → Row L T
  G : Finset (Fin m)
  G' : Finset (Fin m)
  sub : G' ⊆ G
  heavy : ∀ i ∈ G', (r i).f < 1 ∧ (r i).b = T
  af : mass r (fun x => x.a*x.f) univ ≤ K*T*Z
  penalty : mass r (fun x => x.omegaB + x.low) univ ≤ K*T*Z
  zeroGap : mass r comparable G ≤ K*T*Z
  discardedM : mass r Row.middle (univ \ G) ≤ K*T*Z
  discardedJ : mass r Row.j0 (univ \ G) ≤ K*T*Z
  discardedH : mass r Row.h (univ \ G') ≤ K*L*Z
  lowList : mass r Row.alow univ ≤ K*L*T*Z

namespace RowEstimates
variable (u : RowEstimates L T Z K)

def Q := mass u.r Row.q univ
def H := mass u.r Row.h univ
def Dlow := mass u.r Row.low univ
def D₀ := mass u.r Row.d0 univ
def J₀ := mass u.r Row.j0 univ
def Alow := mass u.r Row.alow univ

theorem Q_nn : 0 ≤ u.Q := sum_nonneg (s := univ) fun i _ => mul_nonneg (u.r i).hp (u.r i).q_nn
theorem Dlow_nn : 0 ≤ u.Dlow := sum_nonneg (s := univ) fun i _ => mul_nonneg (u.r i).hp (u.r i).low_nn

private theorem compare {g : Row L T → ℝ} {s : Finset (Fin u.m)} {w : ℝ}
    (h : ∀ i ∈ s, g (u.r i) ≤ w * comparable (u.r i)) (hs : s ⊆ u.G) (hw : 0 ≤ w) :
    mass u.r g univ ≤ mass u.r g (univ \ s) + w * (K*T*Z) := by
  have hb : mass u.r comparable s ≤ K*T*Z := by
    apply le_trans _ u.zeroGap
    exact sum_le_sum_of_subset_of_nonneg hs fun i _ _ =>
      mul_nonneg (u.r i).hp (le_min zero_le_one (u.r i).hd)
  unfold mass
  rw [← sum_sdiff (subset_univ s)]
  apply add_le_add le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hw)
  rw [mass,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm w]
  exact mul_le_mul_of_nonneg_left (h i hi) (u.r i).hp

/-- Combined Q+Dˡᵒʷ bound before invoking (79). -/
theorem q_low : u.Q + u.Dlow ≤ 4*K*T*Z := by
  have hm := u.compare (g := Row.middle) (s := u.G) (w := 1)
    (fun i _ => (u.r i).middle_le.trans_eq (one_mul _).symm) (Subset.refl _) zero_le_one
  have h : u.Q + u.Dlow ≤ mass u.r (fun x => x.a*x.f) univ +
      mass u.r (fun x => x.omegaB+x.low) univ + mass u.r Row.middle univ := by
    unfold Q Dlow mass
    simp only [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (u.r i).q_le (u.r i).hp]
  linarith only [h,hm,u.discardedM,u.af,u.penalty]

/-- (79) using the same list G for all the determinant terms. -/
theorem j_bound (hl : 2 ≤ L) (ht : T = Real.log L) :
    u.J₀ ≤ 5*K*T*Z := by
  have h := u.compare (g := Row.j0) (s := u.G) (w := 4)
    (fun i _ => (u.r i).j0_le hl ht) (Subset.refl _) (by norm_num)
  unfold J₀
  linarith only [h,u.discardedJ]

theorem d_bound : u.D₀ ≤ 2*u.J₀ + u.Q := by
  unfold D₀ J₀ Q mass
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (u.r i).d0_le (u.r i).hp]

/-- First part of (80), using the heavy sublist of the same zero-gap test. -/
theorem h_bound (hl : 1 ≤ L) (ht : 1 ≤ T) : u.H ≤ 2*K*L*Z := by
  have hl' := zero_lt_one.trans_le hl
  have ht' := zero_lt_one.trans_le ht
  have h := u.compare (g := Row.h) (s := u.G') (w := L/T)
    (fun i hi => (u.r i).h_le hl ht (u.heavy i hi).1 (u.heavy i hi).2) u.sub (by positivity)
  rw [show L/T * (K*T*Z) = K*L*Z by field_simp] at h
  unfold H
  linarith only [h,u.discardedH]

end RowEstimates
end Slicing.Manuscript.Deletion
end
end

@[expose] public section

/-! # The two telescoping arguments of §15

The pairs at a fixed value of v are treated as a chain, with a new
chain begun when the plateau ends. Old rows use a different recurrence
because the rescaling on a successful retention can increase their mass.
-/
noncomputable section
namespace Slicing.Manuscript.Deletion
open Finset

/-- The logs before and after column deletion belong to the same preparation.
Carry i stores the output from the previous one. The weight is v or v*a. -/
structure Chain where
  length : ℕ
  weight : ℕ → ℝ
  input : ℕ → ℝ
  carry : ℕ → ℝ
  fresh : ℕ → ℝ
  start : carry 0 = 0
  pos : ∀ i ≤ length, 0 ≤ weight i
  nn : ∀ i ≤ length, 0 ≤ carry i
  mono : ∀ i < length, weight (i+1) ≤ weight i
  entering : ∀ i < length, input i ≤ carry i + fresh i

namespace Chain

def drop (b : Chain) :=
  ∑ i ∈ range b.length, b.weight i * (b.input i - b.carry (i+1))

def additions (b : Chain) :=
  ∑ i ∈ range b.length, b.weight i * b.fresh i

theorem telescope (b : Chain) : b.drop ≤ b.additions := by
  have e (i : ℕ) (hi : i ∈ range b.length) :
      b.weight i * (b.input i - b.carry (i+1)) +
        (b.weight (i+1)*b.carry (i+1) - b.weight i*b.carry i)
      ≤ b.weight i * b.fresh i := by
    have h := mem_range.mp hi
    linarith only [mul_le_mul_of_nonneg_left (b.entering i h) (b.pos i h.le),
      mul_le_mul_of_nonneg_right (b.mono i h) (b.nn (i+1) h)]
  have he := sum_le_sum e
  rw [sum_add_distrib,sum_range_sub (fun i => b.weight i*b.carry i),b.start,
    mul_zero,sub_zero] at he
  exact (le_add_of_nonneg_right (mul_nonneg (b.pos _ le_rfl) (b.nn _ le_rfl))).trans he

end Chain

structure Groups where
  count : ℕ
  chain : Fin count → Chain

namespace Groups

def drop (g : Groups) := ∑ i, (g.chain i).drop
def additions (g : Groups) := ∑ i, (g.chain i).additions

theorem telescope (g : Groups) : g.drop ≤ g.additions :=
  sum_le_sum (s := univ) fun i _ => (g.chain i).telescope

end Groups

variable {K L T Z Q old : ℝ}

/-- Old squared norms are in target units. The deletion cap is Wₒ² = 1/L.
The final two terms in step are the small nonreserved and reserved errors.
The mass from new assignments is counted once in entering. -/
structure Old (K L T Z Q old : ℝ) where
  steps : ℕ
  p : ℕ → ℝ
  X : ℕ → ℝ
  D : ℕ → ℝ
  entering : ℕ → ℝ
  deleted : ℕ → ℝ
  depth : (steps : ℝ) ≤ K*L
  initial : D 0 = 0
  remaining : ∀ i ≤ steps, 0 ≤ D i
  flux : ∀ i < steps, 0 ≤ entering i
  removed : ∀ i < steps, 0 ≤ deleted i
  prices : ∀ i < steps, 0 ≤ p i ∧ p i ≤ K*Z
  marks : ∀ i < steps, 0 ≤ X i
  move : (∑ i ∈ range steps, p i*X i) ≤ K*Z
  birth : (∑ i ∈ range steps, entering i) ≤ K*(K*T^2*Z + Q)
  step : ∀ i < steps, D (i+1) + deleted i/L ≤
    (1+K/L)*D i + entering i + K*(p i/L^19 + p i*X i)
  actual : old ≤ ∑ i ∈ range steps, deleted i

namespace Old
variable (v : Old K L T Z Q old)

def supply (i : ℕ) := v.entering i + K*(v.p i/L^19 + v.p i*v.X i)

def stored (m : ℕ) := v.D m + ∑ i ∈ range m, v.deleted i/L

theorem supply_nn (hk : 0 ≤ K) (hl : 1 ≤ L) (i : ℕ) (hi : i < v.steps) :
    0 ≤ v.supply i := by
  have hp := (v.prices i hi).1
  exact add_nonneg (v.flux i hi) (mul_nonneg hk (add_nonneg
    (div_nonneg hp (pow_nonneg (zero_le_one.trans hl) _)) (mul_nonneg hp (v.marks i hi))))

theorem sum_supply (hk : 0 ≤ K) (hl : 1 ≤ L) (ht : 1 ≤ T) (hz : 0 ≤ Z)
    (hq : Q ≤ 4*K*T*Z) :
    (∑ i ∈ range v.steps, v.supply i) ≤ (6*K^2+K^3)*T^2*Z := by
  have hp : 0 < L := zero_lt_one.trans_le hl
  have hp' : (∑ i ∈ range v.steps, v.p i / L^19) ≤ K^2*Z := by
    have h := sum_le_sum (s := range v.steps) fun i hi =>
      div_le_div_of_nonneg_right (v.prices i (mem_range.mp hi)).2
        (by positivity : 0 ≤ L^19)
    rw [sum_const,card_range,nsmul_eq_mul] at h
    apply h.trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    calc
      _ ≤ K*L*(K*Z) := mul_le_mul_of_nonneg_right v.depth (by positivity)
      _ = K^2*Z*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide : (19:ℕ) ≠ 0)) (by positivity)
  have hS : T ≤ T^2 := le_self_pow₀ ht (by decide)
  have hS' := ht.trans hS
  simp only [supply,sum_add_distrib,← mul_sum]
  have hh : 0 ≤ K^2*Z := by positivity
  have hh' : 0 ≤ K^3*Z := by positivity
  linarith only [v.birth,mul_le_mul_of_nonneg_left hq hk,
    mul_le_mul_of_nonneg_left hp' hk,mul_le_mul_of_nonneg_left v.move hk,
    mul_le_mul_of_nonneg_left hS hh,mul_le_mul_of_nonneg_left hS' hh,
    mul_le_mul_of_nonneg_left hS' hh']

theorem accumulated (hk : 0 ≤ K) (hl : 1 ≤ L) (m : ℕ) (hm : m ≤ v.steps) :
    v.stored m ≤ Real.exp ((m:ℝ)*(K/L)) * ∑ i ∈ range m, v.supply i := by
  have hl' := zero_lt_one.trans_le hl
  have hk' : 0 ≤ K/L := by positivity
  induction m with
  | zero => simp [stored,v.initial]
  | succ m ih =>
    have hlt : m < v.steps := hm
    have hdel : 0 ≤ ∑ i ∈ range m, v.deleted i/L :=
      sum_nonneg fun i hi => div_nonneg (v.removed i ((mem_range.mp hi).trans hlt)) hl'.le
    have hs : 0 ≤ v.stored m := add_nonneg (v.remaining m hlt.le) hdel
    have he : 1 + K/L ≤ Real.exp (K/L) :=
      (add_comm _ _).trans_le (Real.add_one_le_exp _)
    have hstep : v.stored (m+1) ≤ (1+K/L)*v.stored m + v.supply m := by
      unfold stored supply
      rw [sum_range_succ]
      linarith only [v.step m hlt,mul_nonneg hk' hdel]
    have hh : 1 ≤ Real.exp (((m+1:ℕ):ℝ)*(K/L)) := Real.one_le_exp_iff.mpr (by positivity)
    rw [sum_range_succ,mul_add]
    apply hstep.trans
    refine add_le_add ?_ (le_mul_of_one_le_left (v.supply_nn hk hl m hlt) hh)
    calc
      _ ≤ Real.exp (K/L) * v.stored m := mul_le_mul_of_nonneg_right he hs
      _ ≤ Real.exp (K/L) * (Real.exp ((m:ℝ)*(K/L)) * ∑ i ∈ range m, v.supply i) :=
        mul_le_mul_of_nonneg_left (ih hlt.le) (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ, add_mul, one_mul, add_comm (K/L)]

include v in
theorem bound (hk : 0 ≤ K) (hl : 1 ≤ L) (ht : 1 ≤ T) (hz : 0 ≤ Z)
    (hq : Q ≤ 4*K*T*Z) :
    old ≤ (Real.exp (K^2)*(6*K^2+K^3)) * (L*T^2) * Z := by
  have hl' := zero_lt_one.trans_le hl
  have ht' := zero_lt_one.trans_le ht
  have hd : (v.steps:ℝ)*(K/L) ≤ K^2 :=
    (mul_le_mul_of_nonneg_right v.depth (by positivity : 0 ≤ K/L)).trans_eq
      (by field_simp)
  have h₁ : old/L ≤ v.stored v.steps := by
    apply (div_le_div_of_nonneg_right v.actual hl'.le).trans
    rw [sum_div]
    exact le_add_of_nonneg_left (v.remaining _ le_rfl)
  have h₂ := h₁.trans (v.accumulated hk hl _ le_rfl)
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (v.sum_supply hk hl ht hz hq) (Real.exp_pos _).le)
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd) (by positivity))
  exact ((div_le_iff₀ hl').mp h₄).trans_eq (by ring)

end Old
end Slicing.Manuscript.Deletion
end
end

@[expose] public section

/-! # Combining the row and determinant estimates in (40), (79)–(81)

The inputs are the separate comparison and entry estimates. The bounds
for the summed Q, H, old and recent terms are conclusions of this file.
All groups and preparations can be truncated at the last deletion. -/

noncomputable section
namespace Slicing.Manuscript
open Finset Deletion

/-- Data from the preparation, assignment counts, the comparison at zero
gap and the determinant chains.  K absorbs the local absolute constants.
C is the larger constant used in the final count. -/
structure LateDeletions (n k : ℕ) (C Z Qsum Hsum old recent : ℝ) where
  K : ℝ
  K_nn : 0 ≤ K
  hz : 0 ≤ Z
  hl : 2 ≤ L n
  ht : 1 ≤ T n
  hs : 1 ≤ slack n k
  scaleQ : 4*K ≤ C
  scaleOld : Real.exp (K^2)*(6*K^2+K^3) ≤ C
  scaleRec : K*(29*K+4*K^2) ≤ C
  rows : RowEstimates (L n) (T n) Z K
  eqQ : Qsum = rows.Q
  eqH : Hsum = rows.H
  retentions : Deletion.Old K (L n) (T n) Z Qsum old
  correction : Groups
  central : Groups
  M : ℝ
  early_one : M ≤ K*T n*Z
  new_correction : correction.additions ≤ K*L n*T n*Z
  new_features : central.additions ≤ K*(T n*Z + (rows.Q + rows.Dlow))
  eq40 : recent ≤ K/eta2 n k *
    (L n * (M + central.drop + (rows.Q + rows.Dlow + rows.D₀ + rows.J₀)) +
     (rows.Alow + T n*rows.H) + correction.drop)

variable {n k : ℕ} {C Z Qsum Hsum old recent : ℝ}

namespace LateDeletions
variable (u : LateDeletions n k C Z Qsum Hsum old recent)
include u

theorem q₀ : Qsum ≤ 4*u.K*T n*Z := by
  apply u.eqQ.trans_le
  exact (le_add_of_nonneg_right u.rows.Dlow_nn).trans u.rows.q_low

theorem q_bound : Qsum ≤ C*T n*Z := by
  have ht := zero_le_one.trans u.ht
  exact u.q₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    u.scaleQ ht) u.hz)

theorem h_bound : Hsum ≤ C*L n*Z := by
  have hl : 1 ≤ L n := le_trans (by norm_num) u.hl
  have hc : 2*u.K ≤ C := by linarith only [u.K_nn,u.scaleQ]
  rw [u.eqH]
  exact (u.rows.h_bound hl u.ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hl)) u.hz)

theorem bound_old : old ≤ C*(L n*(T n)^2)*Z := by
  have hl : 1 ≤ L n := le_trans (by norm_num) u.hl
  exact (u.retentions.bound u.K_nn hl u.ht u.hz u.q₀).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u.scaleOld
      (mul_nonneg (zero_le_one.trans hl) (sq_nonneg _))) u.hz)

theorem eq79 : u.rows.J₀ ≤ 5*u.K*T n*Z := u.rows.j_bound u.hl rfl

theorem eq80 : u.rows.H ≤ 2*u.K*L n*Z ∧ u.correction.drop ≤ u.K*L n*T n*Z :=
  ⟨u.rows.h_bound ((by norm_num : (1:ℝ) ≤ 2).trans u.hl) u.ht,
    u.correction.telescope.trans u.new_correction⟩

theorem eq81 : u.central.drop ≤ (u.K + 4*u.K^2)*T n*Z := by
  apply (u.central.telescope.trans u.new_features).trans
  linarith only [mul_le_mul_of_nonneg_left u.rows.q_low u.K_nn]

theorem bound_rec : recent ≤ C*(L n*T n/eta2 n k)*Z := by
  have hk := u.K_nn
  have hz := u.hz
  have hl : 0 < L n := lt_of_lt_of_le (by norm_num) u.hl
  have ht := zero_lt_one.trans_le u.ht
  have hs := zero_lt_one.trans_le u.hs
  have he : 0 < eta2 n k := by unfold eta2; positivity
  have hD : u.rows.D₀ ≤ 14*u.K*T n*Z := by
    linarith only [u.rows.d_bound,u.eq79,u.rows.q_low,u.rows.Dlow_nn]
  have hinner :
      u.M + u.central.drop + (u.rows.Q + u.rows.Dlow + u.rows.D₀ + u.rows.J₀) ≤
        (25*u.K + 4*u.K^2)*T n*Z := by
    linarith only [u.early_one,u.eq81,u.rows.q_low,hD,u.eq79]
  apply u.eq40.trans
  calc
    _ ≤ u.K/eta2 n k * ((29*u.K+4*u.K^2)*L n*T n*Z) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ha : u.rows.Alow ≤ u.K*L n*T n*Z := u.rows.lowList
      linarith only [mul_le_mul_of_nonneg_left hinner hl.le,ha,
        mul_le_mul_of_nonneg_left u.eq80.1 ht.le,u.eq80.2]
    _ = u.K*(29*u.K+4*u.K^2)*(L n*T n/eta2 n k)*Z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u.scaleRec
      (by positivity)) hz

end LateDeletions

/-- An early prefix has no active terms in (40). Allow late prefixes as
soon as the first relevant preparation starts. -/
inductive DeletionRun (n k : ℕ) (C Z : ℝ) : ℝ → ℝ → ℝ → ℝ → Type
  | empty (hc : 0 ≤ C) (hz : 0 ≤ Z) (hl : 0 < L n) (ht : 1 ≤ T n) (hs : 1 ≤ slack n k) :
      DeletionRun n k C Z 0 0 0 0
  | late {q h o r : ℝ} (u : LateDeletions n k C Z q h o r) : DeletionRun n k C Z q h o r

namespace DeletionRun
variable (d : DeletionRun n k C Z Qsum Hsum old recent)
include d

theorem q_bound : Qsum ≤ C*T n*Z := by
  cases d with
  | empty hc hz hl ht hs => have := zero_lt_one.trans_le ht; positivity
  | late u => exact u.q_bound

theorem h_bound : Hsum ≤ C*L n*Z := by
  cases d with
  | empty hc hz hl ht hs => positivity
  | late u => exact u.h_bound

theorem bound_old : old ≤ C*(L n*(T n)^2)*Z := by
  cases d with
  | empty hc hz hl ht hs => positivity
  | late u => exact u.bound_old

theorem bound_rec : recent ≤ C*(L n*T n/eta2 n k)*Z := by
  cases d with
  | empty hc hz hl ht hs =>
    have ht' := zero_lt_one.trans_le ht
    have hs' := zero_lt_one.trans_le hs
    unfold eta2
    positivity
  | late u => exact u.bound_rec

end DeletionRun
end Slicing.Manuscript
end
end

@[expose] public section

/-!
# Summing the errors in (14) and closing (74)

Use (78) on precisely the positive summands of each finite family of tests.
Before taking the suprema the gap coefficient is `(c*A - 1)/T`, so it suffices
to assume `c*A ≤ 1`. Independence of the tests then gives the same estimate
with each summand replaced by its supremum. No maximizing tests are needed.
-/

namespace Slicing.Manuscript
open Finset

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Nonempty (α i)]

/-- Exchange a finite nonnegative weighted sum and independent suprema in
an upper bound. At a positive weight, the bound itself bounds that range. -/
theorem sum_mul_sSup_le (p : ι → ℝ) (F : ∀ i, α i → ℝ) {B : ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hall : ∀ f : ∀ i, α i, (∑ i, p i * F i (f i)) ≤ B) :
    (∑ i, p i * sSup (Set.range (F i))) ≤ B := by
  classical
  let L i := sSup (Set.range (F i))
  have aux (s : Finset ι) (f : ∀ i, α i) :
      (∑ i, p i * (if i ∈ s then L i else F i (f i))) ≤ B := by
    induction s using Finset.induction_on generalizing f with
    | empty => simpa using hall f
    | @insert i s hi ih =>
      let C := ∑ j ∈ (univ.erase i), p j * (if j ∈ s then L j else F j (f j))
      have hstep (x : α i) : p i * F i x + C ≤ B := by
        have ht := ih (Function.update f i x)
        rw [← add_sum_erase _ _ (mem_univ i)] at ht
        simp only [hi, ite_false, Function.update_self] at ht
        refine le_trans (le_of_eq ?_) ht
        congr 1
        apply sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (mem_erase.mp hj).1]
      have hsup : p i * L i + C ≤ B := by
        rcases (hp i).eq_or_lt with hz | hp'
        · have hh := hstep (Classical.arbitrary (α i))
          rw [← hz, zero_mul] at hh ⊢
          exact hh
        · apply (le_sub_iff_add_le).mp
          apply (le_div_iff₀' hp').mp
          apply csSup_le (Set.range_nonempty _)
          rintro _ ⟨x, rfl⟩
          exact (le_div_iff₀' hp').mpr (le_sub_iff_add_le.mpr (hstep x))
      rw [← add_sum_erase _ _ (mem_univ i), ite_eq_left (mem_insert_self _ _)]
      refine le_trans (le_of_eq ?_) hsup
      congr 1
      apply sum_congr rfl
      intro j hj
      simp only [mem_insert, (mem_erase.mp hj).1, false_or]
  let f : ∀ i, α i := fun _ => Classical.arbitrary _
  simpa only [mem_univ, ite_true, L] using aux univ f

/-- The gap term of (78) is absorbed pointwise on the positive summands. -/
theorem error_sum_sharp (p : ι → ℝ) (V gap : ∀ i, α i → ℝ) {A T Z c : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : 0 < T) (hc : 0 ≤ c) (hac : c * A ≤ 1)
    (hgap : ∀ i x, 0 ≤ gap i x)
    (h : ∀ s : Finset ι, ∀ f : ∀ i, α i,
      (∑ i ∈ s, p i * V i (f i)) ≤ A * (T * Z + ∑ i ∈ s, p i * gap i (f i))) :
    (∑ i, p i * sSup (Set.range (fun x => max (c/T * V i x - gap i x / T) 0))) ≤
      c * A * Z := by
  refine sum_mul_sSup_le p (fun i x => max (c/T * V i x - gap i x / T) 0) hp ?_
  intro f
  classical
  let w i := c/T * V i (f i) - gap i (f i)/T
  let s := univ.filter fun i => 0 < w i
  have eq : (∑ i, p i * max (w i) 0) = ∑ i ∈ s, p i * w i := by
    unfold s
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : 0 < w i
    · rw [ite_eq_left hi, max_eq_left hi.le]
    · rw [ite_eq_right hi, max_eq_right (le_of_not_gt hi), mul_zero]
  rw [eq]
  apply (mul_le_mul_iff_of_pos_right ht).mp
  rw [sum_mul]
  have hr (i : ι) : p i * w i * T = c * (p i * V i (f i)) - p i * gap i (f i) := by
    unfold w
    field_simp
  simp_rw [hr]
  rw [sum_sub_distrib, ← mul_sum]
  have hg : 0 ≤ ∑ i ∈ s, p i * gap i (f i) :=
    sum_nonneg fun i _ => mul_nonneg (hp i) (hgap i _)
  linarith only [mul_le_mul_of_nonneg_left (h s f) hc, mul_le_mul_of_nonneg_right hac hg]

/-- Section 15, applying Lemma 4 to the supremum in (14). -/
theorem error_sum (p : ι → ℝ) (V gap : ∀ i, α i → ℝ) {A T Z c : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : 0 < T) (hz : 0 ≤ Z) (ha : 0 ≤ A)
    (hc : 0 ≤ c) (hac : c * A ≤ 1/8)
    (hgap : ∀ i x, 0 ≤ gap i x)
    (h : ∀ s : Finset ι, ∀ f : ∀ i, α i,
      (∑ i ∈ s, p i * V i (f i)) ≤ A * (T * Z + ∑ i ∈ s, p i * gap i (f i))) :
    (∑ i, p i * sSup (Set.range (fun x => max (c/T * V i x - gap i x / T) 0))) ≤
      Z/4 := by
  have hca : c * A ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hc ha, by linarith only [hac]⟩
  refine (error_sum_sharp p V gap hp ht hc hca.2 hgap h).trans ?_
  linarith only [hz, mul_le_mul_of_nonneg_right hac hz]

/-- The two contributions to (74) other than the initial term are each
at most one quarter of the total. -/
theorem close_74 {Z k lam R E : ℝ} (h74 : Z = k * lam + R + E)
    (hR : R ≤ Z/4) (hE : E ≤ Z/4) : Z ≤ 2 * k * lam := by
  linarith only [h74, hR, hE]

/-- Combine (78), (14) and (74), with `R` the term involving Q and H. -/
theorem close_of_78 (p : ι → ℝ) (V gap : ∀ i, α i → ℝ) {A T Z c k lam R : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : 0 < T) (hz : 0 ≤ Z) (ha : 0 ≤ A)
    (hc : 0 ≤ c) (hac : c * A ≤ 1/8)
    (hgap : ∀ i x, 0 ≤ gap i x)
    (h : ∀ s : Finset ι, ∀ f : ∀ i, α i,
      (∑ i ∈ s, p i * V i (f i)) ≤ A * (T * Z + ∑ i ∈ s, p i * gap i (f i)))
    (h74 : Z = k * lam + R +
      ∑ i, p i * sSup (Set.range (fun x => max (c/T * V i x - gap i x / T) 0)))
    (hR : R ≤ Z/4) : Z ≤ 2 * k * lam :=
  close_74 h74 hR (error_sum p V gap hp ht hz ha hc hac hgap h)

end Slicing.Manuscript
end

@[expose] public section

/-! # The prefix argument of §§13–15
Test domains are the actual displacement and covariance-factor boxes on
the output faces. The prefix can end in an unfinished preparation. -/
noncomputable section
namespace Slicing.Manuscript
open Finset
variable {n k : ℕ} {C : ℝ}

abbrev Test (d : Allowance n k) := ↥d.test.tests

def testGap (d : Allowance n k) (t : Test d) : ℝ := d.gap t.val.1 t.val.2

theorem testGap_nonneg (d : Allowance n k) (t : Test d) : 0 ≤ testGap d t :=
  d.gap_nonneg t.property

/-- The indices are completed steps with an active penalty. Q and H are
the weighted sums of the two terms in (74), including the last preparation.
The three deletion estimates have the scales in the last paragraph of §15. -/
structure PrefixBounds (n k : ℕ) (C pB : ℝ) (fixed : Finset (Fin n)) where
  m : ℕ
  output : Fin m → Allowance n k
  price : Fin m → ℝ
  pos : ∀ i, 0 ≤ price i
  V : ∀ i, Test (output i) → ℝ
  c : ℝ
  hc : 0 ≤ c
  A : ℝ
  A_nn : 0 ≤ A
  small : c*A ≤ 1/8
  Z : ℝ
  Qsum : ℝ
  Hsum : ℝ
  eq74 : Z = k * lam n k + (Qsum / T n + Hsum / L n) / slack n k +
    ∑ i, price i * sSup (Set.range (fun t =>
      max (c / T n * V i t - testGap (output i) t / T n) 0))
  K : ℝ
  run : BudgetRun (k*lam n k) ((Qsum/T n + Hsum/L n) / slack n k)
    (∑ i, price i * sSup (Set.range (fun t =>
      max (c / T n * V i t - testGap (output i) t / T n) 0))) K pB
  K_le : K ≤ C
  marks : run.MarkData
  scale : T n = marks.T
  slack_scale : slack n k = marks.s
  off : ℕ
  end_le : off + m ≤ run.n
  prices : ∀ i, price i = run.p (off+i.val)
  same_output : ∀ i, (output i).joint = run.β (off+i.val+1)
  -- A single law at each endpoint follows all its rows through (73).
  F : ℝ
  F_ge : 1 ≤ F
  major : 3*K + 4*max marks.constant 0 ≤ 2*F
  coefficient : F + Follow.multiplier F * (1+5*F) ≤ A
  Ω : Type
  measurable : MeasurableSpace Ω
  laws : let _ := measurable
         ∀ i, ∀ t : Test (output i), Follow.Laws Ω run (Follow.absent marks) (off+i.val)
           (price i) (V i t) (testGap (output i) t) (T n) F
  prescribed : ℝ
  old : ℝ
  recent : ℝ
  covers : (fixed.card : ℝ) ≤ prescribed + old + recent
  preliminary : Preliminary n k C Z prescribed
  late : DeletionRun n k C Z Qsum Hsum old recent

variable {pB : ℝ} {fixed : Finset (Fin n)}

theorem PrefixBounds.Z_nn (u : PrefixBounds n k C pB fixed) : 0 ≤ u.Z :=
  u.run.Z_nn u.eq74

theorem PrefixBounds.eq75 (u : PrefixBounds n k C pB fixed) : pB ≤ C*u.Z :=
  (u.run.eq75 u.eq74).trans (mul_le_mul_of_nonneg_right u.K_le u.Z_nn)

theorem PrefixBounds.eq78 (u : PrefixBounds n k C pB fixed)
    (s : Finset (Fin u.m)) (f : ∀ i, Test (u.output i)) :
    (∑ i ∈ s, u.price i * u.V i (f i)) ≤
      u.A * (T n * u.Z + ∑ i ∈ s, u.price i * testGap (u.output i) (f i)) := by
  let _ := u.measurable
  exact Follow.eq78_of_laws (gap := fun i => testGap (u.output i))
    u.marks u.eq74 u.end_le u.scale u.prices u.F_ge u.major u.coefficient u.laws s f

theorem PrefixBounds.close (u : PrefixBounds n k C pB fixed) (hc : 1 ≤ C)
    (hl : 0 < L n) (ht : 1 ≤ T n) (hs : 8*C ≤ slack n k) :
    u.Z ≤ 2*k*lam n k := by
  have hC := zero_lt_one.trans_le hc
  have hT := zero_lt_one.trans_le ht
  have hS : 0 < slack n k := lt_of_lt_of_le (by positivity) hs
  let inst (i : Fin u.m) : Nonempty (Test (u.output i)) :=
    ⟨⟨(0,0), (u.output i).test.zero_admissible⟩⟩
  apply close_of_78 u.price u.V (fun i => testGap (u.output i)) u.pos hT u.Z_nn u.A_nn
    u.hc u.small (fun i => testGap_nonneg _) u.eq78 u.eq74
  rw [div_le_iff₀ hS]
  have hq : u.Qsum / T n ≤ C*u.Z :=
    (div_le_iff₀ hT).mpr (u.late.q_bound.trans_eq (by ring))
  have hh : u.Hsum / L n ≤ C*u.Z :=
    (div_le_iff₀ hl).mpr (u.late.h_bound.trans_eq (by ring))
  linarith only [hq, hh, mul_le_mul_of_nonneg_right hs u.Z_nn]

theorem PrefixBounds.count (u : PrefixBounds n k C pB fixed) (hc : 1 ≤ C)
    (hl : 0 < L n) (ht : 1 ≤ T n) (hs : 8*C ≤ slack n k) :
    pB ≤ C*(2*k*lam n k) ∧ (fixed.card : ℝ) ≤ (8*C)*k / lam n k := by
  have hz := u.close hc hl ht hs
  exact ⟨u.eq75.trans (mul_le_mul_of_nonneg_left hz (zero_le_one.trans hc)),
    u.covers.trans (last_count n k hl ht (by linarith) hc u.Z_nn hz
      u.preliminary.bound_pre u.late.bound_old u.late.bound_rec)⟩

end Slicing.Manuscript
end
end

@[expose] public section

/-! # The first output and every subsequent input

Equation (5) starts at the first output. The initial face instead uses
Opening.budget. The linear functional is part of the chosen face, so the
bound in (4) is simultaneous over all outgoing tests. -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove

variable {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

structure Output (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (c : Constants) where
  fixed : Finset (Fin n)
  x : Fin n → ℝ
  d : Allowance n k
  B : ℝ
  deferred : Finset (Fin k)
  defer_sub : deferred ⊆ d.exceptional
  phi : ℝ
  phi_nn : 0 ≤ phi
  unit : d.unit = c.Cf * T n
  extra : d.extra = c.Ch * T n * deferred.card + phi
  eps : d.test.eps = 1/(n:ℝ)^10
  pinned : ∀ i ∈ fixed, |x i| = 1
  small : ∀ i ∉ fixed, |x i| ≤ 1/10
  normal : ∀ j, d.test.normal j = onFace (a j) fixed
  value : ∀ j, d.test.value j = score (a j) (b j) x / massFree (a j) fixed
  price_pos : 0 < d.test.p
  separated : ∀ j ∉ d.exceptional, 0 < |score (a j) (b j) x|
  columns : ∀ i ∉ fixed, ∑ j ∈ univ \ d.exceptional,
    (a j i)^2 / (score (a j) (b j) x)^2 ≤ c.C * eta2 n k
  history : PrefixBounds n k c.C (d.test.p*B) fixed
  start_price : history.run.p 0 = lam n k
  start_budget : history.run.B 0 = c.C₀ * k
  start_count : history.marks.exceptional 0 = k
  price : history.run.p history.run.n = d.test.p
  budget_id : history.run.B history.run.n = B
  current : history.run.β history.run.n = d.joint
  count : history.marks.exceptional history.run.n = d.exceptional.card
  deferred_count : history.marks.deferred history.run.n = deferred.card

namespace Output
variable (u : Output a b c)

theorem inside (i) : |u.x i| ≤ 1 := by
  by_cases hi : i ∈ u.fixed
  · exact (u.pinned i hi).le
  · exact (u.small i hi).trans (by norm_num)

theorem budget : u.d.joint ≤ u.B := by
  exact u.current.symm.trans_le ((u.history.run.beta_bound _ le_rfl).trans_eq u.budget_id)

theorem eq5 : u.d.beta + c.Cf * T n * u.d.exceptional.card +
    c.Ch * T n * u.deferred.card + u.phi ≤ u.B := by
  have h := u.budget
  rwa [Allowance.joint,u.unit,u.extra,← add_assoc] at h

theorem eq4 (D : Fin n → ℝ) (U : Fin n → Fin n → ℝ)
    (had : u.d.test.admissible D U) :
    u.d.test.payoff D U ≤ u.d.baseline.best + u.d.beta :=
  sub_nonneg.mp (u.d.gap_nonneg had)

theorem terminal (hc : 1 ≤ c.C) (hl : 0 < L n) (ht : 1 ≤ T n)
    (hs : 8*c.C ≤ slack n k) (heta : c.C * eta2 n k ≤ (1/100:ℝ)^2)
    (hb : u.B < 1) : TerminalFace a b (8*c.C) := by
  have hempty := u.d.no_exceptions (u.budget.trans_lt hb)
  refine ⟨u.fixed,u.x,(u.history.count hc hl ht hs).2,u.inside,u.pinned,
    fun j => abs_pos.mp (u.separated j (by simp [hempty])),fun i hi => ?_⟩
  simpa only [hempty,sdiff_empty] using (u.columns i hi).trans heta

end Output
end Slicing.Manuscript
end
end

@[expose] public section

/-! # Termination from the restrictions of the manuscript

The initial state is the specific prepared face produced by first_step.
Every completed step preserves the already chosen signs. The estimate
immediately before a last deletion does not require any further signs.
-/
noncomputable section
namespace Slicing.Manuscript
open Finset Filter RealMove
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

def Exhausted (n k : ℕ) (C : ℝ) : Prop :=
  ∃ pB : ℝ, Nonempty (PrefixBounds n k C pB univ)

/-- The first output is already signed. Record the same output in the
prefix that ends after the second restriction. -/
def FromFirst (s : FirstStep a b c l) (u : Output a b c) : Prop :=
  s.q.fixed ⊆ u.fixed ∧
  (∀ i ∈ s.q.fixed, u.x i = s.q.newPoint s.v i) ∧
  u.history.run.n = 2 ∧
  u.history.run.E 0 = s.q.f.E ∧
  u.history.marks.V 0 = s.q.f.V ∧
  u.history.marks.X 0 = s.q.markBound ∧
  u.history.marks.deferred 0 = s.q.f.o.deferred.card ∧
  u.history.marks.exceptional 1 = s.d.exceptional.card ∧
  u.history.marks.deferred 1 = (s.q.deferredOut s.v).card ∧
  u.history.run.β 1 = s.d.joint ∧
  u.history.run.B 1 = s.budget u.history.run.K ∧
  u.history.run.p 1 = s.d.test.p ∧ u.d.test.p = 4*lam n k

/-- The geometric construction to be verified. The predicate can
restrict subsequent outputs to the actual histories of the construction.
Every Output includes the same functional for all tests on its face. -/
def Restrictions (s : FirstStep a b c l) : Prop :=
  ∃ P : Output a b c → Prop,
    (Exhausted n k c.C ∨ ∃ u, P u ∧ FromFirst s u) ∧
    ∀ u, P u → u.fixed ≠ univ → 1 ≤ u.B → u.d.test.p*u.B < (n:ℝ)^2 →
      Exhausted n k c.C ∨ ∃ v, P v ∧ u.fixed ⊆ v.fixed ∧
        (∀ i ∈ u.fixed, v.x i = u.x i) ∧ 2*u.d.test.p ≤ v.d.test.p

theorem Restrictions.terminal {s : FirstStep a b c l} (r : Restrictions s)
    (hs : 8*c.C < slack n k) (heta : c.C * eta2 n k ≤ (1/100:ℝ)^2) :
    TerminalFace a b (8*c.C) := by
  have h := s.q.f.o.large
  have hC := zero_lt_one.trans_le c.C_ge
  have hlim := budget_lt_dimension h.hn h.hk (H_pos h.lp h.tp)
    (by positivity : 0 < 8*c.C) hs
  have hPB : c.C*(2*k*lam n k) < (n:ℝ)^2 := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast h.hn
    calc
      _ ≤ c.C*(2*k*1) := by have := h.price_le; gcongr
      _ ≤ (8*c.C)*k / lam n k := by
        exact le_trans (by linarith only [mul_nonneg hC.le (Nat.cast_nonneg (α:=ℝ) k)] :
          c.C*(2*k*1) ≤ (8*c.C)*k) (le_div_self (by positivity) h.price_pos h.price_le)
      _ < _ := hlim.trans_le (by nlinarith)
  have survive {q : ℝ} {F : Finset (Fin n)} (u : PrefixBounds n k c.C q F) :
      F ≠ univ := by
    intro e
    have hh' := (u.count c.C_ge h.lp h.T_ge hs.le).2.trans_lt hlim
    simp [e] at hh'
  have hex : ¬ Exhausted n k c.C := by
    rintro ⟨_,⟨u⟩⟩
    exact survive u rfl
  obtain ⟨P,first,next⟩ := r
  obtain ⟨u,hu,_⟩ := first.resolve_left hex
  have stop : ∃ v, P v ∧ v.B < 1 := by
    by_contra! hm
    have grow (i : ℕ) : ∃ v, P v ∧ 2^i*u.d.test.p ≤ v.d.test.p := by
      induction i with
      | zero => exact ⟨u,hu,by simp⟩
      | succ i ih =>
        obtain ⟨v,hv,hp⟩ := ih
        have hq := (v.history.count c.C_ge h.lp h.T_ge hs.le).1.trans_lt hPB
        obtain ⟨w,hw,_,_,hg⟩ := (next v hv (survive v.history) (hm v hv) hq).resolve_left hex
        refine ⟨w,hw,?_⟩
        rw [pow_succ']
        exact (mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans hg)
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt ((n:ℝ)^2 / u.d.test.p) (by norm_num : (1:ℝ) < 2)
    obtain ⟨v,hv,hp⟩ := grow i
    have hq := (v.history.count c.C_ge h.lp h.T_ge hs.le).1.trans_lt hPB
    exact ((div_lt_iff₀ u.price_pos).mp hi).not_ge
      (hq.le.trans' ((le_mul_of_one_le_right v.price_pos.le (hm v hv)).trans' hp))
  obtain ⟨v,_,hv⟩ := stop
  exact v.terminal c.C_ge h.lp h.T_ge hs.le heta hv

/-- The same constants work along the entire tail of the sequence.
The first restriction, signing, common functional and joint bound
are established by first_step. Continuation begins at the next input. -/
def GeometricInduction : Prop :=
  ∀ d k : ℕ → ℕ, Tendsto d atTop atTop → (∀ i, 0 < k i) → (∀ i, k i ≤ d i) →
    Tendsto (fun i => deficit (d i) (k i)) atTop atTop →
      ∃ (c : Constants) (l : ℕ) (scale : SigningScale c l) (hc : c.startSize ≤ c.C₀),
        ∀ᶠ i in atTop, ∀ (a : Fin (k i) → Fin (d i) → ℝ) (b : Fin (k i) → ℝ)
          (ha : ∀ j r, a j r ≠ 0), (∀ j x, score (a j) (b j) (point x) ≠ 0) →
          ∀ h : Ready c l (d i) (k i),
            Restrictions (Classical.choice (first_step b ha h scale hc))

theorem bound_of_restrictions (h : GeometricInduction) : StrongBound := by
  apply bound_of_terminal
  intro d hd hD
  let d' (i) := max 1 (d i)
  have he : d' =ᶠ[atTop] d := by
    filter_upwards [hd.eventually (eventually_ge_atTop 1)] with i hi
    exact max_eq_right hi
  have hd' := hd.congr' he.symm
  let k (i) := S (d' i)
  have hD' : Tendsto (fun i => deficit (d' i) (k i)) atTop atTop := by
    apply hD.congr'
    filter_upwards [he] with i hi
    simp only [k,hi]
  have hn (i) : 0 < d' i := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨c,l,scale,hsize,hr⟩ := h d' k hd' (fun i => S_pos (hn i)) (fun i => S_le_n _) hD'
  have hc := zero_lt_one.trans_le c.C_ge
  have hη := (eta2_zero hd' hD').const_mul c.C
  rw [mul_zero] at hη
  refine ⟨8*c.C,by positivity,?_⟩
  filter_upwards [he,hr,eventually_ready hd' (fun i => S_pos (hn i)) hD' c l,
    (slack_grows hd' hD').eventually (eventually_gt_atTop (8*c.C)),
    hη.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < (1/100:ℝ)^2))]
      with i hi hr hready hs hsmall
  rw [← hi]
  intro a b _ ha hb
  exact (hr a b ha hb hready).terminal hs hsmall.le

end Slicing.Manuscript
end
end

@[expose] public section

/-! # The second restriction
On every counterexample sequence there is a tail where the first
two signed faces exist, with the same absolute constants for every
family at a given dimension. The statement is independent of any continuation hypothesis. -/
noncomputable section
namespace Slicing.Manuscript
open Finset Filter RealMove StopLog
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K : ℝ}

structure SecondStep (s : FirstStep a b c l) (K : ℝ) where
  q : SecondInput s K
  r : SecondSigned q
  size : (q.pins.card:ℝ) ≤ c.secondTotal*k/lam n k
  columns : ∀ i ∉ q.pins, (∑ j ∈ univ \ r.E,
    (a j i)^2/(score (a j) (b j) r.x)^2) ≤ c.C*eta2 n k

namespace SecondStep
variable (v : SecondStep s K)

def d : Allowance n k := v.q.face v.q.pins v.r.x v.r.E

theorem eq4 (D : Space n) (U : Factor n n) (had : v.d.test.admissible D U) :
    v.d.test.payoff D U ≤ v.d.baseline.best + v.d.beta :=
  sub_nonneg.mp (v.d.gap_nonneg had)

theorem eq5 : v.d.beta + c.Cf*T n*v.r.E.card + c.Ch*T n*v.r.E.card ≤ s.budget K/2 :=
  v.r.joint

theorem separated (j : Fin k) (hj : j ∉ v.r.E) : 0 < |score (a j) (b j) v.r.x| := by
  have hh := v.r.rel j hj
  apply abs_pos.mpr
  intro he
  simp only [he,zero_div,zero_sub,abs_neg,abs_one] at hh
  have ht := s.q.f.o.large
  have hu : 1 < T n^15 := one_lt_pow₀ (by linarith only [ht.ht]) (by decide)
  exact hu.not_ge (by simpa only [one_mul] using (le_div_iff₀ (zero_lt_one.trans hu)).mp hh)

theorem terminal (hC : c.secondTotal ≤ 8*c.C)
    (heta : c.C*eta2 n k ≤ (1/100:ℝ)^2) (h : v.d.joint < 1) :
    TerminalFace a b (8*c.C) := by
  have he : v.r.E = ∅ := v.d.no_exceptions h
  have hp := s.q.f.o.large.price_pos
  refine ⟨v.q.pins,v.r.x,v.size.trans (by gcongr),fun i => ?_,v.r.pinned,fun j =>
    abs_pos.mp (v.separated j (by simp [he])), fun i hi => ?_⟩
  · by_cases hi : i ∈ v.q.pins
    · exact (v.r.pinned i hi).le
    · exact (v.r.small i hi).trans (by norm_num)
  · simpa only [he,sdiff_empty] using (v.columns i hi).trans heta

end SecondStep

theorem second_step (s : FirstStep a b c l) (hK : 0 ≤ K) (hK' : K ≤ 100)
    (hc : c.cR ≤ 1/10^15) (hr : SecondReady c l n k) : Nonempty (SecondStep s K) := by
  obtain ⟨q⟩ := second_input s hK hc (by linarith only [hr.hM,sq_nonneg c.M])
  obtain ⟨r⟩ := second_signed q hK hK' hc hr
  exact ⟨⟨q,r,q.pins_le hK',q.columns hr.hM r.sub r.frame r.floor r.rel⟩⟩

theorem second_restriction_along {d k : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hk : ∀ i, 0 < k i) (hD : Tendsto (fun i => deficit (d i) (k i)) atTop atTop) :
    ∃ (c : Constants) (l : ℕ), ∀ᶠ i in atTop,
      ∀ (a : Fin (k i) → Fin (d i) → ℝ) (b : Fin (k i) → ℝ),
        (∀ j r, a j r ≠ 0) → ∃ s : FirstStep a b c l,
          ∀ K, 0 ≤ K → K ≤ 100 → Nonempty (SecondStep s K) := by
  obtain ⟨c,l,⟨scale⟩,hc,hr⟩ := compatible_second
  refine ⟨c,l,?_⟩
  filter_upwards [eventually_second hd hk hD c l] with i hi
  intro a b ha
  obtain ⟨s⟩ := first_step b ha hi.first scale hc
  exact ⟨s,fun _ hK hK' => second_step s hK hK' hr hi⟩

end Slicing.Manuscript
end
end
