module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Slicing.EarlyUnmarked
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! # A single sequence of upper tests in §14

At backward depth ℓ the price is the endpoint price divided by 2^ℓ.
Because the strip height is at most two, (73) passes at least the price
at the next depth to the next gap. This avoids estimating a product
of inverse strip heights. -/
noncomputable section
namespace Slicing.Manuscript.Follow
open Finset

def atDepth (p : ℝ) (l : ℕ) : ℝ := p / 2^l

theorem atDepth_nn {p : ℝ} (hp : 0 ≤ p) (l : ℕ) : 0 ≤ atDepth p l :=
  div_nonneg hp (by positivity)

theorem atDepth_succ (p : ℝ) (l : ℕ) : atDepth p (l+1) = atDepth p l / 2 := by
  rw [atDepth, atDepth, pow_succ, div_div]

theorem growth {T : ℝ} {d : ℕ} (ht : 0 < T) (hd : (d:ℝ) ≤ 5*T) :
    (1+1/T)^d ≤ Real.exp 5 := by
  calc
    _ ≤ (Real.exp (1/T))^d := by
      apply pow_le_pow_left₀ (by positivity)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_div_assoc, mul_one, div_le_iff₀ ht]
      exact hd

theorem telescope (g q c : ℕ → ℝ) {r : ℝ} (hr : 1 ≤ r) {d : ℕ}
    (hq : ∀ i, 0 ≤ q i) (hc : ∀ i, 0 ≤ c i)
    (hstep : ∀ i < d, g (i+1) + q i ≤ r*g i + c i) :
    g d + ∑ i ∈ range d, q i ≤ r^d * (g 0 + ∑ i ∈ range d, c i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := ih fun i hi => hstep i (Nat.lt_succ_of_lt hi)
    have hsq : 0 ≤ ∑ i ∈ range d, q i := sum_nonneg (fun i _ => hq i)
    rw [sum_range_succ, sum_range_succ, ← add_assoc (g 0), mul_add]
    have h₁ := mul_le_mul_of_nonneg_left hs (zero_le_one.trans hr)
    rw [← mul_assoc, ← pow_succ'] at h₁
    linarith only [hstep d (Nat.lt_succ_self _), h₁, le_mul_of_one_le_left hsq hr,
      le_mul_of_one_le_left (hc d) (one_le_pow₀ hr (n := d+1))]

theorem one_path (G q m c : ℕ → ℝ) {T p : ℝ} {d : ℕ}
    (hp : 0 ≤ p) (ht : 0 < T) (hd : (d:ℝ) ≤ 5*T)
    (hg : ∀ i, 0 ≤ G i) (hq : ∀ i, 0 ≤ q i) (hc : ∀ i, 0 ≤ c i)
    (hm : ∀ i < d, 0 < m i ∧ m i ≤ 2)
    (h73 : ∀ i < d, atDepth p i * (G (i+1) / m i + q i) ≤
      (1+1/T) * (atDepth p i * G i) + c i) :
    (∑ i ∈ range d, atDepth p i * q i) ≤
      Real.exp 5 * (p * G 0 + ∑ i ∈ range d, c i) := by
  have hg' (i : ℕ) := mul_nonneg (atDepth_nn hp i) (hg i)
  have hq' (i : ℕ) := mul_nonneg (atDepth_nn hp i) (hq i)
  have ha : 1 ≤ 1+1/T := le_add_of_nonneg_right (by positivity)
  have hs (i) (hi : i < d) : atDepth p (i+1)*G (i+1) + atDepth p i*q i ≤
      (1+1/T) * (atDepth p i * G i) + c i := by
    rw [atDepth_succ, div_mul_eq_mul_div, mul_div_assoc, ← mul_add]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left
      (div_le_div_of_nonneg_left (hg _) (hm i hi).1 (hm i hi).2) _) (atDepth_nn hp i)).trans
      (h73 i hi)
  have h := telescope (fun i => atDepth p i * G i) (fun i => atDepth p i*q i)
    c ha hq' hc hs
  rw [show atDepth p 0 = p by simp [atDepth]] at h
  exact (le_add_of_nonneg_left (hg' d)).trans (h.trans (mul_le_mul_of_nonneg_right
    (growth ht hd) (add_nonneg (mul_nonneg hp (hg _)) (sum_nonneg fun i _ => hc i))))

end Slicing.Manuscript.Follow
end
end

@[expose] public section

/-! # Iteration to the first payment or freeze, §14
Use the affine bound 1 + 40s for the amplification after total increment s
at most 1/40. This also accounts for all the intermediate jumps. -/
namespace Slicing.Jump
open Finset
variable {N : ℕ} {scale : ℝ} {H W D P : ℕ → ℝ}

theorem iterate (hs : 0 < scale) (h0 : H 0 ≤ 2*scale)
    (hn : ∀ i < N, 0 ≤ W i) (hd : ∀ i < N, 0 ≤ D i)
    (ht : ∑ i ∈ range N, D i ≤ 1/40)
    (hstep : ∀ i < N, H (i+1) ≤ (1+20*D i)*H i + 1000*scale*W i) :
    H N ≤ (1 + 40 * ∑ i ∈ range N, D i) * (2*scale + 1000*scale*∑ i ∈ range N, W i) := by
  induction N with
  | zero => simpa using h0
  | succ m ih =>
    have hd' := hd m (Nat.lt_succ_self _)
    have hw' := hn m (Nat.lt_succ_self _)
    have hd0 : 0 ≤ ∑ i ∈ range m, D i :=
      sum_nonneg fun i hi => hd i (Nat.lt_succ_of_lt (mem_range.mp hi))
    have hw0 : 0 ≤ ∑ i ∈ range m, W i :=
      sum_nonneg fun i hi => hn i (Nat.lt_succ_of_lt (mem_range.mp hi))
    rw [sum_range_succ] at ht
    have h40 : ∑ i ∈ range m, D i ≤ 1/40 := by linarith only [ht,hd']
    have hprev := ih (fun i h => hn i (Nat.lt_succ_of_lt h))
      (fun i h => hd i (Nat.lt_succ_of_lt h)) h40
      (fun i h => hstep i (Nat.lt_succ_of_lt h))
    let s := ∑ i ∈ range m, D i
    let b := 2*scale + 1000*scale*∑ i ∈ range m, W i
    have hs0 : 0 ≤ s := hd0
    have hb : 0 ≤ b := by unfold b; positivity
    have hmul : (1+20*D m)*(1+40*s) ≤ 1+40*(s+D m) := by
      change s ≤ 1/40 at h40
      linarith only [mul_le_mul_of_nonneg_right h40 hd']
    rw [sum_range_succ, sum_range_succ]
    have hlast : 0 ≤ (s+D m) * (1000*scale*W m) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hmul hb
    unfold s b at h1
    unfold s at hlast
    linarith only [hstep m (Nat.lt_succ_self _), h1, hlast,
      mul_le_mul_of_nonneg_left hprev (by positivity : 0 ≤ 1+20*D m)]

/-- The parameter scale is Rⱼ / pₛ, W is the expected jump w / d on
continuing rows, D is Δ + u, and P is the probability of payment at that depth. -/
theorem paid (hs : 0 < scale) (hP : ∀ i < N, 0 ≤ P i)
    (hlow : 50*scale*(1-∑ i ∈ range N, P i) ≤ H N) (h0 : H 0 ≤ 2*scale)
    (hn : ∀ i < N, 0 ≤ W i) (hd : ∀ i < N, 0 ≤ D i)
    (ht : ∑ i ∈ range N, D i ≤ 1/40)
    (hstep : ∀ i < N, H (i+1) ≤ (1+20*D i)*H i + 1000*scale*W i) :
    1 ≤ 50 * ∑ i ∈ range N, (P i + W i) := by
  have hW : 0 ≤ ∑ i ∈ range N, W i := sum_nonneg fun i hi => hn i (mem_range.mp hi)
  have hpay : 0 ≤ ∑ i ∈ range N, P i := sum_nonneg fun i hi => hP i (mem_range.mp hi)
  have hu := iterate hs h0 hn hd ht hstep
  have h2 : 1 + 40 * ∑ i ∈ range N, D i ≤ 2 := by linarith only [ht]
  have h := hlow.trans (hu.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
  rw [sum_add_distrib]
  apply le_of_mul_le_mul_left _ hs
  linarith only [h,mul_nonneg hs.le hpay,mul_nonneg hs.le hW]

end Slicing.Jump
end

@[expose] public section

/-! # The payment of individual rows at an endpoint in §14

A row of bin b represents at most 2⁻ᵇ units of V. It is followed up
to depth b+60. The horizon d is common to all rows, with zero increments
for stopped rows. The scalar input to Jump.paid consists of expectations
along this one sequence of conditional upper exits. -/
noncomputable section
namespace Slicing.Manuscript.Follow
open Finset

def height (l b : ℕ) := (2:ℝ)^l / (2^60 * 2^b)

theorem height_nn (l b : ℕ) : 0 ≤ height l b := by unfold height; positivity

theorem height_le {l b : ℕ} (h : l < b+60) : height l b ≤ 1 := by
  unfold height
  rw [← pow_add, add_comm 60]
  exact div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) h.le) (by positivity)

theorem height_identity (p : ℝ) (l b : ℕ) :
    p/2^b = 2^60 * (atDepth p l * height l b) := by
  unfold atDepth height
  field_simp

structure Row (p : ℝ) (d : ℕ) where
  value : ℝ
  bin : ℕ
  bound : value ≤ 1/2^bin
  pay : ℕ → ℝ
  jump : ℕ → ℝ
  missing : ℕ → ℝ
  pay_nn : ∀ l, 0 ≤ pay l
  jump_nn : ∀ l, 0 ≤ jump l
  miss_nn : ∀ l, 0 ≤ missing l
  stop : ∀ l < d, bin+60 ≤ l → jump l + missing l = 0
  follow : 1 ≤ ∑ l ∈ range d, missing l ∨
    ∃ H D : ℕ → ℝ,
      50*(2^bin/p)*(1-∑ l ∈ range d, pay l) ≤ H d ∧
      H 0 ≤ 2*(2^bin/p) ∧
      (∀ l < d, 0 ≤ D l) ∧ (∑ l ∈ range d, D l) ≤ 1/40 ∧
      ∀ l < d, H (l+1) ≤ (1+20*D l)*H l + 1000*(2^bin/p)*jump l

namespace Row
variable {p : ℝ} {d : ℕ} (r : Row p d)

def saving (l : ℕ) := height l r.bin * r.pay l + r.jump l

theorem saving_nn (l : ℕ) : 0 ≤ r.saving l :=
  add_nonneg (mul_nonneg (height_nn _ _) (r.pay_nn _)) (r.jump_nn _)

theorem paid (hp : 0 < p) :
    1 ≤ 50 * ∑ l ∈ range d, (r.pay l + r.jump l + r.missing l) := by
  rw [sum_add_distrib]
  rcases r.follow with h | ⟨H,D,hf,h₀,hd,hs,ht⟩
  · have hh : 0 ≤ ∑ l ∈ range d, (r.pay l + r.jump l) :=
      sum_nonneg fun l _ => add_nonneg (r.pay_nn l) (r.jump_nn l)
    linarith only [h,hh]
  have hh := Jump.paid (H := H) (D := D) (P := r.pay) (W := r.jump)
    (by positivity : 0 < 2^r.bin/p) (fun l _ => r.pay_nn l) hf h₀
    (fun l _ => r.jump_nn l) hd hs ht
  exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (sum_nonneg (fun l _ => r.miss_nn l))) (by norm_num))

theorem weighted (hp : 0 < p) :
    p * r.value ≤ (50 * 2^60) * ∑ l ∈ range d,
      atDepth p l * (r.saving l + r.missing l) := by
  calc
    _ ≤ p / 2^r.bin := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left r.bound hp.le
    _ ≤ (p / 2^r.bin) * (50 * ∑ l ∈ range d, (r.pay l + r.jump l + r.missing l)) :=
      le_mul_of_one_le_right (by positivity) (r.paid hp)
    _ ≤ _ := by
      rw [mul_left_comm, mul_assoc 50]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [mul_sum,mul_sum (a := (2:ℝ)^60)]
      refine sum_le_sum fun l hl => ?_
      have h : height l r.bin * (r.jump l + r.missing l) ≤ r.jump l + r.missing l := by
        rcases lt_or_ge l (r.bin+60) with h|h
        · exact mul_le_of_le_one_left (add_nonneg (r.jump_nn l) (r.miss_nn l)) (height_le h)
        · rw [r.stop l (mem_range.mp hl) h,mul_zero]
      rw [height_identity p l, mul_assoc, mul_assoc (atDepth p l)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (atDepth_nn hp.le l)
      rw [add_assoc, mul_add, saving, add_assoc]
      exact add_le_add_right h _

end Row
end Slicing.Manuscript.Follow
end
end

@[expose] public section

/-! # Overlap of backward windows in §14

The active endpoints are offset by the number of preceding steps. At
each fixed depth the earlier step index is injective on the endpoints
where this depth is present. -/
noncomputable section
namespace Slicing.Manuscript.Follow
open Finset
variable {m : ℕ}

def prior (off : ℕ) (i : Fin m) (l : ℕ) := (off + i.val) - l

theorem fixed_depth (off l : ℕ) (E : ℕ → ℝ) (he : ∀ i, 0 ≤ E i)
    (s : Finset (Fin m)) :
    (∑ i ∈ s, if l ≤ off+i.val then E (prior off i l) else 0) ≤
      ∑ i ∈ range (off+m), E i := by
  rw [← sum_filter]
  let t := s.filter fun i => l ≤ off+i.val
  have hinj : Set.InjOn (fun i : Fin m => prior off i l) t := by
    intro i hi j hj h
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    apply Fin.ext
    change off+i.val-l = off+j.val-l at h
    omega
  rw [← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => he i
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (Nat.add_lt_add_left i.isLt off))

theorem window (off : ℕ) (E : ℕ → ℝ) (he : ∀ i, 0 ≤ E i)
    (d : Fin m → ℕ) (hdepth : ∀ i, d i ≤ off+i.val+1)
    {T : ℝ} (ht : 0 < T) (hd : ∀ i, (d i:ℝ) ≤ 5*T) (s : Finset (Fin m)) :
    (∑ i ∈ s, ∑ l ∈ range (d i), E (prior off i l)) ≤
      5*T * ∑ i ∈ range (off+m), E i := by
  let N := ⌊5*T⌋₊
  let g (i : Fin m) (l : ℕ) := if l ≤ off+i.val then E (prior off i l) else 0
  have step (i : Fin m) :
      (∑ l ∈ range (d i), E (prior off i l)) ≤ ∑ l ∈ range N, g i l := by
    have hsub : range (d i) ⊆ range N := range_mono (Nat.le_floor (hd i))
    refine (sum_congr rfl ?_).trans_le
      (sum_le_sum_of_subset_of_nonneg hsub (f := g i) ?_)
    · intro l hl
      have h : l ≤ off + i.val := Nat.le_of_lt_succ ((mem_range.mp hl).trans_le (hdepth i))
      simp [g,h]
    · intro l _ _
      unfold g
      split
      · exact he _
      · exact le_rfl
  refine (sum_le_sum (fun i _ => step i)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun l _ => fixed_depth off l E he s)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ 5*T))
    (sum_nonneg (fun i _ => he i))

end Slicing.Manuscript.Follow
end
end

@[expose] public section

/-! # From the conditional upper exits in (73) to a single endpoint bound -/
noncomputable section
namespace Slicing.Manuscript.Follow
open Finset

def multiplier (A : ℝ) : ℝ := (50*2^60)*A*Real.exp 5

theorem multiplier_nn {A : ℝ} (ha : 1 ≤ A) : 0 ≤ multiplier A := by
  have ha' := zero_lt_one.trans_le ha
  unfold multiplier
  positivity

/-- All the followed rows use a single sequence of expected gaps G.
The term E is the sum of the weighted step contribution and the weighted
number of absent rows from (76). Rows losing half their squared norm on
the first prescribed set are accounted for separately by lost. -/
structure Endpoint (p v g lost T A : ℝ) (E : ℕ → ℝ) where
  d : ℕ
  hd : (d:ℝ) ≤ 5*T
  k : ℕ
  row : Fin k → Row p d
  split : p*v ≤ lost + p * ∑ j, (row j).value
  G : ℕ → ℝ
  start : G 0 = g
  gaps : ∀ l, 0 ≤ G l
  m : ℕ → ℝ
  heights : ∀ l < d, 0 < m l ∧ m l ≤ 2
  step : ℕ → ℝ
  eq73 : ∀ l < d, G (l+1) / m l + (∑ j, (row j).saving l) / A ≤
    (1+1/T) * G l + step l
  earlier : ∀ l < d, atDepth p l * (step l + ∑ j, (row j).missing l) ≤ E l

namespace Endpoint
variable {p v g lost T A : ℝ} {E : ℕ → ℝ} (u : Endpoint p v g lost T A E)

def q (l : ℕ) := (∑ j, ((u.row j).saving l + (u.row j).missing l)) / A

theorem q_nn (ha : 1 ≤ A) (l) : 0 ≤ u.q l := by
  apply div_nonneg _ (zero_le_one.trans ha)
  exact sum_nonneg fun j _ => add_nonneg ((u.row j).saving_nn l) ((u.row j).miss_nn l)

theorem weighted_step (hp : 0 < p) (ha : 1 ≤ A) (l) (hl : l < u.d) :
    atDepth p l * (u.G (l+1)/u.m l + u.q l) ≤
      (1+1/T) * (atDepth p l * u.G l) + E l := by
  have hmiss : 0 ≤ ∑ j, (u.row j).missing l :=
    sum_nonneg fun j _ => (u.row j).miss_nn l
  have hdiv := div_le_self hmiss ha
  have h : u.G (l+1)/u.m l + u.q l ≤ (1+1/T)*u.G l +
      (u.step l + ∑ j, (u.row j).missing l) := by
    rw [q,sum_add_distrib,add_div]
    linarith only [hdiv,u.eq73 l hl]
  apply (mul_le_mul_of_nonneg_left h (atDepth_nn hp.le l)).trans
  rw [mul_add,mul_left_comm (atDepth p l) (1+1/T)]
  exact add_le_add_right (u.earlier l hl) _

theorem rows (hp : 0 < p) (ha : 1 ≤ A) :
    p * (∑ j, (u.row j).value) ≤
      (50*2^60)*A * ∑ l ∈ range u.d, atDepth p l * u.q l := by
  rw [mul_sum, mul_assoc (50 * 2 ^ 60) A]
  refine (sum_le_sum (fun j _ => (u.row j).weighted hp)).trans_eq ?_
  rw [← mul_sum, sum_comm, mul_sum (a := A)]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [← mul_sum, q, mul_left_comm A, mul_div_cancel₀ _ (zero_lt_one.trans_le ha).ne']

theorem estimate (hp : 0 < p) (ha : 1 ≤ A) (ht : 0 < T) (he : ∀ l, 0 ≤ E l) :
    p*v ≤ lost + multiplier A * (p*g + ∑ l ∈ range u.d, E l) := by
  have h := one_path u.G u.q u.m E hp.le ht u.hd u.gaps (u.q_nn ha) he u.heights
    (u.weighted_step hp ha)
  rw [u.start] at h
  refine u.split.trans (add_le_add_right ((u.rows hp ha).trans ?_) _)
  rw [multiplier, mul_assoc _ (Real.exp 5)]
  have ha' := zero_lt_one.trans_le ha
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Endpoint
end Slicing.Manuscript.Follow
end
end

@[expose] public section

/-! # Lemma 4, the finite sum in (78)

For every choice of endpoint tests, and every subset of endpoints, the
expected charges in (73) give (78). Only the step contributions from (75)
and the missing rows from (76) are multiplied by the length of a window.
The endpoint gap occurs once. -/
noncomputable section
namespace Slicing.Manuscript.Follow
open Finset

variable {m : ℕ} {α : Fin m → Type}

/-- Here E i majorizes pᵢ(Cᵢ + number of omitted rows at step i).
The term lost i is the weighted bound for the rows losing over half of
their squared norm on the first prescribed deletion set at endpoint i. -/
structure Bounds (price : Fin m → ℝ) (V gap : ∀ i, α i → ℝ) (T Z C : ℝ) where
  A : ℝ
  ha : 1 ≤ A
  ht : 1 ≤ T
  hz : 0 ≤ Z
  coefficient : A + multiplier A * (1+5*A) ≤ C
  off : ℕ
  E : ℕ → ℝ
  lost : Fin m → ℝ
  pos : ∀ i, 0 < price i
  e_nn : ∀ i, 0 ≤ E i
  lost_nn : ∀ i, 0 ≤ lost i
  earlier : (∑ i ∈ range (off+m), E i) ≤ A*Z
  move : (∑ i, lost i) ≤ A*Z
  path : ∀ i, ∀ t : α i, Endpoint (price i) (V i t) (gap i t) (lost i) T A
    (fun l => E (prior off i l))
  depth : ∀ i t, (path i t).d ≤ off+i.val+1

namespace Bounds
variable {price : Fin m → ℝ} {V gap : ∀ i, α i → ℝ} {T Z C : ℝ}
    (b : Bounds price V gap T Z C)

include b in
theorem eq78 (s : Finset (Fin m)) (f : ∀ i, α i) :
    (∑ i ∈ s, price i * V i (f i)) ≤
      C * (T * Z + ∑ i ∈ s, price i * gap i (f i)) := by
  have hA := zero_le_one.trans b.ha
  have hT := zero_lt_one.trans_le b.ht
  have hM := multiplier_nn b.ha
  let g := ∑ i ∈ s, price i * gap i (f i)
  have hgap (i) : 0 ≤ gap i (f i) := by
    rw [← (b.path i (f i)).start]
    exact (b.path i (f i)).gaps 0
  have hg : 0 ≤ g := sum_nonneg fun i _ => mul_nonneg (b.pos i).le (hgap i)
  have hwin := window b.off b.E b.e_nn (fun i => (b.path i (f i)).d)
    (fun i => b.depth i (f i)) hT (fun i => (b.path i (f i)).hd) s
  have hcost := hwin.trans (mul_le_mul_of_nonneg_left b.earlier (by positivity))
  have hlost : (∑ i ∈ s, b.lost i) ≤ b.A * (T*Z) := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun i _ _ => b.lost_nn i)).trans
    exact b.move.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left b.hz b.ht) hA)
  have hmain := sum_le_sum (s := s) fun i _ =>
    (b.path i (f i)).estimate (b.pos i) b.ha hT (fun _ => b.e_nn _)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib] at hmain
  have htz := mul_nonneg hT.le b.hz
  refine hmain.trans ((add_le_add hlost (mul_le_mul_of_nonneg_left
    (add_le_add_right hcost g) hM)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b.coefficient (add_nonneg htz hg))
  change b.A * (T*Z) + multiplier b.A * (g + 5*T * (b.A*Z)) ≤
    (b.A + multiplier b.A * (1+5*b.A)) * (T*Z + g)
  linarith only [mul_nonneg hA hg, mul_nonneg hM htz, mul_nonneg hM (mul_nonneg hA hg)]

end Bounds
end Slicing.Manuscript.Follow
end
end

@[expose] public section

/-! # Supplying the data of Lemma 4 from the prefix estimates

At a late endpoint the weighted number of rows discarded on J₀
is bounded by pC, since their unweighted number is O(L⁻²⁰ E),
a ≥ 1/L and (16) holds. Apply the reserve telescope of §13 once to
this sum, and again to the step terms in (73). -/
noncomputable section
namespace Slicing.Manuscript.Follow
open Finset
variable {initial extra err K pB : ℝ} (u : BudgetRun initial extra err K pB)

def reserveAt (i : ℕ) := max (u.p i * u.Cs i) 0

theorem reserveAt_nonneg (i : ℕ) : 0 ≤ reserveAt u i := le_max_right _ _

theorem reserveAt_eq {i : ℕ} (hi : i < u.n) : reserveAt u i = u.p i * u.Cs i :=
  max_eq_left (mul_nonneg (u.p_pos i hi.le).le (u.eq16 i hi).1)

/-- The first discard on any set D of unit rows. The hypothesis hcol
is the squared column bound on the input list, restricted to D. -/
theorem discard_weight {n k : ℕ} {i : ℕ} (hi : i < u.n)
    (a : Fin k → Fin n → ℝ) (J : Finset (Fin n)) (D : Finset (Fin k)) {U : ℝ}
    (hloss : ∀ j ∈ D, 1/2 ≤ ∑ t ∈ J, (a j t)^2)
    (hcol : ∀ t ∈ J, ∑ j ∈ D, (a j t)^2 ≤ U / u.p i)
    (hsize : 2 * (J.card:ℝ) * U ≤ u.p i * (u.c * (u.a i * u.E i)))
    (hpen : 0 ≤ u.Φ i + u.PiPenalty i + u.star i) :
    u.p i * (D.card:ℝ) ≤ reserveAt u i := by
  have h := sum_le_sum hloss
  rw [sum_const,nsmul_eq_mul,sum_comm] at h
  have h' := h.trans (sum_le_sum hcol)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc (J.card:ℝ) U,le_div_iff₀ (u.p_pos i hi.le)] at h'
  have h2 : u.c * (u.a i * u.E i) ≤ u.Cs i := by
    linarith only [(u.eq16 i hi).2,mul_nonneg u.c_pos.le hpen]
  rw [reserveAt_eq u hi]
  linarith only [h',hsize,mul_le_mul_of_nonneg_left h2 (u.p_pos i hi.le).le]

variable {Z : ℝ}

theorem reserve_sum (hZ : Z = initial + extra + err) {m : ℕ} (hm : m ≤ u.n) :
    2 * ∑ i ∈ range m, reserveAt u i ≤ 3 * (K*Z) := by
  have e : ∑ i ∈ range m, reserveAt u i = ∑ i ∈ range m, u.p i * u.Cs i :=
    sum_congr rfl fun i hi => reserveAt_eq u ((mem_range.mp hi).trans_le hm)
  rw [e]
  exact u.Cs_sum m hm hZ

variable {m off : ℕ}

theorem terminal_sum (hZ : Z = initial + extra + err) (hm : off + m ≤ u.n) :
    2 * ∑ i : Fin m, reserveAt u (off+i.val) ≤ 3 * (K*Z) := by
  have hinj : Set.InjOn (fun i : Fin m => off+i.val) ↑(univ : Finset (Fin m)) :=
    fun _ _ _ _ h => Fin.ext (Nat.add_left_cancel h)
  apply le_trans _ (reserve_sum u hZ hm)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => reserveAt_nonneg u i
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Nat.add_lt_add_left j.isLt off)

variable {α : Fin m → Type} {price : Fin m → ℝ} {V gap : ∀ i, α i → ℝ} {T C : ℝ}

/-- Endpoints start at the first input with active penalty. O i counts
omitted rows on step i with the price already included. -/
def Bounds.of_budget {A B : ℝ} (hZ : Z = initial + extra + err) (hm : off+m ≤ u.n)
    (ht : 1 ≤ T) (ha : 1 ≤ A) (hB : 0 ≤ B) (hab : 3*K+2*B ≤ 2*A)
    (hc : A + multiplier A * (1+5*A) ≤ C)
    (hp : ∀ i, price i = u.p (off+i.val))
    (O : ℕ → ℝ) (hO : ∀ i, 0 ≤ O i) (hsum : (∑ i ∈ range (off+m), O i) ≤ B*Z)
    (path : ∀ i, ∀ t : α i, Endpoint (price i) (V i t) (gap i t)
      (reserveAt u (off+i.val)) T A (fun l => reserveAt u (prior off i l) + O (prior off i l)))
    (hd : ∀ i t, (path i t).d ≤ off+i.val+1) : Bounds price V gap T Z C where
  A := A
  ha := ha
  ht := ht
  hz := u.Z_nn hZ
  coefficient := hc
  off := off
  E := fun i => reserveAt u i + O i
  lost := fun i => reserveAt u (off+i.val)
  pos := fun i => (hp i).trans_gt (u.p_pos _ ((Nat.add_lt_add_left i.isLt off).le.trans hm))
  e_nn := fun i => add_nonneg (reserveAt_nonneg u i) (hO i)
  lost_nn := fun i => reserveAt_nonneg u _
  earlier := by
    rw [sum_add_distrib]
    linarith only [reserve_sum u hZ hm,hsum,mul_le_mul_of_nonneg_right hab (u.Z_nn hZ)]
  move := by
    linarith only [terminal_sum u hZ hm,mul_le_mul_of_nonneg_right hab (u.Z_nn hZ),
      mul_nonneg hB (u.Z_nn hZ)]
  path := path
  depth := hd

end Slicing.Manuscript.Follow
end
end

@[expose] public section

/-! # The local data in the proof of Lemma 4 -/
noncomputable section
namespace Slicing.Manuscript.Follow
open Finset
variable {initial extra err K pB : ℝ}

/-- The endpoint lies at index s in the global budget chronology.
No restart occurs inside the backward window. All scalar expectations
and all expected gaps are along the same sequence of upper tests. -/
structure Passage (u : BudgetRun initial extra err K pB) (absent : ℕ → ℝ)
    (s : ℕ) (p v g T A : ℝ) where
  input : s < u.n
  price : p = u.p s
  d : ℕ
  depth : d ≤ s+1
  hd : (d:ℝ) ≤ 5*T
  run : ∀ l < d, s-l ∉ u.restart
  k : ℕ
  row : Fin k → Row p d
  split : p*v ≤ reserveAt u s + p * ∑ j, (row j).value
  G : ℕ → ℝ
  start : G 0 = g
  gaps : ∀ l, 0 ≤ G l
  a_small : ∀ l < d, u.a (s-l) ≤ 1/100
  eq73 : ∀ l < d, G (l+1) / (2*(1-5*u.a (s-l))) +
      (∑ j, (row j).saving l) / A ≤ (1+1/T) * G l + u.Cs (s-l)
  omitted : ∀ l < d, ∑ j, (row j).missing l ≤ absent (s-l)

namespace Passage
variable {u : BudgetRun initial extra err K pB} {absent : ℕ → ℝ}
    {s : ℕ} {p v g T A : ℝ} (x : Passage u absent s p v g T A)

theorem price_at {l : ℕ} (hl : l < x.d) :
    atDepth p l = u.p (s-l) := by
  induction l with
  | zero => simpa [atDepth] using x.price
  | succ l ih =>
    have hdepth := x.depth
    have h := (u.step (s-(l+1)) ((Nat.sub_le s (l+1)).trans_lt x.input)
      (x.run (l+1) hl)).1
    rw [show s-(l+1)+1 = s-l by omega] at h
    rw [atDepth_succ, ih (Nat.lt_of_succ_lt hl), h]
    ring

def endpoint (x : Passage u absent s p v g T A) (O : ℕ → ℝ) (hO : ∀ i < u.n, u.p i * absent i ≤ O i) :
    Endpoint p v g (reserveAt u s) T A (fun l => reserveAt u (s-l) + O (s-l)) where
  d := x.d
  hd := x.hd
  k := x.k
  row := x.row
  split := x.split
  G := x.G
  start := x.start
  gaps := x.gaps
  m := fun l => 2*(1-5*u.a (s-l))
  heights := by
    intro l hl
    have hi : s-l < u.n := (Nat.sub_le _ _).trans_lt x.input
    exact ⟨by linarith only [x.a_small l hl],by linarith only [u.a_nn _ hi]⟩
  step := fun l => u.Cs (s-l)
  eq73 := x.eq73
  earlier := by
    intro l hl
    have hi : s-l < u.n := (Nat.sub_le _ _).trans_lt x.input
    rw [x.price_at hl,mul_add,reserveAt_eq u hi]
    exact add_le_add_right ((mul_le_mul_of_nonneg_left (x.omitted l hl)
      (u.p_pos _ hi.le).le).trans (hO _ hi)) _

end Passage
end Slicing.Manuscript.Follow
end
end

@[expose] public section

/-! # Lemma 4 using the actual budget and mark recurrences -/
noncomputable section
namespace Slicing.Manuscript.Follow
open Finset
variable {initial extra err K pB : ℝ} {u : BudgetRun initial extra err K pB}

/-- Every row outside the list K is an input exception, marked, or a failure.
The sum X + (ε X + d) + e is at most twice X + d + e. -/
def absent (z : u.MarkData) (i : ℕ) :=
  2 * (z.X i + z.fail i + z.exceptional i)

theorem absent_bound (z : u.MarkData) (i) (hi : i ≤ u.n) :
    z.X i + (z.ε*z.X i + z.fail i) + z.exceptional i ≤ absent z i := by
  unfold absent
  linarith only [z.X_nn i hi, z.fail_nn i hi, z.exceptional_nn i hi,
    mul_le_mul_of_nonneg_right z.eps (z.X_nn i hi)]

def omittedWeight (z : u.MarkData) (i : ℕ) :=
  if i ≤ u.n then u.p i * absent z i else 0

theorem omittedWeight_nn (z : u.MarkData) (i) : 0 ≤ omittedWeight z i := by
  unfold omittedWeight
  split
  · next hi =>
    exact mul_nonneg (u.p_pos i hi).le (mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (z.X_nn i hi) (z.fail_nn i hi)) (z.exceptional_nn i hi)))
  · exact le_rfl

theorem omittedWeight_eq (z : u.MarkData) (i) (hi : i ≤ u.n) :
    omittedWeight z i = u.p i * absent z i := ite_eq_left hi

variable {B Z : ℝ}

theorem omitted_sum (z : u.MarkData) {r : ℕ} (hr : r ≤ u.n)
    (h76 : u.wt (fun i => z.X i + z.fail i + z.exceptional i) ≤ B*Z) :
    (∑ i ∈ range r, omittedWeight z i) ≤ 2*B*Z := by
  have hsub := range_mono (hr.trans (Nat.le_succ _))
  apply (sum_le_sum_of_subset_of_nonneg hsub (f := omittedWeight z)
    (fun i _ _ => omittedWeight_nn z i)).trans
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h76 (by norm_num : (0:ℝ) ≤ 2))
  rw [BudgetRun.wt,mul_sum]
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  rw [omittedWeight_eq z i (Nat.le_of_lt_succ (mem_range.mp hi)),absent,mul_left_comm]

variable {m : ℕ} {α : Fin m → Type}

/-- The upper paths may depend on the endpoint's test. Only one path
is used for all its rows. Each depth uses the price and (15) remainder
at the actual earlier step. -/
structure History (u : BudgetRun initial extra err K pB) (z : u.MarkData)
    (price : Fin m → ℝ) (V gap : ∀ i, α i → ℝ) (T C : ℝ) where
  off : ℕ
  end_le : off+m ≤ u.n
  scale : T = z.T
  prices : ∀ i, price i = u.p (off+i.val)
  A : ℝ
  ha : 1 ≤ A
  major : 3*K + 4*max z.constant 0 ≤ 2*A
  coefficient : A + multiplier A * (1+5*A) ≤ C
  path : ∀ i, ∀ t : α i, Passage u (absent z) (off+i.val) (price i)
    (V i t) (gap i t) T A

namespace History
variable {z : u.MarkData} {price : Fin m → ℝ} {V gap : ∀ i, α i → ℝ} {T C : ℝ}
    (h : History u z price V gap T C)

def bounds (h : History u z price V gap T C) (hZ : Z = initial + extra + err) :
    Bounds price V gap T Z C := by
  have hb : 0 ≤ 2 * max z.constant 0 := mul_nonneg (by norm_num) (le_max_right _ _)
  have hm := h.major
  have hs : u.wt (fun i => z.X i + z.fail i + z.exceptional i) ≤ max z.constant 0 * Z :=
    (z.eq76 hZ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (u.Z_nn hZ))
  exact Bounds.of_budget u hZ h.end_le (h.scale.symm ▸ z.T_ge) h.ha hb
    (by linarith only [hm]) h.coefficient h.prices (omittedWeight z) (omittedWeight_nn z)
    (omitted_sum z h.end_le hs)
    (fun i t => (h.path i t).endpoint (omittedWeight z)
      (fun _ hi => (omittedWeight_eq z _ hi.le).symm.le))
    (fun i t => (h.path i t).depth)

include h in
theorem eq78 (hZ : Z = initial + extra + err) (s : Finset (Fin m)) (f : ∀ i, α i) :
    (∑ i ∈ s, price i * V i (f i)) ≤
      C * (T * Z + ∑ i ∈ s, price i * gap i (f i)) :=
  (h.bounds hZ).eq78 s f

end History
end Slicing.Manuscript.Follow
end
end

@[expose] public section

/-! # From the cutoff in V to the dyadic probe heights of (72) -/
noncomputable section
namespace Slicing.Manuscript.Follow
open Real

variable {L p D : ℝ} {b : ℕ}

/-- The common integer depth can be taken as ⌊5T⌋. -/
theorem scale (hl : 1 ≤ L) (ht : 120 ≤ log L) (hb : 2^b ≤ L^(5/2:ℝ)) :
    b+60 ≤ ⌊5*log L⌋₊ ∧
    ∀ l < b+60, 1/L^3 ≤ height l b ∧ height l b ≤ 1/2 := by
  have hL := zero_lt_one.trans_le hl
  have hlog := Real.log_le_log (by positivity) hb
  rw [Real.log_pow, Real.log_rpow hL] at hlog
  have hi : 2^60 * (2:ℝ)^b ≤ L^3 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
    push_cast
    linarith only [hlog,ht,Real.log_two_lt_d9]
  constructor
  · apply Nat.le_floor
    push_cast
    have hh : (3:ℝ)/5 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [hlog,ht,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg b)]
  intro l h
  unfold height
  constructor
  · exact (one_div_le_one_div_of_le (by positivity) hi).trans
      (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity))
  · rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,← pow_succ,← pow_add,add_comm 60]
    exact pow_le_pow_right₀ (by norm_num) h

theorem choose_bin (hl : 1 ≤ L) (ht : 120 ≤ log L) (hp : 0 < p) (hD : 0 < D)
    (hcut : 1/L^(5/2:ℝ) ≤ 1/(p*D)) :
    ∃ b : ℕ, 1/2^(b+1) < min 1 (1/(p*D)) ∧ min 1 (1/(p*D)) ≤ 1/2^b ∧
      D ≤ 2*(2^b/p) ∧ b+60 ≤ ⌊5*log L⌋₊ ∧
      ∀ l < b+60, 1/L^3 ≤ height l b ∧ height l b ≤ 1/2 := by
  have hL := zero_lt_one.trans_le hl
  have hh : p*D ≤ L^(5/2:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul] at hcut
    exact hcut
  obtain ⟨b,hb,hb'⟩ := exists_nat_pow_near (le_max_left (1:ℝ) (p*D))
    (by norm_num : (1:ℝ) < 2)
  have hbound := hb.trans (max_le (Real.one_le_rpow hl (by norm_num)) hh)
  have hcomp : min 1 (1/(p*D)) = 1 / max 1 (p*D) := by
    rcases le_total (p*D) 1 with h | h
    · rw [max_eq_left h,div_one,min_eq_left ((one_le_div (by positivity)).mpr h)]
    · rw [max_eq_right h,min_eq_right ((div_le_one (by positivity)).mpr h)]
  rw [hcomp]
  refine ⟨b, one_div_lt_one_div_of_lt (by positivity) hb',
    one_div_le_one_div_of_le (by positivity) hb, ?_, scale hl ht hbound⟩
  rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm D,← pow_succ']
  exact ((le_max_right _ _).trans hb'.le)

end Slicing.Manuscript.Follow
end
end

@[expose] public section

/-! # Upper exit with an added covariance rate, §14

The quadratic envelope below bounds both branches of H at once.
After integration it uses only the mean of U and its second moment.
No independence of the random variables U and w is needed. -/
noncomputable section
namespace Slicing.Jump
open Finset

def H (d v : ℝ) := max (d - 2*v) (d / 2)
def nextH (μ ε m v U w : ℝ) :=
  H ((μ+U)^2 + ε^2 + m^2*(v+w)) (m^2*(v+w))

variable {d v μ ε m w U : ℝ}

theorem half (d v : ℝ) : d/2 ≤ H d v := le_max_right _ _
theorem nonneg (hd : 0 ≤ d) (v : ℝ) : 0 ≤ H d v :=
  (div_nonneg hd (by norm_num)).trans (half d v)
theorem upper (hd : 0 ≤ d) (hv : 0 ≤ v) : H d v ≤ d :=
  max_le (by linarith) (by linarith)

theorem nextH_nn (μ ε m U : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ nextH μ ε m v U w := nonneg (by positivity) _

/-- Pointwise control before clipping, valid even for v ≤ d/100.
The second branch follows by completing the square in the increment. -/
theorem envelope (heq : d = μ^2 + ε^2 + v) (hv : 0 ≤ v) (hv' : v ≤ d/100)
    (hm : 19/10 ≤ m) (hm' : m ≤ 2) (hw : 0 ≤ w) (U : ℝ) :
    nextH μ ε m v U w ≤ H d v + 2*μ*U + (11/10)*(U^2-2*v) + 2*w := by
  have hd : d - 2*v ≤ H d v := le_max_left _ _
  have hml := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 19/10) hm 2
  have hmu := pow_le_pow_left₀ (by linarith : 0 ≤ m) hm' 2
  apply max_le
  · linarith only [hd,heq,hv,hw,sq_nonneg U, mul_nonneg (sq_nonneg m) hw,
      mul_le_mul_of_nonneg_right hml hv]
  · linarith only [hd,heq,hv,hv',sq_nonneg ε,sq_nonneg (5*μ+6*U),
      mul_le_mul_of_nonneg_right hmu hv,mul_le_mul_of_nonneg_right hmu hw]

/-- Variance can only drop by the change in denominator when the mean and
floor are held fixed. -/
theorem variance_comparison {b D d' v' vp δ : ℝ}
    (hd : 0 ≤ D) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hb : b ≤ (1+δ)*D)
    (ht : |d'-b| ≤ δ*b) (hv : v ≤ vp) (hs : d'-v' = b-vp) :
    d' ≤ (1+3*δ)*D ∧ v-2*δ*D ≤ v' := by
  have h : δ*b ≤ 2*δ*D := by
    linarith only [mul_le_mul_of_nonneg_left hb hδ,
      mul_le_mul_of_nonneg_right hδ' (mul_nonneg hδ hd)]
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  exact ⟨by linarith, by linarith⟩

/-- A bound covering both denominator tests and the clipping test.
The value on a paid row is set to zero. -/
theorem after_clip {d' v' y δ u : ℝ}
    (hd : 0 ≤ d) (hd' : 0 ≤ d') (v : ℝ)
    (hδ : 0 ≤ δ) (hu : 0 ≤ u) (hs : δ+u ≤ 1/20)
    (hcase : y = 0 ∨ ∃ D dn vn : ℝ, 0 ≤ D ∧ D ≤ (1+u)*d'+2*u*d ∧
      dn ≤ (1+3*δ)*D ∧ v'-2*δ*D ≤ vn ∧ y = H dn vn) :
    y ≤ (1+14*δ+4*u)*H d' v' + 8*u*H d v := by
  have ha := nonneg hd v
  have hb := nonneg hd' v'
  rcases hcase with rfl | ⟨D,dn,vn,hD,hD',hn,hv,rfl⟩
  · positivity
  have h1 : H dn vn ≤ H d' v' + (1+7*δ)*u*(d'+2*d) + 7*δ*d' := by
    have hh := mul_le_mul_of_nonneg_left hD' (by positivity : 0 ≤ 1+7*δ)
    apply max_le
    · linarith only [hh,hn,hv, show d'-2*v' ≤ H d' v' from le_max_left _ _]
    · linarith only [hh,hn,half d' v',mul_nonneg hδ hD,
        mul_nonneg (mul_nonneg (show 0 ≤ 1+7*δ by positivity) hu)
          (by positivity : 0 ≤ d'+2*d),mul_nonneg hδ hd']
  have h2 := mul_le_mul_of_nonneg_right (show 1+7*δ ≤ 2 by linarith)
    (by positivity : 0 ≤ u*(d'+2*d))
  apply h1.trans
  linarith only [h2,mul_le_mul_of_nonneg_left (half d' v') hu,
    mul_le_mul_of_nonneg_left (half d v) hu,mul_le_mul_of_nonneg_left (half d' v') hδ]

/-- Combine the pre-clipping conditional estimate with the loss from the
denominator tests. -/
theorem move {X Y δ u : ℝ}
    (hd : 0 ≤ d) (hv : ℝ) (hδ : 0 ≤ δ) (hu : 0 ≤ u) (hs : δ+u ≤ 1/20)
    (hw : 0 ≤ w) (hx : X ≤ H d hv + 5*w)
    (hy : Y ≤ (1+14*δ+4*u)*X + 8*u*H d hv) :
    Y ≤ (1+20*(δ+u))*H d hv + 10*w := by
  have h1 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1+14*δ+4*u)
  have h2 := mul_le_mul_of_nonneg_right (show 1+14*δ+4*u ≤ 2 by linarith) hw
  have hp := nonneg hd hv
  linarith only [h1,h2,hy,mul_nonneg hδ hp,mul_nonneg hu hp]

open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] {q : Measure Ω} [IsProbabilityMeasure q]

/-- Under the upper-exit law before clipping the increase of expected H
is at most five times the expected added variance rate. -/
theorem exit_expectation {U w : Ω → ℝ}
    (heq : d = μ^2 + ε^2 + v) (hv : 0 ≤ v) (hv' : v ≤ d/100)
    (hm : 19/10 ≤ m) (hm' : m ≤ 2)
    (hu : Integrable U q) (hu2 : Integrable (fun ω => (U ω)^2) q)
    (hw : Integrable w q) (hwn : ∀ᵐ ω ∂q, 0 ≤ w ω)
    (hmean : ∫ ω, U ω ∂q = 0)
    (hvar : ∫ ω, (U ω)^2 ∂q ≤ 2*(v+∫ ω, w ω ∂q)) :
    Integrable (fun ω => nextH μ ε m v (U ω) (w ω)) q ∧
      (∫ ω, nextH μ ε m v (U ω) (w ω) ∂q) ≤ H d v + 5*(∫ ω, w ω ∂q) := by
  let Y (ω : Ω) := nextH μ ε m v (U ω) (w ω)
  let X (ω : Ω) := H d v + 2*μ*U ω + (11/10)*((U ω)^2-2*v) + 2*w ω
  have hXY : Y ≤ᵐ[q] X := hwn.mono fun ω ho => envelope heq hv hv' hm hm' ho _
  have hX₀ := (integrable_const (μ := q) (H d v)).add (hu.const_mul (2*μ))
  have hX₁ := (hu2.sub (integrable_const (2*v))).const_mul (11/10)
  have hX : Integrable X q := (hX₀.add hX₁).add (hw.const_mul 2)
  have hY : Integrable Y q := by
    have a := ((integrable_const (μ := q) v).add hw).const_mul (m^2)
    have b := (((aestronglyMeasurable_const (b := μ)).add hu.aestronglyMeasurable).pow 2).add
      (aestronglyMeasurable_const (b := ε^2))
    have c := b.add a.aestronglyMeasurable
    apply hX.mono' ((c.sub (a.const_mul 2).aestronglyMeasurable).sup
      (c.div₀ (aestronglyMeasurable_const (b := (2:ℝ)))) : AEStronglyMeasurable Y q)
    filter_upwards [hwn,hXY] with ω h₁ h₂
    change ‖Y ω‖ ≤ X ω
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ Y ω from nextH_nn _ _ _ _ hv h₁)]
    exact h₂
  refine ⟨hY,(integral_mono_ae hY hX hXY).trans ?_⟩
  unfold X
  erw [integral_add (hX₀.add hX₁) (hw.const_mul 2),integral_add hX₀ hX₁,
    integral_add (integrable_const _) (hu.const_mul _), integral_const_mul,
    integral_const_mul,integral_const_mul,integral_sub hu2 (integrable_const _), hmean,
    integral_const, integral_const,probReal_univ, one_smul,one_smul]
  linarith only [hvar,integral_nonneg_of_ae hwn]

/-- A single continuing row under its conditional upper-exit law. The argument
includes clipping and payments without conditioning on their success. -/
theorem expected_step {U w Y : Ω → ℝ} {δ u : ℝ}
    (heq : d = μ^2 + ε^2 + v) (hv : 0 ≤ v) (hv' : v ≤ d/100)
    (hm : 19/10 ≤ m) (hm' : m ≤ 2)
    (hU : Integrable U q) (hU2 : Integrable (fun ω => (U ω)^2) q)
    (hw : Integrable w q) (hwn : ∀ᵐ ω ∂q, 0 ≤ w ω)
    (hmean : ∫ ω, U ω ∂q = 0)
    (hvar : ∫ ω, (U ω)^2 ∂q ≤ 2*(v+∫ ω, w ω ∂q))
    (hδ : 0 ≤ δ) (hu : 0 ≤ u) (hs : δ+u ≤ 1/20)
    (hY : Integrable Y q)
    (hcase : ∀ᵐ ω ∂q, Y ω = 0 ∨ ∃ D dn vn : ℝ, 0 ≤ D ∧
      D ≤ (1+u)*((μ+U ω)^2 + ε^2 + m^2*(v+w ω)) + 2*u*d ∧
      dn ≤ (1+3*δ)*D ∧ m^2*(v+w ω)-2*δ*D ≤ vn ∧ Y ω = H dn vn) :
    (∫ ω, Y ω ∂q) ≤ (1+20*(δ+u))*H d v + 10*(∫ ω, w ω ∂q) := by
  obtain ⟨hX,hX'⟩ := exit_expectation heq hv hv' hm hm' hU hU2 hw hwn hmean hvar
  have hd : 0 ≤ d := by rw [heq]; positivity
  apply move hd v hδ hu hs (integral_nonneg_of_ae hwn) hX'
  have h := (hX.const_mul (1+14*δ+4*u)).add (integrable_const (8*u*H d v))
  have hle : Y ≤ᵐ[q] (fun ω => (1+14*δ+4*u)*nextH μ ε m v (U ω) (w ω) + 8*u*H d v) := by
    filter_upwards [hwn,hcase] with ω h₁ h₂
    exact after_clip hd (by positivity) v hδ hu hs h₂
  have hx := integral_mono_ae hY h hle
  simp only [Pi.add_apply,integral_add (hX.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at hx
  exact hx

end Slicing.Jump
end
end

@[expose] public section

/-! # Dyadic heights for following a row, §14 -/
noncomputable section
namespace Slicing.Jump
open Finset Slicing.Manuscript.Follow
variable {p T d π v μ : ℝ} {b l N : ℕ}

/-- The index b means R = 2^b. All quantities are in endpoint units.
Here π is the squared length of the projection, at least one half. -/
theorem activation (hp : 0 < p) (hπ : 1/2 ≤ π)
    (hd : d ≤ 100*(2^b/p)) (hμ : μ^2 ≤ d)
    (htest : ¬ (v ≥ μ^2/10^10 ∧ d ≤ (π/10^12) / (atDepth p l * height l b))) :
    v ≤ d/100 := by
  have hden : 0 < atDepth p l * height l b := by unfold atDepth height; positivity
  have ht : d ≤ (π/10^12) / (atDepth p l * height l b) := by
    rw [le_div_iff₀ hden]
    have he : (100*(2^b/p)) * (atDepth p l * height l b) = 100/(2:ℝ)^60 := by
      unfold atDepth height
      field_simp
    apply (mul_le_mul_of_nonneg_right hd hden.le).trans
    rw [he]
    linarith only [hπ]
  have hv := lt_of_not_ge (fun h => htest ⟨h,ht⟩)
  linarith only [hμ,hv,sq_nonneg μ]

theorem final_test (hp : 0 < p) (hπ : 1/2 ≤ π) (hd : d ≤ 100*(2^b/p)) :
    d ≤ π / (100*atDepth p (b+59)) := by
  have hpos : 0 < 100*atDepth p (b+59) := by unfold atDepth; positivity
  have he : (100*(2^b/p)) * (100*atDepth p (b+59)) = 10000/(2:ℝ)^59 := by
    unfold atDepth
    rw [pow_add]
    field_simp
    ring
  rw [le_div_iff₀ hpos]
  apply (mul_le_mul_of_nonneg_right hd hpos.le).trans
  rw [he]
  linarith only [hπ]

def quarter (l b : ℕ) := Real.sqrt (Real.sqrt (height l b))
def delta (l b : ℕ) (T : ℝ) :=
  if l < b+60 then (quarter (l+1) b + 1/T) / 10^8 else 0

theorem quarter_nn (l b : ℕ) : 0 ≤ quarter l b := Real.sqrt_nonneg _

theorem quarter_four (l b : ℕ) : quarter l b ^ 4 = height l b := by
  rw [show 4 = 2*2 by norm_num,pow_mul,quarter,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (height_nn l b)]

theorem quarter_growth (l b : ℕ) : (7/6)*quarter l b ≤ quarter (l+1) b := by
  by_contra! h
  have he := pow_lt_pow_left₀ h (quarter_nn _ _) (by decide : (4:ℕ) ≠ 0)
  rw [mul_pow,quarter_four,quarter_four] at he
  have hh : height (l+1) b = 2*height l b := by unfold height; rw [pow_succ']; ring
  rw [hh] at he
  linarith only [he,height_nn l b]

theorem quarter_subsum (h : N ≤ b+60) : (∑ i ∈ range N, quarter (i+1) b) ≤
    7 * quarter N b := by
  induction N with
  | zero => simp [quarter_nn]
  | succ m ih =>
    rw [sum_range_succ]
    linarith only [ih (Nat.le_of_succ_le h),quarter_growth m b]

theorem delta_nn (ht : 0 < T) (l b : ℕ) : 0 ≤ delta l b T := by
  unfold delta
  split
  · have h := quarter_nn (l+1) b
    positivity
  · exact le_rfl

theorem small_sum (ht : 20 ≤ T) (h : b+60 ≤ N) (hn : (N:ℝ) ≤ 5*T) :
    ∑ i ∈ range N, (delta i b T + 1/T^3) ≤ 1/40 := by
  have ht' : 0 < T := by linarith
  have hb : (∑ i ∈ range N, delta i b T) =
      (∑ i ∈ range (b+60), (quarter (i+1) b + 1/T))/10^8 := by
    rw [sum_div]
    apply Eq.trans (sum_subset (range_mono h) (f := fun i => delta i b T) ?_).symm
    · exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
    · intro i _ hi
      exact ite_eq_right (mt mem_range.mpr hi)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,hb,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul]
  have h1 : quarter (b+60) b = 1 := by
    unfold quarter height
    rw [pow_add,mul_comm ((2:ℝ)^b),div_self (by positivity),Real.sqrt_one,Real.sqrt_one]
  have h2 := quarter_subsum (b := b) (N := b+60) le_rfl
  rw [h1] at h2
  have h3 : ((b+60:ℕ):ℝ)*(1/T) ≤ 5 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ ht']
    exact le_trans (Nat.cast_le.mpr h) hn
  have h4 : (N:ℝ) * (1/T^3) ≤ 1/80 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    have h5 := pow_le_pow_left₀ (show (0:ℝ) ≤ 20 by norm_num) ht 2
    linarith only [hn,mul_le_mul_of_nonneg_right h5 ht'.le]
  linarith only [h2,h3,h4]

theorem small_one (ht : 20 ≤ T) (h : b+60 ≤ N) (hn : (N:ℝ) ≤ 5*T) (hl : l < N) :
    delta l b T + 1/T^3 ≤ 1/20 := by
  have ht' : 0 < T := by linarith
  have hd : ∀ i, 0 ≤ delta i b T + 1/T^3 := fun i =>
    add_nonneg (delta_nn ht' _ _) (by positivity)
  exact ((single_le_sum (fun i _ => hd i) (mem_range.mpr hl)).trans
    (small_sum ht h hn)).trans (by norm_num)

end Slicing.Jump
end
end

@[expose] public section

/-! # Conditional moments from the individual horizontal drivers

The vertical identities used in §5.1 and §14 are the stopped martingale
identities for y, y² − t and y³ − 3ty. For the horizontal motions, it
suffices that each new driver have zero mixed moment with each earlier
driver. Their rates may depend on the preceding trajectory. -/
noncomputable section
namespace Slicing.Jump
open MeasureTheory Finset

/-- For a motion started at height h, P is the probability of upper exit,
M is the unconditional expected duration, and A is the expected duration
conditional on upper exit. -/
theorem exit_time {h m P M A : ℝ} (hh : 0 < h) (hm : 0 < m)
    (h₁ : m*P = h) (h₂ : m^2*P - M = h^2) (h₃ : m^3*P - 3*m*P*A = h^3) :
    P = h/m ∧ M = h*(m-h) ∧ A = (m^2-h^2)/3 := by
  refine ⟨(eq_div_iff hm.ne').mpr (by rw [mul_comm]; exact h₁),?_,?_⟩
  · linarith only [h₂,congrArg (m * ·) h₁]
  · apply mul_left_cancel₀ hh.ne'
    linarith only [h₃,congrArg (m^2 * ·) h₁,congrArg (· * A) h₁]

variable {Ω : Type*} [MeasurableSpace Ω] {q : Measure Ω}
  {v m d μ ε : ℝ} {w U : Ω → ℝ}

/-- The index list includes the initial driver at height one. Missed
heights have zero added rate. The last identity comes from weighting the
upper-exit time formula by the rate chosen at each hit. -/
structure Drivers (q : Measure Ω) (v m : ℝ) (w U : Ω → ℝ) where
  count : ℕ
  height : Fin count → ℝ
  rate : Fin count → Ω → ℝ
  duration : Fin count → Ω → ℝ
  motion : Fin count → Ω → ℝ
  nonneg : ∀ i, ∀ᵐ ω ∂q, 0 ≤ rate i ω
  rates : ∀ᵐ ω ∂q, (∑ i, rate i ω) = v + w ω
  result : ∀ᵐ ω ∂q, (∑ i, motion i ω) = U ω
  int_rate : ∀ i, Integrable (rate i) q
  int_motion : ∀ i, Integrable (motion i) q
  int_mix : ∀ i j, Integrable (fun ω => motion i ω * motion j ω) q
  mean : ∀ i, ∫ ω, motion i ω ∂q = 0
  centered : ∀ i j, i < j → (∫ ω, motion i ω * motion j ω ∂q) = 0
  variance : ∀ i, (∫ ω, motion i ω * motion i ω ∂q) =
    ∫ ω, duration i ω * rate i ω ∂q
  cubic : ∀ i, (m^2-(height i)^2)*(∫ ω, rate i ω ∂q) =
    3 * (∫ ω, duration i ω * rate i ω ∂q)

namespace Drivers
variable (a : Drivers q v m w U)

include a in
theorem centered_total : Integrable U q ∧ (∫ ω, U ω ∂q) = 0 := by
  have h : (fun ω => ∑ i, a.motion i ω) =ᵐ[q] U := a.result
  have hi := integrable_finsetSum univ fun i _ => a.int_motion i
  refine ⟨hi.congr h,?_⟩
  rw [← integral_congr_ae h, integral_finsetSum _ (fun i _ => a.int_motion i)]
  simp [a.mean]

theorem split (i : Fin a.count) :
    (∑ j, ∫ ω, a.motion i ω * a.motion j ω ∂q) =
      ∫ ω, a.duration i ω * a.rate i ω ∂q := by
  rw [sum_eq_single i]
  · exact a.variance i
  · intro j _ h
    rcases lt_or_gt_of_ne h with h'|h'
    · simpa only [mul_comm] using a.centered j i h'
    · exact a.centered i j h'
  · simp

theorem second_moment :
    Integrable (fun ω => U ω ^ 2) q ∧
    (∫ ω, U ω ^ 2 ∂q) = ∑ i, ∫ ω, a.duration i ω * a.rate i ω ∂q := by
  have h : (fun ω => ∑ i, ∑ j, a.motion i ω * a.motion j ω) =ᵐ[q] (fun ω => U ω ^ 2) := by
    filter_upwards [a.result] with ω hω
    simp only [← mul_sum,← sum_mul,hω,sq]
  have hi (i : Fin a.count) (_ : i ∈ univ) :=
    integrable_finsetSum univ fun j _ => a.int_mix i j
  refine ⟨(integrable_finsetSum univ hi).congr h,?_⟩
  rw [← integral_congr_ae h,integral_finsetSum _ hi]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => a.int_mix i j)]
  exact a.split i

variable [IsProbabilityMeasure q]

include a in
theorem variance_bound (hm : 0 ≤ m) (hm' : m ≤ 2) (hw : Integrable w q) :
    (∫ ω, U ω ^ 2 ∂q) ≤ 4/3 * (v + ∫ ω, w ω ∂q) := by
  have h : (fun ω => ∑ i, a.rate i ω) =ᵐ[q] (fun ω => v+w ω) := a.rates
  have hsum := integral_congr_ae h
  rw [integral_finsetSum _ (fun i _ => a.int_rate i),integral_add (integrable_const _) hw,
    integral_const,probReal_univ,one_smul] at hsum
  rw [a.second_moment.2,← hsum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hn := integral_nonneg_of_ae (a.nonneg i)
  have hh : m^2 - (a.height i)^2 ≤ 4 := by
    linarith only [sq_nonneg (a.height i),pow_le_pow_left₀ hm hm' 2]
  linarith only [a.cubic i,mul_le_mul_of_nonneg_right hh hn]

include a in
theorem exit_bound (heq : d = μ^2 + ε^2 + v) (hv : 0 ≤ v) (hv' : v ≤ d/100)
    (hm : 19/10 ≤ m) (hm' : m ≤ 2) (hw : Integrable w q) (hwn : ∀ᵐ ω ∂q, 0 ≤ w ω) :
    Integrable (fun ω => nextH μ ε m v (U ω) (w ω)) q ∧
      (∫ ω, nextH μ ε m v (U ω) (w ω) ∂q) ≤ H d v + 5*(∫ ω, w ω ∂q) := by
  obtain ⟨hU,hc⟩ := a.centered_total
  apply exit_expectation heq hv hv' hm hm' hU a.second_moment.1 hw hwn hc
  have hm0 : 0 ≤ m := by linarith only [hm]
  linarith only [a.variance_bound hm0 hm' hw,hv,integral_nonneg_of_ae hwn]

end Drivers
end Slicing.Jump
end
end

@[expose] public section

/-! # A followed row under the common sequence of upper exits

Each continuing history has a conditional law for the next exit.
The unconditional law is needed only through the tower identity.
The result constructs a Row for the endpoint summation in (78). -/
noncomputable section
namespace Slicing.Jump
open Finset MeasureTheory Filter Slicing.Manuscript.Follow
variable {Ω : Type*} [MeasurableSpace Ω] {p T X Y W : ℝ} {b l N : ℕ}

/-- Data on a history that continued at depth l. The scalar π is the
squared length of the projection in endpoint units. -/
structure Exit (Ω : Type*) [MeasurableSpace Ω] (p T : ℝ) (b l : ℕ) (X Y W : ℝ) where
  q : Measure Ω
  prob : IsProbabilityMeasure q
  μ : ℝ
  ε : ℝ
  d : ℝ
  v : ℝ
  m : ℝ
  π : ℝ
  proj : 1/2 ≤ π
  mean_sq : d = μ^2 + ε^2 + v
  var_nn : 0 ≤ v
  lower : 19/10 ≤ m
  upper : m ≤ 2
  not_small : π/(100*atDepth p l) < d
  not_frozen : d ≤ 100*(2^b/p)
  not_active : ¬ (v ≥ μ^2/10^10 ∧ d ≤ (π/10^12) / (atDepth p l * height l b))
  U : Ω → ℝ
  w : Ω → ℝ
  out : Ω → ℝ
  drivers : Drivers q v m w U
  intW : Integrable w q
  intOut : Integrable out q
  wn : ∀ᵐ ω ∂q, 0 ≤ w ω
  current : X = H d v
  next : Y = ∫ ω, out ω ∂q
  added : W = (∫ ω, w ω ∂q) / d
  tests : ∀ᵐ ω ∂q, out ω = 0 ∨
    ∃ D B V dn vn : ℝ, 0 ≤ D ∧
      D ≤ (1+1/T^3)*((μ+U ω)^2 + ε^2 + m^2*(v+w ω)) + 2*(1/T^3)*d ∧
      B ≤ (1+delta l b T)*D ∧ |dn-B| ≤ delta l b T*B ∧
      m^2*(v+w ω) ≤ V ∧ dn-vn = B-V ∧ out ω = H dn vn

namespace Exit
variable (e : Exit Ω p T b l X Y W)

theorem d_pos (hp : 0 < p) : 0 < e.d := by
  have hπ : 0 < e.π := by linarith only [e.proj]
  exact lt_trans (by unfold atDepth; positivity) e.not_small

include e in
theorem before_last (hp : 0 < p) : l ≠ b+59 := by
  intro hl
  have h := e.not_small
  subst l
  exact h.not_ge (final_test hp e.proj e.not_frozen)

include e in
theorem jump_nn (hp : 0 < p) : 0 ≤ W := by
  rw [e.added]
  exact div_nonneg (integral_nonneg_of_ae e.wn) (e.d_pos hp).le

include e in
theorem step (hp : 0 < p) (ht : 20 ≤ T) (h : b+60 ≤ N)
    (hn : (N:ℝ) ≤ 5*T) (hl : l < N) :
    Y ≤ (1+20*(delta l b T + 1/T^3))*X + 1000*(2^b/p)*W := by
  let inst : IsProbabilityMeasure e.q := e.prob
  have ht' : 0 < T := by linarith
  have hμ : e.μ^2 ≤ e.d := by linarith only [e.mean_sq,e.var_nn,sq_nonneg e.ε]
  have hv := activation hp e.proj e.not_frozen hμ e.not_active
  have hs := small_one ht h hn hl
  have hu : 0 ≤ 1/T^3 := by positivity
  have hδ := delta_nn ht' l b
  have hm0 : 0 ≤ e.m := by linarith only [e.lower]
  have hvar : (∫ ω, (e.U ω)^2 ∂e.q) ≤ 2*(e.v + ∫ ω, e.w ω ∂e.q) := by
    linarith only [e.drivers.variance_bound hm0 e.upper e.intW,
      e.var_nn,integral_nonneg_of_ae e.wn]
  obtain ⟨hU,hm⟩ := e.drivers.centered_total
  have hmean := expected_step e.mean_sq e.var_nn hv e.lower e.upper
    hU e.drivers.second_moment.1 e.intW e.wn hm hvar hδ hu
    hs e.intOut
  have hcase : ∀ᵐ ω ∂e.q, e.out ω = 0 ∨ ∃ D dn vn : ℝ, 0 ≤ D ∧
      D ≤ (1+1/T^3)*((e.μ+e.U ω)^2 + e.ε^2 + e.m^2*(e.v+e.w ω)) + 2*(1/T^3)*e.d ∧
      dn ≤ (1+3*delta l b T)*D ∧ e.m^2*(e.v+e.w ω)-2*delta l b T*D ≤ vn ∧
      e.out ω = H dn vn := by
    filter_upwards [e.tests] with ω hw
    rcases hw with hzero | ⟨D,B,V,dn,vn,hd,hclip,hB,hD,hV,heq,hout⟩
    · exact Or.inl hzero
    obtain ⟨hdn,hvn⟩ := variance_comparison hd hδ (by linarith only [hs,hu]) hB hD hV heq
    exact Or.inr ⟨D,dn,vn,hd,hclip,hdn,hvn,hout⟩
  have hx := hmean hcase
  have hW : (∫ ω, e.w ω ∂e.q) ≤ 100*(2^b/p)*W := by
    calc
      _ = e.d * W := by
        exact (mul_div_cancel₀ _ (e.d_pos hp).ne').symm.trans
          (congrArg (fun z => e.d*z) e.added.symm)
      _ ≤ _ := mul_le_mul_of_nonneg_right e.not_frozen (e.jump_nn hp)
  have hx' := congrArg (fun z => (1+20*(delta l b T + 1/T^3))*z) e.current
  linarith only [hW,hx,hx',e.next]

end Exit

/-- Path data for one projected row. At each depth X is the current
potential, Y is the conditional mean at the next depth, P records one
payment, and W records the conditional mean of w / d on continuing rows.
A stopped row has either already been paid or has kept its frozen value. -/
structure Path (Ω : Type*) [MeasurableSpace Ω] (p T : ℝ) (b N : ℕ) where
  q : Measure Ω
  prob : IsProbabilityMeasure q
  horizon : b+60 ≤ N
  depth : (N:ℝ) ≤ 5*T
  X : ℕ → Ω → ℝ
  Y : ℕ → Ω → ℝ
  P : ℕ → Ω → ℝ
  W : ℕ → Ω → ℝ
  intX : ∀ i, Integrable (X i) q
  intY : ∀ i, Integrable (Y i) q
  intP : ∀ i, Integrable (P i) q
  intW : ∀ i, Integrable (W i) q
  nnX : ∀ i, ∀ᵐ ω ∂q, 0 ≤ X i ω
  nnP : ∀ i, ∀ᵐ ω ∂q, 0 ≤ P i ω
  init : ∀ᵐ ω ∂q, ∃ d v : ℝ, 0 ≤ d ∧ 0 ≤ v ∧ d ≤ 2*(2^b/p) ∧ X 0 ω = H d v
  tower : ∀ i < N, (∫ ω, X (i+1) ω ∂q) = ∫ ω, Y i ω ∂q
  cases : ∀ i < N, ∀ᵐ ω ∂q,
    (W i ω = 0 ∧ Y i ω ≤ X i ω ∧
      (1 ≤ (∑ j ∈ range N, P j ω) ∨ ∃ d v : ℝ, 100*(2^b/p) < d ∧ X N ω = H d v)) ∨
      (i < b+60 ∧ Nonempty (Exit Ω p T b i (X i ω) (Y i ω) (W i ω)))

namespace Path
variable (a : Path Ω p T b N)

def current (l : ℕ) := ∫ ω, a.X l ω ∂a.q
def pay (l : ℕ) := ∫ ω, a.P l ω ∂a.q
def jump (l : ℕ) := if l < N then ∫ ω, a.W l ω ∂a.q else 0
def growth (i b : ℕ) (T : ℝ) := delta i b T + 1/T^3

theorem pay_nn (l : ℕ) : 0 ≤ a.pay l := integral_nonneg_of_ae (a.nnP l)

theorem jump_nn (hp : 0 < p) (l : ℕ) : 0 ≤ a.jump l := by
  unfold jump
  split
  next h =>
    apply integral_nonneg_of_ae
    filter_upwards [a.cases l h] with ω hw
    rcases hw with ⟨h₀,_⟩|⟨_,⟨e⟩⟩
    · exact h₀.ge
    · exact e.jump_nn hp
  next => exact le_rfl

theorem stop (hl : l < N) (h : b+60 ≤ l) : a.jump l = 0 := by
  rw [jump,ite_eq_left hl]
  have h₀ : a.W l =ᵐ[a.q] (fun _ => 0) := by
    filter_upwards [a.cases l hl] with ω hw
    exact (hw.resolve_right fun hh => hh.1.not_ge h).1
  rw [integral_congr_ae h₀,integral_zero]

theorem initial : a.current 0 ≤ 2*(2^b/p) := by
  let inst := a.prob
  have he : a.X 0 ≤ᵐ[a.q] (fun _ => 2*(2^b/p)) := by
    filter_upwards [a.init] with ω hw
    obtain ⟨d,v,hd,hv,hd',he⟩ := hw
    exact he.trans_le ((upper hd hv).trans hd')
  apply (integral_mono_ae (a.intX 0) (integrable_const _) he).trans
  rw [integral_const,probReal_univ,one_smul]

theorem terminal (hp : 0 < p) :
    50*(2^b/p)*(1-∑ l ∈ range N, a.pay l) ≤ a.current N := by
  let inst := a.prob
  have hz := a.horizon
  have hl : N-1 < N := by omega
  have he : (fun ω => 50*(2^b/p)*(1-∑ i ∈ range N, a.P i ω)) ≤ᵐ[a.q] a.X N := by
    have hs := (Filter.eventually_all_finset (range N)).mpr fun i _ => a.nnP i
    filter_upwards [a.cases _ hl,a.nnX N,hs] with ω hw hn hnn
    have hstop := hw.resolve_right (by
      rintro ⟨hb,⟨e⟩⟩
      apply e.before_last hp
      omega)
    have hnon : 0 ≤ ∑ i ∈ range N, a.P i ω := sum_nonneg fun i hi => hnn i hi
    rcases hstop.2.2 with h | ⟨d,v,hd,hv⟩
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)) hn
    · exact le_trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ hnon))
        (by rw [hv]; linarith only [half d v,hd])
  have hi (i : ℕ) (_ : i ∈ range N) := a.intP i
  have hh := ((integrable_const (1:ℝ)).sub (integrable_finsetSum _ hi)).const_mul (50*(2^b/p))
  have h := integral_mono_ae hh (a.intX N) he
  simp only [Pi.sub_apply,integral_const_mul,integral_sub (integrable_const _)
      (integrable_finsetSum _ hi),integral_finsetSum _ hi, integral_const,
      probReal_univ,one_smul] at h
  exact h

theorem step (hp : 0 < p) (ht : 20 ≤ T) (hl : l < N) :
    a.current (l+1) ≤ (1+20*growth l b T)*a.current l + 1000*(2^b/p)*a.jump l := by
  have ht' : 0 < T := by linarith
  have he : a.Y l ≤ᵐ[a.q] (fun ω => (1+20*growth l b T)*a.X l ω + 1000*(2^b/p)*a.W l ω) := by
    filter_upwards [a.cases l hl,a.nnX l] with ω hw hn
    rcases hw with ⟨h₀,h₁,_⟩|⟨_,⟨e⟩⟩
    · rw [h₀,mul_zero,add_zero]
      apply h₁.trans
      have hnn := delta_nn ht' l b
      exact le_mul_of_one_le_left hn (le_add_of_nonneg_right (by unfold growth; positivity))
    · exact e.step hp ht a.horizon a.depth hl
  have hi := ((a.intX l).const_mul (1+20*growth l b T)).add
    ((a.intW l).const_mul (1000*(2^b/p)))
  have h := integral_mono_ae (a.intY l) hi he
  simp only [Pi.add_apply,integral_add ((a.intX l).const_mul _)
      ((a.intW l).const_mul _),integral_const_mul] at h
  rw [current,a.tower l hl,jump,ite_eq_left hl]
  exact h

/-- The followed branch of a row in the endpoint argument of Lemma 4.
No rowwise expectation inequality is required as input. -/
def row (hp : 0 < p) (ht : 20 ≤ T) {value : ℝ} (hv : value ≤ 1/2^b) :
    Row p N where
  value := value
  bin := b
  bound := hv
  pay := a.pay
  jump := a.jump
  missing := 0
  pay_nn := a.pay_nn
  jump_nn := a.jump_nn hp
  miss_nn := fun _ => le_rfl
  stop := fun _ hl h => by rw [a.stop hl h]; simp
  follow := by
    refine Or.inr ⟨a.current,fun i => growth i b T,a.terminal hp,a.initial,?_,
      small_sum ht a.horizon a.depth,fun _ h => a.step hp ht h⟩
    intro i _
    have ht' : 0 < T := by linarith
    have hd := delta_nn ht' i b
    unfold growth
    positivity

theorem paid (hp : 0 < p) (ht : 20 ≤ T) :
    1 ≤ 50 * ∑ i ∈ range N, (a.pay i + a.jump i) := by
  have h := (a.row hp ht (le_refl _)).paid hp
  simpa only [row,Pi.zero_apply,add_zero] using h

end Path
end Slicing.Jump
end
end

@[expose] public section

/-! # Integrating (73) along a common law of histories

All rows at one endpoint use the same law. A row omitted from K at a
depth before b+60 is assigned to one such depth. Each other row
has a conditional path, with the actual potential and increment tests
appearing in the proof of Lemma 4. -/
noncomputable section
namespace Slicing.Manuscript.Follow
open MeasureTheory Finset Filter
variable {Ω : Type} [MeasurableSpace Ω] {q : Measure Ω} {p T : ℝ} {d : ℕ}

inductive Track (q : Measure Ω) (p T : ℝ) (d : ℕ)
  | seen (b : ℕ) (v : ℝ) (hv : v ≤ 1 / 2^b) (x : Jump.Path Ω p T b d) (hq : x.q = q)
  | absent (b : ℕ) (v : ℝ) (hv : v ≤ 1 / 2^b) (l : ℕ) (hl : l < d) (hb : l < b+60)

namespace Track

def value : Track q p T d → ℝ
  | .seen _ v _ _ _ => v
  | .absent _ v _ _ _ _ => v

def score (r : Track q p T d) (l : ℕ) (ω : Ω) : ℝ :=
  match r with
  | .seen b _ _ x _ => height l b * x.P l ω + x.W l ω
  | .absent .. => 0

def omitted (r : Track q p T d) (l : ℕ) : ℝ :=
  match r with
  | .seen .. => 0
  | .absent _ _ _ i _ _ => if l = i then 1 else 0

def row (r : Track q p T d) (hp : 0 < p) (ht : 20 ≤ T) : Row p d := by
  cases r with
  | seen b v hv x _ => exact x.row hp ht hv
  | absent b v hv i hi hb =>
    exact {
      value := v
      bin := b
      bound := hv
      pay := 0
      jump := 0
      missing := fun l => if l = i then 1 else 0
      pay_nn := fun _ => le_rfl
      jump_nn := fun _ => le_rfl
      miss_nn := fun _ => by split <;> norm_num
      stop := fun l _ h => by simp [show l ≠ i by omega]
      follow := Or.inl (by simp [hi]) }

variable (r : Track q p T d)

theorem row_v (hp : 0 < p) (ht : 20 ≤ T) : (r.row hp ht).value = r.value := by
  cases r <;> rfl

theorem row_m (hp : 0 < p) (ht : 20 ≤ T) (l : ℕ) :
    (r.row hp ht).missing l = r.omitted l := by
  cases r <;> rfl

theorem integrable (l : ℕ) : Integrable (r.score l) q := by
  cases r with
  | seen b _ _ x hq =>
    subst q
    exact ((x.intP l).const_mul (height l b)).add (x.intW l)
  | absent => exact integrable_zero _ _ _

theorem score_integral (hp : 0 < p) (ht : 20 ≤ T) {l} (hl : l < d) :
    (∫ ω, r.score l ω ∂q) = (r.row hp ht).saving l := by
  cases r with
  | seen b v hv x hq =>
    subst q
    change (∫ ω, (height l b * x.P l ω + x.W l ω) ∂x.q) =
      height l b * (∫ ω, x.P l ω ∂x.q) + x.jump l
    rw [integral_add ((x.intP l).const_mul _) (x.intW l),integral_const_mul,
      Jump.Path.jump,ite_eq_left hl]
  | absent =>
    change (∫ _, (0:ℝ) ∂q) = _ * 0 + 0
    rw [integral_zero,mul_zero,add_zero]

end Track

variable {initial extra err K pB : ℝ}

/-- Pointwise statement (73) on conditional histories. Back l is
the conditional mean of the previous input gap given the present state. -/
structure Laws (Ω : Type) [MeasurableSpace Ω] (u : BudgetRun initial extra err K pB)
    (absent : ℕ → ℝ) (s : ℕ) (p v g T A : ℝ) where
  q : Measure Ω
  prob : IsProbabilityMeasure q
  input : s < u.n
  price : p = u.p s
  scale : 20 ≤ T
  d : ℕ
  depth : d ≤ s+1
  hd : (d:ℝ) ≤ 5*T
  run : ∀ l < d, s-l ∉ u.restart
  k : ℕ
  row : Fin k → Track q p T d
  split : p*v ≤ reserveAt u s + p * ∑ j, (row j).value
  omitted : ∀ l < d, ∑ j, (row j).omitted l ≤ absent (s-l)
  G : ℕ → Ω → ℝ
  Back : ℕ → Ω → ℝ
  intG : ∀ l, Integrable (G l) q
  intB : ∀ l, Integrable (Back l) q
  start : ∀ᵐ ω ∂q, G 0 ω = g
  gaps : ∀ l, ∀ᵐ ω ∂q, 0 ≤ G l ω
  tower : ∀ l < d, (∫ ω, G (l+1) ω ∂q) = ∫ ω, Back l ω ∂q
  a_small : ∀ l < d, u.a (s-l) ≤ 1/100
  eq73 : ∀ l < d, ∀ᵐ ω ∂q, Back l ω / (2*(1-5*u.a (s-l))) +
      (∑ j, (row j).score l ω) / A ≤ (1+1/T) * G l ω + u.Cs (s-l)

namespace Laws
variable {u : BudgetRun initial extra err K pB} {absent : ℕ → ℝ} {s : ℕ}
  {v g A : ℝ} (x : Laws Ω u absent s p v g T A)

include x in
theorem p_pos : 0 < p := x.price.symm ▸ u.p_pos _ x.input.le

theorem integrated {l} (hl : l < x.d) :
    (∫ ω, x.G (l+1) ω ∂x.q) / (2*(1-5*u.a (s-l))) +
      (∑ j, ((x.row j).row x.p_pos x.scale).saving l) / A ≤
      (1+1/T) * (∫ ω, x.G l ω ∂x.q) + u.Cs (s-l) := by
  let inst := x.prob
  have hj (j) (_ : j ∈ univ) := (x.row j).integrable l
  have hsum := integrable_finsetSum _ hj
  have left := ((x.intB l).div_const (2*(1-5*u.a (s-l)))).add (hsum.div_const A)
  have right := ((x.intG l).const_mul (1+1/T)).add (integrable_const (u.Cs (s-l)))
  have h := integral_mono_ae left right (x.eq73 l hl)
  simp only [Pi.add_apply] at h
  rw [integral_add ((x.intB l).div_const _) (hsum.div_const _),
    integral_add ((x.intG l).const_mul _) (integrable_const _),
    integral_div,integral_div,integral_const_mul,integral_const,probReal_univ,one_smul] at h
  rw [x.tower l hl]
  simpa only [integral_finsetSum _ hj,Track.score_integral _ x.p_pos x.scale hl] using h

def passage (x : Laws Ω u absent s p v g T A) : Passage u absent s p v g T A where
  input := x.input
  price := x.price
  d := x.d
  depth := x.depth
  hd := x.hd
  run := x.run
  k := x.k
  row := fun j => (x.row j).row x.p_pos x.scale
  split := by simpa only [Track.row_v] using x.split
  G := fun l => ∫ ω, x.G l ω ∂x.q
  start := by
    let inst := x.prob
    rw [integral_congr_ae (show x.G 0 =ᵐ[x.q] (fun _ => g) from x.start),
      integral_const,probReal_univ,one_smul]
  gaps := fun l => integral_nonneg_of_ae (x.gaps l)
  a_small := x.a_small
  eq73 := fun _ hl => x.integrated hl
  omitted := by simpa only [Track.row_m] using x.omitted

end Laws

variable {u : BudgetRun initial extra err K pB} {m off : ℕ} {α : Fin m → Type}
    {price : Fin m → ℝ} {V gap : ∀ i, α i → ℝ} {A C Z : ℝ}

/-- Equation (78) directly from conditional laws realizing the local
(73) tests and the budget and marking recurrences. -/
theorem eq78_of_laws (z : u.MarkData) (hZ : Z = initial + extra + err)
    (hm : off+m ≤ u.n) (ht : T = z.T) (hp : ∀ i, price i = u.p (off+i.val))
    (ha : 1 ≤ A) (hmaj : 3*K + 4*max z.constant 0 ≤ 2*A)
    (hc : A + multiplier A * (1+5*A) ≤ C)
    (path : ∀ i, ∀ t : α i, Laws Ω u (absent z) (off+i.val) (price i)
      (V i t) (gap i t) T A)
    (s : Finset (Fin m)) (f : ∀ i, α i) :
    (∑ i ∈ s, price i * V i (f i)) ≤
      C * (T * Z + ∑ i ∈ s, price i * gap i (f i)) := by
  let h : History u z price V gap T C :=
    ⟨off,hm,ht,hp,A,ha,hmaj,hc,fun i t => (path i t).passage⟩
  exact h.eq78 hZ s f

end Slicing.Manuscript.Follow
end
end
