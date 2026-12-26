module

public import Slicing.PaperClosingMass

@[expose] public section

/-! # §13. The sums in (74) on a prefix of actual late successors -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

abbrev Statistic (f : Family) (z : RowWidths f.n) (Λ₀ C C' A H ε c₁ C₀ : ℝ) :=
  ∀ (b : LateNode f z Λ₀ C C' A H ε c₁) {w : Move b.s.data}
    (y : b.b.Bundle w), b.Result y C₀ → ℝ

namespace Prefix

def sum (F : Statistic f z Λ₀ C C' A H ε c₁ C₀) :
    {b : LateNode f z Λ₀ C C' A H ε c₁} → Prefix a C₀ b → ℝ
  | _, .start => 0
  | _, .step (b:=b) t y q _ _ => sum F t + F b y q

variable (t : Prefix a C₀ b)

@[simp] theorem sum_start (F : Statistic f z Λ₀ C C' A H ε c₁ C₀) :
    (Prefix.start (a:=a)).sum F = 0 := rfl

@[simp] theorem sum_step (F : Statistic f z Λ₀ C C' A H ε c₁ C₀)
    (hp : q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2) (hb : 1 ≤ q.nextInput.q.B) :
    (t.step y q hp hb).sum F = t.sum F + F b y q := rfl

theorem nonneg (F : Statistic f z Λ₀ C C' A H ε c₁ C₀)
    (h : ∀ b w y q, 0 ≤ @F b w y q) : 0 ≤ t.sum F := by
  induction t with
  | start => exact le_rfl
  | step _ _ _ _ _ ih => exact add_nonneg ih (h _ _ _ _)

theorem mono (F G : Statistic f z Λ₀ C C' A H ε c₁ C₀)
    (h : ∀ b w y q, @F b w y q ≤ @G b w y q) : t.sum F ≤ t.sum G := by
  induction t with
  | start => exact le_rfl
  | step _ _ _ _ _ ih => exact add_le_add ih (h _ _ _ _)

def row (b : LateNode f z Λ₀ C C' A H ε c₁) :=
  b.s.q.p*(b.p.o.Q/T f.n + b.p.o.H/L f.n)

def rows := t.sum fun b {_} _ _ => row b

def error := t.sum fun b {_} _ q => b.s.q.p*q.f.err C₀

def Z := a.s.q.p*a.s.q.B + T f.n^(-varsigma f.n z.D)*t.rows + t.error

def through := t.Z + T f.n^(-varsigma f.n z.D)*row b + b.s.q.p*q.f.err C₀

theorem row_nn (b : LateNode f z Λ₀ C C' A H ε c₁) : 0 ≤ row b :=
  mul_nonneg b.s.q.pp.le (add_nonneg (div_nonneg b.p.o.Q_nn b.s.q.tp.le)
    (div_nonneg ((Nat.cast_nonneg _).trans b.p.o.H_ge_card) (zero_le_one.trans b.s.q.hl)))

theorem rows_nn : 0 ≤ t.rows := t.nonneg _ fun b _ _ _ => row_nn b

theorem error_nn : 0 ≤ t.error :=
  t.nonneg _ fun b _ _ q => mul_nonneg b.s.q.pp.le (q.f.err_nn _)

theorem Z_nn : 0 ≤ t.Z :=
  add_nonneg (add_nonneg (mul_nonneg a.s.q.pp.le a.s.q.bn)
    (mul_nonneg (Real.rpow_pos_of_pos a.s.q.tp _).le t.rows_nn)) t.error_nn

theorem Z_step (hp : q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2) (hb : 1 ≤ q.nextInput.q.B) :
    (t.step y q hp hb).Z = t.through y q := by
  simp only [through,Z,rows,error,sum_step]
  ring

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §13. At most one late activation and summable schedule increases -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

namespace Prefix
variable (t : Prefix a C₀ b)

def exponent (C₀ : ℝ) (b : LateNode f z Λ₀ C C' A H ε c₁) :=
  2*C₀*(∑ i ∈ range b.i, aTwo f.n i) + 2*(if b.s.transition ≤ b.s.q.now then 1 else 0)

def nextExponent (C₀ : ℝ) (b : LateNode f z Λ₀ C C' A H ε c₁) :=
  2*C₀*(∑ i ∈ range (b.i+1), aTwo f.n i) + 2*(if b.s.transition ≤ b.s.q.now+1 then 1 else 0)

theorem exponent_nn (hc : 0 ≤ C₀) (b : LateNode f z Λ₀ C C' A H ε c₁) :
    0 ≤ exponent C₀ b := by
  have h : 0 ≤ ∑ i ∈ range b.i, aTwo f.n i :=
    sum_nonneg fun i _ => (aTwo_pos b.p.o.lp b.s.q.ht i).le
  unfold exponent
  split <;> positivity

theorem exponent_step (C₀ : ℝ) (b : LateNode f z Λ₀ C C' A H ε c₁) :
    nextExponent C₀ b = (2*C₀*b.s.d.a + 2*b.s.iota) + exponent C₀ b := by
  rw [nextExponent,sum_range_succ,← b.b.schedule.amount,MaxInput.iota,exponent]
  split_ifs <;> first | omega | ring

theorem exponent_max (hc : 0 ≤ C₀) (b : LateNode f z Λ₀ C C' A H ε c₁) :
    nextExponent C₀ b ≤ 710*C₀+2 := by
  have h := mul_le_mul_of_nonneg_left
    (aTwo_sum b.p.o.lp b.s.q.ht (Nat.succ_le_of_lt b.before)) hc
  unfold nextExponent
  split <;> linarith only [h]

theorem exponent_next (hp : q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2)
    (hb : 1 ≤ q.nextInput.q.B) :
    exponent C₀ (b.child y q hp hb) = nextExponent C₀ b := rfl

theorem increment :
    q.nextInput.q.p*q.nextInput.q.B =
      (1+(2*C₀*b.s.d.a+2*b.s.iota))*(b.s.q.p*b.s.q.B) +
      2*C₀*(T f.n^(-varsigma f.n z.D)*row b) + 2*(b.s.q.p*q.f.err C₀) := by
  rw [q.price,q.next_budget]
  change 2*b.s.q.p * (1/2*b.s.q.B + ((C₀*b.s.d.a+b.s.iota)*b.s.q.B +
    C₀*T f.n^(-varsigma f.n z.D)*(b.s.Qs b.p.o/T f.n+b.s.Hs b.p.o/L f.n)+q.f.err C₀)) = _
  rw [MaxInput.Qs,MaxInput.Hs,ite_eq_left b.b.law.late,ite_eq_left b.b.law.late,row]
  ring

private theorem propagate {x u z q e w C : ℝ} (hc : 1 ≤ C)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hq : 0 ≤ q) (he : 0 ≤ e) (hw : 0 ≤ w)
    (h : x ≤ Real.exp w*(2*C*z)) :
    (1+u)*x + 2*C*q + 2*e ≤ Real.exp (u+w)*(2*C*(z+q+e)) := by
  have hC := zero_le_one.trans hc
  have h₀ := mul_le_mul_of_nonneg_right
    (show 1+u ≤ Real.exp u by linarith only [Real.add_one_le_exp u]) hx
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add] at h₁
  have h₂ := Real.one_le_exp_iff.mpr (add_nonneg hu hw)
  linarith only [h₁,le_mul_of_one_le_left (show 0 ≤ 2*C*q by positivity) h₂,
    le_mul_of_one_le_left (show 0 ≤ 2*C*e by positivity) h₂,
    le_mul_of_one_le_left he hc]

theorem through_growth (hc : 1 ≤ C₀)
    (h : b.s.q.p*b.s.q.B ≤ Real.exp (exponent C₀ b)*(2*C₀*t.Z)) :
    q.nextInput.q.p*q.nextInput.q.B ≤ Real.exp (nextExponent C₀ b)*(2*C₀*t.through y q) := by
  have hp := b.s.q.pp
  have ht := b.s.q.tp
  have ha : 0 < b.s.d.a := b.P.ha
  have hn := zero_le_one.trans hc
  have hi := b.s.iota_nonneg
  rw [increment y q,through,exponent_step]
  exact propagate hc (mul_nonneg hp.le b.s.q.bn) (by positivity)
    (mul_nonneg (by positivity) (row_nn b))
    (mul_nonneg hp.le (q.f.err_nn _)) (exponent_nn hn b) h

theorem growth (hc : 1 ≤ C₀) :
    b.s.q.p*b.s.q.B ≤ Real.exp (exponent C₀ b)*(2*C₀*t.Z) := by
  induction t with
  | start =>
    have h₀ := mul_nonneg a.s.q.pp.le a.s.q.bn
    have h₁ := Real.one_le_exp_iff.mpr (exponent_nn (zero_le_one.trans hc) a)
    simp only [Z,rows,error,sum_start,mul_zero,add_zero]
    exact (le_mul_of_one_le_left h₀ (by linarith only [hc] : 1 ≤ 2*C₀)).trans
      (le_mul_of_one_le_left (by have := zero_le_one.trans hc; positivity) h₁)
  | step t y q hp hb ih =>
    rw [exponent_next,Z_step]
    exact t.through_growth y q hc ih

def productFactor (C₀ : ℝ) := Real.exp (710*C₀+2)*(2*C₀)

theorem eq75_product (hc : 1 ≤ C₀) :
    q.nextInput.q.p*q.nextInput.q.B ≤ productFactor C₀*t.through y q := by
  have hn := zero_le_one.trans hc
  have ht := b.s.q.tp
  have h₀ : 0 ≤ t.through y q :=
    add_nonneg (add_nonneg t.Z_nn (mul_nonneg (by positivity) (row_nn b)))
      (mul_nonneg b.s.q.pp.le (q.f.err_nn _))
  rw [productFactor,mul_assoc]
  exact (t.through_growth y q hc (t.growth hc)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (exponent_max hn b)) (by positivity))

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §13. Exact prefix telescope for (16), including the proposed terminal edge -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

namespace Prefix
variable (t : Prefix a C₀ b)

def comparison := t.sum fun b {_} _ q => b.s.q.p*q.f.Cs b.p.o z.D C₀

def movement := t.sum fun b {w} _ _ => b.s.q.p*w.stepTerms

theorem residual_step : q.nextInput.residual = b.s.residual + 2*(b.s.q.p*q.f.Cs b.p.o z.D C₀) := by
  have hn : q.nextInput.q.now ≠ 0 := Nat.succ_ne_zero _
  rw [MaxInput.residual,MaxInput.residual,MaxInput.joint,ite_eq_right hn,
    q.price,q.next_budget]
  change 2*b.s.q.p*(1/2*b.s.q.B+q.f.increment b.p.o z.D C₀ -
    (q.u.withLinear63 b.p.o ∅ q.Yb (q.u.nextData b.b.schedule.rates)).betaPlus) =
      b.s.q.p*(b.s.q.B-b.s.joint) + 2*(b.s.q.p*
        (1/2*b.s.joint+q.f.increment b.p.o z.D C₀-
          (q.u.withLinear63 b.p.o ∅ q.Yb (q.u.nextData b.b.schedule.rates)).betaPlus))
  ring

theorem residual : b.s.residual = a.s.residual + 2*t.comparison := by
  induction t with
  | start => simp only [comparison,sum_start,mul_zero,add_zero]
  | @step b t w y q hp hb ih =>
    change q.nextInput.residual = a.s.residual + 2*(t.comparison+b.s.q.p*q.f.Cs b.p.o z.D C₀)
    rw [residual_step y q,ih]
    ring

theorem energy_step :
    b.s.q.p*w.stepTerms ≤ 200*(b.s.q.p*q.f.Cs b.p.o z.D C₀) := by
  have hc := q.eq16.terms (by norm_num) b.P.ha.le
  exact mul_le_mul_of_nonneg_left (show w.stepTerms ≤ 200*q.f.Cs b.p.o z.D C₀ by
    calc
      _ = 200*((1/200:ℝ)*w.stepTerms) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by norm_num)) b.s.q.pp.le |>.trans_eq (by ring)

theorem movement_le : t.movement ≤ 200*t.comparison := by
  induction t with
  | start => simp only [comparison,movement,sum_start,mul_zero,le_refl]
  | @step b t w y q hp hb ih =>
    change t.movement+b.s.q.p*w.stepTerms ≤ 200*(t.comparison+b.s.q.p*q.f.Cs b.p.o z.D C₀)
    rw [mul_add]
    exact add_le_add ih (energy_step y q)

theorem eq75_terms :
    t.movement + b.s.q.p*w.stepTerms +
    t.comparison + b.s.q.p*q.f.Cs b.p.o z.D C₀ ≤
      101*(q.nextInput.q.p*q.nextInput.q.B) := by
  have h₀ := MaxInput.residual_nn (s:=a.s) (Or.inr a.b.budget)
  have h₁ := q.nextInput.residual_le
  rw [residual_step y q,t.residual] at h₁
  linarith only [h₀,h₁,t.movement_le,energy_step y q,
    mul_nonneg q.nextInput.q.pp.le q.nextInput.q.bn]

theorem eq75 (hc : 1 ≤ C₀) :
    q.nextInput.q.p*q.nextInput.q.B + (t.movement + b.s.q.p*w.stepTerms) +
      (t.comparison + b.s.q.p*q.f.Cs b.p.o z.D C₀) ≤
    102*productFactor C₀*t.through y q := by
  linarith only [t.eq75_terms y q,t.eq75_product y q hc]

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §14. Overlap of the backward intervals and exact elimination of the supremum -/
noncomputable section
namespace Slicing.Paper
open Finset

theorem Corrections.endpoint_err {N n k : ℕ} {ι : Type*}
    {s : MaxInput N n k ι} {w : Move s.data} {d : LogData n k}
    (r : Corrections s w d) {C K M : ℝ}
    (hc : 0 ≤ C) (hk : 0 ≤ K) (hm : 0 ≤ M)
    (hs : C*s.τ*K ≤ 1 / T N)
    (h : s.active → ∀ u, s.q.p*r.V u ≤ K*(M+s.q.p*u.gap)) :
    s.q.p*r.err C ≤ C*s.τ*K*M := by
  have hp := s.q.pp
  have ht := s.ht
  by_cases ha : s.active
  · rw [mul_comm,← le_div_iff₀ hp]
    apply (r.err_le_iff C ha (by positivity)).mpr
    intro u
    have h₁ := mul_le_mul_of_nonneg_left (h ha u) (mul_nonneg hc ht)
    have h₂ := mul_le_mul_of_nonneg_right hs (mul_nonneg hp.le u.gap_nn)
    rw [← sub_le_iff_le_add,le_div_iff₀ hp]
    simp only [div_eq_mul_inv] at h₂ ⊢
    linarith only [h₁,h₂]
  · rw [r.err_off _ ha,mul_zero]
    positivity

namespace Correction.Dyadic.LateNode.Prefix
variable {m : ℕ}

def prior (i : Fin m) (l : ℕ) : Fin m := ⟨i.val - l,(Nat.sub_le i.val l).trans_lt i.isLt⟩

def interval (E : Fin m → ℝ) (d : ℕ) (i : Fin m) :=
  ∑ l ∈ range d, if l ≤ i.val then E (prior i l) else 0

theorem overlap (E : Fin m → ℝ) (he : ∀ i, 0 ≤ E i) (d : ℕ) :
    ∑ i, interval E d i ≤ (d:ℝ) * ∑ i, E i := by
  unfold interval
  rw [sum_comm]
  suffices aux : ∀ l : ℕ, ∑ i : Fin m, (if l ≤ i.val then E (prior i l) else 0) ≤ ∑ i, E i by
    refine (sum_le_sum (fun l _ => aux l)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  intro l
  rw [← sum_filter]
  let F := fun i : Fin m => prior i l
  have h : Set.InjOn F (univ.filter (fun i : Fin m => l ≤ i.val)) := by
    intro i hi j hj hv
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    have hv' : i.val - l = j.val - l := congrArg Fin.val hv
    exact Fin.ext (by omega)
  rw [← sum_image h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => he i

end Correction.Dyadic.LateNode.Prefix
end Slicing.Paper
end
end

@[expose] public section

/-! # §§13–14. Indexing the steps of a prefix, including a final proposed signing -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset OrderData Preparation
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ} {C₀ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}

structure StepIndex (f : Family) (z : RowWidths f.n) (Λ₀ C C' A H ε c₁ C₀ : ℝ) where
  node : LateNode f z Λ₀ C C' A H ε c₁
  w : Move node.s.data
  y : node.b.Bundle w
  q : node.Result y C₀

namespace StepIndex
variable (j : StepIndex f z Λ₀ C C' A H ε c₁ C₀)
def valid := j.node.Witness j.y j.q
def next (v : LateNode f z Λ₀ C C' A H ε c₁) : Prop :=
  ∃ hp hb, j.node.child j.y j.q hp hb = v
def eval (F : Statistic f z Λ₀ C C' A H ε c₁ C₀) := F j.node j.y j.q
end StepIndex

namespace Prefix

def atStep : {b : LateNode f z Λ₀ C C' A H ε c₁} →
    (t : Prefix a C₀ b) → Fin t.length → StepIndex f z Λ₀ C C' A H ε c₁ C₀
  | _, .start, i => Fin.elim0 i
  | _, .step (b:=v) t y q _ _, i =>
    Fin.snoc (α:=fun _ => StepIndex f z Λ₀ C C' A H ε c₁ C₀) (atStep t) ⟨v,_,y,q⟩ i

variable (t : Prefix a C₀ b)
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)
  {hp : q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2} {hb : 1 ≤ q.nextInput.q.B}

def throughStep : Fin (t.length+1) → StepIndex f z Λ₀ C C' A H ε c₁ C₀ :=
  Fin.snoc (α:=fun _ => StepIndex f z Λ₀ C C' A H ε c₁ C₀) t.atStep ⟨b,w,y,q⟩

@[simp] theorem through_castSucc (i : Fin t.length) :
    t.throughStep y q i.castSucc = t.atStep i := Fin.snoc_castSucc ..

@[simp] theorem through_last :
    t.throughStep y q (Fin.last t.length) = ⟨b,w,y,q⟩ := Fin.snoc_last ..

@[simp] theorem atStep_step :
    (t.step y q hp hb).atStep = t.throughStep y q := by
  funext i
  rw [atStep]
  rfl

theorem sum_steps (F : Statistic f z Λ₀ C C' A H ε c₁ C₀) :
    ∑ i : Fin t.length, (t.atStep i).eval F = t.sum F := by
  induction t with
  | start =>
    change ∑ i : Fin 0, ((start : Prefix a C₀ a).atStep i).eval F = 0
    simp
  | @step v u w y q hp hb ih =>
    rw [sum_step,atStep_step]
    change ∑ i : Fin (u.length+1), (u.throughStep y q i).eval F = _
    rw [Fin.sum_univ_castSucc]
    simp only [through_castSucc,through_last,ih]
    rfl

theorem sum_through (F : Statistic f z Λ₀ C C' A H ε c₁ C₀) :
    ∑ i : Fin (t.length+1), (t.throughStep y q i).eval F = t.sum F + F b y q := by
  rw [Fin.sum_univ_castSucc]
  simp only [through_castSucc,through_last,t.sum_steps]
  rfl

theorem valid_step (ht : t.Valid) (i : Fin t.length) :
    (t.atStep i).valid := by
  induction ht with
  | start => exact Fin.elim0 i
  | @step v u w y q hp hb h wit ih =>
    change Fin (u.length+1) at i
    rw [atStep_step]
    cases i using Fin.lastCases with
    | last =>
      rw [through_last]
      exact wit
    | cast j =>
      rw [through_castSucc]
      exact ih j

theorem valid_through (ht : t.Valid) (hq : b.Witness y q) (i : Fin (t.length+1)) :
    (t.throughStep y q i).valid := by
  cases i using Fin.lastCases with
  | last => rw [through_last]; exact hq
  | cast j => rw [through_castSucc]; exact t.valid_step ht j

theorem consecutive (i : Fin t.length) :
    (t.atStep i).next (t.throughStep y q i.succ).node := by
  induction t with
  | start => exact Fin.elim0 i
  | @step v u w' y' q' hp hb ih =>
    rw [atStep_step]
    cases i using Fin.lastCases with
    | last =>
      rw [through_last]
      change (StepIndex.mk v w' y' q').next
        ((u.step y' q' hp hb).throughStep y q (Fin.last (u.step y' q' hp hb).length)).node
      rw [through_last]
      exact ⟨hp,hb,rfl⟩
    | cast j =>
      rw [through_castSucc]
      let k : Fin (u.step y' q' hp hb).length := j.succ
      change (u.atStep j).next ((u.step y' q' hp hb).throughStep y q k.castSucc).node
      rw [through_castSucc,atStep_step]
      exact ih y' q' j

theorem through_consecutive (i : Fin t.length) :
    (t.throughStep y q i.castSucc).next (t.throughStep y q i.succ).node := by
  rw [through_castSucc]
  exact t.consecutive y q i

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §14. Endpoint estimate and its contribution to (74) -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

variable {m : ℕ} {K : ℝ}
  (s : Fin m → StepIndex f z Λ₀ C C' A H ε c₁ C₀)
  (j : StepIndex f z Λ₀ C C' A H ε c₁ C₀)

namespace StepIndex

def absent := (j.q.u.exceptions.card : ℝ) + j.node.s.d.E.card

def source := j.node.s.q.p*(j.q.f.Cs j.node.p.o z.D C₀ + j.absent)

def effort := j.node.s.q.p*j.w.stepTerms

def endpoint (K W : ℝ) := j.node.s.active → ∀ u : j.q.nextInput.d.Test,
  j.node.s.q.p*j.q.f.V u ≤ K*(j.node.s.q.p*u.gap + W + j.node.s.q.p*j.w.stepTerms)

theorem effort_nn : 0 ≤ j.effort :=
  mul_nonneg j.node.s.q.pp.le (j.w.terms_nn j.node.P.ha.le j.node.b.law.cp.le)

theorem comparison_nn : 0 ≤ j.q.f.Cs j.node.p.o z.D C₀ :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/200)
    (j.w.terms_nn j.node.P.ha.le j.node.b.law.cp.le)).trans
      (j.q.eq16.terms (by norm_num) j.node.P.ha.le)

theorem source_nn : 0 ≤ j.source :=
  mul_nonneg j.node.s.q.pp.le (add_nonneg j.comparison_nn
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

theorem err {W : ℝ} (hc : 0 ≤ C₀) (hk : 0 ≤ K) (hw : 0 ≤ W)
    (hs : C₀*j.node.s.τ*K ≤ 1/T f.n) (h : j.endpoint K W) :
    j.node.s.q.p*j.q.f.err C₀ ≤ C₀*j.node.s.τ*K*(W+j.effort) := by
  apply j.q.f.endpoint_err hc hk (add_nonneg hw j.effort_nn) hs
  intro ha u
  rw [add_comm (W+j.effort),← add_assoc]
  exact h ha u

end StepIndex

namespace Prefix
def window (i : Fin m) := interval (fun j => (s j).source) ⌊5*T f.n⌋₊ i

theorem window_nn (i : Fin m) : 0 ≤ window s i := by
  unfold window interval
  apply sum_nonneg
  intro l _
  split
  · exact StepIndex.source_nn _
  · exact le_rfl

theorem window_bound (ht : 0 < T f.n) :
    ∑ i, window s i ≤ 5*T f.n * ∑ i, (s i).source :=
  (overlap _ (fun i => (s i).source_nn) _).trans
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (sum_nonneg fun i _ => (s i).source_nn))

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §13. Deferred and exceptional counts with an explicit telescoping remainder -/
namespace Slicing.Paper
open Slicing.Manuscript.BudgetRun
variable {K T s a B E P V q e ed X d e' ed' ε z : ℝ}

theorem telescope_marks
    (h : MarkCases K T s a B E P V q e ed X d) (hk : 1 ≤ K)
    (ht : 1 ≤ T) (hs : 1 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ B) (he : 0 ≤ E)
    (hp : 0 ≤ P) (hv : E+B ≤ V) (hq : 0 ≤ q) (he' : 0 ≤ e) (hδ : 0 ≤ d)
    (hx : 0 ≤ X) (hed : 0 ≤ ed) (hε : ε ≤ 1/8) (hS : 128*K^2 ≤ s)
    (h₁ : e' ≤ 2*X+d) (h₂ : ed' ≤ ε*X+d) :
    X+d+e+2*(32*ed'+2*e') ≤ 32*ed+2*e + 512*K^2*(a*V+P+q) := by
  have hK := zero_le_one.trans hk
  have hg := add_nonneg (add_nonneg (mul_nonneg ha ((add_nonneg he hb).trans hv)) hp) hq
  obtain ⟨hu,hd⟩ := h.reduce hK ht hs ha hb he hp hv hq he' hδ
  have h₀ : X+d+e+2*(32*ed'+2*e') ≤ e+17*X+69*d := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hε hx]
  have ha' : 17*X+69*d ≤ 32*ed+51*K*(a*V+P+q)+128*K*d := by
    linarith only [hu,hed,hδ,le_mul_of_one_le_left hδ hk]
  have hs' : 128*K*(K/s) ≤ 1 := by
    rw [←mul_div_assoc,div_le_iff₀ (zero_lt_one.trans_le hs)]
    linarith only [hS]
  have hd' := mul_le_mul_of_nonneg_left hd (show 0 ≤ 128*K by positivity)
  have he'' := mul_le_of_le_one_left he' hs'
  have hk' : K ≤ K^2 := by simpa only [sq] using le_mul_of_one_le_left hK hk
  linarith only [h₀,ha',hd',he'',mul_le_mul_of_nonneg_right hk' hg,
    mul_nonneg (sq_nonneg K) hg]

end Slicing.Paper
end

@[expose] public section

/-! # §13. The marked, deferred and exceptional row inequalities on a late step -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset OrderData Preparation
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ} {C₀ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}

open Slicing.Manuscript.BudgetRun
variable {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀) {K : ℝ}

structure MarkRates (N : ℕ) (D A H ε K : ℝ) : Prop where
  pos : 1 ≤ K
  mark : H ≤ K
  fail : 65*A ≤ K
  hA : 0 ≤ A
  eps : ε ≤ 1/8
  power : 128*K^2 ≤ T N^(varsigma N D)

def fail (b : LateNode f z Λ₀ C C' A H ε c₁) (w : Move b.s.data) :=
  b.s.dFail w b.p.o z.D (65*A)

def qterm (b : LateNode f z Λ₀ C C' A H ε c₁) :=
  (b.p.o.Q/T f.n+b.p.o.H/L f.n)/T f.n^(varsigma f.n z.D)

theorem qterm_nn (b : LateNode f z Λ₀ C C' A H ε c₁) : 0 ≤ b.qterm :=
  div_nonneg (add_nonneg (div_nonneg b.p.o.Q_nn b.s.q.tp.le)
    (div_nonneg ((Nat.cast_nonneg _).trans b.p.o.H_ge_card) b.p.o.lp.le))
    (Real.rpow_pos_of_pos b.s.q.tp _).le

theorem V_lower (b : LateNode f z Λ₀ C C' A H ε c₁) (w : Move b.s.data) :
    w.E+b.s.q.B ≤ w.V := by
  rw [add_comm]
  exact le_add_of_nonneg_right (div_nonneg w.star_nn (show 0 ≤ b.s.data.d.a from b.P.ha.le))

theorem fail_local (b : LateNode f z Λ₀ C C' A H ε c₁) (w : Move b.s.data)
    (h : MarkRates f.n z.D A H ε K) :
    0 ≤ b.fail w ∧ b.fail w ≤ K/(T f.n^3*T f.n^(varsigma f.n z.D))*
      (T f.n^2*(b.s.d.a*w.V+b.s.Pi w.z+T f.n*b.s.d.E.card+b.p.o.H/L f.n)+T f.n*b.p.o.Q) := by
  have ht := b.s.q.tp
  have ha : 0 < b.s.d.a := b.P.ha
  have hv : 0 ≤ w.V := (add_nonneg w.energy_nn b.s.q.bn).trans (b.V_lower w)
  have hh := (Nat.cast_nonneg _).trans b.p.o.H_ge_card
  have hq := b.p.o.Q_nn
  have hπ := b.s.Pi_nn ha.le b.b.law.cp.le w.z
  have hl := b.p.o.lp
  have hA := h.hA
  rw [fail,b.s.failure_scale _ _ _ _ b.b.law.late,MaxInput.W,MaxInput.Qs,MaxInput.Hs,
    ite_eq_left b.b.law.late,ite_eq_left b.b.law.late,mul_div_right_comm]
  exact ⟨by positivity,mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h.fail (by positivity)) (by positivity)⟩

theorem late_mark (h : MarkRates f.n z.D A H ε K) :
    MarkCases K (T f.n) (T f.n^(varsigma f.n z.D)) b.s.d.a b.s.q.B w.E
      (b.s.Pi w.z) w.V b.qterm b.s.d.E.card b.s.d.ed y.r.X.card (b.fail w) := by
  have hm : 1 ≤ b.s.q.M := b.s.q.hm
  have ht := b.s.q.tp
  have ha : 0 < b.s.d.a := b.P.ha
  have hv : 0 ≤ w.V := (add_nonneg w.energy_nn b.s.q.bn).trans (b.V_lower w)
  obtain ⟨hd,hδ⟩ := b.fail_local w h
  refine .inr (.inr ⟨b.s.q.M,b.p.o.Q,b.p.o.H/L f.n,hm,rfl,hδ,?_⟩)
  refine y.st.mark_count.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.mark ?_))
  exact add_nonneg (div_nonneg (mul_nonneg ha.le hv) (mul_nonneg (zero_le_one.trans hm) ht.le)) hd

theorem actual_counts (hq : b.Witness y q) :
    (q.nextInput.d.ed:ℝ) ≤ ε*y.r.X.card+b.fail w ∧
    (q.nextInput.d.E.card:ℝ) ≤ 2*y.r.X.card+b.fail w := by
  obtain ⟨U,hU,Q,u,c,hs,hc,hr,g,hg,he,_⟩ := hq
  change q.u.edNext ≤ _ ∧ q.u.eNext ≤ _
  rw [he]
  exact hc.counts.2

def potential (b : LateNode f z Λ₀ C C' A H ε c₁) :=
  32*(b.s.d.ed:ℝ)+2*(b.s.d.E.card:ℝ)

def marked (b : LateNode f z Λ₀ C C' A H ε c₁) {w : Move b.s.data} (y : b.b.Bundle w) :=
  b.s.q.p*((y.r.X.card:ℝ)+b.fail w+b.s.d.E.card)

theorem local_telescope (h : MarkRates f.n z.D A H ε K) (hq : b.Witness y q) :
    (y.r.X.card:ℝ)+b.fail w+b.s.d.E.card+
      2*(32*(q.nextInput.d.ed:ℝ)+2*(q.nextInput.d.E.card:ℝ)) ≤
    b.potential + 512*K^2*(b.s.d.a*w.V+b.s.Pi w.z+b.qterm) := by
  obtain ⟨hd,he⟩ := actual_counts y q hq
  have hs : 1 ≤ T f.n^(varsigma f.n z.D) :=
    (show 1 ≤ 128*K^2 by linarith only [one_le_pow₀ (n:=2) h.pos]).trans h.power
  exact telescope_marks (late_mark y h) h.pos b.s.q.tg hs b.P.ha.le b.s.q.bn w.energy_nn
    (b.s.Pi_nn b.P.ha.le b.b.law.cp.le _) (b.V_lower w) b.qterm_nn (Nat.cast_nonneg _)
    (b.fail_local w h).1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) h.eps h.power he hd

end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §14. Summation of the endpoint bounds on the actual prefix -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

variable {m : ℕ} {K : ℝ}
  (s : Fin m → StepIndex f z Λ₀ C C' A H ε c₁ C₀)
  (j : StepIndex f z Λ₀ C C' A H ε c₁ C₀)

namespace StepIndex

theorem source_bound (h : MarkRates f.n z.D A H ε K) (v : j.valid) :
    j.source ≤ j.node.s.q.p*j.q.f.Cs j.node.p.o z.D C₀ + 2*j.node.marked j.y := by
  have hc := (actual_counts j.y j.q v).2
  change (j.q.u.exceptions.card : ℝ) ≤ 2*j.y.r.X.card+j.node.fail j.w at hc
  have ha : j.absent ≤ 2*((j.y.r.X.card:ℝ)+j.node.fail j.w+j.node.s.d.E.card) := by
    unfold absent
    linarith only [hc,(j.node.fail_local j.w h).1,
      Nat.cast_nonneg (α:=ℝ) j.node.s.d.E.card]
  rw [source,mul_add,marked,mul_left_comm (2:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ha j.node.s.q.pp.le)

end StepIndex

namespace Prefix
variable (t : Prefix a C₀ b)

include t in
theorem same_tau : b.s.τ = a.s.τ := by
  induction t with
  | start => rfl
  | step _ _ _ _ _ ih => exact ih

theorem tau_step (i : Fin t.length) : (t.atStep i).node.s.τ = a.s.τ := by
  induction t with
  | start => exact Fin.elim0 i
  | @step u t w y q hp hb ih =>
    rw [atStep_step]
    cases i using Fin.lastCases with
    | last => rw [through_last]; exact t.same_tau
    | cast i => rw [through_castSucc]; exact ih i

theorem tau_through (i : Fin (t.length+1)) :
    (t.throughStep y q i).node.s.τ = a.s.τ := by
  cases i using Fin.lastCases with
  | last => rw [through_last]; exact t.same_tau
  | cast i => rw [through_castSucc]; exact t.tau_step i

theorem effort_sum :
    ∑ i, (t.throughStep y q i).effort = t.movement + b.s.q.p*w.stepTerms :=
  t.sum_through y q (fun b {w} _ _ => b.s.q.p*w.stepTerms)

theorem source_sum (h : MarkRates f.n z.D A H ε K) (v : t.Valid) (u : b.Witness y q) :
    ∑ i, (t.throughStep y q i).source ≤ t.comparison + b.s.q.p*q.f.Cs b.p.o z.D C₀ +
      2*(t.sum (fun b {_} y _ => b.marked y) + b.marked y) := by
  refine (sum_le_sum (fun i _ =>
    (t.throughStep y q i).source_bound h (t.valid_through y q v u i))).trans_eq ?_
  rw [sum_add_distrib,← mul_sum]
  exact congrArg₂ (· + ·)
    (t.sum_through y q (fun b {_} _ q => b.s.q.p*q.f.Cs b.p.o z.D C₀))
    (congrArg ((2:ℝ) * ·) (t.sum_through y q (fun b {_} y _ => b.marked y)))

def Endpoints (K : ℝ) :=
  ∀ i, (t.throughStep y q i).endpoint K (window (t.throughStep y q) i)

theorem endpoint_sum (hc : 0 ≤ C₀) (hk : 0 ≤ K) (hs : C₀*a.s.τ*K ≤ 1/T f.n)
    (h : t.Endpoints y q K) :
    t.error+b.s.q.p*q.f.err C₀ ≤
      C₀*a.s.τ*K*(5*T f.n*∑ i, (t.throughStep y q i).source +
        (t.movement+b.s.q.p*w.stepTerms)) := by
  have ht := a.s.ht
  rw [← t.effort_sum]
  refine le_trans (t.sum_through y q (fun b {_} _ q => b.s.q.p*q.f.err C₀)).symm.le ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (window_bound _ a.s.q.tp) le_rfl) (by positivity))
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have hτ := t.tau_through y q i
  rw [←hτ] at hs ⊢
  exact (t.throughStep y q i).err hc hk (window_nn _ i) hs (h i)

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §13. The marked, deferred and exceptional row inequalities along a prefix of late steps -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset OrderData Preparation
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ} {C₀ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}

open Slicing.Manuscript.BudgetRun
variable {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀) {K : ℝ}

def basic (b : LateNode f z Λ₀ C C' A H ε c₁) (w : Move b.s.data) :=
  b.s.q.p*(b.s.d.a*w.V + b.s.Pi w.z + b.qterm)

theorem potential_nonneg (b : LateNode f z Λ₀ C C' A H ε c₁) : 0 ≤ b.potential := by
  unfold potential
  positivity

theorem potential_le (b : LateNode f z Λ₀ C C' A H ε c₁) : b.potential ≤ 34*b.s.q.B := by
  have hs : b.s.d.ed ≤ b.s.q.exceptional.card := by rw [b.b.fits.deferred]; exact b.e.ed_le
  have hb := MaxInput.exception_bound (s:=b.s) (.inr b.b.budget)
  rw [potential,b.s.hE]
  linarith only [hb,show (b.s.d.ed:ℝ) ≤ b.s.q.exceptional.card from Nat.cast_le.mpr hs]

theorem basic_nn (b : LateNode f z Λ₀ C C' A H ε c₁) (w : Move b.s.data) : 0 ≤ b.basic w :=
  mul_nonneg b.s.q.pp.le (add_nonneg (add_nonneg (mul_nonneg b.P.ha.le
    ((add_nonneg w.energy_nn b.s.q.bn).trans (b.V_lower w)))
    (b.s.Pi_nn b.P.ha.le b.b.law.cp.le _)) b.qterm_nn)

theorem basic_le (b : LateNode f z Λ₀ C C' A H ε c₁) (w : Move b.s.data) :
    b.basic w ≤ b.s.q.p*w.stepTerms +
      b.s.d.a*(b.s.q.p*b.s.q.B) + T f.n^(-varsigma f.n z.D)*Prefix.row b := by
  have ha : 0 < b.s.d.a := b.P.ha
  have hv : b.s.d.a*w.V = b.s.d.a*b.s.q.B + b.s.d.a*w.E+w.Pstar := by
    change _*((b.s.q.B+w.E)+w.Pstar/b.s.d.a) = _
    rw [mul_add,mul_add,mul_div_cancel₀ _ ha.ne']
  rw [basic,hv,Move.stepTerms,qterm,Prefix.row,Real.rpow_neg b.s.q.tp.le,
    div_eq_mul_inv _ (T f.n^(varsigma f.n z.D))]
  linarith only [mul_nonneg b.s.q.pp.le (b.s.Phi_nn w.z)]

theorem basic_step (hc : 1 ≤ C₀) :
    b.basic w + b.s.q.p*b.s.q.B ≤ b.s.q.p*w.stepTerms+q.nextInput.q.p*q.nextInput.q.B := by
  have hp := b.s.q.pp.le
  have ha : 0 ≤ b.s.d.a := b.P.ha.le
  have hb := mul_nonneg hp b.s.q.bn
  have hx := mul_nonneg (Real.rpow_pos_of_pos b.s.q.tp (-varsigma f.n z.D)).le (Prefix.row_nn b)
  have h₀ : 1 ≤ 2*C₀ := by linarith only [hc]
  rw [Prefix.increment y q]
  linarith only [b.basic_le w,le_mul_of_one_le_left (mul_nonneg ha hb) h₀,
    le_mul_of_one_le_left hx h₀,mul_nonneg b.s.iota_nonneg hb,mul_nonneg hp (q.f.err_nn C₀)]

theorem marks_step (h : MarkRates f.n z.D A H ε K) (hq : b.Witness y q) :
    b.marked y + q.nextInput.q.p*(32*(q.nextInput.d.ed:ℝ)+2*(q.nextInput.d.E.card:ℝ)) ≤
      b.s.q.p*b.potential + 512*K^2*b.basic w := by
  have hprice : q.nextInput.q.p = 2*b.s.q.p := q.price
  rw [hprice,marked,basic]
  linarith only [mul_le_mul_of_nonneg_left (local_telescope y q h hq) b.s.q.pp.le]

namespace Prefix
variable (t : Prefix a C₀ b)
def marks := t.sum (fun b {_} y _ => b.marked y)
def basics := t.sum (fun b {w} _ _ => b.basic w)

theorem basic_balance (hc : 1 ≤ C₀) :
    t.basics + a.s.q.p*a.s.q.B ≤ t.movement+b.s.q.p*b.s.q.B := by
  induction t with
  | start => exact le_rfl
  | @step b t w y q hp hb ih =>
    change (t.basics+b.basic w)+_ ≤ t.movement+b.s.q.p*w.stepTerms+q.nextInput.q.p*q.nextInput.q.B
    linarith only [ih,basic_step y q hc]

theorem marks_balance (h : MarkRates f.n z.D A H ε K) (ht : t.Valid) :
    t.marks+b.s.q.p*b.potential ≤ a.s.q.p*a.potential + 512*K^2*t.basics := by
  induction ht with
  | start => simp [marks,basics]
  | @step b t w y q hp hb _ hq ih =>
    change t.marks+b.marked y +
      q.nextInput.q.p*(32*(q.nextInput.d.ed:ℝ)+2*(q.nextInput.d.E.card:ℝ)) ≤
      _ + 512*K^2*(t.basics+b.basic w)
    linarith only [ih,marks_step y q h hq]

include t in
theorem initial_product : a.s.q.p*a.s.q.B ≤ b.s.q.p*b.s.q.B := by
  induction t with
  | start => exact le_rfl
  | @step b t w y q hp hb ih => exact ih.trans q.next_product

theorem movement_bound : t.movement ≤ 100*(b.s.q.p*b.s.q.B) := by
  have h₀ := MaxInput.residual_nn (s:=a.s) (Or.inr a.b.budget)
  linarith only [h₀,b.s.residual_le,t.residual,t.movement_le]

theorem basics_bound (hc : 1 ≤ C₀) : t.basics ≤ 101*(b.s.q.p*b.s.q.B) := by
  linarith only [t.basic_balance hc,t.movement_bound,mul_nonneg a.s.q.pp.le a.s.q.bn]

theorem marks_bound (h : MarkRates f.n z.D A H ε K) (ht : t.Valid) (hc : 1 ≤ C₀) :
    t.marks+b.s.q.p*b.potential ≤ 52000*K^2*(b.s.q.p*b.s.q.B) := by
  have hx := mul_le_mul_of_nonneg_left (t.basics_bound hc) (sq_nonneg K)
  have hy := mul_le_mul_of_nonneg_left a.potential_le a.s.q.pp.le
  have hz := le_mul_of_one_le_left (mul_nonneg b.s.q.pp.le b.s.q.bn) (one_le_pow₀ (n:=2) h.pos)
  linarith only [t.marks_balance h ht,hx,hy,hz,t.initial_product,mul_nonneg b.s.q.pp.le b.s.q.bn]

theorem marks_through (h : MarkRates f.n z.D A H ε K) (ht : t.Valid)
    (hc : 1 ≤ C₀) (hq : b.Witness y q) :
    t.marks+b.marked y ≤ 52000*K^2*(q.nextInput.q.p*q.nextInput.q.B) := by
  have hz := le_mul_of_one_le_left (mul_nonneg q.nextInput.q.pp.le q.nextInput.q.bn)
    (one_le_pow₀ (n:=2) h.pos)
  have hm : t.movement+b.s.q.p*w.stepTerms ≤ 100*(q.nextInput.q.p*q.nextInput.q.B) := by
    have h₀ := MaxInput.residual_nn (s:=a.s) (Or.inr a.b.budget)
    linarith only [h₀,q.nextInput.residual_le,residual_step y q,t.residual,t.movement_le,energy_step y q]
  have h₀ : t.basics+b.basic w ≤ 101*(q.nextInput.q.p*q.nextInput.q.B) := by
    linarith only [t.basic_balance hc,basic_step y q hc,hm,mul_nonneg a.s.q.pp.le a.s.q.bn]
  have h₁ : 0 ≤ q.nextInput.q.p*(32*(q.nextInput.d.ed:ℝ)+2*(q.nextInput.d.E.card:ℝ)) := by
    have := q.nextInput.q.pp
    positivity
  linarith only [t.marks_balance h ht,marks_step y q h hq,h₁,
    mul_le_mul_of_nonneg_left h₀ (sq_nonneg K),mul_le_mul_of_nonneg_left a.potential_le a.s.q.pp.le,
    t.initial_product.trans q.next_product,hz,mul_nonneg q.nextInput.q.pp.le q.nextInput.q.bn]

theorem product_input (hc : 1 ≤ C₀) :
    b.s.q.p*b.s.q.B ≤ productFactor C₀*t.Z := by
  cases t with
  | start =>
    have hh : 1 ≤ productFactor C₀ :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by linarith only [hc])) (by linarith only [hc])
    simp only [Z,rows,error,sum_start,mul_zero,add_zero]
    exact le_mul_of_one_le_left (mul_nonneg a.s.q.pp.le a.s.q.bn) hh
  | @step b t w y q hp hb =>
    rw [Z_step]
    exact t.eq75_product y q hc

theorem eq76_marks (h : MarkRates f.n z.D A H ε K) (ht : t.Valid) (hc : 1 ≤ C₀) :
    t.marks ≤ 52000*K^2*(productFactor C₀*t.Z) :=
  (le_add_of_nonneg_right (mul_nonneg b.s.q.pp.le b.potential_nonneg)).trans
    ((t.marks_bound h ht hc).trans (mul_le_mul_of_nonneg_left (t.product_input hc) (by positivity)))

theorem eq76_marks_through (h : MarkRates f.n z.D A H ε K) (ht : t.Valid)
    (hc : 1 ≤ C₀) (hq : b.Witness y q) :
    t.marks+b.marked y ≤ 52000*K^2*(productFactor C₀*t.through y q) :=
  (t.marks_through y q h ht hc hq).trans
    (mul_le_mul_of_nonneg_left (t.eq75_product y q hc) (by positivity))

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Absorption of the supremum term and exclusion of a first budget crossing -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

variable {m : ℕ} {K : ℝ}
  (s : Fin m → StepIndex f z Λ₀ C C' A H ε c₁ C₀)
  (j : StepIndex f z Λ₀ C C' A H ε c₁ C₀)

namespace Prefix
variable (t : Prefix a C₀ b) {F G : ℝ}

def windowFactor (K C₀ : ℝ) := 600000*K^2*productFactor C₀

theorem windowFactor_nn (K : ℝ) (hc : 1 ≤ C₀) : 0 ≤ windowFactor K C₀ := by
  have hp := zero_lt_one.trans_le hc
  unfold windowFactor productFactor
  positivity

theorem through_nn : 0 ≤ t.through y q := by
  have ht := b.s.q.tp
  exact add_nonneg (add_nonneg t.Z_nn (mul_nonneg (by positivity) (row_nn b)))
    (mul_nonneg b.s.q.pp.le (q.f.err_nn _))

private theorem window_ineq {X Y U V B D Z T K : ℝ}
    (hT : 1 ≤ T) (hK : 1 ≤ K) (hV : 0 ≤ V) (hY : 0 ≤ Y) (hB : 0 ≤ B)
    (h : X ≤ Y + 2*U) (hq : U ≤ 52000*K^2*B)
    (he : V+Y ≤ 101*B) (hb : B = D*Z) :
    5*T*X+V ≤ 600000*K^2*D*T*Z := by
  have hn := mul_nonneg (zero_le_one.trans hT) hB
  have hm := le_mul_of_one_le_left hn (one_le_pow₀ (n:=2) hK)
  have hx := mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hq (by norm_num)))) (zero_le_one.trans hT)
  have hv := le_mul_of_one_le_left hV hT
  have hu := mul_le_mul_of_nonneg_left he (zero_le_one.trans hT)
  rw [show 600000*K^2*D*T*Z = 600000*K^2*(T*B) by rw [hb]; ring]
  linarith only [hx,hv,hu,hm,hn,mul_nonneg (zero_le_one.trans hT) hV]

theorem overlap_bound (hc : 1 ≤ C₀) (h : MarkRates f.n z.D A H ε K)
    (v : t.Valid) (u : b.Witness y q) :
    5*T f.n*∑ i, (t.throughStep y q i).source +
      (t.movement+b.s.q.p*w.stepTerms) ≤
      windowFactor K C₀*T f.n*t.through y q := by
  have hm : 0 ≤ t.movement + b.s.q.p*w.stepTerms :=
    (sum_nonneg (fun i _ => (t.throughStep y q i).effort_nn)).trans_eq (t.effort_sum y q)
  have hq : 0 ≤ t.comparison + b.s.q.p*q.f.Cs b.p.o z.D C₀ :=
    (sum_nonneg (fun i _ => mul_nonneg (t.throughStep y q i).node.s.q.pp.le
      (t.throughStep y q i).comparison_nn)).trans_eq
        (t.sum_through y q (fun b {_} _ q => b.s.q.p*q.f.Cs b.p.o z.D C₀))
  have hb := (mul_nonneg q.nextInput.q.pp.le q.nextInput.q.bn).trans (t.eq75_product y q hc)
  exact window_ineq b.s.q.tg h.pos hm hq hb (t.source_sum y q h v u)
    (t.eq76_marks_through y q h v hc u)
    (by linarith only [t.eq75_terms y q,t.eq75_product y q hc]) rfl

theorem err_bound (hc : 1 ≤ C₀) (h : MarkRates f.n z.D A H ε K)
    (v : t.Valid) (u : b.Witness y q)
    (hf : 0 ≤ F) (hs : C₀*a.s.τ*F ≤ 1/T f.n)
    (ha : C₀*a.s.τ*F*windowFactor K C₀*T f.n ≤ 1/4)
    (he : t.Endpoints y q F) :
    t.error+b.s.q.p*q.f.err C₀ ≤ t.through y q/4 := by
  have hp := mul_nonneg (mul_nonneg (zero_le_one.trans hc) a.s.ht) hf
  have hv := mul_le_mul_of_nonneg_right ha (t.through_nn y q)
  refine (t.endpoint_sum y q (zero_le_one.trans hc) hf hs he).trans ?_
  refine (mul_le_mul_of_nonneg_left (t.overlap_bound y q hc h v u) hp).trans ?_
  linarith only [hv]

theorem Z_closed (he : t.error+b.s.q.p*q.f.err C₀ ≤ t.through y q/4)
    (hr : t.rows+row b ≤ G*t.through y q)
    (hg : 4*G ≤ T f.n^(varsigma f.n z.D)) :
    t.through y q ≤ 2*(a.s.q.p*a.s.q.B) := by
  have ht := b.s.q.tp
  have hn : 0 < T f.n^(varsigma f.n z.D) := Real.rpow_pos_of_pos ht _
  have hw : T f.n^(-varsigma f.n z.D)*(t.rows+row b) ≤ t.through y q/4 := by
    rw [Real.rpow_neg ht.le,← div_eq_inv_mul,div_le_iff₀ hn]
    linarith only [hr,mul_le_mul_of_nonneg_right hg (t.through_nn y q)]
  unfold through Z at *
  linarith only [hw,he]

theorem product_of_endpoints (hc : 1 ≤ C₀) (h : MarkRates f.n z.D A H ε K)
    (v : t.Valid) (u : b.Witness y q)
    (hf : 0 ≤ F) (hs : C₀*a.s.τ*F ≤ 1/T f.n)
    (ha : C₀*a.s.τ*F*windowFactor K C₀*T f.n ≤ 1/4)
    (he : t.Endpoints y q F)
    (hr : t.rows+row b ≤ G*t.through y q)
    (hg : 4*G ≤ T f.n^(varsigma f.n z.D))
    (hp : productFactor C₀*(2*(a.s.q.p*a.s.q.B)) < (f.n:ℝ)^2) :
    q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2 := by
  have h₀ : 0 ≤ productFactor C₀ := by
    have := zero_lt_one.trans_le hc
    unfold productFactor
    positivity
  have herr := t.err_bound y q hc h v u hf hs ha he
  exact (t.eq75_product y q hc).trans_lt
    ((mul_le_mul_of_nonneg_left (t.Z_closed y q herr hr hg) h₀).trans_lt hp)

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Closing (74) before the last signing, and at the completed output -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

namespace Packet
variable (u : Packet f z C)
def row := u.p.o.p*(u.p.o.Q/T f.n + u.p.o.H/L f.n)
theorem row_nn : 0 ≤ u.row :=
  mul_nonneg u.p.o.pp.le (add_nonneg (div_nonneg u.p.o.Q_nn u.p.o.tp.le)
    (div_nonneg ((Nat.cast_nonneg _).trans u.p.o.H_ge_card) u.p.o.lp.le))

theorem row_le : u.row ≤ 1/T f.n*u.jointRows + 1/L f.n*u.heavyRows := by
  unfold row jointRows heavyRows
  have h := div_nonneg (mul_nonneg u.p.o.pp.le u.p.o.Dlow_nn) u.p.o.tp.le
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]
end Packet

namespace Prefix
variable (t : Prefix a C₀ b) (v : Packet f z C)

theorem total_eq (F : Packet f z C → ℝ) :
    t.total v F = t.sum (fun b {_} _ _ => F b.previous) + F b.previous + F v := by
  induction t generalizing v with
  | start => simp [total,length,atPacket,Finset.sum_range_succ]
  | @step b t w y q hp hb ih =>
    rw [total,length,sum_range_succ,show t.length+1+1 = t.length+2 by rfl]
    have he : ∑ i ∈ range (t.length+2), F ((t.step y q hp hb).atPacket v i) =
        t.total (b.proposal y) F := by
      apply sum_congr rfl
      intro i hi
      rw [atPacket,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [he,ih,atPacket,ite_eq_right (by omega),sum_step]
    rfl

theorem total_step (F : Packet f z C → ℝ)
    (hp : q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2) (hb : 1 ≤ q.nextInput.q.B) :
    (t.step y q hp hb).total v F = t.total (b.proposal y) F + F v := by
  rw [total_eq,total_eq,sum_step]
  rfl

theorem row_previous (b : LateNode f z Λ₀ C C' A H ε c₁) :
    b.previous.row = row b := by
  change b.p.o.p*(b.p.o.Q/T f.n+b.p.o.H/L f.n) = _
  rw [b.b.law.price,row]

theorem total_rows :
    t.total v Packet.row = t.rows + row b + v.row := by
  rw [total_eq]
  simp only [row_previous,rows]

/-- In (74) include the cost of the proposals already formed at the open step. -/
def pending := t.Z + T f.n^(-varsigma f.n z.D)*(row b+(b.proposal y).row)

theorem Z_le_pending : t.Z ≤ t.pending y :=
  le_add_of_nonneg_right (mul_nonneg (Real.rpow_pos_of_pos b.s.q.tp _).le
    (add_nonneg (row_nn b) (Packet.row_nn _)))

theorem pending_nn : 0 ≤ t.pending y := t.Z_nn.trans (t.Z_le_pending y)

theorem pending_eq : t.pending y = a.s.q.p*a.s.q.B +
    T f.n^(-varsigma f.n z.D)*t.total (b.proposal y) Packet.row + t.error := by
  rw [pending,total_rows,Z]
  ring

variable {t v}

theorem Charges.rows_le (h : t.Charges v R) : t.total v Packet.row ≤ 2*R := by
  refine (t.total_mono v Packet.row_le).trans ?_
  rw [total_add,total_mul,total_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left h.joint (one_div_pos.mpr b.p.o.tp).le)
    (mul_le_mul_of_nonneg_left h.heavy (one_div_pos.mpr b.p.o.lp).le)).trans_eq (by
      have := b.p.o.tp
      have := b.p.o.lp
      field_simp
      ring)

structure ClosingRates (a : LateNode f z Λ₀ C C' A H ε c₁) (C₀ K F G : ℝ) : Prop where
  base : 1 ≤ C₀
  marks : MarkRates f.n z.D A H ε K
  follow : 0 ≤ F
  small : C₀*a.s.τ*F ≤ 1/T f.n
  absorb : C₀*a.s.τ*F*windowFactor K C₀*T f.n ≤ 1/4
  discount : 8*G ≤ T f.n^(varsigma f.n z.D)
  cost : 0 ≤ G

def Follows (a : LateNode f z Λ₀ C C' A H ε c₁) (C₀ F : ℝ) :=
  ∀ {b}, ∀ t : Prefix a C₀ b, t.Valid → ∀ {w : Move b.s.data} (y : b.b.Bundle w)
    (q : b.Result y C₀), b.Witness y q → t.Endpoints y q F

variable (t) (h : ClosingRates a C₀ K F G) (hf : Follows a C₀ F) (ht : t.Valid)
include h hf ht

theorem error_input : t.error ≤ t.Z/4 := by
  cases ht with
  | start =>
    exact (show (start (C₀:=C₀) (a:=a)).error = 0 from rfl).trans_le
      (div_nonneg (Z_nn _) (by norm_num))
  | @step b t w y q hp hb v u =>
    rw [Z_step]
    exact t.err_bound y q h.base h.marks v u h.follow h.small h.absorb (hf t v y q u)

theorem pending_closed (hr : t.total (b.proposal y) Packet.row ≤ 2*(G*t.pending y)) :
    t.pending y ≤ 2*(a.s.q.p*a.s.q.B) := by
  have hp := t.pending_nn y
  have hk := Real.rpow_pos_of_pos b.s.q.tp (varsigma f.n z.D)
  have hd : T f.n^(-varsigma f.n z.D)*t.total (b.proposal y) Packet.row ≤
      t.pending y/4 := by
    rw [Real.rpow_neg b.s.q.tp.le,← div_eq_inv_mul,div_le_iff₀ hk]
    linarith only [hr,mul_le_mul_of_nonneg_right h.discount hp]
  linarith only [t.pending_eq y,t.error_input h hf ht,t.Z_le_pending y,hd]

theorem product_closed (u : b.Witness y q)
    (hr : t.total (b.proposal y) Packet.row ≤ 2*(G*t.pending y))
    (hp : productFactor C₀*(3*(a.s.q.p*a.s.q.B)) < (f.n:ℝ)^2) :
    q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2 := by
  have he := t.err_bound y q h.base h.marks ht u h.follow h.small h.absorb (hf t ht y q u)
  have h₀ := mul_nonneg (Real.rpow_pos_of_pos b.s.q.tp (-varsigma f.n z.D)).le
    (b.proposal y).row_nn
  have hc := t.pending_closed y h hf ht hr
  have hw : t.through y q ≤ 3*(a.s.q.p*a.s.q.B) := by
    unfold pending through at *
    linarith only [he,hc,h₀,t.error_nn,mul_nonneg a.s.q.pp.le a.s.q.bn]
  have hm : 0 ≤ productFactor C₀ := by
    have := zero_le_one.trans h.base
    unfold productFactor
    positivity
  exact (t.eq75_product y q h.base).trans_lt
    ((mul_le_mul_of_nonneg_left hw hm).trans_lt hp)

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Prescribed coordinate costs on every actual late prefix -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

private theorem prescribed_scalar {E p B L T a Λ G : ℝ} (hl : 1 ≤ L) (ht : T^3 ≤ L)
    (ha : 1/L ≤ a) (hu : L^200 ≤ Λ) (hp : 0 ≤ p) (hb : 0 ≤ B) (hg : 5184 ≤ G)
    (he : E ≤ 2*B/a) :
    5184*p*E/Λ^2 + G*p*T^3*B/Λ^2 ≤ 3*G*(p*B) := by
  have hL := zero_lt_one.trans_le hl
  have h₀ := (le_self_pow₀ hl (by decide : (200:ℕ) ≠ 0)).trans hu
  have hΛ := hL.trans_le h₀
  have h₁ := h₀.trans (le_self_pow₀ (hl.trans h₀) (by decide : (2:ℕ) ≠ 0))
  have he' : E ≤ 2*B*Λ^2 := by
    have h := he.trans (div_le_div_of_nonneg_left (by positivity) (one_div_pos.mpr hL) ha)
    rw [one_div,div_inv_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have hG : 0 ≤ G := by linarith only [hg]
  rw [←add_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 5184*p),
    mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ p*B*Λ^2),
    mul_le_mul_of_nonneg_left (ht.trans h₁) (by positivity : 0 ≤ G*p*B)]

theorem initial_cuts : (b.proposal y).initialCuts ≤ 3*b.b.par.G*(b.s.q.p*b.s.q.B) := by
  have hs : univ \ y.r.F₁ ⊆ w.J₀ ∪ (w.F₀ \ y.r.F₁) := by
    intro i hi
    by_cases h : i ∈ w.J₀
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,(mem_sdiff.mp hi).2⟩)
  have hh : ((univ \ y.r.F₁).card:ℝ) ≤ w.J₀.card + ((w.F₀ \ y.r.F₁).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hw : (w.J₀.card:ℝ) ≤ 5184*b.s.d.p*w.E/(b.P.drad*b.s.d.Λ)^2 := w.J₀_count b.P.hr
  rw [b.b.drad,one_mul] at hw
  have hl := Tests.scheduled_lambda b.b.schedule b.b.start b.b.horizon b.b.drad
  have ha : 1/L f.n ≤ b.s.d.a := b.p.lower.trans_eq b.b.law.rate
  refine (hh.trans (add_le_add hw y.l.count)).trans ?_
  rw [b.s.hp]
  exact prescribed_scalar b.s.q.hl b.s.q.hcube ha hl b.s.q.pp.le b.s.q.bn b.b.par.G_le y.st.h22.1

namespace Prefix
variable (t : Prefix a C₀ b)

theorem index_eq : b.i = a.i+t.length := by
  induction t with
  | start => rfl
  | @step b t w y q hp hb ih => exact congrArg Nat.succ ih

theorem length_le : (t.length:ℝ)+1 ≤ 5*L f.n := by
  have hn : t.length+1 ≤ horizonTwo f.n := by
    have := t.index_eq
    have := b.before
    omega
  have hp := b.p.o.lp
  have hh : 2/Real.log 2 ≤ 4 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    linarith only [h]
  have h := (horizonTwo_le hp hn).trans (add_le_add hh (div_le_self zero_le_one b.s.q.hl))
  rw [div_le_iff₀ hp,Nat.cast_add,Nat.cast_one] at h
  linarith only [h]

include t in
theorem same_G : b.b.par.G = a.b.par.G := by
  induction t with
  | start => rfl
  | step _ _ _ _ _ ih => exact ih

theorem total_initial :
    t.total (b.proposal y) Packet.initialCuts ≤
      a.previous.initialCuts+((t.length:ℝ)+1)*(3*a.b.par.G*(b.s.q.p*b.s.q.B)) := by
  have h := initial_cuts y
  rw [t.same_G] at h
  induction t with
  | start => simpa [total_eq,length] using h
  | @step b t w y' q hp hb ih =>
    have h' := initial_cuts y'
    rw [t.same_G] at h'
    rw [total_step,length,Nat.cast_succ]
    have hg : 0 ≤ a.b.par.G := by linarith only [a.b.par.G_le]
    have h₁ : b.s.q.p*b.s.q.B ≤ (b.child y' q hp hb).s.q.p*(b.child y' q hp hb).s.q.B :=
      q.next_product
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity :
      0 ≤ ((t.length:ℝ)+1)*(3*a.b.par.G))
    linarith only [ih y' h',h₂,h]

theorem initial_bound :
    t.total (b.proposal y) Packet.initialCuts ≤
      a.previous.initialCuts+15*a.b.par.G*(b.s.q.p*b.s.q.B)/Paper.price f.n z.D^2 := by
  refine (t.total_initial y).trans (add_le_add le_rfl ?_)
  have hg : 0 ≤ a.b.par.G := by linarith only [a.b.par.G_le]
  have hp := b.s.q.pp
  have hb := b.s.q.bn
  refine (mul_le_mul_of_nonneg_right t.length_le (by positivity)).trans ?_
  have ht : 1 < T f.n := by linarith only [b.s.q.ht]
  have hprice := price_pos b.p.o.lp ht z.hd
  have hδ := slack_gt_one ht z.hd
  have hw : L f.n*Paper.price f.n z.D^2 ≤ 1 := by
    rw [Paper.price,Slicing.H,div_pow,one_pow,←mul_div_assoc,mul_one,mul_pow,mul_pow,
      Real.sq_sqrt b.p.o.lp.le]
    apply (div_le_one (by have := b.p.o.lp; positivity)).mpr
    exact (le_mul_of_one_le_right b.p.o.lp.le (one_le_pow₀ ht.le)).trans
      (le_mul_of_one_le_right (mul_nonneg b.p.o.lp.le (sq_nonneg _)) (one_le_pow₀ hδ.le))
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hw (by positivity :
    0 ≤ 15*a.b.par.G*(b.s.q.p*b.s.q.B))]

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Moving and stopped marks, including the last unfinished preparation -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

open Reserved

theorem proposed_step_terms (b : LateNode f z Λ₀ C C' A H ε c₁)
    (w : Move b.s.data) : w.stepTerms ≤ 3*b.s.q.B := by
  obtain ⟨y⟩ := b.bundle w
  obtain ⟨γ,gap,h,hg,hγ⟩ := y.st.compare
  have hh := (w.energy_penalties h).trans hγ
  have he : b.s.d.a*w.E ≤ 2*b.s.q.B := (le_div_iff₀' b.P.ha).mp y.st.h22.1
  have hp : w.Pstar ≤ b.s.data.P w.Dstar := by
    have hb : 0 ≤ b.s.data.B := b.s.q.bn
    rw [Move.Pstar]
    split
    · exact le_rfl
    unfold MoveData.P
    split <;> positivity
  change 1/2*b.s.d.a*w.E + b.s.data.P w.Dstar + b.s.Phi w.z +
    b.s.Pi w.z + gap w.Dstar 0 ≤ b.s.q.B at hh
  rw [Move.stepTerms]
  linarith only [hh,hg _ _ w.allowed_Dstar,hp,he,b.s.q.bn]

theorem marks_open (h : MarkRates f.n z.D A H ε K) :
    b.s.q.p*y.r.X.card ≤ b.s.q.p*b.potential + 512*K^2*b.basic w := by
  have hs : 1 ≤ T f.n^(varsigma f.n z.D) :=
    (show 1 ≤ 128*K^2 by linarith only [one_le_pow₀ (n:=2) h.pos]).trans h.power
  have hd := (b.fail_local w h).1
  have hw := telescope_marks (ε:=0) (e':=0) (ed':=0) (late_mark y h) h.pos b.s.q.tg hs
    b.P.ha.le b.s.q.bn w.energy_nn (b.s.Pi_nn b.P.ha.le b.b.law.cp.le _)
    (b.V_lower w) b.qterm_nn (Nat.cast_nonneg _) hd (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by norm_num) h.power (by positivity) (by simpa)
  rw [basic,potential]
  have hx := mul_le_mul_of_nonneg_left hw b.s.q.pp.le
  linarith only [hx,mul_nonneg b.s.q.pp.le hd,
    mul_nonneg b.s.q.pp.le (Nat.cast_nonneg b.s.d.E.card : (0:ℝ) ≤ _)]

def markFactor (b : LateNode f z Λ₀ C C' A H ε c₁) :=
  8*((b.b.par.l₀:ℝ)+161)/z.cu^2+1/(z.cw^2*z.ce^2*b.b.par.δ^2)

theorem markFactor_nn (b : LateNode f z Λ₀ C C' A H ε c₁) : 0 ≤ b.markFactor := by
  unfold markFactor
  positivity

private theorem per_mark_scalar {p t l c d g u δ r : ℝ}
    (hp : 0 < p) (ht : 1 ≤ t) (hl : 1 ≤ l) (htl : t^2 ≤ l)
    (hc : 0 < c) (hd : 0 < d) (hg : 0 ≤ g) (hu : 0 < u) (hδ : 0 < δ)
    (hr : 0 < r) (hr' : r ≤ 1) :
    8*p*(g+161*t)/(u*r*Real.sqrt t)^2 + p/((d*(c/(l*t)))^2*δ^2*l^34) ≤
      (8*(g+161)/u^2+1/(d^2*c^2*δ^2))*p/r^2 := by
  have ht' := zero_lt_one.trans_le ht
  have hl' := zero_lt_one.trans_le hl
  rw [add_mul,add_div]
  apply add_le_add
  · rw [mul_pow,Real.sq_sqrt ht'.le]
    field_simp
    linarith only [le_mul_of_one_le_right hg ht]
  · have hs := (mul_le_of_le_one_right (sq_nonneg t) (pow_le_one₀ hr.le hr' (n:=2))).trans
      (htl.trans (le_self_pow₀ hl (by decide : (32:ℕ) ≠ 0)))
    field_simp
    linarith only [hs]

theorem mark_cost :
    (b.proposal y).v.mark ≤ b.markFactor*(b.s.q.p*y.r.X.card)/Paper.price f.n z.D^2 := by
  have ht : 1 < T f.n := by linarith only [b.s.q.ht]
  have hh : (b.b.plan y.l y.hm y.hx).perMark ≤ b.markFactor*b.s.q.p/Paper.price f.n z.D^2 := by
    rw [←b.s.hp]
    exact per_mark_scalar b.s.d.p_pos ht.le b.s.q.hl b.p.o.sq_le_L z.he z.hw
      (Nat.cast_nonneg _) z.hu b.b.par.hδ (price_pos b.p.o.lp ht z.hd)
      (price_bounds b.s.q.hl ht z.hd).2
  refine y.g.count.trans ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq ?_)
  change (y.r.X.card:ℝ)*(b.markFactor*b.s.q.p/Paper.price f.n z.D^2) = _
  ring

namespace Prefix
variable (t : Prefix a C₀ b)

include t in
theorem same_mark : b.markFactor = a.markFactor := by
  induction t with
  | start => rfl
  | step _ _ _ _ _ ih => exact ih

theorem basic_open :
    b.basic w ≤ 4*(b.s.q.p*b.s.q.B) + t.pending y := by
  have ha : b.s.d.a ≤ 1 := b.b.law.rate.symm.trans_le
    (b.p.upper.trans (div_le_self zero_le_one b.s.q.tg))
  have hu := b.basic_le w
  have hw := mul_le_mul_of_nonneg_left (proposed_step_terms b w) b.s.q.pp.le
  have hs := mul_le_of_le_one_left (mul_nonneg b.s.q.pp.le b.s.q.bn) ha
  have hn := mul_nonneg (Real.rpow_pos_of_pos b.s.q.tp (-varsigma f.n z.D)).le
    (b.proposal y).row_nn
  rw [pending]
  linarith only [hu,hw,hs,hn,t.Z_nn]

theorem marks_all (h : MarkRates f.n z.D A H ε K) (v : t.Valid) (hc : 1 ≤ C₀) :
    t.marks+b.s.q.p*y.r.X.card ≤
      55000*K^2*(productFactor C₀*t.pending y)+512*K^2*t.pending y := by
  have hm := t.marks_bound h v hc
  have hp : 0 ≤ productFactor C₀ := by
    have := zero_le_one.trans hc
    unfold productFactor
    positivity
  have hh := (t.product_input hc).trans (mul_le_mul_of_nonneg_left (t.Z_le_pending y) hp)
  have hd := mul_le_mul_of_nonneg_left hh (sq_nonneg K)
  have hn := mul_nonneg (sq_nonneg K) (mul_nonneg b.s.q.pp.le b.s.q.bn)
  linarith only [hm,marks_open y h,hd,hn,
    mul_le_mul_of_nonneg_left (t.basic_open y) (sq_nonneg K)]

theorem total_marked (h : MarkRates f.n z.D A H ε K) :
    t.total (b.proposal y) (fun u => u.v.mark) ≤
      a.V.mark + a.markFactor*(t.marks + b.s.q.p*y.r.X.card)/Paper.price f.n z.D^2 := by
  have hm := mark_cost y
  rw [t.same_mark] at hm
  induction t with
  | start => simpa [total_eq,marks,previous] using hm
  | @step b t w₀ y' q hp hb ih =>
    have hm' := mark_cost y'
    rw [t.same_mark] at hm'
    rw [total_step]
    have hx := ih y' hm'
    have hu : b.s.q.p*y'.r.X.card ≤ b.marked y' := by
      rw [marked]
      exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (b.fail_local w₀ h).1) (Nat.cast_nonneg _)) b.s.q.pp.le
    have hle := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu a.markFactor_nn)
      (sq_nonneg (Paper.price f.n z.D))
    rw [show (t.step y' q hp hb).marks = t.marks+b.marked y' from rfl]
    simp only [mul_add,add_div] at *
    linarith only [hx,hm,hle]

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Coordinate and product bounds from the weighted prefix estimates -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

namespace Prefix

def closingCost (C C₀ K G R frame marks : ℝ) :=
  15*frame*productFactor C₀ + marks*(55000*K^2*productFactor C₀+512*K^2) +
    4*(R+2222*max 1 C*G)

theorem closingCost_nn {frame marks : ℝ} (hc : 1 ≤ C₀) (hg : 0 ≤ G) (hr : 0 ≤ R)
    (hframe : 0 ≤ frame) (hmarks : 0 ≤ marks) :
    0 ≤ closingCost C C₀ K G R frame marks := by
  have := zero_le_one.trans hc
  have := zero_le_one.trans (le_max_left (1:ℝ) C)
  unfold closingCost productFactor
  positivity

theorem old_price {N : ℕ} {D : ℝ} (hl : 0 < L N) (ht : 1 < T N) (hD : 1 < D) :
    L N * T N^2 * Paper.price N D^2 ≤ 1 := by
  have hs := slack_gt_one ht hD
  have ht' := zero_lt_one.trans ht
  rw [Paper.price,Slicing.H,div_pow,one_pow,←mul_div_assoc,mul_one,mul_pow,mul_pow,
    Real.sq_sqrt hl.le]
  exact (div_le_one (by positivity)).mpr
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs.le))

variable (t : Prefix a C₀ b)

theorem older_le (hr : 0 ≤ R)
    (ho : t.total (b.proposal y) Packet.older ≤ R*T f.n^2*t.pending y) :
    L f.n*t.total (b.proposal y) Packet.older ≤ R*t.pending y/Paper.price f.n z.D^2 := by
  have ht : 1 < T f.n := by linarith only [a.p.o.ht]
  have hp := price_pos a.p.o.lp ht z.hd
  refine (mul_le_mul_of_nonneg_left ho a.p.o.lp.le).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (old_price a.p.o.lp ht z.hd)
    (mul_nonneg hr (t.pending_nn y))]

theorem deletion_cost (h : ClosingRates a C₀ K F G) (v : t.Valid)
    (hscale : T f.n^300 ≤ L f.n) (hr : 0 ≤ R)
    (hrow : t.Charges (b.proposal y) (G*t.pending y))
    (ho : t.total (b.proposal y) Packet.older ≤ R*T f.n^2*t.pending y) :
    (b.x.fixed.card:ℝ)+y.g.marks.J.card ≤
      ((a.x.fixed.card:ℝ)+a.previous.initialCuts+a.V.mark) +
      closingCost C C₀ K G R a.b.par.G a.markFactor*t.pending y/Paper.price f.n z.D^2 := by
  have hbase : 0 ≤ productFactor C₀ := by
    have := zero_le_one.trans h.base
    unfold productFactor
    positivity
  have hp := (t.product_input h.base).trans (mul_le_mul_of_nonneg_left (t.Z_le_pending y) hbase)
  have hg : 0 ≤ a.b.par.G := by linarith only [a.b.par.G_le]
  have h₁ := (t.initial_bound y).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp
      (show 0 ≤ 15*a.b.par.G by positivity)) (sq_nonneg _)))
  have h₂ := (t.total_marked y h.marks).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (t.marks_all y h.marks v h.base) a.markFactor_nn) (sq_nonneg _)))
  refine (t.fixed_and_proposed y hscale).trans ?_
  refine (add_le_add (add_le_add le_rfl (add_le_add h₁ h₂))
    (mul_le_mul_of_nonneg_left (add_le_add (t.older_le y hr ho) hrow.optional_le)
      (by norm_num))).trans_eq ?_
  unfold closingCost
  ring

def WeightedCharges (a : LateNode f z Λ₀ C C' A H ε c₁) (C₀ G : ℝ) :=
  ∀ {b}, ∀ t : Prefix a C₀ b, t.Valid → ∀ {w : Move b.s.data} (y : b.b.Bundle w),
    t.Charges (b.proposal y) (G*t.pending y)

def OldCharges (a : LateNode f z Λ₀ C C' A H ε c₁) (C₀ R : ℝ) :=
  ∀ {b}, ∀ t : Prefix a C₀ b, t.Valid → ∀ {w : Move b.s.data} (y : b.b.Bundle w),
    t.total (b.proposal y) Packet.older ≤ R*T f.n^2*t.pending y

theorem bounds {B : ℝ}
    (h : ClosingRates a C₀ K F G) (hf : Follows a C₀ F)
    (hscale : T f.n^300 ≤ L f.n) (hr : 0 ≤ R)
    (hs : WeightedCharges a C₀ G) (ho : OldCharges a C₀ R)
    (hp : productFactor C₀*(3*(a.s.q.p*a.s.q.B)) < (f.n:ℝ)^2)
    (hB : ((a.x.fixed.card:ℝ)+a.previous.initialCuts+a.V.mark) +
      closingCost C C₀ K G R a.b.par.G a.markFactor*(2*(a.s.q.p*a.s.q.B))/
        Paper.price f.n z.D^2 ≤ B*f.k/Paper.price f.n f.D) :
    a.PrefixBounds C₀ B := by
  constructor
  · intro b t v w y
    have hg : 0 ≤ a.b.par.G := by linarith only [a.b.par.G_le]
    have hx := closingCost_nn (C:=C) (K:=K) h.base h.cost hr hg a.markFactor_nn
    have hrow := hs t v y
    exact (t.deletion_cost y h v hscale hr hrow (ho t v y)).trans
      ((add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (t.pending_closed y h hf v hrow.rows_le) hx) (sq_nonneg _))).trans hB)
  intro b t v w y q u _
  exact t.product_closed y q h hf v u (hs t v y).rows_le hp

theorem bounds_of_entry {D₀ D₁ B : ℝ}
    (h : ClosingRates a C₀ K F G) (hf : Follows a C₀ F)
    (hscale : T f.n^300 ≤ L f.n) (hr : 0 ≤ R)
    (hs : WeightedCharges a C₀ G) (ho : OldCharges a C₀ R)
    (hD : z.D = f.D)
    (h₀ : a.s.q.p*a.s.q.B ≤ D₀*(f.k*f.initialPrice))
    (h₁ : (a.x.fixed.card:ℝ)+a.previous.initialCuts+a.V.mark ≤ D₁*(f.k/f.initialPrice))
    (hp : productFactor C₀*(3*(D₀*(f.k*f.initialPrice))) < (f.n:ℝ)^2)
    (hB : D₁ + 2*closingCost C C₀ K G R a.b.par.G a.markFactor*D₀ ≤ B) :
    a.PrefixBounds C₀ B := by
  have hg : 0 ≤ a.b.par.G := by linarith only [a.b.par.G_le]
  have hx := closingCost_nn (C:=C) (K:=K) h.base h.cost hr hg a.markFactor_nn
  have hu : 0 ≤ productFactor C₀ := by
    have := zero_le_one.trans h.base
    unfold productFactor
    positivity
  have hprice : 0 < f.initialPrice :=
    price_pos a.p.o.lp (by linarith only [a.s.q.ht]) (hD ▸ z.hd)
  refine bounds h hf hscale hr hs ho ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 3)) hu).trans_lt hp) ?_
  rw [congrArg (Paper.price f.n) hD]
  refine (add_le_add h₁ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2)) hx)
    (sq_nonneg _))).trans ?_
  change _ + _ / f.initialPrice^2 ≤ B*f.k/f.initialPrice
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)) hprice.le)
  exact le_of_eq (by field_simp)

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §§13, 15. A retained row keeps its weight and halves its ratio -/
noncomputable section
namespace Slicing.Paper
open Finset RealMove Slicing.Manuscript.Assign
open scoped Classical
variable {N n k : ℕ} {ι : Type*}

namespace OrderData
variable (o : OrderData N n k)

def usage (g : ℝ → ℝ) := ∑ j ∈ o.recent, o.w j*g (o.f j)

theorem usage_nn {g : ℝ → ℝ} (hg : ∀ f, 0 < f → 0 ≤ g f) :
    0 ≤ o.usage g :=
  sum_nonneg fun j hj => mul_nonneg (o.wp j hj).le (hg _ (o.f_pos hj))

theorem usage_one : o.usage (fun _ => 1) = o.proposedMass := by
  rw [usage,proposedMass,mul_sum]
  exact sum_congr rfl fun j _ => by rw [f,mul_div_cancel₀ _ o.pp.ne',mul_one]

theorem usage_sum (g l : ℝ → ℝ) :
    o.usage (fun f => g f + l f) = o.usage g + o.usage l := by
  simp only [usage,mul_add,sum_add_distrib]

end OrderData

/-- A spending function and the balance after each use. Both are expressed
per unit of assignment weight, and will be multiplied by the current rate. -/
structure UsageLaw (N : ℕ) (g l : ℝ → ℝ) (B H : ℝ) : Prop where
  spend : ∀ f, 0 < f → 0 ≤ g f
  left : ∀ f, 0 < f → 0 ≤ l f
  low : ∀ f, 0 < f → f ≤ 1 → g f + l f ≤ B
  high : ∀ f, 1 < f → g f + l f ≤ H
  decrease : ∀ f, 1/L N^80 ≤ f → 2*f ≤ 1 → g f + l f ≤ l (2*f)
  base : 0 ≤ B
  extra : 0 ≤ H

namespace Proposal
variable {q : Groups N k ι} {x : RowData n k} (r : Proposal q x)
  (hph : r.phaseOne = false) {a : ℝ} (ha : 0 < a) (pl : Bool)

theorem fresh_ratio {t : ℝ} {j : Fin k} (hj : j ∈ r.newRows t) :
    (r.order hph a ha pl).w j = 2*q.p*t ∧ (r.order hph a ha pl).f j = t := by
  have ht := (r.mem_new.mp hj).2.2.1
  have hl : Sum.inr t ∈ r.labels := r.right_label.mpr ⟨ht,j,hj⟩
  have hw : (r.order hph a ha pl).w j = 2*q.p*t := by
    change r.proposedWeight (r.labelOf j) = _
    rw [r.label_eq hl hj,r.proposed_right]
    simp [birth,Birth.weight,Birth.factor,hph]
  refine ⟨hw,?_⟩
  rw [OrderData.f,hw]
  exact mul_div_cancel_left₀ _ (mul_pos (by norm_num) q.pp).ne'

theorem kept_ratio (hl : q.lateStart ≤ q.now+1)
    {j : Fin k} (hj : j ∈ (r.order hph a ha pl).recent) (hn : j ∉ r.reassign) :
    ∃ i ∈ q.I, j ∈ (q.G i).rows ∧ ¬(q.G i).old N ∧
      (r.order hph a ha pl).w j = q.w i ∧ 2*(r.order hph a ha pl).f j ≤ 1 := by
  let Q := r.proposed hph
  have hk : j ∈ r.keep := mem_sdiff.mpr ⟨(mem_filter.mp hj).1,hn⟩
  rw [←r.keep_cover] at hk
  obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hk
  have hu : Sum.inl i ∈ r.labels := r.left_label.mpr ⟨hi,j,hr⟩
  have he := r.label_eq hu hr
  have hh : Sum.inl i ∈ Q.recentLabels := mem_filter.mpr
    ⟨hu,by rw [←he];exact (mem_filter.mp hj).2⟩
  have hp : q.phaseOne i = false := Q.recent_phase hl _ hh
  have hm : q.h i ≤ 1 := le_of_not_gt fun hu =>
    (r.retained_iff hi |>.mp hr).2.2.2 ⟨hph,hp,hu⟩
  have ht : ¬(q.G i).old N := fun h => (mem_filter.mp hh).2 (Nat.le_succ_of_le h)
  have hw : (r.order hph a ha pl).w j = q.w i := by
    change r.proposedWeight (r.labelOf j) = _
    rw [he,r.proposed_left,ite_eq_right (fun h => ht h.2),mul_one]
  refine ⟨i,hi,(r.mem_retained.mp hr).1,ht,hw,?_⟩
  rw [OrderData.f,hw]
  change 2*(q.w i/(2*q.p)) ≤ 1
  rw [show 2*(q.w i/(2*q.p)) = q.w i/q.p by ring,div_le_one q.pp]
  exact (q.phase_two_cap i hi hp).trans (mul_le_of_le_one_right q.pp.le hm)

variable {g l : ℝ → ℝ} {B H : ℝ}
theorem fresh_usage (h : UsageLaw N g l B H) :
    let o := r.order hph a ha pl
    (∑ j ∈ o.recent ∩ r.reassign, o.w j*(g (o.f j)+l (o.f j))) ≤
      B*r.Mone + H*(48*r.bandK*T N*(q.p*q.B)) := by
  intro o
  have hn : ∀ t ∈ dyadicLevels q.mStar, ∀ j ∈ r.newRows t, 0 < o.f j ∧ 0 < o.w j := by
    intro t ht j hj
    have := q.pp
    have := zero_lt_one.trans_le (dyadic_bounds q.star_ge ht).1
    obtain ⟨hw,hf⟩ := r.fresh_ratio hph ha pl hj
    unfold o
    rw [hw,hf]
    constructor <;> positivity
  have hs : o.recent ∩ r.reassign ⊆ (dyadicLevels q.mStar).biUnion r.newRows :=
    inter_subset_right.trans_eq r.new_cover.symm
  refine (sum_le_sum_of_subset_of_nonneg hs (fun j hj _ => ?_)).trans ?_
  · obtain ⟨t,ht,hj⟩ := mem_biUnion.mp hj
    obtain ⟨hf,hw⟩ := hn t ht j hj
    exact mul_nonneg hw.le (add_nonneg (h.spend _ hf) (h.left _ hf))
  rw [sum_biUnion (fun _ _ _ _ h => r.new_disjoint h),←add_sum_erase _ _ (unit_mem _)]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∑ _j ∈ r.newRows 1, (2*q.p)*B := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hw,hf⟩ := r.fresh_ratio hph ha pl hj
        unfold o
        rw [hw,hf,mul_one]
        exact mul_le_mul_of_nonneg_left (h.low 1 zero_lt_one le_rfl) (by have := q.pp; positivity)
      _ = _ := by rw [sum_const,nsmul_eq_mul,Mone];ring
  have hu := r.charge_split hph
  rw [r.charged_two hph,Mone,add_le_add_iff_left] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu h.extra)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  have ht' := lt_of_le_of_ne (dyadic_bounds q.star_ge (mem_erase.mp ht).2).1
    (Ne.symm (mem_erase.mp ht).1)
  calc
    _ ≤ ∑ _j ∈ r.newRows t, (2*q.p*t)*H := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hw,hf⟩ := r.fresh_ratio hph ha pl hj
      unfold o
      rw [hw,hf]
      exact mul_le_mul_of_nonneg_left (h.high t ht') (by have := q.pp; positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

theorem usage_step (hl : q.lateStart ≤ q.now+1) (hd : q.RecentDoubling)
    (h : UsageLaw N g l B H) (o : OrderData N n k) (hp : o.p = q.p)
    (hr : ∀ i ∈ q.I, ¬(q.G i).old N → ∀ j ∈ (q.G i).rows,
      j ∈ o.recent ∧ o.w j = q.w i) :
    let u := r.order hph a ha pl
    u.usage g + u.usage l ≤ o.usage l + (B*r.Mone + H*(48*r.bandK*T N*(q.p*q.B))) := by
  intro u
  have hs : u.recent \ r.reassign ⊆ o.recent := by
    intro j hj
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hj
    obtain ⟨i,hi,hj,ht,_⟩ := r.kept_ratio hph ha pl hl hx hn
    exact (hr i hi ht j hj).1
  rw [←OrderData.usage_sum,OrderData.usage,←sum_sdiff (show u.recent ∩ r.reassign ⊆ u.recent from inter_subset_left),
    show u.recent \ (u.recent ∩ r.reassign) = u.recent \ r.reassign by ext; simp]
  refine add_le_add ?_ (r.fresh_usage hph ha pl h)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun j hj _ =>
    mul_nonneg (o.wp j hj).le (h.left _ (o.f_pos hj))))
  apply sum_le_sum
  intro j hj
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hj
  obtain ⟨i,hi,hj,ht,hw,hf⟩ := r.kept_ratio hph ha pl hl hx hn
  obtain ⟨hy,he⟩ := hr i hi ht j hj
  have hq : u.w j = o.w j := hw.trans he.symm
  have ht' : o.f j = 2*u.f j := by
    rw [OrderData.f,OrderData.f,hq,hp]
    change o.w j/q.p = 2*(o.w j/(2*q.p))
    ring
  rw [ht',hq]
  exact mul_le_mul_of_nonneg_left
    (h.decrease _ (r.order_recent_ratio hph a ha pl hd j hx) hf) (o.wp j hy).le

end Proposal
end Slicing.Paper
end
end

@[expose] public section

/-! # §13. Equation (77) and weighted sums on the actual late packets -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)
variable {g l : ℝ → ℝ} {ξ ζ : ℝ}

def unitFactor (C c M : ℝ) := 414*max (2*C) (256*C/c^2)*M

theorem unitFactor_nn (b : LateNode f z Λ₀ C C' A H ε c₁) :
    0 ≤ unitFactor C c₁ b.s.q.M := by
  have hc : 0 ≤ C := by linarith only [b.large]
  have hm := zero_lt_one.trans_le b.s.q.hm
  unfold unitFactor
  positivity

theorem birth_bound :
    b.s.d.a*y.r.Mone ≤ unitFactor C c₁ b.s.q.M*b.basic w ∧
    b.s.d.a*(48*y.r.bandK*T f.n*(b.s.q.p*b.s.q.B)) ≤
      T f.n*unitFactor C c₁ b.s.q.M*b.basic w := by
  have hu : b.s.q.B + y.r.E ≤ w.V := by
    have he : y.r.E = w.E := by
      rw [Proposal.E,y.l.move,Move.E]
      change _ = b.s.d.p * _
      rw [b.s.hp]
    rw [he,add_comm]
    exact b.V_lower w
  have hd : 0 ≤ b.s.d.a := b.P.ha.le
  have hp := b.s.q.pp
  have hb := b.s.q.bn
  have hk := y.r.bandK_pos
  have hm := zero_lt_one.trans_le b.s.q.hm
  have hK : unitFactor C c₁ b.s.q.M = 414*y.r.bandK*b.s.q.M := by
    rw [unitFactor,Proposal.bandK,y.l.upper,y.l.lower,b.gap]
  have h₁ : b.s.q.p*(b.s.d.a*w.V) ≤ b.basic w := by
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (b.s.Pi_nn hd b.b.law.cp.le w.z)).trans
      (le_add_of_nonneg_right b.qterm_nn)) hp.le
  rw [hK]
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ 414*y.r.bandK*b.s.q.M)
  constructor
  · have he := y.r.eq12_late (b.counts y) (b.s.late_iff.mp b.b.law.late) hu
    exact (mul_le_mul_of_nonneg_left he hd).trans ((le_of_eq (by ring)).trans h₂)
  have h₃ : b.s.q.p*(b.s.d.a*b.s.q.B) ≤ b.basic w :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left w.energy_nn).trans (b.V_lower w)) hd) hp.le).trans h₁
  have h₄ : 48*y.r.bandK ≤ 414*y.r.bandK*b.s.q.M := by
    linarith only [hk,le_mul_of_one_le_right hk.le b.s.q.hm]
  have ht := b.s.q.tp
  exact le_trans (le_of_eq (by ring)) (mul_le_mul
    (mul_le_mul_of_nonneg_left h₄ ht.le) h₃ (by positivity) (by positivity))

namespace Packet
def bill (g : ℝ → ℝ) (u : Packet f z C) := u.p.o.a*u.p.o.usage g
end Packet

theorem usage_balance (h : UsageLaw f.n g l ξ ζ) :
    Packet.bill g (b.proposal y) + Packet.bill l (b.proposal y) ≤
      Packet.bill l b.previous + (ξ+ζ*T f.n)*unitFactor C c₁ b.s.q.M*b.basic w := by
  let p := b.b.nextPrep y.l
  obtain ⟨x⟩ := b.across p rfl
  have hr := recent_metadata b.p.phase b.p.pos b.p.plateau x.next x.birth
  have hu := p.r.usage_step p.phase p.pos p.plateau p.late b.recent h b.p.o b.b.law.price hr
  have ha : p.o.a ≤ b.s.d.a := by
    rw [b.b.schedule.amount]
    exact (aTwo_adjacent b.p.o.lp b.p.o.ht b.i).2
  have hn := add_nonneg (p.o.usage_nn h.spend) (p.o.usage_nn h.left)
  unfold Packet.bill
  rw [←mul_add]
  refine (mul_le_mul_of_nonneg_right ha hn).trans
    ((mul_le_mul_of_nonneg_left hu b.P.ha.le).trans ?_)
  rw [mul_add]
  have h₁ := mul_le_mul_of_nonneg_left (birth_bound y).1 h.base
  have h₂ := mul_le_mul_of_nonneg_left (birth_bound y).2 h.extra
  change b.s.d.a*b.p.o.usage l + b.s.d.a*
    (ξ*y.r.Mone + ζ*(48*y.r.bandK*T f.n*(b.s.q.p*b.s.q.B))) ≤
      b.p.o.a*b.p.o.usage l + _
  rw [b.b.law.rate]
  linarith only [h₁,h₂]

namespace Prefix
variable (t : Prefix a C₀ b)

include t in
theorem same_M : b.s.q.M = a.s.q.M := by
  induction t with
  | start => rfl
  | step _ _ _ _ _ ih => exact ih

theorem usage_telescope (h : UsageLaw f.n g l ξ ζ) :
    t.total (b.proposal y) (Packet.bill g) + Packet.bill l (b.proposal y) ≤
      Packet.bill g a.previous + Packet.bill l a.previous +
      (ξ+ζ*T f.n)*unitFactor C c₁ a.s.q.M*(t.basics+b.basic w) := by
  induction t with
  | start =>
    rw [total_eq,basics,sum_start,sum_start,zero_add,zero_add]
    linarith only [usage_balance y h]
  | @step b t w₀ y' q hp hb ih =>
    have hu := usage_balance y h
    rw [(t.step y' q hp hb).same_M] at hu
    rw [total_step]
    have he : (b.child y' q hp hb).previous = b.proposal y' := rfl
    rw [he] at hu
    rw [show (t.step y' q hp hb).basics = t.basics + b.basic w₀ from rfl]
    linarith only [ih y',hu]

theorem basics_open (hc : 1 ≤ C₀) :
    t.basics + b.basic w ≤ (105*productFactor C₀+1)*t.pending y := by
  have hm : 0 ≤ productFactor C₀ := by
    have := zero_le_one.trans hc
    unfold productFactor
    positivity
  have hp := (t.product_input hc).trans (mul_le_mul_of_nonneg_left (t.Z_le_pending y) hm)
  linarith only [t.basics_bound hc,t.basic_open y,hp]

def firstBill (a : LateNode f z Λ₀ C C' A H ε c₁) :=
  a.p.o.a*a.p.o.proposedMass

def lateFactor (C c₁ M C₀ : ℝ) :=
  unitFactor C c₁ M*(105*productFactor C₀+1)

theorem weighted_usage (h : UsageLaw f.n g l ξ ζ) (hc : 1 ≤ C₀) :
    t.total (b.proposal y) (Packet.bill g) ≤
      (ξ+ζ*T f.n)*(firstBill a + lateFactor C c₁ a.s.q.M C₀*t.pending y) := by
  have ht := a.p.o.tp
  have hu : 0 ≤ ξ+ζ*T f.n :=
    add_nonneg h.base (mul_nonneg h.extra ht.le)
  have h₁ : Packet.bill g a.previous + Packet.bill l a.previous ≤
      (ξ+ζ*T f.n)*firstBill a := by
    change a.p.o.a*a.p.o.usage g + a.p.o.a*a.p.o.usage l ≤ _
    rw [←mul_add,←OrderData.usage_sum,firstBill,←OrderData.usage_one,mul_left_comm (ξ+ζ*T f.n)]
    apply mul_le_mul_of_nonneg_left _ a.p.o.ap.le
    rw [OrderData.usage,OrderData.usage,mul_sum]
    apply sum_le_sum
    intro j hj
    rw [mul_one,mul_comm (ξ+ζ*T f.n)]
    apply mul_le_mul_of_nonneg_left _ (a.p.o.wp j hj).le
    rcases le_or_gt (a.p.o.f j) 1 with hj'|hj'
    · exact (h.low _ (a.p.o.f_pos hj) hj').trans (le_add_of_nonneg_right
        (mul_nonneg h.extra ht.le))
    exact (h.high _ hj').trans (le_add_of_nonneg_of_le h.base
      (le_mul_of_one_le_right h.extra a.s.q.tg))
  have h₂ := mul_le_mul_of_nonneg_left (t.basics_open y hc) (mul_nonneg hu a.unitFactor_nn)
  have h₃ : 0 ≤ Packet.bill l (b.proposal y) := mul_nonneg (b.proposal y).p.o.ap.le
    ((b.proposal y).p.o.usage_nn h.left)
  rw [lateFactor]
  linarith only [t.usage_telescope y h,h₁,h₂,h₃]

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Geometric summation of the two square-root estimates on the plateau -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {N n k : ℕ}

def rootDebit (u f : ℝ) := if u ≤ f ∧ f ≤ 1 then Real.sqrt (u/f) else 0
def rootCredit (u f : ℝ) := if f ≤ 1 then 4*max 0 (1-Real.sqrt (u/f)) else 0

theorem root_law {u : ℝ} (hu : 0 < u) (hl : 0 < L N) :
    UsageLaw N (rootDebit u) (rootCredit u) 4 0 := by
  refine ⟨?_,?_,?_,?_,?_,by norm_num,le_rfl⟩
  · intro f _
    unfold rootDebit
    split <;> positivity
  · intro f _
    unfold rootCredit
    split <;> positivity
  · intro f hf he
    rw [rootDebit,rootCredit,ite_eq_left he]
    split
    next h =>
      have hw : Real.sqrt (u/f) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow];exact (div_le_one hf).mpr h.1⟩
      rw [max_eq_right (sub_nonneg.mpr hw)]
      linarith only [Real.sqrt_nonneg (u/f)]
    have hm : max 0 (1-Real.sqrt (u/f)) ≤ 1 :=
      max_le zero_le_one (sub_le_self _ (Real.sqrt_nonneg _))
    linarith only [hm]
  · intro f hf
    simp [rootDebit,rootCredit,not_le.mpr hf]
  intro f hf h
  have hpos := (one_div_pos.mpr (pow_pos hl 80)).trans_le hf
  have he : f ≤ 1 := by linarith only [h,hpos]
  rw [rootDebit,rootCredit,rootCredit,ite_eq_left he,ite_eq_left h]
  split
  next ht =>
    have hw : Real.sqrt (u/f) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow];exact (div_le_one hpos).mpr ht.1⟩
    have hx : 4*Real.sqrt (u/(2*f)) ≤ 3*Real.sqrt (u/f) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
        show u/(2*f) = u/f/2 by ring]
      linarith only [div_pos hu hpos]
    rw [max_eq_right (sub_nonneg.mpr hw)]
    linarith only [hx,le_max_right (0:ℝ) (1-Real.sqrt (u/(2*f)))]
  rw [zero_add]
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hu.le hpos
      (by linarith only [hpos] : f ≤ 2*f))) _)) (by norm_num)

theorem log_root {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1+x) ≤ 2*Real.sqrt x := by
  have h : Real.sqrt (1+x) ≤ 1+Real.sqrt x := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [Real.sqrt_nonneg x,Real.sq_sqrt hx]
  have hu := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 1+x))
  rw [Real.log_sqrt (by positivity)] at hu
  linarith only [h,hu]

namespace OrderData
variable (o : OrderData N n k) {C : ℝ} {j : Fin k}

theorem root_row (h : o.Prepared C) (hj : j ∈ o.recent) (hf : o.f j ≤ 1)
    {u : ℝ} (hu : 0 < u) (hle : u ≤ o.f j) :
    Real.sqrt (o.d j*u) ≤ Real.sqrt C * o.f j * rootDebit u (o.f j) := by
  have hp := o.f_pos hj
  rw [rootDebit,ite_eq_left ⟨hle,hf⟩]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt h.pos.le,Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_right (h.row _ hj) hu.le).trans_eq (by field_simp)

theorem J0_root (h : o.Prepared C) (hj : j ∈ o.recent) (hf : o.f j ≤ 1) (hl : o.a ≤ o.f j) :
    o.a*Real.log (1+o.d j/o.a) ≤ 2*Real.sqrt C * o.f j * rootDebit o.a (o.f j) := by
  have hd := o.d_nn j
  have ha := o.ap
  have he : o.a*Real.sqrt (o.d j/o.a) = Real.sqrt (o.d j*o.a) := by
    rw [←Real.sqrt_sq ha.le,←Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]
    congr 1
    field_simp
  refine (mul_le_mul_of_nonneg_left (log_root (div_nonneg hd ha.le)) ha.le).trans ?_
  linarith only [he,o.root_row h hj hf ha hl]

theorem cost_log_row (hl : 1/L N ≤ o.a)
    (hd : o.d j ≤ L N^4) :
    o.a*Real.log (1+o.d j/o.a) ≤ 6*T N*o.a := by
  have hp := o.lp
  have hs := o.d_nn j
  have h₁ : 2 ≤ L N := by
    have hu := (le_self_pow₀ o.tg (by decide : (3:ℕ) ≠ 0)).trans o.log_cube
    linarith only [hu,o.ht]
  have h₂ : 1+o.d j/o.a ≤ L N^6 := by
    have hw := div_le_div₀ (by positivity) hd (one_div_pos.mpr hp) hl
    rw [one_div,div_inv_eq_mul] at hw
    linarith only [hw,one_le_pow₀ (n:=5) o.hl,
      mul_le_mul_of_nonneg_right h₁ (pow_nonneg hp.le 5)]
  have hw := Real.log_le_log (by have := o.ap; positivity : 0 < 1+o.d j/o.a) h₂
  rw [Real.log_pow] at hw
  push_cast at hw
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hw o.ap.le

end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # §15. Contracting feature rows and columns and inserting new rows -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Manuscript.MatrixDrop
open scoped Classical

variable {ι : Type*} {n : ℕ}

def listLog (I : Finset ι) (D : ι → Fin n → ℝ) (S : Finset (Fin n)) :=
  columnLogDet (fun j : ↥I => D j.val) S

theorem listLog_gram (I : Finset ι) (D : ι → Fin n → ℝ) (S : Finset (Fin n)) :
    listLog I D S = J (featureGram I (fun j i => if i ∈ S then D j i else 0)) := by
  unfold listLog columnLogDet Manuscript.MatrixDrop.J
  congr 3
  ext i k
  rw [featureGram,←I.sum_attach]
  simp [survivingMatrix,Matrix.mul_apply,Matrix.sum_apply,vecMulVec_apply]

theorem listLog_univ (I : Finset ι) (D : ι → Fin n → ℝ) :
    listLog I D univ = J (featureGram I D) := by simp [listLog_gram]

theorem listLog_nn (I : Finset ι) (D : ι → Fin n → ℝ) (S : Finset (Fin n)) :
    0 ≤ listLog I D S := by rw [listLog_gram]; exact J_nn (featureGram_psd _ _)

theorem listLog_empty (I : Finset ι) (D : ι → Fin n → ℝ) :
    listLog I D ∅ = 0 := by
  rw [listLog,columnLogDet_row]
  simp

theorem vec_contract {x y : Fin n → ℝ} {t : ℝ} (ht : t^2 ≤ 1)
    (hy : ∀ i, y i = t*x i) :
    (vecMulVec x x-vecMulVec y y).PosSemidef := by
  have he : vecMulVec x x-vecMulVec y y = (1-t^2) • vecMulVec x x := by
    ext i j
    simp only [Matrix.sub_apply,vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,hy]
    ring
  rw [he]
  exact (psd_self x).smul (sub_nonneg.mpr ht)

theorem featureGram_contract {I I' : Finset ι} {D D' : ι → Fin n → ℝ}
    (h : ∀ j ∈ I', j ∈ I ∧ ∃ t : ℝ, t^2 ≤ 1 ∧ ∀ i, D' j i = t*D j i) :
    (featureGram I D-featureGram I' D').PosSemidef := by
  have hI : I' ⊆ I := fun j hj => (h j hj).1
  rw [featureGram,featureGram,←sum_sdiff hI,add_sub_assoc,←sum_sub_distrib]
  refine (featureGram_psd (I \ I') D).add (posSemidef_sum _ ?_)
  intro j hj
  obtain ⟨t,ht,hy⟩ := (h j hj).2
  exact vec_contract ht hy

theorem listLog_contract [DecidableEq ι] (I I' : Finset ι) (D D' : ι → Fin n → ℝ)
    (S K : Finset (Fin n)) (Fresh : Finset ι)
    (h : ∀ j ∈ I' \ Fresh, j ∈ I ∧ ∃ t : ℝ, t^2 ≤ 1 ∧
      ∀ i, D' j i = t*(if i ∈ S ∩ K then D j i else 0)) :
    listLog I' D' univ ≤ listLog I D S + ∑ j ∈ I' ∩ Fresh, Real.log (1+normSq (D' j)) := by
  have hm : listLog I D (S ∩ K) ≤ listLog I D S := columnLogDet_mono _ inter_subset_left
  refine le_trans ?_ (add_le_add hm le_rfl)
  rw [listLog_univ,listLog_gram]
  have eg : featureGram I' D' = featureGram (I' \ Fresh) D' + featureGram (I' ∩ Fresh) D' := by
    have he : I' \ (I' ∩ Fresh) = I' \ Fresh := by ext j; simp
    rw [featureGram,featureGram,featureGram,←he,sum_sdiff inter_subset_left]
  rw [eg]
  exact (featureGram_insert (featureGram_psd _ _) _ _).trans
    (add_le_add (contract (featureGram_psd _ _) (featureGram_contract h)) le_rfl)

end Slicing.Paper
end
end

@[expose] public section

/-! # §15. A continuing row after one price doubling -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical

theorem atPrice_contract {n : ℕ} {x x' : Fin n → ℝ} {K : Finset (Fin n)}
    {r s t : ℝ} (hr : 0 < r) (hrs : r ≤ s) (ht : t^2 ≤ 1)
    (hx : ∀ i, x' i = t*(if i ∈ K then x i else 0)) :
    ∃ u : ℝ, u^2 ≤ 1 ∧ ∀ i, atPrice x' s i =
      u*(if i ∈ K then atPrice x r i else 0) := by
  have hs := hr.trans_le hrs
  refine ⟨t*Real.sqrt r/Real.sqrt s,?_,?_⟩
  · rw [div_pow,mul_pow,Real.sq_sqrt hs.le,Real.sq_sqrt hr.le,div_le_one hs]
    exact (mul_le_of_le_one_left hr.le ht).trans hrs
  intro i
  rw [atPrice,hx]
  split
  · rw [atPrice]
    field_simp
  simp

namespace Correction.Dyadic.LateNode
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ : ℝ}
  {b : LateNode f z Λ₀ C C' A H ε c₁} {w : Move b.s.data} (y : b.b.Bundle w)

theorem continuity {j : Fin f.k} (hj : j ∈ (b.proposal y).p.o.recent)
    (hn : j ∉ y.r.reassign) :
    j ∈ b.p.o.recent ∧ b.p.o.f j = 2*(b.proposal y).p.o.f j ∧
    2*(b.proposal y).p.o.f j ≤ 1 ∧ ∃ t : ℝ, t^2 ≤ 1 ∧
    ∀ i, (b.proposal y).p.o.c j i =
      t*(if i ∈ b.V.K ∩ y.r.F₁ then b.p.o.c j i else 0) := by
  let p := b.b.nextPrep y.l
  obtain ⟨x⟩ := b.across p rfl
  obtain ⟨i,hi,hj',ho,hw,hf⟩ := p.r.kept_ratio p.phase p.pos p.plateau p.late hj hn
  obtain ⟨hr,hw'⟩ := recent_metadata b.p.phase b.p.pos b.p.plateau x.next x.birth i hi ho j hj'
  refine ⟨hr,?_,hf,?_⟩
  · change b.p.o.w j/b.p.o.p = 2*(p.o.w j/(2*b.s.q.p))
    rw [b.b.law.price,show b.p.o.w j = p.o.w j from hw'.trans hw.symm]
    ring
  have hh : j ∈ b.s.q.ordinary := mem_biUnion.mpr ⟨i,hi,hj'⟩
  have ht : b.s.rows.target j ≤ y.r.target j := by
    rw [y.r.retain_target hi (y.r.mem_retained.mpr ⟨hj',(mem_sdiff.mp (mem_filter.mp hj).1).2,hn⟩)]
    split
    · exact le_rfl
    exact le_max_left _ _
  have hp := (y.r.rows.ordinary_target hh).1
  have hv := b.b.law.agree j hr hh
  have ht' := hp.trans_le ht
  refine ⟨b.s.rows.target j/y.r.target j,
    pow_le_one₀ (by positivity) ((div_le_one ht').mpr ht),?_⟩
  intro l
  change (if l ∈ y.r.F₁ then b.s.rows.v j l/y.r.target j else 0) = _
  rw [show (if l ∈ b.V.K ∩ y.r.F₁ then b.p.o.c j l else 0) =
    (if l ∈ y.r.F₁ then b.p.o.restrict b.V.K j l else 0) by
      by_cases h : l ∈ y.r.F₁ <;> simp [OrderData.restrict,h],hv]
  split
  · change _ = _*(b.s.rows.v j l/b.s.rows.target j)
    field_simp
  simp

theorem phase_continues (h : b.p.plateau = false) :
    (b.proposal y).p.plateau = false :=
  Preparation.scheduled_prior b.b.schedule (b.s.late_iff.mp b.b.law.late) y.l.phase b.plateau
    (b.b.plateau.symm.trans h)

theorem same_fend (h : b.p.plateau = (b.proposal y).p.plateau) :
    b.p.o.fend = (b.proposal y).p.o.fend := by
  change (if b.p.plateau then 1/L f.n else 1/(b.p.o.M*L f.n*T f.n)) =
    (if (b.proposal y).p.plateau then 1/L f.n else 1/(b.s.q.M*L f.n*T f.n))
  rw [b.b.hM,h]

theorem same_scales (h : b.p.plateau = (b.proposal y).p.plateau) :
    b.p.o.scales = (b.proposal y).p.o.scales := by
  ext i; rw [OrderData.mem_scales,OrderData.mem_scales,same_fend y h]

end Correction.Dyadic.LateNode
end Slicing.Paper
end
end

@[expose] public section

/-! # (81). Shifting the indices of all surviving copies. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Manuscript.MatrixDrop
open scoped Classical
variable {N n k : ℕ}

namespace OrderData
variable {o u : OrderData N n k} {r t : ℕ} {j : Fin k} {e e' : Bool}


def shift (c : StageCopy k) : StageCopy k := (c.1+1,c.2)
def back (c : StageCopy k) : StageCopy k := (c.1-1,c.2)
@[simp] theorem back_shift (c : StageCopy k) : back (shift c) = c := by simp [back,shift]

def feat (o : OrderData N n k) (c : StageCopy k) := atPrice (o.c c.2.2) (o.copyPrice c)
def stageLog (o : OrderData N n k) (e : Bool) (r : ℕ) (S : Finset (Fin n)) :=
  listLog (o.stageRows e r) o.feat S

theorem shifted (o : OrderData N n k) (e : Bool) (r : ℕ) (S : Finset (Fin n)) :
    listLog ((o.stageRows e r).image shift) (o.feat ∘ back) S = o.stageLog e r S := by
  rw [stageLog,listLog_gram,listLog_gram,featureGram,featureGram,sum_image]
  · simp
  intro x _ y _ h
  simpa using congrArg back h

def stay (o u : OrderData N n k) (e e' : Bool) (j : Fin k) :=
  e = true ∧ e' = true ∧ o.f j < 1 ∧ u.upperRange j ∧ piH (o.f j) = piH (u.f j)

structure Adjacent (o u : OrderData N n k) (S K : Finset (Fin n))
    (fresh : Finset (Fin k)) : Prop where
  scale : o.lastScale = u.lastScale ∨ fresh = univ
  price : u.p = 2*o.p
  rate : u.a ≤ o.a
  next : ∀ j ∈ u.recent, j ∉ fresh →
    j ∈ o.recent ∧ o.f j = 2*u.f j ∧ 2*u.f j ≤ 1 ∧
    ∃ t : ℝ, t^2 ≤ 1 ∧ ∀ i, u.c j i = t*(if i ∈ S ∩ K then o.c j i else 0)

variable {S K : Finset (Fin n)} {fresh : Finset (Fin k)}
  (h : o.Adjacent u S K fresh)

def isNew (o u : OrderData N n k) (e e' : Bool) (fresh : Finset (Fin k)) (c : StageCopy k) :=
  c.1 ≤ 1 ∨ c.2.2 ∈ fresh ∨ (c.2.1 = true ∧ ¬o.stay u e e' c.2.2)

theorem stay_prev (hs : o.stay u e e' j) (hj : j ∈ o.recent)
    (hf : o.f j = 2*u.f j) (hw : o.w j = u.w j)
    (ht : t ∈ o.intermediate) (hu : u.extraAt e' j (t+1)) :
    o.extraAt e j t ∧ o.upperPrice j t = u.upperPrice j (t+1) := by
  have hpos := u.f_pos (u.mem_extraRows.mp hu.2.1).2.1
  have ho : o.upperRange j := hs.2.2.2.1.trans (by linarith only [hf,hpos])
  have he : o.Rf j = u.Rf j := by
    rw [Rf,Rf,piR,piR,ite_eq_left (show T N^50/L N ≤ o.f j from ho),ite_eq_left (show T N^50/L N ≤ u.f j from hs.2.2.2.1),hs.2.2.2.2]
  have hd : o.qAt j t = u.qAt j (t+1) := by rw [qAt,qAt,he,hf,F_succ];ring
  constructor
  · rw [o.extraAt_upper ho]
    refine ⟨ht,o.mem_extraRows.mpr ⟨hs.1,hj,?_,hs.2.2.1⟩,?_,hd.symm ▸ hu.2.2.2.1⟩
    · exact (u.mem_extraRows.mp hu.2.1).2.2.1.trans (by linarith only [hf,hpos])
    have hq := hu.2.2.1
    rw [F_succ] at hq
    linarith only [hf,hq]
  rw [upperPrice,upperPrice,he,hd,hw]

include h in
theorem shift_old (hr : r+1 ∈ u.intermediate)
    {c : StageCopy k} (hc : c ∈ u.stageRows e' (r+1)) (hn : ¬o.isNew u e e' fresh c) :
    c ∈ (o.stageRows e r).image shift ∧ ∃ t : ℝ, t^2 ≤ 1 ∧ ∀ i, u.feat c i =
      t*(if i ∈ S ∩ K then (o.feat ∘ back) c i else 0) := by
  rcases c with ⟨_ | t,b,j⟩
  · exact (hn (Or.inl (Nat.zero_le _))).elim
  obtain ⟨ht,hj,htr,hb⟩ := u.mem_stageRows.mp hc
  change ¬(t+1 ≤ 1 ∨ j ∈ fresh ∨ b = true ∧ ¬o.stay u e e' j) at hn
  push Not at hn
  obtain ⟨ho,hf,_,s,hs,hc⟩ := h.next j hj hn.2.1
  have hw : o.w j = u.w j := by
    rw [f,f,h.price] at hf
    have := o.pp
    field_simp at hf
    linarith only [hf]
  have he := h.scale.resolve_right fun hh => hn.2.1 (hh.symm ▸ mem_univ j)
  have hi : t ∈ o.intermediate := by
    have := (mem_Icc.mp hr).2
    rw [intermediate,mem_Icc,he];omega
  have ha : (if b then o.extraAt e j t else o.centralAt j t) ∧
      o.copyPrice (t,b,j) ≤ u.copyPrice (t+1,b,j) := by
    cases b
    · have ha : u.centralAt j (t+1) := hb
      have hn' : t+1 ≠ u.terminalStage := by
        have := (mem_Icc.mp hr).2
        unfold terminalStage;omega
      have hf' := (ha.resolve_right fun g => hn' g.1).2
      rw [F_succ] at hf'
      refine ⟨Or.inl ⟨hi,by linarith only [hf,hf']⟩,?_⟩
      change o.p/L N^10 ≤ u.p/L N^10
      rw [h.price]
      exact div_le_div_of_nonneg_right (by linarith only [o.pp]) (pow_nonneg o.lp.le _)
    have hstay := hn.2.2 rfl
    obtain ⟨hx,hy⟩ := stay_prev hstay ho hf hw hi hb
    have hu : o.upperRange j := hstay.2.2.2.1.trans (by linarith only [hf,u.f_pos hj])
    exact ⟨hx,by simp [copyPrice,hu,hstay.2.2.2.1,hy]⟩
  have hm : (t,b,j) ∈ o.stageRows e r :=
    o.mem_stageRows.mpr ⟨o.mem_stages.mpr (Or.inl hi),ho,by omega,ha.1⟩
  exact ⟨mem_image.mpr ⟨_,hm,rfl⟩,atPrice_contract (o.copyPrice_pos hm) ha.2 hs hc⟩

end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # (81). Sum the weights of a new copy over later stages. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Manuscript.MatrixDrop
open scoped Classical
variable {N n k : ℕ}

namespace OrderData
variable {o u : OrderData N n k} {r t : ℕ} {j : Fin k} {e e' : Bool}

variable (o u : OrderData N n k) (e e' : Bool) (fresh : Finset (Fin k))

def inserted (b : Bool) (j : Fin k) (t : ℕ) :=
  (t,b,j) ∈ u.stageRows e' t ∧ o.isNew u e e' fresh (t,b,j)

def inLog (b : Bool) (j : Fin k) (t : ℕ) :=
  if o.inserted u e e' fresh b j t then Real.log (1+normSq (u.feat (t,b,j))) else 0

def incoming (b : Bool) (j : Fin k) :=
  ∑ t ∈ u.intermediate, F t * o.inLog u e e' fresh b j t

def arrivals (r : ℕ) := ∑ c ∈ (u.stageRows e' r).filter (o.isNew u e e' fresh),
  Real.log (1+normSq (u.feat c))

theorem inLog_nn (b : Bool) (j : Fin k) (t : ℕ) : 0 ≤ o.inLog u e e' fresh b j t := by
  unfold inLog
  split
  · exact Real.log_nonneg (le_add_of_nonneg_right (normSq_nn _))
  exact le_rfl

theorem arrivals_eq (hr : r ∈ u.intermediate) :
    o.arrivals u e e' fresh r = ∑ b, ∑ j ∈ u.recent,
      ∑ t ∈ u.intermediate with t ≤ r, o.inLog u e e' fresh b j t := by
  have hs : ((u.stageRows e' r).filter (o.isNew u e e' fresh)) =
      ((u.intermediate.filter (· ≤ r)) ×ˢ (univ : Finset Bool) ×ˢ u.recent).filter
        (fun c => o.inserted u e e' fresh c.2.1 c.2.2 c.1) := by
    ext ⟨t,b,j⟩
    simp only [mem_filter,mem_product,mem_univ,true_and,inserted,mem_stageRows,le_refl,
      intermediate,stages,mem_Icc,terminalStage]
    have := (mem_Icc.mp hr).2
    grind
  rw [arrivals,hs,sum_filter,sum_product,sum_comm]
  simp only [sum_product,inLog]

theorem arrivals_le :
    (∑ r ∈ u.intermediate, F r*o.arrivals u e e' fresh r) ≤
      2 * ∑ j ∈ u.recent, (o.incoming u e e' fresh false j + o.incoming u e e' fresh true j) := by
  have he : ∀ r ∈ u.intermediate, F r*o.arrivals u e e' fresh r =
      ∑ b, ∑ j ∈ u.recent, ∑ t ∈ u.intermediate,
        (if t ≤ r then F r else 0)*o.inLog u e e' fresh b j t := by
    intro r hr
    rw [o.arrivals_eq u e e' fresh hr]
    simp only [mul_sum,sum_filter,ite_mul,zero_mul,mul_ite,mul_zero]
  rw [sum_congr rfl he,sum_comm,sum_add_distrib]
  rw [add_comm,←Fintype.sum_bool (fun b => ∑ j ∈ u.recent, o.incoming u e e' fresh b j),mul_sum]
  apply sum_le_sum
  intro b _
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [sum_comm,incoming,mul_sum]
  apply sum_le_sum
  intro t _
  rw [←sum_mul,←sum_filter,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (F_suffix _ _) (o.inLog_nn u e e' fresh _ _ _)

variable {o u fresh} {S K : Finset (Fin n)} (h : o.Adjacent u S K fresh)

include h in
theorem shift_log (hr : r+1 ∈ u.intermediate) :
    u.stageLog e' (r+1) univ ≤ o.stageLog e r S + o.arrivals u e e' fresh (r+1) := by
  let M := (u.stageRows e' (r+1)).filter (o.isNew u e e' fresh)
  have hs : u.stageRows e' (r+1) ∩ M = M := inter_eq_right.mpr (filter_subset _ _)
  rw [←o.shifted]
  have hm := listLog_contract ((o.stageRows e r).image shift) (u.stageRows e' (r+1))
    (o.feat ∘ back) u.feat S K M (fun c hc =>
      shift_old h hr (mem_sdiff.mp hc).1 (fun hh =>
        (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hh⟩)))
  rw [hs] at hm
  exact hm
end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # (81). The age, clipped length and two scales of the upper range. -/
noncomputable section
namespace Slicing.Paper
open Finset Real
open scoped Classical
variable {N n k : ℕ}

def ageX (f : ℝ) := 1+Real.logb 2 (1/f)
def ageClip (N : ℕ) (f d : ℝ) := min (Real.sqrt (L N*d/f)) (T N^6)
def ageMain (N : ℕ) (h : ℝ) := (T N)^(3/4:ℝ)*h^(1/4:ℝ)
def ageUnit (N : ℕ) := 1/(20*(T N)^(3/4:ℝ))
def agePay (N : ℕ) (f d : ℝ) :=
  min (T N * ageX f) (ageMain N (piH f) + piH f*ageClip N f d)

theorem ageX_ge {f : ℝ} (hf : 0 < f) (h : f ≤ 1) : 1 ≤ ageX f :=
  le_add_of_nonneg_right
    (div_nonneg (log_nonneg ((one_le_div hf).mpr h)) (log_pos (by norm_num : (1:ℝ) < 2)).le)

theorem ageX_step {f : ℝ} (hf : 0 < f) : ageX f = ageX (2*f) + 1 := by
  rw [ageX,ageX,logb,logb,one_div,one_div,log_inv,log_inv,
    log_mul (by norm_num) hf.ne']
  have := log_pos (by norm_num : (1:ℝ)<2)
  field_simp
  ring

theorem ageX_bound {f : ℝ} (ht : 100 ≤ T N) (hl : 0 < L N)
    (hu : T N^50/L N ≤ f) :
    ageX f ≤ 3*T N := by
  have h₁ : 1 ≤ T N := by linarith
  have hh := (div_le_div_of_nonneg_right (one_le_pow₀ (n:=50) h₁) hl.le).trans hu
  have hp := (one_div_pos.mpr hl).trans_le hh
  have he := log_le_log (one_div_pos.mpr hp) ((one_div_le hl hp).mp hh)
  have hm : (1:ℝ)/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  rw [ageX,logb,←le_sub_iff_add_le',div_le_iff₀ (log_pos (by norm_num))]
  change _ ≤ T N at he
  linarith only [he,ht,mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 3*T N-1)]

end Slicing.Paper
end
end

@[expose] public section

/-! # (81). The geometric sum of upper-range insertion prices -/
noncomputable section
namespace Slicing.Paper.OrderData
open Finset Real Slicing.Manuscript.MatrixDrop Slicing.Manuscript.Assign
open scoped Classical
variable {N n k : ℕ} {o u : OrderData N n k} {e e' : Bool}
  {fresh : Finset (Fin k)} {j : Fin k} {t : ℕ}

def stageZ (u : OrderData N n k) (j : Fin k) := L N*u.d j/u.f j
def stageY (u : OrderData N n k) (j : Fin k) :=
  log (1+T N/u.Rf j*u.stageZ j)

theorem stageZ_nn (hj : j ∈ u.recent) : 0 ≤ u.stageZ j :=
  div_nonneg (mul_nonneg u.lp.le (u.d_nn j)) (u.f_pos hj).le

theorem stageY_nn (hj : j ∈ u.recent) (hr : 0 < u.Rf j) : 0 ≤ u.stageY j :=
  log_nonneg (le_add_of_nonneg_right (mul_nonneg (div_pos u.tp hr).le (stageZ_nn hj)))

private theorem upper_at (h : o.inserted u e e' fresh true j t) : u.extraAt e' j t :=
  (u.mem_stageRows.mp h.1).2.2.2

private theorem upper_inserted (hu : u.upperRange j) (h : o.inserted u e e' fresh true j t) :
    o.inLog u e e' fresh true j t ≤ u.stageY j + √(u.qAt j t) := by
  obtain ⟨-,he,-,-⟩ := (u.extraAt_upper hu).mp (upper_at h)
  have hw := u.wp j (u.mem_extraRows.mp he).2.1
  have hr := zero_lt_one.trans_le (u.Rf_ge he)
  have ht := u.tp
  have hp := u.pp
  have hl := u.lp
  have hn : normSq (u.feat (t,true,j)) =
      T N/u.Rf j*u.stageZ j*exp (√(u.qAt j t)) := by
    change normSq (atPrice (u.c j) (if u.upperRange j then u.upperPrice j t else u.lowerPrice j)) = _
    rw [ite_eq_left hu,normSq_price _ (u.upperPrice_pos he t),upperPrice,stageZ,d,f,exp_neg]
    field_simp
  have hm : 1+normSq (u.feat (t,true,j)) ≤
      (1+T N/u.Rf j*u.stageZ j)*exp (√(u.qAt j t)) := by
    rw [hn,add_mul,one_mul]
    exact add_le_add (one_le_exp (sqrt_nonneg _)) le_rfl
  rw [inLog,ite_eq_left h]
  refine (log_le_log (add_pos_of_pos_of_nonneg one_pos (normSq_nn _)) hm).trans_eq ?_
  have := stageZ_nn (u.mem_extraRows.mp he).2.1
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp]
  rfl

private theorem sqrt_geom (S : Finset ℕ) {A b : ℝ} (ha : 0 ≤ A)
    (hc : ∀ t ∈ S, F t ≤ b) :
    (∑ t ∈ S, √(A*F t)) ≤ 4*√(A*b) := by
  have hs : ∀ i l : ℕ, 2*F i ≤ F l → 4/3 * √(A*F i) ≤ √(A*F l) := by
    intro i l h
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (mul_nonneg ha (F_pos i).le)]
    linarith only [mul_le_mul_of_nonneg_left h ha,mul_nonneg ha (F_pos i).le]
  have hsep : Separated S (fun t => √(A*F t)) (4/3) := fun i hi l hl h =>
    Or.imp (hs i l) (hs l i) (F_separated S i hi l hl h)
  refine (geometric_sum hsep (by norm_num) (sqrt_nonneg (A*b)) (fun _ _ => sqrt_nonneg _)
    (fun i hi => sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hc i hi) ha))).trans_eq ?_
  ring

theorem upper_cap (hj : j ∈ u.recent) (hu : u.upperRange j) (hr : 0 < u.Rf j)
    {b : ℝ} (hb : 0 ≤ b) (hc : ∀ t, o.inserted u e e' fresh true j t → F t ≤ b) :
    o.incoming u e e' fresh true j ≤ 2*b*u.stageY j + 4*√(u.Rf j*u.f j*b) := by
  let S := u.intermediate.filter (o.inserted u e e' fresh true j)
  have hc' : ∀ t ∈ S, F t ≤ b := fun t h => hc t (mem_filter.mp h).2
  have hf := u.f_pos hj
  have he : o.incoming u e e' fresh true j = ∑ t ∈ S, F t * o.inLog u e e' fresh true j t := by
    symm
    apply sum_subset (filter_subset _ _)
    intro t ht hn
    rw [inLog,ite_eq_right (fun h => hn (mem_filter.mpr ⟨ht,h⟩)),mul_zero]
  rw [he]
  calc
    _ ≤ ∑ t ∈ S, (F t*u.stageY j + √(u.Rf j*u.f j*F t)) := by
      apply sum_le_sum
      intro t h
      have ht := F_pos t
      refine (mul_le_mul_of_nonneg_left (upper_inserted hu (mem_filter.mp h).2) ht.le).trans_eq ?_
      rw [mul_add,qAt]
      congr 1
      rw [←sqrt_sq ht.le,←sqrt_mul (sq_nonneg _),sqrt_sq ht.le]
      congr 1
      field_simp
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (F_sum S hb hc') (stageY_nn hj hr))
        (sqrt_geom S (mul_pos hr hf).le hc')

theorem upper_full (o : OrderData N n k) (e e' : Bool) (fresh : Finset (Fin k))
    (hj : j ∈ u.recent) (hu : u.upperRange j) (hr : 0 < u.Rf j) :
    o.incoming u e e' fresh true j ≤ u.f j * (2*u.Rf j*u.stageY j + 4*u.Rf j) := by
  have hn := (mul_pos hr (u.f_pos hj)).le
  refine (upper_cap hj hu hr hn (fun t h => (one_le_div (F_pos t)).mp
    (upper_at h).2.2.2.1)).trans_eq ?_
  rw [←sq,sqrt_sq hn]
  ring

theorem upper_first (hs : j ∉ fresh ∧ o.stay u e e' j)
    (h : o.incoming u e e' fresh true j ≠ 0) :
    1 ≤ 2*u.Rf j*u.f j := by
  by_contra! hh
  apply h
  apply sum_eq_zero
  intro t ht
  have hn : ¬ o.inserted u e e' fresh true j t := by
    intro hi
    have hi' : t ≤ 1 ∨ j ∈ fresh ∨ true = true ∧ ¬o.stay u e e' j := hi.2
    have he : t = 1 := le_antisymm (hi'.resolve_right
      (not_or.mpr ⟨hs.1,fun h' => h'.2 hs.2⟩)) (mem_Icc.mp ht).1
    have hq := (one_le_div (F_pos t)).mp (upper_at hi).2.2.2.1
    rw [he,F,pow_one] at hq
    linarith only [hh,hq]
  rw [inLog,ite_eq_right hn,mul_zero]

end Slicing.Paper.OrderData
end
end

@[expose] public section

/-! # (81). Bounds for the age of an upper-range insertion -/
noncomputable section
namespace Slicing.Paper.OrderData
open Finset Real
open scoped Classical
variable {N n k : ℕ} {u : OrderData N n k} {j : Fin k}

private theorem split_log {t z : ℝ} (ht : 0 < t) (hz : 0 ≤ z) :
    log (1+t*z) ≤ 6*√t + 2*√z/t := by
  have h : 1+t*z ≤ (1+t)^3*(1+z/t^2) := by
    rw [mul_add,mul_one]
    refine add_le_add (one_le_pow₀ (le_add_of_nonneg_right ht.le)) ?_
    calc
      _ = t^3*(z/t^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ht.le (le_add_of_nonneg_left one_pos.le) _) (by positivity)
  refine (log_le_log (by positivity) h).trans ?_
  rw [log_mul (by positivity) (by positivity),log_pow]
  have hc := log_root (show 0 ≤ z/t^2 by positivity)
  rw [sqrt_div hz,sqrt_sq ht.le] at hc
  push_cast
  rw [←mul_div_assoc] at hc
  linarith only [hc,log_root ht.le]

theorem age_quart {x : ℝ} (hx : 0 < x) :
    (x^(1/4:ℝ))^4 = x ∧ (x^(1/4:ℝ))^3 = x^(3/4:ℝ) := by
  rw [←rpow_mul_natCast hx.le,←rpow_mul_natCast hx.le]
  norm_num

private theorem main_eq {h R : ℝ} (ht : 0 < T N) (hh : 0 < h) (hr : 0 < R)
    (he : R^2 = T N*h) : ageMain N h = √(T N*R) := by
  have heq : (ageMain N h)^4 = (√(T N*R))^4 := by
    rw [ageMain,←(age_quart ht).2,mul_pow,←pow_mul,show 3*4=4*3 by rfl,pow_mul,
      (age_quart ht).1,(age_quart hh).1,show (4:ℕ)=2*2 by rfl,pow_mul,
      sq_sqrt (by positivity),mul_pow,he]
    ring
  have hm : 0 ≤ ageMain N h := by unfold ageMain; positivity
  exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (sqrt_nonneg _) heq.le)
    (le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hm heq.ge)

theorem upper_radius (hj : j ∈ u.recent) (hu : u.upperRange j) (hf : u.f j < 1) :
    1 ≤ u.Rf j ∧ u.Rf j ≤ 2*T N ∧ u.Rf j^2 = T N*piH (u.f j) := by
  have hp := zero_lt_one.trans_le (piH_ge (u.f j))
  have ht := u.tp
  have hh : piH (u.f j) ≤ 3*T N :=
    (piH_spec (u.f_pos hj) hf).1.trans (ageX_bound u.ht u.lp hu)
  rw [Rf,piR,ite_eq_left (show T N^50/L N ≤ u.f j from hu)]
  refine ⟨le_sqrt_of_sq_le (by rw [one_pow]; exact one_le_mul_of_one_le_of_one_le u.tg (piH_ge _)),
    sqrt_le_iff.mpr ⟨by positivity,?_⟩,sq_sqrt (by positivity)⟩
  linarith only [sq_nonneg (T N),mul_le_mul_of_nonneg_left hh ht.le]

theorem upper_small_log (hj : j ∈ u.recent) (hr : 1 ≤ u.Rf j)
    (hz : u.stageZ j ≤ T N^12) : u.stageY j ≤ 56*(T N)^(1/4:ℝ) := by
  have ht := u.tp
  have hs : 1+T N/u.Rf j*u.stageZ j ≤ T N^14 := by
    have h := mul_le_mul (div_le_self ht.le hr) hz (stageZ_nn hj) ht.le
    linarith only [h,one_le_pow₀ (n:=13) u.tg,
      mul_le_mul_of_nonneg_right u.ht (pow_nonneg ht.le 13)]
  have hh := zero_lt_one.trans_le hr
  have hn := stageZ_nn hj
  refine (log_le_log (by positivity) hs).trans ?_
  rw [log_pow,←(age_quart ht).1,log_pow,(age_quart ht).1]
  push_cast
  linarith only [log_le_sub_one_of_pos (rpow_pos_of_pos ht (1/4:ℝ))]

private theorem below_x (hj : j ∈ u.recent) (hu : u.upperRange j) (hf : u.f j < 1)
    (hz : u.stageZ j ≤ T N^12) :
    2*u.Rf j*u.stageY j + 4*u.Rf j ≤ 116*(T N*ageX (u.f j)) := by
  obtain ⟨hr,-,he⟩ := upper_radius hj hu hf
  have hx := ageX_ge (u.f_pos hj) hf.le
  have hx' := (piH_spec (u.f_pos hj) hf).1
  have ht := u.tp
  have hr' := zero_lt_one.trans_le hr
  have hs : u.Rf j * (T N)^(1/4:ℝ) ≤ T N*ageX (u.f j) := by
    have : 0 < ageX (u.f j) := zero_lt_one.trans_le hx
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,he,mul_pow]
    have hq : ((T N)^(1/4:ℝ))^2 ≤ T N := by
      rw [← rpow_mul_natCast ht.le]
      exact (rpow_le_rpow_of_exponent_le u.tg (by norm_num : (1:ℝ)/4*(↑(2:ℕ):ℝ) ≤ 1)).trans_eq
        (rpow_one _)
    calc
      _ ≤ T N*ageX (u.f j)^2 * T N := mul_le_mul
        (mul_le_mul_of_nonneg_left (hx'.trans (le_self_pow₀ hx (by decide : 2 ≠ 0))) ht.le)
        hq (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hq := le_mul_of_one_le_right hr'.le
    (one_le_rpow u.tg (by norm_num : (0:ℝ) ≤ 1/4))
  linarith only [hs,hq,mul_le_mul_of_nonneg_left (upper_small_log hj hr hz) hr'.le]

private theorem below_main (hj : j ∈ u.recent) (hu : u.upperRange j) (hf : u.f j < 1)
    (hz : u.stageZ j ≤ T N^12) :
    2*u.Rf j*u.stageY j + 4*u.Rf j ≤
      20*(ageMain N (piH (u.f j)) + piH (u.f j)*ageClip N (u.f j) (u.d j)) := by
  obtain ⟨hr,hb,he⟩ := upper_radius hj hu hf
  have ht := u.tp
  have hp := zero_lt_one.trans_le (piH_ge (u.f j))
  have hr' := zero_lt_one.trans_le hr
  have hclip : ageClip N (u.f j) (u.d j) = √(u.stageZ j) :=
    min_eq_left (sqrt_le_iff.mpr ⟨by positivity,hz.trans_eq (by ring)⟩)
  rw [main_eq ht hp hr' he,hclip]
  have h₁ : u.Rf j ≤ 2*√(T N*u.Rf j) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hb hr'.le,mul_pos ht hr']
  have h₂ : u.Rf j*√(T N/u.Rf j) = √(T N*u.Rf j) := by
    rw [←sqrt_sq hr'.le,←sqrt_mul (sq_nonneg _),sqrt_sq hr'.le]
    congr 1
    field_simp
  have h₃ : u.Rf j*(2*√(u.stageZ j)/(T N/u.Rf j)) = 2*piH (u.f j)*√(u.stageZ j) := by
    field_simp
    rw [he]
    ring
  have h₄ := mul_le_mul_of_nonneg_left (split_log (div_pos ht hr') (stageZ_nn hj)) hr'.le
  rw [mul_add,h₃,show u.Rf j*(6*√(T N/u.Rf j))=6*(u.Rf j*√(T N/u.Rf j)) by ring,h₂] at h₄
  unfold stageY
  linarith only [h₁,h₄,mul_nonneg hp.le (sqrt_nonneg (u.stageZ j))]

theorem upper_age (hj : j ∈ u.recent) (hu : u.upperRange j) (hf : u.f j < 1)
    (hz : u.stageZ j ≤ T N^12) :
    2*u.Rf j*u.stageY j + 4*u.Rf j ≤ 116*agePay N (u.f j) (u.d j) := by
  rw [agePay,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 116)]
  refine le_min (below_x hj hu hf hz) ((below_main hj hu hf hz).trans ?_)
  have := zero_lt_one.trans_le (piH_ge (u.f j))
  have := u.tp
  unfold ageMain ageClip
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Slicing.Paper.OrderData
end
end

@[expose] public section

/-! # (81). Charging long upper rows directly to the clipped length -/
noncomputable section
namespace Slicing.Paper.OrderData
open Finset Real
open scoped Classical
variable {N n k : ℕ} {u : OrderData N n k} {j : Fin k}

private theorem upper_floor_f (hu : u.upperRange j) : 1/L N ≤ u.f j :=
  (div_le_div_of_nonneg_right (one_le_pow₀ (n:=50) u.tg) u.lp.le).trans hu

private theorem upper_big_log (hj : j ∈ u.recent) (hd : u.d j ≤ L N^4)
    (hu : u.upperRange j) (hr : 1 ≤ u.Rf j) : u.stageY j ≤ 8*T N := by
  have hp := u.f_pos hj
  have ht := u.tp
  have hl := u.lp
  have ha := (le_self_pow₀ u.tg (by decide : (3:ℕ) ≠ 0)).trans u.log_cube
  have hb : 2 ≤ L N := by linarith only [ha,u.ht]
  have h : u.stageZ j ≤ L N^6 := by
    rw [stageZ,div_le_iff₀ hp]
    calc
      _ ≤ L N*L N^4 := mul_le_mul_of_nonneg_left hd hl.le
      _ = L N^6*(1/L N) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (upper_floor_f hu) (by positivity)
  have h₁ : 1+T N/u.Rf j*u.stageZ j ≤ L N^8 := by
    have h₂ := mul_le_mul ((div_le_self ht.le hr).trans ha) h (stageZ_nn hj) hl.le
    linarith only [h₂,one_le_pow₀ (n:=7) u.hl,mul_le_mul_of_nonneg_right hb (pow_nonneg hl.le 7)]
  have := stageZ_nn hj
  have := zero_lt_one.trans_le hr
  refine (log_le_log (by positivity) h₁).trans_eq ?_
  rw [log_pow]
  norm_num [T]

private theorem upper_big_q (hj : j ∈ u.recent) (hu : u.upperRange j) (hf : u.f j < 1)
    (hl : T N^300 ≤ L N) (hz : T N^12 ≤ u.stageZ j) :
    T N^3*u.f j/L N ≤ u.q j := by
  have hp := u.f_pos hj
  have ht := u.tp
  have hL := u.lp
  have hd : T N^6*u.f j ≤ L N*u.d j :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ u.tg (show (6:ℕ) ≤ 12 by decide)) hp.le).trans
      ((le_div_iff₀ hp).mp hz)
  refine le_trans ?_ (u.ω_le_q (mem_filter.mpr ⟨hj,upper_floor_f hu⟩))
  unfold ω
  refine le_min ?_ (le_min ?_ ?_)
  · rw [div_le_iff₀' hL]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ u.tg (by decide : 3 ≤ 6)) hp.le).trans hd
  · apply le_sqrt_of_sq_le
    rw [div_pow,mul_pow,←pow_mul,div_le_div_iff₀ (by positivity) hL,show 3*2=6 by rfl]
    have h₂ : u.f j^2 ≤ u.f j := by nlinarith only [hp,hf]
    have h₃ := (mul_le_mul_of_nonneg_left h₂ (pow_nonneg ht.le 6)).trans hd
    linarith only [mul_le_mul_of_nonneg_right h₃ hL.le]
  · rw [div_le_one hL]
    exact (mul_le_of_le_one_right (pow_nonneg ht.le 3) hf.le).trans
      ((pow_le_pow_right₀ u.tg (by decide : 3 ≤ 300)).trans hl)

theorem upper_big (o : OrderData N n k) (e e' : Bool) (fresh : Finset (Fin k))
    (hj : j ∈ u.recent) (hd : u.d j ≤ L N^4) (hu : u.upperRange j)
    (ha : u.a ≤ T N/L N) (hl : T N^300 ≤ L N) (hf : u.f j < 1) (hz : T N^12 ≤ u.stageZ j) :
    u.a*o.incoming u e e' fresh true j ≤ 40*u.q j := by
  obtain ⟨hr,hb,-⟩ := upper_radius hj hu hf
  have he := zero_lt_one.trans_le hr
  have ht := u.tp
  have hp := u.f_pos hj
  have hL := u.lp
  have hs : 2*u.Rf j*u.stageY j + 4*u.Rf j ≤ 40*T N^2 := by
    have hm := mul_le_mul hb (upper_big_log hj hd hu hr) (stageY_nn hj he) (by positivity)
    linarith only [hm,hb,le_self_pow₀ u.tg (by decide : 2 ≠ 0)]
  calc
    _ ≤ u.a * (u.f j*(40*T N^2)) := mul_le_mul_of_nonneg_left
      ((upper_full o e e' fresh hj hu he).trans (mul_le_mul_of_nonneg_left hs hp.le)) u.ap.le
    _ ≤ (T N/L N) * (u.f j*(40*T N^2)) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = 40 * (T N^3*u.f j/L N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (upper_big_q hj hu hf hl hz) (by norm_num)

end Slicing.Paper.OrderData
end
end

@[expose] public section

/-! # (81). Replenishing the first upper stage while the age band is unchanged -/
noncomputable section
namespace Slicing.Paper.OrderData
open Finset Real
open scoped Classical
variable {N n k : ℕ} {o u : OrderData N n k} {j : Fin k}

private theorem height_bound (ht : 1 ≤ T N) {f : ℝ} (hp : 0 < f) (hf : f < 1)
    (hb : 1/f ≤ 4*T N) : piH f ≤ 9*((T N)^(1/4:ℝ))^2 := by
  have ht' := zero_lt_one.trans_le ht
  have h₁ := log_le_log (one_div_pos.mpr hp)
    (hb.trans (le_add_of_nonneg_left zero_le_one))
  have h₂ : √(4*T N) = 2*((T N)^(1/4:ℝ))^2 := by
    refine (sqrt_sq (show 0 ≤ 2*((T N)^(1/4:ℝ))^2 by positivity)).symm ▸ ?_
    congr 1
    rw [mul_pow,←pow_mul,show 2*2=4 by rfl,(age_quart ht').1]
    ring
  have hs := log_root (show 0 ≤ 4*T N by positivity)
  rw [h₂] at hs
  have hq := one_le_pow₀ (n:=2) (one_le_rpow ht (by norm_num : (0:ℝ) ≤ 1/4))
  have hm : (1:ℝ)/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  refine (piH_spec hp hf).1.trans ?_
  rw [logb,←le_sub_iff_add_le',div_le_iff₀ (log_pos (by norm_num))]
  linarith only [h₁,hs,hq,mul_le_mul_of_nonneg_left hm
    (by linarith only [hq] : 0 ≤ 9*((T N)^(1/4:ℝ))^2-1)]

private theorem upper_first_unit (hj : j ∈ u.recent) (hu : u.upperRange j) (hf : u.f j < 1)
    (hs : 1 ≤ 2*u.Rf j*u.f j) : ageUnit N ≤ u.f j := by
  obtain ⟨hr,hb,he⟩ := upper_radius hj hu hf
  have hp := u.f_pos hj
  have ht := u.tp
  have hb' : 1/u.f j ≤ 4*T N := by
    rw [div_le_iff₀ hp]
    linarith only [hs,mul_le_mul_of_nonneg_right hb hp.le]
  have hr' : u.Rf j ≤ 3*(T N)^(3/4:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [he,←(age_quart ht).2]
    refine (mul_le_mul_of_nonneg_left (height_bound u.tg hp hf hb') ht.le).trans_eq ?_
    linarith only [congrArg (fun r => r*((T N)^(1/4:ℝ))^2) (age_quart ht).1]
  rw [ageUnit,div_le_iff₀' (by positivity)]
  linarith only [hs,mul_le_mul_of_nonneg_right hr' hp.le]

private theorem first_debit {f : ℝ} (ht : 1 ≤ T N) (hp : 0 < f) (hf : f ≤ 1)
    (hl : ageUnit N ≤ f) :
    (T N)^(1/4:ℝ) ≤ 20*f*(T N*rootDebit (ageUnit N) f) ∧
    √(2*T N*f) ≤ 10*f*(T N*rootDebit (ageUnit N) f) := by
  have ht' := zero_lt_one.trans_le ht
  have hu : 0 < ageUnit N := by unfold ageUnit; positivity
  have h : 20*T N * ageUnit N = (T N)^(1/4:ℝ) := by
    rw [ageUnit,←(age_quart ht').2]
    field_simp
    exact (age_quart ht').1.symm
  rw [rootDebit,ite_eq_left ⟨hl,hf⟩]
  constructor
  · have h₁ : ageUnit N ≤ f * √(ageUnit N/f) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (by positivity)]
      refine (show ageUnit N^2 ≤ f*ageUnit N by
        rw [sq]; exact mul_le_mul_of_nonneg_right hl hu.le).trans_eq ?_
      field_simp
    linarith only [h,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 20*T N by positivity)]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity)]
    have h₁ := (one_le_rpow ht (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq h.symm
    calc
      _ ≤ 100*T N^2*ageUnit N*f := by
        linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ T N*f by positivity),
          mul_pos ht' hp]
      _ = _ := by field_simp; norm_num

theorem upper_no_change {e e' : Bool} {fresh : Finset (Fin k)}
    (hj : j ∈ u.recent) (hu : u.upperRange j) (hf : u.f j < 1)
    (hz : u.stageZ j ≤ T N^12) (hs : j ∉ fresh ∧ o.stay u e e' j) :
    o.incoming u e e' fresh true j ≤ 2280*u.f j*(T N*rootDebit (ageUnit N) (u.f j)) := by
  have ht := u.tp
  have hp := u.f_pos hj
  by_cases hn : o.incoming u e e' fresh true j = 0
  · rw [hn,rootDebit]
    split <;> positivity
  have hl := upper_first_unit hj hu hf (upper_first hs hn)
  obtain ⟨h₁,h₂⟩ := first_debit u.tg hp hf.le hl
  obtain ⟨hr,hb,-⟩ := upper_radius hj hu hf
  have hcap := upper_cap (o:=o) (e:=e) (e':=e') (fresh:=fresh)
    hj hu (zero_lt_one.trans_le hr) zero_le_one (fun t _ => F_le_one t)
  rw [mul_one,mul_one] at hcap
  have h₃ := (sqrt_le_sqrt (mul_le_mul_of_nonneg_right hb hp.le)).trans h₂
  linarith only [hcap,h₃,h₁,upper_small_log hj hr hz]

end Slicing.Paper.OrderData
end
end

@[expose] public section

/-! # (81). The upper-range insertion estimate for a single row -/
noncomputable section
namespace Slicing.Paper.OrderData
open Finset Real
open scoped Classical
variable {N n k : ℕ}

theorem upper_incoming (o u : OrderData N n k) (e e' : Bool) (fresh : Finset (Fin k))
    {j : Fin k} (hj : j ∈ u.recent) (hd : u.d j ≤ L N^4) (hu : u.upperRange j)
    (ha : u.a ≤ T N/L N) (hl : T N^300 ≤ L N) (hf : u.f j < 1) :
    u.a * o.incoming u e e' fresh true j ≤
      10000 * (u.q j + u.a * u.f j * (T N * rootDebit (ageUnit N) (u.f j) +
        if j ∉ fresh ∧ o.stay u e e' j then 0 else agePay N (u.f j) (u.d j))) := by
  have hp := u.f_pos hj
  have ht := u.tp
  have hq := u.q_pos hj
  have hap := u.ap
  have hn : 0 ≤ u.a*u.f j*(T N*rootDebit (ageUnit N) (u.f j)) := by
    unfold rootDebit
    split <;> positivity
  have hm : 0 ≤ u.a*u.f j*agePay N (u.f j) (u.d j) := by
    have := zero_lt_one.trans_le (ageX_ge hp hf.le)
    have := zero_lt_one.trans_le (piH_ge (u.f j))
    unfold agePay ageMain ageClip
    positivity
  rcases le_total (T N^12) (u.stageZ j) with hz|hz
  · have hb := upper_big o e e' fresh hj hd hu ha hl hf hz
    split <;> linarith only [hb,hq,hn,hm]
  split
  next hs =>
    have h := mul_le_mul_of_nonneg_left (upper_no_change hj hu hf hz hs) hap.le
    linarith only [h,hn,hq]
  have hr := zero_lt_one.trans_le (upper_radius hj hu hf).1
  have h := mul_le_mul_of_nonneg_left ((upper_full o e e' fresh hj hu hr).trans
    (mul_le_mul_of_nonneg_left (upper_age hj hu hf hz) hp.le)) hap.le
  linarith only [h,hm,hn,hq]

end Slicing.Paper.OrderData
end
end
