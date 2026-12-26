module

public import Slicing.PaperClosingMass

@[expose] public section

/-! # §13. The marked rows and ordinary mass at every early proposal -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper
open Finset Signing
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {P : Height.Params s.data} {b : RowWidths N} {ε G C Λ : ℝ}
  {o : OrderData N n k} {next : NextRates P}

namespace EarlyStep
variable (a : EarlyStep P b ε G) (w : Move s.data)

include a in
theorem early_amount : 1/T N ≤ s.d.a := by
  have h := a.phase
  split at h
  · obtain ⟨j,hj,_⟩ := h
    rw [hj]
    exact le_max_right _ _
  obtain ⟨j,hj,he,_⟩ := h
  have hl : ⌈150*T N⌉₊ ≤ ⌈350*T N⌉₊ := Nat.ceil_mono (by linarith only [s.q.ht])
  rw [he]
  exact aTwo_through (zero_lt_one.trans_le s.q.hl) s.q.ht
    ((Nat.le_of_lt hj).trans (Nat.add_le_add_left hl _))

include a in
theorem early_V : w.V = s.q.B + w.E := by
  rw [Move.V,Move.Pstar,ite_eq_right (show ¬ s.data.finalRange = true by
    change ¬ s.finalRange = true
    simp [a.start.before_final]),zero_div,add_zero]
  rfl

theorem marks_rate :
    a.markedBound w.E w.V ≤ s.d.ed + 6*G*(s.d.a*w.V) := by
  have ht := s.q.tp
  have hg : 0 ≤ G := by linarith only [a.large]
  have hm : T N^4 ≤ s.q.mStar := by
    rw [Groups.mStar,ite_eq_left a.plateau]
    exact le_mul_of_one_le_left (by positivity) s.q.hm
  have hb := s.q.bn
  have he := w.energy_nn
  have hv : s.q.B ≤ w.V := by rw [a.early_V w]; exact le_add_of_nonneg_right he
  have hn := hb.trans hv
  have hm' := (le_self_pow₀ s.q.tg (by decide : (4:ℕ) ≠ 0)).trans hm
  have h₁ : w.V/T N ≤ s.d.a*w.V := by
    rw [div_eq_mul_one_div,mul_comm]
    exact mul_le_mul_of_nonneg_right a.early_amount hn
  rw [markedBound]
  apply add_le_add le_rfl
  split
  · have h₂ := (div_le_div_of_nonneg_left hb ht (le_self_pow₀ s.q.tg (by decide : (4:ℕ) ≠ 0))).trans
      ((div_le_div_of_nonneg_right hv ht.le).trans h₁)
    have h₃ : T N*w.V/s.q.mStar ≤ s.d.a*w.V := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < T N^2)
        ((pow_le_pow_right₀ s.q.tg (by decide : (2:ℕ) ≤ 4)).trans hm)).trans ?_
      exact (show T N*w.V/T N^2 = w.V/T N by field_simp).trans_le h₁
    linarith only [mul_le_mul_of_nonneg_left h₂ hg,mul_le_mul_of_nonneg_left h₃ hg]
  next h =>
    have h₂ := (div_le_div_of_nonneg_left hn ht hm').trans h₁
    have hl := a.lambda
    rw [ite_eq_right h] at hl
    have h₃ : T N^4 ≤ s.d.Λ^2 := by
      have htL := (le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube
      rw [show (4:ℕ) = 2*2 by decide,pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ ht.le htL 2).trans
        ((pow_le_pow_right₀ s.q.hl (by decide : (2:ℕ) ≤ 200)).trans hl)) 2
    have h₄ : (b.Wu .earlyTwo)^2 ≤ 1 := by
      have hb' := EarlyTotals.small_width b (by linarith only [a.large,a.big]) s.q.hl a.tune.ce'
      have hh : b.δ₁ ≤ 1/T N := hb'.trans
        (one_div_le_one_div_of_le ht (le_self_pow₀ s.q.tg (by decide)))
      change (b.cw*b.δ₁)^2 ≤ 1
      have hc := b.hw
      have hd : 0 ≤ b.δ₁ := by
        have := b.he
        have := price_pos (zero_lt_one.trans_le s.q.hl) (by linarith only [s.q.ht]) b.hd
        unfold RowWidths.δ₁; positivity
      exact pow_le_one₀ (by positivity) ((mul_le_mul a.tune.cw hh hd ht.le).trans_eq (by field_simp))
    have h₅ : w.E + T N^3*s.q.B ≤ T N^3*w.V := by
      rw [a.early_V w,mul_add,add_comm]
      exact add_le_add le_rfl (le_mul_of_one_le_left he (one_le_pow₀ s.q.tg))
    have h₆ : (b.Wu .earlyTwo)^2*(w.E+T N^3*s.q.B)/s.d.Λ^2 ≤ s.d.a*w.V := by
      apply le_trans _ h₁
      refine ((div_le_div_of_nonneg_right ((mul_le_of_le_one_left (by positivity) h₄).trans h₅)
        (sq_nonneg _)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h₃)).trans_eq ?_
      field_simp
    linarith only [mul_le_mul_of_nonneg_left h₂ hg,mul_le_mul_of_nonneg_left h₆ hg]

theorem mass_rate (h : (a.proposal w).Counts) :
    (a.proposal w).charged ≤ 550*max (2*a.C) (256*a.C/s.c₁^2)*s.q.M*
      (T N)^2*(s.q.p*(s.d.a*w.V)) := by
  let r := a.proposal w
  have ht := s.q.tp
  have hp := s.q.pp
  have he := w.energy_nn
  have hb := s.q.bn
  have hv : 0 ≤ w.V := by rw [a.early_V w]; positivity
  have hE : s.q.B + r.E ≤ w.V := by
    rw [a.early_V w]
    unfold Proposal.E
    rw [show r.Dstar = w.Dstar from (a.levels w).move,← s.hp]
    exact le_rfl
  have hk := r.bandK_pos
  have hm := zero_lt_one.trans_le s.q.hm
  have hK : r.bandK = max (2*a.C) (256*a.C/s.c₁^2) := by
    unfold Proposal.bandK
    rw [show r.C = a.C from (a.levels w).upper,
      show r.c₁ = s.c₁ from (a.levels w).lower]
  rw [← hK]
  have h₁ : r.charged ≤ 550*r.bandK*s.q.M*T N*(s.q.p*w.V) := by
    cases ho : r.phaseOne
    · apply (r.eq10_two h ho hE).trans
      gcongr; norm_num
    apply (r.eq10_one h ho hE).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le s.q.tg (by norm_num)) (by positivity)) (by positivity)
  refine h₁.trans ?_
  have h₂ := (div_le_iff₀' ht).mp a.early_amount
  exact (le_mul_of_one_le_right (by positivity) h₂).trans_eq (by ring)

end EarlyStep
end Slicing.Paper
end
end

@[expose] public section

/-! # §13. Both prescribed cuts in units of λ². The extra frame at a restart
is used once, at the last step of its run. -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper
open Finset Signing
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {P : Height.Params s.data} {b : RowWidths N} {ε G C Λ : ℝ}
  {o : OrderData N n k} {next : NextRates P}

namespace EarlyStep
variable (a : EarlyStep P b ε G) (w : Move s.data)

def Timed : Prop :=
  (a.one = true ∧ P.drad ≤ T N^(1/4:ℝ)) ∨ Paper.price N b.D*T N^3 ≤ s.d.Λ

def endWeight (a : EarlyStep P b ε G) : ℝ := if a.last then 1 else 0

theorem end_range : 0 ≤ a.endWeight ∧ a.endWeight ≤ 1 := by
  unfold endWeight
  split <;> norm_num

theorem energy_ratio (htime : a.Timed) :
    Paper.price N b.D^2 ≤ 100*s.d.a*(P.drad*s.d.Λ)^2 := by
  have ht := s.q.tp
  have ha : 0 < s.d.a := P.ha
  have hd := P.hd
  have hpos := price_pos (zero_lt_one.trans_le s.q.hl) (by linarith only [s.q.ht]) b.hd
  have hb : 1 ≤ s.d.a*T N := (div_le_iff₀ ht).mp a.early_amount
  rcases htime with ⟨h,_⟩|h
  · have hm := a.phase
    have hh := a.lambda
    rw [ite_eq_left h] at hm hh
    obtain ⟨j,he,hr⟩ := hm
    have hi : 1/(100*P.drad) ≤ s.d.a := by rw [he,hr]; exact le_max_left _ _
    have hu : 1 ≤ 100*s.d.a*P.drad^2 := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_self_pow₀ hd (by decide))
        (by positivity : 0 ≤ 100*s.d.a))
      linarith only [(div_le_iff₀ (by linarith only [hd])).mp hi]
    rw [mul_pow,←mul_assoc]
    exact (pow_le_pow_left₀ hpos.le hh 2).trans (le_mul_of_one_le_left (sq_nonneg _) hu)
  have hi : Paper.price N b.D*T N ≤ P.drad*s.d.Λ :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ s.q.tg (by decide)) hpos.le).trans
      (h.trans (le_mul_of_one_le_left P.hΛ.le hd))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 2)
    (by positivity : 0 ≤ 100*s.d.a))
  have hh := hb.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ s.q.tg
    (by decide : (2:ℕ) ≠ 0)) ha.le)
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (Paper.price N b.D)),
    sq_nonneg (Paper.price N b.D)]

theorem level_ratio (htime : a.Timed) :
    (if a.one then 17/EarlyInput.d₀ P + a.endWeight else 6*T N) * Paper.price N b.D^2 *
      P.cR ≤ (1700*s.d.a+a.endWeight)*s.d.Γ := by
  have ht := s.q.tp
  have ha : 0 < s.d.a := P.ha
  have hR := P.hR
  have he := a.end_range.1
  have hpos := price_pos (zero_lt_one.trans_le s.q.hl) (by linarith only [s.q.ht]) b.hd
  have hb : 1 ≤ s.d.a*T N := (div_le_iff₀ ht).mp a.early_amount
  have hg := a.gamma
  rcases htime with ⟨h,hd⟩|h
  · have hm := a.phase
    have hh := a.lambda
    rw [ite_eq_left h] at hm hh hg
    obtain ⟨j,he',hr⟩ := hm
    have hi : 1/(100*P.drad) ≤ s.d.a := by rw [he',hr]; exact le_max_left _ _
    have hu : 17/EarlyInput.d₀ P ≤ 1700*s.d.a := by
      rw [EarlyInput.d₀,min_eq_left hd]
      linarith only [hi,show 17/P.drad = 1700*(1/(100*P.drad)) by ring]
    rw [ite_eq_left h,hg,mul_comm P.cR,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (add_le_add hu le_rfl)
      (pow_le_pow_left₀ hpos.le hh 2) (sq_nonneg _) (by positivity)) hR.le
  have hh : (if a.one then 17/EarlyInput.d₀ P + a.endWeight else 6*T N) ≤ 18*T N := by
    split
    · linarith only [div_le_self (by norm_num : (0:ℝ) ≤ 17) (EarlyInput.d₀_ge P),
        a.end_range.2,s.q.tg]
    linarith only [ht]
  have hg' : P.cR*s.d.Λ^2/T N^2 ≤ s.d.Γ := by
    rw [hg]
    split
    · exact div_le_self (by positivity) (one_le_pow₀ s.q.tg)
    exact le_rfl
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) hR.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ 1700*s.d.a+a.endWeight))
  refine le_trans ?_ (mul_le_mul (le_add_of_nonneg_right he) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hR.le)
    (sq_nonneg _)) (by positivity) (by positivity))
  have hu := hb.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ s.q.tg
    (by decide : (3:ℕ) ≠ 0)) ha.le)
  rw [← mul_div_assoc,le_div_iff₀' (sq_pos_of_pos ht)]
  linarith only [mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ P.cR*Paper.price N b.D^2*T N^3),
    show 0 ≤ P.cR*Paper.price N b.D^2*T N^3 by positivity]

end EarlyStep
end Slicing.Paper
end
end

@[expose] public section

/-! # §1. Rates within each run of phase one, up to the last output -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper
open Finset Signing
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {P : Height.Params s.data} {b : RowWidths N} {ε G C Λ : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}

structure Signing.PhaseOneAt (P : Height.Params s.data) (Λ : ℝ) (i : ℕ) : Prop where
  init : 0 < Λ
  small : P.cR ≤ 1
  threshold : 1/T N ≤ P.cR
  amount : s.d.a = phaseOneA N i
  price : s.d.p = phaseOnePrice Λ i
  radius : P.drad = phaseOneD N i
  base : s.d.Λ = Λ
  gamma : s.d.Γ = P.cR*Λ^2
  early : s.finalRange = false

namespace Signing.PhaseOneAt
variable (q : PhaseOneAt P Λ i)
include q

theorem shrink : phaseOneRadius N Λ (i+1) ≤ 52/100*s.d.r := by
  have hp := s.d.p_pos
  have hl := q.init
  have hr : s.d.r = P.drad*s.d.Λ/(9*s.d.p) := P.hr
  rw [hr,q.base,q.radius,phaseOneRadius,phaseOnePrice_succ,← q.price,phaseOneD_next s.q.tg]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (min_le_left _ _) hl.le) (by positivity))
  exact le_of_eq (by ring)

def rates : NextRates P where
  a := phaseOneA N (i+1)
  Λ := Λ
  Γ := P.cR*Λ^2
  r := phaseOneRadius N Λ (i+1)
  alpha := by linarith only [P.hα',q.small]
  rate := by
    rw [q.amount]
    linarith only [(phaseOneA_bounds s.q.hl s.q.ht i).2.2]
  lower := by rw [s.hL,q.amount]; exact (phaseOneA_bounds s.q.hl s.q.ht i).1
  radius := q.shrink
  cap := by
    change _ ≤ if s.finalRange then (1-s.d.a*s.d.T)^2*s.d.Γ else s.d.Γ
    rw [q.early,ite_eq_right (by decide),q.gamma]
  nonneg := by
    have h := zero_lt_one.trans_le (phaseOneD_bounds s.q.tg (i+1)).1
    have hp := s.d.p_pos
    have hl := q.init
    rw [phaseOneRadius,phaseOnePrice_succ,← q.price]
    positivity
  positive := q.init.le
  baseline := mul_le_of_le_one_left (sq_nonneg _) q.small
  floor := by
    have h := (one_div_le_one_div_of_le s.q.tp ((Real.log_le_self
      (zero_le_one.trans s.q.hl)).trans (le_self_pow₀ s.q.hl (by decide : (12:ℕ) ≠ 0)))).trans q.threshold
    rw [s.hL,div_eq_mul_one_div,mul_comm]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  rbound := by
    have hp := s.d.p_pos
    have hl := q.init
    have ht := s.q.tp
    rw [s.hT,phaseOneRadius,phaseOnePrice_succ,← q.price]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (phaseOneD_bounds s.q.tg (i+1)).2 hl.le) (by positivity))
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hp])

end Signing.PhaseOneAt

def EarlyInput.order (_h : EarlyInput s) (P : Height.Params s.data) : OrderData N n k :=
  ⟨∅,0,0,s.d.p,s.d.a,s.q.M,true,s.d.p_pos,P.ha,s.q.hm,s.q.ht,s.q.hl,by simp⟩

theorem EarlyStep.Result.product_eq (z : a.Result w o next C) :
    (2*s.q.p)*z.f.nextB o b.D C = (1+2*C*s.d.a)*(s.q.p*s.q.B) := by
  have hb := a.start.before
  have hg : 2 ≤ oldAge N := by exact_mod_cast s.q.old_lower
  have hl : s.late = false := by
    by_contra! h
    exact (s.late_iff.mp (by simpa using h)).not_gt hb
  have hi : s.iota = 0 := ite_eq_right (by unfold MaxInput.transition; omega)
  have hw : s.q.lateSteps < oldAge N := by unfold Groups.lateSteps; omega
  rw [Corrections.nextB,Corrections.increment,z.f.err_wait C hw,hi,
    (s.failures_early w o b.D C hl).1,(s.failures_early w o b.D C hl).2.1]
  ring

end Slicing.Paper
end
end

@[expose] public section

/-! # §13. A single estimate for the deletions made before each signing. -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper
open Finset Signing
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {P : Height.Params s.data} {b : RowWidths N} {ε G C Λ : ℝ}
  {o : OrderData N n k} {next : NextRates P}
namespace EarlyStep
variable (a : EarlyStep P b ε G) (w : Move s.data)

def loadV := s.q.p*(s.d.a*w.V)
def scale (s : MaxInput N n k ι) := s.q.p*s.q.B

include a in
theorem load_ge : s.d.a*scale s ≤ loadV w := by
  have ha : 0 < s.d.a := P.ha
  have hp := s.q.pp
  rw [loadV,a.early_V w,scale]
  linarith only [mul_nonneg (mul_nonneg hp.le ha.le) w.energy_nn]

include a in
theorem load_nn : 0 ≤ loadV w := by
  have ha : 0 < s.d.a := P.ha
  have hp := s.q.pp
  have hb := s.q.bn
  rw [loadV,a.early_V w]
  have := w.energy_nn
  positivity

theorem frame_charge (htime : a.Timed) :
    EarlyInput.cut P a.one a.last*Paper.price N b.D^2 ≤
      G*(1700*loadV w + a.endWeight*scale s) := by
  have hp := s.q.pp
  have hb := s.q.bn
  have hg : 0 < G := by linarith only [a.large]
  have hr := P.hR
  have he := a.end_range.1
  have ha : 0 < s.d.a := P.ha
  have hΓ : 0 < s.d.Γ := P.Γ_pos
  have hu : 167772160 ≤ G*P.cR := by linarith only [(div_le_iff₀ hr).mp a.cuts]
  have hh := mul_le_mul_of_nonneg_left (a.level_ratio htime)
    (by positivity : 0 ≤ 167772160*s.q.p*s.q.B)
  have hi := mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ s.q.p*s.q.B*(1700*s.d.a+a.endWeight)*s.d.Γ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (a.load_ge w) (by norm_num : (0:ℝ) ≤ 1700)) le_rfl) hg.le)
  rw [EarlyInput.cut,s.hp]
  unfold scale
  change 167772160*s.q.p*s.q.B/s.d.Γ *
    (if a.one then 17/EarlyInput.d₀ P+a.endWeight else 6*T N) * _ ≤ _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hΓ]
  apply le_of_mul_le_mul_right _ hr
  linarith only [hh,hi]

theorem direct_charge (htime : a.Timed) :
    (5184*s.d.p*w.E/(P.drad*s.d.Λ)^2+EarlyInput.cut P a.one a.last)*Paper.price N b.D^2 ≤
      (518400+1700*G)*loadV w + G*a.endWeight*scale s := by
  have hp := s.q.pp
  have he := w.energy_nn
  have ha : 0 < s.d.a := P.ha
  have hh : 5184*s.d.p*w.E/(P.drad*s.d.Λ)^2*Paper.price N b.D^2 ≤ 518400*loadV w := by
    have hl : 0 < s.d.Λ := P.hΛ
    have hd := P.drad_pos
    have hb := s.q.bn
    rw [s.hp,div_mul_eq_mul_div,div_le_iff₀ (by positivity),loadV,a.early_V w]
    linarith only [mul_le_mul_of_nonneg_left (a.energy_ratio htime) (mul_nonneg hp.le he),
      show 0 ≤ s.q.p*s.d.a*s.q.B*(P.drad*s.d.Λ)^2 by positivity]
  rw [add_mul]
  linarith only [hh,a.frame_charge w htime]

abbrev weight := markFactor b a.tune.l₀

def moveRate (G m : ℝ) := 518400+1700*G+12*m*G

theorem motion_charge (htime : a.Timed)
    (hfit : Real.sqrt b.J*b.cu ≤ b.cw*b.ce*T N)
    (hW : 1 ≤ b.W₀^2*a.tune.δ^2*L N^34) :
    a.coordinateBound w.E w.V*Paper.price N b.D^2 +
      a.weight*s.q.p*a.markedBound w.E w.V ≤
    2*a.weight*s.q.p*s.d.ed + moveRate G a.weight*loadV w + G*a.endWeight*scale s := by
  have hp := s.q.pp
  have hm : 0 ≤ a.weight := zero_le_one.trans a.factor_ge
  have hg : 0 < G := by linarith only [a.large]
  have ht := s.q.tp
  have hl := s.q.star_ge
  have hb := s.q.bn
  have hv : 0 ≤ w.V := by rw [a.early_V w]; exact add_nonneg hb w.energy_nn
  have hn : 0 ≤ a.markedBound w.E w.V := by
    have he := w.energy_nn
    have hstar := zero_lt_one.trans_le hl
    unfold markedBound; split <;> positivity
  have h₁ : a.markedBound w.E w.V*(a.perMark*Paper.price N b.D^2) ≤
      a.markedBound w.E w.V*(a.weight*s.q.p) := mul_le_mul_of_nonneg_left (a.perMark_price hfit hW) hn
  have h₂ := mul_le_mul_of_nonneg_left (a.marks_rate w) (mul_nonneg hm hp.le)
  have h₃ := a.direct_charge w htime
  unfold coordinateBound loadV moveRate
  unfold loadV at h₃
  linarith only [h₁,h₂,h₃]

end EarlyStep
end Slicing.Paper
end
end

@[expose] public section

/-! # §13. Keep the ordinary mass as well as the number of fixed coordinates. -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper
open Finset Signing
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {P : Height.Params s.data} {b : RowWidths N} {ε G C Λ : ℝ}
  {o : OrderData N n k} {next : NextRates P}
namespace EarlyStep
variable (a : EarlyStep P b ε G) (w : Move s.data)


def massCoeff (b : RowWidths N) := 1/((b.cw*b.ce)^2*T N^2)

def birthRate (C c M cw ce : ℝ) :=
  C*(550*max (2*C) (256*C/c^2)*M)/(cw*ce)^2

def rate (C c M cw ce G m : ℝ) := moveRate G m + birthRate C c M cw ce

def account (s : MaxInput N n k ι) (b : RowWidths N) (m x : ℝ) :=
  x*Paper.price N b.D^2 + s.q.ordinaryMass s.rows*massCoeff b + 2*m*s.q.p*s.d.ed

def due := a.coordinateBound w.E w.V*Paper.price N b.D^2 +
  a.C*(a.proposal w).charged*massCoeff b + a.weight*s.q.p*a.markedBound w.E w.V

structure Control (a : EarlyStep P b ε G) : Prop where
  time : a.Timed
  fit : Real.sqrt b.J*b.cu ≤ b.cw*b.ce*T N
  reserve : 1 ≤ b.W₀^2*a.tune.δ^2*L N^34
  counts : ∀ w : Move s.data, (a.proposal w).Counts

theorem massCoeff_nn (b : RowWidths N) : 0 ≤ massCoeff b := by
  unfold massCoeff; positivity

theorem price_sq (ht : 1 ≤ T N) (b : RowWidths N) :
    Paper.price N b.D^2 ≤ b.W₁^2*massCoeff b := by
  have hc := b.hw
  have he := b.he
  have ht' := zero_lt_one.trans_le ht
  rw [RowWidths.W₁,b.δ₁_eq ht',RowWidths.δu,massCoeff,mul_pow,mul_pow,mul_pow,Real.sq_sqrt ht'.le]
  convert le_mul_of_one_le_right (sq_nonneg (Paper.price N b.D)) ht using 1
  field_simp

theorem birth_charge (h : a.Control) :
    a.C*(a.proposal w).charged*massCoeff b ≤ birthRate a.C s.c₁ s.q.M b.cw b.ce*loadV w := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (a.mass_rate w (h.counts w)) a.rows.constants.2.le) (massCoeff_nn b)).trans_eq ?_
  have ht := s.q.tp
  have hc := b.hw
  have he := b.he
  unfold massCoeff birthRate loadV
  field_simp

theorem due_le (h : a.Control) :
    a.due w ≤ 2*a.weight*s.q.p*s.d.ed + rate a.C s.c₁ s.q.M b.cw b.ce G a.weight*loadV w +
      G*a.endWeight*scale s := by
  unfold due rate
  linarith only [a.motion_charge w h.time h.fit h.reserve,a.birth_charge w h]

theorem mark_nn : 0 ≤ a.markedBound w.E w.V :=
  (Nat.cast_nonneg _).trans (a.count w (a.start.order P))

theorem price_ordinary :
    ((a.ordinaryColumns w).card:ℝ)*Paper.price N b.D^2 ≤
    (((a.ordinaryColumns w).card:ℝ)*b.W₁^2)*massCoeff b := by
  rw [mul_assoc _ (b.W₁^2)]
  exact mul_le_mul_of_nonneg_left (price_sq s.q.tg b) (Nat.cast_nonneg _)

theorem deleted_charge (h : a.Control) (x : ℝ) :
    (x+a.deletedBound w)*Paper.price N b.D^2 ≤
      account s b a.weight x + rate a.C s.c₁ s.q.M b.cw b.ce G a.weight*loadV w +
      G*a.endWeight*scale s := by
  have hm := mul_nonneg (mul_nonneg (zero_le_one.trans a.factor_ge) s.q.pp.le) (a.mark_nn w)
  have hu := (a.price_ordinary w).trans (mul_le_mul_of_nonneg_right (a.ordinary_bound w) (massCoeff_nn b))
  have hd := a.due_le w h
  unfold due at hd
  unfold account deletedBound
  linarith only [hm,hu,hd]

end EarlyStep
end Slicing.Paper
end
end

@[expose] public section

/-! # §12. A single tangent functional after changing scales

For ordinary rows take the tangent at the regularized squared score
times the ratio retained from height one. The sum of the logarithms of
these ratios pays for the shifts of the tangent points. In particular
this functional is fixed before the new test is chosen. -/
noncomputable section
namespace Slicing.Paper.LogData
open Finset Matrix Slicing.Frame
variable {n k : ℕ} {d : LogData n k} {e : Fin k → ℝ} {K : ℝ}

private theorem shifted_tangent {g z v ε t : ℝ} (hv : 0 ≤ v) (he : 0 < ε) (ht : 1 ≤ t) :
    Real.log ((g+z)^2 + v + ε^2) ≤ Real.log (g^2+ε^2) + Real.log t +
      2*g/(g^2+ε^2)/t*z + z^2/(g^2+ε^2)/t + v/(g^2+ε^2)/t := by
  have ht' := zero_lt_one.trans_le ht
  have hb : 0 < g^2+ε^2 := by positivity
  have hx : 0 < (g+z)^2 + v + ε^2 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx (mul_pos hb ht'))
  rw [Real.log_div hx.ne' (mul_pos hb ht').ne',Real.log_mul hb.ne' ht'.ne'] at h
  have heq : ((g+z)^2 + v + ε^2) / ((g^2+ε^2)*t) =
      1/t + 2*g/(g^2+ε^2)/t*z + z^2/(g^2+ε^2)/t + v/(g^2+ε^2)/t := by
    field_simp
    ring
  linarith only [heq,h,(div_le_one ht').mpr ht]

def restartLinear (d : LogData n k) (e : Fin k → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j ∈ univ \ d.E, (2*d.ell j/(d.ell j^2+d.ε^2)/e j) • Outgoing.row (d.v j)

theorem restartLinear_apply (d : LogData n k) (e : Fin k → ℝ) (z : Fin n → ℝ) :
    d.restartLinear e z =
      ∑ j ∈ univ \ d.E, 2*d.ell j/(d.ell j^2+d.ε^2)/e j * (d.v j ⬝ᵥ z) := by
  simp only [restartLinear,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem restartLinear_off (d : LogData n k) (e : Fin k → ℝ) {i : Fin n}
    (hi : ∀ j, d.v j i = 0) :
    d.restartLinear e (Pi.single i 1) = 0 := by
  simp [restartLinear_apply,dotProduct,Pi.single_apply,hi]

def WeightedFrame (d : LogData n k) (e : Fin k → ℝ) (K : ℝ) : Prop :=
  ∀ z : Fin n → ℝ, (∑ j ∈ univ \ d.E, (d.v j ⬝ᵥ z)^2/(d.ell j^2+d.ε^2)/e j) ≤
    K * ∑ i, z i^2

theorem WeightedFrame.trace (hf : d.WeightedFrame e K) {S : Cov n} (hs : S.PosSemidef) :
    (∑ j ∈ univ \ d.E, quad S (d.v j)/(d.ell j^2+d.ε^2)/e j) ≤ K*S.trace := by
  obtain ⟨U,rfl⟩ := factor hs
  simp only [gram_quad,sum_div,gram_trace]
  rw [sum_comm,sum_comm (f := fun i h => (U i h)^2),mul_sum]
  exact sum_le_sum fun h _ => hf (fun i => U i h)

theorem WeightedFrame.ordinary (hf : d.WeightedFrame e K) (he : ∀ j, 1 ≤ e j)
    (D : Fin n → ℝ) {S : Cov n} (hs : S.PosSemidef) :
    d.Fx D S ≤ d.allowance.ordinaryAtZero + d.allowance.exceptionalSum D S +
      d.restartLinear e D + (∑ j, Real.log (e j)) + K*((∑ i, D i^2) + S.trace) := by
  have hl := sum_le_sum_of_subset_of_nonneg (f := fun j => Real.log (e j))
    (sdiff_subset (s := univ) (t := d.E)) (fun j _ _ => Real.log_nonneg (he j))
  have h := sum_le_sum (s := univ \ d.E) fun j _ =>
    shifted_tangent (g := d.ell j) (z := d.v j ⬝ᵥ D) (quad_nn hs (d.v j)) d.eps_pos (he j)
  simp only [sum_add_distrib] at h
  rw [Fx,← sum_sdiff (subset_univ d.E),restartLinear_apply]
  change _ + d.allowance.exceptionalSum D S ≤
    (∑ j ∈ univ \ d.E, Real.log (d.ell j^2+d.ε^2)) + _ + _ + _ + _
  linarith only [h,hl,hf D,hf.trace hs]

theorem WeightedFrame.restart (hf : d.WeightedFrame e K) (he : ∀ j, 1 ≤ e j)
    (hT : d.T = Real.log d.L) (ht : 1 ≤ d.T)
    (hΓ : d.Γ ≤ d.Λ^2) (hr : d.r ≤ d.T*d.Λ/d.p) (hΛ : 0 ≤ d.Λ)
    (hL : 100 ≤ d.L) (hp : 200*K ≤ d.p) (ha : 1/100 ≤ d.a) :
    ({d with A := d.restartLinear e} : LogData n k).beta ≤
      (∑ j, Real.log (e j)) + 15*d.T*d.E.card := by
  have h₁ : 200 ≤ d.L^8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 8)
  have h₂ := div_le_div_of_nonneg_left d.p_pos.le (by norm_num : (0:ℝ) < 200) h₁
  have h₃ : K + d.p/d.L^8 ≤ d.a*d.p := by
    linarith only [hp,h₂,mul_le_mul_of_nonneg_right ha d.p_pos.le]
  have h₄ : K + d.p/d.L^8 ≤ d.p := by linarith only [hp,h₂,d.p_pos]
  apply LogData.beta_least _ |>.2
  intro D S had
  change d.allowed D S at had
  change d.Fx D S ≤ d.Fxbase + d.restartLinear e D + d.a*d.p*(∑ i, (D i)^2) +
    d.p*S.trace + ((∑ j, Real.log (e j)) + 15*d.T*d.E.card)
  linarith only [hf.ordinary he D had.2.1,d.eq21_sharp hT ht had hΓ hr hΛ,
    mul_le_mul_of_nonneg_right h₃ (sum_nonneg (s := univ) (fun i _ => sq_nonneg (D i))),
    mul_le_mul_of_nonneg_right h₄ had.2.1.trace_nonneg]

end Slicing.Paper.LogData
end
end

@[expose] public section

/-! # §12. The joint budget at either phase-one restart

The weighted frame at height one survives both the signing and the
normalization. Apply its tangent inequality to all ordinary outputs and
(21) to all exceptions, using the new price and the new baseline. -/
noncomputable section
namespace Slicing.Paper.EarlyStep.Result
open Finset Matrix RealMove Signing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}
  (z : a.Result w o next C)

private theorem restart_row (j) (hj : j ∈ z.u.ordinary) (v : Fin n → ℝ)
    (t : ℝ) :
    (z.u.restricted.v j ⬝ᵥ v)^2/(z.u.restricted.ell j^2+t^2) ≤
      4*((response s.d.test (z.u.part v) j)^2 / regular s.d.test w.Dstar j) := by
  have h₀ : 0 < |z.u.after j| := (mul_pos (by norm_num)
    (z.u.unmarked_pos (z.u.mem_ordinary.mp hj).1)).trans_le (z.u.success_gap hj)
  have h₁ : z.u.restricted.ell j ≠ 0 :=
    div_ne_zero (abs_pos.mp h₀) (z.surviving.1 j).ne'
  have h₂ := z.u.score_row z.surviving hj v
  simp_rw [div_mul_eq_mul_div,← sum_div,div_pow] at h₂
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_ne_zero h₁)
    (le_add_of_nonneg_right (sq_nonneg t))).trans ?_
  rw [regular,show s.d.test.eps = 1/(N:ℝ)^10 from a.eps,div_pow]
  exact h₂

theorem restart_frame (h₁ : a.one = true) (hlast : a.last = true)
    (d : LogData n k) (hv : d.v = z.u.restricted.v)
    (he : d.ell = z.u.restricted.ell) (hE : d.E = z.u.exceptions) :
    ∃ e : Fin k → ℝ, (∀ j, 1 ≤ e j) ∧ (∑ j, Real.log (e j)) ≤ 167772160*s.q.B ∧
      d.WeightedFrame e (72*s.d.p) := by
  obtain ⟨e,he₁,hlog,hf⟩ := (a.levels w).tangent h₁ hlast
  refine ⟨e,he₁,hlog,fun v => ?_⟩
  rw [hv,he,hE]
  have hh (j) (hj : j ∈ z.u.ordinary) :=
    div_le_div_of_nonneg_right (z.restart_row j hj v d.ε) (zero_le_one.trans (he₁ j))
  have h := sum_le_sum hh
  simp_rw [mul_div_assoc (4:ℝ),← mul_sum] at h
  refine h.trans ?_
  have hsub := sum_le_sum_of_subset_of_nonneg
    (f := fun j => (response s.d.test (z.u.part v) j)^2 / regular s.d.test w.Dstar j / e j)
    (subset_univ z.u.ordinary) (fun j _ _ => div_nonneg
      (div_nonneg (sq_nonneg _) (reg_pos _ _ _).le) (zero_le_one.trans (he₁ j)))
  have hc := (hsub.trans (hf _ (z.u.part_off v))).trans
    (mul_le_mul_of_nonneg_left (z.u.part_sq v) (mul_nonneg (by norm_num) s.d.p_pos.le))
  exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by change 4 * (18*s.d.p*_) = _; ring)

private theorem restart_charges :
    15*s.d.T*z.u.exceptions.card + s.d.Cf*s.d.T*z.u.exceptions.card +
      s.d.Ch*s.d.T*z.u.deferred.card ≤ 2*z.f.nextB o b.D C := by
  have hb := z.budget
  have hΦ : (z.u.earlyOutgoing next o z.I).Φ = 0 := by
    change (z.u.nextData next).Φ = 0
    have hi : s.q.now+1-s.q.lateStart = 0 := Nat.sub_eq_zero_of_le a.start.before
    have ht : 0 < (z.u.nextData next).T := s.T_pos
    rw [z.u.next_phi,hi]
    cases decide (s.q.lateStart ≤ s.q.now+1)
    · exact LogData.phiPenalty_early _ _ _ _
    exact LogData.phiPenalty_wait _ (Nat.ceil_pos.mpr (by positivity)) _ _
  rw [LogData.betaPlus,hΦ] at hb
  change (z.u.earlyOutgoing next o z.I).beta + s.d.Cf*s.d.T*z.u.exceptions.card +
    s.d.Ch*s.d.T*z.u.deferred.card + 0 ≤ _ at hb
  have hf := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 15 ≤ s.d.Cf by linarith only [a.cf]) s.T_pos.le)
    (Nat.cast_nonneg (α := ℝ) z.u.exceptions.card)
  have hc := mul_nonneg s.hCh
    (Nat.cast_nonneg (α := ℝ) z.u.deferred.card)
  linarith only [hb,hf,hc,(z.u.earlyOutgoing next o z.I).beta_nonneg]

theorem restart_beta (h₁ : a.one = true) (hlast : a.last = true)
    (d : LogData n k) (hv : d.v = z.u.restricted.v)
    (he : d.ell = z.u.restricted.ell) (hE : d.E = z.u.exceptions)
    (hed : d.ed = z.u.deferred.card) (hcf : d.Cf = s.d.Cf) (hch : d.Ch = s.d.Ch)
    (hL : d.L = s.d.L) (hT : d.T = s.d.T) (hΦ : d.Φ = 0)
    (hΓ : d.Γ ≤ d.Λ^2) (hr : d.r ≤ d.T*d.Λ/d.p) (hΛ : 0 ≤ d.Λ)
    (hp : 20000*s.d.p ≤ d.p) (ha : 1/100 ≤ d.a) :
    ∃ A : (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ i ∉ z.survivingFace, A (Pi.single i 1) = 0) ∧
      ({d with A := A} : LogData n k).betaPlus ≤ 2000000000*z.f.nextB o b.D C := by
  obtain ⟨e,he₁,hlog,hf⟩ := z.restart_frame h₁ hlast d hv he hE
  refine ⟨d.restartLinear e,fun i hi => d.restartLinear_off e (fun j => ?_),?_⟩
  · rw [hv]
    change Manuscript.onFace (s.d.v j) z.u.J i = _
    by_cases hj : i ∈ z.u.J
    · exact ite_eq_left hj
    have ho : i ∉ a.face := fun h => hi (mem_sdiff.mpr ⟨h,hj⟩)
    rw [Manuscript.onFace,ite_eq_right hj,a.padded j i ho,zero_div]
  have hβ := hf.restart he₁ (by rw [hT,hL,s.hT,s.hL]; rfl)
    (by rw [hT,s.hT]; exact s.q.tg) hΓ hr hΛ
    (by rw [hL]; exact Scales.large_L (s := s))
    (by linarith only [hp,s.d.p_pos]) ha
  have hb : s.q.B ≤ 2*z.f.nextB o b.D C := by
    apply le_of_mul_le_mul_left _ s.d.p_pos
    exact z.product.trans_eq (by change 2*s.d.p*_ = _; ring)
  change ({d with A := d.restartLinear e} : LogData n k).beta +
    d.Cf*d.T*d.E.card + d.Ch*d.T*d.ed + d.Φ ≤ _
  have hc : 15*d.T*d.E.card + d.Cf*d.T*d.E.card +
      d.Ch*d.T*d.ed + d.Φ ≤ 2*z.f.nextB o b.D C := by
    rw [hcf,hT,hE,hch,hed,hΦ,add_zero]
    exact z.restart_charges
  linarith only [hβ,hlog,hb,s.q.bn,hc]

end Slicing.Paper.EarlyStep.Result
end
end

@[expose] public section

/-! # §12. Restarting at the last output of each phase-one run

Both the group history and the logarithmic inequality use the increased
price from the first input of the new run. The point and the normalized
signed rows are unchanged. -/
noncomputable section
namespace Slicing.Paper.EarlyStep.Result
open Finset Signing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}

structure Restart (z : a.Result w o next C) (second : Bool) : Prop where
  one : a.one = true
  last : a.last = true
  threshold : 1/T N ≤ P.cR
  J : 10000 ≤ b.J
  fit : Real.sqrt b.J*b.cu ≤ b.cw*b.ce*T N
  delta : 1 ≤ a.tune.δ*L N
  wait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart
  prev : s.q.Lifetime s.rows
  time : (s.q.lateStart:ℝ) ≤ T N^2
  gap : s.c₁ ≤ 3/4*Real.exp (-10)
  frame : 1342177280 ≤ a.C
  stage : a.outgoing = if second then .second else .first

namespace Restart
variable {z : a.Result w o next C} {second : Bool} (p : z.Restart second)

def advance : Advance (a.proposal w) where
  p := b.J*(2*s.q.p)
  B := 2000000000*z.f.nextB o b.D C
  plateau := true
  hp := le_mul_of_one_le_left (mul_nonneg (by norm_num) s.q.pp.le) b.hj
  hb := mul_nonneg (by norm_num) (z.advance p.wait).hb
  product := (z.advance p.wait).product.trans (mul_le_mul
    (le_mul_of_one_le_left (z.advance p.wait).pp.le b.hj)
    (le_mul_of_one_le_left (z.advance p.wait).hb (by norm_num))
    (z.advance p.wait).hb (mul_nonneg (zero_le_one.trans b.hj) (z.advance p.wait).pp.le))
  prior := (z.advance p.wait).prior
  wait := (z.advance p.wait).wait

def gamma := if second then P.cR*p.advance.p^2/T N^2 else P.cR*p.advance.p^2

theorem cap_le : p.advance.p^2/s.d.L^12 ≤ p.gamma := by
  have h₁ : T N^3 ≤ L N^12 := s.q.hcube.trans (le_self_pow₀ s.q.hl (by decide))
  have h₂ := mul_le_mul_of_nonneg_right p.threshold (sq_nonneg p.advance.p)
  rw [div_mul_eq_mul_div,one_mul] at h₂
  have h₃ := div_le_div_of_nonneg_left (sq_nonneg p.advance.p)
    (pow_pos s.q.tp 3) h₁
  rw [s.hL,gamma]
  split
  · rw [show T N^3 = T N*T N^2 by ring,← div_div] at h₃
    exact h₃.trans (div_le_div_of_nonneg_right h₂ (sq_nonneg _))
  exact (div_le_div_of_nonneg_left (sq_nonneg p.advance.p) s.q.tp
    ((le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans h₁)).trans h₂

theorem gamma_le : p.gamma ≤ p.advance.p^2 := by
  have h := mul_le_of_le_one_left (sq_nonneg p.advance.p)
    (a.cR.trans (by norm_num : (1:ℝ)/324 ≤ 1))
  rw [gamma]
  split
  · exact (div_le_self (mul_nonneg P.hR.le (sq_nonneg _)) (one_le_pow₀ s.q.tg)).trans h
  exact h

def base : LogData n k where
  v := z.u.restricted.v
  ell := z.u.restricted.ell
  A := 0
  p := p.advance.p
  a := 1/100
  Λ := p.advance.p
  Γ := p.gamma
  r := 1/9
  ε := s.d.ε
  L := s.d.L
  T := s.d.T
  E := z.u.exceptions
  ed := z.u.deferred.card
  Cf := s.d.Cf
  Ch := s.d.Ch
  Φ := 0
  p_pos := p.advance.pp
  r_nn := by norm_num
  eps_pos := s.d.eps_pos
  L_ge := s.d.L_ge
  cap_le := p.cap_le
  ed_le := card_le_card z.u.deferred_sub
  unit_ge := s.d.unit_ge
  extra_nn := add_nonneg (mul_nonneg s.hCh (Nat.cast_nonneg _)) le_rfl

theorem functional :
    ∃ A : (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ i ∉ z.survivingFace, A (Pi.single i 1) = 0) ∧
      ({p.base with A := A} : LogData n k).betaPlus ≤ p.advance.B := by
  refine z.restart_beta p.one p.last p.base rfl rfl rfl rfl rfl rfl rfl rfl rfl
    p.gamma_le ?_ p.advance.pp.le ?_ le_rfl
  · change (1:ℝ)/9 ≤ s.d.T*p.advance.p/p.advance.p
    rw [mul_div_cancel_right₀ _ p.advance.pp.ne',s.hT]
    linarith only [s.q.tg]
  change 20000*s.d.p ≤ b.J*(2*s.q.p)
  rw [s.hp]
  linarith only [mul_le_mul_of_nonneg_right p.J s.q.pp.le]

def logData : LogData n k := {p.base with A := Classical.choose p.functional}

def input : MaxInput N n k (ι ⊕ ℝ) where
  d := p.logData
  q := z.u.groups p.advance
  x := z.point
  target := z.u.restricted.target
  τ := s.τ
  c₁ := s.c₁
  cp := s.cp
  hL := s.hL
  hT := s.hT
  hp := (z.u.groups_price p.advance).symm
  hE := (z.u.groups_exceptional p.advance).symm
  ht := s.ht
  hCh := s.hCh

theorem price : p.input.q.p = b.J*(2*s.q.p) := z.u.groups_price p.advance

theorem budget : p.input.q.B = 2000000000*z.f.nextB o b.D C :=
  z.u.groups_budget p.advance

theorem product : s.q.p*s.q.B ≤ p.input.q.p*p.input.q.B := by
  rw [p.price,p.budget]
  exact p.advance.product

theorem positive : 0 < p.input.q.B :=
  pos_of_mul_pos_right ((mul_pos s.q.pp a.start.positive).trans_le p.product) p.input.q.pp.le

theorem log_beta : p.input.d.betaPlus ≤ p.input.q.B := by
  rw [p.budget]
  exact (Classical.choose_spec p.functional).2

theorem slope (i) (hi : i ∉ z.survivingFace) :
    p.input.d.A (Pi.single i 1) = 0 := (Classical.choose_spec p.functional).1 i hi

theorem normal (j) : (∑ i, (p.input.d.v j i)^2) = 1 := z.next_normal p.wait j

theorem dense (j i) (hi : i ∈ z.survivingFace) : p.input.d.v j i ≠ 0 :=
  z.next_dense p.wait j i hi

theorem padded (j i) (hi : i ∉ z.survivingFace) : p.input.d.v j i = 0 :=
  z.next_padded p.wait j i hi

theorem point (i) (hi : i ∈ z.survivingFace) :
    p.input.x i = s.x i + w.Dstar i ∧ |p.input.x i| ≤ |s.x i| + s.d.r/8 :=
  z.next_point p.wait i hi

theorem before : p.input.q.now < p.input.q.lateStart := by
  have h : 0 < ⌈150*T N⌉₊ := Nat.ceil_pos.mpr (mul_pos (by norm_num) s.q.tp)
  exact (Nat.lt_add_of_pos_right h).trans_le (p.wait p.one)

theorem beta : p.input.data.d.betaPlus ≤ p.input.q.B := by
  rw [LogData.betaPlus,← p.input.Phi_input,p.input.Phi_early p.before]
  exact p.log_beta

theorem early (baseline : p.input.Baseline a.C 1) : EarlyInput p.input :=
  ⟨p.before,fun h => (Nat.succ_ne_zero s.q.now h).elim,
    fun _ => ⟨⟨_,_,baseline⟩,p.beta⟩,a.start.cf,p.positive⟩

end Restart
end Slicing.Paper.EarlyStep.Result
end
end

@[expose] public section

/-! # §12. Lifetime, ordinary groups and exceptional lists after a restart

The assigning prices and the group weights stay fixed. The current
price rises, so the score frame bounds and the protected target floor
still hold. The unprotected column norm scales by the square root of
the price multiplier. -/
noncomputable section
namespace Slicing.Paper.EarlyStep.Result.Restart
open Finset Signing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}
  {z : a.Result w o next C} {second : Bool} (p : z.Restart second)

theorem lifetime : p.input.q.Lifetime p.input.rows := by
  apply (p.input.q.lifetime_iff p.before.le _).mpr
  exact z.u.groupsReserve p.advance z.surviving a.start.before
    ((s.q.lifetime_iff a.start.before.le _).mp p.prev) z.relative

theorem rows : p.input.q.Rows p.input.rows s.c₁ a.C 1 := by
  have hr := z.eq13 p.wait p.prev p.time p.gap p.frame (d' := 1) le_rfl
    (fun _ h => by simp [p.last] at h)
  refine ⟨hr.constants,hr.disjoint,hr.eq1,?_⟩
  obtain ⟨I,hI,hf⟩ := hr.eq3
  refine ⟨I,hI.trans (mul_le_mul_of_nonneg_left ?_ hr.constants.2.le),fun v => ?_⟩
  · rw [z.next_budget,p.budget]
    exact le_mul_of_one_le_left (z.advance p.wait).hb (by norm_num)
  refine (hf v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hr.constants.2.le zero_le_one))
      (sum_nonneg (fun _ _ => sq_nonneg _)))
  exact ((z.nextInput p.wait).hp.symm.trans (z.u.next_price next)).trans_le
    (p.advance.hp.trans_eq p.price.symm)

theorem ratio : ∀ j ∈ z.u.stopped,
    z.u.ρ j / Real.sqrt p.advance.p ≤ z.u.reserve j := by
  intro j hj
  exact (div_le_div_of_nonneg_left (z.surviving.1 j).le
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) s.q.pp))
    (Real.sqrt_le_sqrt p.advance.hp)).trans (z.ratio p.delta j hj)

def exceptions : p.input.q.Exceptions p.input.rows :=
  z.u.exceptionalRows p.advance z.surviving.1 p.ratio

theorem matchesIn : p.exceptions.Matches p.input.d :=
  ⟨rfl,rfl,p.input.hp,p.input.hL,p.input.hT,p.input.hE,rfl⟩

theorem caps : p.exceptions.Caps b (if second then .earlyTwo else .second) a.C := by
  have hin : a.outgoing.early := by rw [p.stage]; split <;> simp [RowStage.early]
  have hout : RowStage.early (if second then .earlyTwo else .second) := by split <;> simp [RowStage.early]
  refine ⟨z.protectedColumns,?_,?_,fun h => (hout h).elim⟩
  · change z.u.restricted.rawColumns z.u.unprotected p.input.q.p _
    rw [p.price]
    apply z.u.restricted.rawColumns_scale z.rawColumns
      (mul_nonneg (by norm_num) s.q.pp.le) (zero_le_one.trans b.hj) a.width_pos.le
    rw [p.stage]
    split
    · exact b.restart₂ (zero_lt_one.trans_le s.q.hl)
        (lt_of_lt_of_le (by norm_num) s.q.ht) p.fit
    exact b.restart₁.le
  change z.u.restricted.columns (z.u.groups p.advance).ordinary _
  rw [z.u.groups_ordinary,b.ordinaryWidth_early hout]
  exact z.ordinaryCap (z.ordinary hin)

end Slicing.Paper.EarlyStep.Result.Restart
end
end

@[expose] public section

/-! # §12. Height parameters and the noninitial estimate at each restart -/
noncomputable section
namespace Slicing.Paper.EarlyStep.Result.Restart
open Finset Signing RealMove
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}
  {z : a.Result w o next C} {second : Bool} (p : z.Restart second)

def params : Height.Params p.input.data where
  drad := 1
  α := P.α
  cR := P.cR
  c := P.c
  hd := le_rfl
  hα := P.hα
  hα' := P.hα'
  hR := P.hR
  hc := P.hc
  hc' := P.hc'
  hΛ := p.advance.pp
  hr := by
    change (1:ℝ)/9 = 1*p.advance.p/(9*p.advance.p)
    have := p.advance.pp
    field_simp
  hΓ := by
    change p.gamma = P.cR*p.advance.p^2 ∨ p.gamma = P.cR*p.advance.p^2/s.d.T^2
    rw [s.hT,gamma]
    split <;> simp
  ha := by change (0:ℝ) < 1/100; norm_num
  ha' := le_rfl
  ht := P.ht
  hl := P.hl
  final := by
    intro h
    change p.input.finalRange = true at h
    exact (p.before.not_ge (p.input.late_iff.mp (p.input.final_iff.mp h).1)).elim

theorem baseline (hN : 100 ≤ N) (hcp : s.cp ≤ 1) (hτ : s.τ ≤ 1)
    (hlarge : (1+a.C/s.c₁^2)*(1+phiConstant)*(1+s.q.M^2) ≤ s.d.L)
    (hφ : phiConstant ≤ (N:ℝ)) :
    p.input.Baseline a.C 1 := by
  refine ⟨p.rows,hN,a.nle,a.kle,fun j => (p.normal j).le,?_,?_,?_,
    p.advance.pp.le,?_,p.params.ha.le,le_rfl,a.cp,hcp,hτ,
    Scales.large_L (s := s),hlarge,hφ⟩
  · change s.d.ε = _
    rw [a.eps,inv_pow,one_div]
  · change (0:ℝ) < 1/9
    norm_num
  · change (1:ℝ)/9 ≤ 1
    norm_num
  change p.advance.p ≤ 9*p.advance.p*(1/9)
  exact le_of_eq (by ring)

end Slicing.Paper.EarlyStep.Result.Restart
end
end

@[expose] public section

/-! # §§1 and 12. Common properties of early transitions

Every continuation uses the signed rows of the preceding restriction.
Empty ordinary labels can be discarded within a run. At a restart,
the current price changes but ordinary column mass is unchanged. -/
noncomputable section
namespace Slicing.Paper.EarlyStep
open Finset Signing RealMove
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C K Λ : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}

structure ReadyNext (a : EarlyStep P b ε G) : Prop where
  delta : 1 ≤ a.tune.δ*L N
  wait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart
  prev : s.q.Lifetime s.rows
  time : (s.q.lateStart:ℝ) ≤ T N^2
  gap : s.c₁ ≤ 3/4*Real.exp (-10)
  frame : 1342177280 ≤ a.C
  box : ∀ i ∈ a.face, |s.x i| + s.d.r/8 ≤ 1/10
  hN : 100 ≤ N
  hcp : s.cp ≤ 1
  hτ : s.τ ≤ 1
  large : (1+a.C/s.c₁^2)*(1+phiConstant)*(1+s.q.M^2) ≤ s.d.L
  phi : phiConstant ≤ (N:ℝ)

namespace Result
variable {z : a.Result w o next C}

structure Continue (z : a.Result w o next C) : Prop extends a.ReadyNext where
  before : s.q.now+1 < s.q.lateStart
  top : 2*s.d.p ≤ (N:ℝ)^2

theorem half (z : a.Result w o next C) : s.q.B ≤ 2*z.f.nextB o b.D C := by
  apply le_of_mul_le_mul_left _ s.d.p_pos
  exact z.product.trans_eq (by change 2*s.d.p*_ = _; ring)

private theorem advance_labels (z : a.Result w o next C) (d : Advance (a.proposal w))
    (h₁ : a.one = true) (hh : ∀ j ∈ s.q.I, s.q.phaseOne j = true) :
    ∀ j ∈ (z.u.groups d).I, (z.u.groups d).phaseOne j = true := by
  rintro (j|t) hj
  · exact hh j ((z.u.groups_left d).mp hj)
  exact (a.levels w).phase.trans h₁

namespace Continue
variable (p : z.Continue)

def input := (z.nextInput p.wait).live

theorem price : p.input.q.p = 2*s.q.p := z.u.groups_price (z.advance p.wait)

theorem budget : p.input.q.B = z.f.nextB o b.D C := z.next_budget p.wait

theorem beta : p.input.data.d.betaPlus ≤ p.input.q.B := z.next_beta p.wait

theorem positive : 0 < p.input.q.B := z.next_positive p.wait

theorem product : s.q.p*s.q.B ≤ p.input.q.p*p.input.q.B := z.next_product p.wait

theorem joint : p.input.joint = (z.u.earlyOutgoing next o z.I).betaPlus := by
  rw [MaxInput.joint,ite_eq_right (show p.input.q.now ≠ 0 from Nat.succ_ne_zero s.q.now)]
  rfl

theorem ed : p.input.d.ed = z.u.deferred.card := rfl

theorem previous (h : s.q.PreviousBudget) : p.input.q.PreviousBudget :=
  z.u.previous (z.advance p.wait) h z.half

theorem labels (h₁ : a.one = true) (hh : ∀ j ∈ s.q.I, s.q.phaseOne j = true) :
    ∀ j ∈ p.input.q.I, p.input.q.phaseOne j = true :=
  fun j hj => z.advance_labels (z.advance p.wait) h₁ hh j
    (((z.nextInput p.wait).q.live_label.mp hj).1)

theorem lifetime : p.input.q.Lifetime p.input.rows := (z.lifetime p.wait p.prev).live

theorem ordinaryMass : p.input.q.ordinaryMass p.input.rows =
    (z.nextInput p.wait).q.ordinaryMass (z.nextInput p.wait).rows := by
  unfold Groups.ordinaryMass
  rw [show p.input.q.ordinary = (z.nextInput p.wait).q.ordinary from
    (z.nextInput p.wait).q.live_ordinary]
  rfl

theorem point (i) (hi : i ∈ z.survivingFace) :
    p.input.x i = s.x i + w.Dstar i ∧ |p.input.x i| ≤ |s.x i| + s.d.r/8 :=
  z.next_point p.wait i hi

theorem inside (i) (hi : i ∈ z.survivingFace) : |p.input.x i| ≤ 1/10 :=
  (p.point i hi).2.trans (p.box _ (mem_sdiff.mp hi).1)

theorem radius : p.input.d.r ≤ 2/5 :=
  next.radius.trans (by linarith only [a.radius])

theorem lower : 1/L N^3 ≤ p.input.d.p :=
  a.price.trans (le_mul_of_one_le_left s.d.p_pos.le (by norm_num : (1:ℝ) ≤ 2))

theorem rows {d : ℝ} (hd : 1 ≤ d)
    (hr : a.one = true → a.last = false → P.drad ≤ d) :
    p.input.q.Rows p.input.rows s.c₁ a.C d :=
  (z.eq13 p.wait p.prev p.time p.gap p.frame hd hr).live

theorem baseline {d : ℝ} (U : Height.Params p.input.data)
    (hr : p.input.q.Rows p.input.rows s.c₁ a.C d) : p.input.Baseline a.C d := by
  refine ⟨hr,p.hN,a.nle,a.kle,fun j => (z.next_normal p.wait j).le,?_,
    U.early_radius,p.radius.trans (by norm_num),U.hΛ.le,?_,U.ha.le,U.ha',
    a.cp,p.hcp,p.hτ,Scales.large_L (s := s),p.large,p.phi⟩
  · change s.d.ε = _
    rw [a.eps,inv_pow,one_div]
  change p.input.data.d.Λ ≤ 9*p.input.data.d.p*p.input.data.d.r
  rw [U.hr,mul_div_cancel₀ _ (by have := p.input.data.d.p_pos; positivity)]
  exact le_mul_of_one_le_left U.hΛ.le U.hd

theorem early {d : ℝ} (U : Height.Params p.input.data)
    (hr : p.input.q.Rows p.input.rows s.c₁ a.C d) : EarlyInput p.input :=
  ⟨p.before,fun h => (Nat.succ_ne_zero s.q.now h).elim,
    fun _ => ⟨⟨_,_,p.baseline U hr⟩,p.beta⟩,a.start.cf,p.positive⟩

end Continue

namespace Restart
variable {second : Bool} (r : z.Restart second)

theorem ed : r.input.d.ed = z.u.deferred.card := rfl

theorem previous (h : s.q.PreviousBudget) : r.input.q.PreviousBudget :=
  z.u.previous r.advance h (z.half.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (z.advance r.wait).hb (by norm_num)) (by norm_num)))

theorem labels (hh : ∀ j ∈ s.q.I, s.q.phaseOne j = true) :
    ∀ j ∈ r.input.q.I, r.input.q.phaseOne j = true :=
  z.advance_labels r.advance r.one hh

theorem ordinaryMass : r.input.q.ordinaryMass r.input.rows =
    (z.nextInput r.wait).q.ordinaryMass (z.nextInput r.wait).rows := rfl

theorem mass (hh : ∀ j ∈ s.q.I, s.q.phaseOne j = true)
    (h : s.q.PreviousBudget) (hk : 0 ≤ K)
    (ht : s.q.lateStart = s.q.now+1+(plateauStart N+⌈150*T N⌉₊)) :
    r.input.MassHistory K 0 :=
  MaxInput.MassHistory.start (.inr r.beta) ht (r.labels hh) (r.previous h) hk

theorem births (hh : ∀ j ∈ s.q.I, s.q.phaseOne j = true) : r.input.q.UnitBirths := by
  intro j hj _ hp
  rw [r.labels hh j hj] at hp
  contradiction

end Restart
end Result
end Slicing.Paper.EarlyStep
end
end

@[expose] public section

/-! # §13. Propagation of the weighted energy and the fixed-coordinate count -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper
open Finset Signing
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {P : Height.Params s.data} {b : RowWidths N} {ε G C Λ : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}

namespace EarlyStep
variable {A X Y : ℝ}
abbrev currentRate (a : EarlyStep P b ε G) := rate a.C s.c₁ s.q.M b.cw b.ce G a.weight

def Within (s : MaxInput N n k ι) (b : RowWidths N) (m A X : ℝ) :=
  account s b m X ≤ A*(scale s + s.residual)

structure Bounds (a : EarlyStep P b ε G) (A : ℝ) : Prop extends a.Control where
  frame : G ≤ A
  rate : 100*a.currentRate ≤ A

theorem scale_nn (s : MaxInput N n k ι) : 0 ≤ scale s := mul_nonneg s.q.pp.le s.q.bn

theorem rate_nn (a : EarlyStep P b ε G) : 0 ≤ a.currentRate := by
  have hm := zero_le_one.trans a.factor_ge
  have hc := a.rows.constants.2
  have hg : 0 ≤ G := by linarith only [a.large]
  have hM := zero_le_one.trans s.q.hm
  unfold currentRate rate moveRate birthRate
  positivity

theorem Bounds.positive (h : a.Bounds A) : 0 < A := by linarith only [a.large,h.frame]

theorem load_le (a : EarlyStep P b ε G) (w : Move s.data) : loadV w ≤ 3*scale s := by
  have ha : 0 < s.d.a := P.ha
  have ha' : s.d.a ≤ 1/100 := P.ha'
  have he : w.E ≤ 2*s.q.B/s.d.a := (a.start.eq22 w P).1
  rw [loadV,a.early_V w,scale,mul_left_comm (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ s.q.pp.le
  linarith only [(le_div_iff₀ ha).mp he,mul_le_mul_of_nonneg_right ha' s.q.bn,s.q.bn]

theorem Bounds.short (h : a.Bounds A) (w : Move s.data) (hX : Within s b a.weight A X) :
    account s b a.weight X + a.currentRate*loadV w + G*a.endWeight*scale s ≤ 4*A*scale s := by
  have h₁ : account s b a.weight X ≤ A*(scale s+scale s) :=
    hX.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl s.residual_le) h.positive.le)
  have h₂ := mul_le_mul_of_nonneg_left (a.load_le w) a.rate_nn
  have h₃ : G*a.endWeight ≤ A := (mul_le_of_le_one_right (by linarith only [a.large])
    a.end_range.2).trans h.frame
  have hs := scale_nn s
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h.rate hs,mul_le_mul_of_nonneg_right h₃ hs,
    mul_nonneg h.positive.le hs]

theorem Bounds.unfinished (h : a.Bounds A) (w : Move s.data) (hX : Within s b a.weight A X) :
    (X+a.deletedBound w)*Paper.price N b.D^2 ≤ 4*A*scale s :=
  (a.deleted_charge w h.toControl X).trans (h.short w hX)

namespace Result
variable (z : a.Result w o next C) (wait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart)

theorem next_account (h : a.Control) (he : a.outgoing.early)
    (hy : Y ≤ X+z.u.J.card) :
    account (z.nextInput wait) b a.weight Y ≤ account s b a.weight X +
      a.currentRate*loadV w + G*a.endWeight*scale s := by
  have hp : (z.nextInput wait).q.p = 2*s.q.p := z.u.groups_price _
  have hm := zero_le_one.trans a.factor_ge
  have hed : 4*z.u.edNext ≤ a.markedBound w.E w.V := by
    have hv : 0 ≤ z.u.X := Nat.cast_nonneg _
    linarith only [z.deferred,z.eq34,mul_le_mul_of_nonneg_right a.tune.miss hv,hv]
  have h₁ := mul_le_mul_of_nonneg_left hed (mul_nonneg hm s.q.pp.le)
  have h₂ := mul_le_mul_of_nonneg_right (hy.trans (add_le_add le_rfl (z.fixed he)))
    (sq_nonneg (Paper.price N b.D))
  have h₃ := a.price_ordinary w
  have h₄ := mul_le_mul_of_nonneg_right (z.ordinary_telescope wait he) (massCoeff_nn b)
  have h₅ := a.due_le w h
  unfold due at h₅
  unfold deletedBound at h₂
  unfold account currentRate
  rw [hp,show ((z.nextInput wait).d.ed:ℝ) = z.u.edNext from rfl]
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem scale_eq :
    scale (z.nextInput wait) = (1+2*C*s.d.a)*scale s := by
  rw [scale,show (z.nextInput wait).q.p = 2*s.q.p from z.u.groups_price _,z.next_budget]
  exact z.product_eq

theorem residual_gain (hc : 1 ≤ C) :
    loadV w ≤ 100*((scale (z.nextInput wait)+(z.nextInput wait).residual) -
      (scale s+s.residual)) := by
  have hj : (z.nextInput wait).joint = (z.u.earlyOutgoing next o z.I).betaPlus := by
    rw [MaxInput.joint,ite_eq_right (show (z.nextInput wait).q.now ≠ 0 from Nat.succ_ne_zero _)]
    rfl
  have hd := MaxInput.residual_step z.eq16 (z.u.groups_price (z.advance wait))
    (z.next_budget wait) hj a.cp P.ha.le
  have ha : 0 < s.d.a := P.ha
  rw [loadV,a.early_V w,z.scale_eq wait]
  have hs := mul_nonneg ha.le (scale_nn s)
  unfold scale at *
  linarith only [hd,hs,mul_le_mul_of_nonneg_right hc hs]

theorem within_next (h : a.Bounds A) (hc : 1 ≤ C) (he : a.outgoing.early)
    (hl : a.last = false) (hx : Within s b a.weight A X) (hy : Y ≤ X+z.u.J.card) :
    Within (z.nextInput wait) b a.weight A Y := by
  refine (z.next_account wait h.toControl he hy).trans ?_
  have ht : a.endWeight = 0 := by simp [endWeight,hl]
  have hh := mul_le_mul_of_nonneg_left (z.residual_gain wait hc) h.positive.le
  have hu := mul_le_mul_of_nonneg_right h.rate (a.load_nn w)
  rw [ht]
  unfold Within at hx
  linarith only [hh,hu,hx]

end Result
end EarlyStep
end Slicing.Paper
end
end

@[expose] public section

/-! # §7. Initialize the marks at the manuscript price -/
noncomputable section
namespace Slicing.Paper.Family
open Finset Slicing.Manuscript
open scoped Classical
variable {f : Family}

def openingFactor {n : ℕ} (z : RowWidths n) : ℝ :=
  172/(z.cu/Real.sqrt z.J)^2 + 1/(1/8*(z.cw*z.ce))^2

abbrev InitialList (f : Family) (z : RowWidths f.n) :=
  Marks.Prepared f.a ∅ ⌈T f.n⌉₊ (Marks.tail (L f.n) 20) f.initialPrice
    (z.Wu .first) z.W₀ ((1/8)/(L f.n^3 * Real.sqrt f.initialPrice))

structure Seed (f : Family) (z : RowWidths f.n) where
  mark : f.InitialList z
  x : SignedFace f
  fixed : x.fixed = mark.J
  zero : ∀ i ∉ x.fixed, x.x i = 0
  deferred : Finset (Fin f.k)
  stopped : deferred ⊆ mark.H
  count : (deferred.card:ℝ)*T f.n^3 ≤ 558^3*f.k
  pins : (x.fixed.card:ℝ) ≤ f.k*openingFactor z/f.initialPrice
  protect : ∀ j ∈ mark.H \ deferred, mark.b j ≤ |score (f.a j) (f.b j) x.x|

variable {z : RowWidths f.n}

theorem initial_list_bound (hd : z.D = f.D) (u : f.InitialList z)
    (hp : 0 < f.initialPrice) (hp' : f.initialPrice ≤ 1) :
    (u.J.card:ℝ) ≤ f.k*openingFactor z/f.initialPrice := by
  have hu : z.Wu .first = (z.cu/Real.sqrt z.J)*f.initialPrice*Real.sqrt (T f.n) := by
    rw [RowWidths.Wu,hd,initialPrice]
    ring
  have hw : z.W₀ = z.cw*z.ce/(L f.n*T f.n) := (mul_div_assoc _ _ _).symm
  have ht : 1 ≤ Real.log (L f.n) := by exact (show 1 ≤ T f.n by linarith only [f.logs])
  have h := u.count
  conv_rhs at h => rw [card_empty,Nat.cast_zero,zero_add,hu,hw]
  rw [openingFactor,mul_div_assoc,add_div]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (Marks.initial_moving_bound ht hp (div_pos z.hu (Real.sqrt_pos.mpr (zero_lt_one.trans_le z.hj))))
    (Marks.initial_stopped_bound f.large ht hp hp' (by norm_num) (mul_pos z.hw z.he)))
    (Nat.cast_nonneg _))

theorem initial_preparation (hd : z.D = f.D)
    (hp : 0 < f.initialPrice) (hp' : f.initialPrice ≤ 1)
    (hs : 1 ≤ L f.n^3*Real.sqrt f.initialPrice)
    (hfree : f.k*openingFactor z/f.initialPrice < f.n) :
    Nonempty (f.Seed z) := by
  have ht : 0 < T f.n := by linarith only [f.logs]
  have hL := zero_lt_one.trans_le f.large
  have hj := zero_lt_one.trans_le z.hj
  have hc := z.hu
  have hu : 0 < z.Wu .first := by
    rw [RowWidths.Wu,hd]
    change 0 < z.cu*f.initialPrice*Real.sqrt (T f.n)/Real.sqrt z.J
    positivity
  have hw : 0 < z.W₀ := mul_pos z.hw (div_pos z.he (mul_pos hL ht))
  obtain ⟨u⟩ := Marks.prepare f.a ∅ (t:=Marks.tail (L f.n) 20) f.normal (Nat.ceil_pos.mpr ht)
    hp hu hw (by positivity : 0 < (1/8)/(L f.n^3*Real.sqrt f.initialPrice))
  obtain ⟨x,E,hd',hq,_,hprot⟩ := u.sign f.b (div_le_self (by norm_num) hs)
  have hpin := initial_list_bound hd u hp hp'
  have hv : u.J ≠ univ := by
    intro hh
    have hu' := hpin.trans_lt hfree
    simp [hh] at hu'
  have hz (i) (hi : i ∉ u.J) : pinnedPoint u.J x i = 0 := ite_eq_right hi
  let y : SignedFace f :=
    { fixed := u.J
      x := pinnedPoint u.J x
      free := hv
      pinned := fun i hi => by cases hx : x i <;> simp [pinnedPoint,point,hi,hx]
      inside := fun i hi => by rw [hz i hi]; norm_num }
  refine ⟨⟨u,y,rfl,hz,E,hd',?_,hpin,hprot⟩⟩
  have hr := failure_rate ht (Nat.le_ceil (T f.n))
  linarith only [mul_le_mul_of_nonneg_right hq (pow_pos ht 3).le,
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) f.k)]

end Slicing.Paper.Family
end
end

@[expose] public section

/-! # §7. Protected, deferred and moving rows on the first signed face -/
noncomputable section
namespace Slicing.Paper.Family.Seed
open Finset Slicing.Manuscript
open scoped Classical
variable {f : Family} {z : RowWidths f.n} (u : f.Seed z)
    {ι : Type*} {q : Groups f.n f.k ι}

def protectedRows := u.mark.H \ u.deferred

def target (j : Fin f.k) := if j ∈ u.protectedRows then u.mark.b j/u.x.length j else 0

theorem target_bounds (hp : 0 < f.initialPrice) (hl : 8 ≤ L f.n)
    (j) (hj : j ∈ u.protectedRows) :
    1/Real.sqrt f.initialPrice ≤ u.target j ∧ u.target j ≤ |(u.x.rows u.target).ell j| := by
  have h₀ := u.x.length_pos j
  have h₁ := Marks.protected_ratio f.large hp (by norm_num : (0:ℝ) < 1/8)
    (by linarith only [hl])
  have h₂ : u.x.length j / Real.sqrt f.initialPrice ≤ u.mark.b j := by
    rw [SignedFace.length,u.fixed]
    exact u.mark.protected_target hp h₁ j (mem_sdiff.mp hj).1
  rw [target,ite_eq_left hj]
  constructor
  · rwa [le_div_iff₀ h₀,div_mul_eq_mul_div,one_mul]
  · change _ ≤ |score (f.a j) (f.b j) u.x.x/u.x.length j|
    rw [abs_div,abs_of_pos h₀]
    exact div_le_div_of_nonneg_right (u.protect j hj) h₀.le

def exceptions (he : q.ordinary = ∅) (hp : q.p = f.initialPrice) (hl : 8 ≤ L f.n) :
    q.Exceptions (u.x.rows u.target) where
  prot := u.protectedRows
  deferred := u.deferred
  unprotected := univ \ u.mark.H
  cover := by
    rw [Groups.exceptional,he,protectedRows]
    have := u.stopped
    grind
  disjoint := disjoint_left.mpr fun _ hi hj => (mem_union.mp hj).elim
    (mem_sdiff.mp hi).2 (fun h => (mem_sdiff.mp h).2 (mem_sdiff.mp hi).1)
  disjoint_du := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (u.stopped hi)
  protect j hj := by
    rw [hp]
    exact u.target_bounds (hp ▸ q.pp) hl j hj
  omitted j hj := by
    change u.target j = 0
    unfold target
    apply ite_eq_right
    unfold protectedRows
    grind

theorem protected_column :
    (u.x.rows u.target).columns u.protectedRows z.W₀ := by
  intro i
  by_cases hi : i ∈ u.x.fixed
  · simp only [RowData.c,u.x.fixed_zero _ _ i hi,zero_div,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,sum_const_zero]
    exact sq_nonneg _
  have h₀ : i ∉ u.mark.J := u.fixed ▸ hi
  refine (sum_le_sum (fun j hj => le_of_eq (b:= (f.a j i/u.mark.b j)^2) ?_)).trans ?_
  · have hn := u.x.length_pos j
    change (onFace (f.a j) u.x.fixed i/u.target j)^2 = _
    rw [target,ite_eq_left hj,onFace,ite_eq_right hi]
    change (f.a j i/u.x.length j/(u.mark.b j/u.x.length j))^2 = _
    rw [div_div_div_cancel_right₀ hn.ne']
  · exact (sum_le_sum_of_subset_of_nonneg (sdiff_subset)
      (fun _ _ _ => sq_nonneg _)).trans (u.mark.stopped i h₀)

theorem moving_column (hp : 0 < f.initialPrice) :
    (u.x.rows u.target).rawColumns (univ \ u.mark.H) f.initialPrice (z.Wu .first) := by
  rw [RowData.rawColumns_iff _ _ hp.le]
  intro i
  by_cases hi : i ∈ u.x.fixed
  · simp [u.x.fixed_zero _ _ i hi,sq_nonneg]
  have h₀ : i ∉ u.mark.J := u.fixed ▸ hi
  rw [mul_sum]
  refine le_trans ?_ (u.mark.moving i h₀)
  apply sum_le_sum
  intro j _
  change f.initialPrice*(onFace (f.a j) u.x.fixed i)^2 ≤ _
  rw [onFace,ite_eq_right hi,massFree,u.fixed,div_pow,Real.sq_sqrt (by positivity),
    ← mul_div_assoc]

theorem caps (he : q.ordinary = ∅) (hp : q.p = f.initialPrice) (hl : 8 ≤ L f.n)
    (C : ℝ) : (u.exceptions he hp hl).Caps z .first C := by
  refine ⟨u.protected_column,?_,?_,by simp⟩
  · rw [hp]
    exact u.moving_column (hp ▸ q.pp)
  · intro i
    rw [he,sum_empty]
    exact sq_nonneg _

end Slicing.Paper.Family.Seed
end
end

@[expose] public section

/-! # §7. Numerical data at initialization and the empty ordinary family -/
noncomputable section
namespace Slicing.Paper.Family.Seed
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n}

structure Plan (f : Family) (z : RowWidths f.n) where
  ℓ : ℕ
  M : ℝ
  Cd : ℝ
  C₀ : ℝ
  C : ℝ
  Cf : ℝ
  Ch : ℝ
  cp : ℝ
  τ : ℝ
  c₁ : ℝ
  cR : ℝ
  c : ℝ
  α : ℝ
  ε : ℝ
  G : ℝ
  tune : EarlyTuning z ε
  before : 0 < ℓ
  dimension : z.D = f.D
  price : 1/L f.n^3 ≤ f.initialPrice
  top : f.initialPrice ≤ 1
  cube : T f.n^3 ≤ L f.n
  hm : 1 ≤ M
  hm' : M ≤ T f.n
  grow : 1 ≤ growth f.n Cd
  grow_le : growth f.n Cd ≤ 10/9
  budget : 170 ≤ C₀
  hcp : 0 ≤ cp
  ht : 0 ≤ τ
  hc₁ : 0 < c₁
  hR : 1/(L f.n)^12 ≤ cR
  hc : 0 < c
  hc' : c ≤ cR/2
  hα : 0 < α
  hα' : α ≤ cR/2
  gap : 1/c₁ ≤ T f.n
  radius : cR ≤ 1/324
  alpha : 1/α ≤ T f.n
  cf : 4*400 ≤ Cf
  ch : 8*(400+2*Cf) ≤ Ch
  frame : 671088640 ≤ C
  bound : C ≤ G
  cuts : 1006632960/cR ≤ G
  falls : Radial.coeff C 1 cR ≤ G
  small : 3000*Ch*G ≤ T f.n

namespace Plan
variable (p : Plan f z)

include p

theorem positive : 0 < f.initialPrice :=
  lt_of_lt_of_le (by have := zero_lt_one.trans_le f.large; positivity) p.price

theorem large : 8 ≤ L f.n := by
  linarith only [p.cube,pow_le_pow_left₀ (by norm_num) f.logs 3]

theorem exists_seed (hfree : f.k*openingFactor z/f.initialPrice < f.n) :
    Nonempty (f.Seed z) := by
  refine initial_preparation p.dimension p.positive p.top ?_ hfree
  have hl := zero_lt_one.trans_le f.large
  have hs : f.initialPrice ≤ Real.sqrt f.initialPrice :=
    (Real.le_sqrt p.positive.le p.positive.le).mpr
      (by rw [sq]; exact mul_le_of_le_one_left p.positive.le p.top)
  exact (div_le_iff₀' (by positivity : 0 < L f.n^3)).mp (p.price.trans hs)

end Plan
end Slicing.Paper.Family.Seed
end
end

@[expose] public section

/-! # §1 and §7. The first group history and log data -/
noncomputable section
namespace Slicing.Paper.Family.Seed.Plan
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} (p : Plan f z) (u : f.Seed z)

theorem budget_pos : 0 < p.C₀*f.k :=
  mul_pos (lt_of_lt_of_le (by norm_num) p.budget) (Nat.cast_pos.mpr f.pos)

def groups : Groups f.n f.k Empty where
  I := ∅
  G := Empty.elim
  now := 0
  lateStart := p.ℓ
  throughPlateau := true
  pAt _ := f.initialPrice
  BAt _ := p.C₀*f.k
  M := p.M
  Cd := p.Cd
  ht := f.logs
  hl := f.large
  hcube := p.cube
  hm := p.hm
  hm' := p.hm'
  grow := p.grow
  grow_le := p.grow_le
  price_pos _ _ := p.positive
  budget_nn _ _ := p.budget_pos.le
  double _ h := (Nat.not_lt_zero _ h).elim
  product _ h := (Nat.not_lt_zero _ h).elim
  born i := i.elim
  prices i := i.elim
  budgets i := i.elim
  unique i := i.elim
  plateau i := i.elim
  levels i := i.elim

theorem ordinary : p.groups.ordinary = ∅ := by simp [Groups.ordinary,groups]

def exceptions : p.groups.Exceptions (u.x.rows u.target) :=
  u.exceptions p.ordinary rfl p.large

theorem cf_bound : 385 ≤ p.Cf*T f.n := by
  have hc : 385 ≤ p.Cf := by linarith only [p.cf]
  exact hc.trans (le_mul_of_one_le_right (by linarith only [hc]) (by linarith only [f.logs]))

theorem ch_bound : 0 ≤ p.Ch*T f.n :=
  mul_nonneg (by linarith only [p.cf,p.ch]) (by linarith only [f.logs])

def logData : LogData f.n f.k where
  v := (u.x.rows u.target).v
  ell := (u.x.rows u.target).ell
  A := 0
  p := f.initialPrice
  a := 1/100
  Λ := f.initialPrice
  Γ := p.cR*f.initialPrice^2
  r := 1/9
  ε := 1/(f.n:ℝ)^10
  L := L f.n
  T := T f.n
  E := p.groups.exceptional
  ed := u.deferred.card
  Cf := p.Cf
  Ch := p.Ch
  Φ := 0
  p_pos := p.positive
  r_nn := by norm_num
  eps_pos := by have := Nat.cast_pos (α:=ℝ) |>.mpr (lt_of_lt_of_le f.pos f.le); positivity
  L_ge := f.large
  cap_le := by
    have h := mul_le_mul_of_nonneg_right p.hR (sq_nonneg f.initialPrice)
    rwa [div_mul_eq_mul_div,one_mul] at h
  ed_le := (p.exceptions u).ed_le
  unit_ge := le_trans (by norm_num) p.cf_bound
  extra_nn := add_nonneg (mul_nonneg p.ch_bound (Nat.cast_nonneg _)) le_rfl

def input : MaxInput f.n f.n f.k Empty where
  d := p.logData u
  q := p.groups
  x := u.x.x
  target := u.target
  τ := p.τ
  c₁ := p.c₁
  cp := p.cp
  hL := rfl
  hT := rfl
  hp := rfl
  hE := rfl
  ht := p.ht
  hCh := p.ch_bound

end Slicing.Paper.Family.Seed.Plan
end
end

@[expose] public section

/-! # §5.1. The clipping radius on each early step -/
noncomputable section
namespace Slicing.Paper.EarlyStep
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {P : Height.Params s.data} {b : RowWidths N} {ε G K : ℝ}
  (a : EarlyStep P b ε G)

def clipRadius (K : ℝ) := if a.one then K*P.drad else s.d.L

theorem clip_scale (hK : 100 ≤ K)
    (hsmall : 10^8*(Real.log K+1)*Real.sqrt P.cR ≤ 1)
    (hC : 1+4*a.C ≤ K) (hL : K ≤ s.d.L) :
    P.Scale K (a.clipRadius K) ∧ 1/(a.clipRadius K) ≤ s.d.a ∧
      1+a.C+3*a.C*(if a.one then P.drad else 1) ≤ (a.clipRadius K)^3 ∧
      100 ≤ s.d.L := by
  have hg := a.gamma
  have hp := a.phase
  have hk : 1 ≤ K := by linarith only [hK]
  have hd := P.hd
  cases h : a.one
  · rw [ite_eq_right (by simp [h])] at hp hg
    obtain ⟨i,_,ha,_⟩ := hp
    rw [clipRadius,ite_eq_right (by simp [h]),ite_eq_right (by simp)]
    refine ⟨⟨hK,hsmall,Or.inr ⟨rfl,?_,?_⟩⟩,?_,?_,hK.trans hL⟩
    · change s.d.T = Real.log s.d.L
      rw [s.hT,s.hL]
      rfl
    · rw [← s.hT] at hg
      exact hg
    · rw [s.hL,ha]
      exact aTwo_lower (zero_lt_one.trans_le s.q.hl) s.q.ht i
    · exact le_trans (by linarith only [hC,hL] : 1+a.C+3*a.C*1 ≤ s.d.L)
        (le_self_pow₀ s.d.L_ge (by norm_num))
  rw [ite_eq_left h] at hp hg
  obtain ⟨i,ha,he⟩ := hp
  rw [clipRadius,ite_eq_left h,ite_eq_left (show true = true from rfl)]
  refine ⟨⟨hK,hsmall,Or.inl ⟨rfl,hg⟩⟩,?_,?_,hK.trans hL⟩
  · rw [ha,phaseOneA,←he]
    exact le_trans (one_div_le_one_div_of_le (mul_pos (by norm_num) P.drad_pos)
      (mul_le_mul_of_nonneg_right hK P.drad_pos.le)) (le_max_left _ _)
  · refine le_trans ?_ (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hk hd)
      (by norm_num : (3:ℕ) ≠ 0))
    have hc : 0 ≤ a.C := by linarith only [a.frame]
    linarith only [hd,mul_le_mul_of_nonneg_right hC P.drad_pos.le,
      le_mul_of_one_le_right hc hd]

end Slicing.Paper.EarlyStep
end
end

@[expose] public section

/-! # §5.1. Total phase one logarithmic error -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α} {G : Ω → Fin n → ℝ}
    {p : Params s.data} {K R : ℝ} (b : x.Blocks S U)


private theorem total_smooth {A E W : ℝ} (hR : 100 ≤ R) (ha : 0 ≤ A)
    (he : E ≤ 12*(R⁻¹)^250*A) (hw : W ≤ 10*A) :
    (6*A+W)/R^20 + R^170*E + 10000*R*(10^9*(R⁻¹)^30*A) ≤ A/R^15 := by
  have hl : 1 ≤ R := by linarith only [hR]
  have hr := zero_lt_one.trans_le hl
  refine (add_le_add (add_le_add (div_le_div_of_nonneg_right (add_le_add le_rfl hw)
    (pow_nonneg hr.le _)) (mul_le_mul_of_nonneg_left he (pow_nonneg hr.le _))) le_rfl).trans ?_
  rw [show R^170*(12*(R⁻¹)^250*A) = 12*A/R^80 by field_simp,
      show 10000*R*(10^9*(R⁻¹)^30*A) = 10^13*A/R^29 by field_simp;ring]
  have hh : 12*A/R^80 ≤ 12*A/R^20 := div_le_div_of_nonneg_left
    (by positivity) (by positivity) (pow_le_pow_right₀ hl (by norm_num))
  refine le_trans (add_le_add (add_le_add le_rfl hh) le_rfl) ?_
  field_simp
  have h₁ := pow_le_pow_left₀ (by norm_num) hR 5
  have h₂ := pow_le_pow_left₀ (by norm_num) hR 14
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ A*R^9 by positivity),
    mul_le_mul_of_nonneg_right h₂ ha,ha,show 0 ≤ A*R^9 by positivity]

variable (d : Driver μ)
set_option maxHeartbeats 1200000 in
theorem sm_log (h : x.Optimal S) (i₀ : Fin n) {ξ : (firstRun x U d).α → Fin t → ℝ}
    {J : (firstRun x U d).α → (firstRun x U d).α}
    (ht : Tracks s.d U x.origin w.F₀ x.height (firstRun x U d).μ (firstRun x U d).a 0 0 ξ J)
    (hG : x.Smoothing S Q G) (sc : p.Scale K R)
    (hθ : x.θ = p.θ) (hc : x.c = p.c) :
    let ν := (firstRun x U d).μ.prod ((unif.prod unif).prod Q)
    s.d.Fx x.origin S ≤
      (∫ z, s.d.Fx (b.smPoint ξ G R z) (((firstRun x U d).a.y z.1)^2 • S) ∂ν) +
      (∑ i, x.rho S i)/R^15 := by
  intro ν
  obtain ⟨he,he'⟩ := b.row_error i₀ h ht sc hθ hc
  have hv := first_valid (U:=U) d h
  have hs := fun i => b.sm_row d h hG sc.scale_ge i (he i)
  have hi := fun i (_ : i ∈ univ) => (hs i).1
  have hw := hG.moment
  rw [integral_finsetSum _ (fun i _ => (smoothing_row hG i).2.1)] at hw
  have ha : 0 ≤ ∑ i, x.rho S i :=
    sum_nonneg fun i _ => div_nonneg (quad_nn h.psd _) (h.l2_pos i).le
  have h₁ := sum_le_sum (s:=univ) (fun i _ => (hs i).2)
  simp only [sum_add_distrib,←mul_sum,←sum_div] at h₁
  have h₂ := h₁.trans (total_smooth sc.scale_ge ha he' hw)
  let V := (unif.prod unif).prod Q
  have hc₀ (z : (firstRun x U d).α × (ℝ × ℝ) × Ω) :
      s.d.Fx (b.smPoint ξ G R z) (((firstRun x U d).a.y z.1)^2 • S) =
      (firstRun x U d).a.score s.d U z.1 - ∑ i, b.smLoss (firstRun x U d).a ξ G R i z := by
    have h₀ := b.sm_identity h (first_zero x U d) ξ G R z
    rw [atExit,first_cov d,add_zero,b.whole] at h₀
    rw [← h₀,sub_sub_cancel]
  simp_rw [hc₀]
  rw [integral_sub (hv.iF.comp_fst V) (integrable_finsetSum _ hi),integral_finsetSum _ hi,
    integral_fun_fst ((firstRun x U d).a.score s.d U),probReal_univ,one_smul]
  have h₃ := hv.compare
  have h₄ : (firstRun x U d).a.G = fun _ => 0 := rfl
  rw [b.whole,h₄,integral_zero,add_zero] at h₃
  exact h₃.trans (by linarith only [h₂])

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. Feasibility and size of the phase-one perturbation -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α} {G : Ω → Fin n → ℝ}
    {R : ℝ} (b : x.Blocks S U)


theorem sm_y (hy : x.Y = 0) (i : Fin n) : |x.Y i| ≤ s.d.r/s.d.L^10 := by
  rw [hy,Pi.zero_apply,abs_zero]
  exact div_nonneg s.d.r_nn (pow_nonneg (zero_le_one.trans s.d.L_ge) _)

theorem sm_margin (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 0 ξ J)
    (hy : x.Y = 0) (h22 : w.Eq22) (hL : 100 ≤ s.d.L) (ω : α) :
    ‖b.atPoint μ a ξ ω‖ ≤ 19/20*s.d.r := by
  have hr := s.d.r_nn
  have hd : ‖w.Dstar‖ ≤ 7*s.d.r/8 := h22.2.2
  have ha : 1+b.mainScalar (ξ ω) ≤ 17/16 := by
    linarith only [(abs_le.mp (b.scalar_abs (ξ ω)).1).2]
  exact (b.radius ht.trip (sm_y hy) hL ω).trans (max_le (by linarith only [hr])
    (by linarith only [mul_le_mul ha hd (norm_nonneg _) (by norm_num),(scale hL).1,hr]))

theorem sm_norm (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 0 ξ J)
    (hz : ∀ ω, a.Z ω = 0) (hG : x.Smoothing S Q G) (hy : x.Y = 0)
    (h22 : w.Eq22) (hL : 100 ≤ s.d.L) (hR : 100 ≤ R) (z : α × (ℝ × ℝ) × Ω) :
    ‖b.smPoint ξ G R z‖ ≤ ‖b.atPoint μ a ξ z.1‖ + 4*(R⁻¹)^120*s.d.r := by
  have hr := s.d.r_nn
  have hR' : 0 < R := by linarith only [hR]
  have hD : ‖x.D‖ ≤ s.d.r := by
    refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact (x.hD i).trans (mul_le_of_le_one_left hr (by norm_num))
  have h₀ : ‖x.origin‖ ≤ 2*s.d.r := by
    rw [origin,hy,add_zero]
    exact (norm_add_le _ _).trans (by
      have hw : ‖w.Dstar‖ ≤ s.d.r := w.feasible
      linarith only [hD,hw])
  have h₁ : ‖b.rawClip (ξ z.1)‖ ≤ 3*s.d.r := by
    have hh := b.box (ξ := ξ) ht.trip h22 (sm_y hy) hL z.1
    rw [b.atPoint_zero μ ξ hz] at hh
    have h := norm_sub_le (x.origin + b.rawClip (ξ z.1)) x.origin
    rw [add_sub_cancel_left] at h
    linarith only [h,hh,h₀]
  have h₂ : ‖G z.2.2‖ ≤ s.d.r := by
    refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact hG.bound _ _
  let δ := (R⁻¹)^120
  have he : 0 ≤ δ := by unfold δ; positivity
  have hu (v : Fin n → ℝ) (y : ℝ) (hy : |y| ≤ 1) :
      ‖(δ*y) • v‖ ≤ δ*‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right he hy) (norm_nonneg _)
  rw [smPoint,add_smul,one_smul,← add_assoc,b.atPoint_zero μ ξ hz]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl ((hu _ _ (xi_bound _)).trans
      (mul_le_mul_of_nonneg_left h₁ he))))
    ((hu _ _ (weight_le _)).trans (mul_le_mul_of_nonneg_left h₂ he))).trans_eq ?_)
  unfold δ
  ring

theorem sm_box (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 0 ξ J)
    (hz : ∀ ω, a.Z ω = 0) (hG : x.Smoothing S Q G) (hy : x.Y = 0)
    (h22 : w.Eq22) (hL : 100 ≤ s.d.L) (hR : 100 ≤ R) (z : α × (ℝ × ℝ) × Ω) :
    ‖b.smPoint ξ G R z‖ ≤ s.d.r := by
  have hR' : 1 ≤ R := by linarith only [hR]
  have he : (R⁻¹)^120 ≤ 1/100 := by
    rw [inv_pow,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hR.trans (le_self_pow₀ hR' (by decide)))
  refine (b.sm_norm ht hz hG hy h22 hL hR z).trans ?_
  linarith only [b.sm_margin ht hy h22 hL z.1,s.d.r_nn,mul_le_mul_of_nonneg_right he s.d.r_nn]

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. Energy of one coordinate after smoothing -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α} {G : Ω → Fin n → ℝ}
    {R : ℝ} (b : x.Blocks S U)

set_option maxHeartbeats 800000 in
theorem sm_energy_coord (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 0 ξ J)
    (hz : ∀ ω, a.Z ω = 0) (hG : x.Smoothing S Q G) (hy : x.Y = 0)
    (h22 : w.Eq22) (hL : 100 ≤ s.d.L) (hR : 100 ≤ R) (i : Fin n) :
    let ν := μ.prod ((unif.prod unif).prod Q)
    let X := fun z => b.smPoint ξ G R z i - x.origin i
    let Y := fun ω => b.rawClip (ξ ω) i
    Integrable (fun z => (X z)^2) ν ∧ Integrable (fun ω => (Y ω)^2) μ ∧
      (∫ z, X z ∂ν) = 0 ∧ (∫ z, (X z)^2 ∂ν) ≤
        9/8*(∫ ω, (Y ω)^2 ∂μ) + 1/80*(∫ g, (G g i)^2 ∂Q) := by
  intro ν X Y
  let V := (unif.prod unif).prod Q
  let δ := (R⁻¹)^120
  have hR' : 0 < R := by linarith only [hR]
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hd : δ ≤ 1/100 := by
    unfold δ
    rw [inv_pow,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hR.trans
      (le_self_pow₀ (by linarith only [hR]) (by norm_num)))
  have hr : Measurable Y := (measurable_pi_apply i).comp (b.rawClip_cont.measurable.comp ht.meas)
  have hw₂ : Integrable (fun ω => (Y ω)^2) μ := by
    have hh := box_integrable (μ:=μ) (b.atPoint_meas ht.trip ht.meas)
      (b.box (ξ:=ξ) ht.trip h22 (sm_y hy) hL)
      (fun z => (z i - x.origin i)^2) (by fun_prop)
    simpa only [b.atPoint_zero μ ξ hz,Pi.add_apply,add_sub_cancel_left] using hh
  have hw₁ := ((memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mpr hw₂).integrable
    (by norm_num)
  have hw₀ : (∫ ω, Y ω ∂μ) = 0 := by
    simpa only [Y,single_one_dotProduct] using (b.mean ht (Pi.single i 1)).1
  have hG₂ : Integrable (fun g => (G g i)^2) Q :=
    box_integrable hG.meas (smoothing_norm hG) (fun z => (z i)^2) (by fun_prop)
  obtain ⟨hf,hf₂,hf₀,hf'⟩ := smErr_moment (W:=fun g => G g i) hr hw₂
    (integrable_const (μ:=μ) (0:ℝ)) (integrable_const _) (by simp)
    ((measurable_pi_apply i).comp hG.meas) hG₂ (smoothing_coordinate hG i) hδ
    (by linarith only [hd])
  let f := smErr Y (fun _ => (0:ℝ)) (fun g => G g i) δ
  have hx (z) : X z = Y z.1 + f z := by
    simp only [X,Y,f,smErr,smPoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul,δ]
    ring
  have hm := (hw₂.comp_fst V).const_mul (11/10)
  have hn := hf₂.const_mul 11
  have hv (z) : (X z)^2 ≤ (11/10)*(Y z.1)^2 + 11*(f z)^2 := by
    rw [hx]
    linarith only [sq_nonneg (Y z.1-10*f z)]
  have hX : Measurable X := ((measurable_pi_apply i).comp
    (b.smPoint_meas ht.meas hG.meas)).sub measurable_const
  have hj := (hm.add hn).mono_nonneg (hX.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hv)
  refine ⟨hj,hw₂,?_,(integral_mono hj (hm.add hn) hv).trans ?_⟩
  · unfold ν
    simp_rw [hx]
    unfold f
    rw [integral_add (hw₁.comp_fst ((unif.prod unif).prod Q)) hf,integral_fun_fst Y,hw₀,hf₀]
    simp
  rw [integral_add' hm hn,integral_const_mul,integral_const_mul,
    integral_fun_fst (fun ω => (Y ω)^2),probReal_univ,one_smul]
  simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,integral_zero,
    mul_zero,zero_add] at hf'
  have h₂ : 0 ≤ ∫ ω, (Y ω)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h₃ : 0 ≤ ∫ g, (G g i)^2 ∂Q := integral_nonneg fun _ => sq_nonneg _
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ hd 2) (add_nonneg h₂ h₃)
  unfold V
  linarith only [hf',hh,h₂,h₃]

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. Energy before adding the independent smoothing variables -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α}
    {p : Params s.data} {K R : ℝ} (b : x.Blocks S U)

theorem raw_coordinate (i : Fin n) (h : x.Optimal S)
    (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (sc : p.Scale K R) (hθ : x.θ = p.θ) (hf : s.finalRange = false) :
    Integrable (fun ω => (b.rawClip (ξ ω) i)^2) μ ∧
    (∫ ω, (b.rawClip (ξ ω) i)^2 ∂μ) ≤ 5/4*(x.height-1)*S i i := by
  obtain ⟨h₀,g₀⟩ := ht.linear U i
  obtain ⟨h₁,g₁⟩ := b.coordinate_error i h ht sc hθ (.inr hf)
  have hi := (h₀.const_mul (6/5)).add (h₁.const_mul 6)
  have hp (ω : α) : (b.rawClip (ξ ω) i)^2 ≤
      6/5*(vector U (ξ ω) i)^2 + 6*(b.rawClip (ξ ω) i - vector U (ξ ω) i)^2 := by
    linarith only [sq_nonneg (6*vector U (ξ ω) i - 5*b.rawClip (ξ ω) i)]
  have hf' : Measurable (fun ω => (b.rawClip (ξ ω) i)^2) := by
    have := b.rawClip_cont.measurable.comp ht.meas
    exact ((measurable_pi_apply i).comp this).pow_const _
  have ih := hi.mono_nonneg hf'.aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ hp)
  refine ⟨ih,(integral_mono ih hi hp).trans ?_⟩
  rw [integral_add' (h₀.const_mul (6/5)) (h₁.const_mul 6),integral_const_mul,
    integral_const_mul,g₀,b.whole]
  have he : (R⁻¹)^250 ≤ 1/10000 := by
    rw [inv_pow,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by linarith only [pow_le_pow_left₀ (by norm_num) sc.scale_ge 2] : 10000 ≤ R^2)
        (pow_le_pow_right₀ (by linarith only [sc.scale_ge]) (by decide)))
  have hh : 0 ≤ S i i := by rw [← b.whole]; exact (factor_psd U).diag_nonneg
  linarith only [g₁,hh,mul_le_mul_of_nonneg_right he hh,
    mul_le_mul_of_nonneg_right x.height_bounds.1 hh]

theorem raw_energy (h : x.Optimal S)
    (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (sc : p.Scale K R) (hθ : x.θ = p.θ) (hf : s.finalRange = false) :
    (∫ ω, sqNorm (b.rawClip (ξ ω)) ∂μ) ≤ 5/4*(x.height-1)*S.trace := by
  have hw (i) := b.raw_coordinate i h ht sc hθ hf
  rw [show S.trace = ∑ i, S i i from rfl,mul_sum]
  unfold sqNorm
  rw [integral_finsetSum _ (fun i _ => (hw i).1)]
  exact sum_le_sum fun i _ => (hw i).2

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. Centered displacement and total energy after smoothing -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α} {G : Ω → Fin n → ℝ}
    {R : ℝ} (b : x.Blocks S U)

theorem sm_energy (h : x.Optimal S)
    (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 0 ξ J)
    (hz : ∀ ω, a.Z ω = 0) (hG : x.Smoothing S Q G) (hy : x.Y = 0)
    (h22 : w.Eq22) (hL : 100 ≤ s.d.L) (hR : 100 ≤ R)
    (he : (∫ ω, sqNorm (b.rawClip (ξ ω)) ∂μ) ≤ 5/4*(x.height-1)*S.trace) :
    (∀ i, (∫ z, b.smPoint ξ G R z i - x.origin i ∂μ.prod ((unif.prod unif).prod Q)) = 0) ∧
    (∫ z, sqNorm (b.smPoint ξ G R z - x.origin) ∂μ.prod ((unif.prod unif).prod Q)) ≤
      3/2*(x.height-1)*S.trace := by
  have hc := b.sm_energy_coord ht hz hG hy h22 hL hR
  refine ⟨fun i => (hc i).2.2.1,?_⟩
  have hi (i : Fin n) : Integrable (fun g => (G g i)^2) Q :=
    box_integrable hG.meas (smoothing_norm hG) (fun z => (z i)^2) (by fun_prop)
  have hg := hG.trace
  rw [integral_finsetSum _ (fun i _ => hi i)] at hg
  rw [show (∫ ω, sqNorm (b.rawClip (ξ ω)) ∂μ) =
    ∑ i, ∫ ω, (b.rawClip (ξ ω) i)^2 ∂μ from
      integral_finsetSum _ (fun i _ => (hc i).2.1)] at he
  simp only [sqNorm,Pi.sub_apply]
  rw [integral_finsetSum _ (fun i _ => (hc i).1)]
  refine (sum_le_sum (fun i (_ : i ∈ univ) => (hc i).2.2.2)).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  have hS := h.psd.trace_nonneg
  linarith only [he,hg,hS,mul_le_mul_of_nonneg_right x.height_bounds.1 hS]

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. Radial estimate on the phase-one product measure -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α} {G : Ω → Fin n → ℝ}
    {R : ℝ} (b : x.Blocks S U)


theorem before_full (i : Fin n)
    (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 j ξ J)
    (h22 : w.Eq22) (hY : ∀ i, |x.Y i| ≤ s.d.r/s.d.L^10) (hL : 100 ≤ s.d.L)
    (hr : 0 < s.d.r) (hfinal : s.data.finalRange = false) :
    (∫ ω, s.data.P (b.atPoint μ a ξ ω) ∂μ) ≤
      s.data.P w.Dstar + 512*s.q.B*x.θ + 3072*s.q.B*(1/s.d.L^10) := by
  have hi := radial_integrable (μ:=μ) (b.atPoint_meas ht.trip ht.meas)
    (b.box ht.trip h22 hY hL)
  obtain ⟨hj,hm⟩ := b.main_mean ht
  obtain ⟨hg,he⟩ := scalar_square i ht b.sa
  let d := ‖w.Dstar‖/s.d.r
  let A := 256*s.q.B*(2*max (d-3/4) 0*d)
  let B := 3072*s.q.B*(1/s.d.L^10)
  have h₁ : Integrable (fun ω => s.data.P w.Dstar + A*b.mainScalar (ξ ω)) μ :=
    (integrable_const _).add (hj.const_mul A)
  have h₂ : Integrable (fun ω => s.data.P w.Dstar + A*b.mainScalar (ξ ω) +
      (512*s.q.B)*(gaussian b.a (ξ ω))^2) μ := h₁.add (hg.const_mul _)
  have h₃ : Integrable (fun ω => s.data.P w.Dstar + A*b.mainScalar (ξ ω) +
      (512*s.q.B)*(gaussian b.a (ξ ω))^2 + B) μ := h₂.add (integrable_const _)
  refine (integral_mono hi h₃ (b.before_pointwise ht.trip hY hL hr hfinal)).trans ?_
  rw [integral_add h₂ (integrable_const _),integral_add h₁ (hg.const_mul _),
    integral_add (integrable_const _) (hj.const_mul _),integral_const_mul,integral_const_mul,
    he,hm,mul_zero,add_zero,integral_const,integral_const,probReal_univ,one_smul,one_smul]
  have hb := s.q.bn
  have hn : 0 ≤ x.θ := x.hθ
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hn (by linarith only [x.height_bounds.2])) (by positivity))) le_rfl



private theorem cut_perturb {v u δ : ℝ} (hδ : 0 ≤ δ)
    (hv : v ≤ 1) (hu : u ≤ 1) (he : v ≤ u+4*δ) :
    max (v-3/4) 0 ^ 2 ≤ max (u-3/4) 0 ^ 2 + 8*δ := by
  let A := max (v-3/4) 0
  let B := max (u-3/4) 0
  have h₁ : A ≤ B + 4*δ := max_le
    (by unfold B; linarith only [he,le_max_left (u-3/4) (0:ℝ)])
    (by unfold B; positivity)
  have h₂ : A+B ≤ 2 := add_le_add (max_le (by linarith only [hv]) zero_le_one)
    (max_le (by linarith only [hu]) zero_le_one) |>.trans_eq (by norm_num)
  have hn : 0 ≤ A+B := add_nonneg (le_max_right _ _) (le_max_right _ _)
  change A^2 ≤ B^2 + 8*δ
  linarith only [mul_le_mul_of_nonneg_right h₁ hn, mul_le_mul_of_nonneg_left h₂ hδ]

theorem sm_P (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 0 ξ J)
    (hz : ∀ ω, a.Z ω = 0) (hG : x.Smoothing S Q G) (hy : x.Y = 0)
    (h22 : w.Eq22) (hL : 100 ≤ s.d.L) (hR : 100 ≤ R) (hr : 0 < s.d.r)
    (hf : s.finalRange = false) (z : α × (ℝ × ℝ) × Ω) :
    s.data.P (b.smPoint ξ G R z) ≤ s.data.P (b.atPoint μ a ξ z.1) + 2048*s.q.B*(R⁻¹)^120 := by
  have hf' : s.data.finalRange = false := hf
  have hp : 0 < R := by linarith only [hR]
  have h₁ := (div_le_one hr).mpr (b.sm_box ht hz hG hy h22 hL hR z)
  have h₂ := (div_le_one hr).mpr (b.box (ξ := ξ) ht.trip h22 (sm_y hy) hL z.1)
  have h₃ := div_le_div_of_nonneg_right (b.sm_norm ht hz hG hy h22 hL hR z) hr.le
  rw [add_div,mul_div_cancel_right₀ _ hr.ne'] at h₃
  have h₄ := cut_perturb (by positivity) h₁ h₂ h₃
  rw [MoveData.P, MoveData.P,ite_eq_right (by simp [hf']),ite_eq_right (by simp [hf'])]
  change 256*s.q.B*max (‖b.smPoint ξ G R z‖/s.d.r-3/4) 0 ^ 2 ≤
    256*s.q.B*max (‖b.atPoint μ a ξ z.1‖/s.d.r-3/4) 0 ^ 2 + _
  linarith only [mul_le_mul_of_nonneg_left h₄ s.q.bn]

theorem sm_radial (i : Fin n) (ht : Tracks s.d U x.origin w.F₀ x.height μ a 0 0 ξ J)
    (hz : ∀ ω, a.Z ω = 0) (hG : x.Smoothing S Q G) (hy : x.Y = 0)
    (h22 : w.Eq22) (hL : 100 ≤ s.d.L) (hR : 100 ≤ R) (hr : 0 < s.d.r)
    (hf : s.finalRange = false) :
    (∫ z, s.data.P (b.smPoint ξ G R z) ∂μ.prod ((unif.prod unif).prod Q)) ≤
      s.data.P w.Dstar + 8192*s.q.B*(x.θ+1/s.d.L^6+1/R^15) := by
  let ν := (unif.prod unif).prod Q
  have hi := radial_integrable (μ:=μ) (b.atPoint_meas ht.trip ht.meas)
    (b.box ht.trip h22 (sm_y hy) hL)
  have hj := radial_integrable (μ:=μ.prod ν) (b.smPoint_meas ht.meas hG.meas)
    (b.sm_box ht hz hG hy h22 hL hR)
  have he := b.before_full i ht h22 (sm_y hy) hL hr hf
  refine (integral_mono hj ((hi.comp_fst ν).add (integrable_const _))
    (b.sm_P ht hz hG hy h22 hL hR hr hf)).trans ?_
  rw [integral_add' (hi.comp_fst ν) (integrable_const _),
    integral_fun_fst (fun ω => s.data.P (b.atPoint μ a ξ ω)),
    integral_const,probReal_univ,one_smul,probReal_univ,one_smul]
  have hR' : 1 ≤ R := by linarith only [hR]
  have hl := zero_lt_one.trans_le s.d.L_ge
  have h₁ : 1/s.d.L^10 ≤ 1/s.d.L^6 := one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ s.d.L_ge (by decide))
  have h₂ : (R⁻¹)^120 ≤ 1/R^15 := by
    rw [inv_pow,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR' (by decide))
  have hb := s.q.bn
  linarith only [he,mul_le_mul_of_nonneg_left h₁ hb,mul_le_mul_of_nonneg_left h₂ hb,
    mul_nonneg hb x.hθ,show 0 ≤ s.q.B*(1/s.d.L^6) by positivity,show 0 ≤ s.q.B*(1/R^15) by positivity]

end Slicing.Paper.Height.Input.Blocks
end
end

@[expose] public section

/-! # §5.1. Both exits in the early stages -/
noncomputable section
namespace Slicing.Paper.Height.Input
open scoped Classical
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : α → Fin n → ℝ} {y : α → ℝ} {R : ℝ}

structure EarlyLaw (x : Input w) (S : Cov n) (μ : Measure α)
    (y : α → ℝ) (Z : α → Fin n → ℝ) (R : ℝ) : Prop where
  my : Measurable y
  boundary : ∀ᵐ ω ∂μ, y ω = 0 ∨ y ω = x.height
  upper : μ.real {ω | y ω = x.height} = 1/x.height
  mz : Measurable Z
  box : ∀ ω, ‖Z ω‖ ≤ s.d.r
  center : ∀ i, (∫ ω, Z ω i - x.origin i ∂μ) = 0
  energy : (∫ ω, sqNorm (Z ω - x.origin) ∂μ) ≤ 3/2*(x.height-1)*S.trace
  log : s.d.Fx x.origin S ≤ (∫ ω, s.d.Fx (Z ω) ((y ω)^2 • S) ∂μ) +
    (∑ i, x.rho S i)/R^15

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. The complete smoothed terminal law in phase one -/
noncomputable section
namespace Slicing.Paper.Height.Input.Blocks
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k t r j : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t}
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a : History α n r} {ξ : α → Fin t → ℝ} {J : α → α} {G : Ω → Fin n → ℝ}
    {p : Params s.data} {K R : ℝ} (b : x.Blocks S U)


variable (d : Driver μ)

set_option maxHeartbeats 1000000 in
theorem early_law (h : x.Optimal S) (i₀ : Fin n) {ξ : (firstRun x U d).α → Fin t → ℝ}
    {J : (firstRun x U d).α → (firstRun x U d).α}
    (ht : Tracks s.d U x.origin w.F₀ x.height (firstRun x U d).μ (firstRun x U d).a 0 0 ξ J)
    (hG : x.Smoothing S Q G) (hy : x.Y = 0)
    (h22 : w.Eq22) (hL : 100 ≤ s.d.L) (hf : s.finalRange = false)
    (sc : p.Scale K R) (hθ : x.θ = p.θ) (hc : x.c = p.c) :
    x.EarlyLaw S ((firstRun x U d).μ.prod ((unif.prod unif).prod Q))
      (fun z => (firstRun x U d).a.y z.1) (b.smPoint ξ G R) R := by
  obtain ⟨hcent,he⟩ := b.sm_energy h ht (first_zero x U d) hG hy h22 hL sc.scale_ge
    (b.raw_energy h ht sc hθ hf)
  have hv := first_valid (U:=U) d h
  refine ⟨(firstRun x U d).my.comp measurable_fst,Measure.quasiMeasurePreserving_fst.ae (firstRun x U d).boundary,?_,
    b.smPoint_meas ht.meas hG.meas,
    b.sm_box ht (first_zero x U d) hG hy h22 hL sc.scale_ge,hcent,he,
    b.sm_log d h i₀ ht hG sc hθ hc⟩
  have he := hv.terminal_upper (by linarith only [x.height_bounds.1])
  have hm := measurableSet_eq_fun (firstRun x U d).my (measurable_const (a := x.height))
  exact (measurePreserving_fst.measureReal_preimage hm.nullMeasurableSet).trans he

end Slicing.Paper.Height.Input.Blocks

namespace Slicing.Paper.Height.Input.Optimal
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {p : Params s.data} {K R : ℝ}

set_option maxHeartbeats 1000000 in
theorem early_exists (h : x.Optimal S) (hf : s.finalRange = false)
    (hθ : x.θ = p.θ) (hc : x.c = p.c) (sc : p.Scale K R)
    (hy : x.Y=0) (h22 : w.Eq22) (hL : 100 ≤ s.d.L) (i₀ : Fin n) :
    ∃ (α : Type) (_ : MeasurableSpace α) (μ : Measure α), IsProbabilityMeasure μ ∧
      ∃ (Z : α → Fin n → ℝ) (y : α → ℝ), x.EarlyLaw S μ y Z R ∧
        (∫ ω, s.data.P (Z ω) ∂μ) ≤ s.data.P w.Dstar + 8192*s.q.B*(x.θ+1/s.d.L^6+1/R^15) := by
  obtain ⟨Ω,mo,M,prob,⟨d⟩⟩ := exists_driver
  obtain ⟨U,⟨b⟩⟩ := h.blocks
  obtain ⟨G,hG⟩ := h.smoothing hf hy sc
  let q := Blocks.firstRun x U d
  obtain ⟨ξ,J,ht⟩ := q.trip.tracks
  have hr : 0 < s.d.r := by
    change 0 < s.data.d.r
    rw [p.hr]
    have := p.drad_pos
    have := p.hΛ
    have := s.data.d.p_pos
    positivity
  have hu := b.early_law d h i₀ ht hG hy h22 hL hf sc hθ hc
  have hv := b.sm_radial i₀ ht (Blocks.first_zero x U d) hG hy h22 hL sc.scale_ge hr hf
  exact ⟨_,_,_,inferInstance,_,_,hu,hv⟩

end Slicing.Paper.Height.Input.Optimal
end
end

@[expose] public section

/-! # §5.1. The phase-one loss fits in the spare quadratic and trace terms -/
noncomputable section
namespace Slicing.Paper.Height.Input
open scoped Classical
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : α → Fin n → ℝ} {y : α → ℝ} {R : ℝ}


private theorem loss_coeff {a C : ℝ} (hR : 100 ≤ R) (ha : 1/R ≤ a) (hC : C ≤ R^3) :
    C/R^15 ≤ a^2/1000 := by
  have hp : 0 < R := by linarith only [hR]
  have hr : 1000 ≤ R^10 := le_trans
    (by linarith only [pow_le_pow_left₀ (by norm_num) hR 2] : 1000 ≤ R^2)
    (pow_le_pow_right₀ (by linarith only [hR]) (by norm_num))
  refine (div_le_div_of_nonneg_right hC (by positivity : 0 ≤ R^15)).trans <|
    le_trans ?_ (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 2)
      (by norm_num : (0:ℝ) ≤ 1000))
  field_simp
  linarith only [hr]

theorem Optimal.early_error {C d : ℝ} (h : x.Optimal S)
    (hr : s.q.Rows s.rows s.c₁ C d) (hd : 0 ≤ d)
    (he : (s.d.E.card:ℝ) ≤ s.q.B) (h22 : w.Eq22)
    (hR : 100 ≤ R) (ha : 1/R ≤ s.d.a) (hC : 1+C+3*C*d ≤ R^3) :
    (∑ i, x.rho S i)/R^15 ≤ s.d.a*s.q.B +
      1/100*s.d.a*s.d.p*(sqNorm (x.D+x.Y)+S.trace) := by
  have hp := s.d.p_pos
  have hb := s.q.bn
  have ht := h.psd.trace_nonneg
  have h₀ : 0 < s.d.a := x.ha
  have h₁ : s.d.a ≤ 1 := le_trans x.ha' (by norm_num)
  have hB := s.B'_nonneg (x.D+x.Y) h.psd
  have hw : w.E*s.d.a ≤ 2*s.q.B := (le_div_iff₀ h₀).mp h22.1
  have hl : 0 < R := by linarith only [hR]
  have hu := mul_le_mul_of_nonneg_right (loss_coeff hR ha hC)
    (add_nonneg w.energy_nn hB)
  refine (div_le_div_of_nonneg_right (h.rho_bound hr hd he)
    (by positivity : 0 ≤ R^15)).trans ?_
  rw [div_mul_eq_mul_div] at hu
  refine hu.trans ?_
  have hc : 0 ≤ sqNorm (x.D+x.Y) := sum_nonneg fun _ _ => sq_nonneg _
  have hh := mul_le_of_le_one_right h₀.le h₁
  change s.d.a^2/1000*(w.E+(s.q.B+s.d.p*sqNorm (x.D+x.Y)+s.d.p*S.trace)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hw h₀.le,mul_le_mul_of_nonneg_right hh hb,
    mul_nonneg h₀.le hb,mul_le_mul_of_nonneg_right hh (mul_nonneg hp.le (add_nonneg hc ht)),
    mul_nonneg (mul_nonneg h₀.le hp.le) (add_nonneg hc ht)]

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. The cap and the common term of (27) before activation -/
noncomputable section
namespace Slicing.Paper.Height.Input
open scoped Classical
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : α → Fin n → ℝ} {y : α → ℝ} {R : ℝ}


theorem early_eq23 (a : EarlyInput s) (w : Move s.data) :
    w.Eq23 s.earlyGamma (fun _ _ => 0) := by
  rw [MaxInput.earlyGamma]
  split
  next h => exact (a.initial h).eq23 w
  next h =>
    obtain ⟨⟨C,d,b⟩,_⟩ := a.ordinary h
    intro Z T hz
    linarith only [b.eq23 w Z T hz,s.d.gap_nonneg hz]

theorem Optimal.early_cap (h : x.Optimal S) :
    (x.height^2 • S).PosSemidef ∧ ∀ i, (x.height^2 • S) i i ≤ s.d.Γ/s.d.p^2 := by
  refine ⟨h.psd.smul (sq_nonneg _), fun i => ?_⟩
  have hp := s.d.p_pos
  have hm : 0 < x.height := lt_of_lt_of_le (by norm_num) x.height_bounds.1
  change x.height^2 * S i i ≤ _
  refine (mul_le_mul_of_nonneg_left (h.upper i) (sq_nonneg _)).trans ?_
  change x.height^2*((1-s.d.a)*s.d.Γ/(x.height*s.d.p)^2) ≤ _
  field_simp
  linarith only [mul_nonneg (show 0 ≤ s.d.a from x.ha.le) (show 0 ≤ s.d.Γ from x.hΓ.le)]

def upperValue (x : Input w) (S : Cov n) :=
  s.earlyGamma - s.d.a*w.E/40 + s.d.p*x.height^2*S.trace

namespace EarlyLaw
variable (a : EarlyLaw x S μ y Z R)
include a
theorem both (e : EarlyInput s) (h : x.Optimal S) :
    ∀ᵐ ω ∂μ, s.d.Fx (Z ω) ((y ω)^2 • S) ≤
      commonExit w (Z ω) 0 + s.data.P (Z ω) +
      {z | y z = x.height}.indicator (fun _ => x.upperValue S) ω := by
  have hm : 0 < x.height := lt_of_lt_of_le (by norm_num) x.height_bounds.1
  have hap : 0 ≤ s.d.a*s.d.p := mul_nonneg x.ha.le s.d.p_pos.le
  filter_upwards [a.boundary] with ω hy
  rcases hy with h₀ | h₁
  · have he := w.maximal (Z ω) (a.box ω)
    change s.d.Fx (Z ω) 0 - s.d.A (Z ω) - 3/2*s.d.a*s.d.p*(∑ i,(Z ω i)^2) -
      s.data.P (Z ω) - s.Phi (s.x+Z ω) - s.Pi (s.x+Z ω) ≤ w.Astar at he
    rw [s.Phi_early e.before,s.Pi_before e.before_final] at he
    rw [Set.indicator_of_notMem (show ω ∉ {z | y z = x.height} from
      fun h' => hm.ne (h₀.symm.trans h')), h₀,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_smul,commonExit,trace_zero,sqNorm,sqNorm]
    linarith only [he,mul_nonneg hap
      (sum_nonneg (s:=univ) (fun i _ => sq_nonneg ((Z ω-w.Dstar) i)))]
  · have he := early_eq23 e w (Z ω) (x.height^2 • S) ⟨a.box ω,h.early_cap⟩
    have hq := mul_le_mul_of_nonneg_left (top_quad w.Dstar (Z ω)) hap
    rw [Set.indicator_of_mem (show ω ∈ {z | y z = x.height} from h₁),h₁,
      commonExit,upperValue,Move.E,trace_zero]
    simp only [show s.data.d.a = s.d.a from rfl,show s.data.d.p = s.d.p from rfl,
      show s.data.d.A = s.d.A from rfl,show s.data.d.Fx = s.d.Fx from rfl,sqNorm,
      trace_smul,smul_eq_mul] at he hq ⊢
    linarith only [he,hq,Blocks.radial_nonneg s (Z ω)]

end EarlyLaw
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1. Integrating both inequalities without jumps -/
noncomputable section
namespace Slicing.Paper.Height.Input
open scoped Classical
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : α → Fin n → ℝ} {y : α → ℝ} {R : ℝ}


namespace EarlyLaw
variable (a : EarlyLaw x S μ y Z R)
include a

theorem integrable (h : x.Optimal S) :
    Integrable (fun ω => s.d.Fx (Z ω) ((y ω)^2 • S)) μ := by
  have hs := h.early_cap.1
  have hh : 0 < x.height := lt_of_lt_of_le (by norm_num) x.height_bounds.1
  have he : Continuous (fun z => s.d.Fx z (x.height^2 • S)) := by
    have hp := s.d.eps_pos
    unfold LogData.Fx
    refine continuous_finsetSum _ fun j _ => Continuous.log ?_ ?_
    · unfold dotProduct
      fun_prop
    · intro z
      have hq := quad_nn hs (s.d.v j)
      positivity
  have h₀ := box_integrable (μ:=μ) a.mz a.box _ s.d.continuous_Fx_zero
  have h₁ := box_integrable (μ:=μ) a.mz a.box _ he
  refine ((h₀.indicator (measurableSet_eq_fun a.my (measurable_const (a:=0)))).add
    (h₁.indicator (measurableSet_eq_fun a.my (measurable_const (a:=x.height))))).congr ?_
  filter_upwards [a.boundary] with ω hω
  rcases hω with h₀|h₁
  · simp [Set.indicator,h₀,hh.ne]
  · simp [Set.indicator,h₁,hh.ne']

theorem common :
    Integrable (fun ω => commonExit w (Z ω) 0) μ ∧
    (∫ ω, commonExit w (Z ω) 0 ∂μ) =
      s.d.Fx w.Dstar 0 + w.Az (x.D+x.Y) +
      (3/2+1/38)*s.d.a*s.d.p*(sqNorm (x.D+x.Y)+(∫ ω, sqNorm (Z ω-x.origin) ∂μ)) -
      s.data.P w.Dstar - s.Phi w.z - s.Pi w.z := by
  have ha : Integrable (fun ω => s.d.A (Z ω)) μ :=
    box_integrable a.mz a.box s.d.A s.d.A.continuous_of_finiteDimensional
  have hq : Integrable (fun ω => sqNorm (Z ω)) μ :=
    box_integrable a.mz a.box sqNorm (by unfold sqNorm; fun_prop)
  have hd : Integrable (fun ω => sqNorm (Z ω-w.Dstar)) μ :=
    box_integrable a.mz a.box (fun z => sqNorm (z-w.Dstar)) (by unfold sqNorm; fun_prop)
  have iq := hq.const_mul (3/2*s.d.a*s.d.p)
  have id' := hd.const_mul (1/38*s.d.a*s.d.p)
  have ia := (integrable_const w.Astar).add ha
  refine ⟨(((ia.add iq).add id').add (integrable_const _)),?_⟩
  have h₁ := sq_mean a.mz a.box a.center 0
  simp only [sub_zero] at h₁
  have h₂ := sq_mean a.mz a.box a.center w.Dstar
  have h₃ : x.origin - w.Dstar = x.D+x.Y := by rw [origin,add_sub_cancel_left]
  rw [h₃] at h₂
  unfold commonExit
  simp only [trace_zero,mul_zero,add_zero]
  have ie := integral_add' (ia.add iq) id'
  rw [
    integral_add' ia iq,integral_add' (integrable_const w.Astar) ha,
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,
    linear_mean a.mz a.box a.center s.d.A,h₁,h₂] at ie
  simp only [Pi.add_apply] at ie
  rw [ie]
  have hx : sqNorm x.origin = sqNorm w.Dstar + 2*(w.Dstar ⬝ᵥ (x.D+x.Y)) + sqNorm (x.D+x.Y) := sqNorm_add _ _
  rw [hx,show s.d.A x.origin = s.d.A w.Dstar + s.d.A (x.D+x.Y) from map_add _ _ _]
  have he : w.Astar = s.d.Fx w.Dstar 0 - s.d.A w.Dstar -
      3/2*s.d.a*s.d.p*sqNorm w.Dstar - s.data.P w.Dstar - s.Phi w.z - s.Pi w.z := rfl
  have he' : w.Az (x.D+x.Y) = s.d.A (x.D+x.Y) +
      3*s.d.a*s.d.p*(w.Dstar ⬝ᵥ (x.D+x.Y)) := rfl
  rw [he,he']
  ring

set_option maxHeartbeats 900000 in
theorem integrated (h : x.Optimal S) (e : EarlyInput s)
    (hr : (∫ ω, s.data.P (Z ω) ∂μ) ≤
      s.data.P w.Dstar + 8192*s.q.B*(x.θ+1/s.d.L^6+1/R^15)) :
    s.d.Fx x.origin S ≤ s.d.Fx w.Dstar 0 + w.Az (x.D+x.Y) +
      (3/2+1/38)*s.d.a*s.d.p*(sqNorm (x.D+x.Y)+3/2*(x.height-1)*S.trace) +
      8192*s.q.B*(x.θ+1/s.d.L^6+1/R^15) +
      (s.earlyGamma/x.height - s.d.a*w.E/(40*x.height) + s.d.p*x.height*S.trace) +
      (∑ i, x.rho S i)/R^15 := by
  obtain ⟨ic,hc⟩ := a.common
  have hi := radial_integrable (μ:=μ) (s:=s) a.mz a.box
  have hu : MeasurableSet {ω | y ω = x.height} := measurableSet_eq_fun a.my measurable_const
  have iu := (integrable_const (μ:=μ) (x.upperValue S)).indicator hu
  have hb := integral_mono_ae (a.integrable h) ((ic.add hi).add iu) (a.both e h)
  rw [integral_add' (ic.add hi) iu,integral_add' ic hi,integral_indicator hu,
    setIntegral_const,smul_eq_mul,a.upper,hc,s.Phi_early e.before,s.Pi_before e.before_final] at hb
  have h₀ : 1/x.height*x.upperValue S =
      s.earlyGamma/x.height - s.d.a*w.E/(40*x.height) + s.d.p*x.height*S.trace := by
    have hh : 0 < x.height := lt_of_lt_of_le (by norm_num) x.height_bounds.1
    unfold upperValue
    field_simp
  rw [h₀] at hb
  have hp : 0 ≤ (3/2+1/38)*s.d.a*s.d.p :=
    mul_nonneg (mul_nonneg (by norm_num) x.ha.le) s.d.p_pos.le
  linarith only [hb,a.log,hr,mul_le_mul_of_nonneg_left a.energy hp]

end EarlyLaw
end Slicing.Paper.Height.Input
end
end

@[expose] public section

noncomputable section
namespace Slicing.Paper.Height.Input
open scoped Classical
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : α → Fin n → ℝ} {y : α → ℝ} {R : ℝ}


set_option maxHeartbeats 1600000 in
theorem EarlyLaw.estimate {C d : ℝ} (a : EarlyLaw x S μ y Z R)
    (e : EarlyInput s) (h : x.Optimal S)
    (hr : s.q.Rows s.rows s.c₁ C d) (hd : 0 ≤ d) (h22 : w.Eq22)
    (hR : 100 ≤ R) (ha : 1/R ≤ s.d.a) (hC : 1+C+3*C*d ≤ R^3)
    (hp : (∫ ω, s.data.P (Z ω) ∂μ) ≤
      s.data.P w.Dstar + 8192*s.q.B*(x.θ+1/s.d.L^6+1/R^15)) :
    x.ExitEstimate (s.earlyGamma/x.height +
      8193*(s.q.B/s.d.L^6+x.θ*s.q.B+s.d.a*s.q.B)) := by
  have hm := x.height_bounds
  have h₀ := a.integrated h e hp
  have h₁ := h.early_error hr hd e.exceptions h22 hR ha hC
  have h₂ := h.comparison
  rw [x.opt_eq,x.opt_eq] at h₂
  have h₃ := add_nonneg h.derivative_nn
    (sum_nonneg (s:=univ) (fun i _ => f₀_nonneg (h.ratio_positive i)))
  have h₄ : 0 ≤ s.d.a*s.d.p := mul_nonneg x.ha.le s.d.p_pos.le
  have h₅ := mul_nonneg h₄ h.psd.trace_nonneg
  have h₆ := mul_nonneg h₄ (show 0 ≤ sqNorm (x.D+x.Y) from sum_nonneg fun _ _ => sq_nonneg _)
  have hL := zero_lt_one.trans_le s.d.L_ge
  have hb := s.q.bn
  have hu : 1/R^15 ≤ s.d.a := (one_div_le_one_div_of_le
    (by linarith only [hR] : 0 < R)
    (le_self_pow₀ (by linarith only [hR]) (by norm_num : (15:ℕ) ≠ 0))).trans ha
  have hz : w.Pstar = 0 := ite_eq_right (by rw [show s.data.finalRange = false from e.before_final];decide)
  unfold ExitEstimate
  rw [hz,s.Phi_early e.before,s.Pi_before e.before_final]
  unfold origin at h₀
  unfold price at h₂ ⊢
  simp only [show s.data.d.a = s.d.a from rfl, show s.data.d.p = s.d.p from rfl,
    show s.data.d.Fx = s.d.Fx from rfl,sqNorm] at h₀ h₁ h₂ h₆ ⊢
  rw [show s.q.B/s.d.L^6 = s.q.B*(1/s.d.L^6) by ring]
  linarith only [h₀,h₁,h₂,h₃,h₅,h₆,mul_le_mul_of_nonneg_right hm.2.le h₅,
    mul_le_mul_of_nonneg_left hu hb,mul_nonneg hb (div_nonneg zero_le_one (pow_nonneg hL.le 6)),
    mul_nonneg x.hθ hb]

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §§5–6. An early transition with the exit bound proved for every outgoing test -/
noncomputable section
namespace Slicing.Paper.EarlyStep
open Finset Slicing.Paper.Height Slicing.Paper.Height.Input Signing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {P : Height.Params s.data} {b : RowWidths N} {ε G K C : ℝ}
  (a : EarlyStep P b ε G)

include a in
theorem exit (i₀ : Fin n) (hK : 100 ≤ K)
    (hsmall : 10^8*(Real.log K+1)*Real.sqrt P.cR ≤ 1)
    (hC : 1+4*a.C ≤ K) (hL : K ≤ s.d.L) (w : Move s.data) :
    Exit P w 8193 := by
  intro x hy hθ
  obtain ⟨sc,ha,hc,hl⟩ := a.clip_scale hK hsmall hC hL
  let x' : Input w := { x with c := P.c, hc := P.hc, hcr := P.c_reserve a.scheduled }
  obtain ⟨S,h⟩ := x'.attained
  have h22 := a.start.eq22 w P
  obtain ⟨α,m,μ,prob,Z,y,law,hp⟩ :=
    h.early_exists a.start.before_final hθ rfl sc hy h22 hl i₀
  have hd : 0 ≤ (if a.one then P.drad else 1) := by
    split
    · exact P.drad_pos.le
    · exact zero_le_one
  exact ⟨_,law.estimate a.start h a.rows hd h22 sc.scale_ge ha hc hp,le_rfl⟩

theorem eq16 (i₀ : Fin n) (hK : 100 ≤ K)
    (hsmall : 10^8*(Real.log K+1)*Real.sqrt P.cR ≤ 1)
    (hc : 1+4*a.C ≤ K) (hL : K ≤ s.d.L) (hC : 24583 ≤ C)
    (o : OrderData N n k) (next : NextRates P) (w : Move s.data)
    (hsize : a.deletedBound w < a.face.card) :
    ∃ z : a.Result w o next C, z.f.Eq16 o b.D C (1/200) := by
  obtain ⟨z⟩ := a.budget w o next hsize (by norm_num : (0:ℝ) ≤ 8193)
    (by linarith only [hC]) (a.exit i₀ hK hsmall hc hL w)
  exact ⟨z,z.eq16⟩

end Slicing.Paper.EarlyStep
end
end

@[expose] public section

/-! # §§5–7. The initial comparison and first early step -/
noncomputable section
namespace Slicing.Paper.Family.Seed.Plan
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} (p : Plan f z) (u : f.Seed z)

theorem initial : (p.input u).Initial := by
  refine ⟨p.before,rfl,?_,by change (0:ℝ) < 1/9; norm_num,
    by change (0:ℝ) < 1/100; norm_num,le_rfl,p.budget_pos,?_⟩
  · change p.cR*f.initialPrice^2/f.initialPrice^2 ≤ ((1:ℝ)/9)^2
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 p.positive.ne')]
    linarith only [p.radius]
  · exact mul_le_mul_of_nonneg_right p.budget (Nat.cast_nonneg _)

theorem early : EarlyInput (p.input u) :=
  ⟨p.before,fun _ => p.initial u,fun h => (h rfl).elim,p.cf_bound,p.budget_pos⟩

def params : Height.Params (p.input u).data where
  drad := 1
  α := p.α
  cR := p.cR
  c := p.c
  hd := le_rfl
  hα := p.hα
  hα' := p.hα'
  hR := by linarith only [p.hα,p.hα']
  hc := p.hc
  hc' := p.hc'
  hΛ := p.positive
  hr := by
    change (1:ℝ)/9 = 1*f.initialPrice/(9*f.initialPrice)
    have := p.positive
    field_simp
  hΓ := .inl rfl
  ha := (p.initial u).ha
  ha' := le_rfl
  ht := f.logs
  hl := by change 2 ≤ L f.n; linarith only [p.large]
  final h := by
    change (p.input u).finalRange = true at h
    rw [(p.early u).before_final] at h
    contradiction

theorem rows : (p.input u).q.Rows (p.input u).rows p.c₁ p.C 1 := by
  have hc : 0 < p.C := by linarith only [p.frame]
  refine ⟨⟨p.hc₁,hc⟩,fun i => i.elim,fun i => i.elim,∅,?_,?_⟩
  · rw [card_empty,Nat.cast_zero]
    exact mul_nonneg hc.le p.groups.bn
  · intro v
    change (∑ j ∈ p.groups.ordinary \ ∅, _) ≤ _
    rw [p.ordinary,empty_sdiff,sum_empty]
    exact mul_nonneg (mul_nonneg (mul_nonneg hc.le zero_le_one) p.groups.pp.le)
      (sum_nonneg fun _ _ => sq_nonneg _)

def first (out : RowStage) (last : Bool) : EarlyStep (p.params u) z p.ε p.G where
  start := p.early u
  tune := p.tune
  face := univ \ u.x.fixed
  dense j i hi := u.x.free_nonzero u.target j i (mem_sdiff.mp hi).2
  padded j i hi := u.x.fixed_zero u.target j i (by simpa using hi)
  slope _ _ := rfl
  inside i hi := u.x.inside i (mem_sdiff.mp hi).2
  unit := u.x.unit u.target
  nle := le_rfl
  kle := f.le
  e := p.exceptions u
  matchesIn := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  incoming := .first
  outgoing := out
  one := true
  last := last
  C := p.C
  rows := p.rows u
  cap := u.caps p.ordinary rfl p.large p.C
  stages := .inl rfl
  phase := by
    rw [ite_eq_left rfl]
    exact ⟨0,(phaseOneA_zero f.logs).symm,
      (phaseOneD_zero (by linarith only [f.logs] : 1 ≤ T f.n)).symm⟩
  gamma := rfl
  plateau := rfl
  radius := by change (1:ℝ)/9 ≤ 2/5; norm_num
  lambda := by
    change Slicing.Paper.price f.n z.D ≤ f.initialPrice
    rw [p.dimension]; exact le_rfl
  price := p.price
  price' := by
    have hn : 1 ≤ (f.n:ℝ) := by exact_mod_cast (show 1 ≤ f.n from lt_of_lt_of_le f.pos f.le)
    exact p.top.trans (one_le_pow₀ hn)
  eps := rfl
  initial _ := by
    change (u.deferred.card:ℝ) ≤ p.G*f.k/T f.n^3
    refine (le_div_iff₀ (pow_pos (by linarith only [f.logs]) 3)).mpr (u.count.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith only [p.frame,p.bound]) (Nat.cast_nonneg _)
  cp := p.hcp
  c₁ := p.gap
  cR := p.radius
  alpha := p.alpha
  cf := p.cf
  ch := p.ch
  frame := p.frame
  bound := p.bound
  cuts := p.cuts
  falls := p.falls
  small := p.small

end Slicing.Paper.Family.Seed.Plan
end
end

@[expose] public section

/-! # §§7,12–13. The same coordinate inequality starts and restarts. -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper
open Finset Signing
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {P : Height.Params s.data} {b : RowWidths N} {ε G C Λ : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}

namespace EarlyStep
variable {A X Y : ℝ} {z : a.Result w o next C}

theorem Within.pins {m : ℝ} (h : Within s b m A X) (hm : 0 ≤ m) (ha : 0 ≤ A) :
    X*Paper.price N b.D^2 ≤ 2*A*scale s := by
  have hp := s.q.pp
  have hu := mul_le_mul_of_nonneg_left (show s.residual ≤ scale s from s.residual_le) ha
  unfold Within account at h
  linarith only [h,hu,mul_nonneg (s.q.ordinaryMass_nn s.rows) (massCoeff_nn b),
    show 0 ≤ 2*m*s.q.p*s.d.ed by positivity]

theorem Within.mass {m : ℝ} (h : Within s b m A X) (hm : 0 ≤ m) (ha : 0 ≤ A) (hx : 0 ≤ X) :
    s.q.ordinaryMass s.rows ≤ 2*A*scale s*(b.cw*b.ce)^2*T N^2 := by
  have hp := s.q.pp
  have hu := mul_le_mul_of_nonneg_left (show s.residual ≤ scale s from s.residual_le) ha
  have ht := s.q.tp
  have hc := b.hw
  have he := b.he
  have hh : s.q.ordinaryMass s.rows*massCoeff b ≤ 2*A*scale s := by
    unfold Within account at h
    linarith only [h,hu,mul_nonneg hx (sq_nonneg (Paper.price N b.D)),
      show 0 ≤ 2*m*s.q.p*s.d.ed by positivity]
  rw [massCoeff,← div_eq_mul_one_div,div_le_iff₀ (by positivity),←mul_assoc] at hh
  exact hh

namespace Result

theorem Continue.within (p : z.Continue) (h : a.Bounds A) (hc : 1 ≤ C)
    (he : a.outgoing.early) (hl : a.last = false)
    (hx : Within s b a.weight A X) (hy : Y ≤ X+z.u.J.card) :
    Within p.input b a.weight A Y := by
  unfold Within account
  rw [p.ordinaryMass]
  exact z.within_next p.wait h hc he hl hx hy

theorem Restart.within {second : Bool} (r : z.Restart second) (h : a.Bounds A)
    (hx : Within s b a.weight A X) (hy : Y ≤ X+z.u.J.card) (hy' : 0 ≤ Y) :
    Within r.input b a.weight A Y := by
  have he : a.outgoing.early := by rw [r.stage]; split <;> simp [RowStage.early]
  have h₁ := (z.next_account r.wait h.toControl he hy).trans (h.short w hx)
  have hj := zero_lt_one.trans_le b.hj
  have h₂ : account r.input b a.weight Y ≤ b.J*account (z.nextInput r.wait) b a.weight Y := by
    rw [account,r.ordinaryMass,r.price,account,
      show (z.nextInput r.wait).q.p = 2*s.q.p from z.u.groups_price _,
      show r.input.d.ed = (z.nextInput r.wait).d.ed from rfl]
    have hn := (z.nextInput r.wait).q.ordinaryMass_nn (z.nextInput r.wait).rows
    linarith only [le_mul_of_one_le_left (add_nonneg (mul_nonneg hy' (sq_nonneg (Paper.price N b.D)))
      (mul_nonneg hn (massCoeff_nn b))) b.hj]
  have hs : scale s ≤ scale (z.nextInput r.wait) := z.next_product r.wait
  have hh : scale r.input = 2000000000*b.J*scale (z.nextInput r.wait) := by
    rw [scale,r.price,r.budget,scale,z.next_budget,show (z.nextInput r.wait).q.p = 2*s.q.p
      from z.u.groups_price _]
    ring
  have hu := h.positive
  refine (h₂.trans (mul_le_mul_of_nonneg_left h₁ hj.le)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (MaxInput.residual_nn (s:=r.input) (.inr r.beta))) hu.le)
  rw [hh]
  linarith only [mul_le_mul_of_nonneg_left hs (mul_pos hu hj).le,
    mul_nonneg (mul_pos hu hj).le (scale_nn s)]

end Result
end EarlyStep

open EarlyStep
namespace Family.Seed.Plan
variable {f : Family} {b : RowWidths f.n} (p : Family.Seed.Plan f b) (u : f.Seed b)
  {m A : ℝ}

theorem hasBudget : (p.input u).HasBudget :=
  .inl ⟨rfl,p.C₀,by linarith only [p.budget],rfl⟩

theorem within (hm : 0 ≤ m) (h : Family.openingFactor b + 2*m ≤ A) (hA : 0 ≤ A) :
    Within (p.input u) b m A u.x.fixed.card := by
  have hp := p.positive
  have hd : (u.deferred.card:ℝ) ≤ f.k := by
    exact_mod_cast (card_le_univ u.deferred).trans (Fintype.card_fin f.k).le
  have hz : (p.input u).q.ordinaryMass (p.input u).rows = 0 := by
    unfold Groups.ordinaryMass
    simp only [show (p.input u).q.ordinary = ∅ from p.ordinary,sum_empty,sum_const_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (MaxInput.residual_nn (p.hasBudget u))) hA)
  rw [account,hz,zero_mul,add_zero,p.dimension]
  change (u.x.fixed.card:ℝ)*f.initialPrice^2 + 2*m*f.initialPrice*u.deferred.card ≤
    A*(f.initialPrice*(p.C₀*f.k))
  have h₁ := (le_div_iff₀ hp).mp u.pins
  have h₂ : 1 ≤ p.C₀ := by linarith only [p.budget]
  linarith only [mul_le_mul_of_nonneg_right h₁ hp.le,
    mul_le_mul_of_nonneg_left hd (mul_nonneg hm hp.le),
    mul_le_mul_of_nonneg_right h (mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) f.k)),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ A*f.initialPrice*f.k)]

end Family.Seed.Plan
end Slicing.Paper
end
end
