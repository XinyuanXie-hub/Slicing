module

public import Slicing.PaperRunRenew
public import Slicing.PaperStageUpper

@[expose] public section

/-! # §1. The running indices on each early face -/
noncomputable section
namespace Slicing.Paper.EarlyStep.Result
open Finset Signing RealMove
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C K Λ : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}

namespace Continue
section Any
variable {z : a.Result w o next C} (p : z.Continue)

theorem doubling (h : ∀ j < s.q.now, s.q.now ≤ j+i → s.q.pAt (j+1) = 2*s.q.pAt j) :
    ∀ j < p.input.q.now, p.input.q.now ≤ j+(i+1) →
      p.input.q.pAt (j+1) = 2*p.input.q.pAt j := by
  intro j hj hn
  change j < s.q.now+1 at hj
  change s.q.now+1 ≤ j+(i+1) at hn
  change (z.advance p.wait).prices (j+1) = 2*(z.advance p.wait).prices j
  rw [Advance.prices,Advance.prices,ite_eq_left (show j ≤ s.q.now by omega)]
  split
  next h' => exact h _ h' (by omega)
  next h' =>
    rw [show j = s.q.now by omega]
    rfl

theorem recent (h : ∀ j < s.q.now, s.q.now ≤ j+i → s.q.pAt (j+1) = 2*s.q.pAt j)
    (hi : oldAge N ≤ i+1) : p.input.q.RecentDoubling :=
  fun j hj hn => p.doubling h j hj (hn.trans (Nat.add_le_add_left hi _))

end Any
section One
variable {phase : PhaseOneAt P Λ i} {z : a.Result w o phase.rates C} (p : z.Continue)

def oneParams : Height.Params p.input.data where
  drad := phaseOneD N (i+1)
  α := P.α
  cR := P.cR
  c := P.c
  hd := (phaseOneD_bounds s.q.tg _).1
  hα := P.hα
  hα' := P.hα'
  hR := P.hR
  hc := P.hc
  hc' := P.hc'
  hΛ := phase.init
  hr := by
    change phaseOneRadius N Λ (i+1) = phaseOneD N (i+1)*Λ/(9*(2*s.d.p))
    rw [phase.price,← phaseOnePrice_succ]
    rfl
  hΓ := .inl rfl
  ha := (one_div_pos.mpr (zero_lt_one.trans_le s.q.hl)).trans_le
    (phaseOneA_bounds s.q.hl s.q.ht _).1
  ha' := (phaseOneA_bounds s.q.hl s.q.ht _).2.1
  ht := P.ht
  hl := P.hl
  final := by
    intro h
    change p.input.finalRange = true at h
    exact ((not_le.mpr p.before) (p.input.late_iff.mp (p.input.final_iff.mp h).1)).elim

theorem scheduleOne : PhaseOneAt p.oneParams Λ (i+1) where
  init := phase.init
  small := phase.small
  threshold := phase.threshold
  amount := rfl
  price := by change 2*s.d.p = _; rw [phase.price,phaseOnePrice_succ]
  radius := rfl
  base := rfl
  gamma := rfl
  early := by
    have h : p.input.q.now < p.input.q.lateStart := p.before
    simp [MaxInput.finalRange,h.not_ge]

theorem oneRows : p.input.q.Rows p.input.rows s.c₁ a.C p.oneParams.drad := by
  apply p.rows p.oneParams.hd
  intro _ _
  change P.drad ≤ phaseOneD N (i+1)
  rw [phase.radius,phaseOneD_next s.q.tg]
  exact le_min (le_mul_of_one_le_left (zero_le_one.trans (phaseOneD_bounds s.q.tg i).1)
    (by norm_num)) (phaseOneD_bounds s.q.tg i).2

theorem oneBaseline : p.input.Baseline a.C p.oneParams.drad :=
  p.baseline p.oneParams p.oneRows

end One
section Two
variable {phase : PhaseTwoAt P Λ i} {z : a.Result w o phase.rates C} (p : z.Continue)

def twoParams (h : s.MassHistory K i) : Height.Params p.input.data := z.params p.wait h

theorem scheduleTwo (h : s.MassHistory K i) : PhaseTwoAt (p.twoParams h) Λ (i+1) :=
  z.schedule p.wait h

theorem twoRows (h₀ : a.one = false) : p.input.q.Rows p.input.rows s.c₁ a.C 1 :=
  p.rows le_rfl fun h _ => by simp [h₀] at h

theorem twoBaseline (h : s.MassHistory K i) (h₀ : a.one = false) :
    p.input.Baseline a.C 1 := p.baseline (p.twoParams h) (p.twoRows h₀)

theorem mass (h : s.MassHistory K i) (h₀ : a.one = false)
    (hK : max (2*a.C) (256*a.C/s.c₁^2) = K) (hb : s.HasBudget) :
    p.input.MassHistory K (i+1) := z.mass p.wait h phase h₀ hK hb

theorem births (h : s.MassHistory K i) (h₀ : a.one = false) (hb : s.HasBudget)
    (hwidth : 4/s.c₁ ≤ T N) (hscale : T N^120 ≤ L N) (hunit : s.q.UnitBirths) :
    p.input.q.UnitBirths := z.live_births p.wait h₀ h hb hwidth hscale hunit

end Two
end Continue

namespace Restart
variable {z : a.Result w o next C} {second : Bool} (r : z.Restart second)

theorem scheduleOne (hs : second = false) : PhaseOneAt r.params r.input.d.p 0 where
  init := r.input.d.p_pos
  small := a.cR.trans (by norm_num)
  threshold := r.threshold
  amount := (phaseOneA_zero s.q.ht).symm
  price := (phaseOnePrice_zero _).symm
  radius := (phaseOneD_zero s.q.tg).symm
  base := rfl
  gamma := by
    change r.gamma = P.cR*r.advance.p^2
    simp [gamma,hs]
  early := by simp [MaxInput.finalRange,r.before.not_ge]

theorem scheduleTwo (hs : second = true) : PhaseTwoAt r.params r.input.d.p 0 where
  init := r.input.d.p_pos
  small := a.cR.trans (by norm_num)
  threshold := r.threshold
  amount := (aTwo_zero (zero_lt_one.trans_le s.q.hl) s.q.ht).symm
  price := (priceTwo_zero _).symm
  radius := by
    rw [radiusTwo,priceTwo_zero,lambdaTwo_zero]
    change (1:ℝ)/9 = r.input.d.p/(9*r.input.d.p)
    have := r.input.d.p_pos
    field_simp
  gamma := by
    change r.gamma = P.cR*r.advance.p^2/T N^2
    simp [gamma,hs]
  late := by
    rw [MaxInput.late_iff]
    have h : 0 < ⌈150*T N⌉₊ := Nat.ceil_pos.mpr (mul_pos (by norm_num) s.q.tp)
    exact iff_of_false r.before.not_ge (by unfold lateTwo; omega)

end Restart
end Slicing.Paper.EarlyStep.Result
end
end

@[expose] public section

/-! # §1. Building the next early input inside either phase -/
noncomputable section
namespace Slicing.Paper.EarlyStep.Result.Continue
open Finset Signing RealMove
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C K Λ : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}

def make {z : a.Result w o next C} (p : z.Continue)
    (U : Height.Params p.input.data) (hR : U.cR = P.cR) (hα : U.α = P.α)
    (one : Bool) (hout : a.outgoing.early)
    (hr : p.input.q.Rows p.input.rows s.c₁ a.C (if one then U.drad else 1))
    (hs : if one then a.outgoing = .first ∨ a.outgoing = .second else a.outgoing = .earlyTwo)
    (phase : if one then ∃ j, p.input.d.a = phaseOneA N j ∧ U.drad = phaseOneD N j
      else ∃ j, earlyTwo N j ∧ p.input.d.a = aTwo N j ∧ U.drad = 1)
    (hg : p.input.d.Γ = if one then U.cR*p.input.d.Λ^2 else U.cR*p.input.d.Λ^2/T N^2)
    (hl : if one then Slicing.Paper.price N b.D ≤ p.input.d.Λ else L N^200 ≤ p.input.d.Λ)
    (out : RowStage) (last : Bool) : EarlyStep U b ε G where
  start := p.early U hr
  tune := a.tune
  face := z.survivingFace
  dense := z.next_dense p.wait
  padded := z.next_padded p.wait
  slope := z.next_slope p.wait
  inside := p.inside
  unit := z.next_normal p.wait
  nle := a.nle
  kle := a.kle
  e := (z.exceptions p.wait p.delta).live
  matchesIn := (z.matchesNext p.wait p.delta).live
  incoming := a.outgoing
  outgoing := out
  one := one
  last := last
  C := a.C
  rows := hr
  cap := (z.caps p.wait p.delta hout).live
  stages := hs
  phase := phase
  gamma := hg
  plateau := rfl
  radius := p.radius
  lambda := hl
  price := p.lower
  price' := p.top
  eps := a.eps
  initial h := (Nat.succ_ne_zero s.q.now h).elim
  cp := a.cp
  c₁ := a.c₁
  cR := hR.trans_le a.cR
  alpha := by rw [hα]; exact a.alpha
  cf := a.cf
  ch := a.ch
  frame := a.frame
  bound := a.bound
  cuts := by rw [hR]; exact a.cuts
  falls := by rw [hR]; exact a.falls
  small := a.small

def oneStep {phase : PhaseOneAt P Λ i} {z : a.Result w o phase.rates C} (p : z.Continue)
    (h₁ : a.one = true) (hout : a.outgoing = .first ∨ a.outgoing = .second)
    (_hlast : a.last = false) (out : RowStage) (last : Bool) :
    EarlyStep p.oneParams b ε G := by
  have he : a.outgoing.early := by
    rcases hout with ht|ht <;> simp [RowStage.early,ht]
  refine p.make p.oneParams rfl rfl true he p.oneRows hout ?_ rfl ?_ out last
  · rw [ite_eq_left rfl]
    exact ⟨i+1,rfl,rfl⟩
  have hh := a.lambda
  rw [ite_eq_left h₁,phase.base] at hh
  exact hh

def twoStep {phase : PhaseTwoAt P Λ i} {z : a.Result w o phase.rates C} (p : z.Continue)
    (h₀ : a.one = false) (hout : a.outgoing = .earlyTwo)
    (h : s.MassHistory K i) (hΛ : L N^200 ≤ lambdaTwo N Λ (i+1))
    (out : RowStage) (last : Bool) : EarlyStep (p.twoParams h) b ε G := by
  have he : a.outgoing.early := by simp [RowStage.early,hout]
  refine p.make (p.twoParams h) rfl rfl false he (p.twoRows h₀) hout ?_ rfl hΛ out last
  rw [ite_eq_right (by decide)]
  have he' : earlyTwo N (i+1) := by
    have ht := h.time
    have hb := p.before
    unfold earlyTwo
    omega
  exact ⟨i+1,he',rfl,rfl⟩

end Slicing.Paper.EarlyStep.Result.Continue
end
end

@[expose] public section

/-! # §12. The first early step of the next run and the signed face -/
noncomputable section
namespace Slicing.Paper.EarlyStep.Result
open Finset Signing RealMove
variable {N n k : ℕ} {ι : Type*} {ε G C : ℝ}

namespace Restart
variable {s : MaxInput N n k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths N}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}
  {z : a.Result w o next C} {second : Bool} (r : z.Restart second)

theorem lower : 1/L N^3 ≤ r.input.d.p := by
  rw [r.input.hp]
  exact a.price.trans (s.hp.trans_le ((le_mul_of_one_le_left s.q.pp.le
    (by norm_num : (1:ℝ) ≤ 2)).trans (r.advance.hp.trans_eq r.price.symm)))

theorem lambda : Slicing.Paper.price N b.D ≤ r.input.d.Λ := by
  have hl := a.lambda
  rw [ite_eq_left r.one] at hl
  have hd : s.d.Λ ≤ P.drad*s.d.Λ := le_mul_of_one_le_left P.hΛ.le P.hd
  have hr := a.radius
  rw [show s.d.r = P.drad*s.d.Λ/(9*s.d.p) from P.hr,div_le_iff₀
    (mul_pos (by norm_num) s.d.p_pos)] at hr
  change _ ≤ b.J*(2*s.q.p)
  rw [← s.hp]
  linarith only [hl,hd,hr,mul_le_mul_of_nonneg_right r.J s.d.p_pos.le,s.d.p_pos]

theorem ready (h : a.ReadyNext) : EarlyInput r.input :=
  r.early (r.baseline h.hN h.hcp h.hτ h.large h.phi)

def step (h : a.ReadyNext) (top : r.input.d.p ≤ (N:ℝ)^2)
    (hΛ : second = true → L N^200 ≤ r.input.d.Λ)
    (out : RowStage) (last : Bool) : EarlyStep r.params b ε G where
  start := r.ready h
  tune := a.tune
  face := z.survivingFace
  dense := r.dense
  padded := r.padded
  slope := r.slope
  inside := fun i hi => (r.point i hi).2.trans (h.box i (mem_sdiff.mp hi).1)
  unit := r.normal
  nle := a.nle
  kle := a.kle
  e := r.exceptions
  matchesIn := r.matchesIn
  incoming := if second then .earlyTwo else .second
  outgoing := out
  one := !second
  last := last
  C := a.C
  rows := by rw [show r.params.drad = 1 from rfl,ite_self]; exact r.rows
  cap := r.caps
  stages := by cases second <;> simp
  phase := by
    cases second
    · simp only [Bool.not_false,ite_true]
      exact ⟨0,(phaseOneA_zero s.q.ht).symm,(phaseOneD_zero s.q.tg).symm⟩
    rw [ite_eq_right (by decide)]
    exact ⟨0,Nat.add_pos_right _ (Nat.ceil_pos.mpr (mul_pos (by norm_num : (0:ℝ) < 150) s.q.tp)),
      (aTwo_zero (zero_lt_one.trans_le s.q.hl) s.q.ht).symm,rfl⟩
  gamma := by cases second <;> rfl
  plateau := rfl
  radius := by change (1:ℝ)/9 ≤ 2/5; norm_num
  lambda := by
    cases second
    · exact r.lambda
    exact hΛ rfl
  price := r.lower
  price' := top
  eps := a.eps
  initial h₀ := (Nat.succ_ne_zero s.q.now h₀).elim
  cp := a.cp
  c₁ := a.c₁
  cR := a.cR
  alpha := a.alpha
  cf := a.cf
  ch := a.ch
  frame := a.frame
  bound := a.bound
  cuts := a.cuts
  falls := a.falls
  small := a.small

end Restart

variable {f : Family} {s : MaxInput f.n f.n f.k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths f.n} {a : EarlyStep P b ε G}
  {o : OrderData f.n f.n f.k} {next : NextRates P} {z : a.Result w o next C}

theorem Continue.face_step (p : z.Continue) (x : SignedFace f)
    (hs : a.face = univ \ x.fixed) (hx : s.x = x.x)
    (hr : s.rows = x.rows s.target) :
    ∃ y : SignedFace f, y.fixed = x.fixed ∪ z.u.J ∧ p.input.x = y.x ∧
      z.survivingFace = univ \ y.fixed ∧ p.input.rows = y.rows p.input.target ∧
      (∀ j ∉ y.fixed, |y.x j| ≤ |x.x j| + s.d.r/8) ∧
      ∃ t : SignedFace.Step x y, t.D = w.Dstar ∧ t.J = z.u.J := by
  obtain ⟨y,hf,hy,hs',hr',ht⟩ := z.face_step x hs hx hr p.box
  refine ⟨y,hf,hy.symm,hs',hr',?_,ht⟩
  intro j hj
  rw [hy,← hx]
  exact (p.point j (by simp [hs',hj])).2

theorem Restart.face_step {second : Bool} (r : z.Restart second) (h : a.ReadyNext)
    (x : SignedFace f) (hs : a.face = univ \ x.fixed) (hx : s.x = x.x)
    (hr : s.rows = x.rows s.target) :
    ∃ y : SignedFace f, y.fixed = x.fixed ∪ z.u.J ∧ r.input.x = y.x ∧
      z.survivingFace = univ \ y.fixed ∧ r.input.rows = y.rows r.input.target ∧
      (∀ j ∉ y.fixed, |y.x j| ≤ |x.x j| + s.d.r/8) ∧
      ∃ t : SignedFace.Step x y, t.D = w.Dstar ∧ t.J = z.u.J := by
  obtain ⟨y,hf,hy,hs',hr',ht⟩ := z.face_step x hs hx hr h.box
  refine ⟨y,hf,hy.symm,hs',hr',?_,ht⟩
  intro j hj
  rw [hy,← hx]
  exact (r.point j (by simp [hs',hj])).2

end Slicing.Paper.EarlyStep.Result
end
end

@[expose] public section

/-! # §1. Early time indices and price bounds, including restart outputs -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Finset Signing EarlyStep
open scoped Classical
variable {f : Family} {J : ℝ} {i : ℕ} {second : Bool}

def earlyEnd (n : ℕ) := plateauStart n+⌈150*T n⌉₊
def lateStart (f : Family) (J : ℝ) := f.firstLength+f.secondLength J+earlyEnd f.n
def base (f : Family) (J : ℝ) (second : Bool) := if second then f.secondPrice J else f.initialPrice
def length (f : Family) (J : ℝ) (second : Bool) := if second then f.secondLength J else f.firstLength
def offset (f : Family) (second : Bool) := if second then f.firstLength else 0
def start (f : Family) (J : ℝ) (second : Bool) := if second then f.lastPrice J else f.secondPrice J
def runIndex (second : Bool) : ℕ := if second then 1 else 0
def stage (second : Bool) : RowStage := if second then .second else .first
def outTwo (n i : ℕ) : RowStage := if i+1 = earlyEnd n then .lateTwo else .earlyTwo

structure Calendar (f : Family) (J : ℝ) : Prop extends f.Schedule J where
  large : 10000 ≤ T f.n
  factor_le : J ≤ T f.n
  power : T f.n^3 ≤ L f.n

namespace Calendar
variable (h : Calendar f J)
include h

theorem length_pos (second : Bool) : 0 < length f J second := by
  cases second
  · exact h.firstRuns.first.nonempty
  exact h.firstRuns.second.nonempty

theorem positive : 0 < earlyEnd f.n :=
  Nat.add_pos_right _ (Nat.ceil_pos.mpr (by linarith only [h.large]))

theorem end_le : earlyEnd f.n ≤ plateauEnd f.n :=
  Nat.add_le_add_left (Nat.ceil_mono (by linarith only [h.large])) _

theorem old : oldAge f.n + 1 ≤ earlyEnd f.n := by
  have hu : (oldAge f.n:ℝ) < 100*T f.n+1 := Nat.ceil_lt_add_one (by linarith only [h.large])
  have hh : (oldAge f.n:ℝ)+1 ≤ (⌈150*T f.n⌉₊:ℝ) :=
    le_trans (by linarith only [hu,h.large]) (Nat.le_ceil _)
  exact (show oldAge f.n+1 ≤ ⌈150*T f.n⌉₊ by exact_mod_cast hh).trans (Nat.le_add_left _ _)

theorem early_len : (earlyEnd f.n:ℝ) ≤ 352*T f.n :=
  (Nat.cast_le.mpr h.end_le).trans (by linarith only [plateauEnd_bound f.logs])

theorem time : (lateStart f J:ℝ) ≤ T f.n^2 := by
  have h₁ : (f.firstLength:ℝ) ≤ 500*T f.n := h.firstRuns.first.length
  have h₂ : (f.secondLength J:ℝ) ≤ 500*T f.n := h.firstRuns.second.length
  rw [lateStart,Nat.cast_add,Nat.cast_add]
  nlinarith only [h₁,h₂,h.early_len,h.large]

theorem big : 2000*T f.n ≤ L f.n := by
  have ht := h.large
  have hh : (2000:ℝ) ≤ T f.n^2 := by nlinarith only [ht]
  exact (mul_le_mul_of_nonneg_right hh (by linarith only [ht] : 0 ≤ T f.n)).trans
    (by rw [← pow_succ]; exact h.power)

theorem horizon : earlyEnd f.n ≤ horizonTwo f.n := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hi : (earlyEnd f.n:ℝ) ≤ 2*Real.logb 2 f.n := by
    rw [Real.logb,←mul_div_assoc,le_div_iff₀ hp]
    refine (mul_le_of_le_one_right (Nat.cast_nonneg _) hb).trans ?_
    change _ ≤ 2*L f.n
    linarith only [h.early_len,h.big,h.large]
  exact_mod_cast hi.trans (Nat.le_ceil _)

theorem top_bridge : L f.n^600 ≤ (f.n:ℝ)^2 := by
  have hn : 0 < (f.n:ℝ) := Nat.cast_pos.mpr (f.pos.trans_le f.le)
  have hl := zero_lt_one.trans_le f.large
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  change 600*T f.n ≤ 2*L f.n
  linarith only [h.big,h.large]

theorem price_one (hi : i < length f J second) : phaseOnePrice (base f J second) i ≤ L f.n^220 := by
  cases second
  · apply le_trans (h.firstRuns.first.before i hi).le
    have hp := (price_bounds f.large (by linarith only [h.large]) h.diverging).2
    exact (mul_le_of_le_one_left (pow_nonneg (by linarith only [h.large]) 3) hp).trans
      (h.power.trans (le_self_pow₀ f.large (by decide)))
  exact (h.firstRuns.second.before i hi).le

theorem next_one (hi : i < length f J second) :
    J*(2*phaseOnePrice (base f J second) i) ≤ (f.n:ℝ)^2 := by
  have hl : T f.n ≤ L f.n := Real.log_le_self (zero_le_one.trans f.large)
  have hj := zero_lt_one.trans_le h.factor
  have hg : 2 ≤ L f.n := by linarith only [h.large,hl]
  refine le_trans ?_ h.top_bridge
  refine le_trans ?_ (pow_le_pow_right₀ f.large (by decide : (222:ℕ) ≤ 600))
  have hp : 0 < phaseOnePrice (base f J second) i := by
    have hb : 0 < base f J second := by
      cases second
      · exact h.firstRuns.first.pos
      exact h.firstRuns.second.pos
    unfold phaseOnePrice; positivity
  rw [pow_succ _ 221,pow_succ _ 220,mul_comm _ (L f.n),mul_comm (L f.n^220)]
  exact mul_le_mul (h.factor_le.trans hl)
    (mul_le_mul hg (h.price_one hi) hp.le (zero_le_one.trans f.large))
    (by positivity) (zero_le_one.trans f.large)

theorem next_two (hi : i ≤ earlyEnd f.n) :
    priceTwo (f.lastPrice J) i ≤ (f.n:ℝ)^2 := by
  have hl := zero_lt_one.trans_le f.large
  have htL : T f.n ≤ L f.n := Real.log_le_self hl.le
  have hh : (2:ℝ)^i ≤ L f.n^352 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hb : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hb).trans
      ((Nat.cast_le.mpr hi).trans (by simpa only [Nat.cast_ofNat,T] using h.early_len))
  have hp : 0 ≤ f.lastPrice J :=
    (mul_nonneg (zero_le_one.trans h.factor) (pow_nonneg hl.le 220)).trans h.firstRuns.next.1
  have ht : f.lastPrice J ≤ L f.n*(L f.n*L f.n^220) :=
    h.firstRuns.next.2.le.trans (mul_le_mul (h.factor_le.trans htL)
      (mul_le_mul_of_nonneg_right (by linarith only [htL,h.large]) (by positivity))
      (by positivity) hl.le)
  refine (mul_le_mul hh ht hp (by positivity)).trans (le_trans ?_ h.top_bridge)
  rw [← pow_succ',← pow_succ',← pow_add]
  exact pow_le_pow_right₀ f.large (by decide)

theorem one_sum (hi : i ≤ length f J second) :
    (∑ j ∈ range i, phaseOneA f.n j) ≤ 501 := by
  have ht : 0 < T f.n := by linarith only [h.large]
  apply (sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun j _ _ =>
    (by positivity : (0:ℝ) ≤ 1/T f.n).trans (le_max_right _ _))).trans
  cases second
  · exact h.firstRuns.first.sum
  exact h.firstRuns.second.sum

end Calendar
end Slicing.Paper.Run
end
end

@[expose] public section

/-! # §13. The product of all three runs is bounded by one fixed constant. -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Finset Signing EarlyStep
open scoped Classical
variable {f : Family} {J : ℝ} {i : ℕ} {second : Bool}

variable {C x y u : ℝ} {j : ℕ}

def factor (C J : ℝ) := 2000000000*J*Real.exp (2*C*501)
def capacity (C J : ℝ) := C*factor C J^3
def limit (f : Family) (C J : ℝ) (j : ℕ) (x : ℝ) :=
  C*factor C J^j*Real.exp (2*C*x)*(f.k*f.initialPrice)

theorem exp_ge (hx : 0 ≤ x) : 1 ≤ Real.exp x :=
  Real.one_le_exp_iff.mpr hx

theorem factor_ge (hc : 1 ≤ C) (hj : 1 ≤ J) : 1 ≤ factor C J := by
  have hp := zero_lt_one.trans_le hc
  exact one_le_mul_of_one_le_of_one_le (by linarith only [hj]) (exp_ge (by positivity))

theorem cap_ge (hc : 1 ≤ C) (hj : 1 ≤ J) : 1 ≤ capacity C J :=
  one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (factor_ge hc hj))

theorem limit_step (hp : 0 < f.initialPrice) (hc : 1 ≤ C) (hj : 1 ≤ J) (hy : 0 ≤ y)
    (hu : u ≤ limit f C J j x) : (1+2*C*y)*u ≤ limit f C J j (x+y) := by
  have ht := zero_lt_one.trans_le hc
  have hr := zero_lt_one.trans_le (factor_ge hc hj)
  have h₁ : 1+2*C*y ≤ Real.exp (2*C*y) := by rw [add_comm]; exact Real.add_one_le_exp _
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+2*C*y)).trans ?_
  unfold limit
  rw [mul_add (2*C),Real.exp_add]
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq (by ring)

theorem limit_next (hp : 0 < f.initialPrice) (hc : 1 ≤ C) (hj : 1 ≤ J)
    (hx : x ≤ 501) (hu : u ≤ limit f C J j x) :
    2000000000*J*u ≤ limit f C J (j+1) 0 := by
  have ht := zero_lt_one.trans_le hc
  have hj' := zero_lt_one.trans_le hj
  have hr := zero_lt_one.trans_le (factor_ge hc hj)
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*C))
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2000000000*J)).trans ?_
  unfold limit
  rw [pow_succ,mul_zero,Real.exp_zero]
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ 2000000000*J*C*factor C J^j*(f.k*f.initialPrice))
  unfold factor at *
  linarith only [h₂]

theorem limit_le (hp : 0 < f.initialPrice) (hc : 1 ≤ C) (hj : 1 ≤ J)
    (hj' : j ≤ 2) (hx : x ≤ 501) :
    limit f C J j x ≤ capacity C J*(f.k*f.initialPrice) := by
  have ht := zero_lt_one.trans_le hc
  have hr := factor_ge hc hj
  have hr' := zero_lt_one.trans_le hr
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*C))
  have hh : Real.exp (2*C*x) ≤ factor C J := h₁.trans (le_mul_of_one_le_left (by positivity)
    (by linarith only [hj]))
  rw [limit,capacity,pow_succ _ 2,← mul_assoc C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hr hj') ht.le) hh (by positivity) (by positivity)) (by positivity)

theorem initial_limit (f : Family) (C J : ℝ) :
    f.initialPrice*(C*f.k) = limit f C J 0 0 := by
  simp only [limit,pow_zero,mul_zero,Real.exp_zero]
  ring

theorem restart_start (f : Family) (J : ℝ) (second : Bool) :
    J*phaseOnePrice (base f J second) (length f J second) = start f J second := by
  cases second <;> rfl

theorem Calendar.price_pos (h : Calendar f J) : 0 < f.initialPrice := h.firstRuns.first.pos

theorem Calendar.last_ge (h : Calendar f J) : L f.n^220 ≤ f.lastPrice J :=
  (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans f.large) 220) h.factor).trans
    h.firstRuns.next.1

theorem Calendar.two_sum (h : Calendar f J) (hi : i ≤ earlyEnd f.n) :
    (∑ j ∈ range i, aTwo f.n j) ≤ 501 :=
  (aTwo_sum (zero_lt_one.trans_le f.large) f.logs (hi.trans h.horizon)).trans (by norm_num)

theorem two_timed (b : RowWidths f.n) (hp : 1 ≤ L f.n) (ht : T f.n^3 ≤ L f.n) :
    Paper.price f.n b.D*T f.n^3 ≤ L f.n^200 := by
  have h := (price_bounds hp (by linarith only [f.logs]) b.hd).2
  have ht' : 0 < T f.n := by linarith only [f.logs]
  exact (mul_le_of_le_one_left (by positivity) h).trans (ht.trans (le_self_pow₀ hp (by decide)))

end Slicing.Paper.Run
end
end

@[expose] public section

/-! # §8. One comparison coefficient for all orders, chosen after M -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

open Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
variable {p : Preparation N n k κ} {z : RowWidths N} {V : p.WithMarks z.hd}
  {P : Height.Params s.data} {i : ℕ} {Λ₀ A H ε : ℝ}
  {face : Finset (Fin n)}

namespace Fixed
def core (C c₁ C₃₂ M : ℝ) :=
  2*M + 2*((2/c₁)^2*C) + 10*C₃₂

def lower (C c₁ : ℝ) := (2/c₁)^2*(4*C)

def upper (c₁ : ℝ) := (100/c₁)^2*46080

def central (c₁ C₃₂ : ℝ) := 10*C₃₂*(2/c₁)^2

def before (C c₁ C₃₂ M : ℝ) :=
  core C c₁ C₃₂ M + 5*M*lower C c₁ + central c₁ C₃₂

def last (C c₁ C₃₂ cp M : ℝ) :=
  core C c₁ C₃₂ M + 5*M*lower C c₁ +
    (1+24*upper c₁)*(16*ageConst*lower C c₁) + 128/cp +
    3*central c₁ C₃₂ + 3*(5*(1/c₁)^2*lower C c₁)

def range (c₁ : ℝ) := (2/c₁)^2 + ((1/c₁)^2 + 2*upper c₁)

def frame43 (C c₁ cR cp M : ℝ) :=
  let X := Radial.coeff C 1 cR
  max 3 (max (5*X) (max ((2/c₁)^2*(5*C+1))
    (max (before C c₁ X M) (max (last C c₁ X cp M) (range c₁)))))

theorem law (hm : o.M = s.q.M)
    (hc : frame43 C s.c₁ P.cR s.cp s.q.M ≤ C')
    (hl : 4*comparisonConstant (allowance43 C') ≤ L N)
    (ht : 16*phiConstant*s.τ ≤ 1/(100*T N))
    (hp : 10^9*s.cp ≤ 1/1000)
    (hT : T N^120 ≤ L N) :
    LawConstants s o C (Radial.coeff C 1 P.cR) C' := by
  simp only [frame43,← hm,max_le_iff] at hc
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hc
  refine ⟨h₁,h₂,h₃,h₄,h₅,?_,hl,ht,hp,hT⟩
  apply le_trans _ h₆
  exact add_le_add (div_le_self (sq_nonneg _) (one_le_pow₀ s.q.hl))
    (add_le_add (div_le_self (sq_nonneg _) (one_le_pow₀ s.q.tg)) le_rfl)

theorem smallCoeff
    (ht : 16*phiConstant*s.τ ≤ 1/(100*T N))
    (hp : s.cp*(4*angularConstant) ≤ 1/200) :
    Radial.smallCoeff s*T N ≤ 1/(2*(1+8*Real.pi)) := by
  have ht' := s.q.tp
  have h₁ : 16*phiConstant*s.τ*(100*T N) ≤ 1 := (le_div_iff₀ (by positivity)).mp ht
  have h₂ : 1/100 ≤ 1/(2*(1+8*Real.pi)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [Real.pi_lt_four])
  unfold Radial.smallCoeff Radial.angular
  rw [s.hT,add_mul,mul_right_comm (s.cp/T N),div_mul_cancel₀ _ ht'.ne']
  linarith only [h₁,h₂,hp]

end Fixed

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§8–9. Choosing H before M, then all remaining projection constants -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

open Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
variable {p : Preparation N n k κ} {z : RowWidths N} {V : p.WithMarks z.hd}
  {P : Height.Params s.data} {i : ℕ} {Λ₀ A H ε : ℝ}
  {face : Finset (Fin n)}

namespace Fixed

def level (cR : ℝ) := max 5184 (32*(1006632960/cR))

/-- The mark coefficient is independent of M and of the second projection. -/
def marks (C c₁ cR : ℝ) :=
  max 1 (C + 2*Radial.coeff C 1 cR + 4*level cR*1^2 +
    16*C/c₁^2 + 4*level cR*2^2)

def moments (C c₁ cR : ℝ) :=
  FallMoments.coefficient (Radial.coeff C 1 cR) c₁

def trace (C' m M : ℝ) :=
  max (1+96*(comparisonConstant (allowance43 C'))^2) ((4*signingConstant)^2*m*M)

def extra (C' : ℝ) :=
  32*(comparisonConstant (allowance43 C'))^2+4*comparisonConstant (allowance43 C')

/-- All parameters in this bound are available after M and C' are fixed. -/
def amplitude (C C' m M α K κ : ℝ) (l₀ : ℕ) :=
  max 1 (max α⁻¹ (max (extra C') (max
    (9*reserveCoeff (2*((l₀:ℝ)+1/κ^2)) (signingWidth C C') K m M)
    (chainCoeff (trace C' m M)))))

theorem marks_ge (C c₁ cR : ℝ) : 1 ≤ marks C c₁ cR := le_max_left _ _

theorem extra_le {m M α K κ : ℝ} {l₀ : ℕ}
    (h : amplitude C C' m M α K κ l₀ ≤ A)
    (hH : marks C s.c₁ P.cR ≤ H) :
    extra C' ≤ H*(65*A) := by
  simp only [amplitude,max_le_iff] at h
  have hh := (marks_ge _ _ _).trans hH
  exact (h.2.2.1.trans (by linarith only [h.1] : A ≤ 65*A)).trans
    (le_mul_of_one_le_left (by linarith only [h.1]) hh)

theorem count (t : EarlyTuning z ε) (hH : marks C s.c₁ P.cR ≤ H) :
    C + 2*Radial.coeff C 1 P.cR + 4*level P.cR*z.cu^2 +
      16*C/s.c₁^2 + 4*level P.cR*2^2 ≤ H := by
  refine le_trans ?_ ((le_max_right _ _).trans hH)
  have hg : 0 ≤ level P.cR := (by norm_num : (0:ℝ) ≤ 5184).trans (le_max_left _ _)
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z.hu.le t.hu 2) (by positivity))) le_rfl) le_rfl

theorem widths (hce : 16*s.q.M*z.ce ≤ 1)
    (hcu : 128*C*s.q.M*z.cu^2 ≤ z.cw^2) :
    (16*s.q.M*z.ce*z.cw)^2 + 128*C*s.q.M*z.cu^2 ≤ (2*z.cw)^2 := by
  have hm := zero_le_one.trans s.q.hm
  have he := z.he
  have hw := z.hw
  have h := pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left hw.le hce) 2
  linarith only [h,hcu,sq_nonneg z.cw]

theorem large_power (s : MaxInput N n k ι) (ht : 10^6 ≤ T N) : T N^300 ≤ L N := by
  have h := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have hs : 600 ≤ Real.sqrt (T N) :=
    Real.le_sqrt_of_sq_le ((by norm_num : (600:ℝ)^2 ≤ 10^6).trans ht)
  rw [← Real.log_le_log_iff (by positivity) hl,Real.log_pow,Nat.cast_ofNat]
  change 300*Real.log (T N) ≤ T N
  have h₁ := Real.log_le_self (Real.sqrt_nonneg (T N))
  rw [Real.log_sqrt h.le] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (T N))
  rw [Real.mul_self_sqrt h.le] at h₂
  linarith only [h₁,h₂]

end Fixed

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§8–9. The simultaneous dimension threshold for both frame bounds -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

open Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
variable {p : Preparation N n k κ} {z : RowWidths N} {V : p.WithMarks z.hd}
  {P : Height.Params s.data} {i : ℕ} {Λ₀ A H ε : ℝ}
  {face : Finset (Fin n)}

namespace Fixed

def threshold (C C' c₁ cR K δ A ε : ℝ) :=
  max (10^6) (max (signingWidth C C') (max (4*comparisonConstant (allowance43 C'))
    (max (4*signingConstant) (max (4/c₁) (max (320*signingConstant/c₁)
      (max (202*(4*signingConstant+K+1)/c₁)
        (max (moments C c₁ cR) (max (130*A/ε) (1/δ)))))))))

structure Large (s : MaxInput N n k ι) (P : Height.Params s.data) (z : RowWidths N)
    (K δ C C' A ε : ℝ) : Prop where
  hT : 10^6 ≤ T N
  hC : signingWidth C C' ≤ T N
  comp : 4*comparisonConstant (allowance43 C') ≤ L N
  sign : 4*signingConstant ≤ T N
  width : 4/s.c₁ ≤ T N
  shift : 320*signingConstant ≤ s.c₁*Real.sqrt (T N)
  scale : 202*(4*signingConstant+K+1) ≤ s.c₁*slack N z.D
  res : 8*(2*(4*signingConstant+K)+4) ≤ s.c₁*Real.sqrt (T N)
  first : moments C s.c₁ P.cR ≤ T N
  loss : (65*A)/T N^(varsigma N z.D) ≤ ε/2
  large : 65*A ≤ T N
  delay : 1 ≤ δ*L N

theorem large (t : EarlyTuning z ε)
    (hd : threshold C C' s.c₁ P.cR t.K t.δ A ε ≤ slack N z.D)
    (hc : 0 < s.c₁) (hε : 0 < ε) :
    Large s P z t.K t.δ C C' A ε := by
  have ht : 1 < T N := by linarith only [s.q.ht]
  have hs := zero_lt_one.trans (slack_gt_one ht z.hd)
  have hT : slack N z.D ≤ T N := (min_le_right _ _).trans
    (Real.rpow_le_self_of_one_le s.q.tg (by norm_num))
  have hL := hT.trans ((le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube)
  have hS : slack N z.D ≤ Real.sqrt (T N) := by
    rw [Real.sqrt_eq_rpow]
    exact (min_le_right _ _).trans
      (Real.rpow_le_rpow_of_exponent_le s.q.tg (by norm_num))
  simp only [threshold,max_le_iff] at hd
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := hd
  have h₆' := (div_le_iff₀' hc).mp h₆
  have h₇' := (div_le_iff₀' hc).mp h₇
  have h₉' := (div_le_iff₀' hε).mp h₉
  have hss := mul_le_mul_of_nonneg_left hS hc.le
  refine ⟨h₁.trans hT,h₂.trans hT,h₃.trans hL,h₄.trans hT,h₅.trans hT,h₆'.trans hss,
    h₇',?_,h₈.trans hT,?_,?_,(div_le_iff₀' t.hδ).mp (h₁₀.trans hL)⟩
  · linarith only [h₇',hss,t.hK,Slicing.Body.signingConstant_pos]
  · rw [rpow_varsigma ht z.hd,div_le_iff₀ hs]
    linarith only [h₉']
  · have h := mul_le_of_le_one_left hs.le (t.miss.trans (by norm_num))
    linarith only [h₉',h,hT,hs]

end Fixed

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§8–9. Reusing the early tuning for every late preparation -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

open Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
variable {p : Preparation N n k κ} {z : RowWidths N} {V : p.WithMarks z.hd}
  {P : Height.Params s.data} {i : ℕ} {Λ₀ A H ε : ℝ}
  {face : Finset (Fin n)}

namespace Fixed
variable (t : EarlyTuning z ε)

structure Choices (s : MaxInput N n k ι) (P : Height.Params s.data)
    (t : EarlyTuning z ε) (C C' A H : ℝ) : Prop where
  frame : 42949672960 ≤ C
  cpos : 0 < s.c₁
  small : s.c₁ ≤ 3/4*Real.exp (-10)
  radius : P.cR ≤ 1/324
  epsilon : 0 < ε
  cap : marks C s.c₁ P.cR ≤ H
  error : 16*s.q.M*z.ce ≤ 1
  row : 128*C*s.q.M*z.cu^2 ≤ z.cw^2
  coeff : frame43 C s.c₁ P.cR s.cp s.q.M ≤ C'
  sum : amplitude C C' (moments C s.c₁ P.cR) s.q.M P.α t.K t.κ t.l₀ ≤ A
  growth : 8*(2*(4*signingConstant+t.K)+1) ≤ s.q.Cd*s.c₁
  penalty : 10^9*s.cp ≤ 1/1000
  angle : s.cp*(4*angularConstant) ≤ 1/200
  tau_le : s.τ ≤ 1
  tau : 16*phiConstant*s.τ ≤ 1/(100*T N)
  size : threshold C C' s.c₁ P.cR t.K t.δ A ε ≤ slack N z.D

namespace Choices
variable {t} (h : Choices s P t C C' A H)
include h

theorem sizes : Large s P z t.K t.δ C C' A ε := large t h.size h.cpos h.epsilon

theorem lawConstants (hm : o.M = s.q.M) :
    LawConstants s o C (Radial.coeff C 1 P.cR) C' :=
  law hm h.coeff h.sizes.comp h.tau h.penalty
    ((pow_le_pow_right₀ s.q.tg (by decide : (120:ℕ) ≤ 300)).trans
      (large_power s h.sizes.hT))

theorem smallCoeff : Radial.smallCoeff s*T N ≤ 1/(2*(1+8*Real.pi)) :=
  Fixed.smallCoeff h.tau h.angle

theorem margin : Margin s z t.K := Margin.of_constants h.cpos h.growth h.sizes.scale

theorem reserve :
    9*reserveCoeff (2*((t.l₀:ℝ)+1/t.κ^2)) (signingWidth C C') t.K
      (moments C s.c₁ P.cR) s.q.M ≤ A ∧ P.α⁻¹ ≤ A ∧
    chainCoeff (trace C' (moments C s.c₁ P.cR) s.q.M) ≤ A := by
  have hh := h.sum
  simp only [amplitude,max_le_iff] at hh
  exact ⟨hh.2.2.2.1,hh.2.1,hh.2.2.2.2⟩

set_option maxHeartbeats 1100000 in
def params : StageParameters s P z C C' 1 A H ε where
  W := 2
  G := level P.cR
  M := moments C s.c₁ P.cR
  F := trace C' (moments C s.c₁ P.cR) s.q.M
  l₀ := t.l₀
  δ := t.δ
  κ := t.κ
  cw := 2*z.cw
  K := t.K
  hl := t.hl
  hδ := t.hδ
  hδ' := t.hδ'
  hκ := t.hκ
  hK := t.hK
  hcw := by have := z.hw; positivity
  hcw' := t.hcw
  w_nn := by norm_num
  w_le := Real.le_sqrt_of_sq_le (by linarith only [s.q.ht])
  G_le := le_max_left _ _
  smallRad := h.radius
  radius := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 32)).mpr
    rw [mul_comm]
    exact le_max_right _ _
  frame := by linarith only [h.frame]
  count := count t h.cap
  hT := by linarith only [h.sizes.hT]
  hC := h.sizes.hC
  sign := h.sizes.sign
  shift := h.sizes.shift
  res := h.sizes.res
  large := h.sizes.large
  scale := by linarith only [h.sizes.hT,h.tau_le,h.penalty]
  widths := widths h.error h.row
  first := h.sizes.first
  moment := le_rfl
  reserve := h.reserve.1
  alpha := h.reserve.2.1
  chain := le_max_left _ _
  scales := le_max_right _ _
  main := h.reserve.2.2
  small := by linarith only [t.miss]
  rate := t.rate
  loss := h.sizes.loss
  extra := extra_le h.sum h.cap

end Choices
end Fixed

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§6–9. A common tuning and column widths independent of dimension -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Reserved
open Slicing.Body (signingConstant)
namespace Fixed
variable {N : ℕ} {C M ε D J : ℝ}

structure Widths (C M ε : ℝ) where
  l₀ : ℕ
  δ : ℝ
  κ : ℝ
  K : ℝ
  cw : ℝ
  ce : ℝ
  cu : ℝ
  L₀ : ℝ
  hl : 0 < l₀
  hδ : 0 < δ
  hδ' : δ ≤ 1/6
  hκ : 0 < κ
  hK : 0 < K
  hw : 0 < cw
  he : 0 < ce
  hu : 0 < cu
  hcw : 12*signingConstant*(2*cw) ≤ 1
  rate : ∀ {L : ℝ}, L₀ ≤ L → totalRate l₀ δ κ (2*cw) K L ≤ ε/2
  bound : cu ≤ 1
  ratio : cu ≤ cw*ce
  error : 16*M*ce ≤ 1
  row : 128*C*M*cu^2 ≤ cw^2

theorem widths_exist (hc : 0 < C) (hm : 0 < M) (he : 0 < ε) :
    Nonempty (Widths C M ε) := by
  obtain ⟨l,δ,κ,W,K,L₀,hl,hδ,hδ',hκ,hW,h₁,hK,_,hr⟩ :=
    Reserved.exists_tuning (show 0 < ε/2 by positivity)
  let cw := W/2
  let ce := 1/(16*M)
  let cu := min 1 (min (cw*ce) (cw/Real.sqrt (128*C*M)))
  have hw : 0 < cw := by unfold cw; positivity
  have he' : 0 < ce := by unfold ce; positivity
  have hu : 0 < cu := by unfold cu; positivity
  have h₂ : 2*cw = W := by unfold cw; ring
  refine ⟨⟨l,δ,κ,K,cw,ce,cu,L₀,hl,hδ,hδ',hκ,hK,hw,he',hu,by rw [h₂]; exact h₁,
    ?_,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),?_,?_⟩⟩
  · intro L hL
    rw [h₂]
    exact hr hW.le le_rfl le_rfl hL
  · exact (mul_div_cancel₀ _ (by positivity : (16:ℝ)*M ≠ 0)).le
  have h₃ : cu ≤ cw/Real.sqrt (128*C*M) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h₄ := pow_le_pow_left₀ hu.le h₃ 2
  rw [div_pow,Real.sq_sqrt (by positivity)] at h₄
  exact (le_div_iff₀' (by positivity)).mp h₄

namespace Widths
variable (v : Widths C M ε)
def rows (N : ℕ) (hD : 1 < D) (hJ : 1 ≤ J) : RowWidths N :=
  ⟨D,v.ce,v.cw,v.cu,J,hD,v.he,v.hw,v.hu,hJ⟩

def dimension := max v.L₀ (max v.cw (max v.ce (1/v.ce)))

def tuning (hD : 1 < D) (hJ : 1 ≤ J) (hε : ε ≤ 1/8)
    (ht : 1 ≤ T N) (hL : 1 ≤ L N) (hd : v.dimension ≤ T N) :
    EarlyTuning (v.rows N hD hJ) ε := by
  have hl : T N ≤ L N := Real.log_le_self (zero_le_one.trans hL)
  simp only [dimension,max_le_iff] at hd
  exact ⟨v.l₀,v.δ,v.κ,v.K,v.hl,v.hδ,v.hδ',v.hκ,v.hK,v.hcw,v.rate (hd.1.trans hl),
    hε,v.bound,v.ratio.trans (le_mul_of_one_le_right (mul_pos v.hw v.he).le ht),
    hd.2.1,hd.2.2.2,hd.2.2.1⟩

end Widths
end Fixed

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §11. The remaining coefficients in the phase-two comparison -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Tests Reserved LateSign LiftEnergy Preparation
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {e : s.q.Exceptions s.rows} {C C' μ : ℝ}
    {p : Preparation N n k κ} {z : RowWidths N} {V : p.WithMarks z.hd}
    {P : Height.Params s.data} {i : ℕ} {Λ₀ A H ε : ℝ}
    {face : Finset (Fin n)}
namespace StageState
open Tests.Stage (fixedBand fixedRows fixedThreshold fixedMass fixedTau)
variable {b : StageState s V P e face i Λ₀ C C' μ A H ε}
  {A₁ R K₀ C₀ C₁ C₂ : ℝ}

open Slicing.Body (signingConstant)
open Signing (failCoeff)

structure Remaining (N : ℕ) (D C C' c M Cd Cf Ch A A₁ R K K₀ C₀ H ε : ℝ) : Prop where
  old : 8*(2*(4*signingConstant+K)+1) ≤ Cd*c
  recent : 202*(4*signingConstant+K+1) ≤ c*slack N D
  direct : A₁+1+400 ≤ K₀
  cf : 4*K₀ ≤ Cf
  ch : 8*(K₀+2*Cf) ≤ Ch
  miss : ε ≤ 1/8
  marks : 500*Ch*H ≤ M
  rows : failCoeff Cf Ch (R+112*energyCoeff (signingWidth C C') c c) K₀ H (65*A) ≤ C₀
  small : 2000*C₀ ≤ slack N D
  lift : 4000*energyCoeff (signingWidth C C') c c ≤ slack N D

theorem noninitial (b : StageState s V P e face i Λ₀ C C' μ A H ε) : s.q.now ≠ 0 := by
  intro hn
  have hh := b.double
  rw [show s.q.now-1 = s.q.now by omega] at hh
  change s.q.p = 2*s.q.p at hh
  linarith only [s.q.pp,hh]

variable (δ : Remaining N z.D C C' s.c₁ s.q.M s.q.Cd s.d.Cf s.d.Ch
  A A₁ R b.par.K K₀ C₀ H ε)

include δ

theorem Remaining.margin : Margin s z b.par.K :=
  Margin.of_constants b.law.rows.constants.1 δ.old δ.recent

theorem Remaining.coefficients (h₁ : 60 ≤ A₁) :
    Signing.Coefficients s z ε H (65*A) A₁
      (energyCoeff (signingWidth C C') s.c₁ s.c₁) R K₀ C₀ := by
  have ht : 1 < T N := by linarith only [s.q.ht]
  have hs := zero_lt_one.trans (slack_gt_one ht z.hd)
  have hv := (varsigma_bounds ht z.hd).1
  have hm := zero_lt_one.trans_le s.q.hm
  have ha : 0 ≤ A := (inv_nonneg.mpr P.hα.le).trans b.par.alpha
  have hb : 0 ≤ energyCoeff (signingWidth C C') s.c₁ s.c₁ := by unfold energyCoeff; positivity
  refine ⟨b.law.late,b.noninitial,b.law.cp.le,z.hd,by positivity,
    by linarith only [h₁],hb,δ.direct,δ.cf,δ.ch,δ.miss,?_,δ.rows,?_,?_⟩
  · rw [div_le_iff₀ hm]
    linarith only [δ.marks]
  · rw [rpow_neg_varsigma ht z.hd,←mul_div_assoc,mul_one,div_le_iff₀ hs]
    linarith only [δ.small,δ.rows]
  · have hl : T N^(-2*varsigma N z.D) ≤ 1/slack N z.D :=
      (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith only [hv] :
        -2*varsigma N z.D ≤ -varsigma N z.D)).trans_eq (rpow_neg_varsigma ht z.hd)
    refine (mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 4*energyCoeff (signingWidth C C') s.c₁ s.c₁ by positivity)).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hs]
    linarith only [δ.lift]

end StageState
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §11. Choosing all bounds after the assignment levels have been fixed -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.StageState
open Finset Real Tests Reserved LateSign LiftEnergy Preparation Filter
open Slicing.Body (signingConstant)
open Tests.Stage (fixedBand fixedRows fixedThreshold fixedMass fixedTau)
open Signing (failCoeff)
open scoped Classical
variable {N n k : ℕ} {C C' c μ M Cf Ch H ε C₀ C₂ K κ A Cd cτ D : ℝ} {l₀ : ℕ}

def widthLimit (c K : ℝ) := 8*(2*(4*signingConstant+K)+1)/c

def totalLimit (C C' c A H Cf Ch C₂ : ℝ) :=
  max 11 (max (1+C₂) (failCoeff Cf Ch
    (fixedRows c A+112*energyCoeff (signingWidth C C') c c) 461 H (65*A)))

def tauLimit (C c M : ℝ) := 1/(1+4*(1+C^2)+|fixedTau C c M|)

theorem tauLimit_pos (C c M : ℝ) : 0 < tauLimit C c M := by unfold tauLimit; positivity

def slackLimit (C C' c M μ A C₀ K : ℝ) (l₀ : ℕ) (κ : ℝ) :=
  max (fixedThreshold (signingWidth C C') c C μ A (fixedMass C c M) K
      (830000*1^2*(2*((l₀:ℝ)+1/κ^2))))
    (max (202*(4*signingConstant+K+1)/c)
    (max (2000*C₀) (4000*energyCoeff (signingWidth C C') c c)))

structure Allowed (C c M Cf Ch H ε : ℝ) : Prop where
  large : 42949672960 ≤ C
  pos : 0 < c
  gap : c ≤ 3/4*Real.exp (-10)
  cf : 4*461 ≤ Cf
  ch : 8*(461+2*Cf) ≤ Ch
  miss : ε ≤ 1/8
  marks : 500*Ch*H ≤ M
  level : 400000*C/c^2 ≤ M

theorem tau_scale (ht : 1 ≤ T N) (ht' : 1/cτ ≤ T N)
    (hτ : 0 < cτ) (hτ' : cτ ≤ tauLimit C c M) :
    4*(1+C^2)*tau N cτ ≤ 1 ∧ tau N cτ*(fixedTau C c M*T N) ≤ 1 ∧
    1/T N^2 ≤ 1*tau N cτ := by
  have hp := zero_lt_one.trans_le ht
  have hu := (le_div_iff₀ (by positivity :
    0 < 1+4*(1+C^2)+|fixedTau C c M|)).mp hτ'
  rw [tau]
  refine ⟨?_,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hp,one_mul]
    linarith only [ht,hu,hτ,mul_nonneg hτ.le (abs_nonneg (fixedTau C c M))]
  · rw [show cτ/T N*(fixedTau C c M*T N) = cτ*fixedTau C c M by field_simp]
    linarith only [hu,hτ,mul_le_mul_of_nonneg_left (le_abs_self (fixedTau C c M)) hτ.le,
      mul_nonneg hτ.le (sq_nonneg C)]
  · rw [one_mul,div_le_div_iff₀ (by positivity) hp,one_mul,sq,←mul_assoc]
    exact le_mul_of_one_le_left hp.le
      (by simpa only [mul_comm] using (div_le_iff₀ hτ).mp ht')

def Numerics (N : ℕ) (D C C' c M μ Cf Ch A H ε Cd C₀ C₂ K : ℝ)
    (l₀ : ℕ) (κ τ : ℝ) : Prop :=
  FixedRates N D C C' μ c M τ A 60 (fixedRows c A) C₀ 1 C₂ K l₀ κ ∧
  Remaining N D C C' c M Cd Cf Ch A 60 (fixedRows c A) K 461 C₀ H ε

theorem choose_rates (a : Allowed C c M Cf Ch H ε)
    (hw : widthLimit c K ≤ Cd) (h₀ : totalLimit C C' c A H Cf Ch C₂ ≤ C₀)
    (hτ : 0 < cτ) (hτ' : cτ ≤ tauLimit C c M)
    (ht : 1 ≤ T N) (ht' : 1/cτ ≤ T N)
    (hs : slackLimit C C' c M μ A C₀ K l₀ κ ≤ slack N D) :
    Numerics N D C C' c M μ Cf Ch A H ε Cd C₀ C₂ K l₀ κ (tau N cτ) := by
  simp only [totalLimit,max_le_iff] at h₀
  simp only [slackLimit,max_le_iff] at hs
  obtain ⟨h₁,h₂,h₃⟩ := tau_scale ht ht' hτ hτ'
  obtain ⟨hbase,hsplit,hfail⟩ := h₀
  obtain ⟨hfixed,hrecent,hsmall,hlift⟩ := hs
  exact ⟨⟨a.large,a.gap,hsplit,le_rfl,hbase,h₁,h₂,h₃,a.level,le_rfl,hfixed⟩,
    ⟨(div_le_iff₀ a.pos).mp hw,
      ((div_le_iff₀ a.pos).mp hrecent).trans_eq (mul_comm _ _),by norm_num,a.cf,
      a.ch,a.miss,a.marks,hfail,hsmall,hlift⟩⟩

theorem eventual_rates {ι : Type*} {F : Filter ι} {u : ι → ℕ} {v : ι → ℝ}
    (hu : Tendsto u F atTop) (hv : Tendsto v F atTop)
    (a : Allowed C c M Cf Ch H ε)
    (hw : widthLimit c K ≤ Cd) (h₀ : totalLimit C C' c A H Cf Ch C₂ ≤ C₀)
    (hτ : 0 < cτ) (hτ' : cτ ≤ tauLimit C c M) (μ : ℝ) (l₀ : ℕ) (κ : ℝ) :
    ∀ᶠ i in F, Numerics (u i) (v i) C C' c M μ Cf Ch A H ε Cd C₀ C₂ K l₀ κ
      (tau (u i) cτ) := by
  filter_upwards [(tendsto_T.comp hu).eventually (eventually_ge_atTop 1),
    (tendsto_T.comp hu).eventually (eventually_ge_atTop (1/cτ)),
    (slack_grows hu hv).eventually (eventually_ge_atTop
      (slackLimit C C' c M μ A C₀ K l₀ κ))] with i hi hj hk
  exact choose_rates a hw h₀ hτ hτ' hi hj hk

end Slicing.Paper.Correction.Dyadic.StageState
end
end

@[expose] public section

/-! # §§8 and 11. The two score coefficients can be fixed before passing to large N -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Slicing.RealMove
open Motion.Driver (phiCoeff)
namespace Fixed

def phiMax (C : ℝ) := max (phiCoeff C 3) (phiCoeff C 8)

theorem choose_small (A B D : ℝ) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ A*x ≤ 1 ∧ B*x ≤ 1 ∧ D*x ≤ 1 := by
  let Z := 1 + |A| + |B| + |D|
  have he : 1 ≤ Z := by
    unfold Z
    linarith only [abs_nonneg A,abs_nonneg B,abs_nonneg D]
  have hz := zero_lt_one.trans_le he
  refine ⟨1/Z,one_div_pos.mpr hz,(one_div_le_one_div_of_le zero_lt_one he).trans
    (by norm_num),?_,?_,?_⟩
  all_goals
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hz,one_mul]
    unfold Z
    linarith only [abs_nonneg A,abs_nonneg B,abs_nonneg D,
      le_abs_self A,le_abs_self B,le_abs_self D]

theorem second_exists (C c₁ c : ℝ) :
    ∃ cp : ℝ, 0 < cp ∧ 10^9*cp ≤ 1/1000 ∧ cp*(4*angularConstant) ≤ 1/200 ∧
      cp*piExitConst C c₁ c ≤ 1/10000 := by
  obtain ⟨x,hx,_,ha,hb,hd⟩ := choose_small (10^12) (800*angularConstant)
    (10000*piExitConst C c₁ c)
  exact ⟨x,hx,by linarith only [ha],by linarith only [hb],by linarith only [hd]⟩

private theorem first_cap (C c₁ M F : ℝ) :
    ∃ cτ : ℝ, 0 < cτ ∧ cτ ≤ 1 ∧ cτ ≤ StageState.tauLimit C c₁ M ∧
      16*phiConstant*cτ ≤ 1/100 ∧ F*cτ ≤ 1/10000 := by
  have h := StageState.tauLimit_pos C c₁ M
  obtain ⟨x,hx,hx',ha,hb,hd⟩ := choose_small (1600*phiConstant) (10000*F)
    (1/StageState.tauLimit C c₁ M)
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ h,one_mul] at hd
  exact ⟨x,hx,hx',hd,by linarith only [ha],by linarith only [hb]⟩

theorem first_exists (C c₁ M : ℝ) :
    ∃ cτ : ℝ, 0 < cτ ∧ cτ ≤ 1 ∧ cτ ≤ StageState.tauLimit C c₁ M ∧
      16*phiConstant*cτ ≤ 1/100 ∧ phiMax C*cτ ≤ 1/10000 :=
  first_cap C c₁ M (phiMax C)

end Fixed

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§8–11. Simultaneous dimension-independent choices -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Slicing.RealMove
open Motion.Driver (phiCoeff)
namespace Fixed
variable {C c₁ cR c α Cf Ch ε : ℝ}
open StageState (Allowed widthLimit tauLimit totalLimit slackLimit)

structure Model (C c₁ cR c α Cf Ch ε : ℝ) where
  H : ℝ
  M : ℝ
  cp : ℝ
  cτ : ℝ
  C' : ℝ
  A : ℝ
  Cd : ℝ
  C₀ : ℝ
  v : Widths C M ε
  eligible : Allowed C c₁ M Cf Ch H ε
  small : cR ≤ 1/324
  ep : 0 < ε
  cap : marks C c₁ cR ≤ H
  Mpos : 1 ≤ M
  ppos : 0 < cp
  penalty : 10^9*cp ≤ 1/1000
  angle : cp*(4*angularConstant) ≤ 1/200
  pi : cp*piExitConst C c₁ c ≤ 1/10000
  tpos : 0 < cτ
  tone : cτ ≤ 1
  tau : cτ ≤ tauLimit C c₁ M
  scale : 16*phiConstant*cτ ≤ 1/100
  phi : phiMax C*cτ ≤ 1/10000
  coeff : frame43 C c₁ cR cp M ≤ C'
  sum : amplitude C C' (moments C c₁ cR) M α v.K v.κ v.l₀ ≤ A
  growth : widthLimit c₁ v.K ≤ Cd
  total : totalLimit C C' c₁ A H Cf Ch (phiMax C) ≤ C₀

theorem model_exists (hC : 42949672960 ≤ C) (hc : 0 < c₁)
    (hg : c₁ ≤ 3/4*Real.exp (-10)) (hr : cR ≤ 1/324)
    (hf : 4*461 ≤ Cf) (hh : 8*(461+2*Cf) ≤ Ch)
    (he : 0 < ε) (he' : ε ≤ 1/8) : Nonempty (Model C c₁ cR c α Cf Ch ε) := by
  let H := marks C c₁ cR
  let M := max 1 (max (500*Ch*H) (400000*C/c₁^2))
  have hm : 1 ≤ M := le_max_left _ _
  obtain ⟨v⟩ := widths_exist (by linarith only [hC] : 0 < C) (zero_lt_one.trans_le hm) he
  obtain ⟨cp,hp,hp₁,hp₂,hp₃⟩ := second_exists C c₁ c
  obtain ⟨cτ,ht,ht₁,ht₂,ht₃,ht₄⟩ := first_exists C c₁ M
  let C' := frame43 C c₁ cR cp M
  let A := amplitude C C' (moments C c₁ cR) M α v.K v.κ v.l₀
  let Cd := widthLimit c₁ v.K
  let C₀ := totalLimit C C' c₁ A H Cf Ch (phiMax C)
  have ha : Allowed C c₁ M Cf Ch H ε := ⟨hC,hc,hg,hf,hh,he',
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩
  exact ⟨⟨H,M,cp,cτ,C',A,Cd,C₀,v,ha,hr,he,le_rfl,hm,hp,hp₁,hp₂,hp₃,ht,ht₁,ht₂,ht₃,
    ht₄,le_rfl,le_rfl,le_rfl,le_rfl⟩⟩

namespace Model
variable (m : Model C c₁ cR c α Cf Ch ε)

def limit :=
  max (1/m.cτ) (max m.v.dimension
    (max (threshold C m.C' c₁ cR m.v.K m.v.δ m.A ε)
      (slackLimit C m.C' c₁ m.M 1 m.A m.C₀ m.v.K m.v.l₀ m.v.κ)))

end Model
end Fixed

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§6–11. Applying the fixed coefficients at any compatible input -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Slicing.RealMove
open Motion.Driver (phiCoeff)
namespace Fixed.Model
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {P : Height.Params s.data} {C c₁ cR c α Cf Ch ε D J : ℝ}
    (m : Model C c₁ cR c α Cf Ch ε)

structure Valid (m : Model C c₁ cR c α Cf Ch ε) (D : ℝ) (s : MaxInput N n k ι)
    (P : Height.Params s.data) : Prop where
  dim : m.limit ≤ slack N D
  gap : s.c₁ = c₁
  cR_eq : P.cR = cR
  c_eq : P.c = c
  a_eq : P.α = α
  mass : s.q.M = m.M
  growth : s.q.Cd = m.Cd
  cp : s.cp = m.cp
  τ : s.τ = Paper.tau N m.cτ
  cf : s.d.Cf = Cf
  ch : s.d.Ch = Ch

namespace Valid
variable {m} (g : Valid m D s P)

include g

theorem size : m.limit ≤ T N := g.dim.trans ((min_le_right _ _).trans
  (Real.rpow_le_self_of_one_le s.q.tg (by norm_num)))

theorem widths : m.v.dimension ≤ T N :=
  (le_max_left _ _).trans ((le_max_right _ _).trans g.size)

def tuning (hD : 1 < D) (hJ : 1 ≤ J) :
    EarlyTuning (m.v.rows N hD hJ) ε :=
  m.v.tuning hD hJ m.eligible.miss s.q.tg s.q.hl g.widths

theorem choices (hD : 1 < D) (hJ : 1 ≤ J) :
    Choices s P (g.tuning hD hJ) C m.C' m.A m.H := by
  have ht := s.q.tp
  have h₁ := m.eligible
  refine ⟨h₁.large,g.gap.symm ▸ h₁.pos,g.gap.symm ▸ h₁.gap,g.cR_eq.symm ▸ m.small,
    m.ep,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [g.gap,g.cR_eq]; exact m.cap
  · rw [g.mass]; exact m.v.error
  · rw [g.mass]; exact m.v.row
  · rw [g.gap,g.cR_eq,g.cp,g.mass]; exact m.coeff
  · rw [g.gap,g.cR_eq,g.mass,g.a_eq]; exact m.sum
  · rw [g.growth,g.gap]; exact (div_le_iff₀ h₁.pos).mp m.growth
  · rw [g.cp]; exact m.penalty
  · rw [g.cp]; exact m.angle
  · rw [g.τ,Paper.tau]; exact div_le_self m.tpos.le s.q.tg |>.trans m.tone
  · rw [g.τ,Paper.tau,← mul_div_assoc,← div_div]
    exact div_le_div_of_nonneg_right m.scale ht.le
  · rw [g.gap,g.cR_eq]
    exact (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans g.dim))

theorem exit :
    s.cp*piExitConst C s.c₁ P.c ≤ 1/10000 ∧
      phiMax C*s.τ*s.d.T ≤ 1/10000 := by
  rw [g.cp,g.gap,g.c_eq,g.τ,s.hT,Paper.tau,mul_assoc,div_mul_cancel₀ _ s.q.tp.ne']
  exact ⟨m.pi,m.phi⟩

theorem prices :
    StageState.Numerics N D C m.C' s.c₁ s.q.M 1 s.d.Cf s.d.Ch m.A m.H ε
      s.q.Cd m.C₀ (phiMax C) m.v.K m.v.l₀ m.v.κ s.τ := by
  rw [g.gap,g.mass,g.cf,g.ch,g.growth,g.τ]
  apply StageState.choose_rates m.eligible m.growth m.total m.tpos m.tau s.q.tg
    ((le_max_left _ _).trans g.size)
  exact (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans g.dim))

end Valid
end Fixed.Model

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§6–9. The same column widths in the two preparations -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Slicing.RealMove
open Motion.Driver (phiCoeff)
namespace Fixed.Model
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {P : Height.Params s.data} {C c₁ cR c α Cf Ch ε D J : ℝ}

variable {z : RowWidths N} {m : Model C c₁ cR c α Cf Ch ε}

structure Fits (m : Model C c₁ cR c α Cf Ch ε) (t : EarlyTuning z ε) : Prop where
  cw : z.cw = m.v.cw
  ce : z.ce = m.v.ce
  cu : z.cu = m.v.cu
  K : t.K = m.v.K
  κ : t.κ = m.v.κ
  δ : t.δ = m.v.δ
  l₀ : t.l₀ = m.v.l₀

theorem Valid.fits (g : m.Valid D s P) (hD : 1 < D) (hJ : 1 ≤ J) :
    m.Fits (g.tuning hD hJ) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Valid.with_tuning (g : m.Valid z.D s P)
    {t : EarlyTuning z ε} (f : m.Fits t) : Choices s P t C m.C' m.A m.H := by
  have h := g.choices z.hd z.hj
  refine ⟨h.frame,h.cpos,h.small,h.radius,h.epsilon,h.cap,?_,?_,h.coeff,
    ?_,?_,h.penalty,h.angle,h.tau_le,h.tau,?_⟩
  · rw [f.ce]; exact h.error
  · rw [f.cw,f.cu]; exact h.row
  · rw [f.K,f.κ,f.l₀]; exact h.sum
  · rw [f.K]; exact h.growth
  · rw [f.K,f.δ]; exact h.size

end Fixed.Model

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§5–7. Constants for the two early stages, chosen before the restart factor -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Slicing.RealMove
open Slicing.Body (signingConstant signingConstant_pos)
namespace Fixed.Model
variable {C c₁ cR c α Cf Ch ε J : ℝ} {m : Model C c₁ cR c α Cf Ch ε}
  {f : Family}

structure SeedData (m : Model C c₁ cR c α Cf Ch ε) where
  K : ℝ
  G : ℝ
  hK : 100 ≤ K
  hK' : 1+4*C ≤ K
  clip : 10^8*(Real.log K+1)*Real.sqrt cR ≤ 1
  hc : 0 < c
  hc' : c ≤ cR/2
  hα : 0 < α
  hα' : α ≤ cR/2
  bound : C ≤ G
  cuts : 1006632960/cR ≤ G
  falls : Radial.coeff C 1 cR ≤ G

namespace SeedData
variable (d : SeedData m)

theorem cd_pos (m : Model C c₁ cR c α Cf Ch ε) : 0 < m.Cd := by
  have := m.v.hK
  have := signingConstant_pos
  have := m.eligible.pos
  apply lt_of_lt_of_le _ m.growth
  unfold StageState.widthLimit
  positivity

def opening (m : Model C c₁ cR c α Cf Ch ε) (J : ℝ) :=
  172/(m.v.cu/Real.sqrt J)^2 + 1/(1/8*(m.v.cw*m.v.ce))^2

def seedLimit (J : ℝ) :=
  max m.limit (max d.K (max J (max (opening m J + 1) (max (9*m.Cd)
    (max m.M (max (1/c₁) (max (1/α) (max (1/cR) (3000*Ch*d.G)))))))))

theorem opening_pos (m : Model C c₁ cR c α Cf Ch ε) (hJ : 1 ≤ J) :
    0 < opening m J := by
  have := m.v.hu
  have := m.v.hw
  have := m.v.he
  have := zero_lt_one.trans_le hJ
  unfold opening
  positivity

theorem free (hD : 1 < f.D) (hJ : 1 ≤ J) (h : d.seedLimit J ≤ slack f.n f.D) :
    f.k*Family.openingFactor (m.v.rows f.n hD hJ)/f.initialPrice < f.n := by
  have hp := opening_pos m hJ
  have hd : opening m J + 1 ≤ Real.sqrt f.D := by
    have hh := h.trans (show slack f.n f.D ≤ Real.sqrt f.D from min_le_left _ _)
    simp only [seedLimit,max_le_iff] at hh
    exact hh.2.2.2.1
  have hh : opening m J ^ 2 < f.D := (Real.lt_sqrt hp.le).mp (by linarith only [hd])
  rw [mul_comm]
  exact (f.pins_lt_minimum hp hh).trans_le (Nat.cast_le.mpr f.minimum_le)

theorem grow (hT : T f.n ^ 3 ≤ L f.n) (hd : 9*m.Cd ≤ T f.n) :
    1 ≤ Paper.growth f.n m.Cd ∧ Paper.growth f.n m.Cd ≤ 10/9 := by
  have hc := cd_pos m
  have hl := Real.sqrt_pos.mpr (zero_lt_one.trans_le f.large)
  have hT' : T f.n ≤ Real.sqrt (L f.n) :=
    Real.le_sqrt_of_sq_le ((pow_le_pow_right₀ (by linarith only [f.logs] : 1 ≤ T f.n)
      (by decide : (2:ℕ) ≤ 3)).trans hT)
  have hb : m.Cd/Real.sqrt (L f.n) ≤ 1/9 :=
    (div_le_iff₀ hl).mpr (by linarith only [hd,hT'])
  rw [Paper.growth,oldWidth,← mul_div_assoc,mul_one]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith only [hb]

end SeedData
end Fixed.Model

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §7. Initialization with the same parameters as the late phase -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Correction.Dyadic.Fixed.Model.SeedData
open Finset
open scoped Classical
variable {C c₁ cR c α Cf Ch ε J : ℝ} {m : Model C c₁ cR c α Cf Ch ε}
  {f : Family} (d : SeedData m)

def plan (ℓ : ℕ) (hℓ : 0 < ℓ) (hD : 1 < f.D) (hJ : 1 ≤ J)
    (h : d.seedLimit J ≤ slack f.n f.D) (hT : T f.n^3 ≤ L f.n) (C₀ : ℝ)
    (hC : 24583 ≤ C₀) : Family.Seed.Plan f (m.v.rows f.n hD hJ) := by
  have ht : 1 < T f.n := by linarith only [f.logs]
  have hs := h.trans ((min_le_right _ _).trans
    (Real.rpow_le_self_of_one_le ht.le (by norm_num)))
  simp only [seedLimit,max_le_iff] at hs
  obtain ⟨hm,_,_,_,hd,hM,hgap,hα,hR,hG⟩ := hs
  have hw : m.v.dimension ≤ T f.n := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hp := price_bounds f.large ht hD
  have hgr := grow hT hd
  refine ⟨ℓ,m.M,m.Cd,C₀,C,Cf,Ch,m.cp,Paper.tau f.n m.cτ,c₁,cR,c,α,ε,d.G,
    m.v.tuning hD hJ m.eligible.miss ht.le f.large hw,hℓ,rfl,hp.1,hp.2,hT,
    m.Mpos,hM,hgr.1,hgr.2,by linarith only [hC],m.ppos.le,
    (tau_pos (zero_lt_one.trans ht) m.tpos).le,m.eligible.pos,?_,d.hc,d.hc',d.hα,d.hα',hgap,
    m.small,hα,by linarith only [m.eligible.cf],by linarith only [m.eligible.ch],
    by linarith only [m.eligible.large],d.bound,d.cuts,d.falls,hG⟩
  have hpR : 0 < cR := by linarith only [d.hc,d.hc']
  apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le f.large) 12)).mpr
  exact (div_le_iff₀' hpR).mp (hR.trans ((Real.log_le_self
    (zero_le_one.trans f.large)).trans (le_self_pow₀ f.large (by decide))))

theorem start (ℓ : ℕ) (hℓ : 0 < ℓ) (hD : 1 < f.D) (hJ : 1 ≤ J)
    (h : d.seedLimit J ≤ slack f.n f.D) (hT : T f.n^3 ≤ L f.n) (C₀ : ℝ)
    (hC : 24583 ≤ C₀) :
    let p := d.plan ℓ hℓ hD hJ h hT C₀ hC
    ∃ u : f.Seed (m.v.rows f.n hD hJ),
      m.Valid f.D (p.input u) (p.params u) ∧ m.Fits p.tune := by
  intro p
  obtain ⟨u⟩ := p.exists_seed (d.free hD hJ h)
  refine ⟨u,⟨(le_max_left _ _).trans h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end Slicing.Paper.Correction.Dyadic.Fixed.Model.SeedData
end
end

@[expose] public section

/-! # §§1,6–7,12. A signed early input with common constants and a coordinate bound -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Finset Signing EarlyStep RealMove
open scoped Classical
variable {f : Family} {b : RowWidths f.n} {i j : ℕ} {second : Bool}

structure Setup (f : Family) (b : RowWidths f.n) where
  p : Family.Seed.Plan f b
  A : ℝ
  K : ℝ
  cal : Calendar f b.J
  clock : p.ℓ = lateStart f b.J
  radius : 1/T f.n ≤ p.cR
  delta : 1 ≤ p.tune.δ*L f.n
  J : 10000 ≤ b.J
  fit : Real.sqrt b.J*b.cu ≤ b.cw*b.ce*T f.n
  reserve : 1 ≤ b.W₀^2*p.tune.δ^2*L f.n^34
  gap : p.c₁ ≤ 3/4*Real.exp (-10)
  frame : 42949672960 ≤ p.C
  hN : 100 ≤ f.n
  hcp : p.cp ≤ 1
  hτ : p.τ ≤ 1
  large : (1+p.C/p.c₁^2)*(1+phiConstant)*(1+p.M^2) ≤ L f.n
  phi : phiConstant ≤ (f.n:ℝ)
  hK : 100 ≤ K
  hK' : 1+4*p.C ≤ K
  clip : 10^8*(Real.log K+1)*Real.sqrt p.cR ≤ 1
  hL : K ≤ L f.n
  hC : 24583 ≤ p.C₀
  power : T f.n^300 ≤ L f.n
  width : 4/p.c₁ ≤ T f.n
  initial : Family.openingFactor b + 2*markFactor b p.tune.l₀ ≤ A
  bound : p.G ≤ A
  rate : 100*EarlyStep.rate p.C p.c₁ p.M b.cw b.ce p.G (markFactor b p.tune.l₀) ≤ A
  available : 4*A*capacity p.C₀ b.J*f.k/f.initialPrice < f.n

namespace Setup
variable (d : Setup f b)
theorem pos : 0 < d.A := by linarith only [d.frame,d.p.bound,d.bound]
theorem number : 1 ≤ d.p.C₀ := by linarith only [d.hC]
theorem overall (hj : j ≤ 2) {x : ℝ} (hx : x ≤ 501) :
    limit f d.p.C₀ b.J j x ≤ capacity d.p.C₀ b.J*(f.k*f.initialPrice) :=
  limit_le d.p.positive d.number b.hj hj hx
end Setup

variable {d : Setup f b}

structure Node (d : Setup f b) (j : ℕ) where
  ι : Type
  s : MaxInput f.n f.n f.k ι
  P : Height.Params s.data
  a : EarlyStep P b d.p.ε d.p.G
  x : SignedFace f
  fixed : a.face = univ \ x.fixed
  point : s.x = x.x
  rows : s.rows = x.rows s.target
  box : ∀ l ∉ x.fixed, |x.x l| + 27/100*s.d.r ≤ 3/100*((j:ℝ)+1)
  clock : s.q.lateStart = lateStart f b.J
  budget : s.HasBudget
  life : s.q.Lifetime s.rows
  within : Within s b a.weight d.A x.fixed.card
  tune : a.tune = d.p.tune
  frame : a.C = d.p.C
  gap : s.c₁ = d.p.c₁
  cR : P.cR = d.p.cR
  c : P.c = d.p.c
  alpha : P.α = d.p.α
  M : s.q.M = d.p.M
  Cd : s.q.Cd = d.p.Cd
  cp : s.cp = d.p.cp
  tau : s.τ = d.p.τ
  cf : s.d.Cf = d.p.Cf
  ch : s.d.Ch = d.p.Ch

namespace Node
variable (u : Node d j)

def Overall := scale u.s ≤ capacity d.p.C₀ b.J*(f.k*f.initialPrice)

theorem radius_bound (hj : j ≤ 2) (l) (hl : l ∈ u.a.face) :
    |u.s.x l| + u.s.d.r/4 ≤ 1/10 := by
  rw [u.fixed] at hl
  rw [u.point]
  have ht : (j:ℝ) ≤ 2 := by exact_mod_cast hj
  linarith only [ht,u.box l (mem_sdiff.mp hl).2,u.s.d.r_nn]

theorem ready (hj : j ≤ 2)
    (hw : u.a.one = true → u.s.q.now+1+⌈150*T f.n⌉₊ ≤ u.s.q.lateStart) :
    u.a.ReadyNext := by
  refine ⟨by rw [u.tune]; exact d.delta,hw,u.life,by rw [u.clock]; exact d.cal.time,
    by rw [u.gap]; exact d.gap,by rw [u.frame]; linarith only [d.frame],?_,d.hN,
    u.cp.trans_le d.hcp,u.tau.trans_le d.hτ,?_,d.phi⟩
  · exact fun l hl => by linarith only [u.radius_bound hj l hl,u.s.d.r_nn]
  rw [u.frame,u.gap,u.M,u.s.hL]
  exact d.large

theorem bounds (ht : u.a.Timed) (hc : ∀ w : Move u.s.data, (u.a.proposal w).Counts) :
    u.a.Bounds d.A := by
  refine ⟨⟨ht,d.fit,by rw [u.tune]; exact d.reserve,hc⟩,d.bound,?_⟩
  unfold currentRate weight
  rw [u.frame,u.gap,u.M,u.tune]
  exact d.rate

theorem size (ho : u.Overall) (h : u.a.Bounds d.A) (w : Move u.s.data) :
    u.a.deletedBound w < u.a.face.card := by
  have hh := (h.unfinished w u.within).trans (mul_le_mul_of_nonneg_left ho
    (by have := d.pos; positivity : 0 ≤ 4*d.A))
  rw [d.p.dimension] at hh
  have hp := d.p.positive
  have hm := (div_lt_iff₀ hp).mp d.available
  have hn : (u.x.fixed.card:ℝ)+u.a.deletedBound w < f.n := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg f.initialPrice)
    change ((u.x.fixed.card:ℝ)+u.a.deletedBound w)*Paper.price f.n f.D^2 < _
    exact hh.trans_lt (by change 4*d.A*(capacity d.p.C₀ b.J*(f.k*f.initialPrice)) < _
                          linarith only [mul_lt_mul_of_pos_right hm hp])
  have hf : u.x.fixed.card ≤ f.n := by simpa using card_le_univ u.x.fixed
  rw [u.fixed,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,Nat.cast_sub hf]
  linarith only [hn]

def order := u.a.start.order u.P

theorem run (ho : u.Overall) (h : u.a.Bounds d.A) (r : NextRates u.P) :
    ∃ w : Move u.s.data, Nonempty (u.a.Result w u.order r d.p.C₀) := by
  have h₀ : 0 < f.n := f.pos.trans_le f.le
  refine u.a.run u.order r (u.size ho h) (by norm_num : (0:ℝ) ≤ 8193)
    (by linarith only [d.hC]) ?_
  exact u.a.exit ⟨0,h₀⟩ d.hK (by rw [u.cR]; exact d.clip)
    (by rw [u.frame]; exact d.hK') (by rw [u.s.hL]; exact d.hL)

end Node
end Slicing.Paper.Run
end
end

@[expose] public section

/-! # §1. The three intervals of the early schedule -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Finset Signing EarlyStep
open scoped Classical
variable {f : Family} {b : RowWidths f.n} {i j : ℕ} {second : Bool}
variable {d : Setup f b}

def massK (C c : ℝ) := max (2*C) (256*C/c^2)

structure One (u : Node d (runIndex second)) (i : ℕ) : Prop where
  phase : PhaseOneAt u.P (base f b.J second) i
  time : u.s.q.now = offset f second + i
  index : i < length f b.J second
  first : u.a.one = true
  stage : u.a.outgoing = Run.stage second
  last : u.a.last = decide (i+1 = length f b.J second)
  labels : ∀ l ∈ u.s.q.I, u.s.q.phaseOne l = true
  prev : u.s.q.PreviousBudget
  budget : scale u.s ≤ limit f d.p.C₀ b.J (runIndex second) (∑ l ∈ range i, phaseOneA f.n l)

structure Two (u : Node d 2) (i : ℕ) : Prop where
  phase : PhaseTwoAt u.P (f.lastPrice b.J) i
  index : i < earlyEnd f.n
  second : u.a.one = false
  stage : u.a.outgoing = outTwo f.n i
  last : u.a.last = false
  mass : u.s.MassHistory (massK u.a.C u.s.c₁) i
  births : u.s.q.UnitBirths
  past : ∀ l < u.s.q.now, u.s.q.now ≤ l+i → u.s.q.pAt (l+1) = 2*u.s.q.pAt l
  baseline : u.s.Baseline u.a.C 1
  budget : scale u.s ≤ limit f d.p.C₀ b.J 2 (∑ l ∈ range i, aTwo f.n l)

namespace One
variable {u : Node d (runIndex second)} (h : One u i)
include h

theorem overall : u.Overall :=
  h.budget.trans (d.overall (by cases second <;> decide) (d.cal.one_sum h.index.le))

theorem bounds : u.a.Bounds d.A := by
  apply u.bounds
  · cases second
    · left
      refine ⟨h.first,?_⟩
      rw [h.phase.radius]
      exact d.cal.firstRuns.first_radius _ h.index.le
    right
    rw [h.phase.base,d.p.dimension]
    exact (le_mul_of_one_le_left
      (mul_nonneg d.p.positive.le (pow_nonneg (by linarith only [f.logs]) 3))
      b.hj).trans d.cal.firstRuns.restart.1
  intro w
  refine ⟨by rw [(u.a.levels w).upper]; linarith only [u.a.frame],
    MaxInput.exception_bound u.budget,?_,h.prev,fun _ => h.labels,fun _ => u.a.plateau⟩
  intro l hl he
  rw [h.labels l hl] at he
  contradiction

theorem ready : u.a.ReadyNext := by
  apply u.ready (by cases second <;> decide)
  intro _
  rw [u.clock,h.time,lateStart,earlyEnd]
  have hi := h.index
  cases second <;> simp only [offset,length,Bool.false_eq_true,↓reduceIte] at hi ⊢ <;> omega

theorem before : u.s.q.now+1 < u.s.q.lateStart := by
  have hw := h.ready.wait h.first
  have hl : 0 < ⌈150*T f.n⌉₊ := Nat.ceil_pos.mpr (by linarith only [f.logs])
  omega

theorem top : b.J*(2*u.s.d.p) ≤ (f.n:ℝ)^2 := by
  rw [h.phase.price]; exact d.cal.next_one h.index

theorem out : u.a.outgoing = .first ∨ u.a.outgoing = .second := by
  rw [h.stage]; cases second <;> simp [Run.stage]

end One

namespace Two
variable {u : Node d 2} (h : Two u i)
include h

theorem overall : u.Overall := h.budget.trans (d.overall le_rfl (d.cal.two_sum h.index.le))

theorem bounds : u.a.Bounds d.A := by
  apply u.bounds
  · right
    have hl := u.a.lambda
    rw [ite_eq_right (by simp [h.second])] at hl
    exact (two_timed b f.large d.p.cube).trans hl
  intro w
  exact h.mass.counts ((u.a.levels w).phase.trans h.second)
    (by rw [(u.a.levels w).upper]; linarith only [u.a.frame]) u.budget

theorem ready : u.a.ReadyNext := u.ready le_rfl (by simp [h.second])

theorem top : 2*u.s.d.p ≤ (f.n:ℝ)^2 := by
  rw [h.phase.price,← priceTwo_succ]
  exact d.cal.next_two h.index

theorem before (hi : i+1 < earlyEnd f.n) : u.s.q.now+1 < u.s.q.lateStart := by
  have ht := h.mass.time
  unfold earlyEnd at hi
  omega

theorem boundary (hi : i+1 = earlyEnd f.n) : u.s.q.now+1 = u.s.q.lateStart := by
  have ht := h.mass.time
  unfold earlyEnd at hi
  omega

end Two

theorem initial (d : Setup f b) : ∃ u : Node d (runIndex false), One (second:=false) u 0 := by
  obtain ⟨t⟩ := d.p.exists_seed (by
    have hd : Family.openingFactor b ≤ d.A :=
      (le_add_of_nonneg_right (by
        have := zero_lt_one.trans_le b.hj
        unfold markFactor; positivity : 0 ≤ 2*markFactor b d.p.tune.l₀)).trans d.initial
    have hs : d.A ≤ 4*d.A*capacity d.p.C₀ b.J :=
      (show d.A ≤ 4*d.A by linarith only [d.pos]).trans
        (le_mul_of_one_le_right (by linarith only [d.pos]) (cap_ge d.number b.hj))
    rw [mul_comm (f.k:ℝ)]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hd.trans hs) (Nat.cast_nonneg _)) d.p.positive.le).trans_lt d.available)
  let a := d.p.first t .first (decide (0+1 = length f b.J false))
  have box : ∀ l ∉ t.x.fixed, |t.x.x l| + 27/100*(d.p.input t).d.r ≤ 3/100*((runIndex false:ℝ)+1) := by
    intro l hl
    rw [t.zero l hl]
    change |(0:ℝ)| + 27/100*(1/9) ≤ 3/100*((0:ℕ)+1:ℝ)
    norm_num
  have life : (d.p.input t).q.Lifetime (d.p.input t).rows := fun l => l.elim
  let u : Node d (runIndex false) :=
    ⟨Empty,d.p.input t,d.p.params t,a,t.x,rfl,rfl,rfl,box,d.clock,d.p.hasBudget t,
      life,d.p.within t (zero_le_one.trans a.factor_ge) d.initial d.pos.le,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨u,?_,rfl,d.cal.length_pos false,rfl,rfl,rfl,fun l => l.elim,
    fun _ hi => (Nat.not_lt_zero _ hi).elim,?_⟩
  · exact ⟨d.p.positive,d.p.radius.trans (by norm_num),d.radius,(phaseOneA_zero f.logs).symm,
      (phaseOnePrice_zero _).symm,(phaseOneD_zero (by linarith only [f.logs])).symm,
      rfl,rfl,(d.p.early t).before_final⟩
  rw [range_zero,sum_empty]
  exact (initial_limit f d.p.C₀ b.J).le

end Slicing.Paper.Run
end
end

@[expose] public section

/-! # §§1,6–9. Continue on the realized signed face without any restart -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Finset Signing EarlyStep
open scoped Classical
variable {f : Family} {b : RowWidths f.n} {i j : ℕ} {second : Bool}
variable {d : Setup f b}

namespace Node
variable (u : Node d j) {w : Move u.s.data} {next : NextRates u.P}
    (z : u.a.Result w u.order next d.p.C₀)

theorem card (y : SignedFace f) (hy : y.fixed = u.x.fixed ∪ z.u.J) :
    (y.fixed.card:ℝ) ≤ u.x.fixed.card+(z.u.J.card:ℝ) := by
  rw [hy]
  exact_mod_cast card_union_le _ _

theorem box_step (y : SignedFace f) (hy : y.fixed = u.x.fixed ∪ z.u.J)
    (move : ∀ l ∉ y.fixed, |y.x l| ≤ |u.x.x l| + u.s.d.r/8) :
    ∀ l ∉ y.fixed, |y.x l| + 27/100*next.r ≤ 3/100*((j:ℝ)+1) := by
  intro l hl
  have hx : l ∉ u.x.fixed := fun h => hl (hy.symm ▸ mem_union_left _ h)
  linarith only [move l hl,u.box l hx,next.radius,u.s.d.r_nn]

theorem box_jump (y : SignedFace f) (hy : y.fixed = u.x.fixed ∪ z.u.J)
    (move : ∀ l ∉ y.fixed, |y.x l| ≤ |u.x.x l| + u.s.d.r/8) :
    ∀ l ∉ y.fixed, |y.x l| + 27/100*(1/9) ≤ 3/100*(((j+1:ℕ):ℝ)+1) := by
  intro l hl
  have hx : l ∉ u.x.fixed := fun h => hl (hy.symm ▸ mem_union_left _ h)
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [move l hl,u.box l hx,u.s.d.r_nn]

theorem step_limit {x : ℝ} (h : scale u.s ≤ limit f d.p.C₀ b.J j x) :
    2*u.s.q.p*z.f.nextB u.order b.D d.p.C₀ ≤ limit f d.p.C₀ b.J j (x+u.s.d.a) := by
  rw [z.product_eq]
  exact limit_step d.p.positive d.number b.hj u.P.ha.le h

end Node

set_option maxHeartbeats 2400000 in
theorem One.advance {u : Node d (runIndex second)} (h : One u i)
    (hi : i+1 < length f b.J second) :
    ∃ v : Node d (runIndex second), One v (i+1) := by
  obtain ⟨w,⟨z⟩⟩ := u.run h.overall h.bounds h.phase.rates
  let p : z.Continue := ⟨h.ready,h.before,
    (le_mul_of_one_le_left (mul_nonneg (by norm_num) u.s.d.p_pos.le) b.hj).trans h.top⟩
  have hl : u.a.last = false := h.last.trans (decide_eq_false hi.ne)
  let a := p.oneStep (phase:=h.phase) h.first h.out hl (Run.stage second)
    (decide (i+1+1 = length f b.J second))
  obtain ⟨y,hy,hp,hf,hr,hm,_⟩ := p.face_step u.x u.fixed u.point u.rows
  have he : u.a.outgoing.early := by rw [h.stage]; cases second <;> simp [Run.stage,RowStage.early]
  let v : Node d (runIndex second) :=
    ⟨u.ι ⊕ ℝ,p.input,p.oneParams,a,y,hf,hp,hr,u.box_step z y hy hm,u.clock,.inr p.beta,p.lifetime,
      p.within h.bounds d.number he hl u.within (u.card z y hy),
      u.tune,u.frame,u.gap,u.cR,u.c,u.alpha,u.M,u.Cd,u.cp,u.tau,u.cf,u.ch⟩
  refine ⟨v,p.scheduleOne,?_,hi,rfl,rfl,rfl,p.labels h.first h.labels,p.previous h.prev,?_⟩
  · change u.s.q.now+1 = _
    rw [h.time,Nat.add_assoc]
  change scale p.input ≤ _
  rw [scale,p.price,p.budget,sum_range_succ,← h.phase.amount]
  exact u.step_limit z h.budget

set_option maxHeartbeats 2400000 in
theorem Two.advance {u : Node d 2} (h : Two u i) (hi : i+1 < earlyEnd f.n) :
    ∃ v : Node d 2, Two v (i+1) := by
  obtain ⟨w,⟨z⟩⟩ := u.run h.overall h.bounds h.phase.rates
  let p : z.Continue := ⟨h.ready,h.before hi,h.top⟩
  have hout : u.a.outgoing = .earlyTwo := h.stage.trans (ite_eq_right hi.ne)
  let a := p.twoStep (phase:=h.phase) h.second hout h.mass
    (d.cal.toSchedule.lambda_lower (hi.le.trans d.cal.horizon)) (outTwo f.n (i+1)) false
  obtain ⟨y,hy,hp,hf,hr,hm,_⟩ := p.face_step u.x u.fixed u.point u.rows
  have he : u.a.outgoing.early := by simp [hout,RowStage.early]
  let v : Node d 2 :=
    ⟨u.ι ⊕ ℝ,p.input,p.twoParams h.mass,a,y,hf,hp,hr,u.box_step z y hy hm,u.clock,.inr p.beta,
      p.lifetime,p.within h.bounds d.number he h.last u.within (u.card z y hy),
      u.tune,u.frame,u.gap,u.cR,u.c,u.alpha,u.M,u.Cd,u.cp,u.tau,u.cf,u.ch⟩
  have hw : 4/u.s.c₁ ≤ T f.n := by rw [u.gap]; exact d.width
  have ht := (pow_le_pow_right₀ u.s.q.tg (by decide : (120:ℕ) ≤ 300)).trans d.power
  refine ⟨v,p.scheduleTwo h.mass,hi,rfl,rfl,rfl,p.mass h.mass h.second rfl u.budget,
    p.births h.mass h.second u.budget hw ht h.births,p.doubling h.past,p.twoBaseline h.mass h.second,?_⟩
  change scale p.input ≤ _
  rw [scale,p.price,p.budget,sum_range_succ,← h.phase.amount]
  exact u.step_limit z h.budget

end Slicing.Paper.Run
end
end

@[expose] public section

/-! # §12. Both restarts, with the price, age, radius and coordinate bounds carried along -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Finset Signing EarlyStep
open scoped Classical
variable {f : Family} {b : RowWidths f.n} {i j : ℕ} {second : Bool}
variable {d : Setup f b}

def Restarted (d : Setup f b) (second : Bool) : Prop :=
  if second then ∃ v : Node d 2, Two v 0
  else ∃ v : Node d (runIndex true), One (second:=true) v 0

set_option maxHeartbeats 3600000 in
theorem One.restart {u : Node d (runIndex second)} (h : One u i)
    (hi : i+1 = length f b.J second) : Restarted d second := by
  obtain ⟨w,⟨z⟩⟩ := u.run h.overall h.bounds h.phase.rates
  have hl : u.a.last = true := h.last.trans (decide_eq_true hi)
  let r : z.Restart second :=
    ⟨h.first,hl,h.phase.threshold,d.J,d.fit,h.ready.delta,h.ready.wait,
      u.life,h.ready.time,h.ready.gap,h.ready.frame,h.stage⟩
  have top : r.input.d.p ≤ (f.n:ℝ)^2 := by
    rw [r.input.hp,r.price,← u.s.hp]
    exact h.top
  have price : r.input.d.p = start f b.J second := by
    rw [r.input.hp,r.price,← u.s.hp,h.phase.price,← phaseOnePrice_succ,hi,restart_start]
  have hL : second = true → L f.n^200 ≤ r.input.d.Λ := by
    intro hs
    change L f.n^200 ≤ r.input.d.p
    rw [price,start,ite_eq_left hs]
    exact (pow_le_pow_right₀ f.large (by decide : (200:ℕ) ≤ 220)).trans d.cal.last_ge
  obtain ⟨y,hy,hp,hf,hr,hm,_⟩ := r.face_step h.ready u.x u.fixed u.point u.rows
  have hw := r.within h.bounds u.within (u.card z y hy) (Nat.cast_nonneg _)
  have hb : scale r.input ≤ limit f d.p.C₀ b.J (runIndex second+1) 0 := by
    have ht := u.step_limit z h.budget
    rw [h.phase.amount,← sum_range_succ] at ht
    have hh := limit_next d.p.positive d.number b.hj (d.cal.one_sum hi.le) ht
    rw [scale,r.price,r.budget]
    exact le_trans (le_of_eq (by ring)) hh
  let a := r.step h.ready top hL (if second then outTwo f.n 0 else .second)
    (if second then false else decide (0+1 = length f b.J true))
  let v : Node d (runIndex second+1) :=
    ⟨u.ι ⊕ ℝ,r.input,r.params,a,y,hf,hp,hr,u.box_jump z y hy hm,u.clock,.inr r.beta,r.lifetime,
      hw,u.tune,u.frame,u.gap,u.cR,u.c,u.alpha,u.M,u.Cd,u.cp,u.tau,u.cf,u.ch⟩
  cases second
  · have hph := r.scheduleOne rfl
    rw [price] at hph
    rw [Restarted,ite_eq_right (by decide)]
    refine ⟨v,hph,?_,d.cal.length_pos true,rfl,rfl,rfl,r.labels h.labels,r.previous h.prev,?_⟩
    · change u.s.q.now+1 = f.firstLength+0
      have hh : i+1 = f.firstLength := hi
      rw [h.time]
      change 0+i+1 = _
      omega
    rw [range_zero,sum_empty]
    exact hb
  have hph := r.scheduleTwo rfl
  rw [price] at hph
  have ht : u.s.q.lateStart = u.s.q.now+1+(plateauStart f.n+⌈150*T f.n⌉₊) := by
    rw [u.clock,h.time,lateStart,earlyEnd]
    have hh : i+1 = f.secondLength b.J := hi
    change _ = f.firstLength+i+1+_
    omega
  have hk : 0 ≤ massK u.a.C u.s.c₁ := by
    unfold massK
    exact le_max_of_le_left (mul_nonneg (by norm_num) u.a.rows.constants.2.le)
  rw [Restarted,ite_eq_left rfl]
  refine ⟨v,hph,d.cal.positive,rfl,rfl,rfl,r.mass h.labels h.prev hk ht,
    r.births h.labels,?_,r.baseline d.hN h.ready.hcp h.ready.hτ h.ready.large d.phi,?_⟩
  · intro j hj hj'
    omega
  rw [range_zero,sum_empty]
  exact hb

theorem first_run (second : Bool)
    (h : ∃ u : Node d (runIndex second), One u 0) : Restarted d second := by
  have step (i : ℕ) (hi : i < length f b.J second) :
      ∃ u : Node d (runIndex second), One u i := by
    induction i with
    | zero => exact h
    | succ i ih =>
      obtain ⟨u,hu⟩ := ih (by omega)
      exact hu.advance hi
  have hp := d.cal.length_pos second
  obtain ⟨u,hu⟩ := step (length f b.J second-1) (by omega)
  exact hu.restart (by omega)

theorem early_run (d : Setup f b) :
    ∃ (u : Node d 2) (i : ℕ), Two u i ∧ i+1 = earlyEnd f.n := by
  have h₁ := first_run false (initial d)
  have h₂ := first_run (d:=d) true (by simpa only [Restarted,Bool.false_eq_true,↓reduceIte] using h₁)
  have step (i : ℕ) (hi : i < earlyEnd f.n) : ∃ u : Node d 2, Two u i := by
    induction i with
    | zero => simpa only [Restarted,↓reduceIte] using h₂
    | succ i ih =>
      obtain ⟨u,hu⟩ := ih (by omega)
      exact hu.advance hi
  have hp := d.cal.positive
  obtain ⟨u,hu⟩ := step (earlyEnd f.n-1) (by omega)
  exact ⟨u,_,hu,by omega⟩

end Slicing.Paper.Run
end
end

@[expose] public section

/-! # §1. Absolute parameters for the entire early induction -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Finset Signing EarlyStep
open scoped Classical
variable {f : Family} {b : RowWidths f.n} {i j : ℕ} {second : Bool}

open Correction.Dyadic Correction.Dyadic.Fixed Filter RealMove
variable {C c₁ cR c α Cf Ch ε J A : ℝ} {m : Model C c₁ cR c α Cf Ch ε}
  (r : m.SeedData)

theorem parameters :
    ∃ (C c₁ cR c α Cf Ch ε : ℝ) (m : Model C c₁ cR c α Cf Ch ε), Nonempty m.SeedData := by
  let C : ℝ := 42949672960
  let K := 1+4*C
  let c₁ : ℝ := 3/4*Real.exp (-10)
  have hK : 100 ≤ K := by norm_num [K,C]
  obtain ⟨R,hr,hs⟩ := Height.Params.exists_small hK
  let cR : ℝ := min R (1/324)
  have hR : 0 < cR := lt_min hr (by norm_num)
  let Cf : ℝ := 4*461
  let Ch : ℝ := 8*(461+2*Cf)
  obtain ⟨m⟩ := model_exists (c:=cR/2) (α:=cR/2) (le_refl C)
    (by unfold c₁; positivity : 0 < c₁) (le_refl c₁) (show cR ≤ 1/324 from min_le_right _ _)
    (le_refl Cf) (le_refl Ch) (by norm_num : (0:ℝ) < 1/8) le_rfl
  let G := max C (max (1006632960/cR) (Radial.coeff C 1 cR))
  refine ⟨C,c₁,cR,cR/2,cR/2,Cf,Ch,1/8,m,
    ⟨⟨K,G,hK,le_rfl,?_,by positivity,le_rfl,by positivity,le_rfl,le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩⟩⟩
  have hh := Real.log_nonneg (by linarith only [hK] : 1 ≤ K)
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) (by positivity)).trans hs

def coefficient (r : m.SeedData) (J : ℝ) :=
  let W := 8*((m.v.l₀:ℝ)+41)*J/m.v.cu^2 + 1
  max r.G (max (Model.SeedData.opening m J + 2*W)
    (100*EarlyStep.rate C c₁ m.M m.v.cw m.v.ce r.G W))

theorem coeff_pos (J : ℝ) : 0 < coefficient r J :=
  (show 0 < r.G by linarith only [m.eligible.large,r.bound]).trans_le (le_max_left _ _)

def earlyBudget : ℝ := 24583
theorem budget_ge : 1 ≤ earlyBudget := by norm_num [earlyBudget]

def needed (r : m.SeedData) (J : ℝ) :=
  max (r.seedLimit J) (max (10^6) (max (1/m.v.δ) (max (1/(m.v.cw*m.v.ce))
    (max (4/c₁) ((1+C/c₁^2)*(1+phiConstant)*(1+m.M^2))))))

structure Large (r : m.SeedData) (f : Family) (J : ℝ) : Prop where
  jump : 10000 ≤ J
  dim : needed r J ≤ slack f.n f.D
  pins : (4*coefficient r J*capacity earlyBudget J)^2 < f.D
  big : 1 < f.D
  size : 100 ≤ f.n
  phi : phiConstant ≤ (f.n:ℝ)

theorem large_eventually {g : ℕ → Family}
    (hn : Tendsto (fun i => (g i).n) atTop atTop)
    (hd : Tendsto (fun i => (g i).D) atTop atTop) (hJ : 10000 ≤ J) :
    ∀ᶠ i in atTop, Large r (g i) J := by
  filter_upwards [(slack_grows hn hd).eventually (eventually_ge_atTop (needed r J)),
    hd.eventually (eventually_gt_atTop ((4*coefficient r J*capacity earlyBudget J)^2)),
    hd.eventually (eventually_gt_atTop 1), hn.eventually (eventually_ge_atTop 100),
    (tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop phiConstant)] with i h h' he hi hs
  exact ⟨hJ,h,h',he,hi,hs⟩

namespace Large
variable {r} (h : Large r f J)
include h

theorem jump_ge : 1 ≤ J := by linarith only [h.jump]

theorem init : r.seedLimit J ≤ slack f.n f.D := (le_max_left _ _).trans h.dim

theorem price_range : needed r J ≤ T f.n :=
  h.dim.trans ((min_le_right _ _).trans
    (Real.rpow_le_self_of_one_le (by linarith only [f.logs]) (by norm_num)))

theorem bigT : 10^6 ≤ T f.n := (le_max_left _ _).trans ((le_max_right _ _).trans h.price_range)

theorem bigL : T f.n^300 ≤ L f.n := by
  have ht : 0 < T f.n := by linarith only [f.logs]
  have hl := zero_lt_one.trans_le f.large
  have hs : 600 ≤ Real.sqrt (T f.n) :=
    Real.le_sqrt_of_sq_le ((by norm_num : (600:ℝ)^2 ≤ 10^6).trans h.bigT)
  rw [← Real.log_le_log_iff (by positivity) hl,Real.log_pow,Nat.cast_ofNat]
  change 300*Real.log (T f.n) ≤ T f.n
  have h₁ := Real.log_le_self (Real.sqrt_nonneg (T f.n))
  rw [Real.log_sqrt ht.le] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (T f.n))
  rw [Real.mul_self_sqrt ht.le] at h₂
  linarith only [h₁,h₂]

theorem cube : T f.n^3 ≤ L f.n :=
  (pow_le_pow_right₀ (by linarith only [f.logs] : 1 ≤ T f.n) (by decide : (3:ℕ) ≤ 300)).trans h.bigL

theorem calendar : Calendar f J := by
  have hh := h.price_range
  simp only [needed,Model.SeedData.seedLimit,max_le_iff] at hh
  exact ⟨f.schedule J h.big h.jump_ge hh.1.2.2.1,by linarith only [h.bigT],hh.1.2.2.1,h.cube⟩

def widths := m.v.rows f.n h.big h.jump_ge

def plan := r.plan (lateStart f J)
  (Nat.add_pos_right _ h.calendar.positive) h.big h.jump_ge h.init h.cube earlyBudget le_rfl

end Large
end Slicing.Paper.Run
end
end

@[expose] public section

/-! # §1. All early prerequisites hold eventually, uniformly in the rates of divergence. -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Finset Signing EarlyStep
open scoped Classical
variable {f : Family} {b : RowWidths f.n} {i j : ℕ} {second : Bool}

open Correction.Dyadic Correction.Dyadic.Fixed Filter RealMove
variable {C c₁ cR c α Cf Ch ε J A : ℝ} {m : Model C c₁ cR c α Cf Ch ε}
  (r : m.SeedData)

namespace Large
variable {r} (h : Large r f J)
include h

theorem delta : 1 ≤ m.v.δ*L f.n := by
  have hh := h.price_range
  simp only [needed,max_le_iff] at hh
  exact (div_le_iff₀' m.v.hδ).mp (hh.2.2.1.trans (Real.log_le_self (zero_le_one.trans f.large)))

theorem reserve : 1 ≤ h.widths.W₀^2*m.v.δ^2*L f.n^34 := by
  have hc := m.v.hw
  have he := m.v.he
  have hd := m.v.hδ
  have ht : 0 < T f.n := by linarith only [f.logs]
  have hl := zero_lt_one.trans_le f.large
  have hh := h.price_range
  simp only [needed,max_le_iff] at hh
  have hw := (div_le_iff₀' (mul_pos hc he)).mp hh.2.2.2.1
  have htl : T f.n ≤ L f.n := Real.log_le_self hl.le
  have h₁ : 1 ≤ h.widths.W₀*L f.n^3 := by
    change 1 ≤ m.v.cw*(m.v.ce/(L f.n*T f.n))*L f.n^3
    have hw' : 1 ≤ m.v.cw*m.v.ce*L f.n := hw.trans
      (mul_le_mul_of_nonneg_left htl (by positivity))
    field_simp
    linarith only [htl,mul_le_mul_of_nonneg_right hw' hl.le]
  have h₂ : 1 ≤ h.widths.W₀^2*m.v.δ^2*L f.n^8 := by
    convert one_le_pow₀ (one_le_mul_of_one_le_of_one_le h₁ h.delta) (n:=2) using 1
    ring
  exact h₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ f.large (by decide)) (by positivity))

theorem available : 4*coefficient r J*capacity earlyBudget J*f.k/f.initialPrice < f.n := by
  have hp := coeff_pos r J
  have he := zero_lt_one.trans_le (cap_ge budget_ge h.jump_ge)
  exact (f.pins_lt_minimum (by positivity) h.pins).trans_le (Nat.cast_le.mpr f.minimum_le)

def setup : Setup f h.widths := by
  have hh := h.price_range
  simp only [needed,max_le_iff,Model.SeedData.seedLimit] at hh
  have htl : T f.n ≤ L f.n := Real.log_le_self (zero_le_one.trans f.large)
  have ht : 1 ≤ T f.n := by linarith only [f.logs]
  refine ⟨h.plan,coefficient r J,r.K,h.calendar,rfl,?_,h.delta,h.jump,?_,h.reserve,
    m.eligible.gap,m.eligible.large,h.size,?_,?_,hh.2.2.2.2.2.trans htl,h.phi,r.hK,r.hK',
    r.clip,hh.1.2.1.trans htl,le_rfl,h.bigL,hh.2.2.2.2.1,?_,le_max_left _ _,?_,h.available⟩
  · have hr : 0 < cR := by linarith only [r.hc,r.hc']
    exact (div_le_iff₀' (zero_lt_one.trans_le ht)).mpr
      ((div_le_iff₀ hr).mp hh.1.2.2.2.2.2.2.2.2.1)
  · have hj := hh.1.2.2.1
    have hs : Real.sqrt J ≤ T f.n := Real.sqrt_le_iff.mpr
      ⟨zero_le_one.trans ht,hj.trans (le_self_pow₀ ht (by decide))⟩
    exact (mul_le_mul hs m.v.ratio m.v.hu.le (zero_le_one.trans ht)).trans_eq (mul_comm _ _)
  · change m.cp ≤ 1
    linarith only [m.penalty]
  · exact (div_le_self m.tpos.le ht).trans m.tone
  · exact (le_max_left _ _).trans (le_max_right _ _)
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem valid {j : ℕ} (u : Node h.setup j) :
    m.Valid h.widths.D u.s u.P ∧ m.Fits u.a.tune := by
  refine ⟨⟨(le_max_left _ _).trans h.init,u.gap,u.cR,u.c,u.alpha,u.M,u.Cd,u.cp,
    u.tau,u.cf,u.ch⟩,?_⟩
  rw [u.tune]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem reached :
    ∃ (u : Node h.setup 2) (i : ℕ), Two u i ∧ i+1 = earlyEnd f.n ∧
      m.Valid h.widths.D u.s u.P ∧ m.Fits u.a.tune := by
  obtain ⟨u,i,h₁,h₂⟩ := early_run h.setup
  exact ⟨u,i,h₁,h₂,h.valid u⟩

end Large
end Slicing.Paper.Run
end
end

@[expose] public section

/-! # §15. Cost of the joint deletion at the transition to late steps -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation
open Finset
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {b : RowWidths N}
  {p : Preparation N n k ι} (v : p.WithMarks b.hd)

theorem WithMarks.plateau_bound (hscale : T N^300 ≤ L N) (hC : p.r.C ≤ T N)
    (ha : p.a = 1/T N) (hp : p.plateau = true) :
    ((p.r.F₁ \ v.K).card:ℝ) ≤ v.mark + 4*(L N*p.s.q.ordinaryMass p.s.rows +
      100000*(max 1 p.r.C)^2*(p.s.q.firstMass+p.r.charged)/(T N*Paper.price N b.D^2)) := by
  have hl := p.o.lp
  have ht := p.o.tp
  have hT := (pow_le_pow_right₀ p.o.tg (by decide : (5:ℕ) ≤ 300)).trans hscale
  have hc := hC.trans ((le_self_pow₀ p.o.tg (by decide : (5:ℕ) ≠ 0)).trans hT)
  have hb := plateau_cost p.o p.r.F₁ v.K b.hd p.prepared hC p.s.q.hm'
    (fun _ hj => p.r.order_cap p.phase p.late p.a p.pos p.plateau hj) ha hp hT
  have hm := p.r.proposed_mass_bound p.phase p.late p.pos p.plateau
  have hf : p.final = false := by
    by_contra! hh
    have := p.later (by simpa using hh)
    simp [hp] at this
  have hv := v.single hc hscale
  rw [hf,add_assoc (L N*_)] at hv
  exact hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (p.older_mass _) hl.le)
      (hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
        (by positivity)))) (by norm_num)))

end Slicing.Paper.Correction.Dyadic.Preparation

namespace Slicing.Paper.EarlyStep.FirstJoint
open Finset Correction.Dyadic
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {P : Height.Params s.data} {b : RowWidths N} {ε G : ℝ}
  {a : EarlyStep P b ε G} {w : Move s.data}
  {h₀ : a.one = false} {hl : s.q.now+1 = s.q.lateStart}

theorem entry_bound (g : a.FirstJoint w h₀ hl) (hscale : T N^300 ≤ L N) (hC : a.C ≤ T N) :
    (g.y.J.card:ℝ) ≤ ((univ \ (a.proposal w).F₁).card:ℝ) + g.v.mark +
      4*(L N*s.q.ordinaryMass s.rows + 100000*(max 1 a.C)^2*
        (s.q.firstMass+(a.proposal w).charged)/(T N*Paper.price N b.D^2)) := by
  have hs : g.y.J ⊆ (univ \ (a.proposal w).F₁) ∪ ((a.proposal w).F₁ \ g.v.K) := by
    rw [g.active]
    intro i hi
    by_cases hf : i ∈ (a.proposal w).F₁
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hf,(mem_sdiff.mp hi).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hf⟩)
  rw [add_assoc,← (a.levels w).upper]
  refine le_trans ?_ (add_le_add le_rfl (g.v.plateau_bound hscale
    ((a.levels w).upper.trans_le hC) rfl rfl))
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

end Slicing.Paper.EarlyStep.FirstJoint
end
end

@[expose] public section

/-! # §§12–13. The first late preparation uses only bounds already proved at its input. -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Finset Signing EarlyStep
open scoped Classical
variable {f : Family} {b : RowWidths f.n} {i j : ℕ} {second : Bool}
variable {d : Setup f b}
open Correction.Dyadic
namespace Two
variable {u : Node d 2} (h : Two u i) (hi : i+1 = earlyEnd f.n) (w : Move u.s.data)
include h

theorem early_index : i ≤ plateauEnd f.n := h.index.le.trans d.cal.end_le

theorem first_mass :
    u.s.q.firstMass ≤ (5217328*massK u.a.C u.s.c₁*u.s.q.M^2)*T f.n*scale u.s := by
  have hk : 0 ≤ massK u.a.C u.s.c₁ := le_max_of_le_left
    (mul_nonneg (by norm_num) u.a.rows.constants.2.le)
  have hj := h.early_index.trans (Nat.le_succ _)
  exact (h.mass.bound hj).bound hk hj

theorem charge :
    u.s.q.firstMass+(u.a.proposal w).charged ≤
    6000000*massK u.a.C u.s.c₁*u.s.q.M^2*T f.n*scale u.s := by
  let r := u.a.proposal w
  let K := massK u.a.C u.s.c₁
  have hp := u.s.q.pp
  have hb := u.s.q.bn
  have ht := u.s.q.tp
  have hs := scale_nn u.s
  have hm := u.s.q.hm
  have hm' := zero_lt_one.trans_le hm
  have hk : 0 ≤ K := le_max_of_le_left (mul_nonneg (by norm_num) u.a.rows.constants.2.le)
  have hK : r.bandK = K := by
    unfold Proposal.bandK
    rw [show r.C = u.a.C from (u.a.levels w).upper,
      show r.c₁ = u.s.c₁ from (u.a.levels w).lower]; rfl
  have hd : Manuscript.Assign.decay i ≤ 1 :=
    pow_le_one₀ (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)
  have hE : u.s.q.p*(aTwo f.n i*r.E) ≤ 2*scale u.s := by
    rw [← h.phase.amount,Proposal.E,show r.Dstar = w.Dstar from (u.a.levels w).move]
    have he : w.E ≤ 2*u.s.q.B/u.s.d.a := (u.a.start.eq22 w u.P).1
    have ha : 0 < u.s.d.a := u.P.ha
    have h' := mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mp he) hp.le
    rw [Move.E] at h'
    change u.s.q.p*(u.s.d.p*(∑ j, w.Dstar j^2)*u.s.d.a) ≤ _ at h'
    rw [u.s.hp] at h'
    unfold scale
    linarith only [h']
  have hf := r.first_weight (h.bounds.counts w) h.early_index h.mass.age
    (le_refl (u.s.q.p*u.s.q.B))
  have h₁ := r.charge_split ((u.a.levels w).phase.trans h.second)
  rw [hK] at hf h₁
  change r.Mone ≤ 414*K*u.s.q.M*scale u.s +
    502*K*u.s.q.M^2*T f.n*scale u.s*Manuscript.Assign.decay i +
    50214*K*u.s.q.M^2*T f.n*(u.s.q.p*(aTwo f.n i*r.E)) at hf
  change r.charged ≤ r.Mone + 48*K*T f.n*scale u.s at h₁
  have h₂ := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ K*u.s.q.M^2*T f.n)
  have h₃ := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ K*u.s.q.M^2*T f.n*scale u.s)
  have h₄ : u.s.q.M ≤ u.s.q.M^2*T f.n := (le_self_pow₀ hm (by decide)).trans
    (le_mul_of_one_le_right (sq_nonneg _) u.s.q.tg)
  have h₅ := mul_le_mul_of_nonneg_right h₄ (mul_nonneg hk hs)
  have h₆ := le_mul_of_one_le_left (show 0 ≤ K*T f.n*scale u.s by positivity)
    (one_le_pow₀ hm (n:=2))
  have h₇ := h.first_mass
  change u.s.q.firstMass ≤ 5217328*K*u.s.q.M^2*T f.n*scale u.s at h₇
  change u.s.q.firstMass+r.charged ≤ 6000000*K*u.s.q.M^2*T f.n*scale u.s
  linarith only [hf,h₁,h₂,h₃,h₅,h₆,h₇,show 0 ≤ K*u.s.q.M^2*T f.n*scale u.s by positivity]

theorem frame_mark :
    (((univ \ (u.a.proposal w).F₁).card:ℝ) + ((u.a.proposal w).X.card:ℝ)*u.a.perMark) *
      Paper.price f.n b.D^2 ≤ 4*d.A*scale u.s := by
  have hs : univ \ (u.a.proposal w).F₁ ⊆ u.x.fixed ∪ (u.a.face \ (u.a.proposal w).F₁) := by
    intro l hl
    by_cases hm : l ∈ u.x.fixed
    · exact mem_union_left _ hm
    exact mem_union_right _ (mem_sdiff.mpr ⟨by simp [u.fixed,hm],(mem_sdiff.mp hl).2⟩)
  have ht : ((univ \ (u.a.proposal w).F₁).card:ℝ) ≤ u.x.fixed.card+
      ((u.a.face \ (u.a.proposal w).F₁).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (h.bounds.unfinished w u.within)
  unfold deletedBound coordinateBound
  linarith only [ht,u.a.prescribed w,mul_le_mul_of_nonneg_right (u.a.count w u.order)
    u.a.perMark_nn,Nat.cast_nonneg (α:=ℝ) (u.a.ordinaryColumns w).card]

end Two
end Slicing.Paper.Run
end
end
