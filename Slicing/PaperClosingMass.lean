module

public import Slicing.PaperSignedFallOrigin

@[expose] public section

/-! # §11. Telescoping (15)–(16) to propagate (12) during phase two -/
noncomputable section
namespace Slicing.Paper
open Finset Manuscript.Assign
open scoped Classical
variable {N n k i : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {s' : MaxInput N n k κ}
  {w : Move s.data} {r : Proposal s.q s.rows}
  {K M D C Λ₀ : ℝ} {d : LogData n k} {P : Height.Params s.data}
  {o : OrderData N n k}

namespace MaxInput

def residual (s : MaxInput N n k ι) := s.q.p*(s.q.B-s.joint)

theorem residual_nn (h : s.HasBudget) : 0 ≤ s.residual :=
  mul_nonneg s.q.pp.le (sub_nonneg.mpr (s.joint_le h))

theorem residual_le (s : MaxInput N n k ι) : s.residual ≤ s.q.p*s.q.B := by
  refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) s.q.pp.le
  unfold joint
  split
  · exact s.q.bn
  exact (Nat.cast_nonneg _).trans (s.data.d.exception_count (le_refl _)).2

def firstCoeff (K M : ℝ) (N i : ℕ) :=
  414*K*M*i + 502*K*M^2*T N*(∑ j ∈ range i, decay j)

def firstEnergy (K M : ℝ) (N : ℕ) := 5021400*K*M^2*T N

def MassBound (s : MaxInput N n k ι) (K : ℝ) (i : ℕ) :=
  s.q.firstMass ≤ firstCoeff K s.q.M N i*(s.q.p*s.q.B) + firstEnergy K s.q.M N*s.residual

theorem mass_start (h : s.HasBudget)
    (hp : ∀ i ∈ s.q.I, s.q.phaseOne i = true) (hk : 0 ≤ K) : s.MassBound K 0 := by
  have ht := s.q.tp
  have hr := residual_nn h
  rw [MassBound,s.q.firstMass_empty hp]
  simp only [firstCoeff,Nat.cast_zero,range_zero,sum_empty,mul_zero,add_zero,
    zero_mul,zero_add,firstEnergy]
  positivity

theorem firstCoeff_nn (ht : 0 < T N) (hm : 1 ≤ M) (hk : 0 ≤ K) :
    0 ≤ firstCoeff K M N i := by
  have hs : 0 ≤ ∑ j ∈ range i, decay j := sum_nonneg fun j _ => (decay_pos j).le
  have hm' := zero_lt_one.trans_le hm
  unfold firstCoeff
  positivity

theorem firstCoeff_step :
    firstCoeff K M N (i+1) =
      firstCoeff K M N i + 414*K*M + 502*K*M^2*T N*decay i := by
  rw [firstCoeff,firstCoeff,sum_range_succ,Nat.cast_succ]
  ring

theorem firstCoeff_bound (ht : 100 ≤ T N) (hi : i ≤ plateauEnd N+1)
    (hm : 1 ≤ M) (hk : 0 ≤ K) :
    firstCoeff K M N i + firstEnergy K M N ≤ (5217328*K*M^2)*T N := by
  have hp : 0 < T N := by linarith only [ht]
  have hm' := zero_lt_one.trans_le hm
  have hi' : (i:ℝ) ≤ 352*T N := by
    apply le_trans _ (plateauEnd_bound ht)
    exact_mod_cast hi
  have hlen := hi'.trans (le_mul_of_one_le_right (by positivity) hm)
  unfold firstCoeff firstEnergy
  linarith only [mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ 414*K*M),
    mul_le_mul_of_nonneg_left (sum_decay i) (by positivity : 0 ≤ 502*K*M^2*T N)]

theorem MassBound.bound (h : s.MassBound K i) (hk : 0 ≤ K) (hi : i ≤ plateauEnd N+1) :
    s.q.firstMass ≤ (5217328*K*s.q.M^2)*T N*(s.q.p*s.q.B) := by
  have ht := s.q.tp
  have hp := s.q.pp
  have hb := s.q.bn
  have he : 0 ≤ firstEnergy K s.q.M N := by unfold firstEnergy; positivity
  refine le_trans h ((add_le_add le_rfl (mul_le_mul_of_nonneg_left s.residual_le he)).trans ?_)
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (firstCoeff_bound s.q.ht hi s.q.hm hk) (by positivity)

theorem residual_step {f : Corrections s w d} (h : f.Eq16 o D C (1/200))
    (p : s'.q.p = 2*s.q.p) (b : s'.q.B = f.nextB o D C)
    (hj : s'.joint = d.betaPlus) (hpi : 0 ≤ s.cp) (ha : 0 ≤ s.d.a) :
    s.q.p*(s.d.a*w.E) ≤ 100*(s'.residual-s.residual) := by
  have h₀ : s.d.a*w.E ≤ w.stepTerms := by
    rw [Move.stepTerms]
    linarith only [s.Phi_nn w.z,s.Pi_nn ha hpi w.z,w.star_nn]
  have h₁ := h.terms (by norm_num) ha
  rw [Corrections.Cs] at h₁
  rw [residual,residual,p,b,hj,Corrections.nextB]
  linarith only [mul_le_mul_of_nonneg_left h₁ s.q.pp.le,
    mul_le_mul_of_nonneg_left h₀ s.q.pp.le]

theorem MassBound.step {f : Corrections s w d} (hm : s.MassBound K i)
    (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hi : i ≤ plateauEnd N)
    (hcnt : r.Counts) (hK : r.bandK = K)
    (hage : ∀ j ∈ s.q.I, s.q.phaseOne j = true → i ≤ (s.q.G j).age)
    (hw : r.Dstar = w.Dstar) (hcp : 0 ≤ s.cp)
    (h : f.Eq16 o D C (1/200)) (p : s'.q.p = 2*s.q.p) (b : s'.q.B = f.nextB o D C)
    (hj : s'.joint = d.betaPlus) (hp : s.q.p*s.q.B ≤ s'.q.p*s'.q.B)
    (hM : s'.q.M = s.q.M) (hf : s'.q.firstMass ≤ s.q.firstMass + r.Mone) :
    s'.MassBound K (i+1) := by
  have hh := residual_step h p b hj hcp P.ha.le
  have he : r.E = w.E := by
    rw [Proposal.E,hw,Move.E]
    change _ = s.d.p * _
    rw [s.hp]
  have hw' := r.first_weight hcnt hi hage (le_refl _)
  rw [hK,←phase.amount,he] at hw'
  have hk : 0 < K := hK ▸ r.bandK_pos
  have ht := s.q.tp
  have hu := mul_le_mul_of_nonneg_left hp
    (firstCoeff_nn (i:=i+1) s.q.tp s.q.hm hk.le)
  rw [MassBound,hM,firstCoeff_step,firstEnergy]
  rw [MassBound,firstEnergy] at hm
  rw [firstCoeff_step] at hu
  linarith only [hh,hu,hf,hm,hw',mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 50214*K*s.q.M^2*T N)]

theorem MassBound.frozen {c μ : ℝ} (hm : s.MassBound K i)
    (time : i+s.q.lateStart = s.q.now+(plateauStart N+⌈150*T N⌉₊))
    (hk : 0 ≤ K) (hr : s.q.Rows s.rows c C μ)
    (hl : s.q.lateStart ≤ s.q.now) (hh : s.q.HighRule)
    (hc : C/c ≤ L N) (h : ¬s.active) :
    s.frozenMass ≤ (C/c)^2*(5217328*K*s.q.M^2+48*C)*T N*s.q.B := by
  have hi := Signing.before_activation time (le_of_not_ge (mt s.active_time.mpr h))
  exact frozen_bound hr hl hh hc (hm.bound hk (hi.trans (Nat.le_succ _)))

end MaxInput
end Slicing.Paper
end
end

@[expose] public section

/-! # §11. Running the mass telescope on successive signed faces -/
noncomputable section
namespace Slicing.Paper
open Finset Signing
open scoped Classical
variable {N n k i : ℕ} {ι κ : Type*} {s : MaxInput N n k ι}
  {s' : MaxInput N n k (ι ⊕ ℝ)} {w : Move s.data} {r : Proposal s.q s.rows}
  {K M D C Λ₀ : ℝ} {d : LogData n k} {P : Height.Params s.data}
  {o : OrderData N n k}

def Groups.PreviousBudget (q : Groups N k ι) :=
  ∀ j < q.now, q.BAt j ≤ 2*q.BAt (j+1)

theorem Signing.previous (u : Signing s w r) (a : Advance r)
    (h : s.q.PreviousBudget) (hb : s.q.B ≤ 2*a.B) : (u.groups a).PreviousBudget := by
  intro j hj
  change j < s.q.now+1 at hj
  change a.budgets j ≤ 2*a.budgets (j+1)
  rw [Advance.budgets,ite_eq_left (show j ≤ s.q.now by omega),Advance.budgets]
  split
  next hh => exact h j hh
  next hh =>
    rw [show j = s.q.now by omega]
    exact hb

namespace MaxInput

structure MassHistory (s : MaxInput N n k ι) (K : ℝ) (i : ℕ) : Prop where
  time : i+s.q.lateStart = s.q.now+(plateauStart N+⌈150*T N⌉₊)
  age : ∀ j ∈ s.q.I, s.q.phaseOne j = true → i ≤ (s.q.G j).age
  high : s.q.HighRule
  prev : s.q.PreviousBudget
  bound : i ≤ plateauEnd N+1 → s.MassBound K i

theorem MassHistory.start (hb : s.HasBudget)
    (time : s.q.lateStart = s.q.now+(plateauStart N+⌈150*T N⌉₊))
    (hp : ∀ i ∈ s.q.I, s.q.phaseOne i = true)
    (hprev : s.q.PreviousBudget) (hk : 0 ≤ K) : s.MassHistory K 0 := by
  refine ⟨by simpa using time,fun _ _ _ => Nat.zero_le _,?_,hprev,fun _ => mass_start hb hp hk⟩
  intro j hj he
  rw [hp j hj] at he
  contradiction

theorem MassHistory.counts (h : s.MassHistory K i)
    (hph : r.phaseOne = false) (hc : 1 ≤ r.C) (hb : s.HasBudget) : r.Counts :=
  ⟨hc,exception_bound hb,h.high,h.prev,by simp [hph],by simp [hph]⟩

theorem MassHistory.step {f : Corrections s w d}
    (h : s.MassHistory K i) (phase : PhaseTwoAt P Λ₀ i)
    (u : Signing s w r) (a : Advance r)
    (hph : r.phaseOne = false) (hc : 1 ≤ r.C) (hK : r.bandK = K)
    (hcp : 0 ≤ s.cp) (hB : s.HasBudget)
    (he : f.Eq16 o D C (1/200)) (hprice : a.p = 2*s.q.p) (hb : a.B = f.nextB o D C)
    (hq : s'.q = (u.groups a).live) (hj : s'.data.d.betaPlus = d.betaPlus) :
    s'.MassHistory K (i+1) := by
  have ht : s'.q.now = s.q.now+1 := by rw [hq]; rfl
  have hl : s'.q.lateStart = s.q.lateStart := by rw [hq]; rfl
  have hp : s'.q.p = 2*s.q.p := by rw [hq]; exact (u.groups_price a).trans hprice
  have hB' : s'.q.B = a.B := by rw [hq]; exact u.groups_budget a
  have hprod : s.q.p*s.q.B ≤ s'.q.p*s'.q.B := by rw [hp,hB',←hprice]; exact a.product
  have hhalf : s.q.B ≤ 2*a.B := by
    apply le_of_mul_le_mul_left _ s.q.pp
    exact a.product.trans_eq (by rw [hprice]; ring)
  refine ⟨by rw [ht,hl]; have := h.time; omega,?_,
    by rw [hq]; exact u.live_high a hph,by rw [hq]; exact u.previous a h.prev hhalf,?_⟩
  · rw [hq]
    rintro (j|t) hj hph'
    · exact Nat.succ_le_succ (h.age j ((u.groups_left a).mp
        (((u.groups a).live_label.mp hj).1)) hph')
    change r.phaseOne = true at hph'
    rw [hph] at hph'
    contradiction
  intro hi
  refine (h.bound (by omega)).step phase (by omega) (h.counts hph hc hB) hK h.age u.hd hcp
    he hp (hB'.trans hb) ?_ hprod (by rw [hq]; rfl) (by rw [hq]; exact u.first_live a)
  rw [joint,ite_eq_right (by omega)]
  exact hj

theorem MassHistory.frozen {c μ : ℝ} (h : s.MassHistory K i)
    (hk : 0 ≤ K) (hr : s.q.Rows s.rows c C μ)
    (hl : s.q.lateStart ≤ s.q.now) (hc : C/c ≤ L N) (ha : ¬s.active) :
    s.frozenMass ≤ (C/c)^2*(5217328*K*s.q.M^2+48*C)*T N*s.q.B := by
  have hi := before_activation h.time (le_of_not_ge (mt s.active_time.mpr ha))
  exact (h.bound (hi.trans (Nat.le_succ _))).frozen h.time hk hr hl h.high hc ha
end MaxInput
end Slicing.Paper
end
end

@[expose] public section

/-! # §11. The mass invariant for both kinds of phase-two step -/
noncomputable section
namespace Slicing.Paper
open Finset Signing
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows}
  {K M D C C₀ G d ε Λ₀ : ℝ} {P : Height.Params s.data}
  {o : OrderData N n k} {b : RowWidths N}

namespace EarlyStep.Result
variable {a : EarlyStep P b ε G} {next : NextRates P} (z : a.Result w o next C)

theorem mass (hwait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart)
    (h : s.MassHistory K i) (phase : PhaseTwoAt P Λ₀ i) (hph : a.one = false)
    (hK : max (2*a.C) (256*a.C/s.c₁^2) = K) (hB : s.HasBudget) :
    (z.nextInput hwait).live.MassHistory K (i+1) := by
  refine h.step phase z.u (z.advance hwait) ((a.levels w).phase.trans hph) ?_ ?_ a.cp hB
    z.eq16 rfl rfl rfl rfl
  · rw [(a.levels w).upper]
    linarith only [a.frame]
  rw [Proposal.bandK,(a.levels w).upper,(a.levels w).lower]
  exact hK

end EarlyStep.Result

namespace Correction.Dyadic.Preparation.LateResult
variable {p : Preparation N n k ι} {w : Move p.s.data} {plan : Reserved.LatePlan w p.r b}
  {P : Height.Params p.s.data} {g : p.JointPlan plan}
  {phase : PhaseTwoAt P Λ₀ i} (q : LateResult g phase o C₀)

theorem mass (h : p.s.MassHistory K i) (l : LateMarks.Levels w P C d G p.r)
    (hc : 1 ≤ C) (hK : max (2*C) (256*C/p.s.c₁^2) = K)
    (hcp : 0 ≤ p.s.cp) (hB : p.s.HasBudget) :
    q.nextInput.MassHistory K (i+1) := by
  refine h.step phase q.u q.advance p.phase (hc.trans_eq l.upper.symm) ?_ hcp hB
    q.eq16 rfl rfl rfl rfl
  rw [Proposal.bandK,l.upper,l.lower]
  exact hK

end Correction.Dyadic.Preparation.LateResult
end Slicing.Paper
end
end

@[expose] public section

/-! # §§1 and 9. The phase-two rates on the output of an early step -/
noncomputable section
namespace Slicing.Paper.EarlyStep.Result
open Finset Signing Correction.Dyadic.Preparation
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {K C G ε Λ₀ : ℝ} {P : Height.Params s.data}
  {o : OrderData N n k} {b : RowWidths N}
  {a : EarlyStep P b ε G} {phase : PhaseTwoAt P Λ₀ i}
  (z : a.Result w o phase.rates C)
  (hwait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart)

def liveInput := (z.nextInput hwait).live

theorem scheduled_late (h : s.MassHistory K i) :
    (z.liveInput hwait).late ↔ lateTwo N (i+1) := by
  rw [MaxInput.late_iff]
  change s.q.lateStart ≤ s.q.now+1 ↔ _
  have htime := h.time
  unfold lateTwo
  omega

def params (h : s.MassHistory K i) : Height.Params (z.liveInput hwait).data where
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
  hΛ := (lambdaTwo_bounds (zero_lt_one.trans_le s.q.hl) s.q.ht phase.init _).1
  hr := by
    change radiusTwo N Λ₀ (i+1) = 1*lambdaTwo N Λ₀ (i+1)/(9*(2*s.d.p))
    rw [one_mul,phase.price,←priceTwo_succ]
    rfl
  hΓ := Or.inr (by
    change gammaTwo N P.cR Λ₀ (i+1) = P.cR*lambdaTwo N Λ₀ (i+1)^2/s.d.T^2
    rw [s.hT]
    rfl)
  ha := aTwo_pos (zero_lt_one.trans_le s.q.hl) s.q.ht _
  ha' := aTwo_upper (zero_lt_one.trans_le s.q.hl) s.q.ht _
  ht := P.ht
  hl := P.hl
  final := by
    intro hfin
    have hi := (z.scheduled_late hwait h).mp (((z.liveInput hwait).final_iff.mp hfin).1)
    refine ⟨?_,rfl⟩
    change aTwo N (i+1)*s.d.T ≤ 1
    rw [s.hT]
    exact (le_div_iff₀ s.q.tp).mp (aTwo_late (zero_lt_one.trans_le s.q.hl) s.q.ht hi)

theorem schedule (h : s.MassHistory K i) : PhaseTwoAt (z.params hwait h) Λ₀ (i+1) where
  init := phase.init
  small := phase.small
  threshold := phase.threshold
  amount := rfl
  price := by change 2*s.d.p = _; rw [phase.price,priceTwo_succ]
  radius := rfl
  gamma := rfl
  late := z.scheduled_late hwait h


end Slicing.Paper.EarlyStep.Result
end
end

@[expose] public section

/-! # §§1 and 8. Birth counts under the actual signing and the late restriction -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows}

theorem Groups.UnitBirths.live {q : Groups N k ι} (h : q.UnitBirths) :
    q.live.UnitBirths := fun i hi => h i (q.live_label.mp hi).1

namespace Signing
variable (u : Signing s w r) (a : Advance r)

theorem unit_next (h : s.q.UnitBirths)
    (hu : r.phaseOne = false → ((r.newRows 1).card:ℝ) ≤ L N^2*s.q.B) :
    (u.groups a).UnitBirths := by
  rintro (i|t) hi hn hph hh
  · have hi' := (u.groups_left a).mp hi
    have hage : ¬(s.q.G i).old N := fun hx => hn (Nat.le.step hx)
    have hc : (u.groups a).size (.inl i) ≤ s.q.size i := by
      apply Nat.cast_le.mpr
      exact card_le_card (fun j hj => (r.mem_retained.mp ((u.advanced_left a).mp hj).1).1)
    exact hc.trans (h i hi' hage hph hh)
  change t = 1 at hh
  subst t
  have hc : (u.groups a).size (.inr 1) ≤ ((r.newRows 1).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card (fun j hj => ((u.advanced_right a).mp hj).1))
  exact hc.trans (hu hph)

theorem unit_phase_two (h : s.q.UnitBirths)
    (hc : r.Counts) (he : w.Eq22) (ha : 1/L N ≤ s.d.a)
    (hK : 1056*r.bandK*s.q.M*T N ≤ L N) : (u.groups a).UnitBirths :=
  u.unit_next a h (fun hp => MaxInput.unit_birth r hp u.hd hc he ha hK)

theorem weight_phase_two (h : s.q.UnitBirths) (hp : r.phaseOne = false)
    (hl : s.q.lateStart ≤ s.q.now+1) (hC : 2*r.C ≤ L N^2)
    (hc : r.Counts) (he : w.Eq22) (ha : 1/L N ≤ s.d.a)
    (hK : 1056*r.bandK*s.q.M*T N ≤ L N)
    (ha' : a.p = 2*s.q.p) (A : ℝ) (hA : 0 < A) (pl : Bool) :
    let o := r.order hp A hA pl
    (∑ j ∈ o.recent, o.f j) ≤ L N^4*(u.groups a).B := by
  have hb := a.product
  rw [ha'] at hb
  have hB : s.q.B/2 ≤ a.B := by
    apply le_of_mul_le_mul_left _ s.q.pp
    linarith only [hb]
  rw [u.groups_budget]
  exact (r.order_weight_sum hp hl A hA pl h hC
    (MaxInput.unit_birth r hp u.hd hc he ha hK)).trans
    (mul_le_mul_of_nonneg_left hB (by positivity))

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §8. The coefficient in the level-one count is dominated by log N -/
noncomputable section
namespace Slicing.Paper.Proposal
open Finset
variable {N n k : ℕ} {ι : Type*} {q : Groups N k ι} {x : RowData n k}

theorem bandK_size (r : Proposal q x) (hT : 40000 ≤ T N)
    (hC : r.C ≤ T N) (hw : 4/r.c₁ ≤ T N) (hl : T N^120 ≤ L N) :
    1056*r.bandK*q.M*T N ≤ L N := by
  have ht := q.tp
  have hc := r.rows.constants.1
  have he := r.rows.constants.2
  have hk : r.bandK ≤ 16*T N^3 := by
    apply max_le
    · exact (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 2)).trans
        (mul_le_mul (by norm_num) (le_self_pow₀ q.tg (by decide)) ht.le (by norm_num))
    rw [show 256*r.C/r.c₁^2 = 16*r.C*(4/r.c₁)^2 by ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 16))
      (pow_le_pow_left₀ (by positivity) hw 2) (sq_nonneg _) (by positivity)).trans_eq
      (by ring)
  calc
    _ ≤ 1056*(16*T N^3)*T N*T N := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) q.hm'
        (zero_le_one.trans q.hm) (by positivity)) ht.le
    _ = 16896*T N^5 := by ring
    _ ≤ T N*T N^5 := mul_le_mul_of_nonneg_right (by linarith only [hT]) (by positivity)
    _ = T N^6 := by ring
    _ ≤ L N := (pow_le_pow_right₀ q.tg (by decide : (6:ℕ) ≤ 120)).trans hl

end Slicing.Paper.Proposal
end
end

@[expose] public section

/-! # §§1 and 8. Propagating the hypotheses of (23) and (43) up to the first late stage -/
noncomputable section
namespace Slicing.Paper.EarlyStep.Result
open Finset Signing Correction.Dyadic Correction.Dyadic.Preparation
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {K C G ε Λ₀ : ℝ} {P : Height.Params s.data}
  {o : OrderData N n k} {b : RowWidths N}
  {a : EarlyStep P b ε G} {phase : PhaseTwoAt P Λ₀ i}
  (z : a.Result w o phase.rates C)
  (hwait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart)


variable {C' H A ε' : ℝ} (h : s.MassHistory K i)

def transfer (h : s.MassHistory K i) (par : StageParameters s P b a.C C' 1 A H ε') :
    StageParameters (z.liveInput hwait) (z.params hwait h) b a.C C' 1 A H ε' where
  W := par.W
  G := par.G
  M := par.M
  F := par.F
  l₀ := par.l₀
  δ := par.δ
  κ := par.κ
  cw := par.cw
  K := par.K
  hl := par.hl
  hδ := par.hδ
  hδ' := par.hδ'
  hκ := par.hκ
  hK := par.hK
  hcw := par.hcw
  hcw' := par.hcw'
  w_nn := par.w_nn
  w_le := par.w_le
  G_le := par.G_le
  smallRad := par.smallRad
  radius := par.radius
  frame := par.frame
  count := par.count
  hT := par.hT
  hC := par.hC
  sign := par.sign
  shift := par.shift
  res := par.res
  large := par.large
  scale := par.scale
  widths := par.widths
  first := par.first
  moment := par.moment
  reserve := par.reserve
  alpha := par.alpha
  chain := par.chain
  scales := par.scales
  main := par.main
  small := par.small
  rate := par.rate
  loss := par.loss
  extra := par.extra

theorem baseline (h : s.MassHistory K i) (base : s.Baseline a.C 1)
    (hr : (z.liveInput hwait).q.Rows (z.liveInput hwait).rows s.c₁ a.C 1) :
    (z.liveInput hwait).Baseline a.C 1 := by
  let t := z.liveInput hwait
  let U := z.params hwait h
  refine ⟨hr,base.hN,base.hn,base.hk,fun j => (z.next_normal hwait j).le,
    base.ε,U.early_radius,?_,U.hΛ.le,?_,U.ha.le,U.ha',base.hcp,base.hcp',
    base.ht,base.hL,base.large,base.hphi⟩
  · exact phase.half_radius.trans (by linarith only [base.hr'])
  change t.d.Λ ≤ 9*t.d.p*t.d.r
  rw [show t.d.r = t.d.Λ/(9*t.d.p) from
    by simpa only [one_mul] using (show t.d.r = 1*t.d.Λ/(9*t.d.p) from U.hr)]
  exact le_of_eq (mul_div_cancel₀ _ (by have := t.d.p_pos; positivity)).symm

theorem prepare_bands (h₀ : a.one = false)
    (h : s.MassHistory K i) (hb : s.HasBudget)
    (hwidth : 4/s.c₁ ≤ T N) (hscale : T N^120 ≤ L N) :
    (a.proposal w).Counts ∧ 1056*(a.proposal w).bandK*s.q.M*T N ≤ L N ∧
      2*(a.proposal w).C ≤ L N^2 := by
  have l := a.levels w
  have hc := (show 1 ≤ a.C by linarith only [a.frame]).trans_eq l.upper.symm
  have hu := l.upper.trans_le (a.bound.trans a.big)
  have ht : T N ≤ L N := (le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube
  refine ⟨h.counts (l.phase.trans h₀) hc hb,
    (a.proposal w).bandK_size (by linarith only [a.large,a.big]) hu (by rw [l.lower]; exact hwidth) hscale,?_⟩
  rw [sq]
  exact mul_le_mul ((show 2 ≤ T N by linarith only [s.q.ht]).trans ht) (hu.trans ht)
    (zero_le_one.trans hc) (zero_le_one.trans s.q.hl)

theorem live_births (h₀ : a.one = false)
    (h : s.MassHistory K i) (hb : s.HasBudget)
    (hwidth : 4/s.c₁ ≤ T N) (hscale : T N^120 ≤ L N) (hunit : s.q.UnitBirths) :
    (z.liveInput hwait).q.UnitBirths := by
  obtain ⟨hc,hk,_⟩ := prepare_bands (w:=w) h₀ h hb hwidth hscale
  have ha : 1/L N ≤ s.d.a := by
    rw [phase.amount]
    exact aTwo_lower (zero_lt_one.trans_le s.q.hl) s.q.ht _
  exact (z.u.unit_phase_two (z.advance hwait) hunit hc (a.start.eq22 w P) ha hk).live

end Slicing.Paper.EarlyStep.Result
end
end

@[expose] public section

/-! # §9. Scale choices for the two retained-row estimates -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open LateSign Slicing.Body
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {z : RowWidths N}
  {k₀ : ℝ}

theorem Margin.of_constants (hc : 0 < s.c₁)
    (hd : 8*(2*(4*signingConstant+k₀)+1) ≤ s.q.Cd*s.c₁)
    (hr : 202*(4*signingConstant+k₀+1) ≤ s.c₁*slack N z.D) : Margin s z k₀ := by
  have ht := s.q.tp
  have ht' := s.q.tg
  have hl := zero_lt_one.trans_le s.q.hl
  have hs := zero_lt_one.trans (slack_gt_one (by linarith only [s.q.ht]) z.hd)
  have he : tolerance N ≤ 1/L N := by
    rw [tolerance,one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le s.q.hl (by norm_num)
  constructor
  · have h₀ : tolerance N ≤ oldWidth N := he.trans
      (one_div_le_one_div_of_le (by positivity)
        (Real.sqrt_le_iff.mpr ⟨hl.le,le_self_pow₀ s.q.hl (by decide)⟩))
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₀) (by positivity : 0 ≤ 2/s.c₁)).trans ?_
    rw [growth,add_sub_cancel_left]
    have ho : 0 < oldWidth N := by unfold oldWidth; positivity
    field_simp
    linarith only [hd]

  have hts : T N*slack N z.D ≤ L N := by
    have h : slack N z.D ≤ T N :=
      (min_le_right _ _).trans (Real.rpow_le_self_of_one_le ht' (by norm_num))
    exact (mul_le_mul_of_nonneg_left h ht.le).trans ((sq (T N)).symm.le.trans
      ((pow_le_pow_right₀ ht' (by decide : 2 ≤ 3)).trans s.q.hcube))
  have h₀ := he.trans (one_div_le_one_div_of_le (by positivity) hts)
  have hw : Real.sqrt (eta N z.D^2*(1/T N)) = 1/(T N*slack N z.D) := by
    have h : eta N z.D^2*(1/T N) = (1/(T N*slack N z.D))^2 := by
      rw [eta,div_pow,mul_pow,Real.sq_sqrt ht.le]
      field_simp
    rw [h,Real.sqrt_sq (by positivity)]
  rw [hw]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₀) (by positivity : 0 ≤ 2/s.c₁)).trans ?_
  have ha : (oldAge N:ℝ) ≤ 101*T N := by
    rw [oldAge]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 100*T N),s.q.ht]
  have ha' : 0 < (oldAge N:ℝ) := lt_of_lt_of_le
    (by positivity : 0 < 100*T N) (Nat.le_ceil _)
  refine le_trans ?_ (one_div_le_one_div_of_le ha' ha)
  field_simp
  linarith only [hr]

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. The history needed by the scalar estimate follows from the mass recurrence -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix OrderData LateSign LiftEnergy Reserved Lift Outgoing
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n k : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ}
  {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
  {c : input.Choice} (g : Stored h v a old input)
  {P : Height.Params s.data} {d' : LogData n k}
  {hs : c.signing.Scales P d'} {t : d'.Test} {ht : t.Free c.signing.J}
  (x : Signing.Chosen hs t ht)

open Reserved.Data.Choice (weight53)
open Signing.Chosen (PayRates coeffX coeffW)
variable {A₁ R K₀ C₀ C₁ C₂ Λ₀ : ℝ} {i : ℕ}
  {phase : Signing.PhaseTwoAt P Λ₀ i}

variable {G B : ℝ} (e : Stage h v a P Λ₀ i C μ A ε G)

namespace Stage

def fixedBand (C c : ℝ) := max (2*C) (256*C/c^2)
def fixedMass (C c M : ℝ) := 5217328*fixedBand C c*M^2
def fixedTau (C c M : ℝ) :=
  (C/c)^2*(fixedMass C c M+1242*fixedBand C c*M+48*C)

variable {C' G' : ℝ}

include e
theorem history (l : LateMarks.Levels w P C' μ G' r)
    (hm : s.MassHistory (fixedBand C' s.c₁) i)
    (hc : 42949672960 ≤ C')
    (hprev : s.q.Lifetime s.rows) (ht : (s.q.lateStart:ℝ) ≤ T N^2)
    (hg : s.c₁ ≤ 3/4*Real.exp (-10))
    (hτ : s.τ*(fixedTau C' s.c₁ s.q.M*T N) ≤ 1) :
    StageHistory s r i (fixedMass C' s.c₁ s.q.M) := by
  have hK : r.bandK = fixedBand C' s.c₁ := by
    rw [Proposal.bandK,l.upper,l.lower,fixedBand]
  have hk : 0 ≤ fixedBand C' s.c₁ := hK ▸ r.bandK_pos.le
  have hC : 42949672960 ≤ r.C := l.upper.symm ▸ hc
  refine ⟨hm.time,hC,hprev,ht,hg,hm.counts e.phase (by linarith only [hC]) e.budget,
    by unfold fixedMass; positivity,?_,?_⟩
  · intro hs
    have hi := Signing.before_activation hm.time (le_of_not_ge (mt s.active_time.mpr hs))
    have hi' := hi.trans (Nat.le_succ _)
    exact (hm.bound hi').bound hk hi'
  · rw [hK,l.upper]
    exact hτ

end Stage
end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §§8–11. A late successor from the joint projection estimates and scalar inequality -/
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

namespace StageState.Bundle
variable {b : StageState s V P e face i Λ₀ C C' μ A H ε}
  (y : b.Bundle w) {A₁ R K₀ C₀ : ℝ}

def comparison (A₁ R C₀ : ℝ) : Prop :=
  ∀ (q : Sys V.d z V.K y.g.marks.J w y.r (signingWidth C C') μ)
    (u : Reserved.Data (LateSign.system q) y.r) (c : u.Choice),
    Stored y.t y.v y.g.input p.old u → Signed P A ε H c →
    Planned ((b.nextPrep y.l).combined (b.plan y.l y.hm y.hx) y.g.v) c.signing →
    c.signing.OldError → c.signing.RecentError →
    ∀ (i₀ : Fin n) (h₀ : i₀ ∉ y.g.marks.J) (hs : ∀ j, s.d.v j i₀ ≠ 0),
      ScalarBudget c b.par.K b.schedule y.fixed i₀ h₀ hs A A₁ R C₀

set_option maxHeartbeats 1900000 in
theorem run
    (hacross : ∀ p' : Preparation N n k ι, p'.s = s → Nonempty (JointAcross V p'))
    (hCd : s.q.Cd = p.s.q.Cd) (hd : p.s.q.RecentDoubling)
    (hsize : y.g.marks.J.card < face.card)
    (hpl : s.q.throughPlateau = decide (i ≤ plateauEnd N))
    (hmargin : Margin s z b.par.K)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁
      (energyCoeff (signingWidth C C') s.c₁ s.c₁) R K₀ C₀)
    (hC₀ : 0 ≤ C₀)
    (hlog : y.comparison A₁ R C₀) :
    Nonempty (LateResult y.g b.schedule p.o C₀) := by
  obtain ⟨x⟩ := hacross (b.nextPrep y.l) rfl
  have he := b.law.prev.trans_le (width C C')
  have hl := s.late_iff.mp b.law.late
  have hnum'' : Signing.Coefficients s z ε H (65*A) A₁
      (energyCoeff (signingWidth C C') s.c₁ y.r.c₁) R K₀ C₀ := by
    rw [y.l.lower]
    exact hnum
  apply x.run y.g y.st hCd hd he b.sub hsize y.fixed hl
    (Preparation.scheduled_prior b.schedule hl y.l.phase hpl) hmargin hnum'' hC₀
  intro q u c hs hc hp
  have ho := JointAcross.order_eq (p:=p) (p':=b.nextPrep y.l) y.t.price P
  have hrows := x.faceRows hCd y.st.marked
  have pay := y.st.payment p.phase p.plateau ho x.next x.birth
  obtain ⟨h₁,h₂⟩ := hs.retention c hrows y.l.phase hl pay.ages
    (fun j hj => x.ratio hCd hj) p.prepared (he.trans y.st.hC) hmargin
  exact hlog q u c hs hc hp h₁ h₂

end StageState.Bundle

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §11. The late-stage scalar budget from (27) and the two lists of savings -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix OrderData LateSign LiftEnergy Reserved Lift Outgoing
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n k : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ}
  {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
  {c : input.Choice} (g : Stored h v a old input)
  {P : Height.Params s.data} {d' : LogData n k}
  {hs : c.signing.Scales P d'} {t : d'.Test} {ht : t.Free c.signing.J}
  (x : Signing.Chosen hs t ht)

open Reserved.Data.Choice (weight53)
open Signing.Chosen (PayRates coeffX coeffW)
variable {A₁ R K₀ C₀ C₁ C₂ Λ₀ : ℝ} {i : ℕ}
  {phase : Signing.PhaseTwoAt P Λ₀ i}

variable {G B : ℝ} (e : Stage h v a P Λ₀ i C μ A ε G)

open Signing.Chosen (payThreshold pay_of_threshold)
variable {C' G' : ℝ}

namespace Stage
include e

set_option maxHeartbeats 1800000 in
theorem uniform
    (p : StagePrices o a C μ A A₁ R H C₀ C₁ C₂)
    (hist : StageHistory s r i H) (l : LateMarks.Levels w P C' μ G' r)
    (hb : Signing.Coefficients s z ε G (65*A) A₁ B R K₀ C₀)
    (g : Stored h v a old input) (hc : Signed P A ε G c)
    (hold : c.signing.OldError) (hrec : c.signing.RecentError)
    (i₀ : Fin n) (h₀ : i₀ ∉ I) (hv : ∀ j, s.d.v j i₀ ≠ 0) :
    Uniform c 200 a.K e.schedule A A₁ R (firstCoeff s C H) C₀ C₁ C₂ := by
  have hτ : ¬s.active → s.frozenMass ≤ firstCoeff s C H*T N*s.q.B :=
    fun hh => MaxInput.frozen_bound e.rows (s.late_iff.mp h.late) e.level
      (e.ratio_le l.lower e.hC) (hist.first hh)
  have ha : 1/L N ≤ s.d.a := h.min.trans_eq h.price
  have hp := p.pay
  rw [← g.reserved_weight] at hp
  have hpay := pay_of_threshold e.rows.constants.2.le e.mu hb.Fnn
    (Reserved.Data.Choice.weight53_nn input 1) z.hd ha (e.preactivation hist) p.cost hp
  have hsize : 100 ≤ s.d.L := by
    rw [s.hL]
    exact s.q.ht.trans (Real.log_le_self (zero_le_one.trans s.q.hl))
  have alive : c.signing.Surviving :=
    ⟨c.signing.survivor i₀ h₀ hv, fun _ j hn hj => (hn (e.cover j hj)).elim⟩
  have l' : LateMarks.Levels w P r.C μ G' r := l.upper.symm ▸ l
  have hstart (ht : s.q.now+1 = s.transition) :
      s.τ*c.signing.nextMass e.schedule.rates ≤ s.q.B := by
    have hf : ¬s.active := by
      rw [s.active_time,←ht]
      omega
    exact c.signing.nextMass_transition e.schedule hist.time l' alive hist.large
      (s.late_iff.mp h.late) hist.prev hold hrec hist.start hist.gap hist.counts
      e.h22 (e.ratio_le l.lower e.hr) hist.nonneg (hist.first hf) hist.tau ht
  have hcard : (s.d.E.card:ℝ) ≤ s.q.B := by
    rw [s.hE]
    exact MaxInput.exception_bound e.budget
  have hprices : ScalarRates c a.K e.schedule A A₁ R (firstCoeff s C H) C₀ C₁ C₂ :=
    ⟨e.mu,hb.cp,hcard,e.gamma_bound hb,hsize,hτ,p.split,hpay,p.row_rates g c,
     e.phi_ready g c i₀ h₀ hv p.small p.tau hstart,e.lower_size,p.rows,p.base,h.price,
     by linarith only [hb.Fnn]⟩
  exact hprices.uniform hc

set_option maxHeartbeats 1800000 in
theorem scalar_budget
    (p : StagePrices o a C μ A A₁ R H C₀ C₁ C₂)
    (hist : StageHistory s r i H) (l : LateMarks.Levels w P C' μ G' r)
    (hb : Signing.Coefficients s z ε G (65*A) A₁ B R K₀ C₀)
    (g : Stored h v a old input) (hc : Signed P A ε G c)
    (hold : c.signing.OldError) (hrec : c.signing.RecentError)
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hv : ∀ j, s.d.v j i₀ ≠ 0)
    (he : let hs' := c.signing.next_scales e.schedule.rates hfix (c.signing.survivor i₀ h₀ hv)
          ∀ (t : (c.outgoing e.schedule).Test) (ht : t.Free c.signing.J)
            (x : Signing.Chosen (hs'.withLinear o ∅ c.Yb) t ht),
          c.matched z.D 4 K t x.Y → ∃ EN EG low gap, ExitData x C₂ EN EG low gap) :
    ScalarBudget c a.K e.schedule hfix i₀ h₀ hv A A₁ R C₀ :=
  (e.uniform p hist l hb g hc hold hrec i₀ h₀ hv).budget hfix i₀ h₀ hv he

end Stage
end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §§8–11. One joint signing reduces to the scalar exit estimate -/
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

namespace StageState.Bundle
variable {b : StageState s V P e face i Λ₀ C C' μ A H ε}
  (y : b.Bundle w) {A₁ R K₀ C₀ : ℝ}

variable {H₀ C₁ C₂ : ℝ}

/-- The two exit inequalities are required only at a matched outgoing comparison. -/
def exits (C₂ : ℝ) : Prop :=
  ∀ (q : Sys V.d z V.K y.g.marks.J w y.r (signingWidth C C') μ)
    (u : Reserved.Data (LateSign.system q) y.r) (c : u.Choice),
    Stored y.t y.v y.g.input p.old u → Signed P A ε H c →
    Planned ((b.nextPrep y.l).combined (b.plan y.l y.hm y.hx) y.g.v) c.signing →
    c.signing.OldError → c.signing.RecentError →
    ∀ (i₀ : Fin n) (h₀ : i₀ ∉ y.g.marks.J) (hs : ∀ j, s.d.v j i₀ ≠ 0),
    let hs' := c.signing.next_scales b.schedule.rates y.fixed (c.signing.survivor i₀ h₀ hs)
    ∀ (t : (c.outgoing b.schedule).Test) (ht : t.Free c.signing.J)
      (x : Signing.Chosen (hs'.withLinear p.o ∅ c.Yb) t ht),
      c.matched z.D 4 V.K t x.Y → ∃ EN EG low gap, ExitData x C₂ EN EG low gap

set_option maxHeartbeats 1500000 in
theorem successor
    (hacross : ∀ p' : Preparation N n k ι, p'.s = s → Nonempty (JointAcross V p'))
    (hCd : s.q.Cd = p.s.q.Cd) (hd : p.s.q.RecentDoubling)
    (hsize : y.g.marks.J.card < face.card)
    (hpl : s.q.throughPlateau = decide (i ≤ plateauEnd N))
    (hmargin : Margin s z b.par.K)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁
      (energyCoeff (signingWidth C C') s.c₁ s.c₁) R K₀ C₀)
    (hp : StagePrices p.o y.g.input (signingWidth C C') μ A A₁ R H₀ C₀ C₁ C₂)
    (hist : StageHistory s y.r i H₀) (he : y.exits C₂) :
    Nonempty (LateResult y.g b.schedule p.o C₀) := by
  apply y.run hacross hCd hd hsize hpl hmargin hnum (by linarith only [hp.base])
  intro q u c hg hc hs ho hr i₀ h₀ hv
  exact y.st.scalar_budget hp hist y.l hnum hg hc ho hr y.fixed i₀ h₀ hv
    (he q u c hg hc hs ho hr i₀ h₀ hv)

end StageState.Bundle

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §11. A phase-two successor with all scalar tests evaluated before signing -/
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

/-- No row, sign or exit parameter occurs here. -/
structure FixedRates (N : ℕ) (D C C' μ c M τ A A₁ R C₀ C₁ C₂ K : ℝ)
    (l₀ : ℕ) (κ : ℝ) : Prop where
  large : 42949672960 ≤ C
  gap : c ≤ 3/4*Real.exp (-10)
  split : C₁+C₂ ≤ C₀
  rows : 60 ≤ A₁
  base : 11 ≤ C₀
  small : 4*(1+C^2)*τ ≤ 1
  activation : τ*(fixedTau C c M*T N) ≤ 1
  discount : 1/T N^2 ≤ C₁*τ
  level : 400000*C/c^2 ≤ M
  width : fixedRows c A ≤ R
  threshold : fixedThreshold (signingWidth C C') c C μ A (fixedMass C c M) K
    (830000*1^2*(2*((l₀:ℝ)+1/κ^2))) ≤ slack N D

namespace Bundle
variable (y : b.Bundle w)

set_option maxHeartbeats 1800000 in
theorem comparison_of_exits
    (hnum : Signing.Coefficients s z ε H (65*A) A₁
      (energyCoeff (signingWidth C C') s.c₁ s.c₁) R K₀ C₀)
    (hp : FixedRates N z.D C C' μ s.c₁ s.q.M s.τ A A₁ R C₀ C₁ C₂
      b.par.K b.par.l₀ b.par.κ)
    (hm : s.MassHistory (fixedBand C s.c₁) i)
    (hprev : s.q.Lifetime s.rows) (ht : (s.q.lateStart:ℝ) ≤ T N^2)
    (he : y.exits C₂) :
    y.comparison A₁ R C₀ := by
  have history := y.st.history y.l hm hp.large hprev ht hp.gap hp.activation
  have prices := y.st.prices y.l (b.law.price.trans s.hp.symm) hnum.Fnn
    (H:=fixedMass C s.c₁ s.q.M) hp.split hp.rows hp.base hp.small hp.discount
    (by rw [← b.law.prev]; exact p.prepared) hp.level hp.width hp.threshold
  intro q u c hg hc hs ho hr i₀ h₀ hv
  exact y.st.scalar_budget prices history y.l hnum hg hc ho hr y.fixed i₀ h₀ hv
    (he q u c hg hc hs ho hr i₀ h₀ hv)

set_option maxHeartbeats 1500000 in
theorem successor_of_exits
    (hacross : ∀ p' : Preparation N n k ι, p'.s = s → Nonempty (JointAcross V p'))
    (hCd : s.q.Cd = p.s.q.Cd) (hd : p.s.q.RecentDoubling)
    (hsize : y.g.marks.J.card < face.card)
    (hpl : s.q.throughPlateau = decide (i ≤ plateauEnd N))
    (hmargin : Margin s z b.par.K)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁
      (energyCoeff (signingWidth C C') s.c₁ s.c₁) R K₀ C₀)
    (hp : FixedRates N z.D C C' μ s.c₁ s.q.M s.τ A A₁ R C₀ C₁ C₂
      b.par.K b.par.l₀ b.par.κ)
    (hm : s.MassHistory (fixedBand C s.c₁) i)
    (hprev : s.q.Lifetime s.rows) (ht : (s.q.lateStart:ℝ) ≤ T N^2)
    (he : y.exits C₂) :
    Nonempty (LateResult y.g b.schedule p.o C₀) :=
  y.run hacross hCd hd hsize hpl hmargin hnum (by linarith only [hp.base])
    (y.comparison_of_exits hnum hp hm hprev ht he)

end Bundle
end StageState
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §15. Determinant insertion bounds and the cost of a single first list -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Manuscript.MatrixDrop
open scoped Classical
variable {N n k : ℕ} {ι : Type*}

def featureGram (I : Finset ι) (D : ι → Fin n → ℝ) :=
  ∑ j ∈ I, vecMulVec (D j) (D j)

theorem featureGram_psd (I : Finset ι) (D : ι → Fin n → ℝ) :
    (featureGram I D).PosSemidef :=
  posSemidef_sum _ fun j _ => psd_self (D j)

theorem featureGram_insert {B : Mat n} (hb : B.PosSemidef)
    (I : Finset ι) (D : ι → Fin n → ℝ) :
    J (B+featureGram I D) ≤ J B + ∑ j ∈ I, Real.log (1+normSq (D j)) := by
  induction I using Finset.induction_on with
  | empty => simp [featureGram]
  | @insert i I hi ih =>
    rw [featureGram,sum_insert hi,sum_insert hi,add_comm (vecMulVec _ _),←add_assoc]
    exact (insert_one_le (hb.add (featureGram_psd I D)) _).trans
      ((add_le_add ih le_rfl).trans_eq (by ring))

theorem featureGram_univ [Fintype ι] (D : ι → Fin n → ℝ) :
    columnLogDet D univ = J (featureGram univ D) := by
  rw [columnLogDet_univ,Manuscript.MatrixDrop.J]
  have h : (Matrix.of D)ᵀ * Matrix.of D = featureGram univ D := by
    ext i j
    simp [featureGram,Matrix.sum_apply,Matrix.mul_apply,vecMulVec_apply]
  rw [h]

theorem deltaJ_diagonal [Fintype ι] (D : ι → Fin n → ℝ) (S : Finset (Fin n)) :
    deltaJ D S ≤ ∑ j, Real.log (1+normSq (D j)) := by
  have hn : 0 ≤ columnLogDet D S := by
    apply J_nn
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (survivingMatrix D S)
  rw [deltaJ,featureGram_univ]
  refine (sub_le_self _ hn).trans ?_
  simpa only [zero_add,zeroJ] using featureGram_insert PosSemidef.zero univ D

theorem normSq_price (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    normSq (atPrice x r) = (∑ i, (x i)^2)/r := by
  rw [normSq,dotProduct,sum_div]
  exact sum_congr rfl fun i _ => by rw [←sq,atPrice,div_pow,Real.sq_sqrt hr.le]

namespace OrderData
variable (o : OrderData N n k) {C : ℝ}

def proposedMass := o.p * ∑ j ∈ o.recent, o.f j

theorem proposedMass_nn : 0 ≤ o.proposedMass :=
  mul_nonneg o.pp.le (sum_nonneg fun _ hj => (o.f_pos hj).le)

theorem row_log_bound {r : ℝ} (hr : o.firstPrice ≤ r) {j : Fin k} (hd : o.d j ≤ L N^4) :
    Real.log (1+normSq (atPrice (o.c j) r)) ≤ 19*T N := by
  have hl := o.lp
  have hp := o.pp
  have ht : 2 ≤ L N := by
    have ha := (le_self_pow₀ o.tg (by decide : (3:ℕ) ≠ 0)).trans o.log_cube
    linarith only [ha,o.ht]
  have hs : 1+normSq (atPrice (o.c j) r) ≤ L N^19 := by
    rw [normSq_price _ (o.firstPrice_pos.trans_le hr)]
    refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left
      (sum_nonneg fun _ _ => sq_nonneg _) o.firstPrice_pos hr)) ?_
    have h : (∑ i, o.c j i^2)/o.firstPrice = o.d j * L N^14 := by
      rw [firstPrice,d]
      field_simp
    rw [h]
    have hm := mul_le_mul_of_nonneg_right hd (pow_nonneg hl.le 14)
    linarith only [hm,one_le_pow₀ (n:=18) o.hl,mul_le_mul_of_nonneg_right ht
      (pow_nonneg hl.le 18)]
  refine (Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (normSq_nn _)) hs).trans_eq ?_
  rw [Real.log_pow]
  norm_num [T]

theorem row_bound (h : o.Prepared C) (hc : C ≤ L N) (hm : o.M ≤ T N)
    (hf : ∀ j ∈ o.recent, o.f j ≤ o.M*L N*T N)
    {j : Fin k} (hj : j ∈ o.recent) : o.d j ≤ L N^4 := by
  have ht := (le_self_pow₀ o.tg (by decide : (3:ℕ) ≠ 0)).trans o.log_cube
  refine (h.row j hj).trans ?_
  calc
    _ ≤ L N*(L N*L N*L N) := by
      have := o.lp
      have := o.tp
      have := o.mp
      have := o.f_pos hj
      gcongr
      exact (hf j hj).trans (by gcongr; exact hm.trans ht)
    _ = _ := by ring

theorem first_scales (j : Fin k) (hj : j ∈ o.recent) :
    (∑ i ∈ o.scales with j ∈ o.firstRows i, F i) ≤ 4*o.f j := by
  rw [show (4:ℝ)*o.f j = 2*(2*o.f j) by ring]
  refine F_sum _ (mul_nonneg (by norm_num) (o.f_pos hj).le) (fun i hi => ?_)
  linarith only [(o.mem_firstRows.mp (mem_filter.mp hi).2).2]

theorem first_count :
    (∑ i ∈ o.scales, F i*(o.firstRows i).card) ≤ 4*∑ j ∈ o.recent, o.f j := by
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum fun j hj => o.first_scales j hj)
  simp_rw [sum_filter]
  rw [sum_comm (s:=o.recent)]
  apply sum_le_sum
  intro i _
  have hs : o.firstRows i ⊆ o.recent := fun j hj =>
    (mem_filter.mp (o.mem_firstRows.mp hj).1).1
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,mul_comm]

theorem Pstar_diagonal (S : Finset (Fin n)) (hd : ∀ j ∈ o.recent, o.d j ≤ L N^4) :
    o.Pstar S ≤ 76*T N*o.proposedMass := by
  have ht := o.tp
  have hp := o.pp
  calc
    _ ≤ ∑ i ∈ o.scales, o.p*F i*((o.firstRows i).card*(19*T N)) := by
      apply sum_le_sum
      intro i _
      refine mul_le_mul_of_nonneg_left ((deltaJ_diagonal _ _).trans ?_)
        (mul_pos o.pp (F_pos i)).le
      have hh (j : o.firstRows i) (_ : j ∈ univ) :
          Real.log (1+normSq (o.firstMatrix i j)) ≤ 19*T N :=
        o.row_log_bound le_rfl (hd j (mem_filter.mp (o.mem_firstRows.mp j.property).1).1)
      simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] using sum_le_sum hh
    _ = o.p*(19*T N)*(∑ i ∈ o.scales, F i*(o.firstRows i).card) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left o.first_count (by positivity :
      0 ≤ o.p*(19*T N))).trans_eq (by unfold proposedMass; ring)

end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # §15. Cost of the central features in one nonfinal preparation -/
noncomputable section
namespace Slicing.Paper.OrderData
open Finset Slicing.Manuscript.MatrixDrop
open scoped Classical
variable {N n k : ℕ} (o : OrderData N n k) {r t : ℕ}

theorem stage_weight_le (hr : r ∈ o.stages) : o.stageWeight r ≤ 2*F r := by
  rcases o.mem_stages.mp hr with h|h
  · rw [o.stageWeight_intermediate h]
    linarith only [F_pos r]
  rw [h,stageWeight_terminal,terminalStage,F_succ]
  linarith

theorem stage_weight_sum (t : ℕ) :
    (∑ r ∈ o.stages with t ≤ r, o.stageWeight r) ≤ 4*F t := by
  refine (sum_le_sum fun r hr => o.stage_weight_le (mem_filter.mp hr).1).trans ?_
  rw [←mul_sum]
  linarith only [F_suffix o.stages t]

theorem nonfinal_row {c : StageCopy k} (hc : c ∈ o.stageRows false r) :
    c.1 ∈ o.stages ∧ c.2.1 = false ∧ c.2.2 ∈ o.recent ∧
      F c.1 ≤ o.f c.2.2 ∧ c.1 ≤ r := by
  rcases c with ⟨t,b,j⟩
  obtain ⟨ht,hj,hl,hb⟩ := o.mem_stageRows.mp hc
  cases b
  · refine ⟨ht,rfl,hj,?_,hl⟩
    rcases (show o.centralAt j t from hb) with h|h
    · exact h.2
    rw [h.1,terminalStage,F_succ]
    exact o.last_interval.1.le.trans (mem_filter.mp h.2).2
  have hx : o.extraAt false j t := hb
  exact (Bool.false_ne_true (o.mem_extraRows.mp hx.2.1).1).elim

theorem nonfinal_count (r : ℕ) :
    (o.stageRows false r).card ≤
    ∑ j ∈ o.recent, ∑ t ∈ o.stages with F t ≤ o.f j, if t ≤ r then 1 else 0 := by
  let B (j : Fin k) := (o.stages.filter (fun t => F t ≤ o.f j)).filter (fun t => t ≤ r)
  let W := o.recent.sigma B
  let u : StageCopy k → Sigma (fun _ : Fin k => ℕ) := fun c => ⟨c.2.2,c.1⟩
  have hh : (o.stageRows false r).card ≤ W.card := by
    apply card_le_card_of_injOn u
    · intro c hc
      obtain ⟨ht,_,hj,hf,hr⟩ := o.nonfinal_row hc
      exact mem_sigma.mpr ⟨hj,mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hf⟩,hr⟩⟩
    rintro ⟨t,b,j⟩ h₁ ⟨t',b',j'⟩ h₂ he
    have h := (o.nonfinal_row h₁).2.1
    have h' := (o.nonfinal_row h₂).2.1
    change b = false at h
    change b' = false at h'
    simp [u] at he
    simp [h,h',he]
  unfold W at hh
  rw [card_sigma] at hh
  simpa only [B,sum_boole,Nat.cast_id] using hh

theorem nonfinal_total :
    (∑ r ∈ o.stages, o.stageWeight r*(o.stageRows false r).card) ≤
    8*∑ j ∈ o.recent, o.f j := by
  have h (r) :
      (o.stageRows false r).card ≤
      ∑ j ∈ o.recent, ∑ t ∈ o.stages with F t ≤ o.f j, if t ≤ r then (1:ℝ) else 0 := by
    exact_mod_cast o.nonfinal_count r
  refine (sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (h r) (o.stageWeight_pos r).le).trans ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  rw [sum_comm]
  simp only [mul_ite,mul_one,mul_zero,←sum_filter]
  refine (sum_le_sum fun t _ => o.stage_weight_sum t).trans ?_
  rw [←mul_sum]
  have h₁ := F_sum (o.stages.filter fun t => F t ≤ o.f j) (o.f_pos hj).le
    (fun _ ht => (mem_filter.mp ht).2)
  linarith only [h₁]

theorem Jstar_diagonal (S : Finset (Fin n)) (hd : ∀ j ∈ o.recent, o.d j ≤ L N^4) :
    o.Jstar false S ≤ 152*T N*o.a*o.proposedMass := by
  have ht := o.tp
  have hp := o.pp
  have ha := o.ap
  have hc : o.firstPrice ≤ o.centralPrice :=
    div_le_div_of_nonneg_left hp.le (pow_pos o.lp _) (pow_le_pow_right₀ o.hl (by decide))
  calc
    _ ≤ ∑ r ∈ o.stages, o.p*o.a*o.stageWeight r*((o.stageRows false r).card*(19*T N)) := by
      apply sum_le_sum
      intro r _
      refine mul_le_mul_of_nonneg_left ((deltaJ_diagonal _ _).trans ?_)
        (mul_pos (mul_pos hp ha) (o.stageWeight_pos r)).le
      have hh (c : o.stageRows false r) (_ : c ∈ univ) :
          Real.log (1+normSq (o.Csr false r c)) ≤ 19*T N := by
        obtain ⟨_,hb,hj,_⟩ := o.nonfinal_row c.property
        rw [Csr,copyPrice,ite_eq_right (by simp [hb])]
        exact o.row_log_bound hc (hd _ hj)
      simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] using sum_le_sum hh
    _ = o.p*o.a*(19*T N)*(∑ r ∈ o.stages, o.stageWeight r*(o.stageRows false r).card) := by
      rw [mul_sum]
      exact sum_congr rfl fun r _ => by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left o.nonfinal_total (by positivity :
      0 ≤ o.p*o.a*(19*T N))).trans_eq (by unfold proposedMass; ring)

end Slicing.Paper.OrderData
end
end

@[expose] public section

/-! # §§9–14. Retain the signing and optimization witnesses on each actual edge -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation.JointAcross
open Finset Tests LateSign LiftEnergy Reserved
open scoped Classical
variable {N n k i : ℕ} {ι κ : Type*} {p : Preparation N n k ι} {p' : Preparation N n k κ}
  {z : RowWidths N} {V : p.WithMarks z.hd} (x : JointAcross V p')
  {w : Move p'.s.data} {plan : LatePlan w p'.r z}
  {P : Height.Params p'.s.data} {S : Finset (Fin k)}
  {h : V.d.Tests z.hd V.K p.final w S} {v : h.test.pair.Split w.V}
  {C μ A ε H Λ₀ A₁ R K₀ C₀ : ℝ}


def Witness (g : p'.JointPlan plan) (t : Stage h v g.input P Λ₀ i C μ A ε H)
    (e : LateResult g t.schedule p.o C₀) : Prop :=
  ∃ U : Semis V.d z V.K w p'.r, Controls V.d z V.K w p'.r U ∧
  ∃ q : Sys V.d z V.K g.marks.J w p'.r C μ,
  ∃ u : Reserved.Data (LateSign.system q) p'.r, ∃ c : u.Choice,
    Stored h v g.input p.old u ∧ Signed P A ε H c ∧ SignedRaw U c ∧
    ∃ f : Corrections p'.s w (c.outgoing t.schedule), Matched c t.schedule f ∧
      e.u = c.signing ∧ e.Yb = c.Yb ∧ HEq e.f f

include x
set_option maxHeartbeats 2300000 in
theorem realize (g : p'.JointPlan plan) (t : Stage h v g.input P Λ₀ i C μ A ε H)
    (hCd : p'.s.q.Cd = p.s.q.Cd) (hd : p.s.q.RecentDoubling) (he : p.r.C ≤ C)
    (hface : plan.face ⊆ V.K) (hsize : g.marks.J.card < plan.face.card)
    (hfix : w.J₀ ⊆ g.marks.J)
    (hl : p'.s.q.lateStart ≤ p'.s.q.now)
    (hprior : p'.s.q.throughPlateau = false → p'.plateau = false)
    (hmargin : Margin p'.s z g.input.K)
    (hnum : Signing.Coefficients p'.s z ε H (65*A) A₁
      (energyCoeff C p'.s.c₁ p'.r.c₁) R K₀ C₀)
    (hC₀ : 0 ≤ C₀)
    (hlog : ∀ (q : Sys V.d z V.K g.marks.J w p'.r C μ)
        (u : Reserved.Data (LateSign.system q) p'.r) (c : u.Choice),
      Stored h v g.input p.old u → Signed P A ε H c →
      Planned (p'.combined plan g.v) c.signing →
      ∀ (i₀ : Fin n) (h₀ : i₀ ∉ g.marks.J) (hs : ∀ j, p'.s.d.v j i₀ ≠ 0),
        ScalarBudget c g.input.K t.schedule hfix i₀ h₀ hs A A₁ R C₀) :
    ∃ e : LateResult g t.schedule p.o C₀, Witness g t e := by
  obtain ⟨U,hU,q,input,c,hs,hc,hsu,hP,_⟩ :=
    x.scalar_step g t hCd hd he hface hsize hfix hnum hC₀ hlog
  have ho := order_eq (p:=p) (p':=p') h.price P
  have hrows := x.faceRows hCd t.marked
  have b := t.payment p.phase p.plateau ho x.next x.birth
  obtain ⟨h₁,h₂⟩ := hs.retention c hrows p'.phase hl b.ages (fun j hj => x.ratio hCd hj)
    p.prepared (he.trans t.hC) hmargin

  obtain ⟨i₀,hi,h₀⟩ := hP.free
  have hv := fun j => plan.dense j i₀ hi
  have hp : p.o.p = p'.s.d.p := x.price.symm.trans p'.s.hp.symm
  have hu (Y : Fin n → ℝ) : LiftEnergy.rows p.o.c (p.o.recent \ p.o.C) Y ≤
      3*C*p.o.a*p.o.p/T N^5 * (∑ i, Y i^2) := by
    have haL : 1/L N ≤ p'.s.d.a := h.min.trans_eq h.price
    have hpl : p.plateau = true → p'.s.d.a = 1/T N := fun hl =>
      t.amount (t.plateau.symm.trans hl)
    rw [ho]
    refine (p.r.order_out p.phase p.late _ P.ha p.plateau haL hpl Y).trans ?_
    let m := p.r.order p.phase p'.s.d.a P.ha p.plateau
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by norm_num)) m.ap.le) m.pp.le)
      (pow_nonneg m.tp.le _)) (sum_nonneg fun _ _ => sq_nonneg _)

  have hplateau : p.o.plateau = true → p.o.a = 1/T N := by
    rw [ho]
    exact fun hl => t.amount (t.plateau.symm.trans hl)
  have hr := hsu.scalar_budget hU hs hc (t.bounds hrows) b hp hu t.schedule hfix i₀ h₀ hv
    (hlog q input c hs hc hP i₀ h₀ hv)
  have hb := b.reduce (t.bounds hrows) hs hc hp hu hplateau t.schedule hfix i₀ h₀ hv hr
  obtain ⟨f,hmatch,h16,hβ,hcard,hprod⟩ := hc.choose_corrections t.eps
    (fun j => (t.unit j).le) t.schedule hfix i₀ h₀ hv t.h22 hnum t.budget hC₀ hb
  exact ⟨⟨c.signing,hP,rfl,hfix,hprior,h₁,h₂,c.Yb,f,h16,hβ,hcard,hprod⟩,
    U,hU,q,input,c,hs,hc,hsu,f,hmatch,rfl,rfl,HEq.rfl⟩

end Slicing.Paper.Correction.Dyadic.Preparation.JointAcross
end
end

@[expose] public section

/-! # §§8 and 9. Propagating the contribution of the recent rows -/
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

namespace StageState.Bundle
variable {b : StageState s V P e face i Λ₀ C C' μ A H ε}
  (y : b.Bundle w) {A₁ R K₀ C₀ : ℝ}

variable (d : LateResult y.g b.schedule p.o C₀)

include d in
theorem history (h : s.q.UnitBirths) (hc : y.r.Counts) :
    d.nextInput.q.UnitBirths ∧
    (∑ j ∈ (b.nextPrep y.l).o.recent, (b.nextPrep y.l).o.f j) ≤ L N^4*d.nextInput.q.B := by
  have hk := y.r.bandK_size y.st.hT y.st.hr y.st.width b.law.constants.scale
  have ha : 1/L N ≤ s.d.a := y.t.min.trans_eq y.t.price
  have ht : T N ≤ L N := (le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube
  have hC : 2*y.r.C ≤ L N^2 := by
    rw [sq]
    exact mul_le_mul ((show 2 ≤ T N by linarith only [s.q.ht]).trans ht)
      (y.st.hr.trans ht) y.r.rows.constants.2.le (zero_le_one.trans s.q.hl)
  let m := b.nextPrep y.l
  exact ⟨(d.u.unit_phase_two d.advance h hc y.st.h22 ha hk).live,
    d.u.weight_phase_two d.advance h y.l.phase m.late hC hc y.st.h22 ha hk
      rfl m.a m.pos m.plateau⟩

end StageState.Bundle

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §9. The late restriction as a signed face of the original family -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation
open Finset Reserved Tests Signing
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {p : Preparation N n k ι}
  {z : RowWidths N} {w : Move p.s.data} {plan : LatePlan w p.r z}
  {P : Height.Params p.s.data} {Λ₀ C₀ C d G : ℝ} {g : p.JointPlan plan}
  {o : OrderData N n k} {phase : PhaseTwoAt P Λ₀ i}

open Matrix Manuscript
namespace LateResult

section
variable (q : LateResult g phase o C₀)
theorem face_nonempty : q.face.Nonempty := by
  obtain ⟨i,hi,hj⟩ := q.planned.free
  exact ⟨i,mem_sdiff.mpr ⟨hi,hj⟩⟩

theorem next_normal (j) : (∑ i, (q.nextInput.d.v j i)^2) = 1 :=
  q.u.next_unit phase.rates q.cut.alive.1 j

theorem next_dense (j i) (hi : i ∈ q.face) : q.nextInput.d.v j i ≠ 0 :=
  q.u.next_dense phase.rates q.cut.alive.1 j i (mem_sdiff.mp hi).2 (plan.dense j i (mem_sdiff.mp hi).1)

theorem next_padded (j i) (hi : i ∉ q.face) : q.nextInput.d.v j i = 0 := by
  change onFace (p.s.d.v j) q.u.J i = _
  by_cases hj : i ∈ q.u.J
  · exact ite_eq_left hj
  have hf : i ∉ plan.face := fun h => hi (mem_sdiff.mpr ⟨h,hj⟩)
  rw [onFace,ite_eq_right hj,plan.padded j i hf,zero_div]

theorem next_slope (slope : ∀ i ∉ plan.face, p.s.d.A (Pi.single i 1) = 0) (i) (hi : i ∉ q.face) :
    q.nextInput.d.A (Pi.single i 1) = 0 := by
  change q.u.linear63 o ∅ q.Yb (Pi.single i 1) = _
  by_cases hj : i ∈ q.u.J
  · exact q.u.linear63_pinned _ _ _ fun l hl =>
      Pi.single_eq_of_ne (show l ≠ i from fun h => hl (h.symm ▸ hj)) _
  have hf : i ∉ plan.face := fun h => hi (mem_sdiff.mpr ⟨h,hj⟩)
  have hd := LateMarks.off_face w P i (fun j => plan.padded j i hf) (slope i hf)
  rw [q.u.linear63_apply _ _ _ (fun l hl =>
    Pi.single_eq_of_ne (show l ≠ i from fun h => hj (h ▸ hl)) _),w.Az_apply]
  change p.s.d.A _ + 3*p.s.d.a*p.s.d.p*_ + _ = _
  simp [slope i hf,hd,fun j => plan.padded j i hf]

theorem next_point (i) (hi : i ∈ q.face) :
    q.nextInput.x i = p.s.x i + w.Dstar i ∧
    |q.nextInput.x i| ≤ |p.s.x i| + p.s.d.r/8 := by
  have hj := (mem_sdiff.mp hi).2
  have hx : q.nextInput.x i = p.s.x i+w.Dstar i := ite_eq_right hj
  exact ⟨hx,hx.symm ▸ ((abs_add_le (p.s.x i) (w.Dstar i)).trans
    (add_le_add le_rfl (w.outside fun h => hj (q.fixed h))))⟩


end

section
variable {f : Family} {p : Preparation f.n f.n f.k ι}
  {z : RowWidths f.n} {w : Move p.s.data} {plan : LatePlan w p.r z}
  {P : Height.Params p.s.data} {g : p.JointPlan plan}
  {o : OrderData f.n f.n f.k} {phase : PhaseTwoAt P Λ₀ i}
  (q : LateResult g phase o C₀) (x : SignedFace f)

theorem face_step (slope : ∀ i ∉ plan.face, p.s.d.A (Pi.single i 1) = 0)
    (hs : plan.face = univ \ x.fixed) (hx : p.s.x = x.x)
    (hr : p.s.rows = x.rows p.s.target)
    (hb : ∀ i ∈ plan.face, |p.s.x i| + p.s.d.r/8 ≤ 1/10) :
    ∃ y : SignedFace f, y.fixed = x.fixed ∪ q.u.J ∧ y.x = q.point ∧
      q.face = univ \ y.fixed ∧
      q.u.restricted = y.rows q.u.restricted.target ∧
      ∃ h : SignedFace.Step x y, h.D = w.Dstar ∧ h.J = q.u.J := by
  have fresh : Disjoint x.fixed q.u.J := disjoint_left.mpr fun i hi hj =>
    (mem_sdiff.mp (hs ▸ q.planned.subset hj : i ∈ univ \ x.fixed)).2 hi
  have hz (i) (hi : i ∈ x.fixed) : w.Dstar i = 0 := by
    have hf : i ∉ plan.face := by simp [hs,hi]
    exact LateMarks.off_face w P i (fun j => plan.padded j i hf) (slope i hf)
  have hf : q.face = univ \ (x.fixed ∪ q.u.J) := by
    ext; simp [face,hs]
  have ho (i) (hi : i ∉ q.u.J) : q.point i = x.x i + w.Dstar i := by
    rw [← hx]; exact ite_eq_right hi
  let y : SignedFace f := {
    fixed := x.fixed ∪ q.u.J
    x := q.point
    free := by
      obtain ⟨i,hi⟩ := q.face_nonempty
      rw [hf] at hi
      exact fun h => (mem_sdiff.mp hi).2 (h.symm ▸ mem_univ i)
    pinned := by
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · rw [ho i (disjoint_left.mp fresh hi),hz i hi,add_zero,x.pinned i hi]
      rw [point,ite_eq_left hi,q.u.signs i hi]
    inside := by
      intro i hi
      have h : i ∈ q.face := hf.symm ▸ mem_sdiff.mpr ⟨mem_univ _,hi⟩
      rw [ho i (mem_sdiff.mp h).2,← hx]
      exact (abs_add_le _ _).trans ((add_le_add le_rfl (w.outside
        (fun hh => (mem_sdiff.mp h).2 (q.fixed hh)))).trans (hb i (mem_sdiff.mp h).1)) }
  let l : SignedFace.Step x y := ⟨w.Dstar,q.u.J,fresh,rfl,hz,ho⟩
  refine ⟨y,rfl,rfl,hf,?_,l,rfl,rfl⟩
  have hv : p.s.d.v = (x.rows p.s.target).v := congrArg RowData.v hr
  have hafter (j) : q.u.after j = l.ratio j * (y.rows q.u.restricted.target).ell j := by
    have ha := q.u.after_eq j
    rw [q.u.hd,hr] at ha
    have hh := l.after p.s.target j
    rw [← ha,← show l.ratio j*(y.rows (l.rescale p.s.target)).ell j =
      l.ratio j*(y.rows q.u.restricted.target).ell j from rfl,← hh]
    change (x.rows p.s.target).after w.Dstar q.u.J (p.s.x+w.Dstar) q.u.ε j =
      (x.rows p.s.target).after w.Dstar q.u.J (x.x+w.Dstar) q.point j
    rw [hx]
    unfold RowData.after RowData.delta
    congr 1
    exact sum_congr rfl fun i hi => by rw [point,ite_eq_left hi]
  have hv' : q.u.restricted.v = (y.rows q.u.restricted.target).v := by
    funext j
    change onFace (p.s.d.v j) q.u.J = _
    rw [hv]
    exact l.normal p.s.target j
  have hg : q.u.restricted.ell = (y.rows q.u.restricted.target).ell := by
    funext j
    have hh : q.u.ρ j = l.ratio j := by
      rw [Signing.ρ,hv]
      exact l.ratio_mass p.s.target _
    change q.u.after j/q.u.ρ j = _
    rw [hafter,hh,mul_div_cancel_left₀ _ (l.ratio_pos j).ne']
  exact congrArg₂ (fun v ell => RowData.mk v ell q.u.restricted.target) hv' hg


end
end LateResult
end Slicing.Paper.Correction.Dyadic.Preparation
end
end

@[expose] public section

/-! # §9. The geometric fields of the next phase-two input -/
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


namespace Preparation.LateResult
variable {b : StageState s V P e face i Λ₀ C C' μ A H ε}
  {y : b.Bundle w} {C₀ K : ℝ}
  (q : LateResult y.g b.schedule p.o C₀)

include b in
theorem after_late : lateTwo N (i+1) := late_succ b.schedule (s.late_iff.mp b.law.late)

structure Geometry (q : LateResult y.g b.schedule p.o C₀)
    (K : ℝ) (hδ : 1 ≤ b.par.δ*L N) : Prop where
  life : q.nextInput.q.Lifetime q.nextInput.rows
  rows : q.nextInput.q.Rows q.nextInput.rows s.c₁ C 1
  mass : q.nextInput.MassHistory K (i+1)
  base : q.nextInput.Baseline C 1
  fits : (q.exceptions hδ).Matches q.nextInput.d
  cap : (q.exceptions hδ).Caps z .lateTwo 2
  normal : ∀ j, (∑ l, q.nextInput.d.v j l ^ 2) = 1
  linear : ∀ l ∉ q.face, q.nextInput.d.A (Pi.single l 1) = 0
  amount : q.nextInput.q.throughPlateau = true → q.nextInput.d.a = 1/T N
  schedule : Signing.PhaseTwoAt (q.params (after_late (b:=b))) Λ₀ (i+1)
  plateau : q.nextInput.q.throughPlateau = decide (i+1 ≤ plateauEnd N)
  smallCoeff : Radial.smallCoeff q.nextInput*T N ≤ 1/(2*(1+8*Real.pi))

theorem geometry (hδ : 1 ≤ b.par.δ*L N)
    (h : s.MassHistory K i) (hK : max (2*C) (256*C/s.c₁^2) = K)
    (hc : 42949672960 ≤ C) (hprev : s.q.Lifetime s.rows)
    (ht : (s.q.lateStart:ℝ) ≤ T N^2) (hc₁ : s.c₁ ≤ 3/4*Real.exp (-10)) :
    Geometry q K hδ := by
  have hl := s.late_iff.mp b.law.late
  obtain ⟨h₁,h₂⟩ := q.rows y.l hc hl hprev ht hc₁
  have hi := after_late (b:=b)
  have hsc := q.schedule hi
  let hP := q.params hi
  refine ⟨h₁,h₂,q.mass h y.l (by linarith only [hc]) hK b.baseline.hcp (.inr b.budget),
    ?_,q.matchesNext hδ,q.caps hδ rfl,q.next_normal,q.next_slope b.linear,?_,hsc,rfl,b.smallCoeff⟩
  · refine ⟨h₂,b.baseline.hN,b.baseline.hn,b.baseline.hk,fun j => (q.next_normal j).le,
      b.baseline.ε,hP.early_radius,?_,hP.hΛ.le,?_,hP.ha.le,hP.ha',
      b.baseline.hcp,b.baseline.hcp',b.baseline.ht,b.baseline.hL,b.baseline.large,b.baseline.hphi⟩
    · exact b.schedule.half_radius.trans (by linarith only [b.baseline.hr'])
    rw [show q.nextInput.d.r = q.nextInput.d.Λ/(9*q.nextInput.d.p) from
      by simpa only [one_mul] using (show q.nextInput.d.r = 1*q.nextInput.d.Λ/(9*q.nextInput.d.p) from hP.hr)]
    exact le_of_eq (mul_div_cancel₀ _ (by have := q.nextInput.d.p_pos; positivity)).symm
  intro hp
  change decide (i+1 ≤ plateauEnd N) = true at hp
  exact aTwo_plateau (zero_lt_one.trans_le s.q.hl) s.q.ht ((Nat.le_add_right _ _).trans hi)
    (of_decide_eq_true hp)

end Preparation.LateResult
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §9. The constants of the two projection tests are unchanged on the next face -/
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


namespace Preparation.LateResult
variable {b : StageState s V P e face i Λ₀ C C' μ A H ε}
  {y : b.Bundle w} {C₀ K : ℝ}
  (q : LateResult y.g b.schedule p.o C₀)

def transfer :
    StageParameters q.nextInput (q.params (after_late (b:=b))) z C C' μ A H ε where
  W := b.par.W
  G := b.par.G
  M := b.par.M
  F := b.par.F
  l₀ := b.par.l₀
  δ := b.par.δ
  κ := b.par.κ
  cw := b.par.cw
  K := b.par.K
  hl := b.par.hl
  hδ := b.par.hδ
  hδ' := b.par.hδ'
  hκ := b.par.hκ
  hK := b.par.hK
  hcw := b.par.hcw
  hcw' := b.par.hcw'
  w_nn := b.par.w_nn
  w_le := b.par.w_le
  G_le := b.par.G_le
  smallRad := b.par.smallRad
  radius := b.par.radius
  frame := b.par.frame
  count := b.par.count
  hT := b.par.hT
  hC := b.par.hC
  sign := b.par.sign
  shift := b.par.shift
  res := b.par.res
  large := b.par.large
  scale := b.par.scale
  widths := b.par.widths
  first := b.par.first
  moment := b.par.moment
  reserve := b.par.reserve
  alpha := b.par.alpha
  chain := b.par.chain
  scales := b.par.scales
  main := b.par.main
  small := b.par.small
  rate := b.par.rate
  loss := b.par.loss
  extra := b.par.extra

theorem constants :
    LawConstants q.nextInput (b.nextPrep y.l).o C (Radial.coeff C μ P.cR) C' := by
  have h := b.law.constants
  have hm : p.o.M = (b.nextPrep y.l).o.M := b.hM
  refine ⟨h.three,h.five,h.first,?_,?_,h.bands,h.large,h.tau,h.cp,h.scale⟩
  · have hh := h.prior
    unfold beforeConst coreConst at hh ⊢
    rw [hm] at hh
    exact hh
  have hh := h.final
  unfold finalConst coreConst at hh ⊢
  rw [hm] at hh
  exact hh

end Preparation.LateResult
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§8–9. The successor again admits the joint projection construction -/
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

namespace Preparation.LateResult
variable {b : StageState s V P e face i Λ₀ C C' 1 A H ε}
  {y : b.Bundle w} {C₀ K : ℝ} (q : LateResult y.g b.schedule p.o C₀)
  {hδ : 1 ≤ b.par.δ*L N}

theorem flags (g : q.Geometry K hδ) : (b.nextPrep y.l).final = q.nextInput.finalRange := by
  change decide (finalTwo N (i+1)) = _
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans g.schedule.final.symm)

theorem law (g : q.Geometry K hδ)
    (hi : i+1 ≤ horizonTwo N)
    (hless : q.nextInput.q.p*q.nextInput.q.B ≤ (N:ℝ)^2)
    (hb : 1 ≤ q.nextInput.q.B) :
    LawInput y.g.v q.nextInput C (Radial.coeff C 1 P.cR) C' 1 :=
  q.cut.law (s':=q.nextInput) (a:=q.advance) (P':=q.params (after_late (b:=b)))
    rfl rfl rfl g.rows y.l.upper (q.flags g) rfl q.constants g.schedule b.start hi rfl
    zero_le_one b.law.cp hless hb b.law.width

theorem doubled : q.nextInput.q.p = 2*q.nextInput.q.pAt (q.nextInput.q.now-1) := by
  rw [q.price]
  change 2*s.q.p = 2*q.advance.prices (s.q.now+1-1)
  rw [Nat.add_sub_cancel,Signing.Advance.prices]
  change 2*s.q.p = 2*(if s.q.now ≤ s.q.now then s.q.p else q.advance.p)
  rw [ite_eq_left le_rfl]

set_option maxHeartbeats 1600000 in
def nextState (g : q.Geometry K hδ) (hW : b.par.W = 2)
    (hprev : s.q.UnitBirths) (hc : y.r.Counts) (hi : i+1 ≤ horizonTwo N)
    (hless : q.nextInput.q.p*q.nextInput.q.B ≤ (N:ℝ)^2)
    (hb : 1 ≤ q.nextInput.q.B) :
    StageState q.nextInput y.g.v (q.params (after_late (b:=b))) (q.exceptions hδ)
      q.face (i+1) Λ₀ C C' 1 A H ε where
  par := q.transfer
  law := q.law g hi hless hb
  schedule := g.schedule
  start := b.start
  horizon := hi
  drad := rfl
  budget := q.next_beta
  epsCoeff := b.epsCoeff
  unit := g.normal
  level := g.mass.high
  double := q.doubled
  hM := rfl
  plateau := rfl
  amount := g.amount
  smallCoeff := g.smallCoeff
  mu := zero_le_one
  baseline := g.base
  fits := g.fits
  cap := by
    change (q.exceptions hδ).Caps z .lateTwo b.par.W
    rw [hW]
    exact g.cap
  sum := (y.history q hprev hc).2
  sub := q.subset
  dense := q.next_dense
  padded := q.next_padded
  linear := g.linear

end Preparation.LateResult

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The first late state, from the last early step -/
noncomputable section
namespace Slicing.Paper.EarlyStep.FirstJoint
open Finset Signing Correction.Dyadic Correction.Dyadic.Preparation
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {K C G ε Λ₀ : ℝ} {P : Height.Params s.data}
  {o : OrderData N n k} {b : RowWidths N}
  {a : EarlyStep P b ε G} {phase : PhaseTwoAt P Λ₀ i}
  {h₀ : a.one = false} {hl : s.q.now+1 = s.q.lateStart}
  (g : a.FirstJoint w h₀ hl)
  (z : a.Result w o phase.rates C)
  (hwait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart)


variable {C' H A ε' : ℝ}


theorem plateau_start (h : s.MassHistory K i) (hl : s.q.now+1 = s.q.lateStart) :
    plateauStart N ≤ i+1 ∧ i+1 ≤ plateauEnd N := by
  have ht := h.time
  have hus : ⌈150*T N⌉₊ ≤ ⌈350*T N⌉₊ := Nat.ceil_mono (by linarith only [s.q.ht])
  unfold plateauEnd
  omega

theorem first_weight (h₀ : a.one = false) (hl : s.q.now+1 = s.q.lateStart)
    (h : s.MassHistory K i) (hb : s.HasBudget) (hunit : s.q.UnitBirths)
    (hwidth : 4/s.c₁ ≤ T N) (hscale : T N^120 ≤ L N) :
    let p := a.first w h₀ hl
    (∑ j ∈ p.o.recent, p.o.f j) ≤ L N^4*(z.liveInput hwait).q.B := by
  obtain ⟨hc,hk,hC⟩ := Result.prepare_bands (w:=w) h₀ h hb hwidth hscale
  have ha : 1/L N ≤ s.d.a := by
    rw [phase.amount]
    exact aTwo_lower (zero_lt_one.trans_le s.q.hl) s.q.ht _
  let p := a.first w h₀ hl
  exact z.u.weight_phase_two (z.advance hwait) hunit p.phase p.late hC hc
    (a.start.eq22 w P) ha hk rfl p.a p.pos p.plateau

theorem first_amount (h : s.MassHistory K i) (hl : s.q.now+1 = s.q.lateStart) :
    (z.liveInput hwait).d.a = 1/T N :=
  aTwo_plateau (zero_lt_one.trans_le s.q.hl) s.q.ht
    (plateau_start h hl).1 (plateau_start h hl).2

theorem first_final (h : s.MassHistory K i) (hl : s.q.now+1 = s.q.lateStart) :
    false = (z.liveInput hwait).finalRange := by
  symm
  by_contra! ht
  have hh := (z.schedule hwait h).final.mp (by simpa using ht)
  exact (finalTwo_after (zero_lt_one.trans_le s.q.hl) s.q.ht hh).not_ge (plateau_start h hl).2

theorem first_law (hz : z.u.J = g.y.J) (h : s.MassHistory K i)
    (hr : (z.liveInput hwait).q.Rows (z.liveInput hwait).rows s.c₁ a.C 1)
    (hconst : LawConstants s (a.first w h₀ hl).o a.C (Radial.coeff a.C 1 P.cR) C')
    (hstart : L N^220 ≤ Λ₀) (hi : i+1 ≤ horizonTwo N)
    (hcp : 0 < s.cp) (hwidth : 4/s.c₁ ≤ T N)
    (hless : (z.liveInput hwait).q.p*(z.liveInput hwait).q.B ≤ (N:ℝ)^2)
    (hB : 1 ≤ (z.liveInput hwait).q.B) :
    LawInput g.v (z.liveInput hwait) a.C (Radial.coeff a.C 1 P.cR) C' 1 := by
  have t : Cut g.v z.u := cut g.v (hz.trans g.active) z.free a.dense a.padded
  refine t.law (s':=z.liveInput hwait) (a:=z.advance hwait) (P':=z.params hwait h)
    rfl rfl rfl hr (a.levels w).upper (first_final z hwait h hl)
    (first_amount z hwait h hl).symm ?_ (z.schedule hwait h) hstart hi rfl zero_le_one
    hcp hless hB hwidth
  exact ⟨hconst.three,hconst.five,hconst.first,hconst.prior,hconst.final,hconst.bands,
    hconst.large,hconst.tau,hconst.cp,hconst.scale⟩

set_option maxHeartbeats 2300000 in
def state (hz : z.u.J = g.y.J) (h : s.MassHistory K i)
    (hr : (z.liveInput hwait).q.Rows (z.liveInput hwait).rows s.c₁ a.C 1)
    (hconst : LawConstants s (a.first w h₀ hl).o a.C (Radial.coeff a.C 1 P.cR) C')
    (hstart : L N^220 ≤ Λ₀) (hi : i+1 ≤ horizonTwo N)
    (hcp : 0 < s.cp) (hwidth : 4/s.c₁ ≤ T N)
    (hless : (z.liveInput hwait).q.p*(z.liveInput hwait).q.B ≤ (N:ℝ)^2)
    (hB : 1 ≤ (z.liveInput hwait).q.B) (hb : s.HasBudget) (hunit : s.q.UnitBirths)
    (par : StageParameters s P b a.C C' 1 A H ε') (hW : par.W = 2)
    (base : s.Baseline a.C 1)
    (hsc : Radial.smallCoeff s*T N ≤ 1/(2*(1+8*Real.pi)))
    (hδ : 1 ≤ a.tune.δ*L N)
    (hcap : (z.exceptions hwait hδ).live.Caps b .lateTwo 2)
    (hsub : z.survivingFace ⊆ g.v.K) :
    StageState (z.liveInput hwait) g.v (z.params hwait h)
      (z.exceptions hwait hδ).live z.survivingFace (i+1) Λ₀ a.C C' 1 A H ε' where
  par := z.transfer hwait h par
  law := g.first_law z hwait hz h hr hconst hstart hi hcp hwidth hless hB
  schedule := z.schedule hwait h
  start := hstart
  horizon := hi
  drad := rfl
  budget := z.next_beta hwait
  epsCoeff := a.start.cf
  unit := z.next_normal hwait
  level := z.u.live_high (z.advance hwait) ((a.levels w).phase.trans h₀)
  double := z.u.live_price (z.advance hwait) rfl
  hM := rfl
  plateau := rfl
  amount := fun _ => first_amount z hwait h hl
  smallCoeff := hsc
  mu := zero_le_one
  baseline := z.baseline hwait h base hr
  fits := (z.matchesNext hwait hδ).live
  cap := by
    change (z.exceptions hwait hδ).live.Caps b .lateTwo par.W
    rw [hW]
    exact hcap
  sum := first_weight z hwait h₀ hl h hb hunit hwidth hconst.scale
  sub := hsub
  dense := z.next_dense hwait
  padded := z.next_padded hwait
  linear := z.next_slope hwait

end Slicing.Paper.EarlyStep.FirstJoint
end
end

@[expose] public section

/-! # §9. A late input with the data needed to iterate on the original face -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Signing Tests Preparation
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ : ℝ}

structure LateNode (f : Family) (z : RowWidths f.n) (Λ₀ C C' A H ε c₁ : ℝ) where
  ι : Type
  κ : Type
  i : ℕ
  s : MaxInput f.n f.n f.k ι
  p : Preparation f.n f.n f.k κ
  V : p.WithMarks z.hd
  P : Height.Params s.data
  e : s.q.Exceptions s.rows
  face : Finset (Fin f.n)
  b : StageState s V P e face i Λ₀ C C' 1 A H ε
  x : SignedFace f
  fixed : face = univ \ x.fixed
  point : s.x = x.x
  rows : s.rows = x.rows s.target
  box : ∀ j ∈ face, |s.x j| + s.d.r/4 ≤ 1/10
  width : b.par.W = 2
  mass : s.MassHistory (max (2*C) (256*C/c₁^2)) i
  birth : s.q.UnitBirths
  life : s.q.Lifetime s.rows
  time : (s.q.lateStart:ℝ) ≤ T f.n^2
  gap : s.c₁ = c₁
  small : c₁ ≤ 3/4*Real.exp (-10)
  large : 42949672960 ≤ C
  scale : 1 ≤ b.par.δ*L f.n
  margin : Margin s z b.par.K
  price : s.q.p*s.q.B < (f.n:ℝ)^2
  plateau : s.q.throughPlateau = decide (i ≤ plateauEnd f.n)
  earlier : p.s.q.RecentDoubling
  recent : s.q.RecentDoubling
  coeff : s.q.Cd = p.s.q.Cd
  across : ∀ p' : Preparation f.n f.n f.k ι, p'.s = s → Nonempty (JointAcross V p')

namespace LateNode
variable (a : LateNode f z Λ₀ C C' A H ε c₁)

theorem before : a.i < horizonTwo f.n := by
  refine lt_of_le_of_ne a.b.horizon ?_
  intro h
  have hΛ : 1 ≤ Λ₀ := (one_le_pow₀ a.s.q.hl).trans a.b.start
  have hp := priceTwo_horizon hΛ f.n
  rw [←h,←a.b.schedule.price,a.s.hp] at hp
  exact a.price.not_ge (hp.trans (le_mul_of_one_le_right a.s.q.pp.le a.b.law.budget))

theorem bundle (w : Move a.s.data) : Nonempty (a.b.Bundle w) := by
  apply a.b.assemble
  intro j hj
  have h₁ := a.box j hj
  have h₂ : |w.Dstar j| ≤ 7*a.s.d.r/8 :=
    (show |w.Dstar j| ≤ ‖w.Dstar‖ by simpa using norm_le_pi_norm w.Dstar j).trans
      (a.b.h45 w).h22.2.2
  exact (abs_add_le (a.s.x j) (w.Dstar j)).trans (by linarith only [h₁,h₂,abs_nonneg (a.s.x j)])

variable {w : Move a.s.data} (y : a.b.Bundle w)
  {A₁ R K₀ C₀ C₁ C₂ H₀ : ℝ}

theorem counts : y.r.Counts :=
  a.mass.counts y.l.phase ((show 1 ≤ C by linarith only [a.large]).trans_eq y.l.upper.symm)
    (.inr a.b.budget)

abbrev Result (C₀ : ℝ) := LateResult y.g a.b.schedule a.p.o C₀

structure Rates (a : LateNode f z Λ₀ C C' A H ε c₁)
    (A₁ R K₀ C₀ C₁ C₂ : ℝ) : Prop where
  coeff : Signing.Coefficients a.s z ε H (65*A) A₁
    (LiftEnergy.energyCoeff (signingWidth C C') a.s.c₁ a.s.c₁) R K₀ C₀
  fixed : StageState.FixedRates f.n z.D C C' 1 a.s.c₁ a.s.q.M a.s.τ A A₁ R C₀ C₁ C₂
    a.b.par.K a.b.par.l₀ a.b.par.κ

theorem sign (hsize : y.g.marks.J.card < a.face.card)
    (h : a.Rates A₁ R K₀ C₀ C₁ C₂) (he : y.exits C₂) :
    Nonempty (a.Result y C₀) := by
  apply y.successor_of_exits a.across a.coeff a.earlier hsize a.plateau a.margin h.coeff h.fixed
    _ a.life a.time he
  rw [a.gap]
  exact a.mass

theorem geometry (q : a.Result y C₀) :
    q.Geometry (max (2*C) (256*C/c₁^2)) a.scale :=
  q.geometry a.scale a.mass (by rw [a.gap]) a.large a.life a.time
    (a.gap.trans_le a.small)

end LateNode
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §9. The next signed face with its actual history -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Signing Tests Preparation
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ : ℝ}
namespace LateNode
variable (a : LateNode f z Λ₀ C C' A H ε c₁) {w : Move a.s.data}
  (y : a.b.Bundle w) {A₁ R K₀ C₀ C₁ C₂ : ℝ}
  (q : a.Result y C₀)


theorem step_face :
    ∃ t : SignedFace f, t.fixed = a.x.fixed ∪ q.u.J ∧ t.x = q.point ∧
      q.face = univ \ t.fixed ∧
      q.u.restricted = t.rows q.u.restricted.target ∧
      ∃ h : SignedFace.Step a.x t, h.D = w.Dstar ∧ h.J = q.u.J := by
  exact q.face_step a.x a.b.linear a.fixed a.point a.rows (fun j hj =>
    by
      change |a.s.x j| + a.s.d.r/8 ≤ 1/10
      linarith only [a.box j hj,a.s.d.r_nn])

def nextFace := Classical.choose (a.step_face y q)

theorem step_data :
    (a.nextFace y q).fixed = a.x.fixed ∪ q.u.J ∧ (a.nextFace y q).x = q.point ∧
      q.face = univ \ (a.nextFace y q).fixed ∧
      q.nextInput.rows = (a.nextFace y q).rows q.nextInput.target ∧
      ∃ h : SignedFace.Step a.x (a.nextFace y q), h.D = w.Dstar ∧ h.J = q.u.J :=
  Classical.choose_spec (a.step_face y q)

theorem next_box (j : Fin f.n) (hj : j ∈ q.face) :
    |q.nextInput.x j| + q.nextInput.d.r/4 ≤ 1/10 := by
  have h₁ : |q.nextInput.x j| ≤ |a.s.x j| + a.s.d.r/8 := (q.next_point _ hj).2
  have h₂ : q.nextInput.d.r ≤ a.s.d.r/2 := a.b.schedule.half_radius
  have h₃ := a.box j (mem_sdiff.mp hj).1
  linarith only [h₁,h₂,h₃]

set_option maxHeartbeats 2200000 in
def child (hp : q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2)
    (hb : 1 ≤ q.nextInput.q.B) : LateNode f z Λ₀ C C' A H ε c₁ where
  ι := a.ι ⊕ ℝ
  κ := a.ι
  i := a.i+1
  s := q.nextInput
  p := a.b.nextPrep y.l
  V := y.g.v
  P := q.params (LateResult.after_late (b:=a.b))
  e := q.exceptions a.scale
  face := q.face
  b := q.nextState (a.geometry y q) a.width a.birth (a.counts y) a.before hp.le hb
  x := a.nextFace y q
  fixed := (a.step_data y q).2.2.1
  point := (a.step_data y q).2.1.symm
  rows := (a.step_data y q).2.2.2.1
  box := a.next_box y q
  width := a.width
  mass := (a.geometry y q).mass
  birth := (y.history q a.birth (a.counts y)).1
  life := (a.geometry y q).life
  time := a.time
  gap := a.gap
  small := a.small
  large := a.large
  scale := a.scale
  margin := ⟨a.margin.old,a.margin.recent⟩
  price := hp
  plateau := rfl
  earlier := a.recent
  recent := q.recentDouble a.recent
  coeff := rfl
  across := fun p' h => ⟨q.across p' h⟩

theorem child_rates (hp : q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2)
    (hb : 1 ≤ q.nextInput.q.B) (h : a.Rates A₁ R K₀ C₀ C₁ C₂) :
    (a.child y q hp hb).Rates A₁ R K₀ C₀ C₁ C₂ := by
  have t := h.coeff
  exact ⟨⟨q.late,Nat.succ_ne_zero _,t.cp,t.D,t.Fnn,t.Ann,t.Bnn,t.direct,
    t.cf,t.ch,t.miss,t.marks,t.rows,t.small,t.lift⟩,h.fixed⟩

end LateNode
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §9. Stopping on a late input with budget less than one -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {ι : Type*} {s : MaxInput f.n f.n f.k ι}

theorem MaxInput.late_stop (x : SignedFace f) (e : s.q.Exceptions s.rows)
    (hrow : s.rows = x.rows s.target)
    (h : s.q.Rows s.rows c₁ C 1) (hm : e.Matches s.d)
    (hc : e.Caps z .lateTwo 2) (hb : s.data.d.betaPlus ≤ s.q.B) (hB : s.q.B < 1)
    (hw : |z.ordinaryWidth .lateTwo 2| ≤ c₁/100)
    (hn : (x.fixed.card:ℝ) ≤ B*f.k/Paper.price f.n f.D) :
    f.TargetFace B c₁ := by
  have he : e.Matches s.data.d :=
    ⟨hm.v,hm.ell,hm.p,hm.L_eq,hm.T_eq,hm.exceptional,hm.deferred⟩
  obtain ⟨ht,hu⟩ := hc.terminal he h hb hB
  refine x.target s.target hn (fun j => (ht j).1) ?_ ?_
  · rw [← hrow]
    exact fun j => (ht j).2
  rw [← hrow]
  intro j
  exact (hu j).trans (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2)

namespace Correction.Dyadic.LateNode
variable (a : LateNode f z Λ₀ C C' A H ε c₁)
  {w : Move a.s.data} (y : a.b.Bundle w) {C₀ : ℝ} (q : a.Result y C₀)

theorem size (hn : (a.x.fixed.card:ℝ) + y.g.marks.J.card ≤ B*f.k/Paper.price f.n f.D)
    (hB : B*f.k/Paper.price f.n f.D < f.n) : y.g.marks.J.card < a.face.card := by
  have := hn.trans_lt hB
  have h : a.x.fixed.card + y.g.marks.J.card < f.n := by exact_mod_cast this
  have he : a.face.card = f.n-a.x.fixed.card := by
    rw [a.fixed,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

theorem stop (hb : q.nextInput.q.B < 1) (hw : |z.ordinaryWidth .lateTwo 2| ≤ c₁/100)
    (hn : (a.x.fixed.card:ℝ) + y.g.marks.J.card ≤ B*f.k/Paper.price f.n f.D) :
    f.TargetFace B c₁ := by
  have hg := a.geometry y q
  have hd := a.step_data y q
  refine MaxInput.late_stop (a.nextFace y q) (q.exceptions a.scale) hd.2.2.2.1
    (a.gap ▸ hg.rows) hg.fits hg.cap q.next_beta hb hw ?_
  rw [hd.1]
  refine le_trans ?_ hn
  rw [← q.active]
  exact_mod_cast card_union_le a.x.fixed q.u.J

end Correction.Dyadic.LateNode
end Slicing.Paper
end
end

@[expose] public section

/-! # §9. The complete late induction with the two global bounds stated on prefixes -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ : ℝ}

/-- Each edge stores the concrete signing, tests, and (16). Both product
and coordinate estimates can therefore be proved by induction on the prefix. -/
inductive Prefix (a : LateNode f z Λ₀ C C' A H ε c₁) (C₀ : ℝ) :
    LateNode f z Λ₀ C C' A H ε c₁ → Type 1 where
  | start : Prefix a C₀ a
  | step {b} (t : Prefix a C₀ b) {w : Move b.s.data} (y : b.b.Bundle w)
      (q : b.Result y C₀)
      (hp : q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2)
      (hb : 1 ≤ q.nextInput.q.B) :
      Prefix a C₀ (b.child y q hp hb)

variable {a b : LateNode f z Λ₀ C C' A H ε c₁}

theorem Prefix.rates (t : Prefix a C₀ b) (h : a.Rates A₁ R K₀ C₀ C₁ C₂) :
    b.Rates A₁ R K₀ C₀ C₁ C₂ := by
  induction t with
  | start => exact h
  | @step b t w y q hp hb ih => exact b.child_rates y q hp hb ih

structure Bounds (a : LateNode f z Λ₀ C C' A H ε c₁) (C₀ B : ℝ) : Prop where
  coordinates : ∀ {b}, Prefix a C₀ b → ∀ {w : Move b.s.data} (y : b.b.Bundle w),
    (b.x.fixed.card:ℝ)+y.g.marks.J.card ≤ B*f.k/Paper.price f.n f.D
  product : ∀ {b}, Prefix a C₀ b → ∀ {w : Move b.s.data} (y : b.b.Bundle w)
    (q : b.Result y C₀), 1 ≤ q.nextInput.q.B → q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2

def Exits (a : LateNode f z Λ₀ C C' A H ε c₁) (C₀ C₂ : ℝ) :=
  ∀ {b}, Prefix a C₀ b → ∀ {w : Move b.s.data} (y : b.b.Bundle w), y.exits C₂

set_option maxHeartbeats 2000000 in
theorem finish (rates : a.Rates A₁ R K₀ C₀ C₁ C₂)
    (h : a.Bounds C₀ B) (he : a.Exits C₀ C₂)
    (hw : |z.ordinaryWidth .lateTwo 2| ≤ c₁/100)
    (hB : B*f.k/Paper.price f.n f.D < f.n) : f.TargetFace B c₁ := by
  suffices aux : ∀ (d : ℕ) {b}, Prefix a C₀ b → horizonTwo f.n ≤ b.i + d → f.TargetFace B c₁ by
    exact aux (horizonTwo f.n) .start (Nat.le_add_left _ _)
  intro d
  induction d with
  | zero =>
    intro b _ hn
    exact (b.before.not_ge (by simpa using hn)).elim
  | succ d ih =>
    intro b t hn
    obtain ⟨w⟩ := b.s.exists_move
    obtain ⟨y⟩ := b.bundle w
    have hsize := h.coordinates t y
    obtain ⟨q⟩ := b.sign y (b.size y hsize hB) (t.rates rates) (he t y)
    rcases lt_or_ge q.nextInput.q.B 1 with hb | hb
    · exact b.stop y q hb hw hsize
    have hp := h.product t y q hb
    refine ih (t.step y q hp hb) ?_
    change horizonTwo f.n ≤ b.i+1+d
    omega

end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §14. Signing and selection carried by a concrete successive face -/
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

namespace StageState.Bundle
variable {b : StageState s V P e face i Λ₀ C C' μ A H ε}
  (y : b.Bundle w) {A₁ R K₀ C₀ : ℝ}


set_option maxHeartbeats 1900000 in
theorem actual_step
    (hacross : ∀ p' : Preparation N n k ι, p'.s = s → Nonempty (JointAcross V p'))
    (hCd : s.q.Cd = p.s.q.Cd) (hd : p.s.q.RecentDoubling)
    (hsize : y.g.marks.J.card < face.card)
    (hpl : s.q.throughPlateau = decide (i ≤ plateauEnd N))
    (hmargin : Margin s z b.par.K)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁
      (energyCoeff (signingWidth C C') s.c₁ s.c₁) R K₀ C₀)
    (hC₀ : 0 ≤ C₀)
    (hlog : y.comparison A₁ R C₀) :
    ∃ q : LateResult y.g b.schedule p.o C₀, JointAcross.Witness y.g y.st q := by
  obtain ⟨x⟩ := hacross (b.nextPrep y.l) rfl
  have he := b.law.prev.trans_le (width C C')
  have hl := s.late_iff.mp b.law.late
  have hnum'' : Signing.Coefficients s z ε H (65*A) A₁
      (energyCoeff (signingWidth C C') s.c₁ y.r.c₁) R K₀ C₀ := by
    rw [y.l.lower]
    exact hnum
  apply x.realize y.g y.st hCd hd he b.sub hsize y.fixed hl
    (Preparation.scheduled_prior b.schedule hl y.l.phase hpl) hmargin hnum'' hC₀
  intro q u c hs hc hp
  have ho := JointAcross.order_eq (p:=p) (p':=b.nextPrep y.l) y.t.price P
  have hrows := x.faceRows hCd y.st.marked
  have pay := y.st.payment p.phase p.plateau ho x.next x.birth
  obtain ⟨h₁,h₂⟩ := hs.retention c hrows y.l.phase hl pay.ages
    (fun j hj => x.ratio hCd hj) p.prepared (he.trans y.st.hC) hmargin
  exact hlog q u c hs hc hp h₁ h₂


end StageState.Bundle
end Slicing.Paper.Correction.Dyadic

noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Signing Tests Preparation
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ : ℝ}
namespace LateNode
variable (a : LateNode f z Λ₀ C C' A H ε c₁) {w : Move a.s.data}
  (y : a.b.Bundle w) {A₁ R K₀ C₀ C₁ C₂ : ℝ}
  (q : a.Result y C₀)

def Witness : Prop := JointAcross.Witness y.g y.st q

theorem actual (hsize : y.g.marks.J.card < a.face.card)
    (h : a.Rates A₁ R K₀ C₀ C₁ C₂) (he : y.exits C₂) :
    ∃ t : a.Result y C₀, a.Witness y t := by
  refine y.actual_step a.across a.coeff a.earlier hsize a.plateau a.margin h.coeff
    (by linarith only [h.fixed.base]) ?_
  apply y.comparison_of_exits h.coeff h.fixed _ a.life a.time he
  rw [a.gap]
  exact a.mass

end LateNode
end Slicing.Paper.Correction.Dyadic
end
end
end

@[expose] public section

/-! # §14. Only prefixes with the retained signing and optimization witnesses are required -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ : ℝ}


variable {a b : LateNode f z Λ₀ C C' A H ε c₁}

inductive Prefix.Valid : {b : LateNode f z Λ₀ C C' A H ε c₁} → Prefix a C₀ b → Prop where
  | start : Valid (.start : Prefix a C₀ a)
  | step {b : LateNode f z Λ₀ C C' A H ε c₁} {t : Prefix a C₀ b} {w : Move b.s.data} {y : b.b.Bundle w}
      {q : b.Result y C₀}
      {hp : q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2}
      {hb : 1 ≤ q.nextInput.q.B}
      (v : Valid t) (wit : b.Witness y q) : Valid (t.step y q hp hb)

structure PrefixBounds (a : LateNode f z Λ₀ C C' A H ε c₁) (C₀ B : ℝ) : Prop where
  coordinates : ∀ {b}, ∀ t : Prefix a C₀ b, t.Valid → ∀ {w : Move b.s.data} (y : b.b.Bundle w),
    (b.x.fixed.card:ℝ)+y.g.marks.J.card ≤ B*f.k/Paper.price f.n f.D
  product : ∀ {b}, ∀ t : Prefix a C₀ b, t.Valid → ∀ {w : Move b.s.data} (y : b.b.Bundle w)
    (q : b.Result y C₀), b.Witness y q → 1 ≤ q.nextInput.q.B → q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2


set_option maxHeartbeats 2000000 in
theorem finish_valid (rates : a.Rates A₁ R K₀ C₀ C₁ C₂)
    (h : a.PrefixBounds C₀ B) (he : a.Exits C₀ C₂)
    (hw : |z.ordinaryWidth .lateTwo 2| ≤ c₁/100)
    (hB : B*f.k/Paper.price f.n f.D < f.n) : f.TargetFace B c₁ := by
  suffices aux : ∀ (d : ℕ) {b}, ∀ t : Prefix a C₀ b, t.Valid → horizonTwo f.n ≤ b.i + d → f.TargetFace B c₁ by
    exact aux (horizonTwo f.n) .start .start (Nat.le_add_left _ _)
  intro d
  induction d with
  | zero =>
    intro b _ _ hn
    exact (b.before.not_ge (by simpa using hn)).elim
  | succ d ih =>
    intro b t v hn
    obtain ⟨w⟩ := b.s.exists_move
    obtain ⟨y⟩ := b.bundle w
    have hsize := h.coordinates t v y
    obtain ⟨q,hq⟩ := b.actual y (b.size y hsize hB) (t.rates rates) (he t y)
    rcases lt_or_ge q.nextInput.q.B 1 with hb | hb
    · exact b.stop y q hb hw hsize
    have hp := h.product t v y q hq hb
    refine ih (t.step y q hp hb) (v.step hq) ?_
    change horizonTwo f.n ≤ b.i+1+d
    omega

end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §7. Index all late preparations, including the first and the unfinished one -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset Preparation
open scoped Classical

structure Packet (f : Family) (z : RowWidths f.n) (C : ℝ) where
  ι : Type
  p : Preparation f.n f.n f.k ι
  v : p.WithMarks z.hd
  width : p.r.C = C

variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ} {C₀ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}

namespace Packet
variable (u v : Packet f z C)
def linked := Nonempty (JointAcross u.v v.p)
def initialCuts := ((univ \ u.p.r.F₁).card:ℝ)
def markedCuts := ((u.p.r.F₁ \ u.v.K).card:ℝ)
def cuts := u.initialCuts + u.markedCuts
theorem cuts_nn : 0 ≤ u.cuts := by unfold cuts initialCuts markedCuts; positivity
end Packet

section
variable (b : LateNode f z Λ₀ C C' A H ε c₁) {w : Move b.s.data} (y : b.b.Bundle w)
def previous : Packet f z C := ⟨b.κ,b.p,b.V,b.b.law.prev⟩
def proposal : Packet f z C := ⟨b.ι,b.b.nextPrep y.l,y.g.v,y.l.upper⟩
theorem linked : b.previous.linked (b.proposal y) := b.across _ rfl

theorem proposed_size : (y.g.marks.J.card:ℝ) ≤ (b.proposal y).cuts := by
  refine y.g.deleted.trans (add_le_add ?_ le_rfl)
  exact Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff (subset_univ _) Subset.rfl))
end

namespace Prefix

def length : {b : LateNode f z Λ₀ C C' A H ε c₁} → Prefix a C₀ b → ℕ
  | _, .start => 0
  | _, .step t _ _ _ _ => t.length+1

def atPacket : {b : LateNode f z Λ₀ C C' A H ε c₁} → Prefix a C₀ b →
    Packet f z C → ℕ → Packet f z C
  | _, .start, last, i => if i = 0 then a.previous else last
  | _, .step (b:=u) t y _ _ _, last, i =>
    if i ≤ t.length+1 then t.atPacket (u.proposal y) i else last

variable (t : Prefix a C₀ b) (last : Packet f z C)

theorem begin_at : t.atPacket last 0 = a.previous := by
  induction t generalizing last with
  | start => simp [atPacket]
  | @step b t w y q hp hb ih =>
    rw [atPacket,ite_eq_left (Nat.zero_le _)]
    exact ih _

theorem end_at : t.atPacket last (t.length+1) = last := by
  cases t with
  | start => simp [atPacket,length]
  | @step b t w y q hp hb =>
    rw [atPacket,length,ite_eq_right (by omega)]

theorem prev_at : t.atPacket last t.length = b.previous := by
  cases t with
  | start => simp [atPacket,length]
  | @step b t w y q hp hb =>
    rw [atPacket,length,ite_eq_left le_rfl,t.end_at]
    rfl

theorem connected (h : b.previous.linked last) (j : ℕ) (hj : j < t.length+1) :
    (t.atPacket last j).linked (t.atPacket last (j+1)) := by
  induction t generalizing last j with
  | start =>
    rw [length] at hj
    rw [show j = 0 by omega,begin_at,show (0:ℕ)+1 = (start : Prefix a C₀ a).length+1 by rfl,
      end_at]
    exact h
  | @step b t w y q hp hb ih =>
    rw [length] at hj
    by_cases he : j = t.length+1
    · subst j
      rw [atPacket,atPacket,ite_eq_left le_rfl,ite_eq_right (by omega),t.end_at]
      exact h
    rw [atPacket,atPacket,ite_eq_left (by omega),ite_eq_left (by omega)]
    exact ih _ (b.linked y) j (by omega)

theorem fixed_cuts :
    (b.x.fixed.card:ℝ) ≤ a.x.fixed.card +
      ∑ j ∈ range (t.length+1), (t.atPacket last j).cuts := by
  induction t generalizing last with
  | start => exact le_add_of_nonneg_right (sum_nonneg fun j _ => (Packet.cuts_nn _))
  | @step b t w y q hp hb ih =>
    have hf : ((b.child y q hp hb).x.fixed.card:ℝ) ≤ b.x.fixed.card + (b.proposal y).cuts := by
      change ((b.nextFace y q).fixed.card:ℝ) ≤ _
      rw [(b.step_data y q).1]
      refine le_trans ?_ (add_le_add le_rfl (b.proposed_size y))
      rw [←q.active]
      exact_mod_cast card_union_le b.x.fixed q.u.J
    rw [length,sum_range_succ,←add_assoc]
    refine hf.trans (add_le_add ((ih (b.proposal y)).trans (add_le_add le_rfl ?_)) ?_)
    · apply sum_le_sum
      intro j hj
      rw [atPacket,ite_eq_left (mem_range.mp hj).le]
    rw [atPacket,ite_eq_left le_rfl,t.end_at]

theorem total_cuts {w : Move b.s.data} (y : b.b.Bundle w) :
    (b.x.fixed.card:ℝ) + y.g.marks.J.card ≤ a.x.fixed.card +
      ∑ j ∈ range (t.length+2), (t.atPacket (b.proposal y) j).cuts := by
  rw [sum_range_succ,←add_assoc,t.end_at]
  exact add_le_add (t.fixed_cuts _) (b.proposed_size y)

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §7. Equation (40) on an actual prefix with the initial mass removed explicitly -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset OrderData Preparation
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ} {C₀ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}

namespace Packet
variable (u : Packet f z C)

theorem first_low : (∑ j ∈ lowSet u.p.o, u.p.o.w j) ≤ u.p.s.q.firstMass := by
  let p := u.p
  let q := p.s.q
  let W (j : Fin f.k) (t : u.ι) :=
    if q.phaseOne t = false ∧ q.h t = 1 then
      if j ∈ (q.G t).rows then 2*(q.G t).birth.p else 0 else 0
  have hn (j : Fin f.k) (t : u.ι) (ht : t ∈ q.I) : 0 ≤ W j t := by
    have h : 0 < (q.G t).birth.p := by
      rw [q.prices t ht]
      exact q.price_pos _ (by have := q.born t ht; omega)
    unfold W
    split_ifs <;> positivity
  have h (j : Fin f.k) (hj : j ∈ lowSet p.o) : p.o.w j ≤ ∑ t ∈ q.I, W j t := by
    obtain ⟨i,hi,_,hr,ht,hh,_,hw⟩ := low_birth p.r p.phase p.pos p.plateau p.late hj
    refine le_trans ?_ (single_le_sum (hn j) hi)
    unfold W
    rw [ite_eq_left ⟨ht,hh⟩,ite_eq_left hr,q.prices i hi]
    exact hw.le
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro t ht
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hn j t ht)).trans ?_
  change _ ≤ q.firstContribution t
  by_cases hs : q.phaseOne t = false ∧ q.h t = 1
  · simp only [W,ite_eq_left hs,← sum_filter,filter_mem_eq_inter,univ_inter,
      Groups.firstContribution,Groups.size,sum_const,nsmul_eq_mul]
    exact (mul_comm _ _).le
  simp [W,hs,Groups.firstContribution]

def older := listSq u.p.o u.p.r.F₁ u.v.K u.p.old

end Packet

namespace Prefix
variable (t : Prefix a C₀ b) (last : Packet f z C)

def total (F : Packet f z C → ℝ) :=
  ∑ i ∈ range (t.length+2), F (t.atPacket last i)

def optional := optionalBound (range (t.length+2)) (fun i => (t.atPacket last i).p.o)
  (fun i => (t.atPacket last i).p.final) (202*max 1 C) z.D a.p.s.q.firstMass
  (fun i => (t.atPacket last i).v.K)

set_option maxHeartbeats 1600000 in
theorem eq40 (h : b.previous.linked last) (hscale : T f.n^300 ≤ L f.n) :
    t.total last Packet.markedCuts ≤ t.total last (fun u => u.v.mark) +
      4*(L f.n*t.total last Packet.older+t.optional last) := by
  let p := t.atPacket last
  have hc : C ≤ L f.n :=
    ((StageState.width C C').trans b.b.par.hC).trans
      ((le_self_pow₀ b.s.q.tg (by decide : (3:ℕ) ≠ 0)).trans b.s.q.hcube)
  have he : 0 ≤ a.p.s.q.firstMass := sum_nonneg a.p.s.q.contribution_nn
  refine optional_count_marks (m:=t.length+2) (o:=fun i => (p i).p.o)
    (final:=fun i => (p i).p.final) (C:=C) (D:=z.D) (K:=fun i => (p i).v.K)
    (marks:=fun i => (p i).v.mark) (F:=fun i => (p i).p.r.F₁) (old:=fun i => (p i).p.old)
    (fun i _ => Eq.mp (congrArg (p i).p.o.Prepared (p i).width) (p i).p.prepared)
    (fun i _ => (p i).p.s.q.hm') (fun i _ => (p i).v.sub) ?_ he (fun _ => ?_) ?_
  · intro i hi
    obtain ⟨x⟩ := t.connected last h i (by omega)
    exact x.retain
  · unfold p
    rw [t.begin_at]
    exact a.previous.first_low
  intro i _
  simpa only [(p i).width] using (p i).v.single ((p i).width.trans_le hc) hscale

theorem fixed_and_proposed {w : Move b.s.data} (y : b.b.Bundle w)
    (hscale : T f.n^300 ≤ L f.n) :
    let v := b.proposal y
    (b.x.fixed.card:ℝ)+y.g.marks.J.card ≤ (a.x.fixed.card:ℝ)+
      (t.total v Packet.initialCuts + t.total v (fun u => u.v.mark)) +
      4*(L f.n*t.total v Packet.older+t.optional v) := by
  intro v
  have hc : t.total v Packet.cuts = t.total v Packet.initialCuts + t.total v Packet.markedCuts :=
    sum_add_distrib
  have h : (b.x.fixed.card:ℝ)+y.g.marks.J.card ≤
      (a.x.fixed.card:ℝ)+t.total v Packet.cuts := t.total_cuts y
  linarith only [hc,h,t.eq40 v (b.linked y) hscale]

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. The first stage of (39), and the total cost of (40) -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical

namespace OrderData
variable {n m k : ℕ} (o : OrderData n m k)

theorem log_half {d a : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (hle : d ≤ a) :
    d ≤ 2*a*Real.log (1+d/a) := by
  have hp : 0 < 1+d/a := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp)
    (by positivity))
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hle hd]

theorem D0_le : o.D0 ≤ 2*o.J0 + o.Q := by
  let S := (o.B \ o.heavy).filter fun j => o.a ≤ o.f j
  have hb (j) (hj : j ∈ S) := (mem_sdiff.mp (mem_filter.mp hj).1).1
  have hr : S ⊆ o.recent := fun j hj => (mem_filter.mp (hb j hj)).1
  have h (j) (hj : j ∈ S) :
      o.d j ≤ 2*o.a*Real.log (1+o.d j/o.a) + o.q j := by
    rcases le_total (o.d j) o.a with hd|hd
    · exact le_add_of_le_of_nonneg (log_half (o.d_nn j) o.ap hd) (o.q_pos (hr hj)).le
    have hm : j ∈ o.middle := by
      have hh := (mem_sdiff.mp (mem_filter.mp hj).1).2
      exact mem_filter.mpr ⟨hb j hj,o.nonheavy_f (hr hj) hh,hd,o.nonheavy_d (hb j hj) hh⟩
    exact le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (by norm_num) o.ap.le)
      (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (o.d_nn j) o.ap.le)))) (o.d_le_q hm)
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,←mul_sum,J0,←mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) o.ap.le))
    (sum_le_sum_of_subset_of_nonneg hr fun j hj _ => (o.q_pos hj).le)
  exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr
    ⟨hb j hj,(mem_filter.mp hj).2⟩) (fun j _ _ => Real.log_nonneg
      (le_add_of_nonneg_right (div_nonneg (o.d_nn j) o.ap.le)))

theorem columnFirst_le :
    o.columnFirst ≤ 2*(o.p*(o.Q+o.Dlow)) + 3*(o.p*o.J0) := by
  unfold columnFirst
  linarith only [mul_le_mul_of_nonneg_left o.D0_le o.pp.le,mul_nonneg o.pp.le o.Dlow_nn]
end OrderData

theorem price_eta_sq {n : ℕ} {D : ℝ} (hl : 0 < L n) (ht : 0 < T n) :
    price n D^2*(L n*T n) = eta n D^2 := by
  rw [price,eta,H,div_pow,div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hl.le,Real.sq_sqrt ht.le]
  by_cases h : slack n D = 0
  · simp [h]
  field_simp

namespace Correction.Dyadic.LateNode
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
namespace Packet
variable (u : Packet f z C)

def jointRows := u.p.o.p*(u.p.o.Q+u.p.o.Dlow)
def logRows := u.p.o.p*u.p.o.J0
def heavyRows := u.p.o.p*u.p.o.H
def lowRows := u.p.o.p*(u.p.o.a*u.p.o.Alow.card)
def firstDrop := u.p.o.Pstar u.v.K
def secondDrop := u.p.o.Jstar u.p.final u.v.K

theorem second_eq : u.p.o.columnSecond = u.lowRows + T f.n*u.heavyRows := by
  unfold OrderData.columnSecond lowRows heavyRows
  ring
end Packet

namespace Prefix
variable (t : Prefix a C₀ b) (v : Packet f z C)

theorem total_add (F G : Packet f z C → ℝ) :
    t.total v (fun u => F u + G u) = t.total v F + t.total v G :=
  sum_add_distrib

theorem total_mul (F : Packet f z C → ℝ) (r : ℝ) :
    t.total v (fun u => r*F u) = r*t.total v F := (mul_sum _ _ _).symm

theorem total_mono {F G : Packet f z C → ℝ} (h : ∀ u, F u ≤ G u) :
    t.total v F ≤ t.total v G := sum_le_sum fun _ _ => h _

theorem first_le :
    t.total v (fun u => u.p.o.columnFirst) ≤
      2*t.total v Packet.jointRows + 3*t.total v Packet.logRows := by
  rw [←total_mul,←total_mul,←total_add]
  exact t.total_mono v fun u => u.p.o.columnFirst_le

theorem second_eq :
    t.total v (fun u => u.p.o.columnSecond) =
      t.total v Packet.lowRows + T f.n*t.total v Packet.heavyRows := by
  rw [←total_mul,←total_add]
  exact sum_congr rfl fun i _ => (t.atPacket v i).second_eq

/-- All sums include the final proposed preparation, before its signing. -/
structure Charges (R : ℝ) : Prop where
  early : a.p.s.q.firstMass ≤ T f.n*R
  joint : t.total v Packet.jointRows ≤ T f.n*R
  eq79 : t.total v Packet.logRows ≤ T f.n*R
  low : t.total v Packet.lowRows ≤ L f.n*T f.n*R
  heavy : t.total v Packet.heavyRows ≤ L f.n*R
  eq80 : t.total v Packet.firstDrop ≤ L f.n*T f.n*R
  eq81 : t.total v Packet.secondDrop ≤ T f.n*R + t.total v Packet.jointRows

variable {t v} {R : ℝ}

theorem Charges.optional_le (h : t.Charges v R) :
    t.optional v ≤ 2222*max 1 C*R/Paper.price f.n z.D^2 := by
  have hl := a.p.o.lp
  have ht := a.p.o.tp
  have hm : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  have hp := price_pos hl (show 1 < T f.n by linarith only [a.p.o.ht]) z.hd
  have h₁ := t.first_le v
  have h₂ := t.second_eq v
  change 202*max 1 C/eta f.n z.D^2 * (L f.n*(a.p.s.q.firstMass+
    t.total v Packet.secondDrop+t.total v (fun u => u.p.o.columnFirst))+
    t.total v (fun u => u.p.o.columnSecond)+t.total v Packet.firstDrop) ≤ _
  have h₃ : a.p.s.q.firstMass+t.total v Packet.secondDrop+
      t.total v (fun u => u.p.o.columnFirst) ≤ 8*(T f.n*R) := by
    linarith only [h.early,h.eq81,h.joint,h₁,h.eq79]
  have h₄ : t.total v (fun u => u.p.o.columnSecond) ≤ 2*(L f.n*T f.n*R) := by
    linarith only [h₂,h.low,mul_le_mul_of_nonneg_left h.heavy ht.le]
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₃ hl.le) h₄) h.eq80)
    (by positivity)) ?_
  rw [←price_eta_sq hl ht]
  exact le_of_eq (by field_simp; ring)

end Prefix
end Correction.Dyadic.LateNode
end Slicing.Paper
end
end

@[expose] public section

/-! # §15. The plateau estimates in terms of the total mass offered at one step -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {N n k : ℕ}
namespace OrderData
variable (o : OrderData N n k) {c : ℝ}

theorem Q_mass (h : o.Prepared c) (ha : o.a ≤ 1) :
    o.p*o.Q ≤ max 1 c*o.proposedMass := by
  rw [proposedMass,mul_left_comm,Q,mul_sum (s:=o.recent) (a:=max 1 c)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) o.pp.le
  have hf := o.f_pos hj
  have hc : 0 ≤ max 1 c := zero_le_one.trans (le_max_left _ _)
  have hd := (h.row j hj).trans (mul_le_mul_of_nonneg_right (le_max_right 1 c) hf.le)
  refine max_le (mul_le_mul_of_nonneg_right (ha.trans (le_max_left _ _)) hf.le)
    (max_le ?_ ?_)
  · split
    · exact (min_le_left _ _).trans hd
    · positivity
  split
  · exact hd
  positivity

theorem J0_mass (h : o.Prepared c) :
    o.p*o.J0 ≤ max 1 c*o.proposedMass := by
  rw [proposedMass,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ o.pp.le
  have hc := h.pos
  have hb : (o.B.filter fun j => o.a ≤ o.f j) ⊆ o.recent :=
    (filter_subset _ _).trans (filter_subset _ _)
  rw [J0,mul_sum,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hb (fun j hj _ =>
    mul_nonneg (hc.le.trans (le_max_right 1 c)) (o.f_pos hj).le))
  apply sum_le_sum
  intro j hj
  have hs := o.d_nn j
  have ha := o.ap
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+o.d j/o.a)
  rw [add_sub_cancel_left] at hl
  refine (mul_le_mul_of_nonneg_left hl ha.le).trans ?_
  rw [mul_div_cancel₀ _ ha.ne']
  exact (h.row j (hb hj)).trans (mul_le_mul_of_nonneg_right
    (le_max_right 1 c) (o.f_pos (hb hj)).le)

theorem H_mass (h : o.Prepared c) (hc : c ≤ T N)
    (ha : o.a = 1/T N) (hs : T N^5 ≤ L N) :
    T N*(o.p*o.H) ≤ L N*o.proposedMass := by
  have ht := o.tp
  have hl := o.lp
  have hr : o.heavy ⊆ o.recent := fun j hj => (mem_filter.mp (mem_filter.mp hj).1).1
  rw [proposedMass,mul_left_comm,mul_left_comm (L N)]
  apply mul_le_mul_of_nonneg_left _ o.pp.le
  rw [H,mul_sum,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hr (fun _ hj _ =>
    mul_nonneg hl.le (o.f_pos hj).le))
  apply sum_le_sum
  intro j hj
  have hf := o.f_pos (hr hj)
  have hh : 1 ≤ T N^2*o.f j := by
    rcases (mem_filter.mp hj).2 with hh|hh
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ o.tg) hh
    have h₁ : 1 ≤ o.bStar := by unfold bStar; split; exact le_rfl; exact o.tg
    have hd := ((le_mul_of_one_le_left o.ap.le h₁).trans hh).trans
      ((h.row j (hr hj)).trans (mul_le_mul_of_nonneg_right hc hf.le))
    rw [ha,div_le_iff₀ ht] at hd
    linarith only [hd]
  have hq : o.a/o.q j ≤ T N^2 := by
    rw [div_le_iff₀ (o.q_pos (hr hj))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (o.af_le_q _) (sq_nonneg _))
    linarith only [le_mul_of_one_le_right o.ap.le hh]
  refine (mul_le_mul_of_nonneg_left (max_le (one_le_pow₀ o.tg) hq) ht.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hf.le)
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg ht.le 3)]

end OrderData

namespace Correction.Dyadic
open OrderData

theorem low_plateau (o : OrderData N n k) (A K : Finset (Fin n)) {C : ℝ}
    (h : o.Prepared C) :
    listSq o A K (o.recent \ o.C) ≤ C*o.proposedMass := by
  have hs : o.recent \ o.C ⊆ o.recent := sdiff_subset
  rw [proposedMass,mul_left_comm,mul_sum (s:=o.recent) (a:=C),mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ hj _ =>
    mul_nonneg o.pp.le (mul_nonneg h.pos.le (o.f_pos hj).le)))
  exact sum_le_sum fun j hj => (onSq_le o (A \ K) j).trans
    (mul_le_mul_of_nonneg_left (h.row j (hs hj)) o.pp.le)

theorem plateau_cost (o : OrderData N n k) (A K : Finset (Fin n)) {C D : ℝ}
    (hD : 1 < D) (h : o.Prepared C) (hc : C ≤ T N) (hm : o.M ≤ T N)
    (hf : ∀ j ∈ o.recent, o.f j ≤ o.M*L N*T N)
    (ha : o.a = 1/T N) (hp : o.plateau = true) (hs : T N^5 ≤ L N) :
    L N/eta N D^2 * listSq o A K (o.recent \ o.C) + singleBound o D C false K ≤
      100000*(max 1 C)^2*o.proposedMass/(T N*price N D^2) := by
  have ht := o.tp
  have hl := o.lp
  have hc' := h.pos
  have hx := o.proposedMass_nn
  have hn := (le_self_pow₀ o.tg (by decide : (5:ℕ) ≠ 0)).trans hs
  have hd (j : Fin k) (hj : j ∈ o.recent) := o.row_bound h (hc.trans hn) hm hf hj
  have hlambda := price_pos hl (show 1 < T N by linarith only [o.ht]) hD
  have hc₀ : 1 ≤ max 1 C := le_max_left _ _
  have hmax := zero_lt_one.trans_le hc₀
  have hm' := le_mul_of_one_le_left hx hc₀
  have h₁ := o.columnFirst_le
  rw [(o.plateau_low hp).2,add_zero] at h₁
  have h₂ := o.H_mass h hc ha hs
  have h₃ := o.Pstar_diagonal K hd
  have h₄ := o.Jstar_diagonal K hd
  rw [ha,mul_one_div,mul_div_cancel_right₀ _ ht.ne'] at h₄
  have hz : o.columnSecond = T N*(o.p*o.H) := by
    rw [columnSecond,(o.plateau_low hp).1,card_empty,Nat.cast_zero,mul_zero,zero_add]
    ring
  have hv : L N*(o.Jstar false K + o.columnFirst) + o.columnSecond + o.Pstar K ≤
      234*L N*(max 1 C*o.proposedMass) := by
    rw [hz]
    have hu : o.Jstar false K + o.columnFirst ≤ 157*(max 1 C*o.proposedMass) := by
      linarith only [h₁,h₄,hm',o.Q_mass h (ha.trans_le (div_le_self zero_le_one o.tg)),o.J0_mass h]
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hu hl.le,
      mul_le_mul_of_nonneg_right hn hx,mul_le_mul_of_nonneg_left hm' hl.le]
  have h₅ := (low_plateau o A K h).trans (mul_le_mul_of_nonneg_right
    ((le_max_right 1 C).trans (le_self_pow₀ hc₀ (by decide : (2:ℕ) ≠ 0))) hx)
  rw [singleBound]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₅ (by positivity))
    (mul_le_mul_of_nonneg_left hv (by positivity))).trans ?_
  rw [←price_eta_sq hl ht]
  field_simp
  linarith only [hx]

end Correction.Dyadic
end Slicing.Paper
end
end

@[expose] public section

/-! # §15. Separating the old, retained level one and newly assigned rows -/
noncomputable section
namespace Slicing.Paper
open Finset RealMove Slicing.Manuscript.Assign
open scoped Classical
variable {N n k : ℕ} {ι : Type*}
namespace Proposal
variable {q : Groups N k ι} {x : RowData n k} (r : Proposal q x)

theorem charge_split (h : r.phaseOne = false) :
    r.charged ≤ r.Mone + 48*r.bandK*T N*(q.p*q.B) := by
  rw [r.charged_two h,Mone]
  have hp := q.pp
  have hb := q.bn
  have hk := r.bandK_pos
  have hh : q.levelScale ≤ T N := by
    unfold Groups.levelScale
    split
    · exact (Real.log_le_sub_one_of_pos q.tp).trans (sub_le_self _ zero_le_one)
    · exact le_rfl
  have he : (((dyadicLevels q.mStar).erase 1).card:ℝ) ≤ 24*T N := by
    refine le_trans ?_ (q.level_count.trans (mul_le_mul_of_nonneg_left hh (by norm_num)))
    exact Nat.cast_le.mpr (card_le_card ((erase_subset _ _).trans subset_union_right))
  have hx (t) (ht : t ∈ (dyadicLevels q.mStar).erase 1) :
      2*q.p*t*((r.newRows t).card:ℝ) ≤ 2*r.bandK*(q.p*q.B) := by
    have ht' := zero_lt_one.trans_le (dyadic_bounds q.star_ge (mem_erase.mp ht).2).1
    refine (mul_le_mul_of_nonneg_left (r.charge_higher t ht) (by positivity)).trans_eq ?_
    field_simp
  refine add_le_add le_rfl ((sum_le_sum hx).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2*r.bandK*(q.p*q.B))).trans_eq
    (by ring)

theorem old_keep : (univ \ r.X) \ r.recentRows ⊆ r.keep := by
  intro j hj
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hj
  refine mem_sdiff.mpr ⟨hx,fun hu => ?_⟩
  rw [← r.new_cover] at hu
  obtain ⟨t,ht,hj⟩ := mem_biUnion.mp hu
  have hl : Sum.inr t ∈ r.labels := r.right_label.mpr ⟨ht,j,hj⟩
  refine hn (mem_filter.mpr ⟨hx,?_⟩)
  rw [r.label_eq hl hj]
  have h : (2:ℕ) ≤ oldAge N := by exact_mod_cast q.old_lower
  change ¬oldAge N ≤ 0
  omega

theorem proposed_mass_bound (hph : r.phaseOne = false) (hl : q.lateStart ≤ q.now+1)
    {a : ℝ} (ha : 0 < a) (pl : Bool) :
    (r.order hph a ha pl).proposedMass ≤ q.firstMass + r.charged := by
  let Q := r.proposed hph
  let o := r.order hph a ha pl
  let W : ι ⊕ ℝ → ℝ := Sum.elim q.firstContribution
    (fun t => (r.birth t).weight N*((r.newRows t).card:ℝ))
  let I := q.I.disjSum (dyadicLevels q.mStar)
  have hm (j) (hj : j ∈ o.recent) : r.labelOf j ∈ Q.recentLabels :=
    mem_filter.mpr ⟨(r.label_recent hj).1,(mem_filter.mp hj).2⟩
  have hu : Q.recentLabels ⊆ I := by
    rintro (i|t) hi
    · exact inl_mem_disjSum.mpr (r.left_label.mp (mem_filter.mp hi).1).1
    exact inr_mem_disjSum.mpr (r.right_label.mp (mem_filter.mp hi).1).1
  have he : q.firstMass+r.charged = ∑ i ∈ I, W i := by rw [sum_disjSum]; rfl
  have hw (i) (hi : i ∈ I) : 0 ≤ W i := by
    cases i with
    | inl i => exact q.contribution_nn i (inl_mem_disjSum.mp hi)
    | inr t =>
      have ht := zero_lt_one.trans_le (dyadic_bounds q.star_ge (inr_mem_disjSum.mp hi)).1
      have hp := q.pp
      change 0 ≤ (r.birth t).weight N*((r.newRows t).card:ℝ)
      simp only [birth,Birth.weight,Birth.factor,hph,Bool.false_eq_true,ite_false]
      positivity
  have hs (i) (hi : i ∈ Q.recentLabels) :
      Q.w i*Q.size i ≤ W i := by
    have hr := (mem_filter.mp hi).1
    have hp := Q.recent_phase hl i hi
    cases i with
    | inr t =>
      change r.proposedWeight (.inr t)*_ ≤ _
      rw [r.proposed_right]
      exact le_rfl
    | inl i =>
      have hf : Q.h (.inl i) = 1 := by
        refine le_antisymm (le_of_not_gt fun hh => ?_) (Q.level_bounds _ hr).1
        have hu := Q.born _ hr
        have hn : (Q.G (.inl i)).age = 0 := r.proposed_rule hph _ hr hp hh
        change (q.G i).age+1 = 0 at hn
        omega
      have hf' : q.h i = 1 := hf
      have hp' : q.phaseOne i = false := hp
      rw [Q.recent_birth_weight hl _ hi,hf,mul_one]
      change 2*(q.G i).birth.p*Q.size (.inl i) ≤ q.firstContribution i
      rw [Groups.firstContribution,ite_eq_left ⟨hp',hf'⟩]
      have hi' := (r.left_label.mp hr).1
      have hpos : 0 < (q.G i).birth.p := by
        rw [q.prices i hi']
        exact q.price_pos _ (by have := q.born i hi';omega)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
        (show (Q.G (.inl i)).rows ⊆ (q.G i).rows from inter_subset_left))) (by positivity)
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun i hi _ => hw i hi))
  refine le_trans ?_ (sum_le_sum hs)
  change o.p*(∑ j ∈ o.recent, o.f j) ≤ _
  rw [mul_sum,←sum_fiberwise_of_maps_to hm]
  apply sum_le_sum
  intro i hi
  let S := o.recent.filter fun j => r.labelOf j = i
  have hx : S ⊆ (Q.G i).rows := by
    intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    rw [←h]
    exact (r.label_recent hj).2
  have hy (j) (hj : j ∈ S) : o.p*o.f j = Q.w i := by
    rw [OrderData.f,mul_div_cancel₀ _ o.pp.ne',←(mem_filter.mp hj).2]
    rfl
  rw [sum_congr rfl hy,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hx))
    (Q.weight_pos _ (mem_filter.mp hi).1).le

end Proposal
namespace Correction.Dyadic.Preparation
variable (p : Preparation N n k ι)

theorem older_mass (K : Finset (Fin n)) :
    listSq p.o p.r.F₁ K p.old ≤ p.s.q.ordinaryMass p.s.rows := by
  refine le_trans ?_ p.r.keep_mass
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg p.r.old_keep
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  apply sum_le_sum
  intro j _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show p.r.F₁ \ K ⊆ p.r.F₁ from sdiff_subset) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun i hi => ?_
  change (p.r.preparedRow j i)^2 ≤ _
  rw [Proposal.preparedRow,ite_eq_left (mem_sdiff.mp hi).1]

end Correction.Dyadic.Preparation
end Slicing.Paper
end
end
