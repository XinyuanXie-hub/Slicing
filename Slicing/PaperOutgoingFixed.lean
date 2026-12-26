module

public import Slicing.PaperClosingOldLinear

@[expose] public section

/-! # §§7–11. Applying the late step on the simultaneous deletion set -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix LateSign LiftEnergy Reserved
open Slicing.Body (signingConstant)
open scoped Classical

variable {N n k t i : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S X₀ : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows}
  {old : Finset (Fin k)} {C μ A ε H : ℝ} {P : Height.Params s.data}
  {q₀ : Groups N k κ} {x₀ : RowData n k}
  {Λ₀ A₁ R K₀ C₀ : ℝ}

private theorem has_free {F J : Finset (Fin n)} (hs : J.card < F.card) :
    ∃ i ∈ F, i ∉ J := by
  by_contra! hn
  exact hs.not_ge (card_le_card hn)

theorem joint_planned (p : LatePlan w r z) (y : p.Prepared) (hy : y.J ⊆ p.face) (hsize : y.J.card < p.face.card)
    {q : Sys d z K y.J w r C μ} {u : Reserved.Data (LateSign.system q) r}
    (c : u.Choice) (g : Stored h v (p.reservation y hy) old u)
    (hh : u.H = (p.reservation y hy).H) (hl : u.d = (p.reservation y hy).level) : Planned p c.signing := by
  have hl' : 0 < L N := zero_lt_one.trans_le s.q.hl
  have hs : c.signing.stopped = p.stopped y := hh
  have he : c.signing.reserve = fun j => p.level y j/L N^40 :=
    congrArg (fun f : Fin k → ℝ => fun j => f j/L N^40) hl
  refine ⟨g.incoming,y.prescribed,hy,y.count,(has_free hsize),
    ?_,?_,?_⟩
  · rw [hs,he]
    intro j hj
    rw [div_mul_cancel₀ _ (by positivity)]
    exact p.small y j hj
  · rw [hs,he]
    exact p.stopped_cap y
  · rw [Signing.unprotected,hs]
    exact p.moving_cap y

set_option maxHeartbeats 1600000 in
theorem Bounds.joint_step (p : LatePlan w r z) (y : p.Prepared) (hy : y.J ⊆ p.face) (hb : Bounds h v (p.reservation y hy) P X₀ old C A ε H)
    (b : PaymentReady o (p.reservation y hy) X₀ A) (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (pl : Bool)
    (ho : o = prev.order hph s.d.a P.ha pl) (hd : q₀.RecentDoubling)
    (haT : o.a ≤ 1/T N) (heC : prev.C ≤ C) (hC : C*T N ≤ L N)
    (hp : o.p = s.d.p) (hpl : pl = true → s.d.a = 1/T N)
    (hr : s.q.Rows s.rows s.c₁ C μ) (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*((4:ℝ)+16)) ≤ L N)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card)
    (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace z.hd F₁).face e).tests (eta N z.D/L N^2) i +
      (d.more z.hd F₁ final old).score e i ≤ 1)
    (hface : p.face ⊆ K) (hsize : y.J.card < p.face.card)
    (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hfix : w.J₀ ⊆ p.prescribed)
    (h22 : w.Eq22)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    (hB : s.HasBudget) (hC₀ : 0 ≤ C₀)
    (hlog : ∀ (U : Semis d z K w r), Controls d z K w r U →
      ∀ (q : Sys d z K y.J w r C μ) (u : Reserved.Data (LateSign.system q) r)
      (c : u.Choice), Stored h v (p.reservation y hy) old u → Signed P A ε H c → SignedRaw U c →
      Planned p c.signing → ∀ (i₀ : Fin n) (h₀ : i₀ ∉ y.J) (hs : ∀ j, s.d.v j i₀ ≠ 0),
      Reduced c phase (hfix.trans y.prescribed) i₀ h₀ hs A A₁ R C₀) :
    ∃ U : Semis d z K w r, Controls d z K w r U ∧
    ∃ q : Sys d z K y.J w r C μ, ∃ u : Reserved.Data (LateSign.system q) r,
      ∃ c : u.Choice, Stored h v (p.reservation y hy) old u ∧ Signed P A ε H c ∧ SignedRaw U c ∧
      Planned p c.signing ∧ Advanced c phase C₀ := by
  obtain ⟨U,hctrl⟩ := controls_exist d z K w r
  obtain ⟨i₀,hi₀,h₀⟩ := (has_free hsize)
  have hs := fun j => p.dense j i₀ hi₀
  have hi : y.J ⊆ K := hy.trans hface
  obtain ⟨q,u,c,g,hc,hU,hh,hl⟩ := hb.sign_exact U prev hph hl₀ pl ho hd haT heC hC hp hpl hr hΛ
    hlarge F₁ e he hall hi
  have hP := joint_planned p y hy hsize c g hh hl
  refine ⟨U,hctrl,q,u,c,g,hc,hU,hP,hc.advance hb.conditions.eps hb.conditions.unit phase
    (hfix.trans y.prescribed) i₀ h₀ hs
    h22 hnum hB hC₀ ?_⟩
  have hu (Y : Fin n → ℝ) : LiftEnergy.rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2) := by
    have haL : 1/L N ≤ s.d.a := h.min.trans_eq h.price
    rw [ho]
    refine (prev.order_out hph hl₀ _ P.ha pl haL hpl Y).trans ?_
    let m := prev.order hph s.d.a P.ha pl
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left heC (by norm_num)) m.ap.le) m.pp.le)
      (pow_nonneg m.tp.le _)) (sum_nonneg fun _ _ => sq_nonneg _)
  have hplateau : o.plateau = true → o.a = 1/T N := by
    rw [ho]
    exact hpl
  exact b.reduce hb g hc hp hu hplateau phase (hfix.trans y.prescribed) i₀ h₀ hs
    (hlog U hctrl q u c g hc hU hP i₀ h₀ hs)

end Slicing.Paper.Correction.Dyadic.Tests

namespace Slicing.Paper.Correction.Dyadic.Preparation.JointAcross
open Finset Tests LateSign LiftEnergy Reserved
open scoped Classical
variable {N n k i : ℕ} {ι κ : Type*} {p : Preparation N n k ι} {p' : Preparation N n k κ}
  {z : RowWidths N} {V : p.WithMarks z.hd} (x : JointAcross V p')
  {w : Move p'.s.data} {plan : LatePlan w p'.r z}
  {P : Height.Params p'.s.data} {S : Finset (Fin k)}
  {h : V.d.Tests z.hd V.K p.final w S} {v : h.test.pair.Split w.V}
  {C μ A ε H Λ₀ A₁ R K₀ C₀ : ℝ}

include x
set_option maxHeartbeats 2300000 in
theorem late_step (g : p'.JointPlan plan) (t : Stage h v g.input P Λ₀ i C μ A ε H)
    (hCd : p'.s.q.Cd = p.s.q.Cd) (hd : p.s.q.RecentDoubling) (he : p.r.C ≤ C)
    (hface : plan.face ⊆ V.K) (hsize : g.marks.J.card < plan.face.card)
    (hfix : w.J₀ ⊆ g.marks.J)
    (hnum : Signing.Coefficients p'.s z ε H (65*A) A₁
      (energyCoeff C p'.s.c₁ p'.r.c₁) R K₀ C₀)
    (hC₀ : 0 ≤ C₀)
    (hlog : ∀ (U : Semis V.d z V.K w p'.r), Controls V.d z V.K w p'.r U →
      ∀ (q : Sys V.d z V.K g.marks.J w p'.r C μ)
        (u : Reserved.Data (LateSign.system q) p'.r) (c : u.Choice),
      Stored h v g.input p.old u → Signed P A ε H c → SignedRaw U c →
      Planned (p'.combined plan g.v) c.signing →
      ∀ (i₀ : Fin n) (h₀ : i₀ ∉ g.marks.J) (hs : ∀ j, p'.s.d.v j i₀ ≠ 0),
        Reduced c t.schedule hfix i₀ h₀ hs A A₁ R C₀) :
    ∃ U : Semis V.d z V.K w p'.r, Controls V.d z V.K w p'.r U ∧
    ∃ q : Sys V.d z V.K g.marks.J w p'.r C μ,
    ∃ u : Reserved.Data (LateSign.system q) p'.r, ∃ c : u.Choice,
      Stored h v g.input p.old u ∧ Signed P A ε H c ∧ SignedRaw U c ∧
      Planned (p'.combined plan g.v) c.signing ∧ Advanced c t.schedule C₀ := by
  have ho := order_eq (p:=p) (p':=p') h.price P
  have hrows := x.faceRows hCd t.marked
  have b := t.payment p.phase p.plateau ho x.next x.birth
  have hΛ := scheduled_lambda t.schedule t.start t.horizon t.drad
  have hp : p.o.p = p'.s.d.p := x.price.symm.trans p'.s.hp.symm
  have hpl : p.plateau = true → p'.s.d.a = 1/T N := fun hl =>
    t.amount (t.plateau.symm.trans hl)
  have hC : C*T N ≤ L N :=
    (mul_le_mul_of_nonneg_right t.hC p.s.q.tp.le).trans
      (by rw [←sq]; exact (pow_le_pow_right₀ p.s.q.tg (by decide : 2 ≤ 3)).trans p.s.q.hcube)
  exact (t.bounds hrows).joint_step (p'.combined plan g.v) g.marks g.subset b p.r p.phase p.late p.plateau ho hd p.upper he hC
    hp hpl t.rows hΛ (form_size p.s.q.ht p.s.q.hl t.sign).2 p.r.F₁ V.e V.face V.tests
    hface hsize t.schedule (by rw [g.active] at hfix; exact hfix) t.h22 hnum t.budget hC₀ hlog

end Slicing.Paper.Correction.Dyadic.Preparation.JointAcross
end
end

@[expose] public section

/-! # §§7–9. All four column bounds at an arbitrary late output -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset OrderData Reserved Signing RealMove Slicing.Manuscript
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {p : Preparation N n k ι}
  {z : RowWidths N} {v : p.WithMarks z.hd} {w : Move p.s.data}
  {u : Signing p.s w p.r} {a : Advance p.r}

namespace Preparation.Cut

theorem caps (c : Cut v u) (hp : a.p = 2*p.s.q.p)
    (hr : ∀ j ∈ u.stopped, u.ρ j/Real.sqrt a.p ≤ u.reserve j)
    (hprot : u.restricted.columns u.protectedRows z.W₀)
    (hraw : u.restricted.rawColumns u.unprotected (2*p.s.q.p) (z.Wu .lateTwo)) :
    (u.exceptionalRows a c.alive.1 hr).Caps z .lateTwo 2 := by
  refine ⟨hprot,?_,?_,fun _ => ?_⟩
  · change u.restricted.rawColumns u.unprotected (u.groups a).p _
    rw [u.groups_price,hp]
    exact hraw
  · change u.restricted.columns (u.groups a).ordinary _
    rw [u.groups_ordinary]
    exact c.ordinary_cap
  exact c.old_cap (by rw [←u.groups_ordinary a]; exact (u.groups a).oldRows_subset)
    (subset_old a)

end Preparation.Cut

namespace Tests.Planned
variable {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {b : LatePlan w r z} {u : Signing s w r}
  (f : Planned b u)

include f
theorem protect (hδ : 1 ≤ b.δ*L N) :
    ∀ j ∈ u.stopped, u.ρ j/Real.sqrt (2*s.q.p) ≤ u.reserve j := by
  intro j hj
  have hp := s.d.p_pos
  have hr := u.reserve_pos j hj
  have hd := b.hδ
  have hl := zero_lt_one.trans_le s.q.hl
  have hle : 1 ≤ b.δ^2 * L N^34 := by
    have hh := one_le_pow₀ hδ (n:=2)
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.q.hl (by decide)) (sq_nonneg _))
  have hh := (f.ratio j hj).trans (div_le_self hp.le hle)
  simp_rw [div_pow] at hh
  rw [←sum_div,div_le_iff₀ (sq_pos_of_pos hr),s.hp] at hh
  have hpp := s.q.pp
  have hs : s.q.p * u.reserve j^2 ≤ (u.reserve j * Real.sqrt (2*s.q.p))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [mul_nonneg hpp.le (sq_nonneg (u.reserve j))]
  exact (div_le_iff₀ (by positivity)).mpr
    (Real.sqrt_le_iff.mpr ⟨by positivity,hh.trans hs⟩)

theorem protectedColumns (hs : u.Surviving) : u.restricted.columns u.protectedRows z.W₀ := by
  intro i
  by_cases hi : i ∈ u.J
  · have he (j) : u.restricted.v j i = 0 := ite_eq_left hi
    simp [RowData.c,he,sq_nonneg]
  refine le_trans ?_ (f.protected_cap _ hi)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show u.protectedRows ⊆ u.stopped from sdiff_subset) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun j hj => ?_
  change (onFace (s.d.v j) u.J i / (u.nextTarget j / u.ρ j))^2 ≤ _
  rw [onFace,ite_eq_right hi,← show u.ρ j = massFree (s.d.v j) u.J from rfl,
    div_div_div_cancel_right₀ (hs.1 j).ne',Signing.nextTarget,ite_eq_left hj]

theorem rawColumns (hw : b.Wu = z.Wu .lateTwo) :
    u.restricted.rawColumns u.unprotected (2*s.q.p) (z.Wu .lateTwo) := by
  rw [← hw,← s.hp,u.restricted.rawColumns_iff _ (mul_nonneg (by norm_num) s.d.p_pos.le)]
  intro i
  by_cases hi : i ∈ u.J
  · have he (j) : u.restricted.v j i = 0 := ite_eq_left hi
    simp [he,sq_nonneg]
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (f.moving_cap i hi)
  intro j _
  change _*(onFace (s.d.v j) u.J i)^2 ≤ _
  rw [onFace,ite_eq_right hi,div_pow,massFree,Real.sq_sqrt
    (sum_nonneg fun _ _ => sq_nonneg _),mul_div_assoc]

end Tests.Planned

namespace Preparation.JointPlan
variable {b : LatePlan w p.r z} (g : p.JointPlan b)
  (f : Tests.Planned (p.combined b g.v) u) (he : u.J = g.marks.J)

include f he in
theorem output (hδ : 1 ≤ b.δ*L N) (hw : b.Wu = z.Wu .lateTwo) (hp : a.p = 2*p.s.q.p) :
    Cut g.v u ∧ ∃ e : (u.groups a).Exceptions u.restricted,
      e.Caps z .lateTwo 2 ∧ e.prot = u.protectedRows ∧ e.deferred = u.deferred ∧
      e.unprotected = u.unprotected := by
  have c := cut g.v (he.trans g.active) f.free b.dense b.padded
  have hr : ∀ j ∈ u.stopped, u.ρ j/Real.sqrt a.p ≤ u.reserve j := by
    rw [hp]
    exact f.protect hδ
  exact ⟨c,_,c.caps hp hr (f.protectedColumns c.alive) (f.rawColumns hw),rfl,rfl,rfl⟩

end Preparation.JointPlan
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§9–11. The scalar comparison on the simultaneous preparation -/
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

include x
set_option maxHeartbeats 2300000 in
theorem scalar_step (g : p'.JointPlan plan) (t : Stage h v g.input P Λ₀ i C μ A ε H)
    (hCd : p'.s.q.Cd = p.s.q.Cd) (hd : p.s.q.RecentDoubling) (he : p.r.C ≤ C)
    (hface : plan.face ⊆ V.K) (hsize : g.marks.J.card < plan.face.card)
    (hfix : w.J₀ ⊆ g.marks.J)
    (hnum : Signing.Coefficients p'.s z ε H (65*A) A₁
      (energyCoeff C p'.s.c₁ p'.r.c₁) R K₀ C₀)
    (hC₀ : 0 ≤ C₀)
    (hlog : ∀ (q : Sys V.d z V.K g.marks.J w p'.r C μ)
        (u : Reserved.Data (LateSign.system q) p'.r) (c : u.Choice),
      Stored h v g.input p.old u → Signed P A ε H c →
      Planned (p'.combined plan g.v) c.signing →
      ∀ (i₀ : Fin n) (h₀ : i₀ ∉ g.marks.J) (hs : ∀ j, p'.s.d.v j i₀ ≠ 0),
        ScalarBudget c g.input.K t.schedule hfix i₀ h₀ hs A A₁ R C₀) :
    ∃ U : Semis V.d z V.K w p'.r, Controls V.d z V.K w p'.r U ∧
    ∃ q : Sys V.d z V.K g.marks.J w p'.r C μ,
    ∃ u : Reserved.Data (LateSign.system q) p'.r, ∃ c : u.Choice,
      Stored h v g.input p.old u ∧ Signed P A ε H c ∧ SignedRaw U c ∧
      Planned (p'.combined plan g.v) c.signing ∧ Advanced c t.schedule C₀ := by
  have ho := order_eq (p:=p) (p':=p') h.price P
  have hrows := x.faceRows hCd t.marked
  have b := t.payment p.phase p.plateau ho x.next x.birth
  have hp : p.o.p = p'.s.d.p := x.price.symm.trans p'.s.hp.symm
  apply x.late_step g t hCd hd he hface hsize hfix hnum hC₀
  intro U hU q input c hs hc hsu hP i₀ h₀ hv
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
  exact hsu.scalar_budget hU hs hc (t.bounds hrows) b hp hu t.schedule hfix i₀ h₀ hv
    (hlog q input c hs hc hP i₀ h₀ hv)

end Slicing.Paper.Correction.Dyadic.Preparation.JointAcross
end
end

@[expose] public section

/-! # §9. The concrete phase-two successor, with the same signing in (16) and (63) -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation
open Finset Reserved Tests Signing
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {p : Preparation N n k ι}
  {z : RowWidths N} {w : Move p.s.data} {plan : LatePlan w p.r z}
  {P : Height.Params p.s.data} {Λ₀ C₀ C d G : ℝ} {g : p.JointPlan plan}
  {o : OrderData N n k} {phase : PhaseTwoAt P Λ₀ i}

structure LateResult (g : p.JointPlan plan) (phase : PhaseTwoAt P Λ₀ i)
    (o : OrderData N n k) (C₀ : ℝ) where
  u : Signing p.s w p.r
  planned : Planned (p.combined plan g.v) u
  active : u.J = g.marks.J
  fixed : w.J₀ ⊆ u.J
  prior : p.s.q.throughPlateau = false → p.plateau = false
  old : u.OldError
  recent : u.RecentError
  Yb : Fin n → ℝ
  f : Corrections p.s w (u.withLinear63 o ∅ Yb (u.nextData phase.rates))
  eq16 : f.Eq16 o z.D C₀ (1/200)
  budget : (u.withLinear63 o ∅ Yb (u.nextData phase.rates)).betaPlus ≤ f.nextB o z.D C₀
  card : ((u.nextData phase.rates).E.card:ℝ) ≤ f.nextB o z.D C₀
  product : p.s.d.p*p.s.q.B ≤ (u.nextData phase.rates).p * f.nextB o z.D C₀

namespace LateResult
variable (q : LateResult g phase o C₀)

theorem cut : Cut g.v q.u :=
  Preparation.cut g.v (q.active.trans g.active) q.planned.free plan.dense plan.padded

def advance : Advance p.r where
  p := 2*p.s.q.p
  B := q.f.nextB o z.D C₀
  plateau := p.plateau
  hp := le_rfl
  hb := (Nat.cast_nonneg _).trans q.card
  product := by
    have h := q.product
    rw [q.u.next_price,p.s.hp] at h
    exact h
  prior := fun h => ⟨q.prior h,p.phase⟩
  wait := by simp [p.phase]

def point (l : Fin n) := if l ∈ q.u.J then q.u.ε l else w.z l
def face := plan.face \ q.u.J

def nextInput : MaxInput N n k (ι ⊕ ℝ) where
  d := q.u.withLinear63 o ∅ q.Yb (q.u.nextData phase.rates)
  q := (q.u.groups q.advance).live
  x := q.point
  target := q.u.restricted.target
  τ := p.s.τ
  c₁ := p.s.c₁
  cp := p.s.cp
  hL := p.s.hL
  hT := p.s.hT
  hp := (q.u.next_price phase.rates).trans (q.u.groups_price q.advance).symm
  hE := ((q.u.groups q.advance).live_exc.trans (q.u.groups_exceptional q.advance)).symm
  ht := p.s.ht
  hCh := p.s.hCh

theorem price : q.nextInput.q.p = 2*p.s.q.p := q.u.groups_price q.advance
theorem next_budget : q.nextInput.q.B = q.f.nextB o z.D C₀ := q.u.groups_budget q.advance
theorem next_beta : q.nextInput.data.d.betaPlus ≤ q.nextInput.q.B := by
  rw [q.next_budget]
  exact q.budget

theorem next_product : p.s.q.p*p.s.q.B ≤ q.nextInput.q.p*q.nextInput.q.B := by
  rw [q.price,q.next_budget]
  exact q.advance.product

theorem next_positive (hB : 1 ≤ p.s.q.B) : 0 < q.nextInput.q.B :=
  pos_of_mul_pos_right ((mul_pos p.s.q.pp (zero_lt_one.trans_le hB)).trans_le q.next_product)
    q.nextInput.q.pp.le

theorem rows (l : LateMarks.Levels w P C d G p.r)
    (hc : 42949672960 ≤ C) (hl : p.s.q.lateStart ≤ p.s.q.now)
    (hprev : p.s.q.Lifetime p.s.rows)
    (ht : (p.s.q.lateStart:ℝ) ≤ T N^2) (hc₁ : p.s.c₁ ≤ 3/4*Real.exp (-10)) :
    q.nextInput.q.Lifetime q.nextInput.rows ∧
      q.nextInput.q.Rows q.nextInput.rows p.s.c₁ C 1 := by
  have hb : p.s.q.B ≤ 2*q.advance.B := by
    apply le_of_mul_le_mul_left _ p.s.q.pp
    exact q.advance.product.trans_eq (by
      change 2*p.s.q.p*_ = _
      ring)
  obtain ⟨h₁,h₂⟩ := q.u.late_rows q.advance q.cut.alive l hc hb hl hprev
    q.old q.recent ht hc₁
  exact ⟨h₁.live,h₂.live⟩

variable (hδ : 1 ≤ plan.δ*L N)

def exceptions (hδ : 1 ≤ plan.δ*L N) : q.nextInput.q.Exceptions q.nextInput.rows :=
  (q.u.exceptionalRows q.advance q.cut.alive.1 (q.planned.protect hδ)).live

theorem matchesNext : (q.exceptions hδ).Matches q.nextInput.d :=
  ⟨rfl,rfl,q.nextInput.hp,q.nextInput.hL,q.nextInput.hT,q.nextInput.hE,rfl⟩

theorem caps (hw : plan.Wu = z.Wu .lateTwo) : (q.exceptions hδ).Caps z .lateTwo 2 :=
  (Cut.caps (a:=q.advance) q.cut rfl (q.planned.protect hδ)
    (q.planned.protectedColumns q.cut.alive) (q.planned.rawColumns hw)).live

theorem high : q.nextInput.q.HighRule := q.u.live_high q.advance p.phase
theorem double : q.nextInput.q.p = 2*q.nextInput.q.pAt (q.nextInput.q.now-1) :=
  q.u.live_price q.advance rfl
theorem recentDouble (h : p.s.q.RecentDoubling) : q.nextInput.q.RecentDoubling :=
  q.u.live_recent q.advance rfl h

end LateResult
end Slicing.Paper.Correction.Dyadic.Preparation
end
end

@[expose] public section

/-! # §7. Simultaneous tests at the transition from early to late -/
noncomputable section
namespace Slicing.Paper.EarlyStep
open Finset Reserved Correction.Dyadic Preparation
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C R : ℝ}
  (a : EarlyStep P b ε G) (w : Move s.data)
  (h₀ : a.one = false) (hl : s.q.now+1 = s.q.lateStart)

def first : Preparation N n k ι where
  s := s
  r := a.proposal w
  phase := (a.levels w).phase.trans h₀
  late := hl.ge
  a := 1/T N
  pos := one_div_pos.mpr s.q.tp
  lower := one_div_le_one_div_of_le s.q.tp ((le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube)
  upper := le_rfl
  plateau := true
  final := false
  later := by simp

def firstPlan (K : Finset (Fin n)) : EarlyPlan w (a.proposal w) b :=
  {a.plan w with prescribed := a.face \ K, sub := sdiff_subset}

structure FirstJoint (h₀ : a.one = false) (hl : s.q.now+1 = s.q.lateStart) where
  v : (a.first w h₀ hl).WithMarks b.hd
  y : (a.firstPlan w v.K).Prepared
  active : y.J = a.face \ v.K
  count : v.mark = ((a.proposal w).X.card:ℝ) * a.perMark

theorem first_joint : Nonempty (a.FirstJoint w h₀ hl) := by
  let p := a.first w h₀ hl
  have ht := s.q.tp
  have hl' := zero_lt_one.trans_le s.q.hl
  have hp := s.d.p_pos
  have hw := b.hw
  have he := b.he
  have hd := a.tune.hδ
  have hh : Manuscript.Marks.Parameters a.tune.l₀ (2*s.d.p) (b.Wu a.outgoing) b.W₀
      (a.tune.δ*RowWidths.σ N s.d.p) :=
    ⟨a.tune.hl,by positivity,a.width_pos,by unfold RowWidths.W₀ RowWidths.δ₀; positivity,
      by unfold RowWidths.σ; positivity⟩
  obtain ⟨v,y,hy,hm⟩ := p.with_marks b.hd (fun j => s.d.v (index (a.proposal w).X j)) hh
    (EarlyPlan.extra N) (fun j => a.padded _)
  exact ⟨⟨v,y,hy,hm⟩⟩

namespace FirstJoint
variable {a w h₀ hl} (g : a.FirstJoint w h₀ hl)

theorem subset : g.y.J ⊆ a.face := g.active ▸ sdiff_subset

theorem frame : a.face \ (a.proposal w).F₁ ⊆ g.y.J := by
  rw [g.active]
  exact fun i hi => mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun h => (mem_sdiff.mp hi).2 (g.v.sub h)⟩

theorem fixed : w.J₀ ⊆ g.y.J := by
  intro i hi
  exact g.frame (mem_sdiff.mpr ⟨(a.plan w).sub (a.fixed w hi),
    fun hh => (mem_sdiff.mp ((a.levels w).sub hh)).2 hi⟩)

def input := (a.firstPlan w g.v.K).reservation g.y g.subset

theorem parameters : g.input.EarlyParameters P ε G := by
  have h := a.parameters w
  have u := h.ready
  have v := h.marked
  have r := h.inputs
  exact ⟨⟨u.before,u.plateau,u.cap,u.unit,u.nle,u.kle,u.price,u.large,u.bound,
    u.ce,u.cu,u.cw,u.rate⟩,⟨v.marks,v.eps,v.c₁,v.ce⟩,
    ⟨r.bound,r.large,r.eq31,r.eq32,r.eq33,r.unit⟩,h.cp,h.initial,h.budget,h.phase,
    h.lambda,h.cf,h.ch,h.miss,h.small,h.alpha,h.cw⟩

theorem deleted : (g.y.J.card:ℝ) ≤ 5184*s.d.p*w.E/(P.drad*s.d.Λ)^2 +
    EarlyInput.cut P a.one a.last + (((a.proposal w).F₁ \ g.v.K).card:ℝ) := by
  rw [g.active]
  have hs : a.face \ g.v.K ⊆ (a.face \ (a.proposal w).F₁) ∪ ((a.proposal w).F₁ \ g.v.K) := by
    intro i hi
    by_cases hf : i ∈ (a.proposal w).F₁
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hf,(mem_sdiff.mp hi).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,hf⟩)
  refine le_trans ?_ (add_le_add (a.prescribed w) le_rfl)
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

theorem bound (o : OrderData N n k) : g.v.mark ≤ a.markedBound w.E w.V*a.perMark := by
  rw [g.count]
  exact mul_le_mul_of_nonneg_right (a.count w o) a.perMark_nn

set_option maxHeartbeats 1400000 in
theorem step (o : OrderData N n k) (next : Signing.NextRates P)
    (hout : a.outgoing = .lateTwo)
    (hsize : g.y.J.card < a.face.card)
    (hR : 0 ≤ R) (hC : 3*R+4 ≤ C) (hx : Exit P w R) :
    ∃ z : a.Result w o next C, z.u.J = g.y.J := by
  have free : ∃ i ∈ a.face, i ∉ g.y.J := by
    by_contra! hn
    exact hsize.not_ge (card_le_card hn)
  obtain ⟨i,hif,hij⟩ := free
  obtain ⟨u,hJ,he,hs,hr,hlast,hgood,_,hed,he',I,hI,f,hz,h16,hb,hk,hprod⟩ :=
    g.input.early_budget g.parameters o next g.fixed i hij (fun j => a.dense j i hif) hR hC hx
  refine ⟨⟨u,he,hJ ▸ g.fixed,hJ ▸ g.frame,fun h => (h hout).elim,hJ ▸ g.subset,
    fun h => (h hout).elim,⟨i,hif,hJ ▸ hij⟩,?_,?_,?_,hlast,hgood,a.count w o,
    hed,he',I,by rw [←(a.levels w).upper]; exact hI,f,?_,h16,hb,hk,hprod⟩,hJ⟩
  · rw [hJ,hs,hr]; exact (a.firstPlan w g.v.K).small g.y
  · rw [hJ,hs,hr]; exact (a.firstPlan w g.v.K).stopped_cap g.y
  · rw [hJ,Signing.unprotected,hs]; exact (a.firstPlan w g.v.K).moving_cap g.y
  · rw [hJ]; exact hz

end FirstJoint
end Slicing.Paper.EarlyStep
end
end

@[expose] public section

/-! # §7. The first late input, with all simultaneous column tests and the next transition -/
noncomputable section
namespace Slicing.Paper.EarlyStep.FirstJoint
open Finset Correction.Dyadic Preparation
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C R : ℝ}
  {a : EarlyStep P b ε G} {w : Move s.data}
  {h₀ : a.one = false} {hl : s.q.now+1 = s.q.lateStart}
  (g : a.FirstJoint w h₀ hl) (o : OrderData N n k) (next : Signing.NextRates P)
  (hwait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart)

set_option maxHeartbeats 1500000 in
theorem output (hout : a.outgoing = .lateTwo)
    (hsize : g.y.J.card < a.face.card)
    (hR : 0 ≤ R) (hC : 3*R+4 ≤ C) (hx : Exit P w R)
    (hδ : 1 ≤ a.tune.δ*L N) (hprev : s.q.Lifetime s.rows) (ht : (s.q.lateStart:ℝ) ≤ T N^2)
    (hc₁ : s.c₁ ≤ 3/4*Real.exp (-10)) (hc : 1342177280 ≤ a.C) :
    ∃ z : a.Result w o next C, z.u.J = g.y.J ∧
      let y := z.nextInput hwait
      y.data.d.betaPlus ≤ y.q.B ∧
      0 < y.q.B ∧ s.q.p*s.q.B ≤ y.q.p*y.q.B ∧
      y.q.Lifetime y.rows ∧ y.q.Rows y.rows s.c₁ a.C 1 ∧
      (z.exceptions hwait hδ).Matches y.d ∧
      (z.exceptions hwait hδ).Caps b .lateTwo 2 ∧
      z.survivingFace ⊆ g.v.K ∧
      ∀ p' : Preparation N n k (ι ⊕ ℝ), p'.s = y → Nonempty (JointAcross g.v p') := by
  obtain ⟨z,hz⟩ := g.step o next hout hsize hR hC hx
  have c : Cut g.v z.u := cut g.v (hz.trans g.active) z.free a.dense a.padded
  refine ⟨z,hz,z.next_beta hwait,z.next_positive hwait,z.next_product hwait,
    z.lifetime hwait hprev,z.eq13 hwait hprev ht hc₁ hc le_rfl (by simp [h₀]),
    z.matchesNext hwait hδ,?_,?_,?_⟩
  · exact Cut.caps (p:=a.first w h₀ hl) (v:=g.v) (u:=z.u) (a:=z.advance hwait) c rfl (z.ratio hδ) z.protectedColumns
      (by rw [←hout]; exact z.rawColumns)
  · intro i hi
    exact by_contra fun hh => (mem_sdiff.mp hi).2 ((hz.trans g.active).symm ▸
      mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,hh⟩)
  intro p' hp
  exact ⟨c.across p' (a:=z.advance hwait) rfl
    (by rw [hp]; rfl) (by rw [hp]; rfl)⟩

end Slicing.Paper.EarlyStep.FirstJoint
end
end

@[expose] public section

/-! # §§7 and 9. The transition including the birth labels of all successful rows -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation.Cut
open Finset Signing
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {p : Preparation N n k ι}
  {D : ℝ} {hD : 1 < D} {v : p.WithMarks hD}
  {w : Move p.s.data} {u : Signing p.s w p.r} (c : Cut v u)
  {a : Advance p.r} {s' : MaxInput N n k (ι ⊕ ℝ)}

theorem live_birth (hq : s'.q = (u.groups a).live) : KeepsBirth p.r s' := by
  unfold KeepsBirth
  rw [hq]
  intro i hi j hj
  have hi := ((u.groups a).live_label.mp hi).1
  cases i with
  | inl i =>
    have hr := ((u.advanced_left a).mp hj).1
    exact ⟨.inl i,p.r.left_label.mpr ⟨(u.groups_left a).mp hi,j,hr⟩,hr,rfl⟩
  | inr t =>
    have hr := ((u.advanced_right a).mp hj).1
    exact ⟨.inr t,p.r.right_label.mpr ⟨(u.groups_right a).mp hi,j,hr⟩,hr,rfl⟩

def acrossLive (p' : Preparation N n k (ι ⊕ ℝ)) (hp : a.p = 2*p.s.q.p)
    (hq : p'.s.q = (u.groups a).live) (hr : p'.s.rows = u.restricted) :
    JointAcross v p' where
  w := w
  u := u
  ρ := u.ρ
  pos := c.alive.1
  next := by rw [hq]; rfl
  late := by rw [hq]; rfl
  price := by rw [hq]; exact (u.groups_price a).trans hp
  birth := live_birth hq
  rows := by rw [hq, Groups.live_ordinary,u.groups_ordinary]
  coeff := by
    intro j i
    change p'.s.rows.v j i = _
    rw [hr]
    exact c.coord j i
  target := by
    intro j _
    change p'.s.rows.target j = _
    rw [hr]
    rfl

end Slicing.Paper.Correction.Dyadic.Preparation.Cut

namespace Slicing.Paper.Correction.Dyadic.Preparation
open Finset Reserved Tests Signing
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {p : Preparation N n k ι}
  {z : RowWidths N} {w : Move p.s.data} {plan : LatePlan w p.r z}
  {P : Height.Params p.s.data} {Λ₀ C₀ C d G : ℝ} {g : p.JointPlan plan}
  {o : OrderData N n k} {phase : PhaseTwoAt P Λ₀ i}

namespace LateResult
variable (q : LateResult g phase o C₀)

def across (p' : Preparation N n k (ι ⊕ ℝ)) (h : p'.s = q.nextInput) : JointAcross g.v p' :=
  q.cut.acrossLive p' (a:=q.advance) rfl (by rw [h]; rfl) (by rw [h]; rfl)

theorem subset : q.face ⊆ g.v.K := by
  intro i hi
  exact by_contra fun hh => (mem_sdiff.mp hi).2 ((q.active.trans g.active).symm ▸
    mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,hh⟩)

end LateResult
end Slicing.Paper.Correction.Dyadic.Preparation

namespace Slicing.Paper.EarlyStep.FirstJoint
open Finset Correction.Dyadic Preparation
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C R : ℝ}
  {a : EarlyStep P b ε G} {w : Move s.data}
  {h₀ : a.one = false} {hl : s.q.now+1 = s.q.lateStart}
  (g : a.FirstJoint w h₀ hl) (o : OrderData N n k) (next : Signing.NextRates P)
  (hwait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart)

set_option maxHeartbeats 1500000 in
theorem outputLive (hout : a.outgoing = .lateTwo)
    (hsize : g.y.J.card < a.face.card)
    (hR : 0 ≤ R) (hC : 3*R+4 ≤ C) (hx : Exit P w R)
    (hδ : 1 ≤ a.tune.δ*L N) (hprev : s.q.Lifetime s.rows) (ht : (s.q.lateStart:ℝ) ≤ T N^2)
    (hc₁ : s.c₁ ≤ 3/4*Real.exp (-10)) (hc : 1342177280 ≤ a.C) :
    ∃ z : a.Result w o next C, z.u.J = g.y.J ∧
      let y := (z.nextInput hwait).live
      y.data.d.betaPlus ≤ y.q.B ∧
      0 < y.q.B ∧ s.q.p*s.q.B ≤ y.q.p*y.q.B ∧
      y.q.Lifetime y.rows ∧ y.q.Rows y.rows s.c₁ a.C 1 ∧
      (z.exceptions hwait hδ).live.Matches y.d ∧
      (z.exceptions hwait hδ).live.Caps b .lateTwo 2 ∧
      y.q.HighRule ∧
      z.survivingFace ⊆ g.v.K ∧
      ∀ p' : Preparation N n k (ι ⊕ ℝ), p'.s = y → Nonempty (JointAcross g.v p') := by
  obtain ⟨z,hz,hb,hp,hm,hlf,hr,he,hc',hf,_⟩ :=
    g.output o next hwait hout hsize hR hC hx hδ hprev ht hc₁ hc
  have c : Cut g.v z.u := cut g.v (hz.trans g.active) z.free a.dense a.padded
  refine ⟨z,hz,hb,hp,hm,hlf.live,hr.live,he.live,hc'.live,
    z.u.live_high (z.advance hwait) ((a.levels w).phase.trans h₀),hf,?_⟩
  intro p' hp
  exact ⟨c.acrossLive p' (a:=z.advance hwait) rfl
    (by rw [hp]; rfl) (by rw [hp]; rfl)⟩

end Slicing.Paper.EarlyStep.FirstJoint
end
end

@[expose] public section

/-! # §9. A single sign choice with the budget, geometric estimates and retained rows -/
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

include x
set_option maxHeartbeats 2300000 in
theorem run (g : p'.JointPlan plan) (t : Stage h v g.input P Λ₀ i C μ A ε H)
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
    Nonempty (LateResult g t.schedule p.o C₀) := by
  obtain ⟨_,_,q,u,c,hs,_,_,hp,ha⟩ :=
    x.scalar_step g t hCd hd he hface hsize hfix hnum hC₀ hlog
  have ho := order_eq (p:=p) (p':=p') h.price P
  have hrows := x.faceRows hCd t.marked
  have b := t.payment p.phase p.plateau ho x.next x.birth
  obtain ⟨h₁,h₂⟩ := hs.retention c hrows p'.phase hl b.ages (fun j hj => x.ratio hCd hj)
    p.prepared (he.trans t.hC) hmargin
  obtain ⟨_,_,_,_,f,h16,hb,hcard,hprod⟩ := ha
  exact ⟨⟨c.signing,hp,rfl,hfix,hprior,h₁,h₂,c.Yb,f,h16,hb,hcard,hprod⟩⟩

end Slicing.Paper.Correction.Dyadic.Preparation.JointAcross
end
end

@[expose] public section

/-! # §9. Schedule data for the late induction -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation
open Finset Reserved Tests Signing
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {p : Preparation N n k ι}
  {z : RowWidths N} {w : Move p.s.data} {plan : LatePlan w p.r z}
  {P : Height.Params p.s.data} {Λ₀ C₀ C d G : ℝ} {g : p.JointPlan plan}
  {o : OrderData N n k} {phase : PhaseTwoAt P Λ₀ i}


theorem aTwo_late (hl : 0 < L N) (ht : 100 ≤ T N) (hi : lateTwo N i) :
    aTwo N i ≤ 1/T N :=
  (aTwo_antitone hl ht ((Nat.le_add_right _ _).trans hi)).trans_eq
    (aTwo_plateau hl ht le_rfl (plateauStart_le_end _))

namespace LateResult
variable (q : LateResult g phase o C₀)

theorem late : q.nextInput.late :=
  q.nextInput.late_iff.mpr p.late

def params (hi : lateTwo N (i+1)) : Height.Params q.nextInput.data where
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
  hΛ := (lambdaTwo_bounds (zero_lt_one.trans_le p.s.q.hl) p.s.q.ht phase.init _).1
  hr := by
    change radiusTwo N Λ₀ (i+1) = 1*lambdaTwo N Λ₀ (i+1)/(9*(2*p.s.d.p))
    rw [one_mul,phase.price,←priceTwo_succ]
    rfl
  hΓ := Or.inr (by
    change gammaTwo N P.cR Λ₀ (i+1) = P.cR*lambdaTwo N Λ₀ (i+1)^2/p.s.d.T^2
    rw [p.s.hT]
    rfl)
  ha := aTwo_pos (zero_lt_one.trans_le p.s.q.hl) p.s.q.ht _
  ha' := aTwo_upper (zero_lt_one.trans_le p.s.q.hl) p.s.q.ht _
  ht := P.ht
  hl := P.hl
  final := by
    intro _
    refine ⟨?_,rfl⟩
    change aTwo N (i+1)*p.s.d.T ≤ 1
    rw [p.s.hT]
    exact (le_div_iff₀ p.s.q.tp).mp (aTwo_late (zero_lt_one.trans_le p.s.q.hl) p.s.q.ht hi)

theorem schedule (hi : lateTwo N (i+1)) : PhaseTwoAt (q.params hi) Λ₀ (i+1) where
  init := phase.init
  small := phase.small
  threshold := phase.threshold
  amount := rfl
  price := by change 2*p.s.d.p = _; rw [phase.price,priceTwo_succ]
  radius := rfl
  gamma := rfl
  late := iff_of_true q.late hi

end LateResult

variable {s : MaxInput N n k ι} {r : Proposal s.q s.rows}
  {P' : Height.Params s.data}
  (h : PhaseTwoAt P' Λ₀ i) (hl : s.q.lateStart ≤ s.q.now)

theorem late_succ (h : PhaseTwoAt P' Λ₀ i) (hl : s.q.lateStart ≤ s.q.now) :
    lateTwo N (i+1) :=
  (h.late.mp (s.late_iff.mpr hl)).trans (Nat.le_succ _)

def scheduled (h : PhaseTwoAt P' Λ₀ i) (hl : s.q.lateStart ≤ s.q.now)
    (hph : r.phaseOne = false) : Preparation N n k ι where
  s := s
  r := r
  phase := hph
  late := hl.trans (Nat.le_succ _)
  a := aTwo N (i+1)
  pos := aTwo_pos (zero_lt_one.trans_le s.q.hl) s.q.ht _
  lower := aTwo_lower (zero_lt_one.trans_le s.q.hl) s.q.ht _
  upper := aTwo_late (zero_lt_one.trans_le s.q.hl) s.q.ht (late_succ h hl)
  plateau := decide (i+1 ≤ plateauEnd N)
  final := decide (finalTwo N (i+1))
  later := by
    intro hf
    have hn := finalTwo_after (zero_lt_one.trans_le s.q.hl) s.q.ht (of_decide_eq_true hf)
    exact decide_eq_false (not_le.mpr hn)

theorem scheduled_prior (hph : r.phaseOne = false)
    (hpl : s.q.throughPlateau = decide (i ≤ plateauEnd N)) :
    s.q.throughPlateau = false → (scheduled h hl hph).plateau = false := by
  change s.q.throughPlateau = false → decide (i+1 ≤ plateauEnd N) = false
  rw [hpl]
  simp only [decide_eq_false_iff_not]
  omega

end Slicing.Paper.Correction.Dyadic.Preparation
end
end

@[expose] public section

/-! # §11. The frozen list can be bounded using only phase-two births at level one.
Every old label is excluded by the threshold defining the frozen rows and (1). -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {C d c : ℝ}

namespace Groups
variable (q : Groups N k ι)

def firstContribution (i : ι) :=
  if q.phaseOne i = false ∧ q.h i = 1 then 2*(q.G i).birth.p*q.size i else 0

def firstMass := ∑ i ∈ q.I, q.firstContribution i

theorem contribution_nn (i : ι) (hi : i ∈ q.I) : 0 ≤ q.firstContribution i := by
  have hp : 0 < (q.G i).birth.p := by
    rw [q.prices i hi]
    exact q.price_pos _ (by have := q.born i hi; omega)
  unfold firstContribution size
  split <;> positivity

theorem recent_phase (hl : q.lateStart ≤ q.now) (i : ι) (hi : i ∈ q.recentLabels) :
    q.phaseOne i = false := by
  obtain ⟨hi',hy⟩ := mem_filter.mp hi
  by_contra! h
  exact hy (q.first_old i hi' (by simpa using h) hl).1

theorem recent_birth_weight (hl : q.lateStart ≤ q.now) (i : ι) (hi : i ∈ q.recentLabels) :
    q.w i = 2*(q.G i).birth.p*q.h i := by
  have ht : (q.G i).birth.phaseOne = false := q.recent_phase hl i hi
  rw [w,Group.recent_weight _ _ _ (mem_filter.mp hi).2,Birth.weight,Birth.factor,
    ite_eq_right (by simp [ht])]
  rfl

theorem high_card (hl : q.lateStart ≤ q.now) (hh : q.HighRule) :
    ((q.recentLabels.filter fun i => 1 < q.h i).card:ℝ) ≤ 24*T N := by
  have hcard : (q.recentLabels.filter fun i => 1 < q.h i).card ≤ q.levelsUsed.card := by
    apply card_le_card_of_injOn q.h
    · intro i hi
      exact q.level_mem i (mem_filter.mp (mem_filter.mp hi).1).1
    intro i hi j hj he
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have ti := (mem_filter.mp hi).1
    have tj := (mem_filter.mp hj).1
    have bi := q.born i ti
    have bj := q.born j tj
    rw [hh i ti (q.recent_phase hl i hi) hi'] at bi
    rw [hh j tj (q.recent_phase hl j hj) hj'] at bj
    exact q.unique i ti j tj (by omega) he
  have ht : q.levelScale ≤ T N := by
    unfold levelScale
    split
    · exact (Real.log_le_sub_one_of_pos q.tp).trans (sub_le_self _ zero_le_one)
    · exact le_rfl
  exact (show ((q.recentLabels.filter fun i => 1 < q.h i).card:ℝ) ≤ q.levelsUsed.card by
    exact_mod_cast hcard).trans (q.level_count.trans (mul_le_mul_of_nonneg_left ht (by norm_num)))

theorem recent_mass {x : RowData n k} (hr : q.Rows x c C d)
    (hl : q.lateStart ≤ q.now) (hh : q.HighRule) :
    ∑ i ∈ q.recentLabels, q.w i * q.size i ≤ q.firstMass + 48*C*T N*(q.p*q.B) := by
  have hc := hr.constants.2
  have hp := q.pp
  have hb := q.bn
  let H := q.recentLabels.filter fun i => 1 < q.h i
  have hh' : ∑ i ∈ H, q.w i * q.size i ≤ 48*C*T N*(q.p*q.B) := by
    calc
      _ ≤ ∑ _i ∈ H, 2*C*(q.p*q.B) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hi,hh⟩ := mem_filter.mp hi
        have ht := (mem_filter.mp hi).1
        have hpos := zero_lt_one.trans hh
        refine le_trans (mul_le_mul_of_nonneg_left ((hr.eq1 i ht).count hh)
          (q.weight_pos i ht).le) ?_
        rw [q.recent_birth_weight hl i hi]
        change 2*(q.G i).birth.p*q.h i*(C*(q.G i).birth.B/q.h i) ≤ _
        rw [show 2*(q.G i).birth.p*q.h i*(C*(q.G i).birth.B/q.h i) =
          2*C*((q.G i).birth.p*(q.G i).birth.B) by field_simp]
        exact mul_le_mul_of_nonneg_left (q.product_birth i ht) (by positivity)
      _ = (H.card:ℝ)*(2*C*(q.p*q.B)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 24*T N*(2*C*(q.p*q.B)) := mul_le_mul_of_nonneg_right (q.high_card hl hh) (by positivity)
      _ = _ := by ring
  rw [← sum_filter_add_sum_filter_not q.recentLabels (fun i => 1 < q.h i),add_comm]
  refine add_le_add ?_ hh'
  refine (sum_le_sum (g:=q.firstContribution) (fun i hi => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
      (fun i hi _ => q.contribution_nn i hi))
  obtain ⟨hi,hh⟩ := mem_filter.mp hi
  have he := le_antisymm (not_lt.mp hh) (q.level_bounds i (mem_filter.mp hi).1).1
  rw [firstContribution,ite_eq_left ⟨q.recent_phase hl i hi,he⟩,q.recent_birth_weight hl i hi,he,mul_one]

end Groups
end Slicing.Paper
end
end

@[expose] public section

/-! # §11. Frozen mass in terms of the weight of births at level one -/
noncomputable section
namespace Slicing.Paper.MaxInput
open Finset
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {C d c : ℝ} {s : MaxInput N n k ι}
  (hr : s.q.Rows s.rows c C d)

include hr
theorem weight_gap {i : ι} (hi : i ∈ s.q.I) {j : Fin k} (hj : j ∈ (s.q.G i).rows) :
    1 ≤ (C/c)^2*s.q.w i*(s.d.ell j)^2 := by
  have hw := s.q.weight_pos i hi
  have hc := hr.constants.1
  have hC := hr.constants.2
  have ht : 1 / Real.sqrt (s.q.w i) ≤ C*s.target j := (hr.eq1 i hi).target j hj
  have he : c*s.target j ≤ |s.d.ell j| := (hr.eq1 i hi).gap j hj
  have hz := ht.trans (show C*s.target j ≤ C/c*|s.d.ell j| from by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he hC.le))
  have hu := pow_le_pow_left₀ (by positivity : 0 ≤ 1/Real.sqrt (s.q.w i)) hz 2
  rw [div_pow,one_pow,Real.sq_sqrt hw.le,mul_pow,sq_abs,div_le_iff₀ hw] at hu
  exact hu.trans_eq (by ring)

theorem frozen_recent (hl : s.q.lateStart ≤ s.q.now)
    (hc : C/c ≤ L N) {i : ι} (hi : i ∈ s.q.I) {j : Fin k} (hj : j ∈ (s.q.G i).rows)
    (hf : j ∈ s.d.frozenI) : ¬(s.q.G i).old N := by
  intro hold
  have he : ({i} : Finset ι) ⊆ s.q.eligible := by
    rw [s.q.eligible_late hl]
    exact singleton_subset_iff.mpr hi
  have hw := s.q.old_weights he (fun l hh => (mem_singleton.mp hh).symm ▸ hold)
  rw [sum_singleton] at hw
  have hh := weight_gap hr hi hj
  rw [s.frozenI_eq] at hf
  have hf' := (mem_filter.mp hf).2
  have ht : 1 < L N := by linarith only [s.q.ht,s.q.hcube,le_self_pow₀ s.q.tg (by norm_num : (3:ℕ) ≠ 0)]
  have hL := zero_lt_one.trans ht
  have h₁ := hr.constants.1
  have h₂ := hr.constants.2
  have h₃ := s.q.weight_pos i hi
  have h : (1:ℝ) < 1 := calc
    _ ≤ _ := hh
    _ ≤ L N^2*(s.q.p/L N^20)*(s.d.ell j)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hc 2)
        hw h₃.le (sq_nonneg _)) (sq_nonneg _)
    _ = L N^2*(s.q.p*(s.d.ell j)^2)/L N^20 := by ring
    _ ≤ L N^2*L N^5/L N^20 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf' (sq_nonneg _)) (by positivity)
    _ < 1 := by rw [div_lt_one (by positivity),←pow_add]; exact pow_lt_pow_right₀ ht (by decide)
  exact lt_irrefl _ h

theorem frozen_first (hl : s.q.lateStart ≤ s.q.now) (hh : s.q.HighRule)
    (hc : C/c ≤ L N) :
    s.q.p*s.frozenMass ≤ (C/c)^2*(s.q.firstMass + 48*C*T N*(s.q.p*s.q.B)) := by
  let R := s.q.recentLabels.biUnion fun i => (s.q.G i).rows
  have sub : s.d.frozenI ⊆ R := by
    intro j hj
    have h := hj
    rw [s.frozenI_eq] at h
    obtain ⟨i,hi,hj'⟩ := mem_biUnion.mp (mem_filter.mp h).1
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,frozen_recent hr hl hc hi hj' hj⟩,hj'⟩
  have hdis : (↑s.q.recentLabels : Set ι).PairwiseDisjoint (fun i => (s.q.G i).rows) :=
    fun i hi j hj hn => hr.disjoint i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hn
  unfold frozenMass
  rw [mul_sum]
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => by have := s.q.pp; have := s.d.p_pos; positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.q.recent_mass hr hl hh) (sq_nonneg _))
  unfold R
  rw [sum_biUnion hdis,mul_sum]
  apply sum_le_sum
  intro i hi
  have h (j) (hj : j ∈ (s.q.G i).rows) :
      s.q.p*(1/(s.d.p*(s.d.ell j)^2)) ≤ (C/c)^2*s.q.w i := by
    rw [s.hp,←mul_div_assoc,mul_div_mul_left _ _ s.q.pp.ne']
    have hgap := weight_gap hr (mem_filter.mp hi).1 hj
    have hpos : (s.d.ell j)^2 ≠ 0 := by intro he; rw [he,mul_zero] at hgap; norm_num at hgap
    exact (div_le_iff₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hpos))).mpr hgap
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Groups.size]
  ring

theorem frozen_bound (hl : s.q.lateStart ≤ s.q.now) (hh : s.q.HighRule)
    (hc : C/c ≤ L N) {H : ℝ}
    (h₁ : s.q.firstMass ≤ H*T N*(s.q.p*s.q.B)) :
    s.frozenMass ≤ ((C/c)^2*(H+48*C))*T N*s.q.B := by
  apply le_of_mul_le_mul_left _ s.q.pp
  exact (frozen_first hr hl hh hc).trans ((mul_le_mul_of_nonneg_left
    (add_le_add h₁ le_rfl) (sq_nonneg _)).trans_eq (by ring))

end Slicing.Paper.MaxInput
end
end

@[expose] public section

/-! # §§9 and 11. Exact propagation of the weight at level one -/
noncomputable section
namespace Slicing.Paper
open Finset RealMove
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows}

theorem Groups.firstMass_empty (q : Groups N k ι) (h : ∀ i ∈ q.I, q.phaseOne i = true) :
    q.firstMass = 0 := by
  exact sum_eq_zero fun i hi => ite_eq_right (by simp [h i hi])

theorem Groups.firstMass_live (q : Groups N k ι) : q.live.firstMass ≤ q.firstMass :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => q.contribution_nn i hi)

namespace Signing
variable (u : Signing s w r) (a : Advance r)

theorem first_old (i : ι) (hi : i ∈ s.q.I) :
    (u.groups a).firstContribution (.inl i) ≤ s.q.firstContribution i := by
  have hp : 0 < (s.q.G i).birth.p := by
    rw [s.q.prices i hi]
    exact s.q.price_pos _ (by have := s.q.born i hi; omega)
  have hsize : (u.groups a).size (.inl i) ≤ s.q.size i := by
    unfold Groups.size
    exact_mod_cast card_le_card (show ((u.groups a).G (.inl i)).rows ⊆ (s.q.G i).rows from
      inter_subset_left.trans inter_subset_left)
  change (if s.q.phaseOne i = false ∧ s.q.h i = 1 then
    2*(s.q.G i).birth.p*(u.groups a).size (.inl i) else 0) ≤ _
  unfold Groups.firstContribution
  split
  · exact mul_le_mul_of_nonneg_left hsize (by positivity)
  exact le_rfl

theorem first_new (t : ℝ) :
    (u.groups a).firstContribution (.inr t) ≤ if t = 1 then r.Mone else 0 := by
  have hp := s.q.pp
  have hn : 0 ≤ r.Mone := by unfold Proposal.Mone; positivity
  change (if r.phaseOne = false ∧ t = 1 then 2*s.q.p*(u.groups a).size (.inr t) else 0) ≤ _
  split
  next h =>
    rw [h.2,ite_eq_left rfl]
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*s.q.p)
    unfold Groups.size
    exact_mod_cast card_le_card
      (show ((u.groups a).G (.inr 1)).rows ⊆ r.newRows 1 from inter_subset_left)
  split
  · exact hn
  exact le_rfl

theorem first_step : (u.groups a).firstMass ≤ s.q.firstMass+r.Mone := by
  change ∑ i ∈ s.q.I.disjSum (dyadicLevels s.q.mStar), (u.groups a).firstContribution i ≤ _
  rw [sum_disjSum]
  refine add_le_add (sum_le_sum (u.first_old a)) ((sum_le_sum
    (fun t (_ : t ∈ dyadicLevels s.q.mStar) => u.first_new a t)).trans ?_)
  rw [sum_ite_eq']
  split
  · exact le_rfl
  have := s.q.pp
  unfold Proposal.Mone
  positivity

theorem first_live : (u.groups a).live.firstMass ≤ s.q.firstMass+r.Mone :=
  (u.groups a).firstMass_live.trans (u.first_step a)

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §11. Contraction of the frozen score penalty under signing and restriction -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset RealMove Manuscript
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {P : Height.Params s.data} (z : NextRates P) {j : Fin k}

theorem phi_drop {L τ x y : ℝ} (hl : 0 < L) (ht : 0 ≤ τ)
    (hx : 0 < x) (hy : 0 < y) (h : 9*y ≤ 8*x) (hb : y ≤ L) :
    ϕ L τ y ≤ 39/40*ϕ L τ x := by
  have he : y ≤ x := by linarith
  have hp : Real.sqrt (y/(L+y)) ≤ 39/40*Real.sqrt (x/(L+x)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),←mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left h hl.le
    have h₂ := mul_le_mul_of_nonneg_left hb hx.le
    linarith only [h₁,h₂,mul_pos hx hl]
  have hq : Real.sqrt (L*y/(1+L*y)) ≤ Real.sqrt (L*x/(1+L*x)) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he hl.le]
  have hk := χ_mono (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hl.le (9/4:ℝ)))
  unfold ϕ
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp ht) hq
    (by positivity) (by positivity)) hk (χ_bounds _).1 (by positivity)).trans_eq ?_
  ring

def afterArg (j : Fin k) := 1/((u.nextData z).p*((u.nextData z).ell j^2+s.d.ε^2))

theorem after_pos (j : Fin k) : 0 < u.afterArg z j := by
  have hp := (u.nextData z).p_pos
  have he := s.d.eps_pos
  unfold afterArg
  positivity

theorem after_ratio (hj : j ∈ u.ordinary) (hp : 0 < massFree (s.d.v j) u.J)
    (hunit : (∑ i, s.d.v j i^2) ≤ 1) :
    9*u.afterArg z j ≤ 8*(1/(s.d.p*((w.g j)^2+s.d.ε^2))) := by
  have hm : massFree (s.d.v j) u.J ≤ 1 :=
    Real.sqrt_le_one.mpr ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => sq_nonneg _)).trans hunit)
  have he : (u.after j)^2 ≤ (u.after j / massFree (s.d.v j) u.J)^2 := by
    rw [div_pow]
    exact le_div_self (sq_nonneg _) (sq_pos_of_pos hp) (pow_le_one₀ hp.le hm)
  have hh := pow_le_pow_left₀ (by positivity) (u.success_gap hj) 2
  rw [mul_pow,sq_abs,sq_abs] at hh
  have hn := s.d.p_pos
  have hε := s.d.eps_pos
  change 9*(1/(2*s.d.p*((u.after j / massFree (s.d.v j) u.J)^2+s.d.ε^2))) ≤ _
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (hh.trans he) hn.le,
    mul_nonneg hn.le (sq_nonneg s.d.ε)]

theorem off_mask (hj : j ∈ u.ordinary) (hp : 0 < massFree (s.d.v j) u.J)
    (hunit : (∑ i, s.d.v j i^2) ≤ 1) (ho : j ∈ s.q.ordinary)
    (hf : j ∉ s.d.frozenI) (he : s.d.ε = 1/(N:ℝ)^10) (hs : u.steep ⊆ r.X)
    (hM : 32*s.q.mStar^2*s.d.L^(9/4:ℝ) ≤ s.d.L^5) :
    ϕ s.d.L s.τ (u.afterArg z j) = 0 := by
  have hc : j ∉ s.d.E := by
    rw [s.hE]
    exact fun hh => (mem_sdiff.mp hh).2 ho
  have h₁ : s.d.L^5 < s.d.p*(s.d.ell j)^2 :=
    lt_of_not_ge fun h => hf ((s.d.mem_frozenI _).mpr ⟨hc,h⟩)
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (u.early_target_score hj
    (mem_union_left _ ho) he hs) 2
  rw [mul_pow,sq_abs,sq_abs] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ s.d.p_pos.le
  have h₄ : 2*s.d.L^(9/4:ℝ) ≤ s.d.p*((w.g j)^2+s.d.ε^2) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (zero_lt_one.trans_le s.q.star_ge))
    linarith only [h₁,h₃,hM,mul_nonneg (sq_nonneg s.q.mStar)
      (mul_nonneg s.d.p_pos.le (sq_nonneg s.d.ε))]
  have hL := zero_lt_one.trans_le s.d.L_ge
  have h₅ := u.after_ratio z hj hp hunit
  have h₆ : u.afterArg z j ≤ 1/(s.d.p*((w.g j)^2+s.d.ε^2)) :=
    by linarith only [h₅,u.after_pos z j]
  have h₇ : s.d.L^(9/4:ℝ)*u.afterArg z j ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ s.d.L^(9/4:ℝ))).trans ?_
    have hε := s.d.eps_pos
    have hpp := s.d.p_pos
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h₄]
  rw [ϕ,χ_zero h₇,mul_zero]

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §11. Counting high outgoing arguments by one level of (31) -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset RealMove Manuscript
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {P : Height.Params s.data} (z : NextRates P) {j : Fin k}

theorem surviving_row (hphase : r.phaseOne = false) (hJ : univ \ u.J ⊆ r.F₁)
    (he : s.d.ε = 1/(N:ℝ)^10) (hm : 0 < massFree (s.d.v j) u.J)
    {l : ℝ} (hl : l ∈ dyadicLevels s.q.mStar) (hj : j ∉ r.I l) :
    massFree (s.d.v j) u.J ^ 2 ≤ r.C*s.d.p*l*((w.g j)^2+s.d.ε^2) := by
  let m := massFree (s.d.v j) u.J
  let f i := if i ∈ univ \ u.J then s.d.v j i else 0
  have h₀ (i) (hi : i ∉ r.F₁) : f i = 0 := ite_eq_right fun h => hi (hJ h)
  have h₁ (i) (hi : i ∉ univ \ u.J) : f i = 0 := ite_eq_right hi
  have h₂ : (∑ i, s.rows.v j i * f i) = m^2 := by
    rw [← sum_subset (subset_univ (univ \ u.J)) (fun i _ h => by rw [h₁ i h,mul_zero])]
    unfold m massFree
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    exact sum_congr rfl fun i hi => by simp only [MaxInput.rows,f,ite_eq_left hi,sq]
  have h₃ : (∑ i, f i^2) = m^2 := by
    rw [← sum_subset (subset_univ (univ \ u.J)) (fun i _ h => by rw [h₁ i h]; norm_num)]
    unfold m massFree
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    exact sum_congr rfl fun i hi => by rw [show f i = _ from ite_eq_left hi]
  have h₄ := (single_le_sum (f:=fun k =>
    (∑ i, s.rows.v k i * f i)^2 / ((s.rows.g r.Dstar k)^2 + (1/(N:ℝ)^10)^2))
    (fun k _ => by positivity) (mem_sdiff.mpr ⟨mem_univ j,hj⟩)).trans (r.eq31 l hl f h₀)
  have hr : s.rows.g r.Dstar j = w.g j := u.score_eq _
  rw [h₂,h₃,hr,← he,←s.hp,levelFactor,hphase,ite_eq_right (by decide),mul_one] at h₄
  have hε := s.d.eps_pos
  rw [div_le_iff₀ (by positivity)] at h₄
  refine le_of_mul_le_mul_right ?_ (show 0 < m^2 from sq_pos_of_pos hm)
  change m^2*m^2 ≤ _
  linarith only [h₄]

theorem argument_le (hphase : r.phaseOne = false) (hJ : univ \ u.J ⊆ r.F₁)
    (he : s.d.ε = 1/(N:ℝ)^10) (hm : 0 < massFree (s.d.v j) u.J)
    {l : ℝ} (hl : l ∈ dyadicLevels s.q.mStar) (hj : j ∉ r.I l)
    (ho : j ∈ u.ordinary) : u.afterArg z j ≤ 2*r.C*l := by
  have hf := u.surviving_row hphase hJ he hm hl hj
  have ht := zero_lt_one.trans_le (dyadic_bounds s.q.star_ge hl).1
  have hp := s.d.p_pos
  have hc := r.rows.constants.2
  have hε := s.d.eps_pos
  have hin : 1 ≤ (N:ℝ) := by
    have hn : N ≠ 0 := by
      intro e
      have h := s.q.hl
      norm_num [e,L] at h
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hle : s.d.ε ≤ |w.g j| := by
    rw [he,←u.score_eq]
    exact (one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hin) _)
      (pow_le_pow_right₀ hin (by decide : 3 ≤ 10))).trans (r.floor _ (u.mem_ordinary.mp ho).1)
  have h₀ := pow_le_pow_left₀ hε.le hle 2
  rw [sq_abs] at h₀
  have h₁ := pow_le_pow_left₀ (by positivity) (u.success_gap ho) 2
  rw [mul_pow,sq_abs,sq_abs] at h₁
  have h₂ : (w.g j)^2+s.d.ε^2 ≤ 4*(u.after j)^2 := by
    linarith only [h₀,h₁,sq_nonneg (w.g j)]
  change 1/(2*s.d.p*((u.after j / massFree (s.d.v j) u.J)^2+s.d.ε^2)) ≤ _
  rw [div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg s.d.ε)) (by positivity)) (by positivity))
  have h₃ := hf.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [div_pow,←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [h₃]

def highPhi := (u.nextData z).frozenI.filter fun j => s.d.L < u.afterArg z j

theorem ordinary_frozen (hj : j ∈ (u.nextData z).frozenI) : j ∈ u.ordinary :=
  mem_sdiff.mpr ⟨mem_univ _,(((u.nextData z).mem_frozenI j).mp hj).1⟩

theorem highPhi_count (hphase : r.phaseOne = false) (hJ : univ \ u.J ⊆ r.F₁)
    (he : s.d.ε = 1/(N:ℝ)^10) (hm : ∀ j, 0 < massFree (s.d.v j) u.J)
    (hC : 2*r.C ≤ s.d.L) :
    ((u.highPhi z).card:ℝ) ≤ 4*r.C^2*s.q.B/s.d.L := by
  have hl := zero_lt_one.trans_le s.d.L_ge
  have hc := r.rows.constants.2
  have hb := s.q.bn
  have hsub (l) (h : l ∈ dyadicLevels s.q.mStar) (hh : 2*r.C*l ≤ s.d.L) :
      u.highPhi z ⊆ r.I l := by
    intro j hj
    obtain ⟨ho,hy⟩ := mem_filter.mp hj
    exact by_contradiction fun h' => hy.not_ge
      ((u.argument_le z hphase hJ he (hm j) h h' (u.ordinary_frozen z ho)).trans hh)
  by_cases h : 2*r.C*s.q.mStar ≤ s.d.L
  · have hz : u.highPhi z = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      have ho := u.ordinary_frozen z (mem_filter.mp hj).1
      exact (u.mem_ordinary.mp ho).1 (r.endpoint (hsub _ (endpoint_mem _) h hj))
    rw [hz,card_empty,Nat.cast_zero]
    positivity
  let J := (dyadicLevels s.q.mStar).filter fun l => s.d.L < 2*r.C*l
  have hj : J.Nonempty := ⟨_,mem_filter.mpr ⟨endpoint_mem _,lt_of_not_ge h⟩⟩
  obtain ⟨l,h₁,hmin⟩ := exists_min_image J id hj
  obtain ⟨hl₁,hl₂⟩ := mem_filter.mp h₁
  have hne : l ≠ 1 := by intro he; rw [he,mul_one] at hl₂; exact hl₂.not_ge hC
  obtain ⟨t,ht,htl,hlt⟩ := FirstLevels.predecessor s.q.star_ge hl₁ hne
  have ht' := zero_lt_one.trans_le (dyadic_bounds s.q.star_ge ht).1
  have hle : 2*r.C*t ≤ s.d.L :=
    le_of_not_gt fun he => htl.not_ge (hmin _ (mem_filter.mpr ⟨ht,he⟩))
  have hge : s.d.L ≤ 4*r.C*t := by
    linarith only [hl₂,mul_le_mul_of_nonneg_left hlt hc.le]
  refine le_trans ((Nat.cast_le.mpr (card_le_card (hsub t ht hle))).trans (r.count _ ht)) ?_
  rw [div_le_div_iff₀ ht' hl]
  linarith only [mul_le_mul_of_nonneg_left hge (mul_nonneg hc.le hb)]

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §11. The actual next penalty, including first activation -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset RealMove Manuscript
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {P : Height.Params s.data} (z : NextRates P) {j : Fin k}

theorem next_phi_sum :
    (u.nextData z).Φ =
    if s.transition ≤ s.q.now+1 ∧ s.q.lateStart ≤ s.q.now+1 then
      ∑ j ∈ (u.nextData z).frozenI, ϕ s.d.L s.τ (u.afterArg z j)
    else 0 := by
  rw [u.next_phi,LogData.phiPenalty_at_input]
  have hh : (decide (s.q.lateStart ≤ s.q.now+1) = true ∧
      ⌈100*(u.nextData z).T⌉₊ ≤ s.q.now+1-s.q.lateStart) ↔
      s.transition ≤ s.q.now+1 ∧ s.q.lateStart ≤ s.q.now+1 := by
    rw [decide_eq_true_eq,show (u.nextData z).T = T N from s.hT]
    unfold MaxInput.transition oldAge
    omega
  rw [if_congr hh rfl rfl]
  rfl

theorem active_phi (ha : s.active) (hphase : r.phaseOne = false) (hJ : univ \ u.J ⊆ r.F₁)
    (he : s.d.ε = 1/(N:ℝ)^10) (hm : ∀ j, 0 < massFree (s.d.v j) u.J)
    (hu : ∀ j, (∑ i, s.d.v j i^2) ≤ 1) (hC : 2*r.C ≤ s.d.L) (hs : u.steep ⊆ r.X)
    (hM : 32*s.q.mStar^2*s.d.L^(9/4:ℝ) ≤ s.d.L^5) :
    (u.nextData z).Φ ≤ 39/40*s.Phi w.z + (4*r.C^2*s.q.B/s.d.L + s.d.E.card)*s.τ := by
  have hL := zero_lt_one.trans_le s.d.L_ge
  have hp := s.d.p_pos
  let F := (u.nextData z).frozenI
  let B := u.highPhi z ∪ s.d.E
  let f := fun j => ϕ s.d.L s.τ (1/(s.d.p*((w.g j)^2+s.d.ε^2)))
  have hf (j) : 0 ≤ f j := (ϕ_bounds hL s.ht (by positivity)).1
  have hv (j) (hj : j ∈ F) :
      ϕ s.d.L s.τ (u.afterArg z j) ≤
      39/40*(if j ∈ s.d.frozenI then f j else 0) + (if j ∈ B then s.τ else 0) := by
    have ho := u.ordinary_frozen z hj
    by_cases hb : j ∈ B
    · rw [ite_eq_left hb]
      refine (ϕ_bounds hL s.ht (u.after_pos z j).le).2.trans (le_add_of_nonneg_left ?_)
      apply mul_nonneg (by norm_num)
      split
      · exact hf j
      exact le_rfl
    rw [ite_eq_right hb,add_zero]
    by_cases hi : j ∈ s.d.frozenI
    · rw [ite_eq_left hi]
      have hε := s.d.eps_pos
      exact phi_drop hL s.ht (by positivity) (u.after_pos z j)
        (u.after_ratio z ho (hm j) (hu j))
        (le_of_not_gt (fun he' => hb (mem_union_left _ (mem_filter.mpr ⟨hj,he'⟩))))
    have ho' : j ∈ s.q.ordinary := by
      by_contra hn
      apply hb
      refine mem_union_right _ ?_
      rw [s.hE]
      exact mem_sdiff.mpr ⟨mem_univ _,hn⟩
    rw [ite_eq_right hi,u.off_mask z ho (hm j) (hu j) ho' hi he hs hM,mul_zero]
  have heq : s.Phi w.z = ∑ j ∈ s.d.frozenI, f j := by
    rw [show w.z = s.x+w.Dstar from rfl,s.Phi_active ha.1 ha.2]
    have hg (j) : s.rows.g w.Dstar j = w.g j := (w.g_eq j).symm
    simp only [f,hg]
  have hnow : s.transition ≤ s.q.now+1 ∧ s.q.lateStart ≤ s.q.now+1 :=
    ⟨(s.active_time.mp ha).trans (Nat.le_succ _),ha.1.trans (Nat.le_succ _)⟩
  rw [u.next_phi_sum z,ite_eq_left hnow,heq]
  refine (sum_le_sum hv).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_filter,← sum_filter,sum_const,nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (fun j hj => (mem_filter.mp hj).2) (fun j _ _ => hf j)) (by norm_num))
      (mul_le_mul_of_nonneg_right ?_ s.ht)
  have h₀ : (F.filter fun j => j ∈ B) ⊆ B := fun j hj => (mem_filter.mp hj).2
  refine (Nat.cast_le.mpr ((card_le_card h₀).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (u.highPhi_count z hphase hJ he hm hC) le_rfl

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §11. A bound on the new penalty uniform in all three activation cases -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset RealMove Manuscript
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {P : Height.Params s.data} (z : NextRates P) {j : Fin k}

theorem phi_linear {L τ y : ℝ} (hl : 0 < L) (ht : 0 ≤ τ) (hy : 0 ≤ y) :
    ϕ L τ y ≤ τ*y := by
  rw [ϕ]
  have hh : y/(L+y)*(L*y/(1+L*y)) ≤ y^2 := by
    rw [div_mul_div_comm,div_le_iff₀ (by positivity)]
    linarith only [show 0 ≤ y^3 by positivity, show 0 ≤ L^2*y^3 by positivity,
      show 0 ≤ L*y^4 by positivity]
  refine (mul_le_of_le_one_right (by positivity) (χ_bounds _).2).trans ?_
  rw [mul_assoc,← Real.sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hy,hh⟩) ht

def nextMass := ∑ j ∈ (u.nextData z).frozenI, 1/((u.nextData z).p*((u.nextData z).ell j)^2)

theorem start_penalty (hm : ∀ j, 0 < massFree (s.d.v j) u.J)
    (htr : s.q.now+1 = s.transition) (hl : s.q.lateStart ≤ s.q.now) :
    (u.nextData z).Φ ≤ s.τ*u.nextMass z := by
  have hnext : s.transition ≤ s.q.now+1 ∧ s.q.lateStart ≤ s.q.now+1 :=
    ⟨htr.ge,hl.trans (Nat.le_succ _)⟩
  rw [u.next_phi_sum z,ite_eq_left hnext,nextMass,mul_sum]
  refine sum_le_sum fun j hj => (phi_linear (zero_lt_one.trans_le s.d.L_ge) s.ht
    (u.after_pos z j).le).trans (mul_le_mul_of_nonneg_left ?_ s.ht)
  have ho := u.ordinary_frozen z hj
  have hp := (u.nextData z).p_pos
  have he : (u.nextData z).ell j ≠ 0 :=
    div_ne_zero (abs_pos.mp ((mul_pos (by norm_num : (0:ℝ) < 3/4)
      (u.unmarked_pos (u.mem_ordinary.mp ho).1)).trans_le (u.success_gap ho))) (hm j).ne'
  exact one_div_le_one_div_of_le (mul_pos hp (sq_pos_of_ne_zero he))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hp.le)

structure PhiReady : Prop where
  late : s.q.lateStart ≤ s.q.now
  phase : r.phaseOne = false
  face : univ \ u.J ⊆ r.F₁
  eps : s.d.ε = 1/(N:ℝ)^10
  pos : ∀ j, 0 < massFree (s.d.v j) u.J
  unit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1
  C : 2*r.C ≤ s.d.L
  steep : u.steep ⊆ r.X
  width : 32*s.q.mStar^2*s.d.L^(9/4:ℝ) ≤ s.d.L^5
  small : 4*r.C^2*s.τ ≤ 1
  tau : s.τ ≤ 1
  activation : s.q.now+1 = s.transition → s.τ*u.nextMass z ≤ s.q.B

theorem next_penalty (p : u.PhiReady z) :
    (u.nextData z).Φ ≤ 39/40*s.Phi w.z + s.d.a*s.q.B + T N*s.d.E.card + s.iota*s.q.B := by
  have h₀ := s.Phi_nn w.z
  have hb := s.q.bn
  have ha : 0 < s.d.a := P.ha
  have ht := s.q.tp
  have hi := s.iota_nonneg
  by_cases h : s.active
  · have hf := u.active_phi z h p.phase p.face p.eps p.pos p.unit p.C p.steep p.width
    have h₁ : 4*r.C^2*s.q.B/s.d.L*s.τ ≤ s.d.a*s.q.B := by
      have hL := zero_lt_one.trans_le s.d.L_ge
      calc
        _ = (4*r.C^2*s.τ)*(1/s.d.L*s.q.B) := by ring
        _ ≤ 1/s.d.L*s.q.B := mul_le_of_le_one_left (by positivity) p.small
        _ ≤ _ := mul_le_mul_of_nonneg_right z.lower hb
    rw [add_mul] at hf
    linarith only [hf,h₁,mul_le_mul_of_nonneg_right (p.tau.trans s.q.tg)
      (Nat.cast_nonneg s.d.E.card),mul_nonneg hi hb]
  have hnow := not_le.mp (mt s.active_time.mpr h)
  by_cases htr : s.q.now+1 = s.transition
  · have hh := (u.start_penalty z p.pos htr p.late).trans (p.activation htr)
    rw [MaxInput.iota,ite_eq_left htr,one_mul]
    exact hh.trans (le_add_of_nonneg_left (by positivity))
  rw [u.next_phi_sum,ite_eq_right (fun hh => htr (le_antisymm hnow hh.1))]
  positivity

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §11. Frozen mass at the activation step, before any use of the new budget -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {P : Height.Params s.data} (z : NextRates P) {C d G H : ℝ}

def provisional (h : r.phaseOne = false) : Advance r where
  p := 2*s.q.p
  B := s.q.B
  plateau := false
  hp := le_rfl
  hb := s.q.bn
  product := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg s.q.pp.le s.q.bn) (by norm_num)
  prior := fun _ => ⟨rfl,h⟩
  wait := by simp [h]

def afterMove (h : r.phaseOne = false) : MaxInput N n k (ι ⊕ ℝ) where
  d := u.nextData z
  q := (u.groups (provisional h)).live
  x := w.z
  target := u.restricted.target
  τ := s.τ
  c₁ := s.c₁
  cp := s.cp
  hL := s.hL
  hT := s.hT
  hp := (u.next_price z).trans (u.groups_price (provisional h)).symm
  hE := ((u.groups (provisional h)).live_exc.trans (u.groups_exceptional (provisional h))).symm
  ht := s.ht
  hCh := s.hCh

theorem mOne_plateau (l : LateMarks.Levels w P C d G r)
    (hcounts : r.Counts) (hl : s.q.lateStart ≤ s.q.now)
    (h22 : w.Eq22) (ha : 1/T N ≤ s.d.a) :
    r.Mone ≤ (1242*r.bandK*s.q.M)*T N*(s.q.p*s.q.B) := by
  have he : r.E = w.E := by
    rw [Proposal.E,l.move,Move.E]
    change _ = s.d.p * _
    rw [s.hp]
  have hb := s.q.bn
  have ht := s.q.tp
  have h : w.E ≤ 2*s.q.B*T N := by
    refine h22.1.trans ?_
    change 2*s.q.B/s.d.a ≤ _
    apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*s.q.B)
      (one_div_pos.mpr ht) ha).trans
    exact le_of_eq (by field_simp)
  have hv : s.q.B+r.E ≤ 3*T N*s.q.B := by
    rw [he]
    linarith only [h,mul_le_mul_of_nonneg_right s.q.tg hb]
  exact (r.eq12_late hcounts hl hv).trans_eq (by ring)

theorem nextMass_plateau (l : LateMarks.Levels w P C d G r)
    (hs : u.Surviving) (hc : 42949672960 ≤ C)
    (hl : s.q.lateStart ≤ s.q.now) (hprev : s.q.Lifetime s.rows)
    (hold : u.OldError) (hrec : u.RecentError)
    (ht : (s.q.lateStart:ℝ) ≤ T N^2) (hc₁ : s.c₁ ≤ 3/4*Real.exp (-10))
    (hcounts : r.Counts) (h22 : w.Eq22) (ha : 1/T N ≤ s.d.a)
    (hC : C/s.c₁ ≤ L N) (hH : 0 ≤ H)
    (h₁ : s.q.firstMass ≤ H*T N*(s.q.p*s.q.B)) :
    u.nextMass z ≤ ((C/s.c₁)^2*(H+1242*r.bandK*s.q.M+48*C))*T N*s.q.B := by
  let a := provisional l.phase
  let y := u.afterMove z l.phase
  have hr : y.q.Rows y.rows s.c₁ C 1 := (u.late_rows a hs l hc
    (le_mul_of_one_le_left s.q.bn (by norm_num)) hl hprev hold hrec ht hc₁).2.live
  have hb : y.q.B = s.q.B := u.groups_budget a
  have hh : y.q.HighRule := u.live_high a l.phase
  have hy : y.q.lateStart ≤ y.q.now := hl.trans (Nat.le_succ _)
  have hp : s.q.p*s.q.B ≤ y.q.p*y.q.B := by
    rw [hb,show y.q.p = 2*s.q.p from u.groups_price a]
    exact a.product
  have hm : y.q.firstMass ≤ (H+1242*r.bandK*s.q.M)*T N*(y.q.p*y.q.B) := by
    have hk := r.bandK_pos
    have hm := zero_lt_one.trans_le s.q.hm
    have hT := s.q.tp
    refine (u.first_live a).trans ((add_le_add h₁
      (mOne_plateau l hcounts hl h22 ha)).trans ?_)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ (H+1242*r.bandK*s.q.M)*T N))
  have h := MaxInput.frozen_bound hr hy hh hC hm
  rw [hb] at h
  exact h

theorem before_activation {i : ℕ}
    (time : i+s.q.lateStart = s.q.now+(plateauStart N+⌈150*T N⌉₊))
    (h : s.q.now ≤ s.transition) : i ≤ plateauEnd N := by
  have ht := s.q.tp
  have h₁ : (⌈150*T N⌉₊:ℝ) ≤ 150*T N+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h₂ : (⌈100*T N⌉₊:ℝ) ≤ 100*T N+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hh : ⌈150*T N⌉₊+⌈100*T N⌉₊ ≤ ⌈350*T N⌉₊ := by
    have : (⌈150*T N⌉₊:ℝ)+(⌈100*T N⌉₊:ℝ) ≤ ⌈350*T N⌉₊ := by
      linarith only [h₁,h₂,Nat.le_ceil (350*T N),s.q.ht]
    exact_mod_cast this
  unfold plateauEnd
  unfold MaxInput.transition oldAge at h
  omega

theorem nextMass_transition {i : ℕ} {Λ₀ : ℝ} (phase : PhaseTwoAt P Λ₀ i)
    (time : i+s.q.lateStart = s.q.now+(plateauStart N+⌈150*T N⌉₊))
    (l : LateMarks.Levels w P C d G r)
    (hs : u.Surviving) (hc : 42949672960 ≤ C)
    (hl : s.q.lateStart ≤ s.q.now) (hprev : s.q.Lifetime s.rows)
    (hold : u.OldError) (hrec : u.RecentError)
    (ht : (s.q.lateStart:ℝ) ≤ T N^2) (hc₁ : s.c₁ ≤ 3/4*Real.exp (-10))
    (hcounts : r.Counts) (h22 : w.Eq22)
    (hC : C/s.c₁ ≤ L N) (hH : 0 ≤ H)
    (h₁ : s.q.firstMass ≤ H*T N*(s.q.p*s.q.B))
    (hτ : s.τ*(((C/s.c₁)^2*(H+1242*r.bandK*s.q.M+48*C))*T N) ≤ 1)
    (h : s.q.now+1 = s.transition) : s.τ*u.nextMass phase.rates ≤ s.q.B := by
  have hi := before_activation time (Nat.le_succ _ |>.trans_eq h)
  have ha : 1/T N ≤ s.d.a := phase.amount.symm ▸
    aTwo_through (zero_lt_one.trans_le s.q.hl) s.q.ht hi
  refine (mul_le_mul_of_nonneg_left (u.nextMass_plateau phase.rates l hs hc hl hprev
    hold hrec ht hc₁ hcounts h22 ha hC hH h₁) s.ht).trans ?_
  rw [←mul_assoc]
  exact mul_le_of_le_one_left s.q.bn hτ

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §11. The coefficients of the uniform scalar estimate -/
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

def shiftPrice (s : MaxInput N n k ι) (o : OrderData N n k) (C : ℝ) :=
  rootBound 1010 (4/s.c₁^2 * lowFrame s o C) (s.d.a*s.d.p) +
    (12+12*T N)/(s.c₁/16)^2

def movePrice (s : MaxInput N n k ι) (o : OrderData N n k) (C : ℝ) :=
  301/100 + shiftPrice s o C * (2*(3*C))/T N^5

def rowsPrice (u : Signing s w r) (b : ℕ) := 102454+3*u.rowCoeff b

def coeffWX (u : Signing s w r) (o : OrderData N n k) (b : ℕ) (C D : ℝ) :=
  let B := energyCoeff C s.c₁ r.c₁
  (movePrice s o C * (4*B) + rowsPrice u b * (4/s.c₁^2*(8*B+4*B^2)))*T N^(-2-2*varsigma N D)

def coeffQ (s : MaxInput N n k ι) (o : OrderData N n k) (C D : ℝ) :=
  shiftPrice s o C*(1008*liftCoeff C s.c₁)/L N^14 +
    1013*(2/s.c₁)*(L N*(3*tolerance N)+eta N D^2) +
    rootBound (jointRate s*eta N D) (o.a*o.p) (s.d.a*s.d.p) +
    rootBound (massCoeff s o D) (10*T N*frameFactor C s*o.p/o.a) (s.d.a*s.d.p) +
    16*(2/s.c₁)*(eta N D^2)

def coeffSigns (input : Reserved.Data (LateSign.system q) r) (D : ℝ) :=
  (1013*(2/s.c₁)+secondCoeff s o D)*(415000*input.reserveFactor)

def coeffN (u : Signing s w r) (o : OrderData N n k) (b : ℕ) (C D R : ℝ) :=
  let B := energyCoeff C s.c₁ r.c₁
  s.d.a*s.d.p*(3/1000 + 4000*Signing.Chosen.outsideWidth r o C/s.c₁^2/o.M +
    movePrice s o C * (4*B)*T N^(-2*varsigma N D) +
    rowsPrice u b * (4/s.c₁^2*(8*B+4*B^2))*T N^(-1-2*varsigma N D) +
    shiftPrice s o C * (1008*liftCoeff C s.c₁) * eta N D^2) +
    1000*lowDelta s D R*lowFrame s o C +
    16*(2/s.c₁)*eta N D^2*(frameFactor C s*o.p/L N) +
    2*r.C*s.q.p*s.q.mStar/s.d.L^5

def rowWeight (u : Signing s w r) (b : ℕ) (A : ℝ) :=
  (13+11*(4+u.rowCoeff b))*A

def rowCost (c : input.Choice) (b : ℕ) (D A : ℝ) :=
  960*s.q.B*s.d.T/s.d.L^10 + 2*(s.Phi w.z+s.Pi w.z)/b +
  (10*T N + 12)*c.signing.eNext + 12*T N*s.d.E.card + 1046*k*(1/(N:ℝ)^14) +
  coeffWX c.signing o b C D*(s.W w o+c.signing.X) + coeffQ s o C D*o.Q +
  coeffSigns input D*c.signing.X +
  rowWeight c.signing b A*
    (T N^(1-varsigma N D)*c.signing.X + T N^(-2-varsigma N D)*s.W w o)

set_option maxHeartbeats 3000000 in
theorem row_cost (c : input.Choice) (b : ℕ) (D R A m : ℝ) :
    rowLine c b D R A m = rowCost c b D A + coeffN c.signing o b C D R*m := by
  simp only [rowLine,scalarLow,heavyFactor,scalarSigned,scalarOmitted,scalarShift,scalarMove,
    scalarRows,rowCost,coeffN,coeffWX,coeffQ,coeffSigns,rowWeight,rowsPrice,movePrice,
    shiftPrice,rootBound,div_eq_mul_inv]
  ring

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. Three scalar coefficients suffice for the row estimates -/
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

structure RowRates (c : input.Choice) (K₀ A A₁ R : ℝ) : Prop where
  test : coeffN c.signing o 200 C z.D K₀ ≤ s.d.a*s.d.p/25
  signs : coeffWX c.signing o 200 C z.D + coeffSigns input z.D +
      rowWeight c.signing 200 (65*A)*T N^(1-varsigma N z.D) +
      coeffX r z.D (65*A) (weight53 input 1)*T N ≤ (A₁-50)*T N
  rows : coeffWX c.signing o 200 C z.D + max 0 (coeffQ s o C z.D)/T N +
      (rowWeight c.signing 200 (65*A)+coeffW r (65*A))*T N^(-2-varsigma N z.D) ≤
      R*T N^(-2-varsigma N z.D)

theorem RowRates.slope (rr : RowRates c K₀ A A₁ R) :
    rowLine c 200 z.D K₀ (65*A) 1 - rowLine c 200 z.D K₀ (65*A) 0 ≤ s.d.a*s.d.p/25 := by
  rw [row_cost,row_cost,mul_one,mul_zero,add_zero,add_sub_cancel_left]
  exact rr.test

theorem RowRates.pieces (rr : RowRates c K₀ A A₁ R)
    (hl : s.late = true) (ha : o.a = s.d.a) (hcp : 0 ≤ s.cp) :
    coeffWX c.signing o 200 C z.D*(s.W w o+c.signing.X) +
      coeffQ s o C z.D*o.Q + coeffSigns input z.D*c.signing.X +
      rowWeight c.signing 200 (65*A)*
        (T N^(1-varsigma N z.D)*c.signing.X + T N^(-2-varsigma N z.D)*s.W w o) +
      coeffX r z.D (65*A) (weight53 input 1)*T N*c.signing.X +
      coeffW r (65*A)*(T N^(-2-varsigma N z.D)*s.W w o) ≤
      (A₁-50)*T N*c.signing.X + R*(T N^(-2-varsigma N z.D)*s.W w o) := by
  have hX : 0 ≤ c.signing.X := Nat.cast_nonneg _
  have hQ : 0 ≤ o.Q := sum_nonneg fun _ hj => (o.q_pos hj).le
  have ht := o.tp
  have hh : 0 < s.d.a := ha ▸ o.ap
  have hV : 0 ≤ w.V := add_nonneg (add_nonneg s.q.bn w.energy_nn) (div_nonneg w.star_nn hh.le)
  have hw : T N*o.Q ≤ s.W w o := by
    have h := s.W_lower w o hl hcp ha (le_refl (0:ℝ))
    have ha' := o.ap
    linarith only [h,show 0 ≤ T N^2*o.a*w.V by positivity]
  have hW := (mul_nonneg ht.le hQ).trans hw
  have h₁ : coeffQ s o C z.D*o.Q ≤ max 0 (coeffQ s o C z.D)/T N*s.W w o := by
    refine (mul_le_mul_of_nonneg_right (le_max_right 0 _) hQ).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ ht]
    exact (show max 0 (coeffQ s o C z.D)*o.Q*T N = max 0 (coeffQ s o C z.D)*(T N*o.Q) by ring).le.trans
      (mul_le_mul_of_nonneg_left hw (le_max_left _ _))
  linarith only [h₁,mul_le_mul_of_nonneg_right rr.signs hX,mul_le_mul_of_nonneg_right rr.rows hW]

theorem floor_price (hL : 100 ≤ s.d.L) (ha : 1/s.d.L ≤ s.d.a) :
    960*s.q.B*s.d.T/s.d.L^10 ≤ s.d.a*s.q.B := by
  have hl := zero_lt_one.trans_le s.d.L_ge
  have ht : s.d.T ≤ s.d.L := by rw [s.hT,s.hL]; exact Real.log_le_self (zero_le_one.trans s.q.hl)
  have h₀ : 960 ≤ s.d.L^8 := le_trans
    (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 2))
    (pow_le_pow_right₀ s.d.L_ge (by decide))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha s.q.bn)
  refine le_trans (b := s.d.L^8*s.q.B*s.d.L/s.d.L^10)
    (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h₀ s.q.bn)
      ht s.T_pos.le (mul_nonneg (pow_nonneg hl.le _) s.q.bn)) (pow_nonneg hl.le _)) ?_
  exact le_of_eq (by field_simp)

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. Reduction to scalar inequalities on the scales -/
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

structure ScalarRates (c : input.Choice) (K₀ : ℝ) (phase : Signing.PhaseTwoAt P Λ₀ i)
    (A A₁ R H C₀ C₁ C₂ : ℝ) : Prop where
  nonneg : 0 ≤ μ
  cp : 0 ≤ s.cp
  card : (s.d.E.card:ℝ) ≤ s.q.B
  gamma : s.gamma ≤ s.q.B
  large : 100 ≤ s.d.L
  inactive : ¬s.active → s.frozenMass ≤ H*T N*s.q.B
  split : C₁+C₂ ≤ C₀
  rates : PayRates r C μ z.D H (65*A) (weight53 input 1) C₁
  row : RowRates c K₀ A A₁ R
  phi : c.signing.PhiReady phase.rates
  size : 1046*k*(1/(N:ℝ)^14) ≤ s.d.a*s.q.B
  rows : 50 ≤ A₁
  base : 11 ≤ C₀
  ha : o.a = s.d.a
  sign : 0 ≤ A

set_option maxHeartbeats 1500000 in
theorem ScalarRates.uniform {G : ℝ}
    (p : ScalarRates c K₀ phase A A₁ R H C₀ C₁ C₂) (hc : Signed P A ε G c) :
    Uniform c 200 K₀ phase A A₁ R H C₀ C₁ C₂ := by
  refine ⟨by decide,p.nonneg,p.cp,p.card,p.gamma,p.large,p.inactive,p.split,p.rates,
    p.row.slope,?_⟩
  rw [row_cost,mul_zero,add_zero,rowCost]
  norm_num only [Nat.cast_ofNat]
  have hl := s.late_iff.mpr p.phi.late
  have h₁ := p.row.pieces hl p.ha p.cp
  have h₂ : (c.outgoing phase).Φ ≤ 39/40*s.Phi w.z + s.d.a*s.q.B + T N*s.d.E.card +
      s.iota*s.q.B := c.signing.next_penalty phase.rates p.phi
  have h₃ := floor_price p.large phase.rates.lower
  have h₄ := hc.counts.2.2
  have ht := s.q.tp
  have ha : 0 < s.d.a := P.ha
  have h₅ : 0 ≤ s.dFail w o z.D (65*A) := by
    have hw := Signing.W_nn ha p.cp w o
    have hs := p.sign
    rw [MaxInput.dFail,ite_eq_left hl]
    positivity
  have hv : 0 ≤ c.signing.eNext := Nat.cast_nonneg _
  have hx : 0 ≤ c.signing.X := Nat.cast_nonneg _
  have hB := mul_nonneg ha.le s.q.bn
  have h₆ := mul_le_mul_of_nonneg_left h₄ ht.le
  have hd := mul_nonneg ht.le h₅
  have he := mul_nonneg ht.le (Nat.cast_nonneg s.d.E.card : (0:ℝ) ≤ _)
  linarith only [h₁,h₂,h₃,p.size,h₆,mul_le_mul_of_nonneg_right p.rows hd,
    mul_le_mul_of_nonneg_right p.rows he,hd,he,mul_nonneg ht.le hx,
    mul_le_mul_of_nonneg_right s.q.tg hv,s.Phi_nn w.z,s.Pi_nn ha.le p.cp w.z,
    mul_le_mul_of_nonneg_right p.base hB]

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. The next-state penalty and small terms at a prepared late stage -/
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
include e

theorem phi_width : 32*s.q.mStar^2*s.d.L^(9/4:ℝ) ≤ s.d.L^5 := by
  rw [s.hL]
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have h₀ : T N^5 ≤ L N^(3/4:ℝ) := by
    have hx := Real.rpow_le_rpow (by positivity) (EarlyTotals.large_power e.hT s.q.hl)
      (by norm_num : (0:ℝ) ≤ 3/4)
    rw [← Real.rpow_natCast_mul ht.le] at hx
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le s.q.tg (by norm_num :
      ((5:ℕ):ℝ) ≤ ((54:ℕ):ℝ)*(3/4:ℝ))).trans hx
  have h₁ : 32*T N^4 ≤ L N^(3/4:ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [e.hT] : 32 ≤ T N)
      (by positivity : 0 ≤ T N^4)).trans ((pow_succ' _ 4).symm.le.trans h₀)
  calc
    _ ≤ 32*(L N*T N^2)^2*L N^(9/4:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans s.q.star_ge) s.q.reserve_mStar 2)
        (by positivity)) (by positivity)
    _ = (L N)^2*(32*T N^4*L N^(9/4:ℝ)) := by ring
    _ ≤ (L N)^2*(L N^(3/4:ℝ)*L N^(9/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [← Real.rpow_add hl,show (3/4:ℝ)+9/4 = 3 by norm_num,Real.rpow_ofNat,← pow_add]

theorem lower_size : 1046*k*(1/(N:ℝ)^14) ≤ s.d.a*s.q.B := by
  have hl := zero_lt_one.trans_le s.q.hl
  have hN : L N ≤ (N:ℝ) := Real.log_le_self (by positivity)
  have hn := hl.trans_le hN
  have hT : T N ≤ L N := Real.log_le_self hl.le
  have h₀ : 1046 ≤ (N:ℝ) := by linarith only [e.hT,hN,hT]
  have h₁ : 1 ≤ (N:ℝ) := s.q.hl.trans hN
  have h₂ : 1/L N ≤ s.d.a := h.min.trans_eq h.price
  refine le_trans ?_ (le_mul_of_one_le_right P.ha.le e.running)
  refine le_trans ?_ ((one_div_le_one_div_of_le hl hN).trans h₂)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) hn,one_mul]
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul h₀ (Nat.cast_le.mpr e.kle) (by positivity) hn.le) hn.le
  exact h₃.trans ((show (N:ℝ)*N*N = (N:ℝ)^3 by ring).le.trans
    (pow_le_pow_right₀ h₁ (by decide)))

theorem gamma_bound
    (hb : Signing.Coefficients s z ε G (65*A) A₁ B R K₀ C₀) : s.gamma ≤ s.q.B := by
  have hB := e.budget.resolve_left (fun h₀ => hb.now h₀.1)
  apply s.gamma_le hB
  rw [s.hT]
  exact (show 385 ≤ s.d.Cf by linarith only [hb.Ann,hb.direct,hb.cf]).trans
    (le_mul_of_one_le_right (by linarith only [hb.Ann,hb.direct,hb.cf]) s.q.tg)

theorem phi_ready (g : Stored h v a old input) (c : input.Choice) (i₀ : Fin n)
    (h₀ : i₀ ∉ I) (hv : ∀ j, s.d.v j i₀ ≠ 0)
    (hτ : 4*r.C^2*s.τ ≤ 1) (hτ' : s.τ ≤ 1)
    (ha : s.q.now+1 = s.transition → s.τ*c.signing.nextMass e.schedule.rates ≤ s.q.B) :
    c.signing.PhiReady e.schedule.rates := by
  refine ⟨s.late_iff.mp h.late,e.phase,?_,e.eps,c.signing.survivor i₀ h₀ hv,
    fun j => (e.unit j).le,?_,?_,e.phi_width,hτ,hτ',ha⟩
  · intro j hj
    exact by_contra fun hh => (mem_sdiff.mp hj).2 (e.cover j hh)
  · rw [s.hL]
    exact le_trans (b := T N^2)
      (by nlinarith only [e.hr,e.hT])
      ((pow_le_pow_right₀ s.q.tg (by decide : 2 ≤ 3)).trans s.q.hcube)
  · unfold Signing.steep
    have he : c.signing.incoming = a.incoming := g.incoming
    rw [he]
    exact (LateMarks.steep_sub o w a.incoming r).trans e.marked

end Stage
end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. The stage coefficients are independent of both the signs and the exit test -/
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

def reservedWeight (a : Reservation w r I z) :=
  830000*1^2*(2*((a.l₀:ℝ)+1/a.κ^2))

def firstCoeff (s : MaxInput N n k ι) (C H : ℝ) :=
  (C/s.c₁)^2*(H+48*C)

structure StagePrices (o : OrderData N n k) (a : Reservation w r I z)
    (C μ A A₁ R H C₀ C₁ C₂ : ℝ) : Prop where
  split : C₁+C₂ ≤ C₀
  rows : 50 ≤ A₁
  base : 11 ≤ C₀
  small : 4*r.C^2*s.τ ≤ 1
  tau : s.τ ≤ 1
  cost : 1/T N^2 ≤ C₁*s.τ
  pay : payThreshold C r.c₁ μ r.C r.multiplier (firstCoeff s C H)
      (65*A) (reservedWeight a) ≤ slack N z.D
  test : ∀ u : Signing s w r, coeffN u o 200 C z.D a.K ≤ s.d.a*s.d.p/25
  signs : ∀ u : Signing s w r,
    coeffWX u o 200 C z.D +
    (1013*(2/s.c₁)+secondCoeff s o z.D)*(reservedWeight a/2) +
    rowWeight u 200 (65*A)*T N^(1-varsigma N z.D) +
    coeffX r z.D (65*A) (reservedWeight a)*T N ≤ (A₁-50)*T N
  potential : ∀ u : Signing s w r, coeffWX u o 200 C z.D + max 0 (coeffQ s o C z.D)/T N +
      (rowWeight u 200 (65*A)+coeffW r (65*A))*T N^(-2-varsigma N z.D) ≤
      R*T N^(-2-varsigma N z.D)

structure StageHistory (s : MaxInput N n k ι) (r : Proposal s.q s.rows)
    (i : ℕ) (H : ℝ) : Prop where
  time : i+s.q.lateStart = s.q.now+(plateauStart N+⌈150*T N⌉₊)
  large : 42949672960 ≤ r.C
  prev : s.q.Lifetime s.rows
  start : (s.q.lateStart:ℝ) ≤ T N^2
  gap : s.c₁ ≤ 3/4*Real.exp (-10)
  counts : r.Counts
  nonneg : 0 ≤ H
  first : ¬s.active → s.q.firstMass ≤ H*T N*(s.q.p*s.q.B)
  tau : s.τ*(((r.C/s.c₁)^2*(H+1242*r.bandK*s.q.M+48*r.C))*T N) ≤ 1

variable {p : StagePrices o a C μ A A₁ R H C₀ C₁ C₂}

include g in
theorem Stored.reserved_weight : weight53 input 1 = reservedWeight a := by
  rw [weight53,Reserved.Data.reserveFactor,g.l₀,g.κ,reservedWeight]

theorem StagePrices.row_rates (p : StagePrices o a C μ A A₁ R H C₀ C₁ C₂)
    (g : Stored h v a old input) (c : input.Choice) : RowRates c a.K A A₁ R := by
  refine ⟨p.test _,?_,p.potential _⟩
  have hF : 415000*input.reserveFactor = reservedWeight a/2 := by
    rw [← g.reserved_weight,weight53]
    ring
  rw [coeffSigns,hF,g.reserved_weight]
  exact p.signs _

namespace Stage
include e

theorem ratio_le (lc : r.c₁ = s.c₁) {X : ℝ} (hx : X ≤ T N) : X/s.c₁ ≤ L N := by
  have h := e.width
  rw [lc] at h
  have hc := e.rows.constants.1
  have h₀ : 1/s.c₁ ≤ T N :=
    (div_le_div_of_nonneg_right (by norm_num) hc.le).trans h
  rw [←mul_one_div]
  exact (mul_le_mul hx h₀ (by positivity) s.q.tp.le).trans
    ((sq (T N)).symm.le.trans ((pow_le_pow_right₀ s.q.tg (by decide : 2 ≤ 3)).trans s.q.hcube))

theorem preactivation (hist : StageHistory s r i H) (hf : ¬s.active) : s.d.a = 1/T N := by
  have ht := Signing.before_activation hist.time (not_le.mp (mt s.active_time.mpr hf)).le
  have hl := e.schedule.late.mp h.late
  exact e.schedule.amount.trans (aTwo_plateau (zero_lt_one.trans_le s.q.hl) s.q.ht
    ((Nat.le_add_right _ _).trans hl) ht)

end Stage
end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. Uniform upper bounds for the coefficients of the signed tests -/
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

theorem sq_slack (ht : 1 < T N) (z : RowWidths N) : slack N z.D ^ 2 ≤ T N := by
  have hs := zero_lt_one.trans (slack_gt_one ht z.hd)
  have hp := zero_lt_one.trans ht
  refine (pow_le_pow_left₀ hs.le (min_le_right _ _) 2).trans ?_
  rw [← Real.rpow_mul_natCast hp.le]
  exact Real.rpow_le_self_of_one_le ht.le (by norm_num)

theorem eta_sq (ht : 1 < T N) (z : RowWidths N) :
    eta N z.D^2 = 1/(T N*slack N z.D^2) := by
  rw [eta,div_pow,mul_pow,Real.sq_sqrt (zero_lt_one.trans ht).le,one_pow]

theorem slack_le (ht : 1 < T N) (z : RowWidths N) :
    slack N z.D ≤ T N :=
  (min_le_right _ _).trans (Real.rpow_le_self_of_one_le ht.le (by norm_num))

theorem tol_eta (ht : 40000 ≤ T N) (hl : 1 ≤ L N) (z : RowWidths N) :
    L N*tolerance N ≤ eta N z.D^2 := by
  have ht' : 1 < T N := by linarith only [ht]
  have hp := zero_lt_one.trans ht'
  have hs := zero_lt_one.trans (slack_gt_one ht' z.hd)
  have hL := zero_lt_one.trans_le hl
  have h₁ : T N^2 ≤ L N^(4/5:ℝ) := by
    have hx := Real.rpow_le_rpow (by positivity) (EarlyTotals.large_power ht hl)
      (by norm_num : (0:ℝ) ≤ 4/5)
    rw [← Real.rpow_natCast_mul hp.le] at hx
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le ht'.le (by norm_num :
      ((2:ℕ):ℝ) ≤ ((54:ℕ):ℝ)*(4/5:ℝ))).trans hx
  rw [eta_sq ht',tolerance,show (-9/5:ℝ) = -(1+4/5) by norm_num,Real.rpow_neg hL.le,
    Real.rpow_add hL,Real.rpow_one,← div_eq_mul_inv]
  have h₂ := mul_le_mul_of_nonneg_left (sq_slack ht' z) hp.le
  rw [←sq] at h₂
  field_simp
  exact h₂.trans h₁

theorem eta_coeff (ht : 1 < T N) (z : RowWidths N) :
    T N*eta N z.D^2 ≤ 1/slack N z.D ∧ eta N z.D ≤ 1/slack N z.D := by
  have hp := zero_lt_one.trans ht
  have hg := (slack_gt_one ht z.hd).le
  have hs := zero_lt_one.trans_le hg
  constructor
  · rw [eta_sq ht,← mul_div_assoc,mul_one]
    rw [div_le_div_iff₀ (by positivity) hs,one_mul]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hg (by decide)) hp.le
  · exact one_div_le_one_div_of_le hs (le_mul_of_one_le_left hs.le
      (by simpa using Real.sqrt_le_sqrt ht.le))

include e

theorem tol_mass : tolerance N ≤ eta N z.D^2 * o.a := by
  have hl := zero_lt_one.trans_le s.q.hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.min (sq_nonneg _))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hl,mul_comm]
  exact tol_eta e.hT s.q.hl z

theorem eta_mass : eta N z.D^2 * o.a ≤ 1 := by
  have ht : 1 < T N := by linarith only [e.hT]
  have hs := (slack_gt_one ht z.hd).le
  have he := (eta_coeff ht z).2.trans (div_le_self zero_le_one hs)
  have ha : o.a ≤ 1 := h.price.trans_le
    ((show s.d.a ≤ 1/100 from P.ha').trans (by norm_num))
  exact (mul_le_of_le_one_left o.ap.le (pow_le_one₀ (eta_pos ht z.hd).le he)).trans ha

end Stage
end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. The low frame, move and retained-row coefficients -/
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

def frameBar (C c : ℝ) := 4/c^2*(4*C+C)
def shiftBar (C c : ℝ) := 250*1010^2*(4/c^2)*frameBar C c + 24/(c/16)^2
def moveBar (C c : ℝ) := 301/100 + shiftBar C c*(2*(3*C))
def rowBar : ℝ := 2*(phiLiftCoeff 200 + 16*(200+1:ℝ))+36
def rowsBar : ℝ := 102454 + 3*rowBar
def deltaBar (c K : ℝ) :=
  (2/c)*(2*(4*signingConstant+K)+1) + (2/c)*(20*signingConstant) + 1

include e

theorem frame_le (hp : o.p = s.d.p) :
    lowFrame s o C ≤ frameBar C s.c₁ * (s.d.a*s.d.p) := by
  have hl := zero_lt_one.trans_le s.q.hl
  have hc := e.rows.constants.2
  have ht := s.d.p_pos
  have ha := h.min.trans_eq h.price
  have ha' := (one_div_le_one_div_of_le hl (le_self_pow₀ s.q.hl
    (by decide : (20:ℕ) ≠ 0))).trans ha
  rw [lowFrame,frameBar,hp,← s.hp]
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*C*s.d.p by positivity)
  have h₂ := mul_le_mul_of_nonneg_left ha' (show 0 ≤ C*s.d.p by positivity)
  rw [mul_assoc (4/s.c₁^2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem shift_le (hp : o.p = s.d.p) :
    shiftPrice s o C ≤ shiftBar C s.c₁*T N := by
  have ha : 0 < s.d.a := P.ha
  have h₁ := s.d.p_pos
  have h₂ := e.rows.constants.2
  have hd := mul_pos ha h₁
  have hx := e.frame_le hp
  have hf : 0 ≤ frameBar C s.c₁ := by unfold frameBar; positivity
  have hr : rootBound 1010 (4/s.c₁^2*lowFrame s o C) (s.d.a*s.d.p) ≤
      250*1010^2*(4/s.c₁^2)*frameBar C s.c₁ := by
    rw [rootBound,div_le_iff₀ hd,← mul_assoc _ (4/s.c₁^2)]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring)
  rw [shiftPrice,shiftBar,add_mul]
  refine add_le_add (hr.trans (le_mul_of_one_le_right (by positivity) s.q.tg)) ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [s.q.tg]) (sq_nonneg _)

theorem move_le (hp : o.p = s.d.p) :
    movePrice s o C ≤ moveBar C s.c₁ := by
  have ht := s.q.tp
  have hc := e.rows.constants.2
  have hn : 0 ≤ shiftBar C s.c₁ := by unfold shiftBar frameBar; positivity
  rw [movePrice,moveBar]
  refine add_le_add le_rfl ?_
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (e.shift_le hp) (by positivity)).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ s.q.tg (by decide : (5:ℕ) ≠ 0)) (by positivity)))

theorem row_le (u : Signing s w r) (hτ : s.τ ≤ 1) : u.rowCoeff 200 ≤ rowBar := by
  have hn := phiLiftCoeff_nn 200
  have hc : s.cp ≤ T N := by linarith only [e.scale,s.ht,s.q.tg]
  have hh : 16*((200:ℕ)+1:ℝ)*s.cp/T N ≤ 16*((200:ℕ)+1:ℝ) := by
    rw [div_le_iff₀ s.q.tp]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  rw [Signing.rowCoeff,rowBar,s.hT]
  push_cast at hh ⊢
  linarith only [hh,mul_le_of_le_one_right hn hτ]

theorem rows_le (u : Signing s w r) (hτ : s.τ ≤ 1) : rowsPrice u 200 ≤ rowsBar := by
  rw [rowsPrice,rowsBar]
  linarith only [e.row_le u hτ]

theorem delta_le : lowDelta s z.D a.K ≤ deltaBar s.c₁ a.K * (1/slack N z.D) := by
  have ht : 1 < T N := by linarith only [s.q.ht]
  have hs := zero_lt_one.trans (slack_gt_one ht z.hd)
  have h₀ := Real.le_sqrt_of_sq_le (sq_slack ht z)
  obtain ⟨_,hh,hδ⟩ := Tests.widths s.q.ht s.q.hl z
  have h₁ := hh.trans (div_le_div_of_nonneg_left (by norm_num) hs h₀)
  have h₂ := hδ.trans (one_div_le_one_div_of_le hs h₀)
  have h₃ := (eta_coeff ht z).2
  have hL : L N ≤ (N:ℝ) := Real.log_le_self (by positivity)
  have hn : slack N z.D ≤ (N:ℝ) :=
    ((slack_le ht z).trans (Real.log_le_self (zero_le_one.trans s.q.hl))).trans hL
  have h₄ := one_div_le_one_div_of_le hs
    (hn.trans (le_self_pow₀ (s.q.hl.trans hL) (by decide : (14:ℕ) ≠ 0)))
  have hc := e.rows.constants.1
  have hk := a.hK
  have hsc := signingConstant_pos
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ 4*signingConstant+a.K by positivity)) h₂) (show 0 ≤ 2/s.c₁ by positivity)
  have h₆ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (2/s.c₁)*(20*signingConstant) by positivity)
  rw [lowDelta,capTotal,deltaBar]
  simp only [div_eq_mul_inv] at h₄ h₅ h₆ ⊢
  linarith only [h₄,h₅,h₆]

end Stage
end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. The coefficient of Q is bounded by a constant times η² -/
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

def massBar (c : ℝ) := linearFactor ((2/c)*(4*signingConstant)) (2/c) 1

def qBar (s : MaxInput N n k ι) (C : ℝ) :=
  shiftBar C s.c₁*(1008*liftCoeff C s.c₁) + 1013*(2/s.c₁)*4 + 250*(jointRate s)^2 +
    250*(massBar s.c₁)^2*(10*frameFactor C s) + 16*(2/s.c₁)

include e

theorem mass_le :
    massCoeff s o z.D ≤ massBar s.c₁ * (eta N z.D^2*o.a) := by
  have h₀ := (tolerance_pos o.lp).le
  have h₁ := e.tol_mass
  have h₂ := h₁.trans e.eta_mass
  have h₃ := (pow_le_of_le_one h₀ h₂ (by decide : (2:ℕ) ≠ 0)).trans h₁
  have hc := e.rows.constants.1
  rw [massCoeff,massBar,linearFactor,linearFactor]
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2/s.c₁),
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg (2/s.c₁))]

theorem second_le : secondCoeff s o z.D ≤ secondFactor (2/s.c₁) 1 := by
  rw [secondCoeff,secondFactor,secondFactor]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e.eta_mass (by positivity))

theorem mass_term (hp : o.p = s.d.p) :
    rootBound (massCoeff s o z.D) (10*T N*frameFactor C s*o.p/o.a) (s.d.a*s.d.p) ≤
      250*(massBar s.c₁)^2*(10*frameFactor C s)*eta N z.D^2 := by
  have ha := o.ap
  have hp' := o.pp
  have hc := e.rows.constants.1
  have ht := o.tp
  have hF : 0 ≤ frameFactor C s := by
    have hC := e.rows.constants.2
    unfold frameFactor
    positivity
  have h₀ := (tolerance_pos o.lp).le
  have h₁ : 0 ≤ massCoeff s o z.D := by unfold massCoeff linearFactor; positivity
  have h₂ := pow_le_pow_left₀ h₁ e.mass_le 2
  have ho : 1 < T N := by linarith only [e.hT]
  have he := (eta_coeff ho z).1.trans
    (div_le_self zero_le_one (slack_gt_one ho z.hd).le)
  rw [rootBound,← hp,← h.price]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 250))
    (show 0 ≤ 10*T N*frameFactor C s*o.p/o.a by positivity))
    (by positivity : 0 ≤ o.a*o.p)).trans ?_
  calc
    _ = 250*(massBar s.c₁)^2*(10*frameFactor C s)*eta N z.D^2 *
        (T N*eta N z.D^2) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) he

theorem shift_term (hp : o.p = s.d.p) :
    shiftPrice s o C*(1008*liftCoeff C s.c₁)/L N^14 ≤
      shiftBar C s.c₁*(1008*liftCoeff C s.c₁)*eta N z.D^2 := by
  have ht : 1 < T N := by linarith only [e.hT]
  have hs := zero_lt_one.trans (slack_gt_one ht z.hd)
  have hT := o.tp
  have h₁ : T N/L N^14 ≤ eta N z.D^2 := by
    rw [eta_sq ht,div_le_div_iff₀ (by have := o.lp; positivity) (by positivity),one_mul]
    have h₂ := mul_le_mul_of_nonneg_left (sq_slack ht z) hT.le
    refine (mul_le_mul_of_nonneg_left h₂ hT.le).trans ?_
    rw [show T N*(T N*T N) = T N^3 by ring]
    exact s.q.hcube.trans (le_self_pow₀ s.q.hl (by decide))
  have h₀ := e.rows.constants.2
  have h₃ := liftCoeff_nn (c₁:=s.c₁) h₀.le
  have h₄ : 0 ≤ shiftBar C s.c₁ := by unfold shiftBar frameBar; positivity
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (e.shift_le hp) (by positivity : 0 ≤ 1008*liftCoeff C s.c₁))
    (by have := o.lp; positivity : 0 ≤ L N^14)).trans ?_
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ shiftBar C s.c₁*(1008*liftCoeff C s.c₁)))

theorem q_le (hp : o.p = s.d.p) : coeffQ s o C z.D ≤ qBar s C * eta N z.D^2 := by
  have hc := e.rows.constants.1
  have ha := o.ap
  have hp' := o.pp
  have hh : rootBound (jointRate s*eta N z.D) (o.a*o.p) (s.d.a*s.d.p) =
      250*(jointRate s)^2 * eta N z.D^2 := by
    rw [rootBound,← hp,← h.price]
    field_simp
  have hδ := mul_le_mul_of_nonneg_left (tol_eta e.hT s.q.hl z)
    (show 0 ≤ 1013*(2/s.c₁) by positivity)
  rw [coeffQ,qBar,hh]
  linarith only [e.shift_term hp,e.mass_term hp,hδ]

theorem q_weight (hp : o.p = s.d.p) (hb : qBar s C ≤ slack N z.D) :
    max 0 (coeffQ s o C z.D)/T N ≤ T N^(-2-varsigma N z.D) := by
  have ht : 1 < T N := by linarith only [e.hT]
  have hs := zero_lt_one.trans (slack_gt_one ht z.hd)
  have hT := o.tp
  have hh := (e.q_le hp).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  rw [show -2-varsigma N z.D = -(2+varsigma N z.D) by ring,
    Real.rpow_neg hT.le,Real.rpow_add hT,Real.rpow_ofNat,rpow_varsigma ht z.hd]
  refine (div_le_div_of_nonneg_right (max_le (by positivity) hh) hT.le).trans_eq ?_
  rw [eta_sq ht]
  field_simp

end Stage
end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. Two scalar bounds on the weights of X and W -/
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

def wxBar (C c e : ℝ) :=
  let B := energyCoeff C c e
  moveBar C c * (4*B) + rowsBar * (4/c^2*(8*B+4*B^2))

def weightBar (A : ℝ) := (13+11*(4+rowBar))*A

def signsBar (c F : ℝ) := (1013*(2/c)+secondFactor (2/c) 1)*(F/2)
def xBar (c A F : ℝ) := 1+128/c^2*F*A

theorem moveBar_nn {c : ℝ} (hc : 0 ≤ C) : 0 ≤ moveBar C c := by
  unfold moveBar shiftBar frameBar
  positivity

theorem rowBar_nn : 0 ≤ rowBar := by
  have := phiLiftCoeff_nn 200
  unfold rowBar
  positivity

theorem rowsBar_nn : 0 ≤ rowsBar := by
  have := rowBar_nn
  unfold rowsBar
  positivity

theorem weight_le (u : Signing s w r) (hr : u.rowCoeff 200 ≤ rowBar) (hA : 0 ≤ A) :
    rowWeight u 200 A ≤ weightBar A := by
  unfold rowWeight weightBar
  exact mul_le_mul_of_nonneg_right (by linarith only [hr]) hA

include e

theorem wx_le (u : Signing s w r) (hτ : s.τ ≤ 1) (hp : o.p = s.d.p)
    (hb : wxBar C s.c₁ r.c₁ ≤ slack N z.D) :
    coeffWX u o 200 C z.D ≤ T N^(-2-varsigma N z.D) := by
  have hB : 0 ≤ energyCoeff C s.c₁ r.c₁ := by unfold energyCoeff; positivity
  have ht := o.tp
  have ht' : 1 < T N := by linarith only [e.hT]
  have hh := add_le_add (mul_le_mul_of_nonneg_right (e.move_le hp)
    (show 0 ≤ 4*energyCoeff C s.c₁ r.c₁ by positivity))
    (mul_le_mul_of_nonneg_right (e.rows_le u hτ) (show 0 ≤
      4/s.c₁^2*(8*energyCoeff C s.c₁ r.c₁+4*(energyCoeff C s.c₁ r.c₁)^2) by positivity))
  refine (mul_le_mul_of_nonneg_right (hh.trans hb)
    (show 0 ≤ T N^(-2-2*varsigma N z.D) by positivity)).trans_eq ?_
  rw [← rpow_varsigma ht' z.hd,← Real.rpow_add ht]
  congr 1
  ring

theorem potential (u : Signing s w r) (hτ : s.τ ≤ 1) (hp : o.p = s.d.p)
    (hA : 0 ≤ 65*A) (hb : wxBar C s.c₁ r.c₁ ≤ slack N z.D)
    (hq : qBar s C ≤ slack N z.D) (hr : 2+weightBar (65*A)+coeffW r (65*A) ≤ R) :
    coeffWX u o 200 C z.D + max 0 (coeffQ s o C z.D)/T N +
      (rowWeight u 200 (65*A)+coeffW r (65*A))*T N^(-2-varsigma N z.D) ≤
      R*T N^(-2-varsigma N z.D) := by
  have ht := o.tp
  have h₀ := weight_le u (e.row_le u hτ) hA
  have hp' : 0 ≤ T N^(-2-varsigma N z.D) := by positivity
  linarith only [e.wx_le u hτ hp hb,e.q_weight hp hq,mul_le_mul_of_nonneg_right h₀ hp',
    mul_le_mul_of_nonneg_right hr hp']

theorem signs (u : Signing s w r) (hτ : s.τ ≤ 1) (hp : o.p = s.d.p)
    (hA : 0 ≤ 65*A) (hb : wxBar C s.c₁ r.c₁ ≤ slack N z.D)
    (hs : signsBar s.c₁ (reservedWeight a) ≤ slack N z.D)
    (hw : weightBar (65*A) ≤ slack N z.D)
    (hx : xBar r.c₁ (65*A) (reservedWeight a) ≤ slack N z.D) (hr : 60 ≤ A₁) :
    coeffWX u o 200 C z.D +
      (1013*(2/s.c₁)+secondCoeff s o z.D)*(reservedWeight a/2) +
      rowWeight u 200 (65*A)*T N^(1-varsigma N z.D) +
      coeffX r z.D (65*A) (reservedWeight a)*T N ≤ (A₁-50)*T N := by
  have ht := o.tp
  have ht' : 1 < T N := by linarith only [e.hT]
  have h₀ := (weight_le u (e.row_le u hτ) hA).trans hw
  have hh : slack N z.D*T N^(-varsigma N z.D) = 1 := by
    rw [← rpow_varsigma ht' z.hd,← Real.rpow_add ht,add_neg_cancel,Real.rpow_zero]
  have hn : 0 ≤ T N^(-varsigma N z.D) := by positivity
  have hv := (varsigma_bounds ht' z.hd).1
  have h₁ := (e.wx_le u hτ hp hb).trans (Real.rpow_le_self_of_one_le ht'.le
    (by linarith only [hv]))
  have hf : 0 ≤ reservedWeight a/2 := by unfold reservedWeight; positivity
  have h₂ := (mul_le_mul_of_nonneg_right
    (add_le_add (le_refl (1013*(2/s.c₁))) e.second_le) hf).trans
    (hs.trans (slack_le ht' z))
  have h₃ : coeffX r z.D (65*A) (reservedWeight a) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hx hn).trans_eq hh
  have h₄ := (mul_le_mul_of_nonneg_right h₀ hn).trans_eq hh
  rw [sub_eq_neg_add,Real.rpow_add ht,Real.rpow_one]
  linarith only [h₁,h₂,ht,mul_le_mul_of_nonneg_right h₃ ht.le,
    mul_le_mul_of_nonneg_right h₄ ht.le,mul_le_mul_of_nonneg_right hr ht.le]

end Stage
end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. The coefficient of the test norm is small uniformly above fixed thresholds -/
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

def nBar (s : MaxInput N n k ι) (C c C' K : ℝ) :=
  wxBar C s.c₁ c + shiftBar C s.c₁*(1008*liftCoeff C s.c₁) +
    1000*deltaBar s.c₁ K*frameBar C s.c₁ +
    16*(2/s.c₁)*frameFactor C s + 2*C'

include e

theorem star_term :
    2*r.C*s.q.p*s.q.mStar/s.d.L^5 ≤
      2*r.C*(1/slack N z.D)*(s.d.a*s.d.p) := by
  have hc := r.rows.constants.2
  have hp := s.d.p_pos
  have hl := o.lp
  have h₀ := h.min.trans_eq h.price
  have ht : 1 < T N := by linarith only [e.hT]
  have hs := zero_lt_one.trans (slack_gt_one ht z.hd)
  have h₁ := ((slack_le ht z).trans (Real.log_le_self hl.le)).trans
    (le_self_pow₀ o.hl (by decide : (2:ℕ) ≠ 0))
  rw [s.hL,← s.hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₀ hp.le)
    (show 0 ≤ 2*r.C*(1/slack N z.D) by positivity))
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left s.q.star_le (show 0 ≤ 2*r.C*s.d.p by positivity))
    (show 0 ≤ L N^5 by positivity)) ?_
  calc
    _ = 2*r.C*(1/L N^2)*(1/L N*s.d.p) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le hs h₁) (by positivity)) (by positivity)

theorem lower_term (hp : o.p = s.d.p) :
    1000*lowDelta s z.D a.K*lowFrame s o C ≤
      (1000*deltaBar s.c₁ a.K*frameBar C s.c₁)*(1/slack N z.D)*(s.d.a*s.d.p) := by
  have ht : 1 < T N := by linarith only [e.hT]
  have hs := zero_lt_one.trans (slack_gt_one ht z.hd)
  have hc := e.rows.constants.1
  have hC := e.rows.constants.2
  have hp' := o.pp
  have hP := s.q.pp
  have hL := o.lp
  have h₀ : 0 ≤ lowFrame s o C := by unfold lowFrame; positivity
  have h₁ : 0 ≤ 1000*(deltaBar s.c₁ a.K*(1/slack N z.D)) := by
    have := signingConstant_pos
    have := a.hK
    unfold deltaBar
    positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_left e.delta_le (by norm_num))
    (e.frame_le hp) h₀ h₁).trans_eq ?_
  ring

theorem frame_term (hp : o.p = s.d.p) :
    16*(2/s.c₁)*eta N z.D^2*(frameFactor C s*o.p/L N) ≤
      (16*(2/s.c₁)*frameFactor C s)*(1/slack N z.D)*(s.d.a*s.d.p) := by
  have ht : 1 < T N := by linarith only [e.hT]
  have hs := zero_lt_one.trans (slack_gt_one ht z.hd)
  have hc := e.rows.constants.1
  have hC := e.rows.constants.2
  have hp' := s.d.p_pos
  have hL := o.lp
  have hF : 0 ≤ frameFactor C s := by unfold frameFactor; positivity
  have hh := h.min.trans_eq h.price
  have h₀ := (le_mul_of_one_le_left (sq_nonneg (eta N z.D)) ht.le).trans (eta_coeff ht z).1
  rw [hp]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₀
    (by positivity : 0 ≤ 16*(2/s.c₁))) (show frameFactor C s*s.d.p/L N ≤
      frameFactor C s*s.d.p*s.d.a by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity) (by positivity)).trans_eq (by ring)

theorem shift_small (hp : o.p = s.d.p) :
    shiftPrice s o C*(1008*liftCoeff C s.c₁)*eta N z.D^2 ≤
      shiftBar C s.c₁*(1008*liftCoeff C s.c₁)*(1/slack N z.D) := by
  have ht : 1 < T N := by linarith only [e.hT]
  have hC := e.rows.constants.2
  have hf := liftCoeff_nn (c₁:=s.c₁) hC.le
  have hb : 0 ≤ shiftBar C s.c₁ := by unfold shiftBar frameBar; positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (e.shift_le hp) (by positivity : 0 ≤ 1008*liftCoeff C s.c₁))
    (sq_nonneg _)).trans ?_
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (eta_coeff ht z).1
    (show 0 ≤ shiftBar C s.c₁*(1008*liftCoeff C s.c₁) by positivity))

theorem lift_small (hp : o.p = s.d.p) (u : Signing s w r) (hτ : s.τ ≤ 1) :
    let B := energyCoeff C s.c₁ r.c₁
    movePrice s o C * (4*B)*T N^(-2*varsigma N z.D) +
      rowsPrice u 200 * (4/s.c₁^2*(8*B+4*B^2))*T N^(-1-2*varsigma N z.D) ≤
      wxBar C s.c₁ r.c₁*(1/slack N z.D) := by
  intro B
  have hB : 0 ≤ B := by unfold B energyCoeff; positivity
  have ht : 1 < T N := by linarith only [e.hT]
  have ht' := o.tp
  have hx := (varsigma_bounds ht z.hd).1
  have h₁ : T N^(-2*varsigma N z.D) ≤ 1/slack N z.D :=
    (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith only [hx] :
      -2*varsigma N z.D ≤ -varsigma N z.D)).trans_eq (rpow_neg_varsigma ht z.hd)
  have h₂ : T N^(-1-2*varsigma N z.D) ≤ 1/slack N z.D :=
    (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith only [hx] :
      -1-2*varsigma N z.D ≤ -varsigma N z.D)).trans_eq (rpow_neg_varsigma ht z.hd)
  have hm := moveBar_nn (c:=s.c₁) e.rows.constants.2.le
  have hr := rowsBar_nn
  unfold wxBar
  dsimp only
  rw [add_mul]
  exact add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_right (e.move_le hp)
      (show 0 ≤ 4*B by positivity)) h₁ (by positivity) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_right (e.rows_le u hτ)
      (show 0 ≤ 4/s.c₁^2*(8*B+4*B^2) by positivity)) h₂ (by positivity) (by positivity))

set_option maxHeartbeats 1500000 in
theorem test_le (hp : o.p = s.d.p) (u : Signing s w r) (hτ : s.τ ≤ 1)
    (hsmall : o.Prepared r.C ∧ r.c₁ = s.c₁)
    (hm : 400000*r.C/s.c₁^2 ≤ s.q.M)
    (hb : 100*nBar s C r.c₁ r.C a.K ≤ slack N z.D) :
    coeffN u o 200 C z.D a.K ≤ s.d.a*s.d.p/25 := by
  have ht : 1 < T N := by linarith only [e.hT]
  have hs := zero_lt_one.trans (slack_gt_one ht z.hd)
  have hₘ := zero_lt_one.trans_le s.q.hm
  have h₀ : 4000*r.C/s.c₁^2/o.M ≤ 1/100 := by
    rw [e.hM,div_le_iff₀ hₘ]
    simp only [div_eq_mul_inv] at hm ⊢
    linarith only [hm]
  have h₁ : nBar s C r.c₁ r.C a.K * (1/slack N z.D) ≤ 1/100 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hs]
    linarith only [hb]
  have ha : 0 < s.d.a := P.ha
  have hab := (mul_pos ha s.d.p_pos).le
  have h₂ := e.lift_small hp u hτ
  dsimp only at h₂
  rw [coeffN,Signing.Chosen.outsideWidth,ite_eq_left hsmall]
  rw [nBar] at h₁
  linarith only [hab,mul_le_mul_of_nonneg_left h₀ hab,mul_le_mul_of_nonneg_left h₁ hab,
    mul_le_mul_of_nonneg_left h₂ hab,mul_le_mul_of_nonneg_left (e.shift_small hp) hab,
    e.star_term,e.lower_term hp,e.frame_term hp]

end Stage
end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. One scalar threshold independent of the dimension, step, signs and test -/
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

open Signing.Chosen (payThreshold)

def qLimit (C c : ℝ) :=
  shiftBar C c*(1008*liftCoeff C c) + 1013*(2/c)*4 +
    250*(112000*signingConstant*Gauss.scalarConstant 1000*(2/c)^2)^2 +
    250*(massBar c)^2*(10*((2/c)^2*(8*C))) + 16*(2/c)

def nLimit (C c C' K : ℝ) :=
  wxBar C c c + shiftBar C c*(1008*liftCoeff C c) +
    1000*deltaBar c K*frameBar C c +
    16*(2/c)*((2/c)^2*(8*C)) + 2*C'

def fixedThreshold (C c C' μ A H K F : ℝ) :=
  max (payThreshold C c μ C' μ ((C/c)^2*(H+48*C)) (65*A) F)
  (max (100*nLimit C c C' K)
  (max (wxBar C c c)
  (max (signsBar c F)
  (max (weightBar (65*A))
  (max (xBar c (65*A) F) (qLimit C c))))))

def fixedRows (c A : ℝ) := 2 + weightBar (65*A) + 1152/c^2*(65*A)^2

variable {C' G' : ℝ}

include e
set_option maxHeartbeats 1500000 in
theorem prices (l : LateMarks.Levels w P C' μ G' r)
    (hp : o.p = s.d.p) (hA : 0 ≤ 65*A)
    (h₀ : C₁+C₂ ≤ C₀) (h₁ : 60 ≤ A₁) (h₂ : 11 ≤ C₀)
    (hτ : 4*(1+C'^2)*s.τ ≤ 1) (hτ' : 1/T N^2 ≤ C₁*s.τ)
    (hsmall : o.Prepared C')
    (hm : 400000*C'/s.c₁^2 ≤ s.q.M) (hr : fixedRows s.c₁ A ≤ R)
    (ht : fixedThreshold C s.c₁ C' μ A H a.K (reservedWeight a) ≤ slack N z.D) :
    StagePrices o a C μ A A₁ R H C₀ C₁ C₂ := by
  have ht₁ : 4*r.C^2*s.τ ≤ 1 := by
    rw [l.upper]
    exact (mul_le_mul_of_nonneg_right (by linarith : 4*C'^2 ≤ 4*(1+C'^2)) s.ht).trans hτ
  have ht₂ : s.τ ≤ 1 :=
    (le_mul_of_one_le_left s.ht (by linarith only [sq_nonneg C'] :
      1 ≤ 4*(1+C'^2))).trans hτ
  simp only [fixedThreshold,max_le_iff] at ht
  obtain ⟨hpay,hn,hw,hs,hrow,hx,hq⟩ := ht
  refine ⟨h₀,by linarith only [h₁],h₂,ht₁,ht₂,hτ',?_,?_,?_,?_⟩
  · rw [l.lower,l.upper,l.factor]
    exact hpay
  · intro u
    apply e.test_le hp u ht₂ ⟨by rw [l.upper]; exact hsmall,l.lower⟩ (by rw [l.upper]; exact hm)
    rw [l.lower,l.upper]
    exact hn
  · intro u
    apply e.signs u ht₂ hp hA _ hs hrow _ h₁
    · rw [l.lower]
      exact hw
    · rw [l.lower]
      exact hx
  · intro u
    apply e.potential u ht₂ hp hA _ hq
    · rw [coeffW,l.lower]
      exact hr
    · rw [l.lower]
      exact hw

end Stage
end Slicing.Paper.Correction.Dyadic.Tests
end
end
