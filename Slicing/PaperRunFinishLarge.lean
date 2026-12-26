module

public import Slicing.PaperFollowBad

@[expose] public section

/-! # §§7–9. Entering the late induction or stopping at its first input -/
noncomputable section
namespace Slicing.Paper.EarlyStep.FirstJoint
open Finset Signing Correction.Dyadic Tests
open scoped Classical
variable {f : Family} {ι : Type} {s : MaxInput f.n f.n f.k ι}
  {w : Move s.data} {C C' G ε Λ₀ A H ε' R B : ℝ}
  {P : Height.Params s.data} {b : RowWidths f.n}
  {a : EarlyStep P b ε G} {i : ℕ}
  {h₀ : a.one = false} {hl : s.q.now+1 = s.q.lateStart}
  (g : a.FirstJoint w h₀ hl)

structure EntryData (g : a.FirstJoint w h₀ hl) (i : ℕ) (Λ₀ C' A H ε' : ℝ) where
  x : SignedFace f
  fixed : a.face = univ \ x.fixed
  point : s.x = x.x
  rows : s.rows = x.rows s.target
  box : ∀ j ∈ a.face, |s.x j| + s.d.r/4 ≤ 1/10
  phase : PhaseTwoAt P Λ₀ i
  horizon : i+1 ≤ horizonTwo f.n
  start : L f.n^220 ≤ Λ₀
  mass : s.MassHistory (max (2*a.C) (256*a.C/s.c₁^2)) i
  budget : s.HasBudget
  birth : s.q.UnitBirths
  life : s.q.Lifetime s.rows
  recent : s.q.RecentDoubling
  time : (s.q.lateStart:ℝ) ≤ T f.n^2
  small : s.c₁ ≤ 3/4*Real.exp (-10)
  large : 42949672960 ≤ a.C
  base : s.Baseline a.C 1
  positive : 0 < s.cp
  width : 4/s.c₁ ≤ T f.n
  radial : Radial.smallCoeff s*T f.n ≤ 1/(2*(1+8*Real.pi))
  constants : LawConstants s (a.first w h₀ hl).o a.C (Radial.coeff a.C 1 P.cR) C'
  par : StageParameters s P b a.C C' 1 A H ε'
  W : par.W = 2
  scale : 1 ≤ par.δ*L f.n
  margin : Margin s b par.K
  early : 1 ≤ a.tune.δ*L f.n
  outgoing : a.outgoing = .lateTwo

variable (d : g.EntryData i Λ₀ C' A H ε')

theorem first_size
    (h : (d.x.fixed.card:ℝ)+g.y.J.card ≤ B*f.k/Paper.price f.n f.D)
    (hB : B*f.k/Paper.price f.n f.D < f.n) : g.y.J.card < a.face.card := by
  have h' : d.x.fixed.card + g.y.J.card < f.n := by exact_mod_cast h.trans_lt hB
  have he : a.face.card = f.n-d.x.fixed.card := by
    rw [d.fixed,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

theorem EntryData.wait (_d : g.EntryData i Λ₀ C' A H ε') :
    a.one = true → s.q.now+1+⌈150*T f.n⌉₊ ≤ s.q.lateStart := by simp [h₀]

set_option maxHeartbeats 3200000 in
theorem enter (o : OrderData f.n f.n f.k) (hR : 0 ≤ R) (hC : 3*R+4 ≤ C)
    (hx : Exit P w R) (hw : |b.ordinaryWidth .lateTwo 2| ≤ s.c₁/100)
    (hn : (d.x.fixed.card:ℝ)+g.y.J.card ≤ B*f.k/Paper.price f.n f.D)
    (hB : B*f.k/Paper.price f.n f.D < f.n)
    (hprod : ∀ z : a.Result w o d.phase.rates C, z.u.J = g.y.J →
       let t := z.liveInput d.wait
       1 ≤ t.q.B → t.q.p*t.q.B < (f.n:ℝ)^2) :
    f.TargetFace B s.c₁ ∨
      ∃ z : a.Result w o d.phase.rates C, z.u.J = g.y.J ∧
      ∃ u : LateNode f b Λ₀ a.C C' A H ε' s.c₁,
        u.i = i+1 ∧ u.s.q.p = (z.liveInput d.wait).q.p ∧
        u.s.q.B = (z.liveInput d.wait).q.B ∧ u.x.fixed = d.x.fixed ∪ z.u.J ∧
        u.p.s.q.now+1 = u.p.s.q.lateStart ∧
        u.s.d.Cf = s.d.Cf ∧ u.s.d.Ch = s.d.Ch ∧ u.s.q.M = s.q.M ∧
        u.s.τ = s.τ ∧ u.b.par.K = d.par.K ∧ u.b.par.l₀ = d.par.l₀ ∧ u.b.par.κ = d.par.κ ∧
        u.s.q.Cd = s.q.Cd ∧ u.s.cp = s.cp ∧ u.P.c = P.c ∧ u.P.cR = P.cR ∧ u.P.α = P.α ∧
        u.p.s.q.firstMass = s.q.firstMass ∧ u.p.s.q.p = s.q.p ∧
        u.p.s.q.B = s.q.B ∧ u.p.s.q.ordinaryMass u.p.s.rows = s.q.ordinaryMass s.rows ∧
        u.p.r.F₁ = (a.proposal w).F₁ ∧ u.V.mark = g.v.mark ∧
        u.b.par.δ = d.par.δ ∧ u.b.par.G = d.par.G ∧
        u.p.r.charged = (a.proposal w).charged ∧ u.p.o.a = 1/T f.n := by
  have hc : 1342177280 ≤ a.C := by linarith only [d.large]
  obtain ⟨z,hz,hβ,_,_,hlife,hr,hfits,hcap,_,hsub,hacross⟩ :=
    g.outputLive o d.phase.rates d.wait d.outgoing (g.first_size d hn hB) hR hC hx
      d.early d.life d.time d.small hc

  obtain ⟨x,hfixed,hx',hfree,hrows,_⟩ := z.face_step d.x d.fixed d.point d.rows
    (fun j hj => by linarith only [s.d.r_nn,d.box j hj])
  let t := z.liveInput d.wait
  rcases lt_or_ge t.q.B 1 with hb|hb
  · left
    refine MaxInput.late_stop (s:=t) x _ hrows hr hfits hcap hβ hb hw ?_
    rw [hfixed,hz]
    exact le_trans (by exact_mod_cast card_union_le d.x.fixed g.y.J) hn
  have hp := hprod z hz hb
  have hpl : t.q.throughPlateau = decide (i+1 ≤ plateauEnd f.n) :=
    (decide_eq_true (plateau_start d.mass hl).2).symm
  have hbox (j : Fin f.n) (hj : j ∈ z.survivingFace) : |t.x j| + t.d.r/4 ≤ 1/10 := by
    have h₁ : |t.x j| ≤ |s.x j| + s.d.r/8 := (z.next_point d.wait _ hj).2
    have h₂ : t.d.r ≤ s.d.r/2 := d.phase.half_radius
    linarith only [h₁,h₂,d.box j (mem_sdiff.mp hj).1]
  let u : LateNode f b Λ₀ a.C C' A H ε' s.c₁ := {
    ι := ι ⊕ ℝ
    κ := ι
    i := i+1
    s := t
    p := a.first w h₀ hl
    V := g.v
    P := z.params d.wait d.mass
    e := (z.exceptions d.wait d.early).live
    face := z.survivingFace
    b := g.state z d.wait hz d.mass hr d.constants d.start d.horizon d.positive d.width
      hp.le hb d.budget d.birth d.par d.W d.base d.radial d.early hcap hsub
    x := x
    fixed := hfree
    point := hx'.symm
    rows := hrows
    box := hbox
    width := d.W
    mass := z.mass d.wait d.mass d.phase h₀ rfl d.budget
    birth := z.live_births d.wait h₀ d.mass d.budget d.width d.constants.scale d.birth
    life := hlife
    time := d.time
    gap := rfl
    small := d.small
    large := d.large
    scale := d.scale
    margin := ⟨d.margin.old,d.margin.recent⟩
    price := hp
    plateau := hpl
    earlier := d.recent
    recent := z.u.live_recent (z.advance d.wait) rfl d.recent
    coeff := rfl
    across := hacross }
  exact Or.inr ⟨z,hz,u,rfl,rfl,rfl,hfixed,hl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Slicing.Paper.EarlyStep.FirstJoint
end
end

@[expose] public section

/-! # §§6–9. Transition from the last early input with the common constants -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Signing Tests
open scoped Classical
namespace Fixed.Model
variable {f : Family} {ι : Type} {s : MaxInput f.n f.n f.k ι}
  {w : Move s.data} {C G ε Λ₀ R B cR c α Cf Ch : ℝ}
  {P : Height.Params s.data} {b : RowWidths f.n}
  {a : EarlyStep P b ε G} {i : ℕ}
  {h₀ : a.one = false} {hl : s.q.now+1 = s.q.lateStart}
  {m : Model a.C s.c₁ cR c α Cf Ch ε} (g : a.FirstJoint w h₀ hl)

structure Before (a : EarlyStep P b ε G) (i : ℕ) (Λ₀ : ℝ) where
  x : SignedFace f
  fixed : a.face = univ \ x.fixed
  point : s.x = x.x
  rows : s.rows = x.rows s.target
  box : ∀ j ∈ a.face, |s.x j| + s.d.r/4 ≤ 1/10
  phase : PhaseTwoAt P Λ₀ i
  horizon : i+1 ≤ horizonTwo f.n
  start : L f.n^220 ≤ Λ₀
  mass : s.MassHistory (max (2*a.C) (256*a.C/s.c₁^2)) i
  budget : s.HasBudget
  birth : s.q.UnitBirths
  life : s.q.Lifetime s.rows
  recent : s.q.RecentDoubling
  time : (s.q.lateStart:ℝ) ≤ T f.n^2
  base : s.Baseline a.C 1
  outgoing : a.outgoing = .lateTwo

def entry (u : Before a i Λ₀) (h : m.Valid b.D s P) (r : m.Fits a.tune) :
    g.EntryData i Λ₀ m.C' m.A m.H ε where
  x := u.x
  fixed := u.fixed
  point := u.point
  rows := u.rows
  box := u.box
  phase := u.phase
  horizon := u.horizon
  start := u.start
  mass := u.mass
  budget := u.budget
  birth := u.birth
  life := u.life
  recent := u.recent
  time := u.time
  small := m.eligible.gap
  large := m.eligible.large
  base := u.base
  positive := h.cp.symm ▸ m.ppos
  width := (h.with_tuning r).sizes.width
  radial := (h.with_tuning r).smallCoeff
  constants := (h.with_tuning r).lawConstants rfl
  par := (h.with_tuning r).params
  W := rfl
  scale := (h.with_tuning r).sizes.delay
  margin := (h.with_tuning r).margin
  early := (h.with_tuning r).sizes.delay
  outgoing := u.outgoing

end Fixed.Model

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §11. Applying the dimension-independent choices at the start of the late induction -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset StageState Tests.Stage
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B C₀ C₂ cτ : ℝ}
    (a : LateNode f z Λ₀ C C' A H ε c₁)

def numerical (C₀ C₂ : ℝ) :=
  Numerics f.n z.D C C' c₁ a.s.q.M 1 a.s.d.Cf a.s.d.Ch A H ε a.s.q.Cd C₀ C₂
    a.b.par.K a.b.par.l₀ a.b.par.κ a.s.τ

theorem rates_of_numerics (h : a.numerical C₀ C₂) :
    a.Rates 60 (fixedRows c₁ A) 461 C₀ 1 C₂ := by
  have hs : Numerics f.n z.D C C' a.s.c₁ a.s.q.M 1 a.s.d.Cf a.s.d.Ch A H ε a.s.q.Cd C₀ C₂
      a.b.par.K a.b.par.l₀ a.b.par.κ a.s.τ := by rw [a.gap]; exact h
  have hf : a.Rates 60 (fixedRows a.s.c₁ A) 461 C₀ 1 C₂ :=
    ⟨Remaining.coefficients (b:=a.b) hs.2 hs.1.rows,hs.1⟩
  rw [a.gap] at hf
  exact hf

theorem numerical_of_scales
    (h : Allowed C c₁ a.s.q.M a.s.d.Cf a.s.d.Ch H ε)
    (hw : widthLimit c₁ a.b.par.K ≤ a.s.q.Cd)
    (h₀ : totalLimit C C' c₁ A H a.s.d.Cf a.s.d.Ch C₂ ≤ C₀)
    (hτ : 0 < cτ) (hτ' : cτ ≤ tauLimit C c₁ a.s.q.M) (ha : a.s.τ = tau f.n cτ)
    (ht : 1/cτ ≤ T f.n)
    (hs : slackLimit C C' c₁ a.s.q.M 1 A C₀ a.b.par.K a.b.par.l₀ a.b.par.κ ≤ slack f.n z.D) :
    a.numerical C₀ C₂ := by
  unfold numerical
  rw [ha]
  exact choose_rates h hw h₀ hτ hτ' a.s.q.tg ht hs

theorem finish_of_numerics (rates : a.numerical C₀ C₂)
    (h : a.Bounds C₀ B) (he : a.Exits C₀ C₂)
    (hw : |z.ordinaryWidth .lateTwo 2| ≤ c₁/100)
    (hB : B*f.k/Paper.price f.n f.D < f.n) : f.TargetFace B c₁ :=
  finish (a.rates_of_numerics rates) h he hw hB

end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §11. Uniform constants for the late induction -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Slicing.RealMove
open Motion.Driver (phiCoeff)
namespace Fixed.Model
variable {f : Family} {z : RowWidths f.n} {Λ₀ C c₁ cR c α Cf Ch ε K B : ℝ}
    {m : Model C c₁ cR c α Cf Ch ε} {a : LateNode f z Λ₀ C m.C' m.A m.H ε c₁}

theorem Valid.width {ι : Type*} {s : MaxInput f.n f.n f.k ι} {P : Height.Params s.data}
    (g : m.Valid z.D s P) :
    |z.ordinaryWidth .lateTwo 2| ≤ c₁/100 := by
  have hs : 4/c₁ ≤ slack f.n z.D := by
    have hh := g.dim
    simp only [limit,threshold,max_le_iff] at hh
    exact hh.2.2.1.2.2.2.2.1
  have ht : 1 < T f.n := by linarith only [s.q.ht]
  have hp := zero_lt_one.trans (slack_gt_one ht z.hd)
  have hs' := (div_le_iff₀' m.eligible.pos).mp hs
  have hr : 50 ≤ Real.sqrt (T f.n) :=
    Real.le_sqrt_of_sq_le ((by norm_num : (50:ℝ)^2 ≤ 10^6).trans
      (g.choices z.hd z.hj).sizes.hT)
  change |2*eta f.n z.D| ≤ c₁/100
  rw [abs_of_pos (mul_pos (by norm_num) (eta_pos ht z.hd)),eta,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul hs' hr (by norm_num) (by linarith only [hs'])]

theorem Valid.finish (g : m.Valid z.D a.s a.P)
    (hK : 100 ≤ K) (hr : 10^8*(Real.log K+1)*Real.sqrt cR ≤ 1)
    (hk : a.b.par.K = m.v.K) (hl : a.b.par.l₀ = m.v.l₀) (hu : a.b.par.κ = m.v.κ)
    (bounds : a.PrefixBounds m.C₀ B) (hB : B*f.k/Paper.price f.n f.D < f.n) :
    f.TargetFace B c₁ := by
  have hp : a.numerical m.C₀ (phiMax C) := by
    have h := g.prices
    rw [g.gap] at h
    unfold LateNode.numerical
    rw [hk,hl,hu]
    exact h
  have he : a.ExitBounds K (phiMax C) :=
    ⟨hK,by rw [g.cR_eq]; exact hr,g.exit.1,le_max_left _ _,
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) a.s.ht)
        a.s.T_pos.le).trans g.exit.2⟩
  exact LateNode.finish_valid (a.rates_of_numerics hp) bounds he.exits (g.width (f:=f) (z:=z)) hB

end Fixed.Model

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§6–11. The late induction from the last early preparation -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Signing Tests
open scoped Classical
namespace Fixed.Model
variable {f : Family} {ι : Type} {s : MaxInput f.n f.n f.k ι}
  {w : Move s.data} {C G ε Λ₀ R B cR c α Cf Ch : ℝ}
  {P : Height.Params s.data} {b : RowWidths f.n}
  {a : EarlyStep P b ε G} {i : ℕ}
  {h₀ : a.one = false} {hl : s.q.now+1 = s.q.lateStart}
  {m : Model a.C s.c₁ cR c α Cf Ch ε} (g : a.FirstJoint w h₀ hl)


variable (u : Before a i Λ₀) (h : m.Valid b.D s P) (r : m.Fits a.tune)

variable {o : OrderData f.n f.n f.k}
structure Entered (u : Before a i Λ₀) (m : Model a.C s.c₁ cR c α Cf Ch ε)
    (z : a.Result w o u.phase.rates C)
    (v : LateNode f b Λ₀ a.C m.C' m.A m.H ε s.c₁)
    (wait : a.one = true → s.q.now+1+⌈150*T f.n⌉₊ ≤ s.q.lateStart) : Prop where
  next : v.i = i+1
  price : v.s.q.p = (z.liveInput wait).q.p
  budget : v.s.q.B = (z.liveInput wait).q.B
  fixed : v.x.fixed = u.x.fixed ∪ z.u.J
  step : v.p.s.q.now+1 = v.p.s.q.lateStart
  first : v.p.s.q.firstMass = s.q.firstMass
  prior : v.p.s.q.p = s.q.p
  priorB : v.p.s.q.B = s.q.B
  ordinary : v.p.s.q.ordinaryMass v.p.s.rows = s.q.ordinaryMass s.rows
  frame : v.p.r.F₁ = (a.proposal w).F₁
  mark : v.V.mark = ((a.proposal w).X.card:ℝ)*a.perMark
  δ : v.b.par.δ = m.v.δ
  G_eq : v.b.par.G = level cR
  charged : v.p.r.charged = (a.proposal w).charged
  amount : v.p.o.a = 1/T f.n
  valid : m.Valid b.D v.s v.P
  K : v.b.par.K = m.v.K
  l₀ : v.b.par.l₀ = m.v.l₀
  κ : v.b.par.κ = m.v.κ

set_option maxHeartbeats 2000000 in
theorem enter (hR : 0 ≤ R) (hC : 3*R+4 ≤ C)
    (hx : EarlyStep.Exit P w R)
    (hn : (u.x.fixed.card:ℝ)+g.y.J.card ≤ B*f.k/Paper.price f.n f.D)
    (hB : B*f.k/Paper.price f.n f.D < f.n)
    (hprod : ∀ z : a.Result w o u.phase.rates C, z.u.J = g.y.J →
       let t := z.liveInput (entry g u h r).wait
       1 ≤ t.q.B → t.q.p*t.q.B < (f.n:ℝ)^2) :
    f.TargetFace B s.c₁ ∨
      ∃ z : a.Result w o u.phase.rates C, z.u.J = g.y.J ∧
      ∃ v : LateNode f b Λ₀ a.C m.C' m.A m.H ε s.c₁,
        Entered u m z v (entry g u h r).wait := by
  rcases g.enter (entry g u h r) o hR hC hx (h.width (f:=f) (z:=b)) hn hB hprod with
    hl | ⟨z,hz,v,hi,hp,hb,hx,hstep,cf,ch,M,τ,K,l₀,κ,Cd,cp,ce,re,ae,mass,prev,prevB,ord,frame,mark,δ,ge,charge,amount⟩
  · exact Or.inl hl
  refine Or.inr ⟨z,hz,v,hi,hp,hb,hx,hstep,mass,prev,prevB,ord,frame,mark.trans g.count,
    δ.trans r.δ,ge.trans (congrArg level h.cR_eq),charge,amount,?_,K.trans r.K,l₀.trans r.l₀,κ.trans r.κ⟩
  exact ⟨h.dim,v.gap,re.trans h.cR_eq,ce.trans h.c_eq,ae.trans h.a_eq,
    M.trans h.mass,Cd.trans h.growth,cp.trans h.cp,τ.trans h.τ,cf.trans h.cf,ch.trans h.ch⟩

end Fixed.Model

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §11. It remains to bound the coordinate and budget sums on realized prefixes -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Signing Tests
open scoped Classical
namespace Fixed.Model
variable {f : Family} {ι : Type} {s : MaxInput f.n f.n f.k ι}
  {w : Move s.data} {C G ε Λ₀ R B cR c α Cf Ch : ℝ}
  {P : Height.Params s.data} {b : RowWidths f.n}
  {a : EarlyStep P b ε G} {i : ℕ}
  {h₀ : a.one = false} {hl : s.q.now+1 = s.q.lateStart}
  {m : Model a.C s.c₁ cR c α Cf Ch ε} (g : a.FirstJoint w h₀ hl)


variable (u : Before a i Λ₀) (h : m.Valid b.D s P) (r : m.Fits a.tune)

variable {o : OrderData f.n f.n f.k}

set_option maxHeartbeats 2000000 in
theorem finish_early {K : ℝ} (hK : 100 ≤ K)
    (hr : 10^8*(Real.log K+1)*Real.sqrt cR ≤ 1) (hK' : 1+4*a.C ≤ K)
    (hL : K ≤ L f.n) (hC : 24583 ≤ C)
    (hn : (u.x.fixed.card:ℝ)+g.y.J.card ≤ B*f.k/Paper.price f.n f.D)
    (hB : B*f.k/Paper.price f.n f.D < f.n)
    (hprod : ∀ z : a.Result w o u.phase.rates C, z.u.J = g.y.J →
       let t := z.liveInput (entry g u h r).wait
       1 ≤ t.q.B → t.q.p*t.q.B < (f.n:ℝ)^2)
    (hprefix : ∀ z : a.Result w o u.phase.rates C, z.u.J = g.y.J →
      ∀ v : LateNode f b Λ₀ a.C m.C' m.A m.H ε s.c₁,
        Entered u m z v (entry g u h r).wait → v.PrefixBounds m.C₀ B) :
    f.TargetFace B s.c₁ := by
  let i₀ : Fin f.n := ⟨0,f.pos.trans_le f.le⟩
  have hx := a.exit i₀ hK (by rw [h.cR_eq]; exact hr) hK' (s.hL.symm ▸ hL) w
  rcases enter g u h r (by norm_num : (0:ℝ) ≤ 8193) (by linarith only [hC]) hx hn hB hprod with h₀ | ⟨z,hz,v,d⟩
  · exact h₀
  exact d.valid.finish hK hr d.K d.l₀ d.κ (hprefix z hz v d) hB

end Fixed.Model


end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §13. At the first late deletion the input inequalities still suffice. -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Finset Signing EarlyStep
open scoped Classical
variable {f : Family} {b : RowWidths f.n} {i j : ℕ} {second : Bool}
variable {d : Setup f b}

open Correction.Dyadic

def firstFactor (A C c M cw ce : ℝ) :=
  6*A + 4*(2*A*(cw*ce)^2 + 100000*(max 1 C)^2*(6000000*massK C c*M^2))

def entryFactor (A C c M cw ce : ℝ) :=
  firstFactor A C c M cw ce + 4*A

theorem first_ge {A C c M cw ce : ℝ} (ha : 0 < A) (hc : 0 < C) :
    6*A ≤ firstFactor A C c M cw ce := by
  have hm : 0 ≤ massK C c := le_max_of_le_left (by positivity)
  unfold firstFactor
  exact le_add_of_nonneg_right (by positivity)

namespace Two
variable {u : Node d 2} (h : Two u i) (hi : i+1 = earlyEnd f.n)
   {w : Move u.s.data}
include h

def beforeData : Fixed.Model.Before u.a i (f.lastPrice b.J) where
  x := u.x
  fixed := u.fixed
  point := u.point
  rows := u.rows
  box := u.radius_bound le_rfl
  phase := h.phase
  horizon := Nat.le_trans h.index d.cal.horizon
  start := d.cal.last_ge
  mass := h.mass
  budget := u.budget
  birth := h.births
  life := u.life
  recent := by
    have ho := d.cal.old
    exact fun l hl hn => h.past l hl (hn.trans (Nat.add_le_add_left (by omega) _))
  time := h.ready.time
  base := h.baseline
  outgoing := h.stage.trans (ite_eq_left hi)

include hi

theorem entry_count (g : u.a.FirstJoint w h.second (h.boundary hi)) :
    ((u.x.fixed.card:ℝ)+g.y.J.card)*Paper.price f.n b.D^2 ≤
      firstFactor d.A d.p.C d.p.c₁ d.p.M b.cw b.ce*scale u.s := by
  have ht := u.s.q.tp
  have hl := zero_lt_one.trans_le f.large
  have hs := scale_nn u.s
  have hp := Paper.price_pos hl (by linarith only [f.logs]) b.hd
  have ha := d.pos
  have h₀ := g.entry_bound d.power (u.a.bound.trans u.a.big)
  rw [g.count] at h₀
  have h₁ := h.frame_mark w
  have h₂ := u.within.pins (zero_le_one.trans u.a.factor_ge) ha.le
  have h₃ := u.within.mass (zero_le_one.trans u.a.factor_ge) ha.le (Nat.cast_nonneg _)
  have hm : L f.n*u.s.q.ordinaryMass u.s.rows*Paper.price f.n b.D^2 ≤
      2*d.A*(b.cw*b.ce)^2*scale u.s := by
    have hh := LateNode.Prefix.old_price hl (by linarith only [f.logs]) b.hd
    have hh' := mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ 2*d.A*(b.cw*b.ce)^2*scale u.s)
    linarith only [hh',mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ L f.n*Paper.price f.n b.D^2)]
  have he : 100000*(max 1 u.a.C)^2*(u.s.q.firstMass + (u.a.proposal w).charged) /
      (T f.n*Paper.price f.n b.D^2)*Paper.price f.n b.D^2 ≤
      100000*(max 1 u.a.C)^2*(6000000*massK u.a.C u.s.c₁*u.s.q.M^2)*scale u.s := by
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.charge w) (by positivity)) (by positivity))
      (sq_nonneg _)).trans_eq ?_
    field_simp
  rw [← u.frame,← u.gap,← u.M]
  unfold firstFactor
  linarith only [h₁,h₂,hm,he,mul_le_mul_of_nonneg_right h₀ (sq_nonneg (Paper.price f.n b.D))]

theorem entry_size (g : u.a.FirstJoint w h.second (h.boundary hi)) {B : ℝ}
    (hB : firstFactor d.A d.p.C d.p.c₁ d.p.M b.cw b.ce*capacity d.p.C₀ b.J ≤ B) :
    (u.x.fixed.card:ℝ)+g.y.J.card ≤ B*f.k/Paper.price f.n f.D := by
  have hc : 0 < d.p.C := by linarith only [d.frame]
  have ha := d.pos
  have hh := (h.entry_count hi g).trans (mul_le_mul_of_nonneg_left h.overall
    ((by positivity : 0 ≤ 6*d.A).trans (first_ge ha hc)))
  rw [congrArg (Paper.price f.n) d.p.dimension] at hh
  have hp := d.p.positive
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_right _ hp
  change ((u.x.fixed.card:ℝ)+g.y.J.card)*f.initialPrice^2 ≤ _ at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (f.k:ℝ)*f.initialPrice)]

end Two
end Slicing.Paper.Run
end
end

@[expose] public section

/-! # §13. The data at the first late input, with constants independent of dimension -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Finset Signing EarlyStep
open scoped Classical
variable {f : Family} {b : RowWidths f.n} {i j : ℕ} {second : Bool}
variable {d : Setup f b}
open Correction.Dyadic Fixed
variable {C c₁ cR c α Cf Ch ε B A : ℝ}

def firstWeight (C c M : ℝ) := 6000000*massK C c*M^2

structure Entry (m : Model C c₁ cR c α Cf Ch ε)
    (v : LateNode f b (f.lastPrice b.J) C m.C' m.A m.H ε c₁) (D₀ D₁ A : ℝ) : Prop where
  valid : m.Valid b.D v.s v.P
  K : v.b.par.K = m.v.K
  l₀ : v.b.par.l₀ = m.v.l₀
  κ : v.b.par.κ = m.v.κ
  δ : v.b.par.δ = m.v.δ
  G : v.b.par.G = level cR
  step : v.p.s.q.now+1 = v.p.s.q.lateStart
  index : v.i = earlyEnd f.n
  prior : v.p.s.q.p*v.p.s.q.B ≤ v.s.q.p*v.s.q.B
  first : v.p.s.q.firstMass ≤ firstWeight C c₁ m.M*T f.n*(v.s.q.p*v.s.q.B)
  full : v.p.s.q.firstMass+v.p.r.charged ≤ T f.n*(firstWeight C c₁ m.M*(v.s.q.p*v.s.q.B))
  offered : LateNode.Prefix.firstBill v ≤ firstWeight C c₁ m.M*(v.s.q.p*v.s.q.B)
  mass : v.p.s.q.ordinaryMass v.p.s.rows ≤ 2*A*(b.cw*b.ce)^2*T f.n^2*(v.s.q.p*v.s.q.B)
  product : v.s.q.p*v.s.q.B ≤ D₀*(f.k*f.initialPrice)
  count : (v.x.fixed.card:ℝ)+v.previous.initialCuts+v.V.mark ≤ D₁*(f.k/f.initialPrice)

namespace Setup
variable (d : Setup f b)
def D₀ := capacity d.p.C₀ b.J
def D₁ := entryFactor d.A d.p.C d.p.c₁ d.p.M b.cw b.ce*d.D₀

theorem first_le : firstFactor d.A d.p.C d.p.c₁ d.p.M b.cw b.ce*capacity d.p.C₀ b.J ≤ d.D₁ := by
  have ha := d.pos
  have hc := zero_le_one.trans (cap_ge d.number b.hj)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hc
end Setup

namespace Two
variable {u : Node d 2} (h : Two u i) (hi : i+1 = earlyEnd f.n)
    {w : Move u.s.data} (g : u.a.FirstJoint w h.second (h.boundary hi))
    {z : u.a.Result w u.order h.phase.rates d.p.C₀}
    {wait : u.a.one = true → u.s.q.now+1+⌈150*T f.n⌉₊ ≤ u.s.q.lateStart}
    {m : Model u.a.C u.s.c₁ cR c α Cf Ch d.p.ε}
    {v : LateNode f b (f.lastPrice b.J) u.a.C m.C' m.A m.H d.p.ε u.s.c₁}

include h in
theorem output (z : u.a.Result w u.order h.phase.rates d.p.C₀)
    (wait : u.a.one = true → u.s.q.now+1+⌈150*T f.n⌉₊ ≤ u.s.q.lateStart) :
    (z.liveInput wait).q.p*(z.liveInput wait).q.B ≤ d.D₀*(f.k*f.initialPrice) := by
  have ht := u.step_limit z h.budget
  rw [h.phase.amount,← sum_range_succ] at ht
  change scale (z.nextInput wait) ≤ _
  rw [scale,z.next_budget,show (z.nextInput wait).q.p = 2*u.s.q.p from z.u.groups_price _]
  exact ht.trans (d.overall le_rfl (d.cal.two_sum h.index))

set_option maxHeartbeats 1800000 in
theorem entered (valid : m.Valid b.D u.s u.P) (hz : z.u.J = g.y.J)
    (e : Model.Entered (h.beforeData hi) m z v wait) : Entry m v d.D₀ d.D₁ d.A := by
  have hs : scale u.s ≤ v.s.q.p*v.s.q.B := by
    rw [e.price,e.budget]; exact z.next_product wait
  have hn := scale_nn u.s
  have ha := d.pos
  have ht := u.s.q.tp
  have hk : 0 ≤ massK u.a.C u.s.c₁ := le_max_of_le_left
    (mul_nonneg (by norm_num) u.a.rows.constants.2.le)
  have hp : 0 < f.initialPrice := d.p.positive
  have hm : u.s.q.M = m.M := valid.mass
  have hw : 0 ≤ firstWeight u.a.C u.s.c₁ m.M := by unfold firstWeight; positivity
  refine ⟨e.valid,e.K,e.l₀,e.κ,e.δ,e.G_eq,e.step,e.next.trans hi,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [e.prior,e.priorB]; exact hs
  · rw [e.first]
    refine h.first_mass.trans (mul_le_mul ?_ hs hn (by positivity))
    rw [hm,firstWeight]
    gcongr
    norm_num
  · rw [e.first,e.charged]
    refine (h.charge w).trans ?_
    rw [hm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hw) ht.le)
    exact le_of_eq (by unfold firstWeight; ring)
  · have h₁ := v.p.r.proposed_mass_bound v.p.phase v.p.late v.p.pos v.p.plateau
    rw [e.first,e.charged] at h₁
    unfold LateNode.Prefix.firstBill
    rw [e.amount]
    have hb : v.p.o.proposedMass ≤ firstWeight u.a.C u.s.c₁ m.M*T f.n*scale u.s := by
      rw [← hm]
      exact h₁.trans (h.charge w)
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1/T f.n)).trans
      (le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left hs hw))
  · rw [e.ordinary]
    refine (u.within.mass (zero_le_one.trans u.a.factor_ge) ha.le (Nat.cast_nonneg _)).trans ?_
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  · rw [e.price,e.budget]; exact h.output z wait
  have hc : (v.x.fixed.card:ℝ) ≤ u.x.fixed.card + (g.y.J.card:ℝ) := by
    rw [← hz]
    exact u.card z v.x e.fixed
  have h₁ := (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (h.entry_count hi g)
  have h₂ : (v.previous.initialCuts+v.V.mark)*Paper.price f.n b.D^2 ≤ 4*d.A*scale u.s := by
    change (((univ \ v.p.r.F₁).card:ℝ)+v.V.mark)*_ ≤ _
    rw [e.frame,e.mark]
    exact h.frame_mark w
  have h₃ := add_le_add h₁ h₂
  rw [← add_mul,← add_mul,congrArg (Paper.price f.n) d.p.dimension] at h₃
  have hC : 0 < d.p.C := by linarith only [d.frame]
  have hu := h₃.trans (mul_le_mul_of_nonneg_left h.overall
    (add_nonneg ((by positivity : 0 ≤ 6*d.A).trans (first_ge ha hC)) (by positivity)))
  rw [add_assoc]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  exact hu.trans_eq (by change _ = _ * _ * f.initialPrice^2; unfold Setup.D₁ Setup.D₀ entryFactor; field_simp)

end Two
end Slicing.Paper.Run
end
end

@[expose] public section

/-! # §§13–15. The fixed probe and signing rates at the first late input -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run.Entry
open Correction.Dyadic Correction.Dyadic.Fixed
variable {f : Family} {b : RowWidths f.n}
    {C c₁ cR c α Cf Ch ε A D₀ D₁ K₀ : ℝ} {m : Model C c₁ cR c α Cf Ch ε}
    {a : LateNode f b (f.lastPrice b.J) C m.C' m.A m.H ε c₁} (e : Entry m a D₀ D₁ A)
include e

theorem start : a.s.q.now = a.s.q.lateStart := by
  obtain ⟨w⟩ := a.s.exists_move
  obtain ⟨y⟩ := a.bundle w
  obtain ⟨x⟩ := a.across (a.b.nextPrep y.l) rfl
  exact x.next.trans (e.step.trans x.late.symm)

theorem probe (hK : 100 ≤ K₀) (hr : 10^8*(Real.log K₀+1)*Real.sqrt cR ≤ 1) :
    a.ProbeBounds K₀ (phiMax C) :=
  ⟨hK,by rw [e.valid.cR_eq]; exact hr,e.valid.exit.1,le_max_right _ _,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) a.s.ht)
      a.s.T_pos.le).trans e.valid.exit.2⟩

theorem rates : a.Rates 60 (Tests.Stage.fixedRows c₁ m.A) 461 m.C₀ 1 (phiMax C) := by
  apply a.rates_of_numerics
  have h := e.valid.prices
  rw [e.valid.gap] at h
  unfold LateNode.numerical
  rw [e.K,e.l₀,e.κ]
  exact h

theorem follows (hK : 100 ≤ K₀) (hr : 10^8*(Real.log K₀+1)*Real.sqrt cR ≤ 1) :
    LateNode.Prefix.Follows a m.C₀ (LateNode.endpointFactor C m.C' c₁ m.v.K) := by
  intro b t v w y q hq
  have ht := e.valid.follow
  rw [← e.K]
  exact t.endpoints y q e.start (e.probe hK hr) e.rates ht.1 (by rw [e.K]; exact ht.2) v hq

end Slicing.Paper.Run.Entry
end
end

@[expose] public section

/-! # §15. Update the squared mass for an old proposal, counting failed proposals as zero -/
noncomputable section
namespace Slicing.Paper.OldBound
open Finset Matrix Outgoing Slicing.Manuscript
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {j : Fin k} {I : Finset (Fin n)} {C μ : ℝ}

def slope (Cd c₁ : ℝ) := Cd^2 + 1 + 2*(2/c₁) + 8*signingConstant*(2/c₁)

def error (c₁ M : ℝ) := 8*signingConstant*(2/c₁) + 4*(2/c₁)^2*(5*83000*M)

theorem slope_nn {c₁ : ℝ} (hc : 0 < c₁) (Cd : ℝ) : 0 ≤ slope Cd c₁ := by
  have := signingConstant_pos
  unfold slope
  positivity

theorem error_nn {c₁ M : ℝ} (hc : 0 < c₁) (hm : 0 ≤ M) : 0 ≤ error c₁ M := by
  have := signingConstant_pos
  unfold error
  positivity

theorem old_sq (q : Groups N k ι) {x : ℝ} (h : |x| ≤ (growth N q.Cd-1)/4) :
    8*x^2 ≤ q.Cd^2/L N := by
  have hl := zero_lt_one.trans_le q.hl
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,growth,add_sub_cancel_left,div_pow,mul_pow,width_sq hl] at h₁
  rw [← mul_div_assoc,mul_one] at h₁
  linarith only [h₁,sq_nonneg x]

theorem reserved_square {x z u : ℝ} (hl : 0 < L N) (_hu : 0 ≤ u)
    (hx : |x| ≤ u*(2*oldWidth N*|z|)) :
    L N*x^2 ≤ 4*u^2*z^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,mul_pow,mul_pow,mul_pow,width_sq hl,sq_abs] at h
  exact (mul_le_mul_of_nonneg_left h hl.le).trans_eq (by field_simp; ring)

theorem update_scalar {x b g e z d P u Cd l y : ℝ}
    (hl : 0 < l) (hu : 0 ≤ u) (hd : 0 ≤ d) (hp : d ≤ P)
    (hb : |b| ≤ 1/4) (hg : |g| ≤ u/l) (he : l*e^2 ≤ 4*u^2*z^2)
    (hx : x = b+e+g)
    (hy : y = 0 ∨ (y = d/(1+x)^2 ∧ |x| ≤ 1/4 ∧ 8*x^2 ≤ Cd^2/l)) :
    y ≤ (1+(Cd^2+1+2*u)/l)*d - 2*(d*b) + 4*u^2*P*z^2 := by
  have hn := hd.trans hp
  rcases hy with rfl|⟨hy,hx',hx''⟩
  · exact add_nonneg (sub_nonneg.mpr (by
      have h₁ : 2*b ≤ 1 := by linarith only [(abs_le.mp hb).2]
      have h₂ : 1 ≤ 1+(Cd^2+1+2*u)/l := le_add_of_nonneg_right (by positivity)
      linarith only [mul_le_mul_of_nonneg_right (h₁.trans h₂) hd])) (by positivity)
  have ha : d/(1+x)^2 ≤ d*(1-2*x+8*x^2) := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (inverse_square x hx') hd
  have hz := young (x:=e) hd hp hl
  rw [hy]
  simp only [div_eq_mul_inv] at *
  linarith only [ha,hz,mul_le_mul_of_nonneg_left he hn,
    mul_le_mul_of_nonneg_left (neg_abs_le e) hd,
    mul_le_mul_of_nonneg_left hx'' hd,mul_le_mul_of_nonneg_left
      ((neg_le_abs g).trans hg) hd,congrArg (fun t => d*t) hx]

theorem restricted (u : Signing s w r) (hs : u.Surviving)
    (hj : j ∈ u.ordinary) (hk : j ∈ oldKept r) :
    ∑ i, (u.restricted.c j i)^2 = oldAfter s u.J j / (1+u.delta j/w.g j)^2 := by
  rw [oldAfter,sum_div]
  have hzero i (_ : i ∈ univ) (hi : i ∉ univ \ u.J) : (u.restricted.c j i)^2 = 0 := by
    have hi : i ∈ u.J := by simpa using hi
    have hv : u.restricted.v j i = 0 := ite_eq_left hi
    simp [RowData.c,hv]
  rw [← sum_subset (subset_univ (univ \ u.J)) hzero]
  apply sum_congr rfl
  intro i hi
  have hρ := (hs.1 j).ne'
  obtain ⟨hk,ho⟩ := mem_filter.mp hk
  change (onFace (s.d.v j) u.J i / (u.nextTarget j / u.ρ j))^2 = _
  rw [onFace,ite_eq_right (mem_sdiff.mp hi).2,
    ← show u.ρ j = massFree (s.d.v j) u.J from rfl,div_div_div_cancel_right₀ hρ,
    (u.old_ratio hj hk ho).1,← div_div,div_pow]
  rfl

end Slicing.Paper.OldBound
end
end

@[expose] public section

/-! # §15. The contribution of one signed old list to the remaining mass -/
noncomputable section
namespace Slicing.Paper.OldBound
open Finset Matrix LateSign LiftEnergy Reserved Lift Outgoing Correction.Dyadic
open Correction.Dyadic.Tests
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n k : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Correction.Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ}
  {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
  (c : input.Choice) (g : Stored h v a old input)

def part (s : MaxInput N n k ι) (w : Move s.data) (j : Fin k) (x : Fin n → ℝ) :=
  (s.inUnits w j)⁻¹ * (s.rows.c j ⬝ᵥ x)

def out (u : Signing s w r) (j : Fin k) :=
  if j ∈ u.ordinary then ∑ i, (u.restricted.c j i)^2 else 0

theorem out_nn (u : Signing s w r) (j : Fin k) : 0 ≤ out u j := by
  unfold out
  split
  · exact sum_nonneg fun _ _ => sq_nonneg _
  exact le_rfl

theorem split (j) (ho : j ∈ s.q.ordinary) :
    c.signing.delta j / w.g j = part s w j c.ξ + part s w j c.ζ + part s w j c.G := by
  have ht : 0 < s.target j := (q.hr.ordinary_target ho).1
  have hd : c.signing.delta j = s.d.v j ⬝ᵥ c.ξ + s.d.v j ⬝ᵥ c.ζ + s.d.v j ⬝ᵥ c.G := c.delta j
  have units (x : Fin n → ℝ) : s.d.v j ⬝ᵥ x / s.target j = s.rows.c j ⬝ᵥ x := by
    simp only [RowData.c,MaxInput.rows,dotProduct,div_mul_eq_mul_div,← sum_div]
  rw [hd,part,part,part,←mul_add,←mul_add,←units,←units,←units,←add_div,←add_div,
    ←div_eq_inv_mul,MaxInput.inUnits,div_div_div_cancel_right₀ ht.ne']

include g
theorem mean_small (j) (hn : j ∈ s.nonfalls w) : |part s w j c.G| ≤ (2/s.c₁)/L N := by
  have ht := tolerance_pos o.lp
  have hc := q.hr.constants.1
  have hg : s.rows.c j = (6*tolerance N) • input.U j := by
    rw [g.U j (mem_filter.mp hn).1]; exact gaussian_row s j
  have hu : |s.rows.c j ⬝ᵥ c.G| ≤ tolerance N := by
    rw [hg,smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (show 0 < 6*tolerance N by positivity)]
    exact (mul_le_mul_of_nonneg_left (c.gaussian j) (by positivity)).trans_eq (by ring)
  have hle : tolerance N ≤ 1/L N := by
    rw [one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le o.hl (by norm_num : (-9/5:ℝ) ≤ -1)
  rw [part,abs_mul,← mul_one_div]
  exact mul_le_mul (unit_inv q.hr hn) (hu.trans hle) (abs_nonneg _) (by positivity)

theorem parts_small (ha : FaceRows o K old w r) (hc : Margin s z a.K)
    (j) (hk : j ∈ oldKept r) (hj : j ∉ o.recent) :
    |part s w j c.ξ| ≤ 1/4 ∧
    L N * (part s w j c.ζ)^2 ≤ 4*(2/s.c₁)^2 * (∑ l, (input.Z l j ⬝ᵥ c.ζ)^2) := by
  have hn := c.signing.keep_nonfall (mem_filter.mp hk).1
  have ho := (mem_filter.mp hn).1
  have hx := (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hk).1).1).2
  obtain ⟨i,l,x,hx',hy,hb⟩ := g.sizes ha.agree ho (ha.older j (mem_sdiff.mpr ⟨ho,hx⟩))
  rw [rowWidth,ite_eq_right hj] at hb
  have hp := q.hr.constants.1
  have hu := unit_inv q.hr hn
  have hw := oldWidth_pos o.lp
  have ht := tolerance_pos o.lp
  have hk' := a.hK
  have hs := signingConstant_pos
  constructor
  · rw [part,abs_mul,hx',smul_dotProduct,smul_eq_mul,abs_mul]
    refine (mul_le_mul hu (mul_le_mul hb (c.auxiliary i) (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans (le_trans ?_ (hc.old.trans ?_))
    · exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hk'.le) (by positivity)).trans
        (le_add_of_nonneg_right ht.le)) (by positivity)
    · linarith only [s.q.grow_le]
  · refine le_trans (reserved_square (z:=input.Z l j ⬝ᵥ c.ζ) o.lp
      (show 0 ≤ 2/s.c₁ by positivity) ?_) ?_
    · rw [part,abs_mul,hy,smul_dotProduct,smul_eq_mul,abs_mul]
      exact mul_le_mul hu (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
        (by positivity) (by positivity)
    · exact mul_le_mul_of_nonneg_left
        (single_le_sum (f:=fun m => (input.Z m j ⬝ᵥ c.ζ)^2)
          (fun _ _ => sq_nonneg _) (mem_univ l)) (by positivity)

theorem row (ha : FaceRows o K old w r) (hc : Margin s z a.K)
    (hs : c.signing.Surviving) (he : c.signing.OldError)
    (j) (hk : j ∈ oldKept r) (hj : j ∉ o.recent) :
    out c.signing j ≤ (1+(s.q.Cd^2+1+2*(2/s.c₁))/L N)*oldAfter s I j -
      2*(oldAfter s I j * part s w j c.ξ) +
      4*(2/s.c₁)^2*(C*s.q.p/L N^20)*(∑ l, (input.Z l j ⬝ᵥ c.ζ)^2) := by
  obtain ⟨hξ,hζ⟩ := parts_small c g ha hc j hk hj
  have hn := c.signing.keep_nonfall (mem_filter.mp hk).1
  have hp := q.hr.constants.1
  let Z := ∑ l, (input.Z l j ⬝ᵥ c.ζ)^2
  have hZ : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  have hζ' : L N * (part s w j c.ζ)^2 ≤ 4*(2/s.c₁)^2 * (Real.sqrt Z)^2 := by
    rw [Real.sq_sqrt hZ]; exact hζ
  refine (update_scalar (Cd:=s.q.Cd) (y:=out c.signing j) o.lp (by positivity)
    after_nn (after_bound (I:=I) q.hr hk) hξ (mean_small c g j hn) hζ'
    (split c j (mem_filter.mp hn).1) ?_).trans_eq (by rw [Real.sq_sqrt hZ])
  by_cases hu : j ∈ c.signing.ordinary
  · rw [out,ite_eq_left hu]
    obtain ⟨hk',ho⟩ := mem_filter.mp hk
    exact Or.inr ⟨restricted c.signing hs hu hk,c.signing.success_rel hu,
      old_sq s.q (he j hu hk' ho)⟩
  exact Or.inl (ite_eq_right hu)

end Slicing.Paper.OldBound
end
end

@[expose] public section

/-! # §15. Account for old columns removed from the face and for new entries -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation
open Finset OldBound
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} (p : Preparation N n k ι)
    {D : ℝ} {hD : 1 < D}

def oldPart (F : Finset (Fin n)) := ∑ j ∈ p.old, onSq p.o F j

theorem old_nn (F : Finset (Fin n)) : 0 ≤ p.oldPart F :=
  sum_nonneg fun _ _ => onSq_nn _ _ _

theorem old_split (F : Finset (Fin n)) :
    p.oldPart F = (∑ j ∈ entry p.r, onSq p.o F j) +
      ∑ j ∈ oldKept p.r, onSq p.o F j := by
  have hs : oldKept p.r ⊆ p.old := by
    intro j hj
    obtain ⟨hk,ho⟩ := mem_filter.mp hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,Signing.kept_old_not_recent hk ho⟩
  have he : entry p.r = p.old \ oldKept p.r := by
    ext j
    rw [entry,oldKept,mem_filter,mem_sdiff (a:=j) (s:=p.old),mem_filter]
    rfl
  rw [he,sum_sdiff hs]; rfl

theorem prepared_sq (K : Finset (Fin n)) (hK : K ⊆ p.r.F₁) (j : Fin k) :
    onSq p.o K j = ∑ i ∈ K, (p.s.d.v j i/p.r.target j)^2 := by
  apply sum_congr rfl
  intro i hi
  change (p.r.preparedRow j i)^2 = _
  rw [Proposal.preparedRow,ite_eq_left (hK hi)]
  rfl

theorem old_input : p.oldPart p.r.F₁ ≤ p.s.q.ordinaryMass p.s.rows := by
  refine le_trans ?_ p.r.keep_mass
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg p.r.old_keep
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  exact sum_le_sum fun j _ => (p.prepared_sq _ (Subset.refl _) j).le

theorem old_remaining (K : Finset (Fin n)) (hK : K ⊆ p.r.F₁) :
    remaining p.o K ≤ p.s.q.ordinaryMass p.s.rows := by
  have hs : lowSet p.o ⊆ p.r.keep := by
    intro j hj
    obtain ⟨i,_,_,hr,_⟩ := low_label p.r p.phase p.pos p.plateau hj
    exact (mem_inter.mp hr).2
  refine le_trans ?_ p.r.keep_mass
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  refine sum_le_sum fun j _ => le_trans (p.prepared_sq K hK j).le ?_
  exact sum_le_sum_of_subset_of_nonneg hK (fun _ _ _ => sq_nonneg _)

theorem old_kept_eq (K : Finset (Fin n)) (hK : K ⊆ p.r.F₁) {j}
    (hj : j ∈ oldKept p.r) :
    onSq p.o K j = ∑ i ∈ K, (p.s.rows.c j i)^2 := by
  obtain ⟨hk,ho⟩ := mem_filter.mp hj
  rw [p.prepared_sq _ hK,Proposal.target,ite_eq_right (mem_sdiff.mp hk).2,ite_eq_left ho]
  rfl

theorem old_keep_mass :
    ∑ j ∈ oldKept p.r, onSq p.o p.r.F₁ j ≤ mass p.s := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (OldBound.sub (r:=p.r))
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  refine sum_le_sum fun j hj => ?_
  rw [p.old_kept_eq _ (Subset.refl _) hj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

variable {p} {V : p.WithMarks hD} {p' : Preparation N n k κ}
  (x : JointAcross V p') (V' : p'.WithMarks hD)

theorem WithMarks.old_identity (V : p.WithMarks hD) :
    listSq p.o p.r.F₁ V.K p.old + p.oldPart V.K = p.oldPart p.r.F₁ := by
  rw [listSq,oldPart,oldPart,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_sdiff V.sub

include x in
theorem JointAcross.old_input :
    listSq p'.o p'.r.F₁ V'.K p'.old + p'.oldPart V'.K + remaining p'.o V'.K ≤
      mass p'.s + remaining p.o V.K + 2*max 1 p.r.C*(p.o.p*p.o.Q) := by
  have hr : remaining p'.o V'.K ≤ remaining p'.o p'.r.F₁ :=
    sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg V'.sub (fun _ _ _ => sq_nonneg _)
  rw [V'.old_identity,p'.old_split]
  linarith only [hr,x.enter,p'.old_keep_mass]

include x in
theorem JointAcross.old_start (hage : ∀ j ∈ p'.s.q.oldRows, j ∉ p.o.recent) :
    mass p'.s ≤ 4*p.oldPart V.K := by
  have hs : p'.s.q.oldRows ⊆ p.old := by
    intro j hj
    have ho := x.rows (p'.s.q.oldRows_subset hj)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(x.u.mem_ordinary.mp ho).1⟩,hage j hj⟩
  rw [oldPart,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => mul_nonneg (by norm_num) (onSq_nn _ _ _)))
  refine sum_le_sum fun j hj => ?_
  have ho := p'.s.q.oldRows_subset hj
  obtain ⟨b,hb,hb',_⟩ := x.u.successful_multiple V.sub (x.rows ho)
    (x.pos j) (x.coeff j) (x.target j ho)
  have h₂ : b^2 ≤ 4 := by
    simpa only [sq_abs,show (2:ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) hb' 2
  rw [hb]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,ite_pow,
    zero_pow (by decide : (2:ℕ) ≠ 0),← sum_filter,filter_mem_eq_inter,univ_inter]
  exact mul_le_mul_of_nonneg_right h₂ (onSq_nn p.o V.K j)

end Slicing.Paper.Correction.Dyadic.Preparation
end
end

@[expose] public section

/-! # §15. Sum over all proposed retentions before using (55) -/
noncomputable section
namespace Slicing.Paper.OldBound
open Finset Matrix LateSign LiftEnergy Reserved Lift Outgoing Correction.Dyadic
open Correction.Dyadic.Tests
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n k : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Correction.Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ}
  {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
  (c : input.Choice) (g : Stored h v a old input)

theorem reserves :
    (∑ j ∈ oldKept r, ∑ l, (input.Z l j ⬝ᵥ c.ζ)^2) ≤
      5*83000*input.reserveFactor*(r.X.card:ℝ) := by
  rw [sum_comm]
  have h : (∑ l, ∑ j ∈ oldKept r, (input.Z l j ⬝ᵥ c.ζ)^2) ≤
      quad53 c.R w.z input.Z c.u :=
    sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)
  exact (h.trans c.bounds.normalized).trans (by
    have hh : (c.R.card:ℝ) ≤ input.reserveFactor*r.X.card := c.reserve_count
    linarith only [hh])

theorem summed_scalar {P X M d x y Cd c₁ l : ℝ}
    (hP : 0 ≤ P) (hX : 0 ≤ X) (hM : 0 ≤ M) (hc : 0 < c₁)
    (hx : |x| ≤ 4*signingConstant*(2/c₁*(d/l+P))) (hy : y ≤ 5*83000*M*X) :
    (1+(Cd^2+1+2*(2/c₁))/l)*d - 2*x + 4*(2/c₁)^2*P*y ≤
      (1+slope Cd c₁/l)*d + error c₁ M*P*(1+X) := by
  have hs := signingConstant_pos
  have h₁ := (neg_le_abs x).trans hx
  have h₂ := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 4*(2/c₁)^2*P)
  have h₃ : 0 ≤ 4*(2/c₁)^2*(5*83000*M)*P := by positivity
  have h₄ : 0 ≤ 8*signingConstant*(2/c₁)*P*X := by positivity
  simp only [slope,error,div_eq_mul_inv] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]

include g
set_option maxHeartbeats 1400000 in
theorem summed (ha : FaceRows o K old w r) (hc : Margin s z a.K)
    (hs : c.signing.Surviving) (he : c.signing.OldError)
    (hage : ∀ j ∈ oldKept r, j ∉ o.recent)
    (hcap : s.rows.columns s.q.oldRows (oldWidth N))
    (h55 : bound55 (oldScalar w r I) c.ξ) :
    ∑ j ∈ oldKept r, out c.signing j ≤
      (1+slope s.q.Cd s.c₁/L N)*retained r I +
        error s.c₁ input.reserveFactor*(C*s.q.p/L N^20)*(1+(r.X.card:ℝ)) := by
  have hp := s.q.pp
  have hl := o.lp
  have hc₁ := q.hr.constants.1
  have hC := q.hr.constants.2
  have hd : 0 ≤ retained r I := sum_nonneg fun _ _ => after_nn
  have hm : 0 ≤ input.reserveFactor := by unfold Reserved.Data.reserveFactor; positivity
  refine (sum_le_sum fun j hj => row c g ha hc hs he j hj (hage j hj)).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum]
  have hx := h55 _ (by positivity) (old_column c.signing q.hr hcap I)
  rw [scalar_dot] at hx
  exact summed_scalar (by positivity) (Nat.cast_nonneg _) hm hc₁ hx (reserves c)

end Slicing.Paper.OldBound
end
end

@[expose] public section

/-! # §15. Old mass in the next input, including newly old successful rows -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation
open Finset Reserved Tests Signing OldBound
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {p : Preparation N n k ι}
  {z : RowWidths N} {w : Move p.s.data} {plan : LatePlan w p.r z}
  {P : Height.Params p.s.data} {Λ₀ C₀ C d G : ℝ} {g : p.JointPlan plan}
  {o : OrderData N n k} {phase : PhaseTwoAt P Λ₀ i}

theorem old_sdiff (p : Preparation N n k ι) : entry p.r = p.old \ oldKept p.r := by
  ext j
  rw [entry,oldKept,mem_filter,mem_sdiff (a:=j) (s:=p.old),mem_filter]
  rfl

theorem old_sub (p : Preparation N n k ι) : oldKept p.r ⊆ p.old := by
  intro j hj
  obtain ⟨hk,ho⟩ := mem_filter.mp hj
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,Signing.kept_old_not_recent hk ho⟩

theorem JointPlan.retained_eq (g : p.JointPlan plan) :
    retained p.r g.marks.J = ∑ j ∈ oldKept p.r, onSq p.o g.v.K j := by
  refine sum_congr rfl fun j hj => ?_
  rw [p.old_kept_eq _ g.v.sub hj,oldAfter,g.active]
  refine (sum_subset (show g.v.K ⊆ univ \ (plan.face \ g.v.K) from
    fun i hi => mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_sdiff.mp hh).2 hi⟩) ?_).symm
  intro i hi hn
  have hz := plan.padded j i (fun hh => (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨hh,hn⟩))
  simp [RowData.c,MaxInput.rows,hz]

namespace LateResult
variable (q : LateResult g phase o C₀)

theorem entry_out {j} (hj : j ∈ entry p.r) :
    out q.u j ≤ onSq p.o g.v.K j := by
  by_cases hu : j ∈ q.u.ordinary
  · rw [out,ite_eq_left hu,p.prepared_sq _ g.v.sub]
    rw [← sum_subset (subset_univ g.v.K)
      (fun i _ hi => by rw [q.cut.off hi,zero_pow (by decide : (2:ℕ) ≠ 0)])]
    refine sum_le_sum fun i hi => le_of_eq ?_
    change (q.u.restricted.v j i / (q.u.nextTarget j / q.u.ρ j))^2 = _
    rw [q.cut.coord,ite_eq_left hi,div_div_div_cancel_right₀ (q.cut.alive.1 j).ne',
      q.u.success_target hu,ite_eq_right (mem_filter.mp hj).2]
  rw [out,ite_eq_right hu]
  exact onSq_nn _ _ _

theorem old_output :
    OldBound.mass q.nextInput ≤ (∑ j ∈ entry p.r, onSq p.o g.v.K j) +
      ∑ j ∈ oldKept p.r, out q.u j := by
  have hs : q.nextInput.q.oldRows ⊆ p.old := by
    change (q.u.groups q.advance).live.oldRows ⊆ _
    rw [Groups.live_old]
    exact Cut.subset_old q.advance
  have hu : q.nextInput.q.oldRows ⊆ q.u.ordinary :=
    q.nextInput.q.oldRows_subset.trans ((show q.nextInput.q.ordinary = q.u.ordinary from
      (q.u.groups q.advance).live_ordinary.trans (q.u.groups_ordinary q.advance)).subset)
  have hh : OldBound.mass q.nextInput = ∑ j ∈ q.nextInput.q.oldRows, out q.u j := by
    refine sum_congr rfl fun j hj => ?_
    rw [out,ite_eq_left (hu hj)]
    rfl
  rw [hh]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => out_nn _ _)).trans ?_
  rw [←sum_sdiff (old_sub p),← p.old_sdiff]
  exact add_le_add (sum_le_sum fun _ hj => q.entry_out hj) le_rfl

theorem old_next (u E : ℝ) (hu : 0 ≤ u)
    (hh : ∑ j ∈ oldKept p.r, out q.u j ≤ (1+u)*retained p.r g.marks.J + E) :
    OldBound.mass q.nextInput ≤ (1+u)*p.oldPart g.v.K + E := by
  rw [g.retained_eq] at hh
  rw [p.old_split]
  have hz := mul_nonneg hu (sum_nonneg (s:=entry p.r) fun j _ => onSq_nn p.o g.v.K j)
  linarith only [hz,hh,q.old_output]

end LateResult
end Slicing.Paper.Correction.Dyadic.Preparation
end
end

@[expose] public section

/-! # §15. The old-row estimate for an actual late transition -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset Tests Preparation
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

def reserveSize (b : LateNode f z Λ₀ C C' A H ε c₁) :=
  2*((b.b.par.l₀:ℝ)+1/b.b.par.κ^2)

theorem reserveSize_nn (b : LateNode f z Λ₀ C C' A H ε c₁) :
    0 ≤ b.reserveSize := by unfold reserveSize; positivity

theorem gap_pos (b : LateNode f z Λ₀ C C' A H ε c₁) : 0 < c₁ :=
  b.b.law.rows.constants.1.trans_eq b.gap

theorem old_ages (b : LateNode f z Λ₀ C C' A H ε c₁) :
    ∀ j ∈ b.s.q.oldRows, j ∉ b.p.o.recent := by
  obtain ⟨w⟩ := b.s.exists_move
  obtain ⟨y⟩ := b.bundle w
  obtain ⟨x⟩ := b.across (b.b.nextPrep y.l) rfl
  have ho := JointAcross.order_eq (p:=b.p) (p':=b.b.nextPrep y.l) y.t.price b.P
  have pay := y.st.payment b.p.phase b.p.plateau ho x.next x.birth
  exact fun j hj he => (pay.ages j (b.s.q.oldRows_subset hj)).mp he hj

private theorem scale_step {c p x l B d : ℝ} (hl : 1 ≤ l) (_hc : 0 < c)
    (hs : c ≤ l) (hb : 1 ≤ B) (hp : 0 ≤ p) (hx : 0 ≤ x) (hd : p*x ≤ d) :
    c*p/l^20*(1+x) ≤ p*B/l + d := by
  have hl' := zero_lt_one.trans_le hl
  have h₁ : c*l ≤ l^20 := (mul_le_mul_of_nonneg_right hs hl'.le).trans
    ((sq l).symm.trans_le (pow_le_pow_right₀ hl (by decide)))
  have h₂ : c*p/l^20 ≤ p/l := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₁ hp]
  rw [mul_add,mul_one]
  exact add_le_add (h₂.trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right hp hb) hl'.le)) ((mul_le_mul_of_nonneg_right
    (h₂.trans (div_le_self hp hl)) hx).trans hd)

theorem marked_ge (h : MarkRates f.n z.D A H ε K) : b.s.q.p*y.r.X.card ≤ b.marked y := by
  rw [marked]
  exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (b.fail_local w h).1) (Nat.cast_nonneg _)) b.s.q.pp.le

set_option maxHeartbeats 1800000 in
theorem old_next (u : b.Witness y q) (h : MarkRates f.n z.D A H ε K) :
    OldBound.mass q.nextInput ≤ (1+OldBound.slope b.s.q.Cd c₁/L f.n)*
      (b.proposal y).p.oldPart (b.proposal y).v.K +
      OldBound.error c₁ b.reserveSize*(b.s.q.p*b.s.q.B/L f.n + b.marked y) := by
  have hl := b.p.o.lp
  have hp := b.gap_pos
  apply q.old_next _ _ (div_nonneg (OldBound.slope_nn hp _) hl.le)
  obtain ⟨x⟩ := b.across (b.b.nextPrep y.l) rfl
  have hrows := x.faceRows b.coeff y.st.marked
  obtain ⟨U,_,sys,input,c,g,_,hU,_,_,he,_⟩ := u
  have hm : input.reserveFactor = b.reserveSize := by
    change 2*((input.l₀:ℝ)+1/input.κ^2) = _
    rw [g.l₀,g.κ]
    rfl
  have hcap : b.s.rows.columns b.s.q.oldRows (oldWidth f.n) := b.b.cap.old_cap rfl
  have hh := OldBound.summed c g hrows b.margin (he ▸ q.cut.alive) (he ▸ q.old)
    (fun j hj => b.old_ages j (OldBound.sub hj)) hcap hU.old
  change (∑ j ∈ oldKept y.r, OldBound.out q.u j) ≤ _
  rw [he]
  have hgap : (b.b.nextPrep y.l).s.c₁ = c₁ := b.gap
  rw [hgap,hm] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  rw [mul_assoc (OldBound.error c₁ b.reserveSize)]
  exact mul_le_mul_of_nonneg_left
    (scale_step b.s.q.hl sys.hr.constants.2
      (b.b.par.hC.trans (T_le_L b.p.o)) b.b.law.budget b.s.q.pp.le (Nat.cast_nonneg _)
      (marked_ge y h)) (OldBound.error_nn hp b.reserveSize_nn)

end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Adjacent inequalities for the old mass and the mass of recent rows below B -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset Tests Preparation
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

namespace Packet
variable (u : Packet f z C)
def oldStay := u.p.oldPart u.v.K + remaining u.p.o u.v.K

theorem oldStay_nn : 0 ≤ u.oldStay := add_nonneg (u.p.old_nn _) (remaining_nn _ _)

theorem old_delete_nn : 0 ≤ u.older :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem joint_positive : 0 ≤ u.jointRows :=
  mul_nonneg u.p.o.pp.le (add_nonneg u.p.o.Q_nn u.p.o.Dlow_nn)
end Packet

theorem old_proposed :
    (b.proposal y).older + (b.proposal y).oldStay ≤ OldBound.mass b.s +
      remaining b.p.o b.V.K + 2*max 1 C*b.previous.jointRows := by
  obtain ⟨x⟩ := b.across (b.b.nextPrep y.l) rfl
  have hh := x.old_input y.g.v
  rw [b.b.law.prev] at hh
  rw [Packet.oldStay,←add_assoc]
  refine hh.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right b.p.o.Dlow_nn) b.p.o.pp.le)
    (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _)))

theorem old_initial (b : LateNode f z Λ₀ C C' A H ε c₁) :
    b.previous.older + OldBound.mass b.s + remaining b.p.o b.V.K ≤
      6*b.p.s.q.ordinaryMass b.p.s.rows := by
  obtain ⟨w⟩ := b.s.exists_move
  obtain ⟨y⟩ := b.bundle w
  obtain ⟨x⟩ := b.across (b.b.nextPrep y.l) rfl
  have hh : OldBound.mass b.s ≤ 4*b.p.oldPart b.V.K := x.old_start b.old_ages
  have hv : b.previous.older + b.p.oldPart b.V.K = b.p.oldPart b.p.r.F₁ := b.V.old_identity
  linarith only [hh,hv,b.p.old_input,b.p.old_remaining _ b.V.sub,b.previous.old_delete_nn,
    b.p.old_nn b.V.K]

namespace Prefix
variable (t : Prefix a C₀ b)
  (hp : q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2) (hb : 1 ≤ q.nextInput.q.B)

def oldTotal := t.total (b.proposal y) Packet.older + (b.proposal y).oldStay

theorem old_total_nn : 0 ≤ t.total (b.proposal y) Packet.older :=
  sum_nonneg fun _ _ => Packet.old_delete_nn _

theorem old_nonneg : 0 ≤ t.oldTotal y :=
  add_nonneg (t.old_total_nn y) (b.proposal y).oldStay_nn

def oldIn := t.sum (fun b {_} _ _ => b.previous.jointRows) + b.previous.jointRows

theorem oldIn_le : t.oldIn ≤ t.total (b.proposal y) Packet.jointRows := by
  rw [total_eq]
  exact le_add_of_nonneg_right (b.proposal y).joint_positive

theorem oldIn_step : (t.step y q hp hb).oldIn = t.oldIn+(b.proposal y).jointRows := by
  rw [oldIn,sum_step]; rfl

theorem old_first :
    (start (a:=b) (C₀:=C₀)).oldTotal y ≤
      6*b.p.s.q.ordinaryMass b.p.s.rows +
        2*max 1 C*(start (a:=b) (C₀:=C₀)).oldIn := by
  rw [oldTotal,total_eq,oldIn]
  simp only [sum,zero_add]
  linarith only [b.old_initial,old_proposed y]

def oldRate (a : LateNode f z Λ₀ C C' A H ε c₁) :=
  OldBound.slope a.s.q.Cd c₁ / L f.n

theorem oldRate_nn (a : LateNode f z Λ₀ C C' A H ε c₁) : 0 ≤ oldRate a :=
  div_nonneg (OldBound.slope_nn a.gap_pos _) a.p.o.lp.le

include t in
theorem same_old : oldRate b = oldRate a ∧ b.reserveSize = a.reserveSize := by
  induction t with
  | start => exact ⟨rfl,rfl⟩
  | step _ _ _ _ _ ih => exact ih

set_option maxHeartbeats 1500000 in
theorem old_step (u : b.Witness y q) (h : MarkRates f.n z.D A H ε K)
    {w' : Move (b.child y q hp hb).s.data} (y' : (b.child y q hp hb).b.Bundle w') :
    (t.step y q hp hb).oldTotal y' ≤
      (1+oldRate a)*t.oldTotal y + 2*max 1 C*(b.proposal y).jointRows +
        OldBound.error c₁ a.reserveSize*(b.s.q.p*b.s.q.B/L f.n + b.marked y) := by
  have hh : ((b.child y q hp hb).proposal y').older +
      ((b.child y q hp hb).proposal y').oldStay ≤
      OldBound.mass q.nextInput + remaining (b.proposal y).p.o (b.proposal y).v.K +
        2*max 1 C*(b.proposal y).jointRows := old_proposed y'
  have hm : OldBound.mass q.nextInput ≤ (1+oldRate b)*(b.proposal y).p.oldPart
      (b.proposal y).v.K +
      OldBound.error c₁ b.reserveSize*(b.s.q.p*b.s.q.B/L f.n+b.marked y) := old_next y q u h
  rw [t.same_old.1,t.same_old.2] at hm
  rw [oldTotal,oldTotal,total_step,show (b.proposal y).oldStay = (b.proposal y).p.oldPart (b.proposal y).v.K +
    remaining (b.proposal y).p.o (b.proposal y).v.K from rfl]
  have h₁ := mul_nonneg (oldRate_nn a) (t.old_total_nn y)
  have h₂ := mul_nonneg (oldRate_nn a) (remaining_nn (b.proposal y).p.o (b.proposal y).v.K)
  linarith only [hh,hm,h₁,h₂]

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Summation of the old-row inequalities on a valid prefix -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode.Prefix
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)
  (t : Prefix a C₀ b)
  (hp : q.nextInput.q.p*q.nextInput.q.B < (f.n:ℝ)^2) (hb : 1 ≤ q.nextInput.q.B)

def oldCost := (t.length:ℝ)*(b.s.q.p*b.s.q.B/L f.n)+t.marks

def oldBudget := 6*a.p.s.q.ordinaryMass a.p.s.rows + 2*max 1 C*t.oldIn +
    OldBound.error c₁ a.reserveSize*t.oldCost

theorem oldCost_step :
    t.oldCost+(b.s.q.p*b.s.q.B/L f.n+b.marked y) ≤ (t.step y q hp hb).oldCost := by
  rw [oldCost,oldCost,length,Nat.cast_succ]
  have h₁ : b.s.q.p*b.s.q.B ≤ (b.child y q hp hb).s.q.p*(b.child y q hp hb).s.q.B :=
    q.next_product
  have h₂ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₁ b.p.o.lp.le)
    (show 0 ≤ (t.length:ℝ)+1 by positivity)
  rw [show (t.step y q hp hb).marks = t.marks+b.marked y from rfl]
  linarith only [h₂]

theorem oldBudget_step :
    t.oldBudget+2*max 1 C*(b.proposal y).jointRows +
      OldBound.error c₁ a.reserveSize*(b.s.q.p*b.s.q.B/L f.n+b.marked y) ≤
      (t.step y q hp hb).oldBudget := by
  rw [oldBudget,oldBudget,oldIn_step]
  have h := mul_le_mul_of_nonneg_left (t.oldCost_step y q hp hb)
    (OldBound.error_nn a.gap_pos a.reserveSize_nn)
  linarith only [h]

private theorem iteration {x y u v h d e : ℝ} {i : ℕ} (hh : 0 ≤ h)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hx : x ≤ (1+h)^i*u)
    (hy : y ≤ (1+h)*x+d+e) (hu : u+d+e ≤ v) : y ≤ (1+h)^(i+1)*v := by
  have h₀ : 1 ≤ 1+h := le_add_of_nonneg_right hh
  have h₁ := one_le_pow₀ h₀ (n:=i+1)
  have h₂ := mul_le_mul_of_nonneg_left hx (zero_le_one.trans h₀)
  have h₃ := mul_le_mul_of_nonneg_left hu (zero_le_one.trans h₁)
  have h₄ := le_mul_of_one_le_left (add_nonneg hd he) h₁
  rw [pow_succ] at h₃ h₄ ⊢
  linarith only [hy,h₂,h₃,h₄]

theorem old_balance (h : MarkRates f.n z.D A H ε K) (v : t.Valid) :
    t.oldTotal y ≤ (1+oldRate a)^t.length*t.oldBudget := by
  induction v with
  | start =>
    rw [length,pow_zero,one_mul,oldBudget,oldCost,length,marks,sum,Nat.cast_zero,zero_mul,
      add_zero,mul_zero,add_zero]
    exact old_first y
  | @step b t w' y' q hp hb _ hw ih =>
    have hn : 0 ≤ b.marked y' := (mul_nonneg b.s.q.pp.le
      (Nat.cast_nonneg _)).trans (marked_ge y' h)
    have hd : 0 ≤ 2*max 1 C*(b.proposal y').jointRows :=
      mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _)))
        (b.proposal y').joint_positive
    rw [length]
    exact iteration (oldRate_nn a) hd
      (mul_nonneg (OldBound.error_nn a.gap_pos a.reserveSize_nn)
        (add_nonneg (div_nonneg (mul_nonneg b.s.q.pp.le b.s.q.bn) b.p.o.lp.le) hn))
      (ih y') (t.old_step y' q hp hb hw h y) (t.oldBudget_step y' q hp hb)

theorem old_multiplier :
    (1+oldRate a)^t.length ≤ Real.exp (5*OldBound.slope a.s.q.Cd c₁) := by
  have hh := oldRate_nn a
  have he : 1+oldRate a ≤ Real.exp (oldRate a) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) he t.length).trans ?_
  rw [←Real.exp_nat_mul,Real.exp_le_exp,oldRate,←mul_div_assoc,div_le_iff₀ a.p.o.lp]
  linarith only [mul_le_mul_of_nonneg_right t.length_le (OldBound.slope_nn a.gap_pos a.s.q.Cd),
    OldBound.slope_nn a.gap_pos a.s.q.Cd]

theorem oldCost_bound (h : MarkRates f.n z.D A H ε K) (v : t.Valid) (hc : 1 ≤ C₀) :
    t.oldCost ≤ (5+52000*K^2)*(b.s.q.p*b.s.q.B) := by
  have hp := mul_nonneg b.s.q.pp.le b.s.q.bn
  have hd := mul_le_mul_of_nonneg_right t.length_le (div_nonneg hp a.p.o.lp.le)
  have hz := mul_nonneg b.s.q.pp.le b.potential_nonneg
  have hx : 5*L f.n*(b.s.q.p*b.s.q.B/L f.n) = 5*(b.s.q.p*b.s.q.B) := by
    have := a.p.o.lp
    field_simp
  rw [hx] at hd
  rw [oldCost]
  linarith only [hd,t.marks_bound h v hc,hz,div_nonneg hp a.p.o.lp.le]

end Slicing.Paper.Correction.Dyadic.LateNode.Prefix
end
end

@[expose] public section

/-! # §15. The bound for old deletions on every prefix, including the open step -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode.Prefix
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R K₁ Cd M : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (t : Prefix a C₀ b)

def oldFactor (Cd c₁ C C₀ K K₁ G M : ℝ) :=
  Real.exp (5*OldBound.slope Cd c₁) *
    (6*K₁ + 2*max 1 C*G + OldBound.error c₁ M*(5+52000*K^2)*productFactor C₀)

theorem oldFactor_nn (hc : 0 < c₁) (_hC : 0 ≤ C) (h₀ : 1 ≤ C₀) (h₁ : 0 ≤ K₁)
    (hg : 0 ≤ G) (hm : 0 ≤ M) :
    0 ≤ oldFactor Cd c₁ C C₀ K K₁ G M := by
  have := OldBound.error_nn hc hm
  have := zero_le_one.trans (le_max_left (1:ℝ) C)
  have := zero_le_one.trans h₀
  unfold oldFactor productFactor
  positivity

theorem total_older (h : MarkRates f.n z.D A H ε K) (v : t.Valid) (hc : 1 ≤ C₀)
    (h₁ : a.p.s.q.ordinaryMass a.p.s.rows ≤ K₁*T f.n^2*t.pending y)
    (h₂ : t.total (b.proposal y) Packet.jointRows ≤ G*T f.n*t.pending y) :
    t.total (b.proposal y) Packet.older ≤
      oldFactor a.s.q.Cd c₁ C C₀ K K₁ G a.reserveSize*T f.n^2*t.pending y := by
  have h₀ : 0 ≤ productFactor C₀ := by
    have := zero_le_one.trans hc
    unfold productFactor
    positivity
  have hp := (t.product_input hc).trans (mul_le_mul_of_nonneg_left (t.Z_le_pending y) h₀)
  have hz := t.pending_nn y
  have hj : 0 ≤ t.total (b.proposal y) Packet.jointRows :=
    sum_nonneg fun _ _ => Packet.joint_positive _
  have hh := h₂.trans (le_mul_of_one_le_left (hj.trans h₂) a.p.o.tg)
  have hm := hp.trans (le_mul_of_one_le_left (mul_nonneg h₀ hz) (one_le_pow₀ a.p.o.tg (n:=2)))
  have h₃ := (t.oldCost_bound h v hc).trans
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 5+52000*K^2))
  have h₄ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 6))
    (mul_le_mul_of_nonneg_left ((t.oldIn_le y).trans hh)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans (le_max_left 1 C)))))
    (mul_le_mul_of_nonneg_left h₃ (OldBound.error_nn a.gap_pos a.reserveSize_nn))
  have h₅ := t.old_balance y h v
  have hb : 0 ≤ t.oldBudget := nonneg_of_mul_nonneg_right
    ((t.old_nonneg y).trans h₅) (pow_pos (by have := oldRate_nn a; positivity) _)
  refine (le_add_of_nonneg_right (b.proposal y).oldStay_nn).trans
    (h₅.trans ((mul_le_mul t.old_multiplier h₄ hb (Real.exp_pos _).le).trans_eq ?_))
  unfold oldFactor
  ring

theorem old_charges (h : ClosingRates a C₀ K F G) (hw : WeightedCharges a C₀ G)
    (hk : 0 ≤ K₁)
    (h₁ : a.p.s.q.ordinaryMass a.p.s.rows ≤ K₁*T f.n^2*(a.s.q.p*a.s.q.B)) :
    OldCharges a C₀ (oldFactor a.s.q.Cd c₁ C C₀ K K₁ G (2*((a.b.par.l₀:ℝ)+1/a.b.par.κ^2))) := by
  intro b t v w y
  have hp : a.s.q.p*a.s.q.B ≤ t.Z :=
    (le_add_of_nonneg_right (mul_nonneg
      (Real.rpow_pos_of_pos a.p.o.tp (-varsigma f.n z.D)).le t.rows_nn)).trans
      (le_add_of_nonneg_right t.error_nn)
  refine t.total_older y h.marks v h.base
    (h₁.trans (mul_le_mul_of_nonneg_left (hp.trans (t.Z_le_pending y)) (by positivity))) ?_
  exact (hw t v y).joint.trans_eq (by ring)

end Slicing.Paper.Correction.Dyadic.LateNode.Prefix
end
end

@[expose] public section

/-! # §15. Dimension-independent deletion budget and the final face from a late input -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Correction.Dyadic Correction.Dyadic.Fixed Correction.Dyadic.LateNode.Prefix
variable {f : Family} {b : RowWidths f.n}
    {C c₁ cR c α Cf Ch ε A D₀ D₁ K₀ K G F B : ℝ} {m : Model C c₁ cR c α Cf Ch ε}

def oldCost (m : Model C c₁ cR c α Cf Ch ε) (A K G : ℝ) :=
  oldFactor m.Cd c₁ C m.C₀ K (2*A*(m.v.cw*m.v.ce)^2) G (2*((m.v.l₀:ℝ)+1/m.v.κ^2))

def finishCost (m : Model C c₁ cR c α Cf Ch ε) (A K G : ℝ) :=
  closingCost C m.C₀ K G (oldCost m A K G) (level cR)
    (8*((m.v.l₀:ℝ)+161)/m.v.cu^2+1/(m.v.cw^2*m.v.ce^2*m.v.δ^2))

def required (m : Model C c₁ cR c α Cf Ch ε) (A D₀ D₁ K G : ℝ) :=
  max D₁ (D₁+2*finishCost m A K G*D₀)

namespace Entry
variable {a : LateNode f b (f.lastPrice b.J) C m.C' m.A m.H ε c₁} (e : Entry m a D₀ D₁ A)
include e

theorem old (hcharges : WeightedCharges a m.C₀ G) (closing : ClosingRates a m.C₀ K F G)
    (hA : 0 ≤ A) (hw : b.cw = m.v.cw) (he : b.ce = m.v.ce) :
    OldCharges a m.C₀ (oldCost m A K G) := by
  have h : OldCharges a m.C₀ (oldFactor a.s.q.Cd c₁ C m.C₀ K (2*A*(b.cw*b.ce)^2) G
      (2*((a.b.par.l₀:ℝ)+1/a.b.par.κ^2))) :=
    old_charges closing hcharges (by positivity) e.mass
  rw [e.valid.growth,e.l₀,e.κ,hw,he] at h
  exact @h

theorem finish (hcharges : WeightedCharges a m.C₀ G) (hfollow : Follows a m.C₀ F)
    (closing : ClosingRates a m.C₀ K F G)
    (hA : 0 ≤ A) (hK : 100 ≤ K₀) (hr : 10^8*(Real.log K₀+1)*Real.sqrt cR ≤ 1)
    (hD : b.D = f.D) (hw : b.cw = m.v.cw) (he : b.ce = m.v.ce) (hu : b.cu = m.v.cu)
    (hscale : T f.n^300 ≤ L f.n)
    (hp : productFactor m.C₀*(3*(D₀*(f.k*f.initialPrice))) < (f.n:ℝ)^2)
    (hcost : required m A D₀ D₁ K G ≤ B) (hB : B*f.k/f.initialPrice < f.n) :
    f.TargetFace B c₁ := by
  have hc : 0 ≤ C := by linarith only [a.large]
  have hn : 0 ≤ oldCost m A K G :=
    oldFactor_nn m.eligible.pos hc closing.base (by positivity) closing.cost (by positivity)
  refine e.valid.finish hK hr e.K e.l₀ e.κ ?_ hB
  refine bounds_of_entry closing hfollow hscale hn hcharges (e.old hcharges closing hA hw he)
    hD e.product e.count hp ?_
  unfold LateNode.markFactor
  rw [e.G,e.l₀,e.δ,hw,he,hu]
  exact (le_max_right _ _).trans hcost

end Entry
end Slicing.Paper.Run
end
end

@[expose] public section

/-! # §13. Start the late induction, or stop immediately if the budget is below one. -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Finset Signing EarlyStep
open scoped Classical
variable {f : Family} {b : RowWidths f.n} {i j : ℕ} {second : Bool}
variable {d : Setup f b}
open Correction.Dyadic Fixed
variable {C c₁ cR c α Cf Ch ε B D₀ D₁ A : ℝ}


set_option maxHeartbeats 2400000 in
theorem Two.late {u : Node d 2} (h : Two u i) (hi : i+1 = earlyEnd f.n)
    {m : Model C c₁ cR c α Cf Ch d.p.ε}
    (hc : u.a.C = C) (hg : u.s.c₁ = c₁)
    (valid : m.Valid b.D u.s u.P) (fit : m.Fits u.a.tune)
    (hD : d.D₁ ≤ B) (hB : B*f.k/Paper.price f.n f.D < f.n)
    (hp : d.D₀*(f.k*f.initialPrice) < (f.n:ℝ)^2) :
    f.TargetFace B c₁ ∨
      ∃ v : LateNode f b (f.lastPrice b.J) C m.C' m.A m.H d.p.ε c₁, Entry m v d.D₀ d.D₁ d.A := by
  subst C c₁
  obtain ⟨w⟩ := u.s.exists_move
  obtain ⟨g⟩ := u.a.first_joint w h.second (h.boundary hi)
  have hx := u.a.exit ⟨0,f.pos.trans_le f.le⟩ d.hK
    (by rw [u.cR]; exact d.clip) (by rw [u.frame]; exact d.hK') (by rw [u.s.hL]; exact d.hL) w
  have hn := h.entry_size hi g (d.first_le.trans hD)
  rcases Model.enter (o:=u.order) (C:=d.p.C₀) g (h.beforeData hi) valid fit
      (by norm_num : (0:ℝ) ≤ 8193) (by linarith only [d.hC]) hx hn hB
      (fun z _ _ => (h.output z _).trans_lt hp) with hh|⟨z,hz,v,e⟩
  · exact .inl hh
  exact .inr ⟨v,h.entered hi g valid hz e⟩

variable {J : ℝ} {m : Model C c₁ cR c α Cf Ch ε} {r : m.SeedData}

theorem Large.late (h : Large r f J) (hD : h.setup.D₁ ≤ B) (hB : B*f.k/f.initialPrice < f.n)
    (hp : capacity earlyBudget J*(f.k*f.initialPrice) < (f.n:ℝ)^2) :
    f.TargetFace B c₁ ∨
      ∃ v : LateNode f h.widths (f.lastPrice J) C m.C' m.A m.H ε c₁,
        Entry m v (capacity earlyBudget J)
          (entryFactor (coefficient r J) C c₁ m.M m.v.cw m.v.ce*capacity earlyBudget J)
          (coefficient r J) := by
  obtain ⟨u,i,hi,he,hv,ht⟩ := h.reached
  exact hi.late (m:=m) he u.frame u.gap hv ht hD hB hp

end Slicing.Paper.Run
end
end

@[expose] public section

/-! # §§1,13–15. A uniform budget on the contradiction sequence -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Filter Correction.Dyadic Correction.Dyadic.Fixed Correction.Dyadic.LateNode.Prefix
variable {f : Family} {C c₁ cR c α Cf Ch ε J K G B : ℝ}
    {m : Model C c₁ cR c α Cf Ch ε} {r : m.SeedData}

def finalBudget (r : m.SeedData) (J K G : ℝ) :=
  required m (coefficient r J) (capacity earlyBudget J)
    (entryFactor (coefficient r J) C c₁ m.M m.v.cw m.v.ce*capacity earlyBudget J) K G

def productBudget (m : Model C c₁ cR c α Cf Ch ε) (J : ℝ) :=
  productFactor m.C₀*(3*capacity earlyBudget J)

theorem finalBudget_ge (r : m.SeedData) (hJ : 1 ≤ J) : 1 ≤ finalBudget r J K G := by
  have ha : 1 ≤ coefficient r J := (show (1:ℝ) ≤ C by linarith only [m.eligible.large]).trans
    (r.bound.trans (le_max_left _ _))
  have hc : 0 < C := by linarith only [m.eligible.large]
  refine le_max_of_le_left (one_le_mul_of_one_le_of_one_le ?_ (cap_ge budget_ge hJ))
  unfold entryFactor
  exact ((show 1 ≤ 6*coefficient r J by linarith only [ha]).trans
    (first_ge (coeff_pos r J) hc)).trans (le_add_of_nonneg_right (by linarith only [ha]))

theorem capacity_le_product (m : Model C c₁ cR c α Cf Ch ε) (hJ : 1 ≤ J) :
    capacity earlyBudget J ≤ productBudget m J := by
  have hc : 11 ≤ m.C₀ := (le_max_left _ _).trans m.total
  have hn : 0 ≤ capacity earlyBudget J := zero_le_one.trans (cap_ge budget_ge hJ)
  have hp : 1 ≤ productFactor m.C₀ :=
    one_le_mul_of_one_le_of_one_le (exp_ge (by linarith only [hc])) (by linarith only [hc])
  exact (le_mul_of_one_le_left hn (by norm_num : (1:ℝ) ≤ 3)).trans
    (le_mul_of_one_le_left (by positivity) hp)

theorem productBudget_ge (m : Model C c₁ cR c α Cf Ch ε) (hJ : 1 ≤ J) :
    1 ≤ productBudget m J := (cap_ge budget_ge hJ).trans (capacity_le_product m hJ)

theorem Large.finish (h : Large r f J)
    (hcost : finalBudget r J K G ≤ B)
    (hp : productBudget m J*(f.k*f.initialPrice) < (f.n:ℝ)^2)
    (hB : B*f.k/f.initialPrice < f.n)
    (hlate : ∀ {a : LateNode f h.widths (f.lastPrice J) C m.C' m.A m.H ε c₁},
      Entry m a (capacity earlyBudget J)
        (entryFactor (coefficient r J) C c₁ m.M m.v.cw m.v.ce*capacity earlyBudget J)
        (coefficient r J) →
      WeightedCharges a m.C₀ G ∧ ClosingRates a m.C₀ K (LateNode.endpointFactor C m.C' c₁ m.v.K) G) :
    f.TargetFace B c₁ := by
  have hD : h.setup.D₁ ≤ B := (le_max_left _ _).trans hcost
  have hp₀ : 0 < f.initialPrice := h.setup.p.positive
  have hp₁ := (mul_le_mul_of_nonneg_right (capacity_le_product m h.jump_ge)
    (show 0 ≤ (f.k:ℝ)*f.initialPrice by positivity)).trans_lt hp
  rcases h.late hD hB hp₁ with out|⟨a,e⟩
  · exact out
  obtain ⟨hs,hc⟩ := hlate e
  refine e.finish hs (e.follows r.hK r.clip) hc (coeff_pos r J).le r.hK r.clip
    rfl rfl rfl rfl h.bigL ?_ hcost hB
  rwa [productBudget,mul_assoc,mul_assoc] at hp

theorem construction_of_rates (r : m.SeedData) (hJ : 10000 ≤ J)
    (hlate : ∀ {f : Family} (h : Large r f J), max (128*K^2) (8*G) ≤ slack f.n f.D →
      ∀ {a : LateNode f h.widths (f.lastPrice J) C m.C' m.A m.H ε c₁},
      Entry m a (capacity earlyBudget J)
        (entryFactor (coefficient r J) C c₁ m.M m.v.cw m.v.ce*capacity earlyBudget J)
        (coefficient r J) →
      WeightedCharges a m.C₀ G ∧ ClosingRates a m.C₀ K (LateNode.endpointFactor C m.C' c₁ m.v.K) G) :
    Construction := by
  intro f hn hd
  have hj : 1 ≤ J := by linarith only [hJ]
  have hB : 0 < finalBudget r J K G := zero_lt_one.trans_le (finalBudget_ge r hj)
  have hp : 0 < productBudget m J := zero_lt_one.trans_le (productBudget_ge m hj)
  refine ⟨finalBudget r J K G,c₁,hB,m.eligible.pos,?_⟩
  filter_upwards [large_eventually r hn hd hJ,
    (slack_grows hn hd).eventually (eventually_ge_atTop (max (128*K^2) (8*G))),
    hd.eventually (eventually_gt_atTop ((finalBudget r J K G)^2)),
    (tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_gt_atTop (productBudget m J))]
      with i h hs hd' hn'
  refine h.finish le_rfl ?_ (((f i).pins_lt_minimum hB hd').trans_le
    (Nat.cast_le.mpr (f i).minimum_le)) (hlate h hs)
  have he : (f i).initialPrice ≤ 1 :=
    (price_bounds (f i).large (by linarith only [(f i).logs]) h.big).2
  have hk := (mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (f i).k) he).trans
    (Nat.cast_le.mpr (f i).le)
  rw [sq]
  exact (mul_le_mul_of_nonneg_left hk hp.le).trans_lt
    (mul_lt_mul_of_pos_right hn' (hp.trans hn'))

end Slicing.Paper.Run
end
end
