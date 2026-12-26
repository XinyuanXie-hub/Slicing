module

public import Slicing.PaperOutgoingRadial
public import Slicing.EarlyUnmarked
public import Slicing.FallReserved
public import Slicing.ExitPayoff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-! # §3, page 6. Marked rows, failed proposals and successful scores

The two failure lists of §9 are fixed before the outgoing test. The
estimates below concern those lists, including proposals that fail.
The counts at the next input are deduced from the resulting partition.
-/
noncomputable section
namespace Slicing.Paper
open Finset RealMove
open scoped Classical
variable {n m k : ℕ} {ι : Type*}

namespace MaxInput
variable (s : MaxInput n m k ι) (w : Move s.data) (o : OrderData n m k)

def Qs := if s.late then o.Q else 0
def Hs := if s.late then o.H else 0
def W := T n^2 * (s.d.a*w.V + s.Pi w.z + T n*s.d.E.card + s.Hs o/L n) + T n*s.Qs o
def dFail (D C : ℝ) :=
  if s.late then C*T n^(-3-varsigma n D)*s.W w o else 0

theorem failures_early (D C : ℝ) (h : s.late = false) :
    s.Qs o = 0 ∧ s.Hs o = 0 ∧ s.dFail w o D C = 0 := by simp [Qs,Hs,dFail,h]

theorem failures_late (D C : ℝ) (h : s.late = true) :
    s.dFail w o D C = C*T n^(-3-varsigma n D) *
      (T n^2 * (s.d.a*w.V + s.Pi w.z + T n*s.d.E.card + o.H/L n) + T n*o.Q) := by
  simp [dFail,W,Qs,Hs,h]

theorem failure_scale (D C : ℝ) (h : s.late = true) :
    s.dFail w o D C = C*s.W w o/(T n^3*T n^(varsigma n D)) := by
  have ht := s.q.tp
  rw [dFail,ite_eq_left h,show (-3-varsigma n D) = -(3+varsigma n D) by ring,
    Real.rpow_neg ht.le, Real.rpow_add ht,Real.rpow_ofNat]
  ring
end MaxInput

/-- The old deferred rows are marked. A stopped mark missing its target
is deferred again. The other failures come only from unmarked rows.
All scores and targets in this structure are in the input normalization. -/
structure Signing (s : MaxInput n m k ι) (w : Move s.data) (r : Proposal s.q s.rows) where
  hd : r.Dstar = w.Dstar
  incoming : s.q.Exceptions s.rows
  matchesIn : incoming.Matches s.d
  marked : incoming.deferred ⊆ r.X
  J : Finset (Fin m)
  ε : Fin m → ℝ
  signs : ∀ i ∈ J, |ε i| = 1
  stopped : Finset (Fin k)
  stopped_sub : stopped ⊆ r.X
  reserve : Fin k → ℝ
  reserve_pos : ∀ j ∈ stopped, 0 < reserve j
  earlier : Finset (Fin k)
  last : Finset (Fin k)
  earlier_sub : earlier ⊆ univ \ r.X
  last_sub : last ⊆ (univ \ r.X) \ earlier
  check : ∀ j ∈ (univ \ r.X) \ earlier,
    1/4 < |s.rows.delta J w.z ε j / w.g j| → j ∈ last

namespace Signing
variable {s : MaxInput n m k ι} {w : Move s.data} {r : Proposal s.q s.rows}
    (u : Signing s w r) {j : Fin k}

def X (_u : Signing s w r) := (r.X.card:ℝ)
def extraMarks := r.X \ u.incoming.deferred
def delta := s.rows.delta u.J w.z u.ε
def after (j : Fin k) := w.g j + u.delta j
def missed := u.stopped.filter fun j => |u.after j| < u.reserve j
def failed := u.earlier ∪ u.last
def exceptions := r.X ∪ u.failed
def deferred := u.missed ∪ u.failed
def protectedRows := u.stopped \ u.missed
def unprotected := r.X \ u.stopped
def ordinary := univ \ u.exceptions
def edNext := (u.deferred.card:ℝ)
def eNext := (u.exceptions.card:ℝ)

/-- Values in the parent units, before division by the surviving length. -/
def nextTarget (j : Fin k) :=
  if j ∈ u.protectedRows then u.reserve j
  else if j ∈ u.exceptions then 0
  else if j ∈ r.keep ∧ r.keptOld j then s.target j * (1+u.delta j/w.g j)
  else r.target j

theorem marks_eq : u.X = (s.d.ed:ℝ) + u.extraMarks.card := by
  have h := card_sdiff_add_card_eq_card u.marked
  rw [X,u.matchesIn.deferred,Groups.Exceptions.ed,extraMarks,add_comm]
  exact_mod_cast h.symm

theorem failed_sub : u.failed ⊆ univ \ r.X :=
  union_subset u.earlier_sub (u.last_sub.trans sdiff_subset)

theorem deferred_sub : u.deferred ⊆ u.exceptions :=
  union_subset_union ((filter_subset _ _).trans u.stopped_sub) (Subset.refl _)

theorem disjoint : Disjoint r.X u.failed :=
  disjoint_right.mpr fun _ hj => (mem_sdiff.mp (u.failed_sub hj)).2

theorem mem_ordinary : j ∈ u.ordinary ↔ j ∉ r.X ∧ j ∉ u.earlier ∧ j ∉ u.last := by
  simp [ordinary,exceptions,failed]

theorem ordinary_eq : u.ordinary = (univ \ r.X) \ u.failed := by
  ext i
  simp [ordinary,exceptions]

theorem partition : u.protectedRows ∪ (u.deferred ∪ u.unprotected) = u.exceptions := by
  ext i
  have h₁ : i ∈ u.missed → i ∈ u.stopped := fun h => (mem_filter.mp h).1
  have h₂ : i ∈ u.stopped → i ∈ r.X := fun h => u.stopped_sub h
  simp only [protectedRows,deferred,unprotected,exceptions,mem_union,mem_sdiff]
  tauto

theorem e_eq : u.eNext = u.X + u.earlier.card + u.last.card := by
  have he : Disjoint u.earlier u.last :=
    disjoint_right.mpr fun _ hj => (mem_sdiff.mp (u.last_sub hj)).2
  rw [eNext,exceptions,card_union_of_disjoint u.disjoint,failed,card_union_of_disjoint he,X]
  push_cast
  ring

theorem ed_eq : u.edNext = (u.missed.card:ℝ) + u.earlier.card + u.last.card := by
  have h : Disjoint u.missed u.failed :=
    u.disjoint.mono_left ((filter_subset _ _).trans u.stopped_sub)
  have he : Disjoint u.earlier u.last :=
    disjoint_right.mpr fun _ hj => (mem_sdiff.mp (u.last_sub hj)).2
  rw [edNext,deferred,card_union_of_disjoint h,failed,card_union_of_disjoint he]
  push_cast
  ring

theorem next_counts {m' : ℕ} (y : LogData m' k) (he : y.E = u.exceptions)
    (hd : y.ed = u.deferred.card) :
    (y.ed:ℝ) = u.edNext ∧ (y.E.card:ℝ) = u.eNext := by
  rw [hd,he]
  exact ⟨rfl,rfl⟩

theorem eq61 {ε₁ C D : ℝ} {o : OrderData n m k} (he : ε₁ ≤ 1)
    (h₁ : (u.missed.card:ℝ)+u.earlier.card ≤ ε₁/2*u.X)
    (h₂ : (u.last.card:ℝ) ≤ ε₁/2*u.X + s.dFail w o D C) :
    u.edNext ≤ ε₁*u.X + s.dFail w o D C ∧ u.eNext ≤ 2*u.X + s.dFail w o D C := by
  rw [u.ed_eq,u.e_eq]
  have hX : 0 ≤ u.X := Nat.cast_nonneg _
  constructor <;> linarith only [h₁,h₂,Nat.cast_nonneg (α:=ℝ) u.missed.card,
    mul_le_mul_of_nonneg_right he hX]


theorem protect_score (hj : j ∈ u.protectedRows) :
    0 < u.nextTarget j ∧ u.nextTarget j ≤ |u.after j| := by
  rw [nextTarget,ite_eq_left hj]
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hj
  exact ⟨u.reserve_pos _ hs,le_of_not_gt fun h => hn (mem_filter.mpr ⟨hs,h⟩)⟩

theorem protected_disjoint : Disjoint u.protectedRows (u.deferred ∪ u.unprotected) := by
  refine disjoint_left.mpr fun j hj hu => ?_
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hj
  rcases mem_union.mp hu with hd|hd
  · exact (mem_union.mp hd).elim hn (disjoint_left.mp u.disjoint (u.stopped_sub hs))
  · exact (mem_sdiff.mp hd).2 hs

theorem deferred_disjoint : Disjoint u.deferred u.unprotected := by
  refine disjoint_left.mpr fun j hj hu => ?_
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hu
  exact (mem_union.mp hj).elim (fun h => hn (mem_filter.mp h).1)
    (disjoint_left.mp u.disjoint hs)

theorem omitted (hj : j ∈ u.deferred ∪ u.unprotected) : u.nextTarget j = 0 := by
  have he : j ∈ u.exceptions := u.partition ▸ mem_union_right _ hj
  exact (ite_eq_right (disjoint_right.mp u.protected_disjoint hj)).trans (ite_eq_left he)

/-- The unchanged target and score are both divided by the surviving
normal length. The reserve inequality is the stopping guarantee in §7. -/
def outgoing {m' : ℕ} {ι' : Type*} (q' : Groups n k ι') (y : RowData m' k)
    (ρ : Fin k → ℝ) (hp : ∀ j, 0 < ρ j)
    (hE : q'.exceptional = u.exceptions)
    (hs : ∀ j, y.ell j = u.after j / ρ j)
    (ht : ∀ j, y.target j = u.nextTarget j / ρ j)
    (hr : ∀ j ∈ u.stopped, ρ j / Real.sqrt q'.p ≤ u.reserve j) :
    q'.Exceptions y where
  prot := u.protectedRows
  deferred := u.deferred
  unprotected := u.unprotected
  cover := u.partition.trans hE.symm
  disjoint := u.protected_disjoint
  disjoint_du := u.deferred_disjoint
  protect := by
    intro j hj
    have h := (u.protect_score hj).2
    rw [ht,hs,abs_div,abs_of_pos (hp j)]
    refine ⟨(le_div_iff₀ (hp j)).mpr ?_,div_le_div_of_nonneg_right h (hp j).le⟩
    rw [nextTarget,ite_eq_left hj,one_div,inv_mul_eq_div]
    exact hr _ (mem_sdiff.mp hj).1
  omitted := fun j hj => by rw [ht,u.omitted hj,zero_div]

include u in
theorem score_eq (j : Fin k) : r.g j = w.g j := by
  rw [Proposal.g,u.hd,w.g_eq]
  rfl

theorem after_eq (j : Fin k) :
    s.rows.after r.Dstar u.J w.z u.ε j = u.after j := by
  change r.g j + u.delta j = _
  rw [u.score_eq]
  rfl

include u in
theorem unmarked_pos (hj : j ∉ r.X) : 0 < |w.g j| := by
  have hn : 0 < (n:ℝ) := by
    have h : n ≠ 0 := by
      intro h
      have hx := s.q.hl
      norm_num [h,L] at hx
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  rw [← u.score_eq]
  exact (by positivity : 0 < 1/(n:ℝ)^3).trans_le (r.floor j hj)

theorem success_rel (hj : j ∈ u.ordinary) : |u.delta j / w.g j| ≤ 1/4 := by
  obtain ⟨hx,he,hl⟩ := u.mem_ordinary.mp hj
  exact le_of_not_gt fun h => hl (u.check j (mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,he⟩) h)

theorem success_factor (hj : j ∈ u.ordinary) :
    3/4 ≤ 1+u.delta j / w.g j ∧ 1+u.delta j / w.g j ≤ 5/4 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (u.success_rel hj)
  constructor <;> linarith

theorem factorization (hj : j ∈ u.ordinary) :
    u.after j = w.g j * (1+u.delta j / w.g j) := by
  have hp := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp hj).1)
  rw [after,mul_add,mul_one,mul_div_cancel₀ _ hp]

theorem success_gap (hj : j ∈ u.ordinary) : 3/4*|w.g j| ≤ |u.after j| := by
  have hl := (u.success_factor hj).1
  rw [u.factorization hj,abs_mul,mul_comm (3/4)]
  exact mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _)) (abs_nonneg _)

theorem success_target (hj : j ∈ u.ordinary) :
    u.nextTarget j = if j ∈ r.keep ∧ r.keptOld j then
      s.target j*(1+u.delta j / w.g j) else r.target j := by
  have hn := (mem_sdiff.mp hj).2
  have hp : j ∉ u.protectedRows := fun h => hn
    (mem_union_left _ (u.stopped_sub (mem_sdiff.mp h).1))
  rw [nextTarget,ite_eq_right hp,ite_eq_right hn]

theorem old_ratio (hj : j ∈ u.ordinary) (hk : j ∈ r.keep) (ho : r.keptOld j) :
    u.nextTarget j = s.target j*(1+u.delta j / w.g j) ∧
    0 < u.nextTarget j ∧ u.after j/u.nextTarget j = w.g j/s.target j := by
  rw [u.success_target hj,ite_eq_left ⟨hk,ho⟩]
  have hf : 0 < 1 + u.delta j / w.g j :=
    lt_of_lt_of_le (by norm_num) (u.success_factor hj).1
  obtain ⟨_,i,hi,hrow,_⟩ := ho
  refine ⟨rfl,mul_pos ((r.rows.eq1 i hi).positive _ hrow) hf,?_⟩
  rw [u.factorization hj,mul_div_mul_right _ _ hf.ne']

theorem old_ratio_rescaled (hj : j ∈ u.ordinary) (hk : j ∈ r.keep) (ho : r.keptOld j)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (u.after j/ρ)/(u.nextTarget j/ρ) = w.g j/s.target j := by
  rw [div_div_div_cancel_right₀ hρ.ne']
  exact (u.old_ratio hj hk ho).2.2

theorem new_gap (hj : j ∈ u.ordinary) (hn : j ∈ r.reassign) :
    u.nextTarget j = |w.g j| ∧ 0 < u.nextTarget j ∧ 3/4*u.nextTarget j ≤ |u.after j| := by
  have hk : ¬(j ∈ r.keep ∧ r.keptOld j) := fun h => (mem_sdiff.mp h.1).2 hn
  rw [u.success_target hj,ite_eq_right hk,Proposal.target,ite_eq_left hn,u.score_eq]
  exact ⟨rfl,u.unmarked_pos (u.mem_ordinary.mp hj).1,u.success_gap hj⟩


/-- The marks of §6 after removal of the deferred rows, the top level,
and the large falls. Late additions of §8 are included in remaining. -/
def steep := (s.q.ordinary ∪ u.incoming.prot).filter fun j =>
    w.fall (s.q.ordinary ∪ u.incoming.prot) j ∧ s.q.mStar ≤ w.Z j
def remaining := u.extraMarks \ (r.I s.q.mStar ∪ u.steep)

theorem extra_le :
    (u.extraMarks.card:ℝ) ≤ ((r.I s.q.mStar).card:ℝ) + u.steep.card + u.remaining.card := by
  have hs : u.extraMarks ⊆ r.I s.q.mStar ∪ u.steep ∪ u.remaining := by
    intro j hj
    by_cases h : j ∈ r.I s.q.mStar ∪ u.steep
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hj,h⟩)
  exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- The components of (34) and (42), and the two lists of failures
used in (61). K bounds the constants in the marking estimates, C the
constants in the last failure estimate. -/
structure Estimates (o : OrderData n m k) (b : RowWidths n) (ε₁ K C : ℝ) : Prop where
  ha : 0 < s.d.a
  bound : r.C ≤ K
  small : ε₁ ≤ 1
  steep : s.late = false → (u.steep.card:ℝ) ≤ K*w.V/s.q.mStar
  phaseOne : s.late = false → r.phaseOne = true →
    (u.remaining.card:ℝ) ≤ K*(s.q.B/T n^4 + T n*w.V/s.q.mStar)
  earlyTwo : s.late = false → r.phaseOne = false →
    (u.remaining.card:ℝ) ≤ K*((b.Wu .earlyTwo)^2*(w.E + T n^3*s.q.B)/s.d.Λ^2)
  late : s.late = true →
    (u.extraMarks.card:ℝ) ≤ K*(s.d.a*w.V/(s.q.M*T n) + s.dFail w o b.D C)
  first : (u.missed.card:ℝ) + u.earlier.card ≤ ε₁/2*u.X
  lastEarly : s.late = false → u.last = ∅
  lastLate : s.late = true →
    (u.last.card:ℝ) ≤ C/T n^(varsigma n b.D)*u.X + s.dFail w o b.D C
  absorb : s.late = true → C/T n^(varsigma n b.D) ≤ ε₁/2

variable {o : OrderData n m k} {b : RowWidths n} {ε₁ K C : ℝ}

theorem eq34 (h : u.Estimates o b ε₁ K C) (he : s.late = false) :
    u.X ≤ (s.d.ed:ℝ) + 2*(K*w.V/s.q.mStar) + u.remaining.card := by
  have hK := r.rows.constants.2.trans_le h.bound
  have hE : 0 ≤ r.E := mul_nonneg s.q.pp.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hv := (le_add_of_nonneg_right hE : s.q.B ≤ _).trans (MaxInput.V_lower w r u.hd h.ha)
  have htop := (r.count _ (endpoint_mem _)).trans
    (div_le_div_of_nonneg_right (mul_le_mul h.bound hv s.q.bn hK.le)
      (zero_le_one.trans s.q.star_ge))
  rw [u.marks_eq]
  linarith only [u.extra_le,htop,h.steep he]

/-- Upper bound for the number of additional marks, page 6. -/
def markBound (_u : Signing s w r) (o : OrderData n m k) (b : RowWidths n) (K C : ℝ) :=
  if s.late then K*(s.d.a*w.V/(s.q.M*T n) + s.dFail w o b.D C)
  else if r.phaseOne then 3*K*(s.q.B/T n^4 + T n*w.V/s.q.mStar)
  else 3*K*(w.V/s.q.mStar + (b.Wu .earlyTwo)^2*(w.E + T n^3*s.q.B)/s.d.Λ^2)

theorem marks_bound (h : u.Estimates o b ε₁ K C) :
    u.X ≤ (s.d.ed:ℝ) + u.markBound o b K C := by
  unfold markBound
  split
  next hl =>
    rw [u.marks_eq]
    exact add_le_add_right (h.late hl) _
  next hl =>
    have he := Bool.eq_false_iff.mpr hl
    have h₀ := u.eq34 h he
    have hK := r.rows.constants.2.trans_le h.bound
    have hE : 0 ≤ r.E := mul_nonneg s.q.pp.le (sum_nonneg fun _ _ => sq_nonneg _)
    have hv := (add_nonneg s.q.bn hE).trans (MaxInput.V_lower w r u.hd h.ha)
    have ht := s.q.tp
    have hb := s.q.bn
    have hm := zero_lt_one.trans_le s.q.star_ge
    rw [mul_div_assoc] at h₀
    split
    next ho =>
      have hx := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (le_mul_of_one_le_left hv s.q.tg) hm.le) hK.le
      have hy : 0 ≤ K*(s.q.B/T n^4) := by positivity
      linarith only [h₀,h.phaseOne he ho,hx,hy]
    next ho =>
      have hw : 0 ≤ w.E := mul_nonneg s.data.d.p_pos.le
        (sum_nonneg fun _ _ => sq_nonneg _)
      have hx : 0 ≤ K*(w.V/s.q.mStar) := by positivity
      have hy : 0 ≤ K*((b.Wu .earlyTwo)^2*(w.E + T n^3*s.q.B)/s.d.Λ^2) := by positivity
      linarith only [h₀,h.earlyTwo he (Bool.eq_false_iff.mpr ho),hx,hy]

theorem bookkeeping (h : u.Estimates o b ε₁ K C) :
    u.X ≤ (s.d.ed:ℝ) + u.markBound o b K C ∧
    u.edNext ≤ ε₁*u.X + s.dFail w o b.D C ∧ u.eNext ≤ 2*u.X + s.dFail w o b.D C := by
  refine ⟨u.marks_bound h,u.eq61 h.small h.first ?_⟩
  cases he : s.late with
  | false =>
    rw [h.lastEarly he,card_empty,Nat.cast_zero,(s.failures_early w o b.D C he).2.2,add_zero]
    exact (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans h.first
  | true =>
    exact (h.lastLate he).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right (h.absorb he) (Nat.cast_nonneg _)) _)

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # Sampling every deleted column at the first restriction -/
noncomputable section
namespace Slicing.Manuscript
open Finset
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

def reserveRate (n k : ℕ) := 1/(L n^6 * lam n k)

namespace Large
variable (h : Large c n k)
include h

theorem rate_pos : 0 < reserveRate n k :=
  one_div_pos.mpr (mul_pos (pow_pos h.lp _) h.price_pos)

theorem slack_le : slack n k ≤ T n :=
  (le_self_pow₀ h.hs (by decide : (8:ℕ) ≠ 0)).trans (slack_eight h.tp.le)

theorem kappa_sq : c.κ n k ^ 2 = c.δ^2 * reserveRate n k := by
  rw [Constants.κ,div_pow,mul_pow,Real.sq_sqrt h.price_pos.le,← pow_mul]
  unfold reserveRate
  ring

theorem rate_aux : reserveRate n k * T n ^ 5 ≤ lam n k := by
  have hl := h.lp
  have ht := h.tp
  have hp := h.price_pos
  have hsp := h.sp
  have hh : T n ^ 9 ≤ L n ^ 5 := by
    have hh := pow_le_pow_left₀ (by positivity) h.T_cube 3
    rw [← pow_mul] at hh
    exact hh.trans (pow_le_pow_right₀ h.hl (by decide))
  rw [reserveRate,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,
    show lam n k * (L n^6*lam n k) = L n^6*lam n k^2 by ring]
  rw [lam,H,div_pow,mul_pow,mul_pow,Real.sq_sqrt hl.le]
  field_simp
  linarith only [hh,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsp.le h.slack_le 2)
    (pow_pos ht 7).le]

theorem rate_le : reserveRate n k ≤ 1 :=
  (le_mul_of_one_le_right h.rate_pos.le (one_le_pow₀ h.T_ge)).trans
    (h.rate_aux.trans h.price_le)

theorem rate_bound (hs : c.firstTotal < slack n k) :
    reserveRate n k * (c.firstTotal*k / lam n k) ≤ (k:ℝ)/T n^4 := by
  have ht := h.tp
  have hp := h.price_pos
  rw [← mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left (hs.le.trans h.slack_le) h.rate_pos.le
  linarith only [mul_le_mul_of_nonneg_right h.rate_aux (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (k:ℝ)*T n^4 by positivity)]

end Large

namespace FirstPrepared
variable (q : FirstPrepared a b c l)

def markBound := (q.g.X.card:ℝ) + reserveRate n k*q.u.J.card

theorem supplemental (hs : c.firstTotal < slack n k) :
    reserveRate n k*q.u.J.card ≤ q.f.o.budget/T n^4 := by
  have h := q.f.o.large
  have hsub : q.u.J ⊆ q.fixed := subset_union_right
  refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card hsub)).trans q.pins)
    h.rate_pos.le).trans ((h.rate_bound hs).trans ?_)
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [q.f.o.budget_ge,Nat.cast_nonneg (α:=ℝ) k]

end FirstPrepared
end Slicing.Manuscript
end
end

@[expose] public section

/-! # A deterministic set of coordinates for the early sign choice

For each stopped row, either every halving block supplies a coefficient
at least as large as the threshold, or one whole block is unchanged by
truncation. Only the first case requires reserving coordinates. -/

noncomputable section
namespace Slicing.Manuscript.Marks
open Finset
variable {n k l₀ t : ℕ} {p Wu W₀ κ : ℝ}

private theorem Blocks.reserve {a : Fin n → ℝ} {J : Finset (Fin n)} {b : ℝ}
    (h : Blocks a J l₀ κ b) :
    ∃ R : Finset (Fin n), R ⊆ J ∧ R.card ≤ l₀ ∧
      ((l₀:ℝ)*b^2 ≤ ∑ i ∈ R, min (b^2) ((a i)^2) ∨
       b^2 ≤ 4*κ^2 * ∑ i ∈ J, min (b^2) ((a i)^2)) := by
  obtain ⟨S,s,hsub,hdis,hpos,hb,hdec,hlo,_⟩ := h
  by_cases hbig : ∀ i < l₀, ∃ r ∈ S i, b^2 ≤ (a r)^2
  · choose r hr hr' using fun i : Fin l₀ => hbig i i.isLt
    have hinj : Function.Injective r := by
      intro i j he
      by_contra hne
      have hd := hdis i i.isLt j j.isLt (fun hh => hne (Fin.ext hh))
      exact disjoint_left.mp hd (hr i) (he.symm ▸ hr j)
    have hc : (univ.image r).card = l₀ := by
      rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
    refine ⟨univ.image r,?_,hc.le,Or.inl ?_⟩
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact hsub i i.isLt (hr i)
    · rw [sum_image hinj.injOn]
      simp [min_eq_left (hr' _)]
  push Not at hbig
  obtain ⟨i,hi,hsmall⟩ := hbig
  refine ⟨∅,empty_subset _,Nat.zero_le _,Or.inr ?_⟩
  have hlast : s (l₀-1) ≤ s i := by
    have hd := hdec i (l₀-1-i) (by omega)
    rw [show i+(l₀-1-i) = l₀-1 by omega] at hd
    exact hd.trans (div_le_self (hpos i hi).le (one_le_pow₀ (by norm_num)))
  have hm : (s (l₀-1))^2 ≤ 4 * ∑ r ∈ J, min (b^2) ((a r)^2) := by
    have hsum : (∑ r ∈ S i, (a r)^2) ≤ ∑ r ∈ J, min (b^2) ((a r)^2) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (hsub i hi)
        (fun _ _ _ => le_min (sq_nonneg _) (sq_nonneg _)))
      exact sum_le_sum fun r hr => le_min (hsmall r hr).le le_rfl
    linarith only [hlo i hi,hsum,sq_nonneg (s i),
      pow_le_pow_left₀ (hpos (l₀-1) (by omega)).le hlast 2]
  calc
    b^2 = κ^2 * (s (l₀-1))^2 := by rw [hb i hi,mul_pow]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg κ)]

theorem Prepared.reserve {a : Fin k → Fin n → ℝ} {P : Finset (Fin n)}
    (u : Prepared a P l₀ t p Wu W₀ κ) :
    ∃ R : Finset (Fin n), R ⊆ u.J ∧ R.card ≤ k*l₀ ∧ ∀ j ∈ u.H,
      (l₀:ℝ)*(u.b j)^2 ≤ ∑ i ∈ R, min ((u.b j)^2) ((a j i)^2) ∨
      (u.b j)^2 ≤ 4*κ^2 * ∑ i ∈ u.J, min ((u.b j)^2) ((a j i)^2) := by
  choose R hR hc hcase using fun j : u.H => (u.blocks j j.property).reserve
  refine ⟨univ.biUnion R,biUnion_subset.mpr (fun j _ => hR j),?_,?_⟩
  · apply (card_biUnion_le_card_mul univ R l₀ (fun j _ => hc j)).trans
    simp only [card_univ,Fintype.card_coe]
    exact Nat.mul_le_mul_right _ (by simpa using card_le_univ u.H)
  · intro j hj
    rcases hcase ⟨j,hj⟩ with h|h
    · exact Or.inl (h.trans (sum_le_sum_of_subset_of_nonneg
        (subset_biUnion_of_mem R (mem_univ _))
        (fun _ _ _ => le_min (sq_nonneg _) (sq_nonneg _))))
    · exact Or.inr h

end Slicing.Manuscript.Marks
end
end

@[expose] public section

/-! # Supplemental reservation of coordinates

The existing set R is kept. Each coordinate of J is sampled independently
with probability r, allowing overlap with R. The two estimates bound the
expected size and the probability that a row receives too little mass.
-/
noncomputable section
namespace Slicing.Manuscript
open Finset Joint
variable {n : ℕ} {r d δ : ℝ}

def extraReserve (R J : Finset (Fin n)) (v : Vertex n) : Finset (Fin n) :=
  R ∪ J.filter (fun i => v i)

def reserveLaw (r : ℝ) : Vertex n → ℝ :=
  Independent.mass (n := n) (fun _ => 2*r-1)

theorem reserveLaw_nonneg (hr : 0 ≤ r) (hr' : r ≤ 1) (v : Vertex n) :
    0 ≤ reserveLaw r v :=
  Independent.nonneg (x := fun _ => 2*r-1)
    (fun _ => abs_le.mpr ⟨by linarith,by linarith⟩) v

theorem reserveLaw_total (r : ℝ) : ∑ v : Vertex n, reserveLaw r v = 1 :=
  Independent.total _

theorem reserve_mean (J : Finset (Fin n)) (a : Fin n → ℝ) (r : ℝ) :
    ∑ v : Vertex n, reserveLaw r v * (∑ i ∈ J.filter (fun i => v i), a i) =
      r * ∑ i ∈ J, a i := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  erw [Independent.coord (fun _ => 2*r-1) i (fun b => if b then a i else 0)]
  simp [Independent.prob,Independent.bit]

theorem reserve_card (R J : Finset (Fin n)) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∑ v : Vertex n, reserveLaw r v * ((extraReserve R J v).card : ℝ) ≤
      (R.card : ℝ) + r * J.card := by
  have h (v : Vertex n) : ((extraReserve R J v).card : ℝ) ≤
      (R.card : ℝ) + (J.filter (fun i => v i)).card := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (card_union_le _ _)
  have hm : ∑ v : Vertex n, reserveLaw r v * ((J.filter (fun i => v i)).card : ℝ) =
      r * J.card := by simpa using reserve_mean J (fun _ => 1) r
  refine (sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h v) (reserveLaw_nonneg hr hr' v)).trans_eq ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,reserveLaw_total,one_mul,hm]

/-- The membership indicator is (1 + sign)/2. After centering it,
the product law gives the exact variance even for signed weights. -/
theorem reserve_variance (J : Finset (Fin n)) (a : Fin n → ℝ) (r : ℝ) :
    ∑ v : Vertex n, reserveLaw r v *
      ((∑ i ∈ J.filter (fun i => v i), a i) - r * ∑ i ∈ J, a i)^2 =
      r*(1-r) * ∑ i ∈ J, (a i)^2 := by
  let x : Fin n → ℝ := fun _ => 2*r-1
  let b : Fin n → ℝ := fun i => if i ∈ J then a i/2 else 0
  have h (v : Vertex n) :
      (∑ i ∈ J.filter (fun i => v i), a i) - r * ∑ i ∈ J, a i =
        b ⬝ᵥ (point v - x) := by
    rw [sum_filter,mul_sum,← sum_sub_distrib,dotProduct]
    refine sum_subset_zero_on_sdiff (subset_univ _) ?_ ?_
    · intro i hi
      simp [b,(mem_sdiff.mp hi).2]
    · intro i hi
      simp only [b,hi,ite_true,Pi.sub_apply,point,x]
      cases v i <;> simp <;> ring
  simp_rw [h]
  erw [Independent.variance_exact x b]
  rw [mul_sum]
  symm
  refine sum_subset_zero_on_sdiff (subset_univ _) ?_ ?_
  · intro i hi
    simp [b,(mem_sdiff.mp hi).2]
  · intro i hi
    simp only [b,hi,ite_true,x]
    ring

/-- A one-sided bound for the capped squared entries in a row. It applies
without a disjointness assumption on the two sets of coordinates. -/
theorem reserve_tail (R J : Finset (Fin n)) (a : Fin n → ℝ)
    (hd : 0 < d) (hr : 0 < r) (hr' : r ≤ 1) (hδ : 0 < δ)
    (hmass : d^2 ≤ 4*δ^2*r * ∑ i ∈ J, min (d^2) ((a i)^2)) :
    ∑ v : Vertex n, reserveLaw r v *
      (if 8*δ^2*(∑ i ∈ extraReserve R J v, min (d^2) ((a i)^2)) < d^2
       then (1 : ℝ) else 0) ≤ 16*δ^2 := by
  let b (i : Fin n) := min (d^2) ((a i)^2)
  let μ := r * ∑ i ∈ J, b i
  let X (v : Vertex n) := ∑ i ∈ J.filter (fun i => v i), b i
  let I (v : Vertex n) : ℝ :=
    if 8*δ^2*(∑ i ∈ extraReserve R J v, b i) < d^2 then 1 else 0
  have hb (i) : 0 ≤ b i := le_min (sq_nonneg _) (sq_nonneg _)
  have hμ : d^2 ≤ 4*δ^2*μ := by
    rw [mul_assoc] at hmass
    exact hmass
  have hpos : 0 < μ :=
    pos_of_mul_pos_right ((sq_pos_of_pos hd).trans_le hμ) (by positivity)
  have hI (v : Vertex n) : I v * μ^2 ≤ 4*(X v-μ)^2 := by
    unfold I
    split_ifs with h
    · have hv : X v ≤ ∑ i ∈ extraReserve R J v, b i :=
        sum_le_sum_of_subset_of_nonneg subset_union_right (fun i _ _ => hb i)
      have hlt : 2*X v ≤ μ := by
        apply le_of_mul_le_mul_left _ (show 0 < 4*δ^2 by positivity)
        linarith only [h,hμ,mul_le_mul_of_nonneg_left hv (show 0 ≤ 8*δ^2 by positivity)]
      have hs := pow_le_pow_left₀ hpos.le (show μ ≤ 2*(μ-X v) by linarith only [hlt]) 2
      linarith only [hs]
    · rw [zero_mul]; positivity
  have hsq : (∑ i ∈ J, (b i)^2) ≤ d^2 * ∑ i ∈ J, b i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [sq]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hb i)
  have hvar : ∑ v : Vertex n, reserveLaw r v * (X v-μ)^2 ≤ d^2*μ := by
    apply (reserve_variance J b r).trans_le
    calc
      _ ≤ r * ∑ i ∈ J, (b i)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr.le
          (sub_le_self _ hr.le)) (sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ r * (d^2 * ∑ i ∈ J, b i) := mul_le_mul_of_nonneg_left hsq hr.le
      _ = _ := by unfold μ; ring
  change ∑ v : Vertex n, reserveLaw r v * I v ≤ 16*δ^2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
  calc
    _ = ∑ v : Vertex n, reserveLaw r v * (I v * μ^2) := by
      rw [sum_mul]
      simp only [mul_assoc]
    _ ≤ ∑ v : Vertex n, reserveLaw r v * (4*(X v-μ)^2) :=
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hI v) (reserveLaw_nonneg hr.le hr' v)
    _ = 4 * ∑ v : Vertex n, reserveLaw r v * (X v-μ)^2 := by
      rw [mul_sum]
      exact sum_congr rfl fun v _ => mul_left_comm _ _ _
    _ ≤ _ := by linarith only [hvar,mul_le_mul_of_nonneg_right hμ hpos.le]

end Slicing.Manuscript
end
end

@[expose] public section

/-! # A reservation with controlled size and exceptional set -/
noncomputable section
namespace Slicing.Manuscript.Marks
open Finset
variable {n k l t : ℕ} {p Wu W₀ κ r δ : ℝ} {P : Finset (Fin n)}
    {a : Fin k → Fin n → ℝ} (u : Prepared a P l t p Wu W₀ κ)

def Prepared.thin {δ : ℝ} (S : Finset (Fin n)) := u.H.filter fun j =>
    8*δ^2*(∑ i ∈ S, min ((u.b j)^2) ((a j i)^2)) < (u.b j)^2

theorem Prepared.select (hr : 0 < r) (hr' : r ≤ 1) (hd : 0 < δ)
    (hκ : κ^2 = δ^2*r) (hl : 1 ≤ 8*δ^2*l) (w : ℝ) :
    ∃ S ⊆ u.J, ((u.thin (δ:=δ) S).card:ℝ) + 4*w^2*S.card ≤
      16*δ^2*k + 4*w^2*(k*l + r*u.J.card) := by
  obtain ⟨R,hR,hcard,hcases⟩ := u.reserve
  let S := extraReserve R u.J
  let D (v : Vertex n) := u.thin (δ:=δ) (S v)
  let F (v : Vertex n) := (D v).card + 4*w^2*(S v).card
  have hprob (j) (hj : j ∈ u.H) :
      (∑ v : Vertex n, reserveLaw r v * (if
        8*δ^2*(∑ i ∈ S v, min ((u.b j)^2) ((a j i)^2)) < (u.b j)^2
          then (1:ℝ) else 0)) ≤ 16*δ^2 := by
    rcases hcases j hj with h|h
    · have hh (v) : (u.b j)^2 ≤ 8*δ^2*(∑ i ∈ S v, min ((u.b j)^2) ((a j i)^2)) := by
        have hs : R ⊆ S v := subset_union_left
        have ht := h.trans (sum_le_sum_of_subset_of_nonneg hs
          (fun _ _ _ => le_min (sq_nonneg _) (sq_nonneg _)))
        exact le_trans (by rw [← mul_assoc]; exact le_mul_of_one_le_left (sq_nonneg _) hl)
          (mul_le_mul_of_nonneg_left ht (by positivity))
      simp only [ite_eq_right (not_lt.mpr (hh _)),mul_zero,sum_const_zero]
      positivity
    · rw [hκ,← mul_assoc] at h
      exact reserve_tail R u.J (a j) (u.positive j hj) hr hr' hd h
  have hD : (∑ v : Vertex n, reserveLaw r v * (D v).card) ≤ 16*δ^2*k := by
    have hlim := sum_le_sum hprob
    rw [sum_const,nsmul_eq_mul] at hlim
    have hc : (u.H.card:ℝ) ≤ k := Nat.cast_le.mpr (by simpa using card_le_univ u.H)
    rw [mul_comm (16*δ^2)]
    refine le_trans ?_ (hlim.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
    rw [sum_comm (s:=u.H)]
    refine sum_le_sum fun v _ => ?_
    rw [← mul_sum]
    simp [D,Prepared.thin]
  obtain ⟨v,_,hv⟩ := exists_min_image univ F univ_nonempty
  refine ⟨S v,union_subset hR (filter_subset _ _),?_⟩
  change F v ≤ _
  have hc : (R.card:ℝ) ≤ (k:ℝ)*l := by exact_mod_cast hcard
  have hle : F v ≤ ∑ z, reserveLaw r z * F z := by
    calc
      _ = ∑ z : Vertex n, reserveLaw r z * F v := by rw [← sum_mul,reserveLaw_total,one_mul]
      _ ≤ _ := sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hv z hz)
        (reserveLaw_nonneg hr.le hr' z)
  refine hle.trans ?_
  simp only [F,mul_add (reserveLaw r _),sum_add_distrib]
  refine add_le_add hD ?_
  simp_rw [mul_left_comm (reserveLaw r _) (4*w^2), ← mul_sum]
  exact mul_le_mul_of_nonneg_left ((reserve_card R u.J hr.le hr').trans
    (add_le_add hc le_rfl)) (by positivity)

end Slicing.Manuscript.Marks
end
end

@[expose] public section

/-! # Independent signing of the reserved coordinates in the early case of §9

The same sign vector controls the number of stopped rows left in their
intervals and the number of unmarked rows displaced by more than 1/2. -/
noncomputable section
namespace Slicing.Manuscript
open Finset Slicing.Joint Slicing.Joint.Independent

variable {n k m : ℕ} {x : Fin n → ℝ} {δ w : ℝ}

private theorem early_interval (hx : ∀ i, |x i| ≤ 1/2) (R : Finset (Fin n))
    (a : Fin n → ℝ) (b : ℝ) {d : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ)
    (h : d^2 ≤ 8*δ^2 * (∑ i ∈ R, min (d^2) ((a i)^2))) :
    (∑ v, mass x v * (if |(∑ i ∈ R, a i * point v i) - b| < d then (1:ℝ) else 0)) ≤ 16*δ := by
  let c (i) := if i ∈ R then a i else 0
  have hs (v : Vertex n) : score c b (point v) = (∑ i ∈ R, a i * point v i) - b := by
    simp [score,c,ite_mul]
  have hcap : ∑ i ∈ R, min (d^2) ((a i)^2) = ∑ i, (cap d (c i))^2 := by
    rw [← sum_subset (subset_univ R) (f:= fun i => (cap d (c i))^2) (by
      intro i _ hi
      simp [c,hi,cap_sq hd,sq_nonneg])]
    exact sum_congr rfl fun i hi => by simp only [cap_sq hd,c,hi,ite_true]
  have hv (i) : 1/2 ≤ 1 - (x i)^2 := by
    have he : (x i)^2 ≤ (1/2 : ℝ)^2 := sq_le_sq.mpr ((hx i).trans (le_abs_self _))
    linarith
  have hu : (∑ i, (cap d (c i))^2) ≤ 2 * ∑ i, (cap d (c i))^2 * (1 - (x i)^2) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      linarith only [mul_le_mul_of_nonneg_left (hv i) (sq_nonneg (cap d (c i)))]
  have hm := interval (fun i => (hx i).trans (by norm_num : (1:ℝ)/2 ≤ 1)) c b hd
  let p := probInterval x c b d
  have hh : p^2 * (∑ i, (cap d (c i))^2) ≤ 32*d^2 := by
    linarith only [hm,mul_le_mul_of_nonneg_left hu (sq_nonneg p)]
  rw [hcap] at h
  have h1 : p^2 * d^2 ≤ (16*δ)^2 * d^2 := by
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg p),
      mul_le_mul_of_nonneg_left hh (sq_nonneg δ)]
  have h2 := le_of_mul_le_mul_right h1 (sq_pos_of_pos hd)
  have hp := (le_abs_self p).trans (abs_le_of_sq_le_sq h2 (by positivity))
  simpa only [p,probInterval,hs] using hp

private theorem early_moved (hx : ∀ i, |x i| ≤ 1) (R : Finset (Fin n)) (a : Fin n → ℝ) :
    ∑ v, mass x v * (if (1:ℝ)/2 < |∑ i ∈ R, a i * (point v i - x i)| then (1:ℝ) else 0) ≤
      4 * ∑ i ∈ R, (a i)^2 := by
  let c (i) := if i ∈ R then a i else 0
  have h := variance x c
  have e (v : Vertex n) : (c ⬝ᵥ (point v - x)) = ∑ i ∈ R, a i * (point v i - x i) := by
    simp [dotProduct,c,ite_mul]
  have e' : ∑ i, (c i)^2 = ∑ i ∈ R, (a i)^2 := by simp [c,ite_pow]
  simp_rw [e,e'] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [mul_left_comm 4]
  apply mul_le_mul_of_nonneg_left _ (nonneg hx v)
  split
  next hh =>
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hh.le 2
    rw [sq_abs] at ht
    linarith only [ht]
  next => positivity

private theorem count_early {ι : Type} (s : Finset ι)
    (P : Vertex n → ι → Prop) [∀ v i, Decidable (P v i)]
    {c : ι → ℝ} (h : ∀ i ∈ s, (∑ v, mass x v * (if P v i then (1:ℝ) else 0)) ≤ c i) :
    (∑ v, mass x v * ((s.filter (P v)).card : ℝ)) ≤ ∑ i ∈ s, c i := by
  have e (v : Vertex n) : ((s.filter (P v)).card : ℝ) =
      ∑ i ∈ s, (if P v i then (1:ℝ) else 0) := by simp
  simp_rw [e,mul_sum]
  rw [sum_comm]
  exact sum_le_sum h

private theorem early_mean (hx : ∀ i, |x i| ≤ 1) (f : Vertex n → ℝ) {c : ℝ}
    (h : (∑ v, mass x v * f v) ≤ c) : ∃ v, f v ≤ c := by
  obtain ⟨v,_,hv⟩ := exists_min_image univ f univ_nonempty
  refine ⟨v,le_trans ?_ h⟩
  calc
    _ = ∑ z, mass x z * f v := by rw [← sum_mul,total,one_mul]
    _ ≤ _ := sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hv z hz) (nonneg hx z)

/-- The stopped and unmarked counts are bounded jointly under the product
law of signs with prescribed means. -/
theorem early_fixed (d : Fin k → ℝ) (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (G : Finset (Fin k)) (A : Fin m → Fin n → ℝ) (R : Finset (Fin n))
    (hx : ∀ i, |x i| ≤ 1/2) (hδ : 0 < δ) (hw : ∀ i ∈ R, ∑ j, (A j i)^2 ≤ w^2)
    (hg : ∀ j ∈ G, 0 < d j ∧
      (d j)^2 ≤ 8*δ^2 * (∑ i ∈ R, min ((d j)^2) ((a j i)^2))) :
    ∃ v : Vertex n,
      ((G.filter (fun j => |(∑ i ∈ R, a j i * point v i) - b j| < d j)).card : ℝ) +
      ((univ.filter (fun j => (1:ℝ)/2 < |∑ i ∈ R, A j i * (point v i - x i)|)).card : ℝ)
        ≤ 16*δ*G.card + 4*w^2*R.card := by
  have hx' (i) := (hx i).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  apply early_mean hx'
  simp_rw [mul_add,sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine (count_early G _ (c:=fun _ => 16*δ) (x:=x) (fun j hj =>
      early_interval hx R (a j) (b j) (hg j hj).1 hδ.le (hg j hj).2)).trans ?_
    simp [mul_comm]
  · refine (count_early univ _ (c:=fun j => 4*∑ i ∈ R, (A j i)^2) (x:=x)
      (fun j _ => early_moved hx' R (A j))).trans ?_
    rw [← mul_sum,sum_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum hw).trans_eq (by simp [mul_comm])) (by norm_num)

end Slicing.Manuscript
end
end

@[expose] public section

/-! # Combining the two sign choices in an early step of §9 -/
noncomputable section
namespace Slicing.Manuscript
open Finset

variable {n m k : ℕ}

private theorem early_nonreserved (S : Finset (Fin n)) (x : Fin n → ℝ)
    (hx : ∀ i ∈ S, |x i| ≤ 1/2) (A : Fin m → Fin n → ℝ) {w : ℝ}
    (hA : ∀ i ∈ S, ∑ j, (A j i)^2 ≤ w^2) (hw : 0 < w) (hw' : 144*w ≤ 1) :
    ∃ u : Vertex n, ∀ j, |∑ i ∈ S, A j i * (point u i - x i)| ≤ 1/2 := by
  let B (j : Fin m) (i : Fin n) := if i ∈ S then A j i / w else 0
  let y (i : Fin n) := if i ∈ S then x i else 0
  have hy (i) : |y i| ≤ 1 := by
    by_cases hi : i ∈ S
    · simpa only [y,ite_eq_left hi] using (hx i hi).trans (by norm_num : (1:ℝ)/2 ≤ 1)
    · simp [y,hi]
  have hB (i) : ∑ j, (B j i)^2 ≤ 1 := by
    by_cases hi : i ∈ S
    · simp only [B,ite_eq_left hi,div_pow,← sum_div]
      exact (div_le_one (sq_pos_of_pos hw)).mpr (hA i hi)
    · simp [B,hi]
  obtain ⟨u,hu⟩ := linear72 B y hy hB
  refine ⟨u,fun j => ?_⟩
  have he : (∑ i, B j i * (point u i - y i)) =
      (∑ i ∈ S, A j i * (point u i - x i)) / w := by
    rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [B,hi]),sum_div]
    exact sum_congr rfl fun i hi => by simp only [B,y,ite_eq_left hi,div_mul_eq_mul_div]
  have hh := hu j
  rw [he,abs_div,abs_of_pos hw,div_le_iff₀ hw] at hh
  linarith only [hh,hw']

/-- The nonreserved choice shifts the interval centers and contributes
at most 1/2 to each ordinary error. The reserved signer is applied to
the shifted centers. Its two counts then bound the final counts. -/
theorem early_assemble (J R : Finset (Fin n)) (hR : R ⊆ J)
    (x : Fin n → ℝ) (hx : ∀ i ∈ J, |x i| ≤ 1/2)
    (A : Fin m → Fin n → ℝ) {w : ℝ}
    (hA : ∀ i ∈ J, ∑ j, (A j i)^2 ≤ w^2) (hw : 0 < w) (hw' : 144*w ≤ 1)
    (a : Fin k → Fin n → ℝ) (d b : Fin k → ℝ) (G : Finset (Fin k)) (K : ℝ)
    (hres : ∀ b' : Fin k → ℝ, ∃ v : Vertex n,
      ((G.filter (fun j => |(∑ i ∈ R, a j i * point v i) - b' j| < d j)).card:ℝ) +
      ((univ.filter (fun j => (1:ℝ)/2 < |∑ i ∈ R, A j i * (point v i - x i)|)).card:ℝ) ≤ K) :
    ∃ v : Vertex n,
      ((G.filter (fun j => |(∑ i ∈ J, a j i * point v i) - b j| < d j)).card:ℝ) +
      ((univ.filter (fun j => (1:ℝ) < |∑ i ∈ J, A j i * (point v i - x i)|)).card:ℝ) ≤ K := by
  obtain ⟨u,hu⟩ := early_nonreserved (J \ R) x (fun i hi => hx i (mem_sdiff.mp hi).1)
    A (fun i hi => hA i (mem_sdiff.mp hi).1) hw hw'
  let b' (j) := b j - ∑ i ∈ J \ R, a j i * point u i
  obtain ⟨v,hv⟩ := hres b'
  let z : Vertex n := fun i => if i ∈ R then v i else u i
  have he (f : Fin n → ℝ → ℝ) :
      (∑ i ∈ J, f i (point z i)) =
      (∑ i ∈ J \ R, f i (point u i)) + (∑ i ∈ R, f i (point v i)) := by
    rw [← sum_sdiff hR]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl fun i hi => by simp [z,point,(mem_sdiff.mp hi).2]
    · exact sum_congr rfl fun i hi => by simp [z,point,hi]
  refine ⟨z,le_trans (add_le_add (Nat.cast_le.mpr (card_le_card ?_))
    (Nat.cast_le.mpr (card_le_card ?_))) hv⟩
  · intro j hj
    obtain ⟨hg,hj⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hg,?_⟩
    rw [he (fun i t => a j i * t)] at hj
    unfold b'
    convert hj using 2
    ring
  · intro j hj
    obtain ⟨hg,hj⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hg,?_⟩
    rw [he (fun i t => A j i * (t - x i))] at hj
    have hh := hj.trans_le (abs_add_le _ _)
    linarith only [hh,hu j]

end Slicing.Manuscript
end
end

@[expose] public section

/-! # First signing by independent reservation followed by linear discrepancy
All probability spaces in this argument are finite. -/
noncomputable section
namespace Slicing.Manuscript
open Finset
variable {n m k l t : ℕ} {p Wu W₀ κ r δ w : ℝ} {P : Finset (Fin n)}
    {a : Fin k → Fin n → ℝ}

def signedRate (δ w : ℝ) (l : ℕ) := 16*δ^2 + 16*δ + 4*w^2*(l+1)

theorem Marks.Prepared.early_sign (u : Marks.Prepared a P l t p Wu W₀ κ)
    (hr : 0 < r) (hr' : r ≤ 1) (hd : 0 < δ) (hκ : κ^2 = δ^2*r)
    (hl : 1 ≤ 8*δ^2*l) (b : Fin k → ℝ)
    (x : Fin n → ℝ) (hx : ∀ i ∈ u.J, |x i| ≤ 1/2)
    (A : Fin m → Fin n → ℝ) (hA : ∀ i ∈ u.J, ∑ j, (A j i)^2 ≤ w^2)
    (hw : 0 < w) (hw' : 144*w ≤ 1) :
    ∃ v : Vertex n,
      ((u.H.filter (fun j => |(∑ i ∈ u.J, a j i * point v i) - b j| < u.b j)).card:ℝ) +
      ((univ.filter (fun j => (1:ℝ) < |∑ i ∈ u.J, A j i * (point v i - x i)|)).card:ℝ) ≤
        signedRate δ w l * (k+r*u.J.card) := by
  obtain ⟨S,hS,hsize⟩ := u.select hr hr' hd hκ hl w
  let D := u.thin (δ:=δ) S
  let G := u.H \ D
  have hG (j) (hj : j ∈ G) : 0 < u.b j ∧
      (u.b j)^2 ≤ 8*δ^2*(∑ i ∈ S, min ((u.b j)^2) ((a j i)^2)) := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hj
    exact ⟨u.positive j hm,le_of_not_gt fun h => hn (mem_filter.mpr ⟨hm,h⟩)⟩
  let y := fun i => if i ∈ u.J then x i else 0
  have hy (i) : |y i| ≤ 1/2 := by
    by_cases hi : i ∈ u.J
    · simpa only [y,ite_eq_left hi] using hx i hi
    · simp [y,hi]
  apply early_assemble u.J S hS x hx A hA hw hw' a u.b b u.H
  intro b'
  obtain ⟨v,hv⟩ := early_fixed u.b a b' G A S hy hd (w:=w) (fun i hi => hA i (hS hi)) hG
  have he (j) : (∑ i ∈ S, A j i * (point v i - y i)) =
      ∑ i ∈ S, A j i * (point v i - x i) :=
    sum_congr rfl fun i hi => by simp [y,hS hi]
  simp_rw [he] at hv
  let bad (j) := |(∑ i ∈ S, a j i * point v i) - b' j| < u.b j
  have hcard : ((u.H.filter bad).card:ℝ) ≤ (D.card:ℝ) + (G.filter bad).card := by
    have hsub : u.H.filter bad ⊆ D ∪ G.filter bad := by
      intro j hj
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      by_cases hh : j ∈ D
      · exact mem_union_left _ hh
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hj,hh⟩,hj'⟩)
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hg : (G.card:ℝ) ≤ k := Nat.cast_le.mpr (by simpa using card_le_univ G)
  refine ⟨v, (add_le_add hcard le_rfl).trans ?_⟩
  rw [add_assoc]
  refine (add_le_add le_rfl hv).trans ?_
  change (D.card:ℝ) + 4*w^2*S.card ≤ _ at hsize
  unfold signedRate
  linarith only [hsize,mul_le_mul_of_nonneg_left hg hd.le,
    show 0 ≤ w^2*k by positivity,
    show 0 ≤ (16*δ^2+16*δ+4*w^2*l)*r*u.J.card by positivity]

end Slicing.Manuscript
end
end

@[expose] public section

/-! # Signing the first restriction and bounding the failures
Every chosen coordinate has one fixed sign, independent of the outgoing
test. The signed point is expressed in the original affine coordinates. -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

structure SigningScale (c : Constants) (l : ℕ) where
  w : ℝ
  lpos : 0 < l
  wpos : 0 < w
  small : 144*w ≤ 1
  enough : 1 ≤ 8*c.δ^2*l
  upper : c.cw^2 + (c.cu/Real.sqrt c.J/c.ce)^2 ≤ w^2
  rate : signedRate c.δ w l ≤ 1/8
  width : 4*(c.cw*c.ce)^2 ≤ c.C

namespace FirstPrepared
variable (q : FirstPrepared a b c l)

theorem charged_marks (hs : c.firstTotal < slack n k) (hc : 1/(T n)^4 ≤ c.cR)
    (hu : 82944*(c.cu/Real.sqrt c.J)^2 ≤ T n) :
    BudgetRun.MarkCases (c.markFactor+1) (T n) (slack n k) (1/100) q.f.o.budget
      q.f.E 0 q.f.V 0 k q.f.o.deferred.card q.markBound 0 := by
  have ht := q.f.o.large.tp
  have hv := q.f.V_pos
  have hm := zero_lt_one.trans_le q.f.m_ge
  refine Or.inl ⟨q.f.mStar,le_mul_of_one_le_left (by positivity) c.M_ge,
    one_div_le_one_div_of_le (by norm_num) q.f.o.large.ht,rfl,?_⟩
  unfold markBound FirstLevels.X
  have h := q.f.marks_count (q.g.count _ (endpoint_mem _)) hc hu
  linarith only [q.supplemental hs,h,show 0 ≤ q.f.V/q.f.mStar by positivity,
    show 0 ≤ T n*q.f.V/q.f.mStar by positivity]

def before (j : Fin k) := RealMove.eval q.f.o.data.test q.f.w.D j
def shift (v : Vertex n) (j : Fin k) :=
  ∑ i ∈ q.u.J, q.f.o.data.test.normal j i * (point v i - q.z i)

def after (v : Vertex n) (j : Fin k) := q.before j + q.shift v j
def newPoint (v : Vertex n) (i : Fin n) := if i ∈ q.u.J then point v i else q.z i
def index (j : Fin q.g.X.card) := q.g.X.orderEmbOfFin rfl j

def center (j : Fin q.g.X.card) :=
  (∑ i ∈ q.u.J, q.g.markRow j i * q.z i) - q.before (q.index j)

def deferred (v : Vertex n) :=
  q.u.H.filter fun j => |q.after v (q.index j)| < q.u.b j

def failed (v : Vertex n) :=
  univ.filter fun j => (1:ℝ) < |∑ i ∈ q.u.J, q.A j i * (point v i - q.z i)|

def exceptions (v : Vertex n) := q.g.X ∪ q.failed v

theorem signed_form (v : Vertex n) (j) :
    q.after v (q.index j) = (∑ i ∈ q.u.J, q.g.markRow j i * point v i) - q.center j := by
  unfold after shift center
  simp only [mul_sub,sum_sub_distrib]
  simp only [FirstLevels.markRow,index]
  ring

theorem sign (s : SigningScale c l) :
    ∃ v : Vertex n, ((q.deferred v).card:ℝ) + (q.failed v).card ≤ signedRate c.δ s.w l * q.markBound := by
  have h := q.f.o.large
  obtain ⟨v,hv⟩ := q.u.early_sign h.rate_pos h.rate_le c.δ_pos h.kappa_sq
    s.enough q.center q.z q.z_bound q.A (fun i hi => (q.column_bound i hi).trans s.upper)
    s.wpos s.small
  refine ⟨v,?_⟩
  simp only [deferred,signed_form]
  exact hv

theorem old_point (v : Vertex n) (i) (hi : i ∈ q.f.o.prepared.J) :
    q.newPoint v i = q.f.o.point₀ i := by
  have hn : i ∉ q.u.J := fun h => (mem_sdiff.mp (q.fresh h)).2 hi
  simp [newPoint,hn,z,q.f.zero i hi]

theorem pinned (v : Vertex n) (i) (hi : i ∈ q.fixed) :
    |q.newPoint v i| = 1 := by
  rcases mem_union.mp hi with h|h
  · rw [q.old_point v i h]
    exact q.f.o.fixed_sign _ h
  · cases hv : v i <;> simp [newPoint,h,point,hv]

theorem outside (v : Vertex n) (i) (hi : i ∉ q.fixed) : q.newPoint v i = q.z i :=
  ite_eq_right (fun he => hi (mem_union_right _ he))

theorem score_id (v : Vertex n) (j) :
    score (a j) (b j) (q.newPoint v) / massFree (a j) q.f.o.prepared.J = q.after v j := by
  let r := massFree (a j) q.f.o.prepared.J
  have hd (i) :
      a j i * q.newPoint v i / r = a j i * q.f.o.point₀ i / r +
      q.f.o.data.test.normal j i * q.f.w.D i +
      (if i ∈ q.u.J then q.f.o.data.test.normal j i * (point v i - q.z i) else 0) := by
    by_cases h : i ∈ q.f.o.prepared.J
    · rw [q.old_point v i h]
      simp [Opening.data,onFace,h]
    by_cases h' : i ∈ q.u.J <;>
      simp only [newPoint,h',ite_true,ite_false,z,Opening.data,onFace,h,r] <;> ring
  have hs := sum_congr (s₁:=univ) rfl (fun i _ => hd i)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter] at hs
  unfold after before shift RealMove.eval
  rw [show q.f.o.data.test.value j = score (a j) (b j) q.f.o.point₀ / r from rfl]
  unfold score
  change (_ - b j) / r = _
  rw [sub_div,sub_div,sum_div,sum_div,hs]
  ring

theorem surviving {j} {v : Vertex n} (hj : j ∉ q.exceptions v) (hr : q.ρ ≤ 1/4) :
    3/4 * |q.before j| ≤ |q.after v j| ∧ |q.after v j| ≤ 5/4 * |q.before j| := by
  have hm : j ∉ q.g.X := fun h => hj (mem_union_left _ h)
  have he : |∑ i ∈ q.u.J, q.A j i * (point v i-q.z i)| ≤ 1 := by
    exact le_of_not_gt fun h => hj (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hu : |q.shift v j| ≤ |q.before j|/4 := q.quarter hm v he hr
  unfold after
  constructor
  · have hh := abs_sub (q.before j + q.shift v j) (q.shift v j)
    rw [add_sub_cancel_right] at hh
    linarith
  · linarith [abs_add_le (q.before j) (q.shift v j)]

theorem outside_sep {j} {v : Vertex n} (hj : j ∉ q.exceptions v) (hr : q.ρ ≤ 1/4) :
    0 < |score (a j) (b j) (q.newPoint v)| := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr q.f.o.large.hn
  have hb : 0 < |q.before j| := (by positivity : (0:ℝ) < 1/(n:ℝ)^3).trans_le
    (q.g.separated (fun h => hj (mem_union_left _ h)))
  have ha := (mul_pos (by norm_num) hb).trans_le (q.surviving hj hr).1
  rw [← q.score_id v j] at ha
  exact abs_pos.mpr (fun he => by simp [he] at ha)

def deferredOut (v : Vertex n) := (q.deferred v).image q.index ∪ q.failed v

theorem deferred_sub (v : Vertex n) : q.deferredOut v ⊆ q.exceptions v := by
  refine union_subset_union ?_ (Subset.refl _)
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact q.g.X.orderEmbOfFin_mem rfl i

theorem mark_nn : 0 ≤ q.markBound :=
  add_nonneg (Nat.cast_nonneg _) (mul_nonneg q.f.o.large.rate_pos.le (Nat.cast_nonneg _))

theorem signed_columns (s : SigningScale c l) (v : Vertex n) (hr : q.ρ ≤ 1/4)
    (i : Fin n) (hi : i ∉ q.fixed) :
    (∑ j ∈ univ \ q.exceptions v,
      (a j i)^2 / (score (a j) (b j) (q.newPoint v))^2) ≤ c.C * eta2 n k := by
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
  have ht := q.f.o.large.tp
  refine (hsum.trans (mul_le_mul_of_nonneg_left hbound (by norm_num))).trans ?_
  rw [Constants.W₁,mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ T n^3),
    show 4 * ((c.cw*c.ce)^2 * lam n k^2 * T n^3) = 4*(c.cw*c.ce)^2 * W1sq n k by
      unfold W1sq; ring]
  exact mul_le_mul s.width (W1sq_le_eta2 q.f.o.large.hl)
    (by unfold W1sq; positivity) (zero_le_one.trans c.C_ge)

end FirstPrepared
end Slicing.Manuscript
end
end

@[expose] public section

/-! # Restricting a future test to the first signed face

Both the displacement and covariance are supported on the free coordinates.
Changing the row normalization rescales the regularizer by the ratio of
the new and old free lengths. The common logarithmic term cancels exactly.
-/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove Slicing.Frame
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

namespace FirstPrepared
variable (q : FirstPrepared a b c l)

def maskD (D : Fin n → ℝ) (i : Fin n) := if i ∈ q.fixed then 0 else D i

def maskU (U : Fin n → Fin n → ℝ) (i : Fin n) := if i ∈ q.fixed then 0 else U i

def faceRatio (j : Fin k) := massFree (a j) q.fixed / massFree (a j) q.f.o.prepared.J

theorem maskD_large (D : Fin n → ℝ) (i) (hi : i ∈ q.f.w.large) : q.maskD D i = 0 :=
  ite_eq_left (q.prescribed_sub (mem_union_left _ (mem_union_left _ hi)))

theorem maskD_abs (D : Fin n → ℝ) (i : Fin n) : |q.maskD D i| ≤ |D i| := by
  unfold maskD
  split
  · rw [abs_zero]; exact abs_nonneg _
  · exact le_rfl

theorem maskD_sqLen (D : Fin n → ℝ) : sqLen (q.maskD D) ≤ sqLen D :=
  sum_le_sum fun i _ => sq_le_sq.mpr (q.maskD_abs D i)

theorem maskU_row (U : Fin n → Fin n → ℝ) (i : Fin n) :
    (∑ h, (q.maskU U i h)^2) ≤ ∑ h, (U i h)^2 := by
  unfold maskU
  split
  · simp only [Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

theorem maskU_trace (U : Fin n → Fin n → ℝ) :
    (gram (q.maskU U)).trace ≤ (gram U).trace := by
  rw [gram_trace,gram_trace]
  exact sum_le_sum fun i _ => q.maskU_row U i

theorem mask_admissible {D : Fin n → ℝ} {U : Fin n → Fin n → ℝ} {x : LogTest n k}
    (h : x.admissible D U) : x.admissible (q.maskD D) (q.maskU U) :=
  fun i => ⟨(q.maskD_abs D i).trans (h i).1,(q.maskU_row U i).trans (h i).2⟩

theorem face_mass_pos (ha : ∀ j i, a j i ≠ 0) (j : Fin k) :
    0 < massFree (a j) q.fixed := free_pos (ha j) q.free

theorem faceRatio_pos (ha : ∀ j i, a j i ≠ 0) (j : Fin k) : 0 < q.faceRatio j :=
  div_pos (q.face_mass_pos ha j) (q.free_mass_pos j)

theorem faceRatio_le (j : Fin k) : q.faceRatio j ≤ 1 := by
  apply (div_le_one (q.free_mass_pos j)).mpr
  apply Real.sqrt_le_sqrt
  exact sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff Subset.rfl subset_union_left)
    fun _ _ _ => sq_nonneg _

theorem mask_after (ha : ∀ j i, a j i ≠ 0) (v : Vertex n) (j : Fin k) :
    q.after v j = q.faceRatio j * (score (a j) (b j) (q.newPoint v) / massFree (a j) q.fixed) := by
  have hp := q.face_mass_pos ha j
  rw [← q.score_id,faceRatio]
  field_simp

theorem mask_response (ha : ∀ j i, a j i ≠ 0) (D : Fin n → ℝ) (j : Fin k) :
    response q.f.o.data.test (q.maskD D) j = q.faceRatio j * (onFace (a j) q.fixed ⬝ᵥ D) := by
  have hp := q.face_mass_pos ha j
  rw [response,dotProduct,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ q.fixed
  · simp [maskD,hi,onFace]
  have ho : i ∉ q.f.o.prepared.J := fun h => hi (mem_union_left _ h)
  simp only [Opening.data,onFace,maskD,faceRatio,ite_eq_right hi,ite_eq_right ho]
  field_simp

theorem mask_quad (ha : ∀ j i, a j i ≠ 0) (U : Fin n → Fin n → ℝ) (j : Fin k) :
    quad (gram (q.maskU U)) (q.f.o.data.test.normal j) =
      (q.faceRatio j)^2 * quad (gram U) (onFace (a j) q.fixed) := by
  rw [gram_quad,gram_quad,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_pow]
  have he (i) : q.maskU U i h = q.maskD (fun i => U i h) i := by
    by_cases hi : i ∈ q.fixed <;> simp [maskD,maskU,hi]
  simp_rw [he]
  exact congrArg (fun t : ℝ => t^2) (q.mask_response ha (fun i => U i h) j)

private theorem scaled_log {r e X Y : ℝ} (hr : 0 < r) (he : 0 < e)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    Real.log (X + e^2) - Real.log (Y + e^2) =
      Real.log (r^2 * X + (e*r)^2) - Real.log (r^2 * Y + (e*r)^2) := by
  have hz := (sq_pos_of_pos hr).ne'
  rw [show r^2 * X + (e*r)^2 = r^2 * (X+e^2) by ring,
      show r^2 * Y + (e*r)^2 = r^2 * (Y+e^2) by ring,
      Real.log_mul hz (by positivity),Real.log_mul hz (by positivity),add_sub_add_left_eq_sub]

theorem mask_log (ha : ∀ j i, a j i ≠ 0) (v : Vertex n) (D : Fin n → ℝ)
    (U : Fin n → Fin n → ℝ) (j : Fin k) :
    let normal := onFace (a j) q.fixed
    let value := score (a j) (b j) (q.newPoint v) / massFree (a j) q.fixed
    let eps := q.f.o.data.test.eps
    let r := q.faceRatio j
    Real.log ((value + normal ⬝ᵥ D)^2 + quad (gram U) normal + eps^2) -
      Real.log (value^2 + eps^2) =
    Real.log ((q.after v j + response q.f.o.data.test (q.maskD D) j)^2 +
      quad (gram (q.maskU U)) (q.f.o.data.test.normal j) + (eps*r)^2) -
      Real.log ((q.after v j)^2 + (eps*r)^2) := by
  dsimp only
  rw [q.mask_after ha v j,q.mask_response ha D j,q.mask_quad ha U j,← mul_add,
    mul_pow (q.faceRatio j) (_ + _),← mul_add,mul_pow (q.faceRatio j)]
  exact scaled_log (q.faceRatio_pos ha j) q.f.o.data.test.eps_pos
    (add_nonneg (sq_nonneg _) (quad_nn (gram_psd U) _)) (sq_nonneg _)

end FirstPrepared
end Slicing.Manuscript
end
end

@[expose] public section

/-! # Tests on successive signed faces
All scores in the comparison are in the earlier face's normalization.
The same projection is applied to every column of a covariance factor. -/
noncomputable section
namespace Slicing.Manuscript.Transfer
open Finset StopLog RealMove Slicing.Frame
variable {n k : ℕ}

def project (J : Finset (Fin n)) (D : Space n) (i : Fin n) :=
  if i ∈ J then 0 else D i

def restrictU (J : Finset (Fin n)) (U : Factor n n) (i : Fin n) :=
  if i ∈ J then 0 else U i

theorem proj_abs (J : Finset (Fin n)) (D : Space n) (i : Fin n) :
    |project J D i| ≤ |D i| := by
  unfold project
  split
  · simp
  · exact le_rfl

theorem proj_sq (J : Finset (Fin n)) (D : Space n) :
    sqLen (project J D) ≤ sqLen D :=
  sum_le_sum fun i _ => sq_le_sq.mpr (proj_abs J D i)

theorem proj_power (J : Finset (Fin n)) (U : Factor n n) (i : Fin n) :
    power (restrictU J U) i ≤ power U i := by
  by_cases h : i ∈ J
  · have hn : 0 ≤ power U i := sum_nonneg fun _ _ => sq_nonneg _
    simpa [power,restrictU,h] using hn
  · simp [power,restrictU,h]

theorem proj_trace (J : Finset (Fin n)) (U : Factor n n) :
    total (restrictU J U) ≤ (gram U).trace := by
  rw [gram_trace]
  exact sum_le_sum fun i _ => proj_power J U i

structure Change (x y : LogTest n k) (J : Finset (Fin n)) where
  a : Fin k → ℝ
  pos : ∀ j, 0 < a j
  le : ∀ j, a j ≤ 1
  eps : y.eps = x.eps
  normal : ∀ j, project J (x.normal j) = a j • y.normal j

namespace Change
variable {x y : LogTest n k} {J : Finset (Fin n)} (t : Change x y J)

def after (j : Fin k) := t.a j * y.value j

theorem proj_response (D : Space n) (j : Fin k) :
    response x (project J D) j = t.a j * response y D j := by
  have h := congrArg (fun v : Space n => lin v D) (t.normal j)
  simp only [lin,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum] at h
  exact Eq.trans (sum_congr rfl fun i _ => by
    by_cases hi : i ∈ J <;> simp [project,hi]) h

theorem proj_variance (U : Factor n n) (j : Fin k) :
    variance (restrictU J U) (x.normal j) = (t.a j)^2 * variance U (y.normal j) := by
  rw [variance,variance,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_pow]
  have he (i) : restrictU J U i h = project J (fun i => U i h) i := by
    by_cases hi : i ∈ J <;> simp [restrictU,project,hi]
  simp_rw [he]
  exact congrArg (fun v : ℝ => v^2) (t.proj_response (fun i => U i h) j)


theorem scaled (D : Space n) (U : Factor n n) (j : Fin k) :
    Real.log ((y.value j + response y D j)^2 + quad (gram U) (y.normal j) + y.eps^2) -
      Real.log ((y.value j)^2+y.eps^2) =
    Real.log ((t.after j + response x (project J D) j)^2 +
      variance (restrictU J U) (x.normal j) + (t.a j*x.eps)^2) -
      Real.log ((t.after j)^2+(t.a j*x.eps)^2) := by
  have hv : quad (gram U) (y.normal j) = variance U (y.normal j) := gram_quad _ _
  have hz := sq_pos_of_pos (t.pos j)
  have hp := x.eps_pos
  have hq := variance_nn U (y.normal j)
  rw [hv,t.eps,after,t.proj_response,t.proj_variance,← mul_add,mul_pow,mul_pow,mul_pow,
    ← mul_add,← mul_add,← mul_add,Real.log_mul hz.ne' (by positivity),
    Real.log_mul hz.ne' (by positivity),add_sub_add_left_eq_sub]

def faces {a : Fin k → Fin n → ℝ} {I : Finset (Fin n)}
    (h : I ⊆ J) (hj : J ≠ univ) (ha : ∀ j i, a j i ≠ 0)
    (hx : ∀ j, x.normal j = onFace (a j) I)
    (hy : ∀ j, y.normal j = onFace (a j) J) (he : y.eps = x.eps) :
    Change x y J := by
  have hp (j) := free_pos (ha j) hj
  have hi : I ≠ univ := fun e => hj (Subset.antisymm (subset_univ _) (e ▸ h))
  have hp' (j) := free_pos (ha j) hi
  refine ⟨fun j => massFree (a j) J / massFree (a j) I,fun j => div_pos (hp j) (hp' j),
    fun j => (div_le_one (hp' j)).mpr ?_, he,fun j => ?_⟩
  · exact Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset_sdiff (Subset.refl _) h) (fun i _ _ => sq_nonneg _))
  ext i
  rw [hx,hy,Pi.smul_apply,smul_eq_mul]
  by_cases ht : i ∈ J
  · simp [project,ht,onFace]
  have hti : i ∉ I := fun hh => ht (h hh)
  simp only [project,onFace,ite_eq_right ht,ite_eq_right hti]
  have := hp j
  field_simp

end Change
end Slicing.Manuscript.Transfer
end
end

@[expose] public section

/-! # Rowwise cancellation in (63)

Write A and B for the two denominators, and w for the quadratic increment.
Subtracting the linear term from the relative change of the two ratios leaves
only terms in w, xw and x². This avoids a Taylor expansion. -/

namespace Slicing
variable {G r e f x s : ℝ}

private theorem log_coefficients (hG : G = 1+r) (hr : |r| ≤ 1/4) (hf : f^2 ≤ e^2) :
    |2*G/(G^2+f^2)-2/(1+e^2)| ≤ 12*(|r|+e^2) ∧
    |((1+e^2)-(G^2+f^2))/(G^2+f^2)| ≤ 6*(|r|+e^2) := by
  have hg : 3/4 ≤ G := by linarith only [hG,(abs_le.mp hr).1]
  have hga : |G| ≤ 2 := abs_le.mpr (by constructor <;> linarith only [hg,hG,(abs_le.mp hr).2])
  have hb : 1/2 ≤ G^2+f^2 := by nlinarith only [hg,sq_nonneg f]
  have hb' : 0 < G^2+f^2 := by linarith only [hb]
  have ha : 0 < 1+e^2 := by positivity
  have hp : 0 ≤ |r|+e^2 := by positivity
  constructor
  · have h : |G*(e^2-r)-f^2| ≤ 3*(|r|+e^2) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (sq_nonneg f)]
      have h' := abs_sub (e^2) r
      rw [abs_of_nonneg (sq_nonneg e)] at h'
      linarith only [hf, abs_nonneg r, mul_le_mul hga h' (abs_nonneg _) (by norm_num)]
    rw [show 2*G/(G^2+f^2)-2/(1+e^2) = 2*(G*(e^2-r)-f^2)/((1+e^2)*(G^2+f^2)) by
          field_simp
          rw [hG]
          ring,
        abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_pos (mul_pos ha hb'),div_le_iff₀ (mul_pos ha hb')]
    have hab : 1/2 ≤ (1+e^2)*(G^2+f^2) :=
      hb.trans (le_mul_of_one_le_left hb'.le (le_add_of_nonneg_right (sq_nonneg e)))
    linarith only [h,mul_le_mul_of_nonneg_left hab hp]
  · have h : |(e^2-f^2)-r*(1+G)| ≤ 3*(|r|+e^2) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hf),abs_mul]
      have h' : |1+G| ≤ 3 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one]
        linarith only [hga]
      linarith only [mul_le_mul_of_nonneg_left h' (abs_nonneg r),sq_nonneg f,sq_nonneg e]
    rw [show (1+e^2)-(G^2+f^2) = (e^2-f^2)-r*(1+G) by rw [hG]; ring,
        abs_div,abs_of_pos hb',div_le_iff₀ hb']
    linarith only [h,mul_le_mul_of_nonneg_left hb hp]

theorem log_slope_change (hG : G = 1+r) (hr : |r| ≤ 1/4) (hf : f^2 ≤ e^2) :
    |2*G/(G^2+f^2)-2/(1+e^2)| ≤ 12*(|r|+e^2) :=
  (log_coefficients hG hr hf).1

private theorem ratio_remainder {a b w t D : ℝ}
    (ha : |a| ≤ 12*t) (hb : |b| ≤ 6*t) (ht : 0 ≤ t)
    (hx : |x| ≤ 1/2) (hw : x^2 ≤ w) (hd : 1/4 ≤ D) :
    ((b-a*x)*w-2*a*x^2)/D ≤ 144*t*w := by
  have hw' := (sq_nonneg x).trans hw
  have hbx : b-a*x ≤ 12*t := by
    have h := mul_le_mul ha hx (abs_nonneg x) (by positivity)
    rw [← abs_mul] at h
    linarith only [le_abs_self b,hb,(abs_le.mp h).1]
  rw [div_le_iff₀ (by linarith only [hd] : 0 < D)]
  linarith only [mul_le_mul_of_nonneg_right hbx hw',
    mul_le_mul_of_nonneg_right (abs_le.mp ha).1 (sq_nonneg x),
    mul_le_mul_of_nonneg_left hw ht,mul_le_mul_of_nonneg_left hd (mul_nonneg ht hw')]

private theorem ratio_identity {A B w : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hd : 0 < A+2*x+w) (G : ℝ) :
    ((B+2*G*x+w)/B)/((A+2*x+w)/A)-1 =
      (2*G/B-2/A)*x +
        (((A-B)/B-(2*G/B-2/A)*x)*w-2*(2*G/B-2/A)*x^2)/(A+2*x+w) := by
  field_simp
  ring

theorem log_cancellation (hG : G = 1+r) (hr : |r| ≤ 1/4) (hf : f^2 ≤ e^2)
    (hs : 0 ≤ s) (hx : |x| ≤ 1/2) :
    Real.log ((G+x)^2+s+f^2)-Real.log (G^2+f^2) ≤
      Real.log ((1+x)^2+s+e^2)-Real.log (1+e^2) +
      (2*G/(G^2+f^2)-2/(1+e^2))*x + 144*(|r|+e^2)*(x^2+s) := by
  have hg : 3/4 ≤ G := by linarith only [hG,(abs_le.mp hr).1]
  have hg' : 0 < G := by linarith only [hg]
  have hgx : 0 < G+x := by linarith only [hg,(abs_le.mp hx).1]
  have ha : 0 < 1+e^2 := by positivity
  have hb : 0 < G^2+f^2 := by positivity
  have hd : 1/4 ≤ (1+x)^2+s+e^2 := by
    nlinarith only [(abs_le.mp hx).1,hs,sq_nonneg e]
  have hd' : 0 < (1+x)^2+s+e^2 := by linarith only [hd]
  have hc : 0 < (G+x)^2+s+f^2 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos (div_pos hc hb) (div_pos hd' ha))
  rw [Real.log_div (div_pos hc hb).ne' (div_pos hd' ha).ne',
    Real.log_div hc.ne' hb.ne',Real.log_div hd'.ne' ha.ne'] at h
  have hi := ratio_identity (w:=x^2+s) ha hb
    (show 0 < 1+e^2+2*x+(x^2+s) by linarith only [hd']) G
  rw [show G^2+f^2+2*G*x+(x^2+s) = (G+x)^2+s+f^2 by ring,
      show 1+e^2+2*x+(x^2+s) = (1+x)^2+s+e^2 by ring] at hi
  obtain ⟨ha',hb'⟩ := log_coefficients hG hr hf
  have hu := ratio_remainder ha' hb' (by positivity) hx (le_add_of_nonneg_right hs) hd
  linarith only [h,hi,hu]

end Slicing
end

@[expose] public section

/-! # The large-test case of (62) and (63)
The outgoing numerator is required to be positive. On the signed face this
follows from the surviving free normal and the positive regularizing floor.
-/
namespace Slicing.Manuscript
open Real
variable {x r s e f θ G : ℝ}

/-- The numerator comparison (62) with an arbitrary positive reserve. -/
theorem log_numerator_reserve {a σ : ℝ} (hσ : 0 < σ) (hs : 0 ≤ s)
    (hf : f^2 ≤ e^2) (hz : 0 < (a+r)^2+s+f^2) :
    log ((a+r)^2+s+f^2) - log (a^2+s+σ+e^2) ≤ r^2/σ := by
  have hp : 0 < a^2+s+σ+e^2 := by positivity
  rw [← log_div hz.ne' hp.ne']
  apply (log_le_sub_one_of_pos (div_pos hz hp)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hp,add_mul,div_mul_eq_mul_div,one_mul,
    ← sub_le_iff_le_add,le_div_iff₀ hσ]
  linarith only [sq_nonneg (a*r-σ),mul_le_mul_of_nonneg_right hf hσ.le,
    mul_nonneg (sq_nonneg r) (add_nonneg hs (sq_nonneg e))]

theorem log_large_numerator (hG : G = 1+r) (hs : 0 ≤ s) (hf : 0 ≤ f) (he : f ≤ e)
    (hx : 1/2 ≤ |x|) (hθ : 0 < θ) (hz : 0 < (G+x)^2+s+f^2) :
    log ((G+x)^2+s+f^2) - log ((1+x)^2+s+θ*x^2+e^2) ≤ r^2/(θ*x^2) := by
  have hx' : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hx)
  rw [show G+x = 1+x+r by rw [hG]; ring] at hz ⊢
  exact log_numerator_reserve (by positivity) hs (pow_le_pow_left₀ hf he 2) hz

private theorem G_bounds (hG : G = 1+r) (hr : |r| ≤ 1/4) :
    0 < G ∧ G ≤ 5/4 ∧ 1/2 ≤ G^2+f^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  exact ⟨by linarith,by linarith, by linarith only [sq_nonneg (G-3/4),sq_nonneg f,hG,hl]⟩

theorem log_large_denominator (hG : G = 1+r) (hr : |r| ≤ 1/4) :
    log (1+e^2) - log (G^2+f^2) ≤ 4*(|r|+e^2) := by
  obtain ⟨_,_,hK⟩ := G_bounds (f:=f) hG hr
  have hp : 0 < G^2 + f^2 := by linarith
  rw [← log_div (by positivity) hp.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  have h := mul_le_mul_of_nonneg_left hK (show 0 ≤ |r|+e^2 by positivity)
  rw [hG] at *
  linarith only [h,neg_le_abs r,sq_nonneg f,sq_nonneg r,sq_nonneg e]

theorem log_large_linear (hG : G = 1+r) (hr : |r| ≤ 1/4) (hf : 0 ≤ f) (he : f ≤ e) :
    |2*G/(G^2+f^2)-2/(1+e^2)| ≤ 12*(|r|+e^2) := by
  obtain ⟨hpos,hup,hK⟩ := G_bounds (f:=f) hG hr
  have hp : 0 < G^2 + f^2 := by linarith
  have hq : 0 < 1 + e^2 := by positivity
  have hlow : 1/2 ≤ (G^2+f^2)*(1+e^2) :=
    hK.trans (le_mul_of_one_le_right hp.le (le_add_of_nonneg_right (sq_nonneg e)))
  rw [div_sub_div _ _ hp.ne' hq.ne',abs_div,abs_of_pos (mul_pos hp hq),
    div_le_iff₀ (mul_pos hp hq)]
  have hnum : G*(1+e^2) - (G^2+f^2) = -G*r + G*e^2-f^2 := by rw [hG]; ring
  have h := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 12*(|r|+e^2) by positivity)
  have hg := mul_le_mul_of_nonneg_left (le_abs_self r) hpos.le
  have hg' := mul_le_mul_of_nonneg_left (neg_le_abs r) hpos.le
  rw [abs_le]
  constructor <;> linarith only [hnum,hg,hg',h,mul_le_mul_of_nonneg_right hup (abs_nonneg r),
    mul_le_mul_of_nonneg_right hup (sq_nonneg e),mul_nonneg hpos.le (sq_nonneg e),
    pow_le_pow_left₀ hf he 2,sq_nonneg f,sq_nonneg e, abs_nonneg r]

/-- The bound used on exceptional rows and the extra list in (3). -/
theorem log_large_direct (hG : G = 1+r) (hr : |r| ≤ 1/4) (hs : 0 ≤ s)
    (hf : 0 ≤ f) (he : f ≤ e) (hx : 1/2 ≤ |x|) (hθ : 0 < θ)
    (hz : 0 < (G+x)^2+s+f^2) :
    log ((G+x)^2+s+f^2)-log (G^2+f^2) ≤
      log ((1+x)^2+s+θ*x^2+e^2)-log (1+e^2) + 4*(|r|+e^2+r^2/θ) := by
  have hh := pow_le_pow_left₀ (by norm_num) hx 2
  rw [sq_abs] at hh
  have hx' : 0 < x^2 := by linarith
  have hb : r^2/(θ*x^2) ≤ 4*(r^2/θ) := by
    rw [← div_div,div_le_iff₀ hx']
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ r^2/θ by positivity)]
  linarith only [log_large_numerator hG hs hf he hx hθ hz,
    log_large_denominator (e:=e) (f:=f) hG hr,hb]

/-- The linear correction is part of the common functional in (63). -/
theorem log_large (hG : G = 1+r) (hr : |r| ≤ 1/4) (hs : 0 ≤ s)
    (hf : 0 ≤ f) (he : f ≤ e) (hx : 1/2 ≤ |x|) (hθ : 0 < θ)
    (hz : 0 < (G+x)^2+s+f^2) :
    log ((G+x)^2+s+f^2)-log (G^2+f^2) ≤
      log ((1+x)^2+s+θ*x^2+e^2)-log (1+e^2) + (2*G/(G^2+f^2)-2/(1+e^2))*x +
      40*(|r|+e^2+r^2/θ)*(x^2+s) := by
  have hx' : |x| ≤ 2*(x^2+s) := by
    have h := mul_le_mul_of_nonneg_left hx (abs_nonneg x)
    rw [← sq,sq_abs] at h
    linarith only [h,hs]
  have hl : 1 ≤ 4*(x^2+s) := by linarith only [hx,hx']
  have hnn : 0 ≤ |r|+e^2+r^2/θ := by positivity
  have ha := (log_large_linear hG hr hf he).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity : 0 ≤ r^2/θ))
      (by norm_num : (0:ℝ) ≤ 12))
  have hh := mul_le_mul ha hx' (abs_nonneg x) (mul_nonneg (by norm_num : (0:ℝ) ≤ 12) hnn)
  rw [← abs_mul] at hh
  linarith only [log_large_direct hG hr hs hf he hx hθ hz,(abs_le.mp hh).1,
    mul_le_mul_of_nonneg_left hl hnn]

end Slicing.Manuscript
end

@[expose] public section

/-! # Comparison (63) in input units
Normalize displacements by the signed input score and floors by its absolute
value. The two logarithms in each increment share the same scale factor.
-/
namespace Slicing.Manuscript
open Real
variable {G g α e f s θ : ℝ}

private theorem log_normalized {x r : ℝ}
    (hG : G = 1+r) (hr : |r| ≤ 1/4) (hf : 0 ≤ f) (he : f ≤ e)
    (hs : 0 ≤ s) (hθ : 0 < θ) (hz : 0 < (G+x)^2+s+f^2) :
    log ((G+x)^2+s+f^2)-log (G^2+f^2) ≤
      log ((1+x)^2+s+θ*x^2+e^2)-log (1+e^2) +
      (2*G/(G^2+f^2)-2/(1+e^2))*x +
      1000*(|r|+e^2+r^2/θ)*(x^2+s) := by
  have hw : 0 ≤ x^2+s := by positivity
  have ht : 0 ≤ |r|+e^2+r^2/θ := by positivity
  rcases le_total |x| (1/2) with hx|hx
  · have hx' : 0 < 1+x := by linarith only [(abs_le.mp hx).1]
    have hm := Real.log_le_log (by positivity : 0 < (1+x)^2+s+e^2)
      (show (1+x)^2+s+e^2 ≤ (1+x)^2+s+θ*x^2+e^2 by
        exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _)
    have h := log_cancellation hG hr (pow_le_pow_left₀ hf he 2) hs hx
    have hc : 144*(|r|+e^2) ≤ 1000*(|r|+e^2+r^2/θ) := by
      linarith only [ht, show 0 ≤ r^2/θ by positivity]
    linarith only [h,hm,mul_le_mul_of_nonneg_right hc hw]
  · exact (log_large hG hr hs hf he hx hθ hz).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) ht) hw) _)

private theorem log_scale (hg : g ≠ 0) (h : 0 < G^2 + f^2)
    (hz : 0 < (G+α)^2+s+f^2) :
    log ((G/g+α/g)^2+s/g^2+(f/|g|)^2)-log ((G/g)^2+(f/|g|)^2) =
      log ((G+α)^2+s+f^2)-log (G^2+f^2) := by
  rw [← add_div,div_pow,div_pow,sq_abs,div_pow,← add_div,← add_div,← add_div,
    Real.log_div hz.ne' (pow_ne_zero 2 hg),Real.log_div h.ne' (pow_ne_zero 2 hg)]
  ring

private theorem slope_scale (hg : g ≠ 0) (h : 0 < G^2 + f^2) :
    2*(G/g)/((G/g)^2+(f/|g|)^2)*(α/g) = 2*G/(G^2+f^2)*α := by
  rw [div_pow,div_pow,sq_abs,← add_div]
  field_simp

theorem log_scaled (hg : g ≠ 0) (hr : |G/g-1| ≤ 1/4) (hf : 0 ≤ f) (he : f ≤ e)
    (_he' : e^2 ≤ g^2) (hs : 0 ≤ s) (hθ : 0 < θ) (_hθ' : θ ≤ 1)
    (hz : 0 < (G+α)^2+s+f^2) :
    log ((G+α)^2+s+f^2)-log (G^2+f^2) ≤
      log ((g+α)^2+s+θ*α^2+e^2)-log (g^2+e^2) +
      (2*G/(G^2+f^2)-2*g/(g^2+e^2))*α +
      1000*(|G/g-1|+(e/g)^2+(G/g-1)^2/θ)*((α^2+s)/g^2) := by
  have hg₂ := sq_pos_of_ne_zero hg
  have hG : G ≠ 0 := by
    intro h
    rw [h,zero_div] at hr
    norm_num at hr
  have hA : 0 < g^2+e^2 := by positivity
  have hB : 0 < G^2+f^2 := by positivity
  have hy : 0 < (g+α)^2+(s+θ*α^2)+e^2 := by
    by_cases ha : α = 0
    · rw [ha,add_zero]
      positivity
    · positivity
  have hz' : 0 < (G/g+α/g)^2+s/g^2+(f/|g|)^2 := by
    rw [← add_div,div_pow,div_pow,sq_abs,← add_div,← add_div]
    exact div_pos hz hg₂
  have hu := log_normalized (show G/g = 1+(G/g-1) by ring) hr
    (div_nonneg hf (abs_nonneg g)) (div_le_div_of_nonneg_right he (abs_nonneg g))
    (div_nonneg hs hg₂.le) hθ hz'
  have hv := log_scale hg hA hy
  have hw := slope_scale (α:=α) hg hA
  rw [div_self hg,one_pow,add_assoc ((g+α)^2) s (θ*α^2) |>.symm] at hv
  rw [div_self hg,one_pow,mul_one] at hw
  rw [log_scale hg hB hz,
      show (1+α/g)^2+s/g^2+θ*(α/g)^2 = (1+α/g)^2+(s+θ*α^2)/g^2 by
        rw [add_div s,div_pow,← mul_div_assoc]; ring,
      hv,sub_mul,slope_scale hg hB,hw,← sub_mul,
      show (e/|g|)^2 = (e/g)^2 by rw [div_pow,sq_abs,div_pow],
      show (α/g)^2+s/g^2 = (α^2+s)/g^2 by rw [div_pow,add_div]] at hu
  exact hu

end Slicing.Manuscript
end

@[expose] public section

/-! # Row comparisons for the first output allowance -/
noncomputable section
namespace Slicing.Manuscript
open Real

variable {g G α s e f θ : ℝ}

private theorem firstLog_lower (hθ : 0 < θ) (hθ' : θ ≤ 1) (hs : 0 ≤ s) :
    θ*(g^2+e^2) ≤ 2*((g+α)^2+s+θ*α^2+e^2) := by
  linarith only [hs,sq_nonneg e,mul_le_of_le_one_left (sq_nonneg e) hθ',
    mul_le_of_le_one_left (sq_nonneg (g+α)) hθ',
    mul_nonneg hθ.le (sq_nonneg (g+2*α))]

theorem firstLog_exceptional (hθ : 0 < θ) (hθ' : θ ≤ 1) (hs : 0 ≤ s) (he : 0 < e) :
    0 ≤ log ((g+α)^2+s+θ*α^2+e^2) - log (g^2+e^2) + log (100/θ) := by
  rw [← log_div (by positivity) (by positivity),← log_mul (by positivity) (by positivity)]
  apply log_nonneg
  field_simp
  linarith only [firstLog_lower (g:=g) (α:=α) (e:=e) hθ hθ' hs,
    show 0 ≤ (g+α)^2+s+θ*α^2+e^2 by positivity]

theorem firstLog_ordinary (hθ : 0 < θ) (hθ' : θ ≤ 1) (hs : 0 ≤ s) (he : 0 < e)
    (hf : 0 < f) (he' : e^2 ≤ g^2) (hG : 3/4*|g| ≤ |G|) (_hG' : |G| ≤ 5/4*|g|) :
    log ((G+α)^2+s+f^2) - log (G^2+f^2) ≤
      log ((g+α)^2+s+θ*α^2+e^2) - log (g^2+e^2) + log (100/θ) := by
  let A := (g+α)^2+s+θ*α^2+e^2
  let K := G^2+f^2
  let M := g^2+e^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have h₁ : θ*M ≤ 2*A := firstLog_lower hθ hθ' hs
  have h₂ : M ≤ 4*K := by
    have hh := pow_le_pow_left₀ (by positivity) hG 2
    rw [mul_pow,sq_abs,sq_abs] at hh
    unfold M K
    linarith only [hh,he',sq_nonneg f,sq_nonneg g]
  have h₃ : θ*(2*α^2+s) ≤ 2*A := by
    unfold A
    linarith only [hs,mul_le_of_le_one_left hs hθ',sq_nonneg (g+α),sq_nonneg e]
  have h₄ : (G+α)^2+s+f^2 ≤ 2*K+(2*α^2+s) := by
    unfold K
    linarith only [sq_nonneg (G-α),sq_nonneg f]
  have hbound : θ*M*((G+α)^2+s+f^2) ≤ 100*A*K := by
    linarith only [mul_le_mul_of_nonneg_left h₄ (mul_nonneg hθ.le hM),
      mul_le_mul_of_nonneg_right h₁ hK,mul_le_mul h₃ h₂ hM (by positivity),
      mul_nonneg hA hK]
  rw [← log_div (by positivity) (by positivity),← log_div (by positivity) (by positivity),
    ← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  field_simp
  unfold A K M at hbound
  linarith only [hbound]

end Slicing.Manuscript
end
end

@[expose] public section

/-! The cancellation (63) on all ordinary rows at once.
A single highest-level frame suffices if the relative perturbation is small
compared with the reciprocal frame bound. -/
noncomputable section
namespace Slicing.Manuscript.Transfer
open Finset StopLog RealMove Slicing.Frame
variable {n k : ℕ} {x y : LogTest n k} {J : Finset (Fin n)} {θ M : ℝ}

def rowIn (x : LogTest n k) (z D : Space n) (U : Factor n n) (θ : ℝ) (j : Fin k) :=
  Real.log ((eval x z j + response x D j)^2 + variance U (x.normal j) +
    θ*(response x D j)^2 + x.eps^2) - Real.log (regular x z j)

def rowOut (y : LogTest n k) (D : Space n) (U : Factor n n) (j : Fin k) :=
  Real.log ((y.value j + response y D j)^2 + quad (gram U) (y.normal j) + y.eps^2) -
    Real.log ((y.value j)^2+y.eps^2)

namespace Change
variable (t : Change x y J) (z : Space n) (E : Finset (Fin k))

def slopeDiff (j : Fin k) :=
  2*t.after j/((t.after j)^2+(t.a j*x.eps)^2) - 2*eval x z j/(regular x z j)

def slope (i : Fin n) := if i ∈ J then 0 else
  x.slope i + 3*x.ap*z i + (∑ j ∈ univ \ E, t.slopeDiff z j * x.normal j i)

def weight (θ : ℝ) (j : Fin k) :=
  let g := eval x z j
  let r := t.after j/g-1
  1000*(|r|+(x.eps/g)^2+r^2/θ) / g^2

theorem slope_sum (D : Space n) :
    (∑ i, t.slope z E i * D i) =
      oriented x z (project J D) +
      ∑ j ∈ univ \ E, t.slopeDiff z j * response x (project J D) j := by
  simp only [oriented,response,mul_sum]
  rw [sum_comm (s:=univ \ E),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · simp [slope,project,hi]
  · simp only [slope,project,ite_eq_right hi,add_mul,sum_mul,mul_assoc]

theorem row_pass {j : Fin k} (hr : |t.after j/eval x z j-1| ≤ 1/4)
    (he : x.eps^2 ≤ (eval x z j)^2) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (D : Space n) (U : Factor n n) :
    rowOut y D U j ≤ rowIn x z (project J D) (restrictU J U) θ j +
      t.slopeDiff z j*response x (project J D) j +
      t.weight z θ j*((response x (project J D) j)^2 + variance (restrictU J U) (x.normal j)) := by
  have hp := x.eps_pos
  have hf := mul_pos (t.pos j) hp
  have hg := (sq_pos_of_pos hp).trans_le he
  have hs := variance_nn (restrictU J U) (x.normal j)
  have h := log_scaled (sq_pos_iff.mp hg) hr hf.le
    (mul_le_of_le_one_left hp.le (t.le j)) he hs hθ hθ'
    (α:=response x (project J D) j) (by positivity)
  rw [rowOut,t.scaled]
  refine h.trans_eq ?_
  simp only [rowIn,slopeDiff,weight,regular]
  ring


def Controlled (θ M : ℝ) : Prop :=
  (∀ j ∉ E, |t.after j/eval x z j-1| ≤ 1/4 ∧ x.eps^2 ≤ (eval x z j)^2) ∧
  ∀ v : Space n, (∀ i ∈ J, v i = 0) →
    (∑ j ∈ univ \ E, t.weight z θ j * (response x v j)^2) ≤ M * sqLen v

theorem variance_bound (h : t.Controlled z E θ M) (U : Factor n n) :
    (∑ j ∈ univ \ E, t.weight z θ j * variance (restrictU J U) (x.normal j)) ≤
      M * total (restrictU J U) := by
  simp only [variance,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (s:=univ) fun l _ =>
    h.2 (fun i => restrictU J U i l) (fun i hi => by simp [restrictU,hi])).trans_eq ?_
  rw [← mul_sum]
  unfold sqLen total power
  rw [sum_comm]

theorem ordinary (h : t.Controlled z E θ M) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (D : Space n) (U : Factor n n) :
    (∑ j ∈ univ \ E, rowOut y D U j) ≤
      (∑ j, rowIn x z (project J D) (restrictU J U) θ j) +
      Real.log (100/θ)*E.card + ((∑ i, t.slope z E i * D i) - oriented x z (project J D)) +
      M*(sqLen (project J D) + total (restrictU J U)) := by
  have hh := sum_le_sum (s:=univ \ E) fun j hj =>
    t.row_pass z (h.1 j (mem_sdiff.mp hj).2).1 (h.1 j (mem_sdiff.mp hj).2).2 hθ hθ' D U
  have hex := sum_le_sum (s:=E) fun j _ =>
    (show 0 ≤ rowIn x z (project J D) (restrictU J U) θ j + Real.log (100/θ) from
      firstLog_exceptional hθ hθ' (variance_nn _ _) x.eps_pos)
  rw [sum_const_zero,sum_add_distrib,sum_const,nsmul_eq_mul] at hex
  rw [sum_add_distrib,sum_add_distrib] at hh
  simp_rw [mul_add (t.weight z θ _),sum_add_distrib] at hh
  rw [← sum_sdiff (s₁:=E) (subset_univ E),t.slope_sum]
  have hd := h.2 (project J D) (fun i hi => by simp [project,hi])
  linarith only [hh,hex,hd,t.variance_bound z E h U]

end Change
end Slicing.Manuscript.Transfer
end
end

@[expose] public section

/-! # Section 10, pages 25–26. The outgoing linear functional (63)

The signing fixes the new face, the score changes and the permanent
failures. The two lists and the fixed correction below are chosen before
the outgoing test. In particular no temporary omissions change the sum. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Frame
open Manuscript (massFree)
open Manuscript.Transfer (project)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows}

namespace Outgoing

def slope (g e : ℝ) := 2*g/(g^2+e^2)

/-- A linear projection onto the free coordinates in the parent space. -/
def freeProjection (J : Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := project J
  map_add' x y := by
    ext i
    by_cases hi : i ∈ J <;> simp [project,hi]
  map_smul' c x := by
    ext i
    by_cases hi : i ∈ J <;> simp [project,hi]

theorem project_eq {J : Finset (Fin n)} {D : Fin n → ℝ} (hD : ∀ i ∈ J, D i = 0) :
    project J D = D := by
  funext i
  by_cases hi : i ∈ J
  · simp [project,hi,hD i hi]
  · simp [project,hi]

def row (v : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun x => v ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

end Outgoing
namespace Signing
open Outgoing
variable (u : Signing s w r) (o : OrderData N n k) (Y₀ : Finset (Fin k))
  (Yb : Fin n → ℝ) {j : Fin k}

/-- In parent units the outgoing floor is multiplied by the surviving length. -/
def rowFloor (j : Fin k) := s.d.ε * massFree (s.d.v j) u.J

/-- The shift b is an absolute score increment in parent units. -/
def coeff63 (j : Fin k) (b : ℝ) :=
  slope (u.after j) (u.rowFloor j) - slope (w.g j + b) s.d.ε

def linearRows := (u.ordinary ∩ s.nonfalls w) \ (if s.late then o.B else Y₀)

def fixedShift (_u : Signing s w r) (o : OrderData N n k) (Yb : Fin n → ℝ) (j : Fin k) :=
  if s.late = true ∧ j ∈ o.C then s.d.v j ⬝ᵥ Yb else 0

theorem linearRows_early (he : s.late = false) :
    u.linearRows o Y₀ = (u.ordinary ∩ s.nonfalls w) \ Y₀ := by simp [linearRows,he]

theorem linearRows_late (hl : s.late = true) :
    u.linearRows o Y₀ = (u.ordinary ∩ s.nonfalls w) \ o.B := by simp [linearRows,hl]

theorem fixedShift_early (he : s.late = false) (j : Fin k) :
    u.fixedShift o Yb j = 0 := by simp [fixedShift,he]

theorem fixedShift_outside (hj : j ∉ o.C) : u.fixedShift o Yb j = 0 :=
  ite_eq_right fun h => hj h.2

theorem fixedShift_inside (hl : s.late = true) (hj : j ∈ o.C) :
    u.fixedShift o Yb j = s.d.v j ⬝ᵥ Yb := ite_eq_left ⟨hl,hj⟩

theorem mem_linearRows (hj : j ∈ u.linearRows o Y₀) :
    j ∈ u.ordinary ∧ j ∈ s.nonfalls w := mem_inter.mp (mem_sdiff.mp hj).1

theorem g_ne_zero63 (hj : j ∈ u.linearRows o Y₀) : w.g j ≠ 0 :=
  abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp (u.mem_linearRows o Y₀ hj).1).1)

theorem coeff63_eq (j : Fin k) (b : ℝ) :
    u.coeff63 j b =
      2*(w.g j + u.delta j)/((w.g j + u.delta j)^2 + (u.rowFloor j)^2) -
      2*(w.g j + b)/((w.g j + b)^2 + s.d.ε^2) := rfl

/-- The functional has no test argument. Only its application is linear in D. -/
def linear63 : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (w.Az + ∑ j ∈ u.linearRows o Y₀,
    u.coeff63 j (u.fixedShift o Yb j) • row (s.d.v j)).comp (freeProjection u.J)

theorem linear63_project (D : Fin n → ℝ) :
    u.linear63 o Y₀ Yb D = w.Az (project u.J D) +
      ∑ j ∈ u.linearRows o Y₀, u.coeff63 j (u.fixedShift o Yb j) *
        (s.d.v j ⬝ᵥ project u.J D) := by
  simp only [linear63,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem linear63_apply {D : Fin n → ℝ} (hD : ∀ i ∈ u.J, D i = 0) :
    u.linear63 o Y₀ Yb D = w.Az D +
      ∑ j ∈ u.linearRows o Y₀, u.coeff63 j (u.fixedShift o Yb j) * (s.d.v j ⬝ᵥ D) := by
  rw [u.linear63_project,project_eq hD]

theorem linear63_pinned {D : Fin n → ℝ} (hD : ∀ i ∉ u.J, D i = 0) :
    u.linear63 o Y₀ Yb D = 0 := by
  have hz : project u.J D = 0 := by
    funext i
    by_cases hi : i ∈ u.J
    · simp [project,hi]
    · simp [project,hi,hD i hi]
  simp [u.linear63_project,hz]

/-- There is exactly one extension by zero on the pinned coordinates.
The identity holds simultaneously for every vector in the ambient space. -/
theorem exists_unique_linear63 :
    ∃! A : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ D : Fin n → ℝ,
      A D = w.Az (project u.J D) +
        ∑ j ∈ u.linearRows o Y₀, u.coeff63 j (u.fixedShift o Yb j) *
          (s.d.v j ⬝ᵥ project u.J D) := by
  refine ⟨u.linear63 o Y₀ Yb,u.linear63_project o Y₀ Yb,?_⟩
  intro A hA
  exact LinearMap.ext fun D => (hA D).trans (u.linear63_project o Y₀ Yb D).symm

def withLinear63 (d : LogData n k) : LogData n k :=
  { d with A := u.linear63 o Y₀ Yb }

theorem test63 (d : LogData n k) (t : (u.withLinear63 o Y₀ Yb d).Test)
    (ht : ∀ i ∈ u.J, t.D i = 0) :
    (u.withLinear63 o Y₀ Yb d).A t.D = w.Az t.D +
      ∑ j ∈ u.linearRows o Y₀, u.coeff63 j (u.fixedShift o Yb j) *
        (s.d.v j ⬝ᵥ t.D) := u.linear63_apply o Y₀ Yb ht

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 10, page 26. Replacing the fixed shift in (63)

On retained nonfalls the change in slope is bounded by the variable
correction times the test, both in units of the score. This bilinear
bound applies also to small tests. Only on large tests can the second
factor be replaced by a constant multiple of the quadratic test size. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Frame
namespace Outgoing
variable {g e x y a s : ℝ}

/-- An exact cancellation in the difference of the two regularized slopes. -/
theorem slope_sub (he : 0 < e) (x y : ℝ) :
    slope x e - slope y e =
      2*(x-y)*(e^2-x*y)/((x^2+e^2)*(y^2+e^2)) := by
  unfold slope
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  congr 1
  ring

private theorem slope_product (e x y : ℝ) :
    |x*y| * |e^2-x*y| ≤ (x^2+e^2)*(y^2+e^2) := by
  have h₁ : |x*y|^2 ≤ (x^2+e^2)*(y^2+e^2) := by
    rw [sq_abs,mul_pow]
    exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
      (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) (by positivity)
  have h₂ : |e^2-x*y|^2 ≤ (x^2+e^2)*(y^2+e^2) := by
    rw [sq_abs]
    linarith only [mul_nonneg (sq_nonneg e) (sq_nonneg (x+y))]
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,sq ((x^2+e^2)*(y^2+e^2))]
  exact mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)

theorem slope_sub_bound (he : 0 < e) (hg : g ≠ 0)
    (hx : |g|/2 ≤ |x|) (hy : |g|/2 ≤ |y|) (a : ℝ) :
    |(slope x e - slope y e)*a| ≤ 8*|(x-y)/g| * |a/g| := by
  have hxy : g^2 ≤ 4*|x*y| := by
    have h := mul_le_mul hx hy (by positivity) (abs_nonneg _)
    rw [abs_mul,← sq_abs g]
    linarith only [h]
  have hp : g^2*|e^2-x*y| ≤ 4*((x^2+e^2)*(y^2+e^2)) :=
    (mul_le_mul_of_nonneg_right hxy (abs_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (slope_product e x y) (by norm_num))
  rw [slope_sub he,abs_mul,abs_div,abs_of_pos (by positivity : 0 < (x^2+e^2)*(y^2+e^2)),
    abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_div,abs_div]
  have hg' := abs_pos.mpr hg
  rw [← sq_abs g] at hp
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg (abs_nonneg (x-y)) (abs_nonneg a))]

theorem shifted_gap (hg : g ≠ 0) (hx : |x/g| ≤ 1/2) : |g|/2 ≤ |g+x| := by
  rw [abs_div,div_le_iff₀ (abs_pos.mpr hg)] at hx
  have h := abs_add_le (g+x) (-x)
  rw [add_neg_cancel_right,abs_neg] at h
  linarith only [hx,h]

theorem large_ratio (ha : 1/4 ≤ |a/g|) (hs : 0 ≤ s) :
    |a/g| ≤ 4*((a^2+s)/g^2) := by
  have h := mul_le_mul_of_nonneg_right ha (abs_nonneg (a/g))
  rw [← sq,sq_abs,div_pow] at h
  rw [add_div]
  linarith only [h,div_nonneg hs (sq_nonneg g)]

end Outgoing

namespace Signing
open Outgoing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {j : Fin k} {b y : ℝ}

theorem replace63 (hj : j ∈ u.ordinary)
    (hb : |b / w.g j| ≤ 1/2) (hy : |y / w.g j| ≤ 1/2) (a : ℝ) :
    |(u.coeff63 j b - u.coeff63 j y)*a| ≤ 8*|(y-b)/w.g j| * |a/w.g j| := by
  have hg := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp hj).1)
  rw [coeff63,coeff63,sub_sub_sub_cancel_left]
  simpa only [add_sub_add_left_eq_sub] using
    slope_sub_bound s.d.eps_pos hg (shifted_gap hg hy) (shifted_gap hg hb) a

/-- The quantity Tⱼ of page 25, in input units. -/
def testSize63 (_u : Signing s w r) {d : LogData n k} (t : d.Test) (j : Fin k) :=
  ((s.d.v j ⬝ᵥ t.D)^2 + quad t.S (s.d.v j))/(w.g j)^2

theorem replace63_large {d : LogData n k} (t : d.Test)
    (hj : j ∈ u.ordinary) (hb : |b / w.g j| ≤ 1/2) (hy : |y / w.g j| ≤ 1/2)
    (ha : 1/4 ≤ |(s.d.v j ⬝ᵥ t.D) / w.g j|) :
    |(u.coeff63 j b - u.coeff63 j y)*(s.d.v j ⬝ᵥ t.D)| ≤
      32*|(y-b)/w.g j| * u.testSize63 t j := by
  refine (u.replace63 hj hb hy _).trans ?_
  exact (mul_le_mul_of_nonneg_left (large_ratio ha (quad_nn t.ok.2.1 (s.d.v j)))
    (by positivity : 0 ≤ 8*|(y-b)/w.g j|)).trans_eq (by unfold testSize63; ring)

variable (o : OrderData N n k) (Yb Yc : Fin n → ℝ)

theorem replace63_inside {d : LogData n k} (t : d.Test)
    (hl : s.late = true) (hj : j ∈ u.ordinary) (hc : j ∈ o.C)
    (hb : |(s.d.v j ⬝ᵥ Yb)/w.g j| ≤ 1/2)
    (hy : |(s.d.v j ⬝ᵥ (Yb+Yc))/w.g j| ≤ 1/2)
    (ha : 1/4 ≤ |(s.d.v j ⬝ᵥ t.D)/w.g j|) :
    |(u.coeff63 j (u.fixedShift o Yb j) - u.coeff63 j (s.d.v j ⬝ᵥ (Yb+Yc))) *
        (s.d.v j ⬝ᵥ t.D)| ≤ 32*|(s.d.v j ⬝ᵥ Yc)/w.g j| * u.testSize63 t j := by
  rw [u.fixedShift_inside o Yb hl hc]
  refine (u.replace63_large t hj hb hy ha).trans_eq ?_
  rw [dotProduct_add,add_sub_cancel_left]

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 10. A single linear functional for all tests and variable corrections

The set K used to compare against the full correction can depend on the
test. The complementary rows retain their fixed coefficient even when
temporarily omitted in the logarithmic comparisons. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (o : OrderData N n k) (Y₀ : Finset (Fin k)) (Yb Yc : Fin n → ℝ)
  {K : Finset (Fin k)} {d : LogData n k} {j : Fin k}

/-- On C this is the variable part alone. Off C it is the full shift. -/
def residual63 (j : Fin k) :=
  ((s.d.v j ⬝ᵥ (Yb+Yc)) - u.fixedShift o Yb j) / w.g j

theorem residual63_inside (hl : s.late = true) (hj : j ∈ o.C) :
    u.residual63 o Yb Yc j = (s.d.v j ⬝ᵥ Yc) / w.g j := by
  rw [residual63,u.fixedShift_inside o Yb hl hj,dotProduct_add,add_sub_cancel_left]

theorem residual63_outside (hj : j ∉ o.C) :
    u.residual63 o Yb Yc j = (s.d.v j ⬝ᵥ (Yb+Yc)) / w.g j := by
  rw [residual63,u.fixedShift_outside o Yb hj,sub_zero]

theorem replace63_sum (t : d.Test) (hK : K ⊆ u.linearRows o Y₀)
    (hb : ∀ j ∈ K, |u.fixedShift o Yb j / w.g j| ≤ 1/2)
    (hy : ∀ j ∈ K, |(s.d.v j ⬝ᵥ (Yb+Yc)) / w.g j| ≤ 1/2) :
    |∑ j ∈ K, (u.coeff63 j (u.fixedShift o Yb j) -
      u.coeff63 j (s.d.v j ⬝ᵥ (Yb+Yc))) * (s.d.v j ⬝ᵥ t.D)| ≤
      8 * Real.sqrt ((∑ j ∈ K, (u.residual63 o Yb Yc j)^2) *
        (∑ j ∈ K, u.testSize63 t j)) := by
  let f (j : Fin k) := |u.residual63 o Yb Yc j|
  let g (j : Fin k) := |(s.d.v j ⬝ᵥ t.D) / w.g j|
  calc
    _ ≤ ∑ j ∈ K, 8*f j*g j := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj =>
      u.replace63 (u.mem_linearRows o Y₀ (hK hj)).1 (hb j hj) (hy j hj) _)
    _ = 8 * ∑ j ∈ K, f j*g j := by simp only [mul_sum,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.le_sqrt_of_sq_le
      refine (sum_mul_sq_le_sq_mul_sq K f g).trans ?_
      have hg (j : Fin k) : (g j)^2 ≤ u.testSize63 t j := by
        rw [show (g j)^2 = _ from sq_abs _,div_pow,testSize63]
        exact div_le_div_of_nonneg_right
          (le_add_of_nonneg_right (quad_nn t.ok.2.1 _)) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hg j)
        (sum_nonneg fun j (_ : j ∈ K) => sq_nonneg (f j))).trans_eq
          (by simp only [f,sq_abs])

/-- Equation (63) with its order of quantifiers. One A works for all the
outgoing tests and all corrections, even when K is picked after both.
Here the outgoing data d may have arbitrary caps and prices. -/
theorem eq63 :
    ∃ A : (Fin n → ℝ) →ₗ[ℝ] ℝ,
      (∀ D : Fin n → ℝ, (∀ i ∉ u.J, D i = 0) → A D = 0) ∧
      (∀ D : Fin n → ℝ, (∀ i ∈ u.J, D i = 0) →
        A D = w.Az D + ∑ j ∈ u.linearRows o Y₀,
          u.coeff63 j (u.fixedShift o Yb j) * (s.d.v j ⬝ᵥ D)) ∧
      ∀ (d : LogData n k) (t : ({d with A := A} : LogData n k).Test)
        (Yc : Fin n → ℝ) (K : Finset (Fin k)), (∀ i ∈ u.J, t.D i = 0) →
        K ⊆ u.linearRows o Y₀ →
        (∀ j ∈ K, |u.fixedShift o Yb j / w.g j| ≤ 1/2) →
        (∀ j ∈ K, |(s.d.v j ⬝ᵥ (Yb+Yc)) / w.g j| ≤ 1/2) →
        |A t.D - (w.Az t.D +
          (∑ j ∈ u.linearRows o Y₀ \ K,
            u.coeff63 j (u.fixedShift o Yb j) * (s.d.v j ⬝ᵥ t.D)) +
          ∑ j ∈ K, u.coeff63 j (s.d.v j ⬝ᵥ (Yb+Yc)) * (s.d.v j ⬝ᵥ t.D))| ≤
          8 * Real.sqrt ((∑ j ∈ K, (u.residual63 o Yb Yc j)^2) *
            (∑ j ∈ K, u.testSize63 t j)) := by
  refine ⟨u.linear63 o Y₀ Yb,fun _ => u.linear63_pinned o Y₀ Yb,
    fun _ => u.linear63_apply o Y₀ Yb,?_⟩
  intro d t Yc K ht hK hb hy
  rw [u.linear63_apply o Y₀ Yb ht,← sum_sdiff hK,← add_assoc,add_sub_add_left_eq_sub,
    ← sum_sub_distrib]
  simp only [← sub_mul]
  exact u.replace63_sum o Y₀ Yb Yc t hK hb hy

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # Section 10, page 25. Numerators and the two reserves in (62)

All projections and floors are in the parent coordinates. The prescribed
covariance is exactly the matrix tested at the two heights. Its two outer
squares yield the reserves for falls and for large tests respectively. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame
open Manuscript (massFree log_numerator_reserve)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {d : LogData n k} (t : d.Test) (Y : Fin n → ℝ) {θ σ : ℝ} {j : Fin k}

def prescribedU (_u : Signing s w r) {d : LogData n k} (t : d.Test) (Y : Fin n → ℝ)
    (θ : ℝ) : Cov n :=
  θ • (vecMulVec w.Dstar w.Dstar + vecMulVec Y Y) + (t.S + θ • vecMulVec t.D t.D)

theorem prescribedU_eq (x : Height.Input w) (hD : x.D = t.D) (hS : x.S = t.S) :
    u.prescribedU t x.Y x.θ = x.U := by
  rw [Height.Input.U,Height.Input.free,hD,hS]
  rfl

def Zout (j : Fin k) :=
  (u.after j + s.d.v j ⬝ᵥ t.D)^2 + quad t.S (s.d.v j) + (u.rowFloor j)^2

def Zin (_u : Signing s w r) {d : LogData n k} (t : d.Test) (Y : Fin n → ℝ)
    (U : Cov n) (j : Fin k) :=
  (w.g j + s.d.v j ⬝ᵥ (t.D + Y))^2 + quad U (s.d.v j) + s.d.ε^2

def psiOut (j : Fin k) :=
  Real.log (u.Zout t j) - Real.log ((u.after j)^2 + (u.rowFloor j)^2)

def psiIn (U : Cov n) (j : Fin k) :=
  Real.log (u.Zin t Y U j) - Real.log ((w.g j)^2 + s.d.ε^2)

def psiHat (U : Cov n) (j : Fin k) :=
  Real.log (u.Zin t Y U j) - Real.log ((w.g j + s.d.v j ⬝ᵥ Y)^2 + s.d.ε^2)

theorem rowFloor_pos (hj : 0 < massFree (s.d.v j) u.J) : 0 < u.rowFloor j :=
  mul_pos s.d.eps_pos hj

theorem rowFloor_le (hj : (∑ i, s.d.v j i ^ 2) ≤ 1) : u.rowFloor j ≤ s.d.ε := by
  refine mul_le_of_le_one_right s.d.eps_pos.le ?_
  apply Real.sqrt_le_iff.mpr
  rw [one_pow]
  exact ⟨zero_le_one,(sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sq_nonneg _)).trans hj⟩

theorem Zout_pos (hj : 0 < massFree (s.d.v j) u.J) : 0 < u.Zout t j :=
  add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (quad_nn t.ok.2.1 _))
    (sq_pos_of_pos (u.rowFloor_pos hj))

theorem Zin_pos {U : Cov n} (hU : U.PosSemidef) (j : Fin k) : 0 < u.Zin t Y U j :=
  add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (quad_nn hU _))
    (sq_pos_of_pos s.d.eps_pos)

private theorem rank_quad (v a : Fin n → ℝ) : quad (vecMulVec a a) v = (v ⬝ᵥ a)^2 := by
  rw [quad,vecMulVec_mulVec,dotProduct_smul,dotProduct_comm a v,sq]
  rfl

theorem prescribed_quad (θ : ℝ) (v : Fin n → ℝ) :
    quad (u.prescribedU t Y θ) v =
      θ*((v ⬝ᵥ w.Dstar)^2 + (v ⬝ᵥ Y)^2) + (quad t.S v + θ*(v ⬝ᵥ t.D)^2) := by
  simp only [prescribedU,quad,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul]
  rw [← rank_quad,← rank_quad,← rank_quad]
  rfl

theorem reserve_D (hθ : 0 ≤ θ) (j : Fin k) :
    quad t.S (s.d.v j) + θ*(s.d.v j ⬝ᵥ t.D)^2 ≤ quad (u.prescribedU t Y θ) (s.d.v j) := by
  rw [u.prescribed_quad]
  exact le_add_of_nonneg_left (by positivity)

theorem reserve_star (hθ : 0 ≤ θ) (j : Fin k) :
    quad t.S (s.d.v j) + θ*(s.d.v j ⬝ᵥ w.Dstar)^2 ≤ quad (u.prescribedU t Y θ) (s.d.v j) := by
  rw [u.prescribed_quad]
  linarith only [mul_nonneg hθ (sq_nonneg (s.d.v j ⬝ᵥ Y)),
    mul_nonneg hθ (sq_nonneg (s.d.v j ⬝ᵥ t.D))]

theorem eq62 {U : Cov n} (hpos : 0 < massFree (s.d.v j) u.J)
    (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1) (hσ : 0 < σ)
    (hr : quad t.S (s.d.v j) + σ ≤ quad U (s.d.v j)) :
    Real.log (u.Zout t j / u.Zin t Y U j) ≤ (u.delta j - s.d.v j ⬝ᵥ Y)^2 / σ := by
  have hs := quad_nn t.ok.2.1 (s.d.v j)
  have hf := pow_le_pow_left₀ (u.rowFloor_pos hpos).le (u.rowFloor_le hunit) 2
  have hz := u.Zout_pos t hpos
  let a := w.g j + s.d.v j ⬝ᵥ (t.D + Y)
  have he : u.after j + s.d.v j ⬝ᵥ t.D = a + (u.delta j - s.d.v j ⬝ᵥ Y) := by
    rw [after]
    unfold a
    rw [dotProduct_add]
    ring
  have ha : 0 < a^2 + quad t.S (s.d.v j) + σ + s.d.ε^2 := by positivity
  have hm : a^2 + quad t.S (s.d.v j) + σ + s.d.ε^2 ≤ u.Zin t Y U j := by
    rw [add_assoc (a^2) _ σ]
    exact add_le_add (add_le_add le_rfl hr) le_rfl
  rw [Real.log_div hz.ne' (ha.trans_le hm).ne']
  rw [Zout,he] at hz ⊢
  exact (sub_le_sub_left (Real.log_le_log ha hm) _).trans
    (log_numerator_reserve hσ hs hf hz)

theorem eq62_D (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (hθ : 0 < θ) (ha : s.d.v j ⬝ᵥ t.D ≠ 0) :
    Real.log (u.Zout t j / u.Zin t Y (u.prescribedU t Y θ) j) ≤
      (u.delta j - s.d.v j ⬝ᵥ Y)^2 / (θ*(s.d.v j ⬝ᵥ t.D)^2) :=
  u.eq62 t Y hpos hunit (mul_pos hθ (sq_pos_of_ne_zero ha)) (u.reserve_D t Y hθ.le j)

theorem eq62_fall (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (hθ : 0 < θ) (hj : w.fall s.q.ordinary j) :
    Real.log (u.Zout t j / u.Zin t Y (u.prescribedU t Y θ) j) ≤
      (u.delta j - s.d.v j ⬝ᵥ Y)^2 / (θ*(s.d.v j ⬝ᵥ w.Dstar)^2) := by
  have ha : s.d.v j ⬝ᵥ w.Dstar ≠ 0 := by
    intro h
    have hf : |w.g j| < |s.d.ell j|/2 := hj.2
    have hg : w.g j = s.d.ell j + s.d.v j ⬝ᵥ w.Dstar := w.g_eq j
    rw [hg,h,add_zero] at hf
    linarith only [hf,abs_nonneg (s.d.ell j)]
  exact u.eq62 t Y hpos hunit (mul_pos hθ (sq_pos_of_ne_zero ha)) (u.reserve_star t Y hθ.le j)

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §4, page 8. Radial increments of the scalar tests in (19)

The derivative condition is imposed almost everywhere on each positive
ray. Absolute continuity on intervals away from zero follows from the
Lipschitz hypothesis. -/
noncomputable section
namespace Slicing.Paper.Gauss
open MeasureTheory Set
open scoped NNReal
variable {w r s : ℝ} {z y : ℝ × ℝ} {F : ℝ × ℝ → ℝ} {C : ℝ≥0}

def scaled (F : ℝ × ℝ → ℝ) (r : ℝ) (z : ℝ × ℝ) := F (r • z) / r

/-- The integrand is min(tw²,1/t)/t at positive radii. -/
def clock (w r : ℝ) := ∫ t in (0:ℝ)..r, min (w^2) (1/t^2)

theorem clock_integrable (w r s : ℝ) :
    IntervalIntegrable (fun t : ℝ => min (w^2) (1/t^2)) volume r s := by
  have hm : Measurable (fun t : ℝ => 1/t^2) :=
    (measurable_const (a := (1:ℝ))).div (measurable_id.pow_const 2)
  refine (intervalIntegrable_const (c := w^2)).mono_fun'
    (measurable_const.min hm).aestronglyMeasurable (ae_of_all _ ?_)
  intro t
  dsimp only
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ min (w^2) (1/t^2) by positivity)]
  exact min_le_left _ _

theorem clock_sub (w r s : ℝ) :
    clock w s - clock w r = ∫ t in r..s, min (w^2) (1/t^2) :=
  sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (clock_integrable w 0 r) (clock_integrable w r s)).symm

theorem clock_nonneg (hr : 0 ≤ r) : 0 ≤ clock w r :=
  intervalIntegral.integral_nonneg_of_forall hr (fun t => by positivity)

theorem clock_mono (hrs : r ≤ s) : clock w r ≤ clock w s := by
  rw [← sub_nonneg,clock_sub]
  exact intervalIntegral.integral_nonneg_of_forall hrs (fun t => by positivity)

theorem clock_small (w : ℝ) (hr : 0 ≤ r) : clock w r ≤ r*w^2 := by
  refine (intervalIntegral.integral_mono_on hr (clock_integrable w 0 r)
    (intervalIntegrable_const (c := w^2)) (fun _ _ => min_le_left _ _)).trans_eq ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem clock_large (w : ℝ) (hr : 0 < r) (hrs : r ≤ s) :
    clock w s - clock w r ≤ 1/r - 1/s := by
  have hp (t : ℝ) (ht : t ∈ uIcc r s) : 0 < t :=
    hr.trans_le (show t ∈ Icc r s by rwa [uIcc_of_le hrs] at ht).1
  have hi : IntervalIntegrable (fun t : ℝ => 1/t^2) volume r s :=
    (continuousOn_const.div (continuousOn_id.pow 2)
      (fun t ht => (pow_pos (hp t ht) 2).ne')).intervalIntegrable
  have hd (t : ℝ) (ht : t ∈ uIcc r s) :
      HasDerivAt (fun x : ℝ => -x⁻¹) (1/t^2) t := by
    simpa only [neg_neg,one_div] using (hasDerivAt_inv (hp t ht).ne').fun_neg
  rw [clock_sub]
  refine (intervalIntegral.integral_mono_on hrs (clock_integrable w r s) hi
    (fun _ _ => min_le_right _ _)).trans_eq ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,one_div,one_div]
  ring

theorem clock_le (hw : 0 ≤ w) (hr : 0 ≤ r) : clock w r ≤ 2*w := by
  rcases hw.eq_or_lt with h|hw
  · subst w
    simpa using clock_small 0 hr
  have hx := clock_small w (one_div_pos.mpr hw).le
  rw [show 1/w*w^2 = w by field_simp] at hx
  rcases le_total r (1/w) with h|h
  · exact (clock_mono h).trans (hx.trans (by linarith))
  · have ht := clock_large w (one_div_pos.mpr hw) h
    rw [one_div_one_div] at ht
    linarith only [ht,hx,one_div_nonneg.mpr hr]

structure ScalarTest (F : ℝ × ℝ → ℝ) (C : ℝ≥0) : Prop where
  zero : F 0 = 0
  lip : LipschitzOnWith C F {z | 0 ≤ z.2}
  ray : ∀ z : ℝ × ℝ, 0 ≤ z.2 → ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∃ v,
    HasDerivAt (fun u : ℝ => F (u • z)) v t ∧
    |t*v - F (t • z)| ≤ (C:ℝ)*min (t^2*(z.1^2+z.2^2)) 1

namespace ScalarTest
variable (h : ScalarTest F C)
include h

theorem scaled_lip (hz : 0 ≤ z.2) (hy : 0 ≤ y.2) (hr : 0 < r) :
    |scaled F r z - scaled F r y| ≤ (C:ℝ)*‖z - y‖ := by
  have hl := h.lip.norm_sub_le
    (show r • z ∈ {p : ℝ × ℝ | 0 ≤ p.2} from mul_nonneg hr.le hz)
    (show r • y ∈ {p : ℝ × ℝ | 0 ≤ p.2} from mul_nonneg hr.le hy)
  rw [Real.norm_eq_abs,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hl
  rw [scaled,scaled,← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  exact hl.trans_eq (by ring)

theorem scaled_abs (hz : 0 ≤ z.2) (hw : 0 ≤ w) (hzw : z.1^2+z.2^2 ≤ w^2) (hr : 0 < r) :
    |scaled F r z| ≤ (C:ℝ)*w := by
  have hl := h.scaled_lip hz (y := 0) le_rfl hr
  rw [show scaled F r 0 = 0 by simp [scaled,h.zero],sub_zero,sub_zero] at hl
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans hzw) hw)
    (abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans hzw) hw)

theorem scaled_ac (hz : 0 ≤ z.2) (hr : 0 < r) (hrs : r ≤ s) :
    AbsolutelyContinuousOnInterval (fun t => scaled F t z) r s := by
  have hp (t : ℝ) (ht : t ∈ uIcc r s) : 0 < t :=
    hr.trans_le (show t ∈ Icc r s by rwa [uIcc_of_le hrs] at ht).1
  have h₀ : ContDiff ℝ 1 (fun t : ℝ => t • z) := contDiff_id.smul contDiff_const
  have h₁ : AbsolutelyContinuousOnInterval (fun t : ℝ => F (t • z)) r s :=
    h.lip.comp_absolutelyContinuousOnInterval
      (fun t ht => mul_nonneg (hp t ht).le hz) h₀.contDiffOn.absolutelyContinuousOnInterval
  have h₂ : ContDiffOn ℝ 1 (fun t : ℝ => t⁻¹) (uIcc r s) :=
    contDiffOn_id.inv (fun t ht => (hp t ht).ne')
  simp only [scaled,div_eq_mul_inv]
  exact h₁.fun_mul h₂.absolutelyContinuousOnInterval

theorem scaled_deriv (hz : 0 ≤ z.2) (hzw : z.1^2+z.2^2 ≤ w^2) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      |deriv (fun u => scaled F u z) t| ≤ (C:ℝ)*min (w^2) (1/t^2) := by
  filter_upwards [h.ray z hz,ae_restrict_mem measurableSet_Ioi] with t ht hp
  obtain ⟨v,hd,hv⟩ := ht
  have ht₀ : 0 < t := hp
  have he : deriv (fun u => scaled F u z) t = (v*t - F (t • z)*1)/t^2 :=
    (hd.fun_div (hasDerivAt_id' t) ht₀.ne').deriv
  rw [he,mul_one,mul_comm v t,abs_div,abs_of_nonneg (sq_nonneg t)]
  refine (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans ?_
  rw [mul_div_assoc,← min_div_div_right (sq_nonneg t),
    mul_div_cancel_left₀ _ (pow_ne_zero 2 ht₀.ne')]
  exact mul_le_mul_of_nonneg_left (min_le_min_right _ hzw) C.coe_nonneg

theorem radial_abs (hz : 0 ≤ z.2) (hzw : z.1^2+z.2^2 ≤ w^2) (hr : 0 < r) (hrs : r ≤ s) :
    |scaled F r z - scaled F s z| ≤ (C:ℝ)*(clock w s-clock w r) := by
  have hac := h.scaled_ac hz hr hrs
  have hd := h.scaled_deriv hz hzw
  have hsub : Icc r s ⊆ Ioi 0 := fun t ht => hr.trans_le ht.1
  rw [abs_sub_comm,← hac.integral_deriv_eq_sub,clock_sub,
    ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.abs_integral_le_integral_abs hrs).trans
    (intervalIntegral.integral_mono_ae_restrict hrs hac.intervalIntegrable_deriv.abs
      ((clock_integrable w r s).const_mul _) (ae_restrict_of_ae_restrict_of_subset hsub hd))

theorem radial (hz : 0 ≤ z.2) (hw : 0 ≤ w) (hzw : z.1^2+z.2^2 ≤ w^2)
    (hr : 0 < r) (hrs : r ≤ s) :
    (scaled F r z - scaled F s z)^2 ≤ 2*(C:ℝ)^2*w*(clock w s-clock w r) := by
  have h₁ := h.radial_abs hz hzw hr hrs
  have h₂ : |scaled F r z - scaled F s z| ≤ 2*(C:ℝ)*w :=
    (abs_sub _ _).trans ((add_le_add (h.scaled_abs hz hw hzw hr)
      (h.scaled_abs hz hw hzw (hr.trans_le hrs))).trans_eq (by ring))
  rw [← sq_abs,sq]
  exact (mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)).trans_eq (by ring)

end ScalarTest
end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # Section 10. The signed expansion at a small test

Expanding the ratio before taking its logarithm makes the vanishing of
the second order term at the origin explicit. The two nonconstant terms
in the ratio are 2t/(1+u) and (t²+s²)/(1+u)². -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Real

def fraction (t s : ℝ) := 2*(1+t)/((1+t)^2+s^2)
def radius (t s : ℝ) := min 1 (Real.sqrt (t^2+s^2))
def ratio (t s u : ℝ) := ((1+u+t)^2+s^2)/(1+u)^2

variable {t s u : ℝ}

private theorem small_scale (ht : |t| ≤ 1/2) (s : ℝ) :
    |t| ≤ 4*((1+t)^2+s^2)*radius t s ∧
    t^2+s^2 ≤ 4*((1+t)^2+s^2)*radius t s := by
  have h : 1/4 ≤ (1+t)^2+s^2 := by
    linarith only [(abs_le.mp ht).1,sq_nonneg (t+1/2),sq_nonneg s]
  have h₁ : |t| ≤ radius t s := le_min (ht.trans (by norm_num))
    (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)))
  have h₂ : radius t s ≤ 4*((1+t)^2+s^2)*radius t s :=
    le_mul_of_one_le_left ((abs_nonneg t).trans h₁) (by linarith only [h])
  refine ⟨h₁.trans h₂,?_⟩
  unfold radius
  rcases le_total 1 (Real.sqrt (t^2+s^2)) with h₃|h₃
  · rw [min_eq_left h₃,mul_one]
    linarith only [(abs_le.mp ht).1,sq_nonneg (t+1/2),sq_nonneg s]
  refine le_trans ?_ h₂
  rw [radius,min_eq_right h₃]
  exact (Real.sq_sqrt (by positivity : 0 ≤ t^2+s^2)).symm.trans_le
    (sq_le (Real.sqrt_nonneg _) h₃)

private theorem ratio_error (ht : |t| ≤ 1/2) (s : ℝ) (hu : |u| ≤ 1/4) :
    let a := (1+t)^2+s^2
    let R := radius t s
    |ratio t s u - a| ≤ 40*a*R*|u| ∧
    |ratio t s u - a - u*(-2*t - 2*(t^2+s^2))| ≤ 48*a*R*u^2 := by
  dsimp only
  let a := (1+t)^2+s^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hR : 0 ≤ radius t s := by unfold radius; positivity
  obtain ⟨ht',hQ⟩ := small_scale ht s
  obtain ⟨hul,hur⟩ := abs_le.mp hu
  have hp : 0 < 1+u := by linarith only [hul]
  have hl : 1/(1+u) ≤ 2 := (div_le_iff₀ hp).mpr (by linarith only [hul])
  have h₂ : 1/(1+u)^2 ≤ 2 := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [hul,sq_nonneg (u+1/4)])
  have hm : |2*t/(1+u)| ≤ 16*a*radius t s := by
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2),
      div_eq_mul_one_div]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ)≤2)) hl
      (by positivity) (by positivity)).trans_eq (by unfold a; ring)
  have hn (b : ℝ) (hb : |b| ≤ 4) :
      |(t^2+s^2)*b/(1+u)^2| ≤ 32*a*radius t s := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (1+u)),
      abs_of_nonneg (by positivity : 0 ≤ t^2+s^2),div_eq_mul_one_div]
    exact (mul_le_mul (mul_le_mul hQ hb (abs_nonneg _) (by positivity)) h₂
      (by positivity) (by positivity)).trans_eq (by unfold a; ring)
  constructor
  · rw [show ratio t s u - ((1+t)^2+s^2) =
        -(2*t/(1+u)+(t^2+s^2)*(2+u)/(1+u)^2)*u by
          unfold ratio; field_simp; ring,abs_mul,abs_neg]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hn' : |(t^2+s^2)*(2+u)/(1+u)^2| ≤ 24*a*radius t s := by
      have hb : |2+u| ≤ 3 := abs_le.mpr ⟨by linarith only [hul],by linarith only [hur]⟩
      rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (1+u)),
        abs_of_nonneg (by positivity : 0 ≤ t^2+s^2),div_eq_mul_one_div]
      exact (mul_le_mul (mul_le_mul hQ hb (abs_nonneg _) (by positivity)) h₂
        (by positivity) (by positivity)).trans_eq (by unfold a; ring)
    exact (abs_add_le _ _).trans ((add_le_add hm hn').trans_eq (by unfold a; ring))
  · rw [show ratio t s u - ((1+t)^2+s^2) - u*(-2*t - 2*(t^2+s^2)) =
        (2*t/(1+u)+(t^2+s^2)*(3+2*u)/(1+u)^2)*u^2 by
          unfold ratio; field_simp; ring,abs_mul,abs_of_nonneg (sq_nonneg u)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hb : |3+2*u| ≤ 4 := abs_le.mpr ⟨by linarith only [hul],by linarith only [hur]⟩
    exact (abs_add_le _ _).trans ((add_le_add hm (hn _ hb)).trans_eq (by unfold a; ring))

private theorem log_error {a x m R u : ℝ} (ha : 0 < a) (hR : 0 ≤ R) (hR' : R ≤ 1)
    (hx : a ≤ 64*x) (hd : |x-a| ≤ 40*a*R*|u|)
    (he : |x-a-u*m| ≤ 48*a*R*u^2) :
    |Real.log x - Real.log a - u*(m/a)| ≤ 102448*u^2*R := by
  have hp : 0 < x := by linarith only [ha,hx]
  have h₀ := Real.one_sub_inv_le_log_of_pos (div_pos hp ha)
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hp ha)
  rw [Real.log_div hp.ne' ha.ne',inv_div] at h₀
  rw [Real.log_div hp.ne' ha.ne'] at h₁
  have hd₂ := pow_le_pow_left₀ (abs_nonneg _) hd 2
  simp only [sq_abs,mul_pow] at hd₂
  have h₂ : (x-a)^2/(a*x) ≤ 102400*u^2*R := by
    rw [div_le_iff₀ (by positivity)]
    refine hd₂.trans ?_
    have hxa := mul_le_mul_of_nonneg_left hx ha.le
    have hR₂ : R^2 ≤ R := by nlinarith
    linarith only [mul_le_mul (show a^2 ≤ 64*(a*x) by linarith only [hxa])
        (mul_le_mul_of_nonneg_right hR₂ (sq_nonneg u)) (by positivity) (by positivity)]
  have h₃ : |(x-a)/a - u*(m/a)| ≤ 48*u^2*R := by
    rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos ha,div_le_iff₀ ha]
    exact he.trans_eq (by ring)
  have h₄ : 1-a/x = (x-a)/a - (x-a)^2/(a*x) := by field_simp; ring
  have h₅ : x/a-1 = (x-a)/a := by field_simp
  rw [h₄] at h₀
  rw [h₅] at h₁
  exact abs_le.mpr ⟨by linarith only [h₀,h₂,(abs_le.mp h₃).1],
    by linarith only [h₁,(abs_le.mp h₃).2,mul_nonneg (sq_nonneg u) hR]⟩

theorem signed_taylor (ht : |t| ≤ 1/2) (s : ℝ) (hu : |u| ≤ 1/4) :
    |Real.log (ratio t s u) - Real.log ((1+t)^2+s^2) - u*(fraction t s-2)| ≤
      102448*u^2*radius t s := by
  have hp : 0 < 1+u := by linarith only [(abs_le.mp hu).1]
  have hq : 0 < 1+t := by linarith only [(abs_le.mp ht).1]
  have ha : 0 < (1+t)^2+s^2 := by positivity
  have hx : (1+t)^2+s^2 ≤ 64*ratio t s u := by
    have h₁ : (1+t)^2+s^2 ≤ 9/4+s^2 := by
      exact add_le_add ((pow_le_pow_left₀ hq.le (by linarith only [(abs_le.mp ht).2] :
        1+t ≤ 3/2) 2).trans_eq (by norm_num)) le_rfl
    have h₂ : (1+u)^2 ≤ 25/16 := (pow_le_pow_left₀ hp.le
      (by linarith only [(abs_le.mp hu).2] : 1+u ≤ 5/4) 2).trans_eq (by norm_num)
    have h₃ : (1/4:ℝ)^2 ≤ (1+u+t)^2 := pow_le_pow_left₀ (by norm_num)
      (by linarith only [(abs_le.mp ht).1,(abs_le.mp hu).1]) 2
    rw [ratio,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity),h₃,sq_nonneg s]
  have hf : fraction t s - 2 = (-2*t - 2*(t^2+s^2))/((1+t)^2+s^2) := by
    unfold fraction
    field_simp
    ring
  rw [hf]
  obtain ⟨hd,he⟩ := ratio_error ht s hu
  exact log_error ha (by unfold radius; positivity) (min_le_left _ _) hx hd he

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! # Section 10. Interpolating the signed small and large test estimates (64)

The large-test hypothesis controls only the numerator. This permits
using either the full square from (62) or the later reserved refinement.
The cutoff is constant near the origin. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Real
variable {g Δ α S y s t H a b c d e : ℝ}

private theorem floor_shift (hg : g ≠ 0) (ha : g^2 ≤ 16*a) (e : ℝ) :
    Real.log (a+e^2) - Real.log a ≤ 16*(e/g)^2 := by
  have h : 0 < a := by linarith only [sq_pos_of_ne_zero hg,ha]
  rw [← Real.log_div (by positivity) h.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [add_div,div_self h.ne',add_sub_cancel_left,div_pow,← mul_div_assoc,
    div_le_div_iff₀ h (sq_pos_of_ne_zero hg)]
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg e)]

private theorem small_signed (hg : g ≠ 0) (ht : |α/g| ≤ 1/2) (hs : s^2 = S/g^2)
    (hu : |Δ/g| ≤ 1/4) (e : ℝ) :
    |Real.log ((g+Δ+α)^2+S+e^2) - Real.log ((g+Δ)^2+e^2) -
      Real.log ((1+α/g)^2+s^2) - (Δ/g)*(fraction (α/g) s-2)| ≤
      102448*(Δ/g)^2*radius (α/g) s + 16*(e/g)^2 := by
  have hg₂ := sq_pos_of_ne_zero hg
  have h₁ : 1/4 ≤ 1+Δ/g := by linarith only [(abs_le.mp hu).1]
  have h₂ : 1/4 ≤ 1+Δ/g+α/g := by
    linarith only [(abs_le.mp hu).1,(abs_le.mp ht).1]
  have h₃ : g^2 ≤ 16*(g+Δ)^2 := by
    have h := pow_le_pow_left₀ (by norm_num) h₁ 2
    rw [show 1+Δ/g = (g+Δ)/g by rw [add_div,div_self hg],div_pow (g+Δ) g,le_div_iff₀ hg₂] at h
    linarith only [h]
  have h₄ : g^2 ≤ 16*((g+Δ+α)^2+S) := by
    have h := ((pow_le_pow_left₀ (by norm_num) h₂ 2).trans
      (le_add_of_nonneg_right (sq_nonneg s)))
    rw [show 1+Δ/g+α/g = (g+Δ+α)/g by rw [add_div,add_div,div_self hg],
      div_pow (g+Δ+α) g,hs,← add_div,le_div_iff₀ hg₂] at h
    linarith only [h]
  have ha : 0 < (g+Δ)^2 := by linarith only [h₃,hg₂]
  have hb : 0 < (g+Δ+α)^2+S := by linarith only [h₄,hg₂]
  have heq : ratio (α/g) s (Δ/g) = ((g+Δ+α)^2+S)/(g+Δ)^2 := by
    rw [ratio,show 1+Δ/g = (g+Δ)/g by rw [add_div,div_self hg],← add_div,
      div_pow,div_pow,hs,← add_div,div_div_div_cancel_right₀ hg₂.ne']
  have h := signed_taylor ht s hu
  rw [heq,Real.log_div hb.ne' ha.ne'] at h
  have hor := Real.log_le_log ha (le_add_of_nonneg_right (sq_nonneg e))
  have hin := Real.log_le_log hb (le_add_of_nonneg_right (sq_nonneg e))
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1,hin,floor_shift hg h₃ e],
    by linarith only [(abs_le.mp h).2,hor,floor_shift hg h₄ e]⟩

theorem signed_small (hg : g ≠ 0) (ht : |α/g| ≤ 1/2) (hs : s^2 = S/g^2)
    (hΔ : |Δ/g| ≤ 1/4) (hy : |y/g| ≤ 1/4)
    (hf : 0 ≤ b) (he : b ≤ e) (hS : S ≤ a) :
    (Real.log ((g+Δ+α)^2+S+b^2) - Real.log ((g+Δ)^2+b^2)) -
      (Real.log ((g+y+α)^2+a+e^2) - Real.log ((g+y)^2+e^2)) ≤
      (Δ/g-y/g)*(fraction (α/g) s - 2) +
      102448*((Δ/g)^2+(y/g)^2)*radius (α/g) s + 32*(e/g)^2 := by
  have h₁ := (abs_le.mp (small_signed hg ht hs hΔ b)).2
  have h₂ := (abs_le.mp (small_signed hg ht hs hy e)).1
  have he' : (b/g)^2 ≤ (e/g)^2 := by
    rw [div_pow,div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hf he 2) (sq_nonneg _)
  have hp : 0 < (g+y+α)^2 + S := by
    have h : 0 < (1+y/g+α/g)^2 + s^2 := add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (by linarith only [(abs_le.mp ht).1,(abs_le.mp hy).1])) (sq_nonneg _)
    rw [show 1+y/g+α/g = (g+y+α)/g by rw [add_div,add_div,div_self hg],
      div_pow,hs,← add_div] at h
    rw [lt_div_iff₀ (sq_pos_of_ne_zero hg),zero_mul] at h
    exact h
  have h₃ := Real.log_le_log (show 0 < (g+y+α)^2+S+e^2 by positivity)
    (add_le_add (add_le_add le_rfl hS) le_rfl)
  linarith only [h₁,h₂,h₃,he']

theorem signed_denominator (hg : g ≠ 0) (hΔ : |Δ/g| ≤ 1/4)
    (hy : |y/g| ≤ 1/4) (e b : ℝ) :
    Real.log ((g+y)^2+e^2) - Real.log ((g+Δ)^2+b^2) ≤
      -2*(Δ/g-y/g) + 4*((Δ/g)^2+(y/g)^2) + (e/g)^2 := by
  have h₁ : 0 < 1+Δ/g := by linarith only [(abs_le.mp hΔ).1]
  have h₂ : 0 < 1+y/g := by linarith only [(abs_le.mp hy).1]
  have h₃ : 0 < g^2 := sq_pos_of_ne_zero hg
  have heq (x z : ℝ) (hx : 0 < 1+x/g) :
      Real.log ((1+x/g)^2+(z/g)^2) = Real.log ((g+x)^2+z^2)-Real.log (g^2) := by
    have hnx : g+x ≠ 0 := by
      rw [show 1+x/g = (g+x)/g by rw [add_div,div_self hg]] at hx
      exact (div_ne_zero_iff.mp hx.ne').1
    rw [show 1+x/g = (g+x)/g by rw [add_div,div_self hg],div_pow,div_pow,
      ← add_div,Real.log_div (by positivity) h₃.ne']
  have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+y/g)^2+(e/g)^2)
  have hl : 2*(Δ/g)-4*(Δ/g)^2 ≤ Real.log ((1+Δ/g)^2+(b/g)^2) := by
    have h : Δ/g - 2*(Δ/g)^2 ≤ 1-(1+Δ/g)⁻¹ := by
      rw [le_sub_comm,inv_le_iff_one_le_mul₀ h₁]
      linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hΔ).1 (sq_nonneg (Δ/g)),
        sq_nonneg (Δ/g)]
    refine le_trans ?_ (Real.log_le_log (sq_pos_of_pos h₁) (le_add_of_nonneg_right (sq_nonneg _)))
    rw [Real.log_pow,Nat.cast_ofNat]
    linarith only [h,Real.one_sub_inv_le_log_of_pos h₁]
  rw [heq y e h₂] at hu
  rw [heq Δ b h₁] at hl
  linarith only [hu,hl,sq_nonneg (y/g)]

def χ₀ (t : ℝ) := max 0 (min 1 (2-4*|t|))
def F64 (z : ℝ × ℝ) := χ₀ z.1*fraction z.1 z.2 - 2

theorem χ₀_inner (ht : |t| ≤ 1/4) : χ₀ t = 1 := by
  rw [χ₀,min_eq_left (by linarith only [ht]),max_eq_right zero_le_one]

theorem χ₀_outer (ht : 1/2 ≤ |t|) : χ₀ t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith only [ht]))

theorem signed_interpolate (ht : |t| ≤ 1/2 → a ≤ b*(fraction t s-2)+c)
    (hu : 1/4 < |t| → a ≤ -2*b+c+H) (hp : 0 ≤ H) :
    a ≤ b*F64 (t,s) + c + if 1/4 < |t| then H else 0 := by
  change a ≤ b*(χ₀ t*fraction t s-2) + c + _
  by_cases h : 1/4 < |t|
  · rw [ite_eq_left h]
    rcases le_total (1/2) |t| with h'|h'
    · rw [χ₀_outer h',zero_mul]
      linarith only [hu h]
    have h₀ : 0 ≤ χ₀ t := le_max_left _ _
    have h₁ : χ₀ t ≤ 1 := max_le zero_le_one (min_le_left _ _)
    linarith only [mul_le_mul_of_nonneg_left (ht h') h₀,
      mul_le_mul_of_nonneg_left (hu h) (sub_nonneg.mpr h₁),mul_nonneg h₀ hp]
  · rw [ite_eq_right h,add_zero,χ₀_inner (le_of_not_gt h),one_mul]
    exact ht ((le_of_not_gt h).trans (by norm_num))

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! §10. The cutoff in (64) defines a Lipschitz scalar test. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open scoped NNReal
variable {x y a b M : ℝ}

theorem χ₀_bounds (x : ℝ) : 0 ≤ χ₀ x ∧ χ₀ x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem χ₀_diff (x a : ℝ) : |χ₀ x - χ₀ a| ≤ 4 * |x-a| := by
  unfold χ₀
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),
    show 2-4*|x|-(2-4*|a|) = -(4*(|x|-|a|)) by ring,abs_neg,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by norm_num)

theorem den_quarter (hx : |x| ≤ 1/2) (y : ℝ) : 1/4 ≤ (1+x)^2 + y^2 := by
  have h : (1/2:ℝ) ≤ 1+x := by linarith only [(abs_le.mp hx).1]
  linarith only [pow_le_pow_left₀ (by norm_num) h 2,sq_nonneg y]

theorem fraction_four (hx : |x| ≤ 1/2) (y : ℝ) : |fraction x y| ≤ 4 := by
  have h : (1/2:ℝ) ≤ 1+x := by linarith only [(abs_le.mp hx).1]
  have hd : 0 < (1+x)^2+y^2 := by linarith only [den_quarter hx y]
  have h' : 0 < 1+x := by linarith only [h]
  rw [fraction,abs_of_pos (by positivity),div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right h h'.le, sq_nonneg y]

private theorem inversion (h : 0 < x^2+y^2) (h' : 0 < a^2+b^2) :
    (2*x/(x^2+y^2)-2*a/(a^2+b^2))^2 + (2*y/(x^2+y^2)-2*b/(a^2+b^2))^2 =
    4*((x-a)^2+(y-b)^2)/((x^2+y^2)*(a^2+b^2)) := by
  field_simp
  ring

theorem fraction_diff (hx : |x| ≤ 1/2) (ha : |a| ≤ 1/2)
    (h₁ : |x-a| ≤ M) (h₂ : |y-b| ≤ M) : |fraction x y - fraction a b| ≤ 16*M := by
  have hn := (abs_nonneg _).trans h₁
  have hd := den_quarter hx y
  have he := den_quarter ha b
  have hp : 0 < (1+x)^2+y^2 := by linarith only [hd]
  have hq : 0 < (1+a)^2+b^2 := by linarith only [he]
  have hab := inversion hp hq
  rw [add_sub_add_left_eq_sub] at hab
  suffices (fraction x y - fraction a b)^2 ≤ (16*M)^2 by
    exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
  unfold fraction
  refine (le_add_of_nonneg_right (sq_nonneg _)).trans (hab.le.trans ?_)
  rw [div_le_iff₀ (mul_pos hp hq)]
  have hde := mul_le_mul hd he (by norm_num) hp.le
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃ h₄
  linarith only [mul_le_mul_of_nonneg_left hde (sq_nonneg (16*M)),h₃,h₄,sq_nonneg M]

theorem F64_diff (h₁ : |x-a| ≤ M) (h₂ : |y-b| ≤ M) :
    |F64 (x,y) - F64 (a,b)| ≤ 32*M := by
  wlog hw : |x| ≤ |a| generalizing x y a b
  · rw [abs_sub_comm]
    exact this (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (le_of_not_ge hw)
  have hn := (abs_nonneg _).trans h₁
  change |χ₀ x*fraction x y-2 - (χ₀ a*fraction a b-2)| ≤ _
  rw [sub_sub_sub_cancel_right]
  rcases le_total (1/2:ℝ) |x| with hx|hx
  · rw [χ₀_outer hx, χ₀_outer (hx.trans hw),zero_mul,zero_mul,sub_self,abs_zero]
    positivity
  rw [show χ₀ x*fraction x y-χ₀ a*fraction a b =
    (χ₀ x-χ₀ a)*fraction x y+χ₀ a*(fraction x y-fraction a b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h := mul_le_mul ((χ₀_diff x a).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
    (fraction_four hx y) (abs_nonneg _) (by positivity)
  have h' : |χ₀ a*(fraction x y-fraction a b)| ≤ 16*M := by
    rcases le_total (1/2:ℝ) |a| with ha|ha
    · rw [χ₀_outer ha,zero_mul,abs_zero]
      positivity
    rw [abs_mul,abs_of_nonneg (χ₀_bounds a).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (χ₀_bounds a).2).trans
      (fraction_diff hx ha h₁ h₂)
  linarith only [h,h']

theorem F64_zero : F64 0 = 0 := by norm_num [F64,χ₀,fraction]

theorem F64_lip : LipschitzWith 1000 F64 := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z u
  rw [Real.dist_eq,dist_eq_norm]
  have hm := norm_nonneg (z-u)
  have h : ‖z-u‖ = max |z.1-u.1| |z.2-u.2| := by simp [Prod.norm_def,Real.norm_eq_abs]
  apply (F64_diff (M:=‖z-u‖) (show |z.1-u.1| ≤ _ by rw [h]; exact le_max_left _ _)
    (show |z.2-u.2| ≤ _ by rw [h]; exact le_max_right _ _)).trans
  norm_num
  linarith only [hm]

end Slicing.Paper.Outgoing
end
end
