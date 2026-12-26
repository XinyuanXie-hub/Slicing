module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Push
public import Slicing.PaperOutgoingMasks
public import Slicing.PaperCorrectionMapDelete
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Slicing.PaperFiber
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-! # §2, page 5. The two bounds on each remaining candidate list

The rows are prepared on F₁ before optional deletion. The scalar data
use these full prepared rows. Only the matrix and vector norms in the
two output inequalities are restricted to fewer coordinates. -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {n m k : ℕ} {ι : Type*}

private def project (J : Finset (Fin m)) (z : Fin m → ℝ) (i : Fin m) :=
  if i ∈ J then z i else 0

private theorem project_norm (J : Finset (Fin m)) (z : Fin m → ℝ) :
    (∑ i, (project J z i)^2) ≤ ∑ i, (z i)^2 := by
  refine sum_le_sum fun i _ => ?_
  unfold project
  split
  · exact le_rfl
  · simpa using sq_nonneg (z i)

private theorem project_symm (J : Finset (Fin m)) (c z : Fin m → ℝ) :
    (∑ i, project J c i * z i) = ∑ i, c i * project J z i := by
  exact sum_congr rfl fun i _ => by by_cases hi : i ∈ J <;> simp [project,hi]

private theorem frame_row {c : Fin k → Fin m → ℝ} {S : Finset (Fin k)} {A : ℝ}
    (ha : 0 ≤ A) (h : ∀ z : Fin m → ℝ,
      (∑ j ∈ S, (∑ i, c j i * z i)^2) ≤ A * ∑ i, (z i)^2)
    {j : Fin k} (hj : j ∈ S) : (∑ i, (c j i)^2) ≤ A := by
  have h₁ := (single_le_sum (f := fun a => (∑ i, c a i * c j i)^2)
    (fun a _ => sq_nonneg _) hj).trans (h (c j))
  simp_rw [← sq] at h₁
  by_cases hp : 0 < ∑ i, (c j i)^2
  · rw [sq] at h₁
    exact le_of_mul_le_mul_right h₁ hp
  · exact (le_of_not_gt hp).trans ha

namespace Proposal
variable {q : Groups n k ι} {x : RowData m k} (r : Proposal q x)

def labelOf (j : Fin k) : ι ⊕ ℝ :=
  if h : ∃ i ∈ r.labels, j ∈ (r.proposedGroup i).rows then h.choose else .inr 1

theorem label_mem {j : Fin k} (hj : j ∉ r.X) :
    r.labelOf j ∈ r.labels ∧ j ∈ (r.proposedGroup (r.labelOf j)).rows := by
  have h : ∃ i ∈ r.labels, j ∈ (r.proposedGroup i).rows := by
    apply mem_biUnion.mp
    rw [r.labels_cover]
    exact mem_sdiff.mpr ⟨mem_univ _,hj⟩
  rw [labelOf,dite_eq_left h]
  exact h.choose_spec

theorem label_eq {j : Fin k} {i : ι ⊕ ℝ} (hi : i ∈ r.labels)
    (hj : j ∈ (r.proposedGroup i).rows) : r.labelOf j = i := by
  have h : j ∈ univ \ r.X := by rw [← r.labels_cover]; exact mem_biUnion.mpr ⟨i,hi,hj⟩
  obtain ⟨ha,hb⟩ := r.label_mem (mem_sdiff.mp h).2
  by_contra hn
  exact disjoint_left.mp (r.labels_disjoint _ ha _ hi hn) hb hj

def recentRows := (univ \ r.X).filter fun j => ¬ (r.proposedGroup (r.labelOf j)).old n

def preparedRow (j : Fin k) (i : Fin m) := if i ∈ r.F₁ then x.v j i / r.target j else 0

theorem prepared_frame (hph : r.phaseOne = false)
    (i : ι ⊕ ℝ) (hi : i ∈ r.labels) (z : Fin m → ℝ) :
    (∑ j ∈ (r.proposedGroup i).rows, (∑ l, r.preparedRow j l * z l)^2) ≤
      r.C*r.proposedWeight i * ∑ l, (z l)^2 := by
  have hw : 0 ≤ r.proposedWeight i := ((r.proposed hph).weight_pos i hi).le
  have h := r.labels_matrix i hi (project r.F₁ z) (fun l hl => by simp [project,hl])
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left (project_norm r.F₁ z)
    (mul_nonneg r.rows.constants.2.le hw)))
  exact sum_congr rfl fun j _ =>
    congrArg (fun t : ℝ => t^2) (project_symm r.F₁ (fun l => x.v j l / r.target j) z)

end Proposal

namespace OrderData
variable (o : OrderData n m k) {F C : ℝ} {I : Finset (Fin k)} {j : Fin k}

/-- A consequence of the group frame and (11) proved for proposals below. -/
structure Prepared (C : ℝ) : Prop where
  pos : 0 < C
  row : ∀ j ∈ o.recent, o.d j ≤ C*o.f j
  light : ∀ u, 1/(o.M*L n*T n) ≤ u → u ≤ 1 → ∀ z : Fin m → ℝ,
    (∑ j ∈ o.recent with o.f j < u, (∑ i, o.c j i*z i)^2) ≤
      4*C*o.p*u * ∑ i, (z i)^2

def remaining (F : ℝ) := (o.Bplus \ o.heavy).filter fun j => o.Fhat j ≤ F

def restrict (J : Finset (Fin m)) (j : Fin k) (i : Fin m) :=
  if i ∈ J then o.c j i else 0

theorem mem_remaining (hj : j ∈ o.remaining F) :
    j ∈ o.recent ∧ o.fend ≤ o.f j ∧ j ∉ o.heavy ∧ o.Fhat j ≤ F := by
  obtain ⟨h,hF⟩ := mem_filter.mp hj
  obtain ⟨hb,hh⟩ := mem_sdiff.mp h
  obtain ⟨hr,hf⟩ := mem_filter.mp hb
  exact ⟨hr,hf,hh,hF⟩

theorem remaining_f (hj : j ∈ o.remaining F) : o.f j ≤ F := by
  obtain ⟨hr,_,hh,hF⟩ := o.mem_remaining hj
  exact (le_min (o.nonheavy_f hr hh).le (le_max_left _ _)).trans hF

theorem remaining_d (hj : j ∈ o.remaining F) (ha : o.a ≤ 1/T n)
    (hC : C*T n ≤ L n) (hp : o.Prepared C) : o.d j ≤ F/T n := by
  obtain ⟨hr,_,hh,hF⟩ := o.mem_remaining hj
  rw [le_div_iff₀ o.tp,mul_comm]
  refine (le_min ?_ (le_max_right _ _)).trans hF
  rw [mul_comm,← le_div_iff₀ o.tp]
  by_cases hb : j ∈ o.B
  · exact (o.nonheavy_d hb hh).le.trans (o.bStar_mul ha)
  · have hf : o.f j ≤ 1/L n := le_of_not_ge fun h => hb (mem_filter.mpr ⟨hr,h⟩)
    refine (hp.row j hr).trans ((mul_le_mul_of_nonneg_left hf hp.pos.le).trans ?_)
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ o.lp o.tp,one_mul]
    exact hC

/-- The strict cutoff used in (11) is chosen above F unless clipped to
one. At that endpoint, exclusion of heavy rows gives the strict bound. -/
theorem remaining_frame (hI : I ⊆ o.remaining F) (hF : 0 ≤ F)
    (hp : o.Prepared C) (z : Fin m → ℝ) :
    (∑ j ∈ I, (∑ i, o.c j i*z i)^2) ≤ 8*C*o.p*F * ∑ i, (z i)^2 := by
  have h₀ := hp.pos
  have h₁ := o.pp
  have hz : 0 ≤ ∑ i, (z i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases I.eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,sum_empty]
    positivity
  let u := min 1 (2*F)
  have h2 : F < 2*F := by
    have hpos := (o.f_pos (o.mem_remaining (hI hj)).1).trans_le (o.remaining_f (hI hj))
    linarith only [hpos]
  have hs : I ⊆ o.recent.filter fun j => o.f j < u := by
    intro i hi
    obtain ⟨hr,_,hh,_⟩ := o.mem_remaining (hI hi)
    exact mem_filter.mpr ⟨hr,lt_min (o.nonheavy_f hr hh) ((o.remaining_f (hI hi)).trans_lt h2)⟩
  have hu : 1/(o.M*L n*T n) ≤ u := o.fend_lower.trans
    ((o.mem_remaining (hI hj)).2.1.trans (mem_filter.mp (hs hj)).2.le)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
    ((hp.light u hu (min_le_left _ _) z).trans (mul_le_mul_of_nonneg_right ?_ hz))
  exact (mul_le_mul_of_nonneg_left (min_le_right 1 (2*F))
    (by positivity : 0 ≤ 4*C*o.p)).trans_eq (by ring)

/-- Both estimates persist on every set J of surviving coordinates. -/
theorem remaining_restrict (hI : I ⊆ o.remaining F) (hF : 0 ≤ F) (_hF' : F ≤ 1)
    (ha : o.a ≤ 1/T n) (hC : C*T n ≤ L n) (hp : o.Prepared C) (J : Finset (Fin m)) :
    (∀ z : Fin m → ℝ, (∑ j ∈ I, (∑ i, o.restrict J j i * z i)^2) ≤
      8*C*o.p*F * ∑ i, (z i)^2) ∧
    (∀ j ∈ I, (∑ i, (o.restrict J j i)^2) ≤ o.p*F/T n) := by
  constructor
  · intro z
    have h₀ := hp.pos
    have h₁ := o.pp
    refine le_trans (le_of_eq ?_) ((o.remaining_frame hI hF hp (project J z)).trans
      (mul_le_mul_of_nonneg_left (project_norm J z) (by positivity)))
    exact sum_congr rfl fun j _ => congrArg (fun t : ℝ => t^2) (project_symm J (o.c j) z)
  · intro j hj
    refine (project_norm J (o.c j)).trans ?_
    have h := (div_le_iff₀ o.pp).mp (o.remaining_d (hI hj) ha hC hp)
    exact h.trans_eq (by ring)

end OrderData

namespace Proposal
variable {q : Groups n k ι} {x : RowData m k} (r : Proposal q x)

theorem label_recent {j : Fin k} (hj : j ∈ r.recentRows) :
    r.labelOf j ∈ r.labels ∧ j ∈ (r.proposedGroup (r.labelOf j)).rows :=
  r.label_mem (mem_sdiff.mp (mem_filter.mp hj).1).2

/-- Here a and the plateau flag refer to the input being prepared. -/
def order (hph : r.phaseOne = false) (a : ℝ) (ha : 0 < a) (plateau : Bool) :
    OrderData n m k where
  recent := r.recentRows
  c := r.preparedRow
  w := fun j => r.proposedWeight (r.labelOf j)
  p := 2*q.p
  a := a
  M := q.M
  plateau := plateau
  pp := mul_pos (by norm_num) q.pp
  ap := ha
  hm := q.hm
  ht := q.ht
  hl := q.hl
  wp := fun _ hj => (r.proposed hph).weight_pos _ (r.label_recent hj).1

theorem order_row (hph : r.phaseOne = false) (a : ℝ) (ha : 0 < a) (plateau : Bool)
    {j : Fin k} (hj : j ∈ r.recentRows) :
    (r.order hph a ha plateau).d j ≤ r.C * (r.order hph a ha plateau).f j := by
  obtain ⟨hi,hj'⟩ := r.label_recent hj
  rw [OrderData.d, OrderData.f, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (r.order hph a ha plateau).pp.le
  exact frame_row (mul_nonneg r.rows.constants.2.le ((r.proposed hph).weight_pos _ hi).le)
    (r.prepared_frame hph _ hi) hj'

/-- Summing the proposed group frames over the groups in (11). -/
theorem order_prepared (hph : r.phaseOne = false) (hlate : q.lateStart ≤ q.now+1)
    (a : ℝ) (ha : 0 < a) (plateau : Bool) : (r.order hph a ha plateau).Prepared r.C := by
  refine ⟨r.rows.constants.2,fun _ hj => r.order_row hph a ha plateau hj,?_⟩
  intro u hu hu' z
  let o := r.order hph a ha plateau
  let S := r.labels.filter fun i => r.proposedWeight i < u*(2*q.p)
  let rows := fun i => (r.proposedGroup i).rows
  have hs : (o.recent.filter fun j => o.f j < u) ⊆ S.biUnion rows := by
    intro j hj
    obtain ⟨hr,hf⟩ := mem_filter.mp hj
    obtain ⟨hi,hj'⟩ := r.label_recent hr
    exact mem_biUnion.mpr ⟨r.labelOf j,mem_filter.mpr ⟨hi,(div_lt_iff₀ o.pp).mp hf⟩,hj'⟩
  have hd : (↑S : Set (ι ⊕ ℝ)).PairwiseDisjoint rows :=
    fun i hi j hj hn => r.labels_disjoint i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hn
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [sum_biUnion hd]
  refine (sum_le_sum fun i hi => r.prepared_frame hph i (mem_filter.mp hi).1 z).trans ?_
  rw [← sum_mul,← mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (r.eq11 hph hlate hu hu') r.rows.constants.2.le).trans_eq
    (show r.C*(4*u*(2*q.p)) = 4*r.C*(2*q.p)*u by ring)

end Proposal

namespace Proposal
variable {q : Groups n k ι} {x : RowData m k} (r : Proposal q x)

theorem order_cap (hph : r.phaseOne = false) (hlate : q.lateStart ≤ q.now+1)
    (a : ℝ) (ha : 0 < a) (plateau : Bool) {j : Fin k} (hj : j ∈ r.recentRows) :
    (r.order hph a ha plateau).f j ≤ q.M*L n*T n := by
  let Q := r.proposed hph
  let i := r.labelOf j
  have hi : i ∈ Q.I := (r.label_recent hj).1
  have htwo : Q.phaseOne i = false := by
    by_contra! hn
    have h : Q.phaseOne i = true := by simpa using hn
    exact (mem_filter.mp hj).2 (Q.first_old i hi h hlate).1
  have hs : Q.mStar ≤ q.M*L n*T n := by
    unfold Groups.mStar
    split
    · rw [show T n^4 = T n^3*T n by ring,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left q.hcube (zero_le_one.trans q.hm)) q.tp.le
    · exact le_rfl
  change Q.w i / (2*q.p) ≤ _
  rw [← r.proposed_price hph]
  refine (div_le_iff₀ Q.pp).mpr ?_
  rw [mul_comm]
  exact (Q.phase_two_cap i hi htwo).trans
    (mul_le_mul_of_nonneg_left ((Q.level_bounds i hi).2.trans hs) Q.pp.le)

end Proposal
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 2, page 5. Approximation at one scale

At scale F the intended parameters are b = pF/T and δ = c₁/32.
An update adds a signed copy of δcⱼ/b. The order of updates is
irrelevant to the resulting approximation. -/
noncomputable section
namespace Slicing.Paper.Greedy
open Finset
variable {m k : ℕ}

def sign (e : Bool) : ℝ := if e then 1 else -1

def decode (c : Fin k → Fin m → ℝ) (b δ : ℝ) (s : Multiset (Fin k × Bool)) (i : Fin m) :=
  (s.map (fun a => δ / b * sign a.2 * c a.1 i)).sum

variable (c : Fin k → Fin m → ℝ) (I : Finset (Fin k)) (D : Fin m → ℝ) {b δ : ℝ}

theorem decode_zero (b δ : ℝ) (i : Fin m) : decode c b δ 0 i = 0 := by simp [decode]

theorem decode_cons (b δ : ℝ) (s : Multiset (Fin k × Bool)) (j : Fin k) (e : Bool) (i) :
    decode c b δ ((j,e) ::ₘ s) i = δ / b * sign e * c j i + decode c b δ s i := by
  simp [decode]

def error (b δ : ℝ) (s : Multiset (Fin k × Bool)) :=
  ∑ i, (D i - decode c b δ s i)^2

theorem error_nn (b δ : ℝ) (s : Multiset (Fin k × Bool)) :
    0 ≤ error c D b δ s := sum_nonneg fun _ _ => sq_nonneg _

theorem decrease (hb : 0 < b) (hd : 0 < δ)
    (s : Multiset (Fin k × Bool)) (j : Fin k) (e : Bool)
    (hc : (∑ i, c j i ^ 2) ≤ b)
    (h : δ < sign e * ∑ i, c j i * (D i - decode c b δ s i)) :
    error c D b δ ((j,e) ::ₘ s) + δ^2/b ≤ error c D b δ s := by
  have hs : sign e ^ 2 = 1 := by cases e <;> norm_num [sign]
  have h₁ : δ^2/b ≤ δ/b * (sign e * ∑ i, c j i * (D i - decode c b δ s i)) := by
    convert mul_le_mul_of_nonneg_left h.le (show 0 ≤ δ/b by positivity) using 1
    ring
  have h₂ : (δ/b)^2 * (∑ i, c j i ^ 2) ≤ δ^2/b := by
    refine (mul_le_mul_of_nonneg_left hc (sq_nonneg (δ/b))).trans_eq ?_
    field_simp
  have hex : error c D b δ ((j,e) ::ₘ s) =
      error c D b δ s - 2 * (δ/b * (sign e * ∑ i, c j i * (D i - decode c b δ s i))) +
      (δ/b)^2 * (∑ i, c j i ^ 2) := by
    simp only [error,decode_cons,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show D i - (δ/b * sign e * c j i + decode c b δ s i) =
      D i - decode c b δ s i - (δ/b * sign e * c j i) by ring,
      sub_sq _ (δ/b * sign e * c j i),mul_pow,mul_pow,hs]
    ring
  linarith only [hex,h₁,h₂]

private theorem iterate (hb : 0 < b) (hd : 0 < δ) (hc : ∀ j ∈ I, (∑ i, c j i ^ 2) ≤ b)
    (N : ℕ) (s : Multiset (Fin k × Bool)) (hi : ∀ a ∈ s, a.1 ∈ I)
    (hN : error c D b δ s < N * (δ^2/b))
    (hE : error c D b δ s + s.card * (δ^2/b) ≤ ∑ i, D i ^ 2) :
    ∃ t : Multiset (Fin k × Bool), (∀ a ∈ t, a.1 ∈ I) ∧
      error c D b δ t + t.card * (δ^2/b) ≤ ∑ i, D i ^ 2 ∧
      ∀ j ∈ I, |∑ i, c j i * (D i - decode c b δ t i)| ≤ δ := by
  induction N generalizing s with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hN
    exact (hN.not_ge (error_nn _ _ _ _ _)).elim
  | succ N ih =>
    by_cases h : ∀ j ∈ I, |∑ i, c j i * (D i - decode c b δ s i)| ≤ δ
    · exact ⟨s,hi,hE,h⟩
    push Not at h
    obtain ⟨j,hj,hdiff⟩ := h
    obtain ⟨e,he⟩ : ∃ e : Bool, δ < sign e * ∑ i, c j i * (D i - decode c b δ s i) := by
      rcases lt_abs.mp hdiff with h|h
      · exact ⟨true,by simpa [sign]⟩
      · exact ⟨false,by simpa [sign]⟩
    have hstep := decrease c D hb hd s j e (hc j hj) he
    refine ih ((j,e) ::ₘ s) ?_ ?_ ?_
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl|ha
      · exact hj
      · exact hi _ ha
    · rw [Nat.cast_succ] at hN
      linarith only [hstep,hN]
    · rw [Multiset.card_cons,Nat.cast_add,Nat.cast_one]
      linarith only [hstep,hE]

theorem approximate (hb : 0 < b) (hd : 0 < δ) (hc : ∀ j ∈ I, (∑ i, c j i ^ 2) ≤ b) :
    ∃ s : Multiset (Fin k × Bool), (∀ a ∈ s, a.1 ∈ I) ∧
      (s.card:ℝ) ≤ b * (∑ i, D i ^ 2) / δ ^ 2 ∧
      (∑ i, decode c b δ s i ^ 2) ≤ 4 * (∑ i, D i ^ 2) ∧
      ∀ j ∈ I, |∑ i, c j i * (D i - decode c b δ s i)| ≤ δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (error c D b δ 0 / (δ^2/b))
  obtain ⟨s,hi,hE,h⟩ := iterate c I D hb hd hc N 0 (by simp)
    ((div_lt_iff₀ (by positivity)).mp hN) (by simp [error,decode_zero])
  refine ⟨s,hi,?_,?_,h⟩
  · have he := (le_add_of_nonneg_left (error_nn c D b δ s)).trans hE
    rw [← mul_div_assoc,div_le_iff₀ hb,mul_comm _ b] at he
    exact (le_div_iff₀ (by positivity)).mpr he
  · have he : error c D b δ s ≤ ∑ i, D i ^ 2 :=
      (le_add_of_nonneg_right (by positivity)).trans hE
    calc
      _ ≤ 2 * (∑ i, D i ^ 2) + 2 * error c D b δ s := by
        rw [error,mul_sum,mul_sum,← sum_add_distrib]
        apply sum_le_sum
        intro i _
        nlinarith only [sq_nonneg (2 * D i - decode c b δ s i)]
      _ ≤ _ := by linarith only [he]

end Slicing.Paper.Greedy
end
end

@[expose] public section

/-! # Section 2, page 5. Simultaneous selection and nested lists

The scale label is part of a signed index. Recovering each scale separately
from a single multiset makes the union a function of its description. -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {n m k : ℕ}

namespace Greedy

abbrev Signs (k : ℕ) := Multiset (Fin k × Bool)
abbrev Description (k : ℕ) := Multiset (ℕ × Fin k × Bool)

def tagged (S : Finset ℕ) (s : ℕ → Signs k) : Description k :=
  ∑ i ∈ S, (s i).map (Prod.mk i)

def atScale (i : ℕ) : Description k →+ Signs k where
  toFun a := (a.filter (fun x => x.1 = i)).map Prod.snd
  map_zero' := by simp
  map_add' := by simp [Multiset.map_add]

theorem atScale_tagged (S : Finset ℕ) (s : ℕ → Signs k) {i : ℕ} (hi : i ∈ S) :
    atScale i (tagged S s) = s i := by
  rw [tagged, map_sum, sum_eq_single_of_mem i hi]
  · change (((s i).map (Prod.mk i)).filter (fun x => x.1 = i)).map Prod.snd = _
    rw [Multiset.filter_eq_self.mpr ?_,Multiset.map_map]
    · exact Multiset.map_id _
    intro x hx
    obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp hx
    rfl
  · intro j _ hj
    change (((s j).map (Prod.mk j)).filter (fun x => x.1 = i)).map Prod.snd = _
    rw [Multiset.filter_eq_nil.mpr ?_,Multiset.map_zero]
    intro x hx
    obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp hx
    exact hj

theorem tagged_card (S : Finset ℕ) (s : ℕ → Signs k) :
    (tagged S s).card = ∑ i ∈ S, (s i).card := by
  change Multiset.cardHom (tagged S s) = _
  rw [tagged, map_sum]
  exact sum_congr rfl fun _ _ => Multiset.card_map _ _

theorem mem_tagged (S : Finset ℕ) (s : ℕ → Signs k) (x : ℕ × Fin k × Bool) :
    x ∈ tagged S s ↔ x.1 ∈ S ∧ x.2 ∈ s x.1 := by
  induction S using Finset.induction_on with
  | empty => simp [tagged]
  | @insert i S hi ih =>
    rw [tagged, sum_insert hi, Multiset.mem_add, Multiset.mem_map, ← tagged, ih]
    rcases x with ⟨j,y⟩
    simp [or_and_right,eq_comm]
    by_cases hij : i = j <;> simp [hij]

variable (c : Fin k → Fin m → ℝ) (I : Finset (Fin k))

def select (b δ : ℝ) (s : Signs k) :=
  I.filter fun j => 2*δ ≤ |∑ i, c j i * decode c b δ s i|

theorem required {D : Fin m → ℝ} {j : Fin k} {b c₁ g : ℝ} {s : Signs k}
    (hc : 0 < c₁) (hj : j ∈ I)
    (hg : c₁ / 2 ≤ |g|) (hD : 1/4 < |(∑ i, c j i * D i) / g|)
    (he : |∑ i, c j i * (D i - decode c b (c₁/32) s i)| ≤ c₁/32) :
    j ∈ select c I b (c₁/32) s := by
  rw [abs_div, lt_div_iff₀ (show 0 < |g| by linarith only [hc,hg])] at hD
  simp only [mul_sub, sum_sub_distrib] at he
  refine mem_filter.mpr ⟨hj,?_⟩
  linarith only [hc, hg, hD, (abs_sub_abs_le_abs_sub _ _).trans he]

theorem select_card {b δ A N : ℝ} {s : Signs k} (hδ : 0 < δ) (hA : 0 ≤ A)
    (hf : ∀ z : Fin m → ℝ, (∑ j ∈ I, (∑ i, c j i * z i)^2) ≤ A * ∑ i, (z i)^2)
    (hn : (∑ i, decode c b δ s i ^ 2) ≤ 4*N) :
    ((select c I b δ s).card:ℝ) ≤ A*N/δ^2 := by
  let S := select c I b δ s
  have hs : (S.card:ℝ) * (2*δ)^2 ≤ A * (4*N) := by
    calc
      _ = ∑ _j ∈ S, (2*δ)^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, (∑ i, c j i * decode c b δ s i)^2 := by
        refine sum_le_sum fun j hj => ?_
        have h := (mem_filter.mp hj).2
        exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (sq_abs _)
      _ ≤ ∑ j ∈ I, (∑ i, c j i * decode c b δ s i)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := (hf _).trans (mul_le_mul_of_nonneg_left hn hA)
  rw [le_div_iff₀ (by positivity : 0 < δ^2)]
  change (S.card:ℝ)*δ^2 ≤ A*N
  linarith only [hs]

end Greedy

namespace OrderData
open Greedy
variable (o : OrderData n m k)

/-- The ordinary nonfalls E among the nonheavy rows at this and later scales. -/
def candidates (E : Finset (Fin k)) (i : ℕ) :=
  o.remaining (F i) ∩ E

def suffix (i : ℕ) := o.scales.filter fun l => i ≤ l

theorem candidates_anti (E : Finset (Fin k)) : Antitone (o.candidates E) := by
  intro i l h j hj
  obtain ⟨h',hE⟩ := mem_inter.mp hj
  obtain ⟨hb,hF⟩ := mem_filter.mp h'
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨hb,hF.trans (F_anti h)⟩,hE⟩

theorem suffix_anti : Antitone o.suffix := by
  intro i l h j hj
  obtain ⟨ha,hb⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨ha,h.trans hb⟩

def rowCap (i : ℕ) := o.p*F i/T n

theorem rowCap_pos (i : ℕ) : 0 < o.rowCap i :=
  div_pos (mul_pos o.pp (F_pos i)) o.tp

def selected (E : Finset (Fin k)) (c : Fin k → Fin m → ℝ) (c₁ : ℝ)
    (i : ℕ) (s : Signs k) :=
  Greedy.select c (o.candidates E i) (o.rowCap i) (c₁/32) s

def readList (E : Finset (Fin k)) (c : Fin k → Fin m → ℝ) (c₁ : ℝ)
    (i : ℕ) (d : Description k) :=
  (o.suffix i).biUnion fun l => o.selected E c c₁ l (atScale l d)

/-- One description per scale for the same test. Here c is the matrix
after restricting to surviving coordinates, in target units. -/
structure Selection (E : Finset (Fin k)) (c : Fin k → Fin m → ℝ)
    (D : Fin m → ℝ) (C c₁ N : ℝ) where
  s : ℕ → Signs k
  cn : 0 ≤ C
  nn : 0 ≤ N
  support : ∀ i, ∀ a ∈ s i, a.1 ∈ o.candidates E i
  length : ∀ i, ((s i).card:ℝ) ≤ o.rowCap i * N / (c₁/32)^2
  count : ∀ i, ((o.selected E c c₁ i (s i)).card:ℝ) ≤ 8*C*o.p*F i*N/(c₁/32)^2
  required : ∀ i, ∀ j ∈ o.candidates E i, ∀ g : ℝ, c₁/2 ≤ |g| →
    1/4 < |(∑ l, c j l * D l) / g| → j ∈ o.selected E c c₁ i (s i)

variable {E : Finset (Fin k)} {c : Fin k → Fin m → ℝ}
  {D : Fin m → ℝ} {C c₁ N : ℝ}

theorem selection (hc₁ : 0 < c₁) (hC : 0 ≤ C)
    (hN : (∑ l, (D l)^2) ≤ N)
    (h : ∀ i, (∀ z : Fin m → ℝ, (∑ j ∈ o.candidates E i, (∑ l, c j l * z l)^2) ≤
        8*C*o.p*F i * ∑ l, (z l)^2) ∧
      (∀ j ∈ o.candidates E i, (∑ l, (c j l)^2) ≤ o.rowCap i)) :
    Nonempty (o.Selection E c D C c₁ N) := by
  have hδ : 0 < c₁ / 32 := by positivity
  have ha (i : ℕ) := Greedy.approximate c (o.candidates E i) D (o.rowCap_pos i) hδ (h i).2
  choose s hmem hlen hnorm herr using ha
  refine ⟨⟨s, hC, (sum_nonneg (fun _ _ => sq_nonneg _)).trans hN, hmem, ?_, ?_, ?_⟩⟩
  · intro i
    exact (hlen i).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN (o.rowCap_pos i).le) (sq_nonneg _))
  · intro i
    have hp := o.pp
    have hF := F_pos i
    exact Greedy.select_card c _ hδ (by positivity) (h i).1
      ((hnorm i).trans (mul_le_mul_of_nonneg_left hN (by norm_num)))
  · intro i j hj g hg hd
    exact Greedy.required c _ hc₁ hj hg hd (herr i j hj)

namespace Selection
variable {o} (r : o.Selection E c D C c₁ N)

def description (i : ℕ) := tagged (o.suffix i) r.s

def rows (i : ℕ) := (o.suffix i).biUnion fun l => o.selected E c c₁ l (r.s l)

theorem read (i : ℕ) :
    o.readList E c c₁ i (r.description i) = r.rows i := by
  exact biUnion_congr rfl fun l hl => by rw [description, atScale_tagged _ _ hl]

theorem nested : Antitone r.rows :=
  fun _ _ h => biUnion_subset_biUnion_of_subset_left _ (o.suffix_anti h)

theorem rows_subset (i : ℕ) : r.rows i ⊆ o.candidates E i := by
  intro j hj
  obtain ⟨l, hl, hj⟩ := mem_biUnion.mp hj
  exact o.candidates_anti E (mem_filter.mp hl).2 (mem_filter.mp hj).1

theorem tags (i : ℕ) (a : ℕ × Fin k × Bool) (ha : a ∈ r.description i) :
    a.1 ∈ o.suffix i ∧ a.2.1 ∈ o.candidates E a.1 := by
  obtain ⟨hi,hj⟩ := (mem_tagged _ _ _).mp ha
  exact ⟨hi,r.support _ _ hj⟩

theorem covers {i : ℕ} (hi : i ∈ o.scales) {j : Fin k} (hj : j ∈ o.candidates E i)
    {g : ℝ} (hg : c₁/2 ≤ |g|) (hd : 1/4 < |(∑ l, c j l * D l) / g|) :
    j ∈ r.rows i := by
  exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩,r.required _ _ hj _ hg hd⟩

/-- Every required nonheavy row is selected at its dyadic scale. -/
theorem covers_scale {j : Fin k} (hj : j ∈ o.Bplus) (hh : j ∉ o.heavy) (he : j ∈ E)
    {g : ℝ} (hg : c₁/2 ≤ |g|) (hd : 1/4 < |(∑ l, c j l * D l) / g|) :
    ∃ i ∈ o.scales, F i / 2 < o.Fhat j ∧ o.Fhat j ≤ F i ∧ j ∈ r.rows i := by
  obtain ⟨i,⟨hi,hf,hF⟩,_⟩ := o.unique_scale hj hh
  exact ⟨i,hi,hf,hF,r.covers hi
    (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hj,hh⟩,hF⟩,he⟩) hg hd⟩

/-- The signed multiset, with scale tags, has length at most 2pFN/(Tδ²). -/
theorem description_card (i : ℕ) :
    ((r.description i).card:ℝ) ≤ 2*o.p*F i*N/T n/(c₁/32)^2 := by
  rw [description, tagged_card, Nat.cast_sum]
  have hp := o.pp
  have ht := o.tp
  have hn := r.nn
  calc
    _ ≤ ∑ l ∈ o.suffix i, o.rowCap l*N/(c₁/32)^2 :=
      sum_le_sum fun l _ => r.length l
    _ = (∑ l ∈ o.suffix i, F l) * (o.p*N/T n/(c₁/32)^2) := by
      rw [sum_mul]
      exact sum_congr rfl fun l _ => by unfold rowCap; ring
    _ ≤ 2*F i * (o.p*N/T n/(c₁/32)^2) :=
      mul_le_mul_of_nonneg_right (F_suffix o.scales i) (by positivity)
    _ = _ := by ring

/-- The corresponding union has at most 16CpFN/δ² rows. -/
theorem rows_card (i : ℕ) :
    ((r.rows i).card:ℝ) ≤ 16*C*o.p*F i*N/(c₁/32)^2 := by
  have h : (r.rows i).card ≤ ∑ l ∈ o.suffix i, (o.selected E c c₁ l (r.s l)).card :=
    card_biUnion_le
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_sum] at h'
  have hp := o.pp
  have hc := r.cn
  have hn := r.nn
  calc
    _ ≤ ∑ l ∈ o.suffix i, 8*C*o.p*F l*N/(c₁/32)^2 :=
      h'.trans (sum_le_sum fun l _ => r.count l)
    _ = (∑ l ∈ o.suffix i, F l) * (8*C*o.p*N/(c₁/32)^2) := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ 2*F i * (8*C*o.p*N/(c₁/32)^2) :=
      mul_le_mul_of_nonneg_right (F_suffix o.scales i) (by positivity)
    _ = _ := by ring

end Selection

theorem simultaneous (E : Finset (Fin k)) (J : Finset (Fin m))
    (ha : o.a ≤ 1/T n) (hC : C*T n ≤ L n) (hp : o.Prepared C)
    (hc₁ : 0 < c₁) (hN : (∑ l, (D l)^2) ≤ N) :
    Nonempty (o.Selection E (o.restrict J) D C c₁ N) := by
  refine o.selection hc₁ hp.pos.le hN ?_
  intro i
  exact o.remaining_restrict inter_subset_left (F_pos i).le (F_le_one i) ha hC hp J

end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # §2. One nested family for each test, using the original ratios -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix OrderData
open scoped Classical
variable {n m k : ℕ} {ι : Type*} {o : OrderData n m k}
  {s : MaxInput n m k ι} {C μ : ℝ} {d : LogData m k}

/-- The matrix of proposed recent rows was fixed before the preceding
signing. On the surviving recent successes it agrees with c because
the numerator and target are divided by the same surviving norm. -/
def OrderData.Agrees (o : OrderData n m k) (J : Finset (Fin m)) (s : MaxInput n m k ι) :=
  ∀ j ∈ o.recent, j ∈ s.q.ordinary → o.restrict J j = s.rows.c j

theorem simultaneous_lists (hp : o.Prepared C) (ha : o.a ≤ 1/T n)
    (hC : C*T n ≤ L n) (J : Finset (Fin m)) (hJ : o.Agrees J s)
    (hr : s.q.Rows s.rows s.c₁ C μ) (w : Move s.data) (t : d.Test) :
    ∃ r : o.Selection (s.nonfalls w) (o.restrict J) t.D C s.c₁ t.N,
      Antitone r.rows ∧
      (∀ i, o.readList (s.nonfalls w) (o.restrict J) s.c₁ i (r.description i) = r.rows i) ∧
      (∀ i ∈ o.scales, ∀ j ∈ o.candidates (s.nonfalls w) i,
        1/4 < |(s.d.v j ⬝ᵥ t.D) / w.g j| → j ∈ r.rows i) := by
  obtain ⟨r⟩ := o.simultaneous (s.nonfalls w) J ha hC hp hr.constants.1 t.norm_le
  refine ⟨r,r.nested,r.read,?_⟩
  intro i hi j hj hlarge
  have hn := (mem_inter.mp hj).2
  have ho := (mem_filter.mp hn).1
  have hb := (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hj).1).1).1
  have hj' : j ∈ o.recent := (mem_filter.mp hb).1
  apply r.covers hi hj (MaxInput.nonfall_gap w hr hn)
  rw [hJ j hj' ho,MaxInput.test_ratio w hr ho]
  exact hlarge

/-- The proof needs the proposed matrix only for recent rows that
survived the preceding signing. Failed proposals remain in the lists. -/
theorem SignedFace.Step.agrees {f : Family} {x y : SignedFace f}
    (u : x.Step y) {q : Groups f.n f.k ι} {t : Fin f.k → ℝ}
    (r : Proposal q (x.rows t)) (hph : r.phaseOne = false)
    {a : ℝ} (ha : 0 < a) (b : Bool)
    {κ : Type*} {s : MaxInput f.n f.n f.k κ}
    (hv : s.rows.v = (y.rows s.target).v)
    (hf : univ \ y.fixed ⊆ r.F₁)
    (hs : ∀ j ∈ r.recentRows, j ∈ s.q.ordinary → s.target j = u.rescale r.target j) :
    (r.order hph a ha b).Agrees (univ \ y.fixed) s := by
  intro j hj ho
  funext i
  have he : s.rows.c j i = (y.rows (u.rescale r.target)).c j i := by
    rw [RowData.c,hv]
    change _ / s.target j = _
    rw [hs j hj ho]
    rfl
  rw [he]
  by_cases hi : i ∈ y.fixed
  · rw [OrderData.restrict,ite_eq_right (fun h => (mem_sdiff.mp h).2 hi), RowData.c,
      y.fixed_zero _ j i hi,zero_div]
  · have hm := mem_sdiff.mpr ⟨mem_univ i,hi⟩
    rw [OrderData.restrict,ite_eq_left hm,u.columns _ j i hi]
    change (if i ∈ r.F₁ then _ else _) = _
    rw [ite_eq_left (hf hm)]
    rfl

end Slicing.Paper
end
end

@[expose] public section

/-! # §4, page 8. Reflection at the first truncation outside K₀

On the event of first exit at j the reflection of the tail fixes all
truncations up to j. Convexity rules out both endpoints lying in K₀.
The first-exit events ending outside K₀ are disjoint as j varies. -/
noncomputable section
namespace Slicing.Paper.Lift
open MeasureTheory ProbabilityTheory
open scoped Classical
variable {d m : ℕ}

abbrev law (d m : ℕ) : Measure (Blocks d m) :=
  Measure.pi (fun _ : Fin d => stdGaussian (X m))

def reflectTail (j : ℕ) (x : Blocks d m) (i : Fin d) :=
  if i.val < j then x i else -x i

theorem reflectTail_preserving (j : ℕ) :
    MeasurePreserving (reflectTail j) (law d m) (law d m) := by
  let f : Fin d → X m → X m := fun i x => if i.val < j then x else -x
  refine measurePreserving_pi _ _ (f := f) ?_
  intro i
  by_cases h : i.val < j
  · have he : f i = id := by funext x; simp [f,h]
    rw [he]
    exact MeasurePreserving.id _
  · let e : X m ≃ₗᵢ[ℝ] X m := LinearIsometryEquiv.neg ℝ
    have he : f i = ⇑e := by funext x; simp [f,h]; rfl
    rw [he]
    exact ⟨e.continuous.measurable,stdGaussian_map e⟩

theorem trunc_reflectTail {j l : ℕ} (h : l ≤ j) (x : Blocks d m) :
    trunc l (reflectTail j x) = trunc l x := by
  funext i
  by_cases hi : i.val < l
  · simp [trunc,reflectTail,hi,hi.trans_le h]
  · simp [trunc,hi]

theorem midpoint_reflectTail (j : ℕ) (x : Blocks d m) :
    midpoint ℝ x (reflectTail j x) = trunc j x := by
  funext i
  rw [midpoint_eq_smul_add,Pi.smul_apply,Pi.add_apply]
  by_cases hi : i.val < j
  · simp [trunc,reflectTail,hi,← two_smul ℝ]
  · simp [trunc,reflectTail,hi]

def firstExit (A : Set (Blocks d m)) (j : ℕ) : Set (Blocks d m) :=
  {x | trunc j x ∉ A ∧ ∀ l < j, trunc l x ∈ A}

variable {A : Set (Blocks d m)}

theorem firstExit_measurable (hc : IsClosed A) (j : ℕ) : MeasurableSet (firstExit A j) := by
  have he : firstExit A j = (trunc j ⁻¹' A)ᶜ ∩ ⋂ l : ℕ, ⋂ _ : l < j, trunc l ⁻¹' A := by
    ext x
    simp [firstExit]
  rw [he]
  exact (hc.measurableSet.preimage (trunc_continuous j).measurable).compl.inter
    (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      hc.measurableSet.preimage (trunc_continuous l).measurable)

theorem firstExit_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (firstExit A i) (firstExit A j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne h with h|h
  · exact hi.1 (hj.2 i h)
  · exact hj.1 (hi.2 j h)

theorem firstExit_reflectTail (hv : Convex ℝ A) (j : ℕ) :
    firstExit A j ⊆ (firstExit A j ∩ Aᶜ) ∪ reflectTail j ⁻¹' (firstExit A j ∩ Aᶜ) := by
  intro x hx
  by_cases h : x ∈ A
  · right
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [trunc_reflectTail le_rfl]
      exact hx.1
    · intro i hi
      rw [trunc_reflectTail hi.le]
      exact hx.2 i hi
    · intro h'
      exact hx.1 (midpoint_reflectTail j x ▸ hv.midpoint_mem h h')
  · exact Or.inl ⟨hx,h⟩

theorem firstExit_bound (hc : IsClosed A) (hv : Convex ℝ A) (j : ℕ) :
    (law d m).real (firstExit A j) ≤ 2 * (law d m).real (firstExit A j ∩ Aᶜ) := by
  have hm := (firstExit_measurable hc j).inter hc.measurableSet.compl
  have hp := (reflectTail_preserving j).measure_preimage (hm.nullMeasurableSet (μ := law d m))
  refine (measureReal_mono (firstExit_reflectTail hv j)).trans
    ((measureReal_union_le _ _).trans_eq ?_)
  simp only [measureReal_def,hp,two_mul]

/-- The reflection inequality for all prefix truncations, including zero. -/
theorem reflection (hc : IsClosed A) (hv : Convex ℝ A) :
    (law d m).real {x | ∃ j ≤ d, trunc j x ∉ A} ≤ 2 * (law d m).real Aᶜ := by
  let s := Finset.range (d+1)
  let B := fun j => firstExit A j ∩ Aᶜ
  have cover : {x | ∃ j ≤ d, trunc j x ∉ A} ⊆ ⋃ j ∈ s, firstExit A j := by
    intro x hx
    change ∃ j ≤ d, trunc j x ∉ A at hx
    obtain ⟨hd,hk⟩ := Nat.find_spec hx
    refine Set.mem_iUnion.mpr ⟨Nat.find hx,Set.mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd),hk,?_⟩⟩
    intro l hl
    by_contra h
    exact Nat.find_min hx hl ⟨hl.le.trans hd,h⟩
  have hd : (↑s : Set ℕ).PairwiseDisjoint B :=
    fun _ _ _ _ hn => (firstExit_disjoint hn).mono Set.inter_subset_left Set.inter_subset_left
  have hm : ∀ j ∈ s, MeasurableSet (B j) :=
    fun j _ => (firstExit_measurable hc j).inter hc.measurableSet.compl
  calc
    _ ≤ ∑ j ∈ s, (law d m).real (firstExit A j) :=
      (measureReal_mono cover (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le s _)
    _ ≤ ∑ j ∈ s, 2 * (law d m).real (B j) :=
      Finset.sum_le_sum fun j _ => firstExit_bound hc hv j
    _ = 2 * (law d m).real (⋃ j ∈ s, B j) := by
      rw [← Finset.mul_sum,measureReal_biUnion_finset hd hm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (measureReal_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)) (by norm_num)

end Slicing.Paper.Lift
end
end

@[expose] public section

/-! # §4, p. 8. Conditioning on all blocks but one -/
noncomputable section
namespace Slicing.Paper.Lift
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
variable {d m k : ℕ}

theorem condition_one (i : Fin d) {A : Set (Blocks d m)} (hA : MeasurableSet A)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x : Blocks d m, (stdGaussian (X m)).real {y | Function.update x i y ∈ A} ≤ b) :
    (law d m).real A ≤ b := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    let μ := stdGaussian (X m)
    let ν := Measure.pi fun _ : Fin d => μ
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ => X m) i).symm
    have he : MeasurePreserving e (μ.prod ν) (law (d+1) m) :=
      MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove (fun _ => μ) i)
    rw [← he.measureReal_preimage hA.nullMeasurableSet,Measure.real,
      Measure.prod_apply_symm (hA.preimage he.measurable)]
    apply le_trans (b := (ENNReal.ofReal b).toReal) _ (ENNReal.toReal_ofReal hb).le
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal b) ?_) (by simp)
    intro x
    have h₁ := ENNReal.ofReal_le_ofReal (h (e (0,x)))
    rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h₁
    have heq (y : X m) : Function.update (e (0,x)) i y = e (y,x) := by
      exact Fin.update_insertNth (α := fun _ => X m) i 0 y x
    simp_rw [heq] at h₁
    exact h₁

def blockSection (A : Set (Blocks d m)) (i : Fin d) (x : Blocks d m) :=
  {y | Function.update x i y ∈ A}

theorem blockSection_closed {A : Set (Blocks d m)} (hA : IsClosed A) (i : Fin d)
    (x : Blocks d m) : IsClosed (blockSection A i x) :=
  hA.preimage ((continuous_update i).comp (continuous_const.prodMk continuous_id))

theorem blockSection_convex {A : Set (Blocks d m)} (hA : Convex ℝ A) (i : Fin d)
    (x : Blocks d m) : Convex ℝ (blockSection A i x) := by
  intro y hy z hz a b ha hb h
  change Function.update x i (a • y + b • z) ∈ A
  have he : Function.update x i (a • y + b • z) =
      a • Function.update x i y + b • Function.update x i z := by
    funext l
    by_cases hi : l = i
    · simp [hi]
    · simp [hi,← add_smul,h]
  rw [he]
  exact hA (show Function.update x i y ∈ A from hy) hz ha hb h

end Slicing.Paper.Lift
end
end

@[expose] public section

/-! # §4, page 8. Simultaneous radii for (17) and (18)

We sum the two counts at each positive length r. The ordinary subsets
and the multisets of that length together contribute at most twice
the binomial coefficient (3N choose r), since shortest length never
exceeds N. Summing this binomial series allows a uniform exponent
106 T r and an additive term 5 N / L^100 in every nonempty list.
-/
noncomputable section
namespace Slicing.Paper.Lift
open Finset Real
open scoped Classical
variable {N : ℕ} {L T : ℝ}

abbrev Decoder (N : ℕ) := Multiset (Fin (2*N)) → Finset (Fin N)

def lists (N : ℕ) := univ.filter fun I : Finset (Fin N) => I.Nonempty

structure Radii (L T : ℝ) (decode : Decoder N) where
  t : Finset (Fin N) → ℝ
  R : Finset (Fin N) → ℝ
  t_empty : t ∅ = 0
  R_empty : R ∅ = 0
  t_ge : ∀ I, (I.card:ℝ) ≤ t I
  one_le : ∀ I, I.Nonempty → 1 ≤ R I
  sq : ∀ I, R I^2 = 10*t I
  tail : (∑ I ∈ lists N, 2*Real.exp (-t I)) ≤ 8/T^6
  ordinary : ∀ I, R I^2 ≤ 1100*T*((I.card:ℝ) + N/L^100)
  short : ∀ I (s : Multiset (Fin (2*N))), 1 ≤ s.card → decode s = I →
    R I^2 ≤ 1100*((I.card:ℝ) + T*↑(min I.card s.card) + N/L^100)

variable (decode : Decoder N) {I : Finset (Fin N)} {r : ℕ}

def hasLength (I : Finset (Fin N)) (r : ℕ) :=
  I.card = r ∨ (0 < r ∧ ∃ s : Multiset (Fin (2*N)), s.card = r ∧ decode s = I)

theorem length_exists (I : Finset (Fin N)) : ∃ r, hasLength decode I r :=
  ⟨_,Or.inl rfl⟩

def shortest (I : Finset (Fin N)) := Nat.find (length_exists decode I)

theorem shortest_le (I : Finset (Fin N)) : shortest decode I ≤ I.card :=
  Nat.find_min' (length_exists decode I) (Or.inl rfl)

theorem shortest_le_code {s : Multiset (Fin (2*N))} (hs : 1 ≤ s.card) (hd : decode s = I) :
    shortest decode I ≤ min I.card s.card :=
  le_min (shortest_le decode I)
    (Nat.find_min' (length_exists decode I) (Or.inr ⟨hs,s,rfl,hd⟩))

theorem shortest_pos (hI : I.Nonempty) : 0 < shortest decode I := by
  rcases Nat.find_spec (length_exists decode I) with h|h
  · exact (card_pos.mpr hI).trans_eq h
  · exact h.1

private theorem shortest_bound (I : Finset (Fin N)) : shortest decode I ≤ N :=
  (shortest_le decode I).trans (by simpa using card_le_univ I)

private theorem length_count (r : ℕ) :
    ((lists N).filter fun I => shortest decode I = r).card ≤ 2 * (3*N).choose r := by
  by_cases hr : r ≤ N
  · let S := univ.image fun s : Sym (Fin (2*N)) r => decode s.val
    have hs : S.card ≤ (3*N).choose r := by
      have hh : S.card ≤ Fintype.card (Sym (Fin (2*N)) r) :=
        card_image_le.trans_eq card_univ
      rw [Sym.card_sym_eq_choose,Fintype.card_fin] at hh
      exact hh.trans (Nat.choose_le_choose _ (by omega))
    have hu : ((lists N).filter fun I => shortest decode I = r) ⊆
        powersetCard r (univ : Finset (Fin N)) ∪ S := by
      intro I hI
      obtain ⟨_,he⟩ := mem_filter.mp hI
      have hh : hasLength decode I r := he ▸ Nat.find_spec (length_exists decode I)
      rcases hh with hi|⟨_,s,hc,hd⟩
      · exact mem_union_left _ (mem_powersetCard.mpr ⟨subset_univ _,hi⟩)
      exact mem_union_right _ (mem_image.mpr ⟨⟨s,hc⟩,mem_univ _,hd⟩)
    apply (card_le_card hu).trans
    apply (card_union_le _ _).trans
    rw [card_powersetCard,card_univ,Fintype.card_fin,two_mul]
    exact Nat.add_le_add (Nat.choose_le_choose _ (by omega)) hs
  have he : ((lists N).filter fun I => shortest decode I = r) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro I hI
    exact hr ((mem_filter.mp hI).2.symm.trans_le (shortest_bound decode I))
  simp [he]

private theorem binomial_tail (m : ℕ) (y : ℝ) :
    (∑ r ∈ (range (m+1)).erase 0, y^r * (m.choose r:ℝ)) = (1+y)^m - 1 := by
  have hh := sum_erase_add (range (m+1)) (fun r => y^r * (m.choose r:ℝ))
    (mem_range.mpr (Nat.succ_pos m))
  rw [add_comm (1:ℝ) y,add_pow]
  simp only [one_pow,mul_one]
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] at hh
  exact eq_sub_of_add_eq hh

theorem shortest_sum {y : ℝ} (hy : 0 ≤ y) :
    (∑ I ∈ lists N, y^(shortest decode I)) ≤ 2*((1+y)^(3*N) - 1) := by
  have hmap : ∀ I ∈ lists N, shortest decode I ∈ (range (3*N+1)).erase 0 := by
    intro I hI
    have hb := shortest_bound decode I
    exact mem_erase.mpr ⟨(shortest_pos decode (mem_filter.mp hI).2).ne',
      mem_range.mpr (by omega)⟩
  rw [← sum_fiberwise_of_maps_to hmap,← binomial_tail,Finset.mul_sum]
  apply sum_le_sum
  intro r _
  calc
    _ = ∑ _I ∈ (lists N).filter (fun I => shortest decode I = r), y^r :=
      sum_congr rfl fun I hI => by rw [(mem_filter.mp hI).2]
    _ = (((lists N).filter fun I => shortest decode I = r).card:ℝ) * y^r := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ (2 * ((3*N).choose r:ℝ)) * y^r := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hy _)
      exact_mod_cast length_count decode r
    _ = _ := by ring

private theorem scale_bound (hl : 0 < L) (ht : 100 ≤ T) (hlog : Real.log L = T) :
    Real.exp (-(106*T)) * T^6 ≤ 1/L^100 := by
  have hT : 0 < T := by linarith
  have h₁ : T ≤ Real.exp T := by linarith only [Real.add_one_le_exp T]
  have he : L = Real.exp T := by rw [← hlog,Real.exp_log hl]
  calc
    _ ≤ Real.exp (-(106*T)) * (Real.exp T)^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le h₁ _) (Real.exp_pos _).le
    _ = _ := by
      rw [he,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,one_div,← Real.exp_neg]
      congr 1
      push_cast
      ring

private theorem power_tail (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (1+y)^m - 1 ≤ m*y*Real.exp (m*y) := by
  have hh := Real.add_one_le_exp (-((m:ℝ)*y))
  have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos ((m:ℝ)*y)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hm
  have h₁ : 1+y ≤ Real.exp y := by simpa [add_comm] using Real.add_one_le_exp y
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+y) h₁ m
  rw [← Real.exp_nat_mul] at h₂
  linarith only [hm,h₂]

private theorem binomial_bound (hl : 0 < L) (ht : 100 ≤ T) (hlog : Real.log L = T)
    (N : ℕ) :
    4*Real.exp (-(5*((N:ℝ)/L^100))) * ((1+Real.exp (-(106*T)))^(3*N)-1) ≤ 8/T^6 := by
  let y := Real.exp (-(106*T))
  let s := (N:ℝ) / L^100
  let z := ((3*N:ℕ):ℝ)*y
  have hT : 1 ≤ T := by linarith
  have hs : 0 ≤ s := by unfold s; positivity
  have hy : 0 < y := Real.exp_pos _
  have hz : 0 ≤ z := by unfold z; positivity
  have hz₁ : z*T^6 ≤ 3*s := by
    unfold z s
    push_cast
    rw [mul_assoc,mul_assoc]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (scale_bound hl ht hlog) (Nat.cast_nonneg N)) (by norm_num :
        (0:ℝ) ≤ 3)).trans_eq ?_
    ring
  have hz₂ : z ≤ 3*s := (le_mul_of_one_le_right hz (one_le_pow₀ hT)).trans hz₁
  refine (mul_le_mul_of_nonneg_left (power_tail (3*N) hy.le)
    (by positivity : 0 ≤ 4*Real.exp (-(5*s)))).trans ?_
  change 4*Real.exp (-(5*s)) * (z*Real.exp z) ≤ 8/T^6
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 4*(z*T^6)*Real.exp (-(5*s)+z) := by rw [Real.exp_add]; ring
    _ ≤ 4*(3*s)*Real.exp (-(2*s)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz₁ (by norm_num))
        (Real.exp_le_exp.mpr (by linarith only [hz₂])) (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      linarith only [hs,Real.add_one_le_exp (2*s)]

def threshold (L T : ℝ) (I : Finset (Fin N)) :=
  if I.Nonempty then (I.card:ℝ) + 106*T*shortest decode I + 5*((N:ℝ)/L^100) else 0

theorem threshold_ge (hl : 0 < L) (ht : 100 ≤ T) (I : Finset (Fin N)) :
    (I.card:ℝ) ≤ threshold decode L T I := by
  have ht' : 0 < T := by linarith
  by_cases h : I.Nonempty
  · rw [threshold,ite_eq_left h]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [not_nonempty_iff_eq_empty.mp h]
  simp [threshold]

theorem threshold_tail (hl : 0 < L) (ht : 100 ≤ T) (hlog : Real.log L = T) :
    (∑ I ∈ lists N, 2*Real.exp (-(threshold decode L T I))) ≤ 8/T^6 := by
  let b := Real.exp (-(5*((N:ℝ)/L^100)))
  let y := Real.exp (-(106*T))
  have hb : 0 < b := Real.exp_pos _
  have hy : 0 < y := Real.exp_pos _
  calc
    _ ≤ ∑ I ∈ lists N, 2*b*y^(shortest decode I) := by
      apply sum_le_sum
      intro I hI
      unfold b y
      rw [threshold,ite_eq_left (mem_filter.mp hI).2,mul_assoc (2:ℝ),← Real.exp_nat_mul,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) I.card])
    _ = 2*b*(∑ I ∈ lists N, y^(shortest decode I)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2*b*(2*((1+y)^(3*N)-1)) :=
      mul_le_mul_of_nonneg_left (shortest_sum decode hy.le) (by positivity)
    _ = 4*b*((1+y)^(3*N)-1) := by ring
    _ ≤ _ := binomial_bound hl ht hlog N

theorem ordinary_bound (hl : 0 < L) (ht : 100 ≤ T) (I : Finset (Fin N)) :
    10 * threshold decode L T I ≤ 1100*T*((I.card:ℝ) + N/L^100) := by
  have ht' : 1 ≤ T := by linarith
  have hp := zero_lt_one.trans_le ht'
  have hn : 0 ≤ (N:ℝ)/L^100 := by positivity
  have hI : 0 ≤ (I.card:ℝ) := Nat.cast_nonneg _
  rw [threshold]
  split
  · have hs := Nat.cast_le (α:=ℝ) |>.mpr (shortest_le decode I)
    linarith only [hn,hI,mul_le_mul_of_nonneg_left hs hp.le,
      mul_le_mul_of_nonneg_right ht' hn,mul_le_mul_of_nonneg_right ht' hI]
  rw [mul_zero]
  positivity

theorem short_bound (hl : 0 < L) (ht : 100 ≤ T) (I : Finset (Fin N))
    (s : Multiset (Fin (2*N))) (hs : 1 ≤ s.card) (hd : decode s = I) :
    10 * threshold decode L T I ≤ 1100*((I.card:ℝ) + T*↑(min I.card s.card) + N/L^100) := by
  have ht' : 0 < T := by linarith
  have hn : 0 ≤ (N:ℝ)/L^100 := by positivity
  have hI : 0 ≤ (I.card:ℝ) := Nat.cast_nonneg _
  rw [threshold]
  split
  · have hs' := Nat.cast_le (α:=ℝ) |>.mpr (shortest_le_code decode hs hd)
    linarith only [hn,hI,mul_le_mul_of_nonneg_left hs' ht'.le,
      mul_nonneg ht'.le (Nat.cast_nonneg (α:=ℝ) (min I.card s.card))]
  rw [mul_zero]
  positivity

/-- Both radius requirements hold simultaneously for every decoded
list, with no restriction on alphabet repetition or decoder fibers. -/
def radii (hl : 0 < L) (ht : 100 ≤ T) (hlog : Real.log L = T) : Radii L T decode := by
  have hnn (I : Finset (Fin N)) : 0 ≤ 10*threshold decode L T I :=
    mul_nonneg (by norm_num) ((Nat.cast_nonneg _).trans (threshold_ge decode hl ht I))
  refine {
    t := threshold decode L T
    R := fun I => Real.sqrt (10*threshold decode L T I)
    t_empty := by simp [threshold]
    R_empty := by simp [threshold]
    t_ge := threshold_ge decode hl ht
    one_le := ?_
    sq := fun I => Real.sq_sqrt (hnn I)
    tail := threshold_tail decode hl ht hlog
    ordinary := ?_
    short := ?_
  }
  · intro I hI
    have h : (1:ℝ) ≤ I.card := by exact_mod_cast card_pos.mpr hI
    apply Real.le_sqrt_of_sq_le
    linarith only [h,threshold_ge decode hl ht I]
  · intro I
    rw [Real.sq_sqrt (hnn I)]
    exact ordinary_bound decode hl ht I
  intro I s hs hd
  rw [Real.sq_sqrt (hnn I)]
  exact short_bound decode hl ht I s hs hd

end Slicing.Paper.Lift
end
end

@[expose] public section

/-! # §4. Loss of Gaussian measure in the recursive construction of Kᵢ -/
noncomputable section
namespace Slicing.Paper.Lift
open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical
variable {d m k j : ℕ} (v : Fin d → Fin k → X m)
    (R : Fin d → Finset (Fin k) → ℝ) {A : Set (Blocks d m)}
    {i : Fin d} {I : Finset (Fin k)} {t : ℝ}

theorem trunc_update (h : i.val < j) (x : Blocks d m) (y : X m) :
    trunc j (Function.update x i y) = Function.update (trunc j x) i y := by
  funext a
  by_cases he : a = i <;> simp [trunc,he,h]

private theorem matching (V : Submodule ℝ (X m)) {z x y : X m}
    (hz : z ∈ V) (he : V.starProjection x = V.starProjection y) :
    ⟪z,x⟫ = ⟪z,y⟫ := by
  have hx := V.starProjection_inner_eq_zero x z hz
  have hy := V.starProjection_inner_eq_zero y z hz
  rw [inner_sub_left,he,sub_eq_zero] at hx
  rw [inner_sub_left,sub_eq_zero] at hy
  rw [real_inner_comm,real_inner_comm y z,hx,hy]

theorem replace_loss (hA : Body A) (hij : i.val < j) (ht : (I.card:ℝ) ≤ t)
    (hr : Real.sqrt (10*t) ≤ R i I) :
    (law d m).real (trunc j ⁻¹' (A \ replace v R A i I)) ≤ 2*Real.exp (-t) := by
  let V := Submodule.span ℝ (↑(I.image (v i)) : Set (X m))
  have hv : (Module.finrank ℝ V:ℝ) ≤ t := by
    refine le_trans (Nat.cast_le.mpr ?_) ht
    have hh := finrank_span_le_card (R := ℝ) (↑(I.image (v i)) : Set (X m))
    rw [Finset.toFinset_coe] at hh
    exact hh.trans card_image_le
  have hm := hA.closed.measurableSet.diff (replace_closed v R hA.closed i I).measurableSet
  apply condition_one i (hm.preimage (trunc_continuous _).measurable) (by positivity)
  intro x
  refine le_trans (measureReal_mono ?_) (fiber V (blockSection_closed hA.closed i (trunc j x))
    (blockSection_convex hA.convex i (trunc j x)) hv hr)
  intro y hy
  change trunc j (Function.update x i y) ∈ A \ replace v R A i I at hy
  rw [trunc_update hij] at hy
  refine ⟨hy.1,?_⟩
  rintro ⟨z,hz,hp,hn⟩
  refine hy.2 ⟨z,hn,?_,?_⟩
  · intro l hl
    rw [Function.update_self]
    exact matching V (Submodule.subset_span (mem_image_of_mem (v i) hl)) hp
  · rw [Function.update_idem]
    exact hz

variable {L T : ℝ} {decode : Fin d → Decoder k}
  (r : ∀ a, Radii L T (decode a))

def radius (i : Fin d) := (r i).R

theorem loss_step (hA : Body A) (hi : i.val < j) :
    (law d m).real (trunc j ⁻¹' (A \ step v (radius r) A i)) ≤ 8/T^6 := by
  let F (I : Finset (Fin k)) := trunc j ⁻¹' (A \ replace v (radius r) A i I)
  have cover : trunc j ⁻¹' (A \ step v (radius r) A i) ⊆ ⋃ I ∈ lists k, F I := by
    intro x hx
    by_contra hn
    refine hx.2 ⟨hx.1,Set.mem_iInter₂.mpr ?_⟩
    intro I hI
    by_contra hh
    exact hn (Set.mem_iUnion₂.mpr
      ⟨I,mem_filter.mpr ⟨mem_univ _,hI⟩,hx.1,hh⟩)
  refine (measureReal_mono cover (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum ?_).trans (r i).tail))
  intro I hI
  refine replace_loss v _ hA hi ((r i).t_ge I) ?_
  rw [← (r i).sq, Real.sqrt_sq ((zero_le_one.trans ((r i).one_le _ (mem_filter.mp hI).2)))]
  exact le_rfl

theorem radius_ge (i : Fin d) (I : Finset (Fin k)) (h : I.Nonempty) : 1 ≤ radius r i I :=
  (r i).one_le I h

theorem loss_prefix (hA : Body A) {a : ℕ} (ha : a ≤ d) (hj : a ≤ j) :
    (law d m).real (trunc j ⁻¹' (A \ K v (radius r) A a)) ≤ (a:ℝ)*(8/T^6) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have had : a < d := ha
    have haj : a < j := hj
    let B := K v (radius r) A a
    have hB : Body B := K_body v _ _ hA (radius_ge r) a
    have hcov : trunc j ⁻¹' (A \ K v (radius r) A (a+1)) ⊆ (trunc j ⁻¹' (A \ B)) ∪
        (trunc j ⁻¹' (B \ step v (radius r) B ⟨a,had⟩)) := by
      rw [K_succ _ _ _ had]
      intro x hx
      by_cases h : trunc j x ∈ B
      · exact Or.inr ⟨h,hx.2⟩
      · exact Or.inl ⟨hx.1,h⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (measureReal_mono hcov (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add (ih had.le haj.le)
        (loss_step v r hB (i := ⟨a,had⟩) haj)))

theorem loss_all (hA : Body A) :
    (law d m).real (good v (radius r) A)ᶜ ≤ 2*(law d m).real Aᶜ +
      ((d:ℝ)+1)*d*(8/T^6) := by
  let E := {x : Blocks d m | ∃ a ≤ d, trunc a x ∉ A}
  let B (a : ℕ) := trunc a ⁻¹' (A \ K v (radius r) A a)
  have hsub : (good v (radius r) A)ᶜ ⊆ E ∪ ⋃ a ∈ range (d+1), B a := by
    intro x hx
    by_cases he : x ∈ E
    · exact Or.inl he
    apply Or.inr
    have hn : ¬∀ a ≤ d, trunc a x ∈ K v (radius r) A a :=
      fun hh => hx ((mem_good _ _ _).mpr hh)
    push Not at hn
    obtain ⟨a,ha,hh⟩ := hn
    have hm : trunc a x ∈ A := by_contra fun h => he ⟨a,ha,h⟩
    exact Set.mem_iUnion₂.mpr ⟨a,mem_range.mpr (Nat.lt_succ_of_le ha),hm,hh⟩
  have hb (a) (ha : a ∈ range (d+1)) : (law d m).real (B a) ≤ (d:ℝ)*(8/T^6) := by
    have h := Nat.le_of_lt_succ (mem_range.mp ha)
    exact (loss_prefix v r hA h le_rfl).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (reflection hA.closed hA.convex) ?_))
  refine (measureReal_biUnion_finset_le _ B).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,← mul_assoc]

end Slicing.Paper.Lift
end
end

@[expose] public section

/-! # Section 4, pages 7–8. Lemma 1 on the block space

Reindexing the coordinates preserves the sum of the squared column norms
and carries the Gaussian law to the product of the standard block laws.
The same signing handles all blocks and the prescribed orientation. -/
noncomputable section
namespace Slicing.Paper.Lift
open Finset MeasureTheory ProbabilityTheory
open scoped Topology Pointwise
open Slicing.Body (signingConstant)
variable {n k d m : ℕ}

def assemble (d m : ℕ) : (Fin (d*m) → ℝ) ≃ₗ[ℝ] Blocks d m where
  toFun y j := WithLp.toLp 2 (fun l => y (finProdFinEquiv (j,l)))
  invFun u i := u (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv y := by funext i; exact congrArg y (finProdFinEquiv.apply_symm_apply i)
  right_inv u := by ext j l; simp
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem assemble_symm_apply (u : Blocks d m) (j : Fin d) (l : Fin m) :
    (assemble d m).symm u (finProdFinEquiv (j,l)) = u j l := by
  change u (finProdFinEquiv.symm (finProdFinEquiv (j,l))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j,l))).2 = _
  rw [Equiv.symm_apply_apply]

theorem assemble_norm (u : Blocks d m) :
    ∑ i, ((assemble d m).symm u i)^2 = ∑ j, ‖u j‖^2 := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [assemble_symm_apply,EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,sq_abs]

theorem assemble_preserving (d m : ℕ) :
    MeasurePreserving (assemble d m) (Slicing.Body.law (d*m))
      (Measure.pi (fun _ : Fin d => stdGaussian (X m))) := by
  let A := assemble d m
  have ha : Measurable A := A.toLinearMap.continuous_of_finiteDimensional.measurable
  have hb : Measurable A.symm := A.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  let μ := Measure.pi (fun _ : Fin d => stdGaussian (X m))
  have he : μ.map A.symm = Slicing.Body.law (d*m) := by
    symm
    apply Measure.pi_eq
    intro S hS
    let R (j : Fin d) := Set.univ.pi fun l : Fin m => S (finProdFinEquiv (j,l))
    have hp : A.symm ⁻¹' Set.univ.pi S =
        Set.univ.pi (fun j => (WithLp.ofLp : X m → Fin m → ℝ) ⁻¹' R j) := by
      ext u
      simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,R]
      constructor
      · intro h j l
        simpa only [A,assemble_symm_apply] using h (finProdFinEquiv (j,l))
      · intro h i
        obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective i
        simpa only [A,assemble_symm_apply] using h j l
    rw [Measure.map_apply hb (MeasurableSet.univ_pi hS),hp,Measure.pi_pi,
      ← Equiv.prod_comp finProdFinEquiv,Fintype.prod_prod_type]
    apply prod_congr rfl
    intro j _
    have hm : MeasurableSet (R j) := MeasurableSet.univ_pi (fun l => hS _)
    rw [← map_pi_eq_stdGaussian,
      Measure.map_apply (by fun_prop) (hm.preimage (by fun_prop))]
    exact Measure.pi_pi _ (fun l => S (finProdFinEquiv (j,l)))
  refine ⟨ha,?_⟩
  change (Slicing.Body.law (d*m)).map A = μ
  rw [← he,Measure.map_map ha hb,show A ∘ A.symm = id from funext A.apply_symm_apply,
    Measure.map_id]

theorem Body.nhds {K : Set (Blocks d m)} (hK : Body K) : K ∈ 𝓝 0 := by
  have ho : IsOpen {u : Blocks d m | (∑ j, ‖u j‖^2) < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  exact Filter.mem_of_superset (ho.mem_nhds (show (0 : Blocks d m) ∈ _ by simp))
    (fun u hu => hK.unit u (le_of_lt hu))

theorem lemma_one (K : Set (Blocks d m)) (hK : Body K)
    (hm : 9/10 ≤ (Measure.pi (fun _ : Fin d => stdGaussian (X m))).real K)
    (b : Fin n → Fin k → ℝ) (u : Fin n → Blocks d m) (x c : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hb : ∀ i, ∑ j, (b i j)^2 ≤ 1)
    (hu : ∀ i, ∑ j, ‖u i j‖^2 ≤ 1) :
    ∃ v : Vertex n, (∀ j, |∑ i, (point v i - x i) * b i j| ≤ signingConstant) ∧
      (∑ i, (point v i - x i) • u i) ∈ signingConstant • K ∧
      ∑ i, c i * (point v i - x i) ≤ 0 := by
  let A := assemble d m
  have ha : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  have hs (y) (hy : y ∈ A ⁻¹' K) : -y ∈ A ⁻¹' K := by
    change A (-y) ∈ K
    rw [map_neg]
    exact hK.symm _ hy
  have hz : A ⁻¹' K ∈ 𝓝 0 := ha.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hK.nhds)
  have hp : 9/10 ≤ (Slicing.Body.law (d*m)).real (A ⁻¹' K) :=
    hm.trans_eq ((assemble_preserving d m).measureReal_preimage
      hK.closed.measurableSet.nullMeasurableSet).symm
  obtain ⟨v,hb',⟨y,hy,he⟩,hor⟩ := Slicing.Body.lemma_one (A ⁻¹' K) (hK.closed.preimage ha)
    hs (hK.convex.linear_preimage A.toLinearMap) hz hp b (fun i => A.symm (u i)) x c hx hb
    (fun i => (assemble_norm _).trans_le (hu i))
  refine ⟨v,hb',⟨A y,hy,?_⟩,hor⟩
  simpa only [map_smul,map_sum,LinearEquiv.apply_symm_apply] using congrArg A he

end Slicing.Paper.Lift
end
end

@[expose] public section

/-! # §4, pp. 7–8. A single signing for all lists in (17) and (18)

K₀ constrains the lift in the kernel. The additional body A can impose
further conditions on the signed sum, independently of any list.
All columns live in a common block dimension, with zero padding allowed. -/
noncomputable section
namespace Slicing.Paper.Lift
open Finset MeasureTheory
open Slicing.Body (signingConstant signingConstant_pos)
open scoped RealInnerProductSpace Pointwise
variable {n k m d b : ℕ} {L T : ℝ} (p : Fin d → Submodule ℝ (X m))
  (v : Fin d → Fin k → X m) {K₀ A : Set (Blocks d m)} {decode : Fin d → Decoder k}
  (r : ∀ i, Radii L T (decode i))

theorem sufficient_measure (hK : Body K₀) (hA : Body A)
    (hsmall : (law d m).real (res p ⁻¹' K₀)ᶜ ≤ 1/1000)
    (hother : (law d m).real Aᶜ ≤ 9/100)
    (hd : ((d:ℝ)+1)*d*(8/T^6) ≤ 8/1000) :
    9/10 ≤ (law d m).real (A ∩ good (projected p v) (radius r) (res p ⁻¹' K₀)) := by
  let G := good (projected p v) (radius r) (res p ⁻¹' K₀)
  have hl := loss_all (projected p v) r (res_body p hK)
  have hg : Body G := kernel_body p v _ K₀ hK (radius_ge r)
  have hu := measureReal_union_le (μ := law d m) Aᶜ Gᶜ
  rw [← Set.compl_inter,probReal_compl_eq_one_sub (hA.inter hg).closed.measurableSet] at hu
  change 9/10 ≤ (law d m).real (A ∩ G)
  change (law d m).real Gᶜ ≤ _ at hl
  linarith only [hl,hsmall,hother,hd,hu]

def liftConstant := signingConstant^2*1100

structure Bounds (L T : ℝ) (decode : Decoder k) (I : Finset (Fin k)) (y : X m) : Prop where
  eq17 : ‖y‖^2 ≤ liftConstant*T*((I.card:ℝ) + k/L^100)
  eq18 : ∀ e : Multiset (Fin (2*k)), 1 ≤ e.card → decode e = I →
    ‖y‖^2 ≤ liftConstant*((I.card:ℝ) + T*↑(min I.card e.card) + k/L^100)

theorem lift_bounds {i : Fin d} {I : Finset (Fin k)} {y : X m}
    (hy : I.Nonempty → ‖y‖ ≤ signingConstant*radius r i I)
    (he : I = ∅ → y = 0) : Bounds L T (decode i) I y := by
  have hh : ‖y‖ ≤ signingConstant*(r i).R I := by
    rcases I.eq_empty_or_nonempty with h|h
    · rw [he h,h,(r i).R_empty,mul_zero,norm_zero]
    · exact hy h
  have h := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [mul_pow] at h
  constructor
  · refine h.trans ((mul_le_mul_of_nonneg_left ((r i).ordinary I) (sq_nonneg _)).trans_eq ?_)
    unfold liftConstant
    ring
  · intro e hl hd
    refine h.trans ((mul_le_mul_of_nonneg_left ((r i).short I e hl hd) (sq_nonneg _)).trans_eq ?_)
    unfold liftConstant
    ring

def errorVec (u : Fin n → Blocks d m) (x : Fin n → ℝ) (ε : Vertex n) :=
  ∑ i, (point ε i - x i) • u i

/-- The same signs and orientation precede the choice of the tuple I.
Only the correction y may be chosen after I is specified. -/
theorem simultaneous (decode : Fin d → Decoder k) (hl : 0 < L) (ht : 100 ≤ T)
    (hlog : Real.log L = T) (hK : Body K₀) (hA : Body A)
    (hsmall : (law d m).real (res p ⁻¹' K₀)ᶜ ≤ 1/1000)
    (hother : (law d m).real Aᶜ ≤ 9/100)
    (hd : ((d:ℝ)+1)*d*(8/T^6) ≤ 8/1000)
    (B : Fin n → Fin b → ℝ) (u : Fin n → Blocks d m) (x c : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hb : ∀ i, ∑ j, (B i j)^2 ≤ 1)
    (hu : ∀ i, ∑ j, ‖u i j‖^2 ≤ 1) :
    ∃ ε : Vertex n, (∀ j, |∑ i, (point ε i - x i) * B i j| ≤ signingConstant) ∧
      (∑ i, c i * (point ε i - x i)) ≤ 0 ∧ errorVec u x ε ∈ signingConstant • A ∧
      ∀ I : Fin d → Finset (Fin k), Prefix I →
        ∃ y ∈ signingConstant • K₀, proj p y = 0 ∧
          (∀ i, ∀ l ∈ I i, ⟪v i l,proj p (errorVec u x ε) i + y i⟫ =
            ⟪v i l,errorVec u x ε i⟫) ∧
          (∀ i, Bounds L T (decode i) (I i) (y i)) ∧ (∀ i, I i = ∅ → y i = 0) := by
  let r (i : Fin d) := radii (decode i) hl ht hlog
  have hm := sufficient_measure p v r hK hA hsmall hother hd
  have hG := kernel_body p v (radius r) K₀ hK (radius_ge r)
  obtain ⟨ε,he,hg,hor⟩ := lemma_one _ (hA.inter hG) hm B u x c hx hb hu
  obtain ⟨z,⟨hz,hz'⟩,heq⟩ := Set.mem_smul_set.mp hg
  refine ⟨ε,he,hor,⟨z,hz,heq⟩,?_⟩
  intro I hI
  obtain ⟨y,hy,hp,hmatch,hn,hzero⟩ :=
    joint_kernel_smul p v (radius r) K₀ hI signingConstant_pos.le
      (x := errorVec u x ε) ⟨z,hz',heq⟩
  exact ⟨y,hy,hp,hmatch,fun i => lift_bounds r (hn i) (hzero i),hzero⟩

end Slicing.Paper.Lift
end
end

@[expose] public section

/-! # §9.1, pp. 23–24. Encoding the nested matching lists

A letter consists of a scale and a recent row. Only the zero-scale
letters carry nonzero functionals. The two signed copies of this
alphabet encode exactly the tagged descriptions of §2. Components
zero and one use the same scale, with different functionals.
-/
noncomputable section
namespace Slicing.Paper.OrderData
open Finset Greedy Lift
open scoped Classical
variable {n m k b : ℕ} (o : OrderData n m k)

abbrev Component := Fin (o.scales.card + 1)
def component (g : o.Component) := g.val - 1

theorem component_mem (g : o.Component) : o.component g ∈ o.scales := by
  have h := g.isLt
  simp only [scales,card_range] at h
  apply mem_range.mpr
  unfold component
  omega

theorem component_mono : Monotone o.component :=
  fun _ _ h => Nat.sub_le_sub_right h 1

def letters := o.scales ×ˢ o.recent
def tags := o.scales ×ˢ (o.recent ×ˢ (univ : Finset Bool))

theorem tags_card : o.tags.card = 2*o.letters.card := by
  simp only [letters,tags,card_product,card_univ,Fintype.card_bool]
  ring

def tagIndex : ↥o.tags ≃ Fin (2*o.letters.card) := equivFinOfCardEq o.tags_card

def tagAt (i : Fin (2*o.letters.card)) := (o.tagIndex.symm i).val

def letterAt (i : Fin o.letters.card) := (o.letters.equivFin.symm i).val

def pack (I : Finset (Fin k)) : Finset (Fin o.letters.card) :=
  univ.filter fun i => (o.letterAt i).1 = 0 ∧ (o.letterAt i).2 ∈ I

theorem pack_mono : Monotone o.pack := by
  intro I J h i hi
  obtain ⟨hu,hz,hj⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hu,hz,h hj⟩

theorem pack_card (I : Finset (Fin k)) : (o.pack I).card ≤ I.card := by
  refine card_le_card_of_injOn (fun i => (o.letterAt i).2)
    (fun i hi => (mem_filter.mp hi).2.2) ?_
  intro i hi j hj h
  apply o.letters.equivFin.symm.injective
  refine Subtype.ext (Prod.ext ?_ h)
  exact (mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm

theorem pack_mem {j : Fin k} {I : Finset (Fin k)} (hj : j ∈ o.recent) (h : j ∈ I) :
    ∃ i ∈ o.pack I, o.letterAt i = (0,j) := by
  let a : ↥o.letters := ⟨(0,j),mem_product.mpr ⟨o.zero_mem_scales,hj⟩⟩
  have he : o.letterAt (o.letters.equivFin a) = (0,j) := by
    rw [letterAt,Equiv.symm_apply_apply]
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,by rw [he]; exact ⟨rfl,h⟩⟩,he⟩

def padded (v : o.Component → Fin k → X b) (g : o.Component) (i : Fin o.letters.card) : X b :=
  if (o.letterAt i).1 = 0 then v g (o.letterAt i).2 else 0

def decoder (E : Finset (Fin k)) (c : Fin k → Fin m → ℝ) (c₁ : ℝ)
    (g : o.Component) : Decoder o.letters.card :=
  fun e => o.pack (o.readList E c c₁ (o.component g) (e.map o.tagAt))

theorem candidates_recent (E : Finset (Fin k)) (i : ℕ) :
    o.candidates E i ⊆ o.recent := by
  intro j hj
  exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hj).1).1).1).1

namespace Selection
variable {o} {E : Finset (Fin k)} {c : Fin k → Fin m → ℝ} {D : Fin m → ℝ}
  {C c₁ N : ℝ} (r : o.Selection E c D C c₁ N)

def packed (g : o.Component) := o.pack (r.rows (o.component g))

theorem packed_anti : Antitone r.packed :=
  fun _ _ h => o.pack_mono (r.nested (o.component_mono h))

theorem tag_mem (i) (a : ℕ × Fin k × Bool) (ha : a ∈ r.description i) :
    a ∈ o.tags := by
  obtain ⟨hs,hj⟩ := r.tags i a ha
  exact mem_product.mpr ⟨(mem_filter.mp hs).1,mem_product.mpr
    ⟨o.candidates_recent E _ hj,mem_univ _⟩⟩

def code (i : ℕ) : Multiset (Fin (2*o.letters.card)) :=
  (r.description i).attach.map fun a => o.tagIndex ⟨a.val,r.tag_mem i _ a.property⟩

theorem code_card (i : ℕ) : (r.code i).card = (r.description i).card := by
  rw [code,Multiset.card_map,Multiset.card_attach]

theorem code_exact (i : ℕ) : (r.code i).map o.tagAt = r.description i := by
  simp only [code,Multiset.map_map,Function.comp_def,tagAt,Equiv.symm_apply_apply]
  exact Multiset.attach_map_val _

theorem decoded (g : o.Component) :
    o.decoder E c c₁ g (r.code (o.component g)) = r.packed g := by
  rw [decoder,r.code_exact,r.read,packed]

theorem code_nonempty (hc : 0 < c₁) {g : o.Component} (h : (r.packed g).Nonempty) :
    1 ≤ (r.code (o.component g)).card := by
  by_contra! he
  have hz : r.code (o.component g) = 0 := Multiset.card_eq_zero.mp (by omega)
  have hm := r.decoded g
  rw [hz,decoder,Multiset.map_zero] at hm
  obtain ⟨j,hj⟩ := h
  rw [← hm] at hj
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_filter.mp hj).2.2
  have he' := (mem_filter.mp hi).2
  simp only [map_zero,decode_zero,mul_zero,sum_const_zero,abs_zero] at he'
  linarith

end Selection
end Slicing.Paper.OrderData
end
end

@[expose] public section

/-! # §9.1. Total lift length and the alphabet remainder in (18) -/
noncomputable section
namespace Slicing.Paper.OrderData
open Finset Lift
open scoped Classical
variable {n m k b : ℕ} (o : OrderData n m k)

theorem component_count (hm : o.M ≤ T n) : (Fintype.card o.Component:ℝ) ≤ 6*T n := by
  simp only [Component,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  linarith only [o.scale_count hm,o.tg]

theorem component_loss (hm : o.M ≤ T n) :
    (((o.scales.card+1:ℕ):ℝ)+1)*(o.scales.card+1:ℕ)*(8/T n^6) ≤ 8/1000 := by
  have ht := o.tp
  have hc : ((o.scales.card+1:ℕ):ℝ) ≤ 6*T n := by
    simpa only [Component,Fintype.card_fin] using o.component_count hm
  have hd : ((o.scales.card+1:ℕ):ℝ)+1 ≤ 7*T n := by linarith only [hc,o.tg]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hd hc (by positivity) (by positivity))
    (by positivity : 0 ≤ 8/T n^6)).trans ?_
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) o.ht 4
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (T n)),sq_nonneg (T n)]

theorem component_inv (hm : o.M ≤ T n) (g : o.Component) :
    1 / F (o.component g) ≤ L n * (T n)^2 := by
  have hl := o.lp
  have ht := o.tp
  have hM := o.mp
  have h := o.fend_lower.trans (o.mem_scales.mp (o.component_mem g))
  refine (one_div_le_one_div_of_le (by positivity) h).trans ?_
  rw [one_div_one_div]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hl.le) ht.le).trans_eq
    (by ring)

theorem component_sum : (∑ g : o.Component, F (o.component g)) ≤ 3 := by
  rw [Fin.sum_univ_succ]
  have hf := F_sum (range o.scales.card) zero_le_one (fun i _ => F_le_one i)
  rw [sum_range] at hf
  change F 0 + (∑ i : Fin o.scales.card, F (i.val+1-1)) ≤ 3
  simpa only [Nat.add_sub_cancel,F,pow_zero] using
    (show F 0 + (∑ i : Fin o.scales.card, F i) ≤ 3 from
      by linarith only [hf,F_le_one 0])


theorem recent_card (hf : ∀ j ∈ o.recent, 1/L n^80 ≤ o.f j) :
    (o.recent.card:ℝ) ≤ L n^80 * ∑ j ∈ o.recent, o.f j := by
  have hl := o.lp
  calc
    _ = ∑ _j ∈ o.recent, (1:ℝ) := by simp
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun j hj => (div_le_iff₀ (by positivity : 0 < L n^80)).mp
        (hf j hj) |>.trans_eq (mul_comm _ _)

theorem letters_remainder (hm : o.M ≤ T n) (ha : 1/L n ≤ o.a)
    (hf : ∀ j ∈ o.recent, 1/L n^80 ≤ o.f j) :
    (o.letters.card:ℝ)/L n^100 ≤ o.Q/L n^17 := by
  have hl := o.lp
  have ht := o.tp
  have hQ := o.Q_nn
  have hq : (∑ j ∈ o.recent, o.f j) ≤ L n * o.Q := by
    rw [Q,mul_sum]
    refine sum_le_sum fun j hj => ?_
    have h := (mul_le_mul_of_nonneg_right ha (o.f_pos hj).le).trans (o.af_le_q j)
    rw [one_div,inv_mul_le_iff₀ hl] at h
    exact h
  have htL : T n ≤ L n := Real.log_le_self hl.le
  have ht' : 5*T n ≤ L n^2 := by
    have hb : 5 ≤ T n := by linarith only [o.ht]
    exact (mul_le_mul_of_nonneg_right hb ht.le).trans
      (by rw [← sq]; exact pow_le_pow_left₀ ht.le htL 2)
  rw [letters,card_product,Nat.cast_mul]
  calc
    _ ≤ (L n^2 * (L n^80 * (L n*o.Q)))/L n^100 :=
      div_le_div_of_nonneg_right (mul_le_mul ((o.scale_count hm).trans ht')
        ((o.recent_card hf).trans (mul_le_mul_of_nonneg_left hq (by positivity)))
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by field_simp

def liftCoeff (C c₁ : ℝ) := liftConstant * ((16*C+2)/(c₁/32)^2+1)

theorem liftCoeff_nn {C c₁ : ℝ} (hC : 0 ≤ C) : 0 ≤ liftCoeff C c₁ := by
  unfold liftCoeff liftConstant
  positivity

namespace Selection
variable {o} {E : Finset (Fin k)} {c : Fin k → Fin m → ℝ} {D : Fin m → ℝ}
  {C c₁ N : ℝ} (r : o.Selection E c D C c₁ N)

theorem lift_length (hm : o.M ≤ T n) (ha : 1/L n ≤ o.a)
    (hf : ∀ j ∈ o.recent, 1/L n^80 ≤ o.f j) (hc : 0 < c₁)
    (g : o.Component) (z : X b)
    (hz : Bounds (L n) (T n) (o.decoder E c c₁ g) (r.packed g) z)
    (he : r.packed g = ∅ → z = 0) :
    ‖z‖^2 ≤ liftCoeff C c₁ * (o.p*F (o.component g)*N + o.Q/L n^17) := by
  have hp := o.pp
  have ht := o.tp
  have hn := r.nn
  have hF := F_pos (o.component g)
  have hQ := o.Q_nn
  have hl := o.lp
  have hC := r.cn
  rcases (r.packed g).eq_empty_or_nonempty with h|h
  · rw [he h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (liftCoeff_nn hC) (by positivity)
  have h₁ := (Nat.cast_le (α := ℝ) |>.mpr (o.pack_card (r.rows (o.component g)))).trans
    (r.rows_card _)
  have h₂ : T n*↑(min (r.packed g).card (r.code (o.component g)).card) ≤
      2*o.p*F (o.component g)*N/(c₁/32)^2 := by
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _)) ht.le).trans ?_
    rw [r.code_card]
    exact (mul_le_mul_of_nonneg_left (r.description_card _) ht.le).trans_eq (by field_simp)
  refine (hz.eq18 _ (r.code_nonempty hc h) (r.decoded g)).trans ?_
  rw [liftCoeff,mul_assoc liftConstant]
  apply mul_le_mul_of_nonneg_left _ (by unfold liftConstant; positivity)
  refine (add_le_add (add_le_add h₁ h₂) (o.letters_remainder hm ha hf)).trans ?_
  have h₃ : 0 ≤ (16*C+2)/(c₁/32)^2 * (o.Q/L n^17) := by positivity
  have h₄ : 0 ≤ o.p * F (o.component g) * N := by positivity
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₃,h₄]

end Selection

theorem sum_length (hm : o.M ≤ T n) {C N : ℝ} (hc : 0 ≤ C) (hn : 0 ≤ N)
    (y : o.Component → X b)
    (hy : ∀ g, ‖y g‖^2 ≤ C * (o.p*F (o.component g)*N + o.Q/L n^17)) :
    (∑ g, ‖y g‖^2) ≤ C * (3*o.p*N + 6*T n*(o.Q/L n^17)) := by
  refine (sum_le_sum (s := univ) fun g _ => hy g).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have hl := o.lp
  have hq := o.Q_nn
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc
  · rw [mul_comm 3]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left o.component_sum o.pp.le) hn
  · exact mul_le_mul_of_nonneg_right (o.component_count hm) (by positivity)

end Slicing.Paper.OrderData
end
end

@[expose] public section

/-! # A simultaneous fourth-moment signing test

A finite Rademacher argument for the two tests just after (54).
Impose the full fourth moment as a convex condition in the second
space along with the Frobenius estimate. This also counts all
coordinates larger than a fixed constant. -/
noncomputable section
namespace Slicing.Manuscript.Fall
open Finset Matrix Slicing.Body
open scoped Topology Pointwise
variable {d n : ℕ} {ι : Type*} [Fintype ι] {u : ι → Fin d → ℝ} {A B : ℝ}

def test (u : ι → Fin d → ℝ) (p : ℕ) (x : Fin d → ℝ) := ∑ j, (u j ⬝ᵥ x)^p

def box (u : ι → Fin d → ℝ) (A B : ℝ) : Set (Fin d → ℝ) :=
  {x | (∀ i, |x i| ≤ 1) ∧ test u 2 x ≤ A ∧ test u 4 x ≤ B}

theorem test_continuous (u : ι → Fin d → ℝ) (p : ℕ) : Continuous (test u p) :=
  continuous_finsetSum _ fun _ _ => (continuous_const.dotProduct continuous_id).pow _

theorem test_mix {p : ℕ} (hp : Even p) {x y : Fin d → ℝ} {r t : ℝ}
    (hx : test u p x ≤ A) (hy : test u p y ≤ A)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r+t = 1) :
    test u p (r • x + t • y) ≤ A := by
  have hh (j) : (u j ⬝ᵥ (r • x + t • y))^p ≤ r*(u j ⬝ᵥ x)^p + t*(u j ⬝ᵥ y)^p := by
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul]
    exact (hp.convexOn_pow (𝕜:=ℝ)).2 (Set.mem_univ _) (Set.mem_univ _) hr ht hrt
  unfold test at hx hy ⊢
  apply (sum_le_sum (fun j _ => hh j)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx hr)
    (mul_le_mul_of_nonneg_left hy ht)).trans_eq (by rw [← add_mul,hrt,one_mul])

theorem box_convex (u : ι → Fin d → ℝ) (A B : ℝ) : Convex ℝ (box u A B) := by
  intro x hx y hy r t hr ht hrt
  refine ⟨fun i => ?_,test_mix even_two hx.2.1 hy.2.1 hr ht hrt,
    test_mix (by decide : Even (4:ℕ)) hx.2.2 hy.2.2 hr ht hrt⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg ht]
  exact (add_le_add (mul_le_of_le_one_right hr (hx.1 i))
    (mul_le_of_le_one_right ht (hy.1 i))).trans_eq hrt

theorem box_balanced (u : ι → Fin d → ℝ) (A B : ℝ) : Balanced ℝ (box u A B) := by
  rw [balanced_iff_neg_mem (box_convex _ _ _)]
  intro x hx
  simpa only [box,Set.mem_ofPred_eq,Pi.neg_apply,abs_neg,test,dotProduct_neg,neg_sq,
    (by decide : Even (4:ℕ)).neg_pow] using hx

theorem box_closed (u : ι → Fin d → ℝ) (A B : ℝ) : IsClosed (box u A B) := by
  apply IsClosed.inter (s₁:={x : Fin d → ℝ | ∀ i, |x i| ≤ 1})
    (s₂:={x | test u 2 x ≤ A} ∩ {x | test u 4 x ≤ B})
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const
  · exact (isClosed_le (test_continuous _ _) continuous_const).inter
      (isClosed_le (test_continuous _ _) continuous_const)

theorem box_nhds (u : ι → Fin d → ℝ) (ha : 0 < A) (hb : 0 < B) : box u A B ∈ 𝓝 0 := by
  let U := {x : Fin d → ℝ | ∀ i, |x i| < 1}
  have hu : IsOpen U := by
    unfold U
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).abs continuous_const
  have ho := hu.inter ((isOpen_lt (test_continuous u 2) (continuous_const (y:=A))).inter
    (isOpen_lt (test_continuous u 4) (continuous_const (y:=B))))
  exact Filter.mem_of_superset (ho.mem_nhds (x:=0) (by simp [U,test,ha,hb]))
    fun _ h => ⟨fun i => (h.1 i).le,h.2.1.le,h.2.2.le⟩

theorem test_scale (u : ι → Fin d → ℝ) (p : ℕ) (x : Fin d → ℝ) (t : ℝ) :
    test u p (t • x) = t^p * test u p x := by
  simp only [test,dotProduct_smul,smul_eq_mul,mul_pow,← mul_sum]

theorem gauge_sign (u : ι → Fin d → ℝ) (ha : 0 < A) (hb : 0 < B) (v : Vertex d) :
    gauge (box u A B) (point v) ≤ 1 + test u 2 (point v)/A + test u 4 (point v)/B := by
  let t := 1 + test u 2 (point v)/A + test u 4 (point v)/B
  have h2 : 0 ≤ test u 2 (point v)/A := by unfold test; positivity
  have h4 : 0 ≤ test u 4 (point v)/B := by unfold test; positivity
  have ht : 1 ≤ t := by unfold t; linarith only [h2,h4]
  have ht' := zero_lt_one.trans_le ht
  refine gauge_le_of_mem ht'.le ⟨t⁻¹ • point v,?_,smul_inv_smul₀ ht'.ne' _⟩
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ht'),inv_mul_le_iff₀ ht',mul_one]
    exact le_trans (by simp [point]; split <;> norm_num : |point v i| ≤ 1) ht
  · rw [test_scale,inv_pow,inv_mul_le_iff₀ (by positivity : 0 < t^2)]
    apply (div_le_iff₀ ha).mp
    exact le_trans (by unfold t; linarith only [h4]) (le_self_pow₀ ht (by decide))
  · rw [test_scale,inv_pow,inv_mul_le_iff₀ (by positivity : 0 < t^4)]
    apply (div_le_iff₀ hb).mp
    exact le_trans (by unfold t; linarith only [h2]) (le_self_pow₀ ht (by decide))

theorem gauge_sum (ha : 0 < A) (hb : 0 < B)
    (h2 : (∑ j, u j ⬝ᵥ u j) ≤ A) (h4 : (∑ j, 3*(u j ⬝ᵥ u j)^2) ≤ B) :
    (∑ v : Vertex d, gauge (box u A B) (point v)) ≤ 3 * Fintype.card (Vertex d) := by
  let N := (Fintype.card (Vertex d):ℝ)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hh2 : (∑ v : Vertex d, test u 2 (point v)) ≤ N*A := by
    unfold test
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left h2 hn)
    rw [mul_sum]
    exact sum_le_sum fun j _ => (by simpa only [dotProduct,pow_two,N] using (Rad.second (u j)).le)
  have hh4 : (∑ v : Vertex d, test u 4 (point v)) ≤ N*B := by
    unfold test
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left h4 hn)
    rw [mul_sum]
    exact sum_le_sum fun j _ => (by simpa only [dotProduct,pow_two,N] using Rad.fourth (u j))
  apply (sum_le_sum (s:=univ) (fun v _ => gauge_sign u ha hb v)).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_div,← sum_div]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  change N + _ + _ ≤ 3*N
  linarith only [(div_le_iff₀ ha).mpr hh2,(div_le_iff₀ hb).mpr hh4]

/-- One sign choice simultaneously controls every first-space coordinate,
the orientation, the second moment and the fourth moment of the images.
The column stack H may contain both first-space and second-space blocks. -/
theorem round_tests (ha : 0 < A) (hb : 0 < B)
    (h2 : (∑ j, u j ⬝ᵥ u j) ≤ A) (h4 : (∑ j, 3*(u j ⬝ᵥ u j)^2) ≤ B)
    (H : Matrix (Fin d) (Fin n) ℝ) (x c : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hH : ∀ i, ∑ j, (H j i)^2 ≤ 1) :
    ∃ v : Vertex n, let ξ := point v - x
      c ⬝ᵥ ξ ≤ 0 ∧ (∀ i, |(H *ᵥ ξ) i| ≤ 5184) ∧
      test u 2 (H *ᵥ ξ) ≤ 5184^2*A ∧ test u 4 (H *ᵥ ξ) ≤ 5184^4*B := by
  let K := box u A B
  have hzero := box_nhds u ha hb
  let p := gaugeSeminorm (box_balanced u A B) (box_convex u A B) (absorbent_nhds_zero hzero)
  let q := p.comp ((3:ℝ)⁻¹ • LinearMap.id)
  have hq (y) : q y = (3:ℝ)⁻¹ * gauge K y := by
    change gauge K ((3:ℝ)⁻¹ • y) = _
    rw [gauge_smul_of_nonneg (by norm_num : 0 ≤ (3:ℝ)⁻¹),smul_eq_mul]
  have hs : Body.Small q := by
    unfold Body.Small
    simp_rw [hq]
    rw [← mul_sum,inv_mul_le_iff₀ (by norm_num : (0:ℝ)<3)]
    exact gauge_sum ha hb h2 h4
  obtain ⟨v,hv,ho⟩ := Body.round q hs H.col x c hx hH
  let y := H *ᵥ (point v - x)
  have he : ∑ i, (point v i - x i) • H.col i = y := by
    funext j
    simp only [y,mulVec_apply,dotProduct,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [he,hq,inv_mul_le_iff₀ (by norm_num : (0:ℝ)<3)] at hv
  have hm : (5184:ℝ)⁻¹ • y ∈ K := by
    unfold K
    rw [← (box_closed u A B).closure_eq,← gauge_le_one_iff_mem_closure (box_convex _ _ _) hzero,
      gauge_smul_of_nonneg (by norm_num : 0 ≤ (5184:ℝ)⁻¹),smul_eq_mul,
      inv_mul_le_iff₀ (by norm_num : (0:ℝ)<5184)]
    exact hv.trans_eq (by norm_num)
  obtain ⟨h₁,h₂,h₄⟩ := hm
  rw [test_scale,inv_pow,inv_mul_le_iff₀ (by norm_num : 0 < (5184:ℝ)^2)] at h₂
  rw [test_scale,inv_pow,inv_mul_le_iff₀ (by norm_num : 0 < (5184:ℝ)^4)] at h₄
  refine ⟨v,ho,fun i => ?_,h₂,h₄⟩
  have hi := h₁ i
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : 0 < (5184:ℝ)⁻¹),
    inv_mul_le_iff₀ (by norm_num : (0:ℝ)<5184),mul_one] at hi
  exact hi

end Slicing.Manuscript.Fall
end
end

@[expose] public section

/-! # Telescoping and deletion counts for the nonreserved signs in §9 -/
noncomputable section
namespace Slicing.Manuscript.Fall
open Finset Matrix
variable {d n k : ℕ} {u v : Fin k → Fin d → ℝ} {S : Finset (Fin k)}
    {H : Matrix (Fin d) (Fin n) ℝ} {t b : ℝ}

def big (S : Finset (Fin k)) (y : Fin k → ℝ) (b : ℝ) :=
  S.filter fun j => 2*b ≤ |y j|

/-- A single chain. The successive differences are the images M H.
Each terminal row is a scalar multiple of a first-space test. -/
structure Chain (u : Fin k → Fin d → ℝ) (S : Finset (Fin k))
    (H : Matrix (Fin d) (Fin n) ℝ) (t : ℝ) where
  m : ℕ
  D : ℕ → Matrix (Fin k) (Fin n) ℝ
  diff : (∑ i ∈ range m, (D i - D (i+1))) = rows u S * H
  terminal : ∀ j ∈ S, ∃ (r : Fin d) (c : ℝ), |c| ≤ t ∧ (D m).row j = c • H.row r

theorem Chain.telescopes (q : Chain u S H t) (y : Fin n → ℝ) (j : Fin k) (hj : j ∈ S) :
    (q.D 0 *ᵥ y) j = u j ⬝ᵥ (H *ᵥ y) + (q.D q.m *ᵥ y) j := by
  have hd := q.diff
  rw [sum_range_sub'] at hd
  have he : (rows u S).row j = u j := by ext l; simp [Matrix.row,rows,hj]
  apply sub_eq_iff_eq_add.mp
  rw [← Pi.sub_apply,← sub_mulVec,hd,← mulVec_mulVec,mulVec_apply,he]

theorem Chain.end_energy (q : Chain u S H t) {y : Fin n → ℝ}
    (hy : ∀ i, |(H *ᵥ y) i| ≤ 5184) :
    (∑ j ∈ S, (q.D q.m *ᵥ y) j ^ 2) ≤ S.card*(t*5184)^2 := by
  have hh (j) (hj : j ∈ S) : (q.D q.m *ᵥ y) j ^ 2 ≤ (t*5184)^2 := by
    obtain ⟨r,c,hc,he⟩ := q.terminal j hj
    rw [← sq_abs,mulVec_apply,he,smul_dotProduct,smul_eq_mul,abs_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul hc (hy r) (abs_nonneg _) ((abs_nonneg _).trans hc)) _
  simpa using sum_le_sum hh

theorem fourth_bad {x y : ℝ} (hb : 0 < b) (he : 2*b ≤ |x+y|) :
    b^4 ≤ x^4 + b^2*y^2 := by
  have hh := he.trans (abs_add_le x y)
  by_cases hx : b ≤ |x|
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    simpa only [(by decide : Even (4:ℕ)).pow_abs] using pow_le_pow_left₀ hb.le hx 4
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hy := pow_le_pow_left₀ hb.le (by linarith : b ≤ |y|) 2
    rw [sq_abs] at hy
    exact (show b^4 = b^2*b^2 by ring).trans_le (mul_le_mul_of_nonneg_left hy (sq_nonneg _))

theorem Chain.estimates (q : Chain u S H t) {y : Fin n → ℝ}
    (hy : ∀ i, |(H *ᵥ y) i| ≤ 5184) (hb : 0 < b) :
    (∑ j ∈ S, (q.D 0 *ᵥ y) j ^ 2) ≤
        2*(∑ j ∈ S, (u j ⬝ᵥ (H *ᵥ y))^2) + 2*S.card*(t*5184)^2 ∧
    ((big S (q.D 0 *ᵥ y) b).card:ℝ)*b^4 ≤
        (∑ j ∈ S, (u j ⬝ᵥ (H *ᵥ y))^4) + b^2*S.card*(t*5184)^2 := by
  let X (j) := u j ⬝ᵥ (H *ᵥ y)
  let Y (j) := (q.D q.m *ᵥ y) j
  have he := q.end_energy hy
  constructor
  · have he' (j) (hj : j ∈ S) : (q.D 0 *ᵥ y) j ^ 2 ≤ 2*(X j)^2 + 2*(Y j)^2 := by
      rw [q.telescopes y j hj]
      change (X j + Y j)^2 ≤ _
      linarith only [sq_nonneg (X j - Y j)]
    have hh := sum_le_sum he'
    rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
    rw [mul_assoc (2:ℝ) (S.card:ℝ)]
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num)))
  · let R := big S (q.D 0 *ᵥ y) b
    have hh (j) (hj : j ∈ R) : b^4 ≤ (X j)^4 + b^2*(Y j)^2 := by
      obtain ⟨hs,hl⟩ := mem_filter.mp hj
      rw [q.telescopes y j hs] at hl
      exact fourth_bad hb hl
    have hsum := (sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg
      (show R ⊆ S from filter_subset _ _) fun j _ _ => by positivity)
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at hsum
    rw [mul_assoc (b^2) (S.card:ℝ)]
    exact hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (sq_nonneg _)))

def both (u v : Fin k → Fin d → ℝ) (S : Finset (Fin k)) : (S ⊕ S) → Fin d → ℝ :=
  Sum.elim (fun j => u j) (fun j => v j)

theorem sum_both (u v : Fin k → Fin d → ℝ) (S : Finset (Fin k)) (f : (Fin d → ℝ) → ℝ) :
    (∑ j, f (both u v S j)) = (∑ j ∈ S, f (u j)) + (∑ j ∈ S, f (v j)) := by
  rw [Fintype.sum_sum_type,← sum_attach S (fun j => f (u j)),← sum_attach S (fun j => f (v j)),
    attach_eq_univ]
  rfl

/-- Simultaneous orientation, energy and exceptional-entry counts in
(54). Both chains use one column stack with total squared lengths ≤ 1.
The two estimates come from a single Rademacher seminorm and hence from
the same sign vector. -/
theorem Selected.sign54 {a L C s : ℝ} (hu : Selected u S L a C s) (hv : Selected v S L a C s)
    (ha : 0 < a) (ht : 1 ≤ Real.log L) (hb : 0 < b)
    (p : Chain u S H t) (q : Chain v S H t) (x : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hH : ∀ i, ∑ j, (H j i)^2 ≤ 1) :
    ∃ w : Vertex n, let ξ := point w - x
      (∀ i, |(H *ᵥ ξ) i| ≤ 5184) ∧ -(∑ j ∈ S, (q.D 0 *ᵥ ξ) j) ≤ 0 ∧
      (∑ j ∈ S, (p.D 0 *ᵥ ξ) j ^ 2) + (∑ j ∈ S, (q.D 0 *ᵥ ξ) j ^ 2) ≤
        4*5184^2*((1+80*C^2)*Real.log L*a^2) + 4*S.card*(t*5184)^2 ∧
      (((big S (p.D 0 *ᵥ ξ) b).card:ℝ) + (big S (q.D 0 *ᵥ ξ) b).card)*b^4 ≤
        6*5184^4*((1+96*C^2)*a^2) + 2*b^2*S.card*(t*5184)^2 := by
  let A := (1+80*C^2)*Real.log L*a^2
  let B := (1+96*C^2)*a^2
  have ht' := zero_lt_one.trans_le ht
  have h2 : (∑ j, both u v S j ⬝ᵥ both u v S j) ≤ 2*A := by
    rw [sum_both u v S (fun z => z ⬝ᵥ z),two_mul]
    exact add_le_add hu.frob hv.frob
  have h4 : (∑ j, 3*(both u v S j ⬝ᵥ both u v S j)^2) ≤ 6*B := by
    rw [sum_both u v S (fun z => 3*(z ⬝ᵥ z)^2),← mul_sum,← mul_sum]
    unfold B
    linarith only [hu.fourth,hv.fourth]
  let c := -(∑ j ∈ S, (q.D 0).row j)
  obtain ⟨w,ho,h₁,h₂,h₄⟩ := round_tests (by unfold A; positivity) (by unfold B; positivity)
    h2 h4 H x c hx hH
  unfold c at ho
  rw [neg_dotProduct,sum_dotProduct] at ho
  refine ⟨w,h₁,ho,?_,?_⟩
  · rw [test,sum_both u v S (fun z => (z ⬝ᵥ (H *ᵥ (point w - x)))^2)] at h₂
    unfold A at h₂
    linarith only [h₂,(p.estimates h₁ hb).1,(q.estimates h₁ hb).1]
  · rw [test,sum_both u v S (fun z => (z ⬝ᵥ (H *ᵥ (point w - x)))^4)] at h₄
    unfold B at h₄
    linarith only [h₄,(p.estimates h₁ hb).2,(q.estimates h₁ hb).2]

end Slicing.Manuscript.Fall
end
end

@[expose] public section

/-! # The simultaneous chain identities of §§8–9
Both starting inverses use the same column stack. The final coordinates
are the two terminal residual lists. The left matrix M does not depend
on the eventual set of unmarked rows.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop

open Matrix Finset

/-- Stage rows may be padded with zeros to the same size. -/
structure Insertions (n m l : ℕ) where
  start : Mat n
  psd : start.PosSemidef
  feature : ℕ → Rows m n
  κ : ℕ → ℝ
  pos : ∀ j < l, 0 < κ j

namespace Insertions
variable {k n m l : ℕ}
variable (c : Insertions n m l)

def base : ℕ → Mat n
  | 0 => c.start
  | j+1 => base j + gram (c.feature j)

theorem base_psd (j : ℕ) : (c.base j).PosSemidef := by
  induction j with
  | zero => exact c.psd
  | succ j ih => exact ih.add (gram_psd (c.feature j))

def stage (j : ℕ) : Stage m n := ⟨c.base j,c.feature j,c.base_psd j⟩

def factorL (j : ℕ) :=
  Real.sqrt (c.κ j) • ((c.stage j).leftFactor (j == 0) * (c.stage j).middleFactor (j == 0))

def factorH (j : ℕ) :=
  (Real.sqrt (c.κ j))⁻¹ • (c.stage j).rightFactor (j == 0)

theorem multiply (j : ℕ) (hj : j < l) :
    c.factorL j * c.factorH j = R (c.base j) - R (c.base (j+1)) := by
  have h := (Real.sqrt_pos.mpr (c.pos j hj)).ne'
  rw [factorL,factorH,smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ h,
    Stage.factorization]
  rfl

theorem column_sq (j : ℕ) (hj : j < l) (i : Fin n) :
    (∑ a, (c.factorH j a i)^2) =
      (if j == 0 then (c.stage j).residual i else (c.stage j).K i) / c.κ j := by
  have h : normSq (c.factorH j *ᵥ Pi.single i 1) = ∑ a, (c.factorH j a i)^2 := by
    simp [normSq,dotProduct,mulVec_single,Matrix.col,sq]
  rw [← h,factorH,smul_mulVec,normSq_smul,inv_pow,Real.sq_sqrt (c.pos j hj).le,
    Stage.column, div_eq_inv_mul]

end Insertions

namespace TwoChains
variable {k n m l : ℕ}
variable (c : Fin 2 → Insertions n m l) (D : Rows k n) (t : ℝ)

abbrev Slot (n k l : ℕ) := (Fin l × Fin n) ⊕ Fin k
abbrev Pair (n k l : ℕ) := Fin 2 × Slot n k l
abbrev size (n k l : ℕ) := Fintype.card (Pair n k l)
def pack (n k l : ℕ) := Fintype.equivFin (Pair n k l)

def path (b : Fin 2) (j : ℕ) := D * R ((c b).base j)
def M (b : Fin 2) (j : ℕ) := D * (c b).factorL j

def right (b : Fin 2) : Slot n k l → Fin n → ℝ :=
  Sum.elim (fun z => ((c b).factorH z.1).row z.2) (fun j => t⁻¹ • (path c D b l).row j)

def left (b : Fin 2) (j : Fin k) : Slot n k l → ℝ :=
  Sum.elim (fun z => M c D b z.1 j z.2) (fun _ => 0)

def stack : Rows (size n k l) n :=
  Matrix.of (fun i => let z := (pack n k l).symm i
                     right c D t z.1 z.2)

def operator (b : Fin 2) (j : Fin k) (i : Fin (size n k l)) :=
  let z := (pack n k l).symm i
  if z.1 = b then left c D b j z.2 else 0

theorem stack_apply (b : Fin 2) (r : Slot n k l) (i : Fin n) :
    stack c D t (pack n k l (b,r)) i = right c D t b r i := by
  simp [stack]

theorem operator_apply (b a : Fin 2) (j : Fin k) (r : Slot n k l) :
    operator c D b j (pack n k l (a,r)) =
      if a = b then left c D b j r else 0 := by
  simp [operator]

theorem path_diff (b : Fin 2) (p : ℕ) (hp : p < l) :
    path c D b p - path c D b (p+1) = M c D b p * (c b).factorH p := by
  rw [path,path,← Matrix.mul_sub,M,Matrix.mul_assoc,Insertions.multiply _ _ hp]

theorem project (b : Fin 2) (j : Fin k) (i : Fin n) :
    (∑ a, operator c D b j a * stack c D t a i) =
      ∑ p ∈ range l, (path c D b p - path c D b (p+1)) j i := by
  rw [← Equiv.sum_comp (pack n k l),Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [operator_apply,stack_apply,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true]
  rw [Fintype.sum_sum_type]
  simp only [left,right,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero,
    Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun p _ => ?_
  rw [path_diff c D b p p.isLt]
  rfl

def trajectory (b : Fin 2) (S : Finset (Fin k)) (p : ℕ) : Rows k n :=
  Fall.rows (path c D b p).row S

theorem trajectory_apply (b : Fin 2) (S : Finset (Fin k)) (p : ℕ)
    (j : Fin k) (i : Fin n) :
    trajectory c D b S p j i = if j ∈ S then path c D b p j i else 0 := rfl

theorem difference_identity (b : Fin 2) (S : Finset (Fin k)) :
    (∑ p ∈ range l, (trajectory c D b S p - trajectory c D b S (p+1))) =
      Fall.rows (operator c D b) S * stack c D t := by
  ext j i
  by_cases hj : j ∈ S
  · simp only [Matrix.sum_apply,Matrix.sub_apply,trajectory_apply,ite_eq_left hj,
      Matrix.mul_apply,Fall.rows,of_apply]
    simpa only [Matrix.sub_apply] using (project c D t b j i).symm
  · simp [Matrix.sum_apply,trajectory_apply,Matrix.mul_apply,Fall.rows,hj]

def chain (ht : 0 < t) (b : Fin 2) (S : Finset (Fin k)) :
    Fall.Chain (operator c D b) S (stack c D t) t where
  m := l
  D := trajectory c D b S
  diff := difference_identity c D t b S
  terminal := by
    intro j hj
    refine ⟨pack n k l (b,Sum.inr j),t,(abs_of_pos ht).le,?_⟩
    funext i
    simp only [Matrix.row,trajectory_apply,ite_eq_left hj,Pi.smul_apply,
      stack_apply,right,Sum.elim_inr,smul_eq_mul]
    rw [← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]

def charge (b : Fin 2) (i : Fin n) :=
  (∑ p : Fin l, (if p.val == 0 then ((c b).stage p.val).residual i
        else ((c b).stage p.val).K i) / (c b).κ p.val) +
    ∑ j, (path c D b l j i / t)^2

theorem stack_column (i : Fin n) :
    (∑ a, (stack c D t a i)^2) = ∑ b, charge c D t b i := by
  rw [← Equiv.sum_comp (pack n k l),Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,charge]
  refine congrArg₂ (· + ·) (sum_congr rfl fun p _ => ?_) (sum_congr rfl fun j _ => ?_)
  · simp only [stack_apply,right,Sum.elim_inl,Matrix.row]
    exact (c b).column_sq p p.isLt i
  · simp only [stack_apply,right,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    rfl

theorem trajectory_eval (b : Fin 2) (S : Finset (Fin k)) (p : ℕ)
    (j : Fin k) (hj : j ∈ S) (x : Fin n → ℝ) :
    (trajectory c D b S p *ᵥ x) j = (D *ᵥ R ((c b).base p) *ᵥ x) j := by
  rw [mulVec_mulVec]
  simp only [mulVec,dotProduct,trajectory_apply,ite_eq_left hj,path]

end TwoChains
end Slicing.Manuscript.MatrixDrop

namespace Slicing.Manuscript.MatrixDrop.Insertions
open Matrix Finset
variable {m n l d : ℕ} (c : Insertions n m l)

def frobSq (X : Rows n d) := ∑ i, normSq (X.col i)

theorem factorL_bound (j : ℕ) (hj : j < l) (z : Fin n → ℝ) :
    normSq (c.factorL j *ᵥ z) ≤ c.κ j * normSq z := by
  rw [factorL,smul_mulVec,normSq_smul,Real.sq_sqrt (c.pos j hj).le]
  exact mul_le_mul_of_nonneg_left ((c.stage j).map_contraction _ z) (c.pos j hj).le

theorem Y_bound (j : ℕ) (hj : j < l) (X : Rows n d) :
    frobSq (c.factorL j * X) ≤ c.κ j * frobSq X := by
  rw [frobSq,frobSq,mul_sum]
  exact sum_le_sum fun i _ => c.factorL_bound j hj (X.col i)

/-- The quadratic term of (44) with arbitrary chosen subcollection. -/
theorem eq44 (X : ℕ → Rows n d) {δ a p : ℝ}
    (hd : 0 ≤ δ) (ha : 0 < a) (hp : 0 < p)
    (I : Finset ℕ) (hI : ∀ j ∈ I, j < l) :
    (∑ j ∈ I, δ / (a*p*c.κ j) * a * p * frobSq (c.factorL j * X j)) ≤
      δ * ∑ j ∈ I, frobSq (X j) := by
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hκ := c.pos j (hI j hj)
  refine (mul_le_mul_of_nonneg_left (c.Y_bound j (hI j hj) (X j)) (by positivity :
    0 ≤ δ / (a*p*c.κ j) * a * p)).trans_eq ?_
  field_simp

theorem factorL_transpose (j : ℕ) (hj : j < l) (z : Fin n → ℝ) :
    normSq ((c.factorL j)ᵀ *ᵥ z) ≤ c.κ j * (z ⬝ᵥ (c.stage j).difference *ᵥ z) := by
  rw [factorL,transpose_smul,smul_mulVec,normSq_smul,Real.sq_sqrt (c.pos j hj).le]
  exact mul_le_mul_of_nonneg_left ((c.stage j).projected_bound _ z) (c.pos j hj).le

/-- The coordinate norm bound for the clipping step in (45).
The first-stage residual and the later diagonal are in exactly the
normalization used by the stacked column test. -/
theorem Y_row_bound (j : ℕ) (hj : j < l) (X : Rows n d) {L : ℝ} (hL : 0 ≤ L)
    (hX : ∀ z, normSq (Xᵀ *ᵥ z) ≤ L * normSq z)
    (i : Fin n) (hi : (if j == 0 then (c.stage j).residual i else (c.stage j).K i) ≤ c.κ j) :
    normSq ((c.factorL j * X).row i) ≤ L * (c.κ j)^2 := by
  have hk : (c.stage j).K i ≤ c.κ j := by
    refine ((c.stage j).column_le (j == 0) i).trans ?_
    rw [Stage.column]
    exact hi
  let e : Fin n → ℝ := Pi.single i 1
  have hd : e ⬝ᵥ (c.stage j).difference *ᵥ e ≤ c.κ j := by
    rw [← root_quad (c.stage j).diff_psd]
    exact ((c.stage j).K_eq_column i).trans_le hk
  have he : (c.factorL j * X).row i = Xᵀ *ᵥ (c.factorL j)ᵀ *ᵥ e := by
    rw [mulVec_mulVec,← transpose_mul]
    simp [e,mulVec_single,Matrix.row,Matrix.col]
  rw [he,sq]
  exact (hX _).trans (mul_le_mul_of_nonneg_left ((c.factorL_transpose j hj _).trans
    (mul_le_mul_of_nonneg_left hd (c.pos j hj).le)) hL)

end Slicing.Manuscript.MatrixDrop.Insertions
end
end

@[expose] public section

/-! # §9.1, pp. 23–24. Fixed projections and the two Frobenius bounds

The projection is taken onto the span of the selected rows. Coordinate
matrices of the projections act on the same Euclidean spaces as the joint
lifts in §4. -/
noncomputable section
namespace Slicing.Paper.Correction
open Matrix Finset Slicing.Manuscript.MatrixDrop Lift
open Slicing.Manuscript.MatrixDrop.Insertions (frobSq)
open scoped RealInnerProductSpace
variable {m n k N : ℕ}

def proj (p : Submodule ℝ (X m)) : Mat m :=
  toEuclideanLin.symm p.starProjection.toLinearMap

theorem proj_apply (p : Submodule ℝ (X m)) (x : Fin m → ℝ) :
    WithLp.toLp 2 (proj p *ᵥ x) = p.starProjection (WithLp.toLp 2 x) := by
  change toEuclideanLin (proj p) (WithLp.toLp 2 x) = _
  rw [proj,LinearEquiv.apply_symm_apply]
  rfl

theorem sq_lp (x : Fin m → ℝ) : ‖WithLp.toLp 2 x‖^2 = normSq x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [normSq,dotProduct,sq]

theorem proj_le (p : Submodule ℝ (X m)) (x : Fin m → ℝ) :
    normSq (proj p *ᵥ x) ≤ normSq x := by
  rw [← sq_lp,proj_apply,← sq_lp]
  exact pow_le_pow_left₀ (norm_nonneg _) (p.norm_starProjection_apply_le _) 2

theorem proj_trace (p : Submodule ℝ (X m)) :
    (proj p).trace = (Module.finrank ℝ p : ℝ) := by
  have hp : LinearMap.IsProj p p.starProjection.toLinearMap :=
    ⟨p.starProjection_apply_mem,fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  have ht := hp.trace
  have he : p.starProjection.toLinearMap = toEuclideanLin (proj p) :=
    (toEuclideanLin.apply_symm_apply _).symm
  rw [he,LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin m) ℝ).toBasis,
    toEuclideanLin_eq_toLin_orthonormal,LinearMap.toMatrix_toLin] at ht
  exact ht

theorem dot_lp (x y : Fin m → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = y ⬝ᵥ x := by
  simp [PiLp.inner_apply,dotProduct]

theorem proj_col (p : Submodule ℝ (X m)) (i : Fin m) :
    normSq ((proj p).col i) = proj p i i := by
  let x : X m := WithLp.toLp 2 (Pi.single i 1 : Fin m → ℝ)
  have he : p.starProjection x = WithLp.toLp 2 ((proj p).col i) := by
    unfold x
    rw [← proj_apply]
    simp [mulVec_single]
  have hz := Submodule.starProjection_inner_eq_zero x _ (p.starProjection_apply_mem x)
  rw [inner_sub_left,he,real_inner_self_eq_norm_sq,sq_lp] at hz
  unfold x at hz
  rw [dot_lp,dotProduct_single] at hz
  simpa [Matrix.col] using (sub_eq_zero.mp hz).symm

theorem proj_frob (p : Submodule ℝ (X m)) :
    frobSq (proj p) = (Module.finrank ℝ p : ℝ) := by
  rw [← proj_trace,frobSq]
  simp_rw [proj_col]
  rfl

theorem composed_frob (p : Submodule ℝ (X m)) (A : Rows n m) {r : ℝ}
    (ha : ∀ x, normSq (A *ᵥ x) ≤ r*normSq x) :
    frobSq (A * proj p) ≤ r * Module.finrank ℝ p := by
  rw [← proj_frob,frobSq,frobSq,mul_sum]
  exact sum_le_sum fun i _ => ha ((proj p).col i)

variable {κ : Type*}

def rowSpace (I : Finset κ) (A : κ → Fin m → ℝ) : Submodule ℝ (X m) :=
  Submodule.span ℝ ((fun j => WithLp.toLp 2 (A j)) '' (I : Set κ))

theorem rowSpace_dim (I : Finset κ) (A : κ → Fin m → ℝ) :
    Module.finrank ℝ (rowSpace I A) ≤ I.card := by
  classical
  unfold rowSpace
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card (R := ℝ) _).trans card_image_le

theorem proj_row (I : Finset κ) (A : κ → Fin m → ℝ) {j : κ} (hj : j ∈ I)
    (x : Fin m → ℝ) :
    A j ⬝ᵥ (proj (rowSpace I A) *ᵥ x) = A j ⬝ᵥ x := by
  have hj' : WithLp.toLp 2 (A j) ∈ rowSpace I A :=
    Submodule.subset_span ⟨j,hj,rfl⟩
  have hz := Submodule.starProjection_inner_eq_zero (WithLp.toLp 2 x) _ hj'
  rw [inner_sub_left,← proj_apply,dot_lp,dot_lp] at hz
  exact (sub_eq_zero.mp hz).symm

theorem proj_row_zero (I : Finset κ) (A : κ → Fin m → ℝ) {j : κ} (hj : j ∈ I)
    (x : Fin m → ℝ) (hx : proj (rowSpace I A) *ᵥ x = 0) :
    A j ⬝ᵥ x = 0 := by rw [← proj_row I A hj,hx,dotProduct_zero]

namespace Frozen
variable (f : Frozen k m n N) (p : ℕ → Submodule ℝ (X (n+k)))

theorem frob_fixed :
    (∑ j ∈ range (N+1), frobSq (f.block j * proj (p j))) ≤
      ∑ j ∈ range (N+1), f.h j * (Module.finrank ℝ (p j) : ℝ) := by
  refine sum_le_sum fun j hj => ?_
  have hr := Nat.le_of_lt_succ (mem_range.mp hj)
  exact composed_frob _ _ (eq56_op f.D _ (f.P_psd j hr) (f.hp j hr).le (f.P_le_one j))

theorem frob_fixed_D :
    (∑ j ∈ range (N+1), frobSq (f.D * f.block j * proj (p j))) ≤
      20 * ∑ j ∈ range (N+1), (Module.finrank ℝ (p j) : ℝ) := by
  rw [mul_sum]
  refine sum_le_sum fun j hj => composed_frob _ _ (fun x => ?_)
  rw [← mulVec_mulVec]
  exact f.eq56_D j (Nat.le_of_lt_succ (mem_range.mp hj)) x

theorem proj_column (i : Fin n) (ht : f.test i ≤ 1) :
    normSq (∑ j ∈ range (N+1), f.D *ᵥ (f.block j *ᵥ
      (proj (p j) *ᵥ (f.columns j).col i))) ≤ 21 :=
  f.combined_test i ht (fun j => proj (p j)) (fun _ _ => proj_le _)

theorem proj_direct (w : ℕ → Fin (n+k) → ℝ) :
    normSq (∑ j ∈ range (N+1), f.block j *ᵥ (proj (p j) *ᵥ w j)) ≤
      ∑ j ∈ range (N+1), f.h j * normSq (w j) := by
  refine (f.eq57 (fun j => proj (p j) *ᵥ w j)).trans (sum_le_sum fun j hj => ?_)
  exact mul_le_mul_of_nonneg_left (proj_le _ _) (f.hp j (Nat.le_of_lt_succ (mem_range.mp hj))).le

theorem proj_direct_D (w : ℕ → Fin (n+k) → ℝ) :
    normSq (f.D *ᵥ ∑ j ∈ range (N+1), f.block j *ᵥ (proj (p j) *ᵥ w j)) ≤
      21 * ∑ j ∈ range (N+1), normSq (w j) := by
  refine (f.eq57_D (fun j => proj (p j) *ᵥ w j)).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => proj_le _ _) (by norm_num)

variable (I : Finset κ) (A : κ → Fin n → ℝ) (j : ℕ)

def fixed := rowSpace I (fun i => A i ᵥ* f.block j)

theorem fixed_dim : Module.finrank ℝ (f.fixed I A j) ≤ I.card := rowSpace_dim _ _

theorem fixed_match (hj : j ≤ N) {i : κ} (hi : i ∈ I) (ξ : Fin n → ℝ) :
    A i ⬝ᵥ (f.block j *ᵥ (proj (f.fixed I A j) *ᵥ (f.columns j *ᵥ ξ))) =
      A i ⬝ᵥ (f.P j *ᵥ ξ) := by
  rw [dotProduct_mulVec,fixed,proj_row I (fun t => A t ᵥ* f.block j) hi,← dotProduct_mulVec,
    mulVec_mulVec,f.maps j hj]

theorem variable_zero {i : κ} (hi : i ∈ I) (x : Fin (n+k) → ℝ)
    (hx : proj (f.fixed I A j) *ᵥ x = 0) :
    A i ⬝ᵥ (f.block j *ᵥ x) = 0 := by
  rw [dotProduct_mulVec]
  exact proj_row_zero I _ hi x hx

end Frozen
end Slicing.Paper.Correction
end
end

@[expose] public section

/-! # §9.1. The power of L in (56) -/
noncomputable section
namespace Slicing.Paper.Correction.Frozen
open Finset Matrix OrderData Slicing.Manuscript.MatrixDrop
variable {k m n J N : ℕ} (f : Frozen k m n J) (o : OrderData N n k)
    (g : ℕ → o.Component) {D : ℝ}

theorem price_height (hD : 1 < D) (hm : o.M ≤ T N) (hr : f.ρ = o.p/L N^14)
    (hs : ∀ i ≤ J, f.h i ≤ eta N D^2 / (o.p*F (o.component (g i)))) :
    ∀ i ≤ J, f.ρ*f.h i ≤ 1/L N^12 := by
  intro i hi
  have hp := o.pp
  have hl := o.lp
  have hf := F_pos (o.component (g i))
  have ht : T N ^ 2 ≤ L N :=
    (pow_le_pow_right₀ o.tg (by decide : 2 ≤ 3)).trans o.log_cube
  have h₁ := (o.component_inv hm (g i)).trans
    ((mul_le_mul_of_nonneg_left ht hl.le).trans_eq (sq _).symm)
  have h₂ := (mul_le_of_le_one_left (one_div_pos.mpr hf).le (LiftEnergy.eta_range o hD).2).trans h₁
  refine (mul_le_mul_of_nonneg_left (hs i hi) f.hρ.le).trans ?_
  rw [hr]
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right h₂
    (by positivity : 0 ≤ L N^14)).trans_eq ?_)
  · field_simp
  · field_simp

theorem eq56_full (hD : 1 < D) (hm : o.M ≤ T N) (hr : f.ρ = o.p/L N^14)
    (hs : ∀ i ≤ J, f.h i ≤ eta N D^2 / (o.p*F (o.component (g i))))
    (ht : ∀ i, f.test i ≤ 1) (j : ℕ) (hj : j ≤ J) :
    (∀ x, normSq (f.block j *ᵥ x) ≤ f.h j * normSq x) ∧
    (∀ i, normSq ((f.block j).row i) ≤ f.h j ^ 2) ∧
    (∀ x, normSq (f.D *ᵥ (f.block j *ᵥ x)) ≤ 20 * normSq x) ∧
    (∀ x, normSq (f.prior j *ᵥ (f.block j *ᵥ x)) ≤ f.ρ * f.h j * normSq x) ∧
    f.ρ * f.h j ≤ 1/L N^12 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := f.eq56 j hj (fun i => f.diag_of_test i (ht i) j hj)
  exact ⟨h₁,h₂,h₃,h₄,f.price_height o g hD hm hr hs j hj⟩

end Slicing.Paper.Correction.Frozen
end
end

@[expose] public section

/-! # §9.1. Correction maps from cumulative row lists

Rows outside a given list are padded with zeros. The Gram monotonicity
in the frozen construction follows from inclusion of the lists. The
scaled matrix is formed before deleting coordinates, then restricted
along the specified inclusion. -/
noncomputable section
namespace Slicing.Paper.Correction
open Matrix Finset Slicing.Manuscript.MatrixDrop OrderData
variable {m n k N J : ℕ}

def mask (A : Fin k → Fin n → ℝ) (I : Finset (Fin k)) : Rows k n :=
  Matrix.of fun j i => if j ∈ I then A j i else 0

theorem mask_gram (A : Fin k → Fin n → ℝ) {I K : Finset (Fin k)} (hi : I ⊆ K) :
    gram (mask A K) - gram (mask A I) = gram (mask A (K \ I)) := by
  ext i j
  simp only [Slicing.Manuscript.MatrixDrop.gram,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,mask,
    Matrix.of_apply,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a ∈ I
  · simp [h,hi h]
  · simp [h]

structure Chain (o : OrderData N n k) (m J : ℕ) where
  incl : Fin n ↪ Fin m
  original : Fin k → Fin m → ℝ
  B : ℕ → Finset (Fin k)
  h : ℕ → ℝ
  hp : ∀ j ≤ J, 0 < h j
  inc : ∀ j < J, h j ≤ h (j+1) ∧ h (j+1) ≤ 2 * h j
  dyad : ∀ j, j+2 < J → 2 * h (j+1) ≤ h (j+3)
  empty : B 0 = ∅
  nested : ∀ j < J, B j ⊆ B (j+1)

namespace Chain
variable {o : OrderData N n k} (s : Chain o m J) (D : ℝ)

def A (j : Fin k) (i : Fin n) := s.original j (s.incl i)

def raw : Rows k m := mask (fun j i => s.original j i / Real.sqrt (o.uSq D j)) o.C

def freeze : Frozen k m n J where
  D₀ := s.raw D
  incl := s.incl
  A j := mask s.A (s.B j)
  h := s.h
  ρ := o.p / L N^14
  hρ := div_pos o.pp (pow_pos o.lp _)
  hp := s.hp
  inc := s.inc
  dyad := s.dyad
  nested j hj := by rw [mask_gram _ (s.nested j hj)]; exact gram_psd _
  empty := by ext i j; simp [mask,s.empty]

def preceding : ℕ → Finset (Fin k)
  | 0 => ∅
  | j+1 => s.B j

def selected (falls : Finset (Fin k)) (j : ℕ) :=
  (o.heavy ∪ falls) \ s.preceding j

def fixed (falls : Finset (Fin k)) (j : ℕ) :=
  (s.freeze D).fixed (s.selected falls j) s.A j

theorem scaled (j : Fin k) (hj : j ∈ o.C) (i : Fin n) :
    (s.freeze D).D j i = s.A j i / Real.sqrt (o.uSq D j) := by
  change (s.raw D * inclusion s.incl) j i = _
  simp [raw,mask,inclusion,Matrix.mul_apply,hj,A]

theorem scaled_out (j : Fin k) (hj : j ∉ o.C) (i : Fin n) :
    (s.freeze D).D j i = 0 := by
  change (s.raw D * inclusion s.incl) j i = _
  simp [raw,mask,Matrix.mul_apply,hj]

theorem prior (i : ℕ) :
    (s.freeze D).prior i = mask s.A (s.preceding i) := by
  cases i with
  | zero => ext a b; simp [Frozen.prior,preceding,mask]
  | succ i => rfl

theorem prior_row {i : ℕ} {j : Fin k} (hj : j ∈ s.preceding i) :
    (s.freeze D).prior i j = s.A j := by
  rw [s.prior D]
  funext l
  simp [mask,hj]

variable (falls : Finset (Fin k))

theorem fixed_dim (i : ℕ) :
    Module.finrank ℝ (s.fixed D falls i) ≤ (s.selected falls i).card :=
  (s.freeze D).fixed_dim _ _ _

theorem zero_or_prior (w : ℕ → Fin (n+k) → ℝ)
    (hw : ∀ i ≤ J, proj (s.fixed D falls i) *ᵥ w i = 0)
    (i : ℕ) (hi : i ≤ J) (j : Fin k) (hj : j ∈ o.heavy) :
    s.A j ⬝ᵥ ((s.freeze D).block i *ᵥ w i) = 0 ∨ (s.freeze D).prior i j = s.A j := by
  by_cases hp : j ∈ s.preceding i
  · exact Or.inr (s.prior_row D hp)
  exact Or.inl ((s.freeze D).variable_zero (s.selected falls i) s.A i
    (mem_sdiff.mpr ⟨mem_union_left _ hj,hp⟩) _ (hw i hi))

theorem match_or_prior (ξ : Fin n → ℝ) (i : ℕ) (hi : i ≤ J) (j : Fin k)
    (hj : j ∈ o.heavy ∪ falls) :
    s.A j ⬝ᵥ ((s.freeze D).block i *ᵥ
      (proj (s.fixed D falls i) *ᵥ ((s.freeze D).columns i *ᵥ ξ))) =
      s.A j ⬝ᵥ ((s.freeze D).P i *ᵥ ξ) ∨ (s.freeze D).prior i j = s.A j := by
  by_cases hp : j ∈ s.preceding i
  · exact Or.inr (s.prior_row D hp)
  exact Or.inl ((s.freeze D).fixed_match (s.selected falls i) s.A i hi
    (mem_sdiff.mpr ⟨hj,hp⟩) ξ)

theorem price_height (g : ℕ → o.Component) (hD : 1 < D) (hm : o.M ≤ T N)
    (hs : ∀ i ≤ J, s.h i ≤ eta N D^2 / (o.p*F (o.component (g i)))) :
    ∀ i ≤ J, (s.freeze D).ρ * (s.freeze D).h i ≤ 1/L N^12 :=
  (s.freeze D).price_height o g hD hm rfl hs

end Chain
end Slicing.Paper.Correction
end
end

@[expose] public section

/-! # §7 and §9.1. The dyadic correction heights

Index 0 is the initial block. The next r+1 blocks run upwards from
the smallest dyadic v at least 1/√(aL) to 1. The remaining blocks run
downwards in F from 1 to the last scale in §2. -/
noncomputable section
namespace Slicing.Paper.Correction
open Finset OrderData
variable {m n k N : ℕ} {o : OrderData N n k}

structure Dyadic (o : OrderData N n k) where
  r : ℕ
  start : F r / 2 < 1 / Real.sqrt (o.a * L N)
  cover : 1 / Real.sqrt (o.a * L N) ≤ F r

namespace Dyadic
theorem exists_order (o : OrderData N n k) (ha : 1 / L N ≤ o.a) : Nonempty (Dyadic o) := by
  have hx : 1 ≤ Real.sqrt (o.a * L N) := Real.le_sqrt_of_sq_le
    (by simpa using (div_le_iff₀ o.lp).mp ha)
  obtain ⟨r,hr,_⟩ := F_unique (one_div_pos.mpr (zero_lt_one.trans_le hx))
    (one_div_le_one_div_of_le zero_lt_one hx |>.trans (by norm_num))
  exact ⟨⟨r,hr.1,hr.2⟩⟩

variable (d : Dyadic o)
def last := d.r + 1 + o.scales.card
def multiplier : ℕ → ℝ
  | 0 => 1 / Real.sqrt (o.a * L N)
  | j+1 => if j ≤ d.r then F (d.r-j) else 1 / F (j-(d.r+1))
def height (D : ℝ) (i : ℕ) := eta N D^2 * d.multiplier i / o.p
def group (i : ℕ) : o.Component := ⟨min (i-(d.r+1)) o.scales.card,
  Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem heavy_index (ha : o.a ≤ 1) : d.r ∈ o.scales := by
  have hl := o.lp
  have hh := o.ap
  have he : Real.sqrt (o.a * L N) ≤ L N :=
    Real.sqrt_le_iff.mpr ⟨hl.le,(mul_le_of_le_one_left hl.le ha).trans
      (le_self_pow₀ o.hl (by decide))⟩
  exact o.mem_scales.mpr (o.fend_le.trans
    ((one_div_le_one_div_of_le (by positivity) he).trans d.cover))

theorem count (ha : o.a ≤ 1) (hm : o.M ≤ T N) :
    ((d.last+1:ℕ):ℝ) ≤ 11 * T N := by
  have hi := d.heavy_index ha
  rw [scales,mem_range] at hi
  have hl : d.r + 1 ≤ o.scales.card := by rw [scales,card_range]; omega
  have hl' : (d.r:ℝ) + 1 ≤ (o.scales.card:ℝ) := by exact_mod_cast hl
  rw [last]
  push_cast
  linarith only [hl',o.scale_count hm,o.tg]

theorem pos (i : ℕ) : 0 < d.multiplier i := by
  cases i with
  | zero => exact one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos o.ap o.lp))
  | succ j =>
    rw [multiplier]
    split
    · exact F_pos _
    exact one_div_pos.mpr (F_pos _)

theorem junction : d.multiplier (d.r+2) = d.multiplier (d.r+1) := by
  simp [multiplier,F]

theorem twice (j : ℕ) (hj : j ≠ d.r) :
    d.multiplier (j+2) = 2*d.multiplier (j+1) := by
  rcases lt_or_gt_of_ne hj with h|h
  · rw [multiplier,multiplier,ite_eq_left (show j+1 ≤ d.r by omega),ite_eq_left h.le,
      show d.r-j = d.r-(j+1)+1 by omega,F_succ]
    ring
  · rw [multiplier,multiplier,ite_eq_right (show ¬j+1 ≤ d.r by omega),
      ite_eq_right (not_le.mpr h),show j+1-(d.r+1) = j-(d.r+1)+1 by omega,F_succ]
    ring

theorem spacing (j : ℕ) :
    d.multiplier j ≤ d.multiplier (j+1) ∧ d.multiplier (j+1) ≤ 2*d.multiplier j := by
  cases j with
  | zero =>
    simp only [multiplier,Nat.zero_le,ite_true,Nat.sub_zero]
    exact ⟨d.cover,by linarith only [d.start]⟩
  | succ j =>
    by_cases he : j = d.r
    · subst j
      rw [d.junction]
      exact ⟨le_rfl,by linarith only [d.pos (d.r+1)]⟩
    rw [d.twice j he]
    exact ⟨by linarith only [d.pos (j+1)],le_rfl⟩

theorem two_steps (j : ℕ) : 2*d.multiplier (j+1) ≤ d.multiplier (j+3) := by
  by_cases he : j = d.r
  · subst j
    rw [d.twice (d.r+1) (by omega),d.junction]
  rw [← d.twice j he]
  exact (d.spacing (j+2)).1

theorem group_index (i : ℕ) (hi : i ≤ d.last) :
    o.component (d.group i) = i - (d.r+2) := by
  change min (i-(d.r+1)) o.scales.card - 1 = _
  rw [min_eq_left (show i - (d.r+1) ≤ o.scales.card by unfold last at hi; omega)]
  omega

theorem group_height (D : ℝ) (i : ℕ) (hi : i ≤ d.last) :
    d.height D i ≤ eta N D^2 / (o.p * F (o.component (d.group i))) := by
  have hm : d.multiplier i ≤ 1 / F (o.component (d.group i)) := by
    rw [d.group_index i hi]
    cases i with
    | zero => simpa [multiplier,F] using d.cover.trans (F_le_one d.r)
    | succ j =>
      rw [multiplier]
      split
      next hj =>
        rw [Nat.sub_eq_zero_of_le (show j+1 ≤ d.r+2 by omega)]
        simpa [F] using F_le_one (d.r-j)
      next =>
        rw [show j+1-(d.r+2) = j-(d.r+1) by omega]
  rw [height]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) o.pp.le).trans_eq ?_
  ring

variable (D : ℝ)

theorem height_pos (hD : 1 < D) (i : ℕ) : 0 < d.height D i :=
  div_pos (mul_pos (sq_pos_of_pos (eta_pos (by linarith only [o.ht]) hD)) (d.pos i)) o.pp

theorem height_inc (i : ℕ) :
    d.height D i ≤ d.height D (i+1) ∧ d.height D (i+1) ≤ 2 * d.height D i := by
  have hle {x y : ℝ} (h : x ≤ y) :
      eta N D^2*x/o.p ≤ eta N D^2*y/o.p :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _)) o.pp.le
  exact ⟨hle (d.spacing i).1, (hle (d.spacing i).2).trans_eq (by unfold height; ring)⟩

theorem height_dyad (j : ℕ) : 2*d.height D (j+1) ≤ d.height D (j+3) := by
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (d.two_steps j) (sq_nonneg (eta N D))) o.pp.le)
  unfold height
  ring

end Dyadic
end Slicing.Paper.Correction
end
end

@[expose] public section

/-! # §7. Cumulative lists and the two runs of correction matrices -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset OrderData Matrix Slicing.Manuscript.MatrixDrop
variable {m n k N : ℕ} {o : OrderData N n k} (d : Dyadic o)

def cumulative : ℕ → Finset (Fin k)
  | 0 => ∅
  | j+1 => if j ≤ d.r then o.heavy.filter fun i => min 1 (o.q i/o.a) ≤ F (d.r-j)
    else o.heavy ∪ ((o.Bplus \ o.heavy).filter fun i => F (j-(d.r+1))/2 < o.Fhat i)

theorem heavy_in {j : ℕ} (hj : d.r ≤ j) : o.heavy ⊆ d.cumulative (j+1) := by
  rw [cumulative]
  split
  · intro i hi
    rw [Nat.sub_eq_zero_of_le hj]
    exact mem_filter.mpr ⟨hi,by simpa only [F,pow_zero] using min_le_left (1:ℝ) (o.q i/o.a)⟩
  exact subset_union_left

theorem cumulative_mono (i : ℕ) : d.cumulative i ⊆ d.cumulative (i+1) := by
  cases i with
  | zero => exact empty_subset _
  | succ j =>
    by_cases hj : j ≤ d.r
    · rw [cumulative,ite_eq_left hj]
      by_cases hs : j+1 ≤ d.r
      · rw [cumulative,ite_eq_left hs]
        exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
          (mem_filter.mp hx).2.trans (F_anti (by omega))⟩
      exact (filter_subset _ _).trans (d.heavy_in (by omega))
    rw [cumulative,cumulative,ite_eq_right hj,ite_eq_right (show ¬j+1 ≤ d.r by omega)]
    refine union_subset_union (Subset.refl _) (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (F_anti (by omega)) (by norm_num))
      (mem_filter.mp hx).2

theorem cumulative_last : d.cumulative d.last = o.Bplus := by
  have hl : d.last = (d.r + 1 + o.lastScale) + 1 := by simp [last,scales,add_assoc]
  rw [hl,cumulative,ite_eq_right (show ¬d.r + 1 + o.lastScale ≤ d.r by omega),
    Nat.add_sub_cancel_left]
  apply Subset.antisymm
  · exact union_subset ((filter_subset _ _).trans o.B_subset_Bplus)
      ((filter_subset _ _).trans sdiff_subset)
  intro i hi
  by_cases hh : i ∈ o.heavy
  · exact mem_union_left _ hh
  obtain ⟨hr,hf⟩ := mem_filter.mp hi
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,hh⟩,
    o.last_interval.1.trans_le (hf.trans (le_min (o.nonheavy_f hr hh).le (le_max_left _ _)))⟩)

variable {D : ℝ}

def chain (hD : 1 < D) (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ) :
    Chain o m d.last where
  incl := incl
  original := A₀
  B := d.cumulative
  h := d.height D
  hp j _ := d.height_pos D hD j
  inc j _ := d.height_inc D j
  dyad j _ := d.height_dyad D j
  empty := rfl
  nested j _ := d.cumulative_mono j

theorem full (hD : 1 < D) (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)
    (hm : o.M ≤ T N)
    (ht : ∀ i, ((d.chain hD incl A₀).freeze D).test i ≤ 1) :
    let f := (d.chain hD incl A₀).freeze D
    (∀ j ≤ d.last, (∀ x, normSq (f.block j *ᵥ x) ≤
      d.height D j * normSq x) ∧
      (∀ i, normSq ((f.block j).row i) ≤ d.height D j ^ 2) ∧
      (∀ x, normSq (f.D *ᵥ (f.block j *ᵥ x)) ≤
        20 * normSq x) ∧
      (∀ x, normSq (f.prior j *ᵥ (f.block j *ᵥ x)) ≤
        f.ρ * d.height D j * normSq x) ∧
      f.ρ * d.height D j ≤ 1/L N^12) := by
  intro f j hj
  exact f.eq56_full o d.group hD hm rfl (d.group_height D) ht j hj

end Slicing.Paper.Correction.Dyadic
end
end
