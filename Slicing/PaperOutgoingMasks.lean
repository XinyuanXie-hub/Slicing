module

public import Slicing.PaperOutgoingLipschitz
public import Slicing.PaperEq21
public import Slicing.PaperMotionNear
public import Mathlib.MeasureTheory.Integral.Average

@[expose] public section

/-! # §3, p. 6. The budget recurrence (15) and the zero-gap estimate (16)

The test space is that of the outgoing logarithmic data. In particular
the outgoing least allowance is independent of the new budget. -/
noncomputable section
namespace Slicing.Paper
open Finset
variable {n m k : ℕ} {ι : Type*} {s : MaxInput n m k ι}
  {w : Move s.data} {d : LogData m k}

namespace Corrections
variable (r : Corrections s w d) (o : OrderData n m k) (D C : ℝ)

/-- The terms added to both half-budgets in (15). -/
def increment :=
  (C*s.d.a + s.iota)*s.q.B + C*T n^(-varsigma n D)*(s.Qs o/T n + s.Hs o/L n) + r.err C

def Cs := 1/2*s.joint + r.increment o D C - d.betaPlus
def nextB := 1/2*s.q.B + r.increment o D C

theorem eq15 :
    r.Cs o D C = 1/2*s.joint + (C*s.d.a + s.iota)*s.q.B +
        C*T n^(-varsigma n D)*(s.Qs o/T n + s.Hs o/L n) + r.err C - d.betaPlus := by
  rw [Cs,increment]
  ring

theorem increment_nn (hC : 0 ≤ C) (ha : 0 ≤ s.d.a) :
    0 ≤ r.increment o D C := by
  have hq : 0 ≤ o.Q := sum_nonneg fun _ hj => (o.q_pos hj).le
  have hh : 0 ≤ o.H := sum_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _)
  have hQ : 0 ≤ s.Qs o := by rw [MaxInput.Qs]; split <;> first | assumption | exact le_rfl
  have hH : 0 ≤ s.Hs o := by rw [MaxInput.Hs]; split <;> first | assumption | exact le_rfl
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have hi := s.iota_nonneg
  have hb := s.q.bn
  rw [increment]
  exact add_nonneg (by positivity) (r.err_nn C)

theorem half (hC : 0 ≤ C) (ha : 0 ≤ s.d.a) : s.q.B ≤ 2*r.nextB o D C := by
  rw [nextB]
  linarith only [r.increment_nn o D C hC ha]

theorem product (hC : 0 ≤ C) (ha : 0 ≤ s.d.a) :
    s.q.p*s.q.B ≤ (2*s.q.p)*r.nextB o D C := by
  rw [mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (r.half o D C hC ha) s.q.pp.le

/-- The outgoing test is varied only after all data in (15) have been fixed. -/
def Eq16 (c : ℝ) : Prop :=
  ∀ t : d.Test, t.gap = 0 →
    c*w.stepTerms + c*(if s.late then 1 else 0)*s.d.a*s.d.p*t.N ≤ r.Cs o D C

theorem eq16_early (h : s.q.now < s.q.lateStart) (c : ℝ) :
    r.Eq16 o D C c ↔ c*s.d.a*w.E ≤ r.Cs o D C := by
  have hl : s.late = false := by simp [MaxInput.late,not_le.mpr h]
  simp only [Eq16,w.terms_early h,hl,Bool.false_eq_true,ite_false,
    mul_zero,zero_mul,add_zero,← mul_assoc]
  obtain ⟨t,ht⟩ := d.zero_test
  exact ⟨fun he => he t ht,fun he _ _ => he⟩

variable {D C o} {c : ℝ}

theorem Eq16.terms {r : Corrections s w d} (h : r.Eq16 o D C c) (hc : 0 ≤ c)
    (ha : 0 ≤ s.d.a) : c*w.stepTerms ≤ r.Cs o D C := by
  obtain ⟨t,ht⟩ := d.zero_test
  have hp := s.d.p_pos
  have hn := t.nn
  refine le_trans (le_add_of_nonneg_right ?_) (h t ht)
  split <;> positivity

theorem Eq16.output {r : Corrections s w d} (h : r.Eq16 o D C c) (hc : 0 ≤ c)
    (ha : 0 ≤ s.d.a) (hp : 0 ≤ s.cp) (hb : s.HasBudget) :
    d.betaPlus ≤ r.nextB o D C := by
  have hh := (mul_nonneg hc (w.terms_nn ha hp)).trans (h.terms hc ha)
  rw [Cs] at hh
  rw [nextB]
  linarith only [hh,s.joint_le hb]

end Corrections
end Slicing.Paper
end
end

@[expose] public section

/-! # §§9–10. Reduction of all outgoing tests to the surviving coordinates

The signs and the functional are fixed here. Projection preserves every
outgoing row evaluation. The difference of the two gaps is exactly the
quadratic price on the discarded coordinates, including the trace. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Frame
open Manuscript.Transfer (project proj_abs)
variable {N n k : ℕ}

namespace Outgoing
variable (J : Finset (Fin n))

def mask : Cov n := diagonal (fun i => if i ∈ J then 0 else 1)
def trim (S : Cov n) := mask J * S * mask J

theorem trim_psd {S : Cov n} (hs : S.PosSemidef) : (trim J S).PosSemidef := by
  have hm : (mask J)ᴴ = mask J := isHermitian_diagonal _
  simpa only [hm,trim] using hs.conjTranspose_mul_mul_same (mask J)

theorem trim_apply (S : Cov n) (i l : Fin n) :
    trim J S i l = if i ∈ J ∨ l ∈ J then 0 else S i l := by
  rw [trim,mask,mul_diagonal,diagonal_mul]
  by_cases hi : i ∈ J <;> by_cases hl : l ∈ J <;> simp [hi,hl]

theorem trim_quad (S : Cov n) {v : Fin n → ℝ} (hv : ∀ i ∈ J, v i = 0) :
    quad (trim J S) v = quad S v := by
  simp only [quad,mulVec,dotProduct]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · rw [hv i hi,zero_mul,zero_mul]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [trim_apply]
  by_cases hl : l ∈ J
  · simp [hv l hl]
  · simp [hi,hl]

theorem dot_project (D : Fin n → ℝ) {v : Fin n → ℝ} (hv : ∀ i ∈ J, v i = 0) :
    v ⬝ᵥ project J D = v ⬝ᵥ D := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · rw [hv i hi,zero_mul,zero_mul]
  · simp [project,hi]

theorem trace_split (S : Cov n) :
    S.trace = (trim J S).trace + ∑ i ∈ J, S i i := by
  simp only [trace,diag_apply,trim_apply,or_self]
  rw [← sum_sdiff (subset_univ J) (f := fun i => S i i)]
  congr 1
  rw [← sum_subset (sdiff_subset : univ \ J ⊆ univ)
    (f := fun i => if i ∈ J then 0 else S i i) (by
      intro i _ hi
      have hi' : i ∈ J := by simpa using hi
      simp [hi'])]
  exact sum_congr rfl (fun i hi => by simp [(mem_sdiff.mp hi).2])

theorem norm_split (D : Fin n → ℝ) :
    (∑ i, (D i)^2) = (∑ i, (project J D i)^2) + ∑ i ∈ J, (D i)^2 := by
  rw [← sum_sdiff (subset_univ J) (f := fun i => D i^2)]
  congr 1
  rw [← sum_subset (sdiff_subset : univ \ J ⊆ univ) (f := fun i => (project J D i)^2) (by
    intro i _ hi
    have hi' : i ∈ J := by simpa using hi
    simp [project,hi'])]
  exact sum_congr rfl (fun i hi => by simp [project,(mem_sdiff.mp hi).2])

end Outgoing

namespace LogData.Test
open Outgoing
variable {d : LogData n k} (t : d.Test) (J : Finset (Fin n))

def Free : Prop := (∀ i ∈ J, t.D i = 0) ∧ ∀ i ∈ J, t.S i i = 0

def projectTo : d.Test := by
  refine ⟨project J t.D,trim J t.S,?_,trim_psd J t.ok.2.1,?_⟩
  · rw [pi_norm_le_iff_of_nonneg d.r_nn]
    intro i
    rw [Real.norm_eq_abs]
    exact (proj_abs J t.D i).trans (by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans t.ok.1)
  · intro i
    rw [trim_apply]
    split
    · exact d.test.cap_nn
    · exact t.ok.2.2 _

theorem projected_free : (t.projectTo J).Free J := by
  constructor <;> intro i hi <;> simp [projectTo,project,trim_apply,hi]

theorem N_split : t.N = (t.projectTo J).N + ∑ i ∈ J, ((t.D i)^2+t.S i i) := by
  simp only [N,projectTo,sum_add_distrib]
  rw [norm_split J t.D,trace_split J t.S]
  ring

theorem gap_split (hv : ∀ j i, i ∈ J → d.v j i = 0)
    (hA : ∀ D, d.A (project J D) = d.A D) :
    t.gap = (t.projectTo J).gap +
      d.a*d.p*(∑ i ∈ J, (t.D i)^2) + d.p*(∑ i ∈ J, t.S i i) := by
  have hf : d.Fx (project J t.D) (trim J t.S) = d.Fx t.D t.S := by
    apply sum_congr rfl
    intro j _
    rw [dot_project J _ (hv j),trim_quad J _ (hv j)]
  simp only [gap,LogData.gap,projectTo,hf,hA]
  rw [norm_split J t.D,trace_split J t.S]
  ring

theorem zero_project (hv : ∀ j i, i ∈ J → d.v j i = 0)
    (hA : ∀ D, d.A (project J D) = d.A D) (ha : 0 < d.a) (hg : t.gap = 0) :
    (t.projectTo J).gap = 0 ∧ t.N = (t.projectTo J).N := by
  have hn : 0 ≤ ∑ i ∈ J, (t.D i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ ∑ i ∈ J, t.S i i := sum_nonneg fun _ _ => t.ok.2.1.diag_nonneg
  have hp := d.p_pos
  have hh := t.gap_split J hv hA
  have hz := (t.projectTo J).gap_nn
  have hx := mul_nonneg (mul_pos ha hp).le hn
  have hy := mul_nonneg hp.le ht
  refine ⟨by linarith only [hh,hg,hz,hx,hy],?_⟩
  have h₁ : ∑ i ∈ J, (t.D i)^2 = 0 :=
    (mul_eq_zero.mp (by linarith only [hh,hg,hz,hx,hy] :
      d.a*d.p*(∑ i ∈ J, (t.D i)^2) = 0)).resolve_left (mul_pos ha hp).ne'
  have h₂ : ∑ i ∈ J, t.S i i = 0 :=
    (mul_eq_zero.mp (by linarith only [hh,hg,hz,hx,hy] :
      d.p*(∑ i ∈ J, t.S i i) = 0)).resolve_left hp.ne'
  rw [t.N_split J,sum_add_distrib,h₁,h₂,add_zero,add_zero]

end LogData.Test

namespace Signing
variable {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} (u : Signing s w r) (o : OrderData N n k)
  (Y₀ : Finset (Fin k)) (Yb : Fin n → ℝ)

theorem linear63_trim (D : Fin n → ℝ) :
    u.linear63 o Y₀ Yb (project u.J D) = u.linear63 o Y₀ Yb D := by
  rw [u.linear63_apply _ _ _ (by intro i hi; simp [project,hi]),u.linear63_project]

/-- Equation (16) for all tests follows from its restriction to the free
coordinates. The same Yb, signing, and error supremum work throughout. -/
theorem eq16_of_free (d : LogData n k) (hv : ∀ j i, i ∈ u.J → d.v j i = 0)
    (ha : 0 < d.a) (R : Corrections s w (u.withLinear63 o Y₀ Yb d))
    (D C c : ℝ)
    (hf : ∀ t : (u.withLinear63 o Y₀ Yb d).Test, t.Free u.J → t.gap = 0 →
      c*w.stepTerms + c*(if s.late then 1 else 0)*s.d.a*s.d.p*t.N ≤ R.Cs o D C) :
    R.Eq16 o D C c := by
  intro t hg
  obtain ⟨hg',hn⟩ := t.zero_project u.J hv (u.linear63_trim o Y₀ Yb) ha hg
  rw [hn]
  exact hf _ (t.projected_free u.J) hg'

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §10. Comparison in the parent coordinates and insertion of the exceptions

The outgoing normals and scores are normalized by the same surviving
length. Consequently both logarithms in a row lose the same additive
term. This lemma applies to every supported outgoing test. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Frame
open Manuscript (massFree)
open Manuscript.Transfer (project)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {d : LogData n k}

namespace LogData.Test

theorem Free.quad_project {t : d.Test} {J : Finset (Fin n)} (ht : t.Free J)
    (v : Fin n → ℝ) : quad t.S (project J v) = quad t.S v := by
  obtain ⟨U,hU⟩ := factor t.ok.2.1
  have hu (i) (hi : i ∈ J) (l) : U i l = 0 := by
    have he := ht.2 i hi
    rw [← hU,gram_diag] at he
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp he l (mem_univ _))
  rw [← hU,gram_quad,gram_quad]
  refine sum_congr rfl fun l _ => congrArg (fun z : ℝ => z^2) ?_
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · simp [hu i hi l]
  · simp [project,hi]

def rowChange (t : d.Test) (j : Fin k) :=
  Real.log ((d.ell j + d.v j ⬝ᵥ t.D)^2 + quad t.S (d.v j) + d.ε^2) -
    Real.log ((d.ell j)^2+d.ε^2)

theorem insert_exceptional (t : d.Test) (hT : d.T = Real.log d.L) (ht : 1 ≤ d.T)
    (hΓ : d.Γ ≤ d.Λ^2) (hr : d.r ≤ d.T*d.Λ/d.p) (hΛ : 0 ≤ d.Λ) :
    d.Fx t.D t.S - d.Fxbase ≤ (∑ j ∈ univ \ d.E, t.rowChange j) +
      15*d.T*d.E.card + d.p/d.L^8*t.N := by
  have hh := d.eq21_sharp hT ht t.ok hΓ hr hΛ
  let f := fun j => Real.log ((d.ell j + d.v j ⬝ᵥ t.D)^2 +
    quad t.S (d.v j) + d.ε^2)
  let b := fun j => Real.log ((d.ell j)^2+d.ε^2)
  change (∑ j ∈ univ \ d.E, b j) + (∑ j ∈ d.E, f j) ≤
    d.Fxbase + 15*d.T*d.E.card + d.p/d.L^8*t.N at hh
  change (∑ j, f j) - d.Fxbase ≤ (∑ j ∈ univ \ d.E, (f j - b j)) + _ + _
  rw [← sum_sdiff (subset_univ d.E) (f := f),sum_sub_distrib]
  linarith only [hh]

end LogData.Test

namespace Signing
variable (u : Signing s w r)

/-- D and S are extended by zero on the signed coordinates.
The factor in the floor is the length of the remaining normal. -/
structure Normalized (u : Signing s w r) (d : LogData n k) : Prop where
  pos : ∀ j, 0 < massFree (s.d.v j) u.J
  row : ∀ j, project u.J (s.d.v j) = massFree (s.d.v j) u.J • d.v j
  score : ∀ j, u.after j = massFree (s.d.v j) u.J * d.ell j
  floor : d.ε = s.d.ε
  exception : d.E = u.exceptions

namespace Normalized
variable {u} (hn : u.Normalized d)
include hn

theorem off (j : Fin k) (i : Fin n) (hi : i ∈ u.J) : d.v j i = 0 := by
  have h := congrFun (hn.row j) i
  simp only [project,ite_eq_left hi,Pi.smul_apply,smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hn.pos j).ne'

theorem withLinear (o : OrderData N n k) (Y₀ : Finset (Fin k)) (Yb : Fin n → ℝ) :
    u.Normalized (u.withLinear63 o Y₀ Yb d) :=
  ⟨hn.pos,hn.row,hn.score,hn.floor,hn.exception⟩

theorem row_change (t : d.Test) (hf : t.Free u.J) (j : Fin k) :
    t.rowChange j = u.psiOut t j := by
  let a := massFree (s.d.v j) u.J
  have ha : 0 < a := hn.pos j
  have hD : s.d.v j ⬝ᵥ t.D = a*(d.v j ⬝ᵥ t.D) := by
    rw [dotProduct_comm,← Outgoing.dot_project u.J _ hf.1,hn.row,dotProduct_smul,
      smul_eq_mul,dotProduct_comm]
  have hS : quad t.S (s.d.v j) = a^2 * quad t.S (d.v j) := by
    rw [← hf.quad_project,hn.row,quad,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,
      smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
    rfl
  have hε : u.rowFloor j = a*d.ε := by rw [rowFloor,hn.floor,mul_comm]
  have hscore : u.after j = a*d.ell j := hn.score j
  have hp := d.eps_pos
  have hq := quad_nn t.ok.2.1 (d.v j)
  rw [psiOut,Zout,hscore,hD,hS,hε,← mul_add,mul_pow,mul_pow,mul_pow,
    ← mul_add,← mul_add,← mul_add,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),add_sub_add_left_eq_sub]
  rfl

theorem outgoing_bound (t : d.Test) (hf : t.Free u.J)
    (hT : d.T = Real.log d.L) (ht : 1 ≤ d.T)
    (hΓ : d.Γ ≤ d.Λ^2) (hr : d.r ≤ d.T*d.Λ/d.p) (hΛ : 0 ≤ d.Λ) :
    d.Fx t.D t.S - d.Fxbase ≤ (∑ j ∈ u.ordinary, u.psiOut t j) +
      15*d.T*d.E.card + d.p/d.L^8*t.N := by
  have hh := t.insert_exceptional hT ht hΓ hr hΛ
  rw [hn.exception] at hh ⊢
  simpa only [ordinary,hn.row_change t hf] using hh

end Normalized
end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §2, pp. 5–6. Dyadic intervals in the order of the recent rows

The intervals are open on the left. The last one contains the endpoint
of the range, including when that endpoint itself is a power of two. -/
noncomputable section
namespace Slicing.Paper.OrderData
open Finset Slicing.Manuscript.Assign
open scoped Classical
variable {n m k i l : ℕ}

def F (i : ℕ) := (1/2:ℝ)^i

theorem F_pos (i : ℕ) : 0 < F i := by unfold F; positivity

theorem F_anti : Antitone F :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem F_le_one (i : ℕ) : F i ≤ 1 :=
  (F_anti (Nat.zero_le i)).trans_eq (pow_zero _)

theorem F_succ (i : ℕ) : F (i+1) = F i/2 := by
  rw [F,F,pow_succ]; ring

theorem F_lt_index (h : i < l) : F l ≤ F i/2 :=
  (F_anti (Nat.succ_le_of_lt h)).trans_eq (F_succ i)

theorem F_separated (S : Finset ℕ) : Separated S F 2 := by
  intro i _ j _ hn
  rcases lt_or_gt_of_ne hn with h|h
  · right; linarith only [F_lt_index h]
  · left; linarith only [F_lt_index h]

theorem F_sum (S : Finset ℕ) {A : ℝ} (ha : 0 ≤ A) (hb : ∀ i ∈ S, F i ≤ A) :
    (∑ i ∈ S, F i) ≤ 2*A :=
  (geometric_sum (F_separated S) (by norm_num) ha (fun i _ => (F_pos i).le) hb).trans_eq
    (by ring)

theorem F_suffix (S : Finset ℕ) (i : ℕ) :
    (∑ j ∈ S with i ≤ j, F j) ≤ 2*F i :=
  F_sum _ (F_pos _).le (fun _ hj => F_anti (mem_filter.mp hj).2)

private theorem F_floor {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) :
    i ≤ ⌊Real.log (1/y) / Real.log 2⌋₊ ↔ y ≤ F i := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ := (one_le_div hy).mpr hy'
  rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg h₁) hp.le),
    le_div_iff₀ hp,← Real.log_pow,Real.log_le_log_iff (by positivity) (by positivity),
    F,div_pow,one_pow,le_div_iff₀ hy,le_div_iff₀ (by positivity),mul_comm]

theorem F_unique {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) :
    ∃! i, F i/2 < y ∧ y ≤ F i := by
  let j := ⌊Real.log (1/y) / Real.log 2⌋₊
  have hu : y ≤ F j := (F_floor hy hy').mp le_rfl
  have hl : F j/2 < y := by
    rw [← F_succ,← not_le,← F_floor hy hy']
    exact Nat.not_succ_le_self _
  refine ⟨j,⟨hl,hu⟩,?_⟩
  intro i hi
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.1.not_ge (hu.trans (F_lt_index h))).elim
  · exact h
  · exact (hl.not_ge (hi.2.trans (F_lt_index h))).elim

private theorem T_four (ht : 100 ≤ T n) (hl : 0 < L n) : T n^4 ≤ L n := by
  have ht' : 0 < T n := by linarith
  have h := Real.pow_div_factorial_le_exp (T n) ht'.le 6
  rw [show Real.exp (T n) = L n by exact Real.exp_log hl] at h
  refine le_trans ?_ h
  norm_num [Nat.factorial]
  have h₂ : 720 ≤ T n^2 := le_trans (by norm_num : (720:ℝ) ≤ 100^2)
    (pow_le_pow_left₀ (by norm_num) ht _)
  linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ T n^4 by positivity)]

variable (o : OrderData n m k) {j : Fin k} {N η : ℝ}

def lastScale := ⌊Real.log (1/o.fend) / Real.log 2⌋₊
def scales := range (o.lastScale+1)

theorem mem_scales : i ∈ o.scales ↔ o.fend ≤ F i := by
  rw [scales,mem_range,Nat.lt_succ_iff,lastScale,F_floor o.fend_pos
    (o.fend_le.trans (div_le_self zero_le_one o.hl))]

theorem zero_mem_scales : 0 ∈ o.scales := mem_range.mpr (Nat.succ_pos _)

theorem last_interval : F o.lastScale/2 < o.fend ∧ o.fend ≤ F o.lastScale := by
  rw [← F_succ,← not_le,← o.mem_scales,← o.mem_scales]
  simp [scales]

theorem unique_scale (hj : j ∈ o.Bplus) (hh : j ∉ o.heavy) :
    ∃! i, i ∈ o.scales ∧ F i/2 < o.Fhat j ∧ o.Fhat j ≤ F i := by
  obtain ⟨hr,hf⟩ := mem_filter.mp hj
  have hmin : o.fend ≤ o.Fhat j :=
    hf.trans (le_min (o.nonheavy_f hr hh).le (le_max_left _ _))
  have hex := F_unique (o.fend_pos.trans_le hmin)
    (show o.Fhat j ≤ 1 from min_le_left _ _)
  obtain ⟨i,hi,huniq⟩ := hex
  exact ⟨i,⟨o.mem_scales.mpr (hmin.trans hi.2),hi⟩,fun l hl => huniq l hl.2⟩

theorem scale_count (hm : o.M ≤ T n) : (o.scales.card:ℝ) ≤ 5*T n := by
  have ht : 1 ≤ T n := by linarith only [o.ht]
  have h₂ : T n^2 ≤ L n :=
    (pow_le_pow_right₀ ht (by decide : 2 ≤ 4)).trans (T_four o.ht o.lp)
  have hc : 1/o.fend ≤ L n^2 := by
    have hM := zero_lt_one.trans_le o.hm
    have hL := o.lp
    have hT := o.tp
    refine (one_div_le_one_div_of_le (by positivity) o.fend_lower).trans ?_
    rw [one_div_one_div,mul_right_comm,sq]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hm hT.le).trans (by rw [← sq]; exact h₂)) hL.le
  have hlog := Real.log_le_log (one_div_pos.mpr o.fend_pos) hc
  rw [Real.log_pow] at hlog
  push_cast at hlog
  change Real.log (1/o.fend) ≤ 2*T n at hlog
  have h₂' := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₃ : 0 ≤ Real.log (1/o.fend) :=
    Real.log_nonneg ((one_le_div o.fend_pos).mpr
      (o.fend_le.trans (div_le_self zero_le_one o.hl)))
  have h₄ : Real.log (1/o.fend) / Real.log 2 ≤ 4*T n := by
    rw [div_le_iff₀ hp]
    linarith only [hlog,mul_le_mul_of_nonneg_left h₂' o.tp.le]
  rw [scales,card_range,Nat.cast_add,Nat.cast_one,lastScale]
  exact (add_le_add_left ((Nat.floor_le (div_nonneg h₃ hp.le)).trans h₄) 1).trans
    (by linarith only [ht])

theorem scale_sums (hm : o.M ≤ T n) (hN : 0 ≤ N) (η : ℝ) :
    (∑ i ∈ o.scales, o.p*F i*N) ≤ 2*o.p*N ∧
    (∑ i ∈ o.scales, η^2/(o.p*F i)*(o.p*F i*N)) ≤ 5*η^2*T n*N := by
  have hp := o.pp
  constructor
  · rw [← sum_mul,← mul_sum]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (F_sum o.scales zero_le_one (fun i _ => F_le_one i)) hp.le) hN).trans_eq (by ring)
  · have he (i : ℕ) : η^2/(o.p*F i)*(o.p*F i*N) = η^2*N := by
      have := F_pos i
      field_simp
    simp_rw [he,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (o.scale_count hm)
      (show 0 ≤ η^2*N by positivity)).trans_eq (by ring)

/-- Scales at which the row moved earlier because of the length term in Fhat. -/
def extraScales (j : Fin k) :=
  o.scales.filter fun i => o.f j ≤ F i/2 ∧ F i/2 < o.Fhat j

theorem extra_length {i : ℕ} (hi : i ∈ o.extraScales j) : F i < 2*T n*o.d j := by
  obtain ⟨_,hle,hlt⟩ := mem_filter.mp hi
  have hd := (lt_max_iff.mp (hlt.trans_le (min_le_right _ _))).resolve_left hle.not_gt
  linarith only [hd]

theorem extra_sum (j : Fin k) : (∑ i ∈ o.extraScales j, F i) ≤ 4*T n*o.d j := by
  have ht := o.tp
  have hd := o.d_nn j
  refine (F_sum _ (show 0 ≤ 2*T n*o.d j by positivity)
    (fun _ hi => (o.extra_length hi).le)).trans_eq ?_
  ring

/-- The determinant estimate in the original units, before using q. -/
theorem extra_det (j : Fin k) (η : ℝ) :
    (∑ i ∈ o.extraScales j, (η^2)⁻¹*o.p*T n*F i) ≤ 4*(η^2)⁻¹*o.p*T n^2*o.d j := by
  have hp := o.pp
  have ht := o.tp
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (o.extra_sum j) (by positivity)).trans_eq (by ring)

include o in
theorem sq_le_L : T n^2 ≤ L n :=
  (pow_le_pow_right₀ o.tg (by decide : 2 ≤ 4)).trans (T_four o.ht o.lp)

theorem length_le_ω (hd : o.d j ≤ 1) : T n^2*o.d j ≤ L n*ω n (o.d j) := by
  have hl := o.lp
  have hd' := o.d_nn j
  have ht := o.sq_le_L
  have hu := mul_le_mul_of_nonneg_right ht hd'
  rw [ω,← div_le_iff₀' hl]
  refine le_min ((div_le_iff₀' hl).mpr hu) (le_min ?_
    ((div_le_iff₀' hl).mpr (hu.trans (mul_le_mul_of_nonneg_left hd hl.le))))
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,mul_pow,← pow_mul,show 2*2 = 4 by rfl,div_le_div_iff₀ (by positivity) hl]
  have hs := mul_le_mul (T_four o.ht hl) (pow_le_of_le_one hd' hd (by decide : (2:ℕ) ≠ 0))
    (sq_nonneg _) hl.le
  exact (mul_le_mul_of_nonneg_right hs hl.le).trans_eq (by ring)

theorem extra_det_B (ha : o.a ≤ 1/T n) (hj : j ∈ o.B) (hh : j ∉ o.heavy) (η : ℝ) :
    (∑ i ∈ o.extraScales j, (η^2)⁻¹*o.p*T n*F i) ≤ 4*(η^2)⁻¹*o.p*L n*o.q j := by
  have hd := ((o.nonheavy_d hj hh).le.trans (o.bStar_mul ha)).trans
    (div_le_self zero_le_one o.tg)
  have hq := (o.length_le_ω hd).trans (mul_le_mul_of_nonneg_left (o.ω_le_q hj) o.lp.le)
  have hp := o.pp
  refine (o.extra_det j η).trans ?_
  rw [mul_assoc _ (T n^2),mul_assoc _ (L n)]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

theorem extra_det_low (j : Fin k) (η : ℝ) :
    (∑ i ∈ o.extraScales j, (η^2)⁻¹*o.p*T n*F i) ≤ 4*(η^2)⁻¹*o.p*L n*o.d j := by
  have hp := o.pp
  exact (o.extra_det j η).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left o.sq_le_L (by positivity)) (o.d_nn j))

end Slicing.Paper.OrderData
end
end

@[expose] public section

/-! # Section 9.1, page 24. Recovering row energies from the scaled map

On a fixed correction use the pointwise estimate when qⱼ ≥ 1/L and
the scaled squared norm on the other rows. On the variable correction
only the heavy rows need the small operator bound in (56). -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Matrix Finset
variable {N n k : ℕ}

def rows (A : Fin k → Fin n → ℝ) (S : Finset (Fin k)) (Y : Fin n → ℝ) :=
  ∑ j ∈ S, (A j ⬝ᵥ Y)^2

def scaled (o : OrderData N n k) (D : ℝ) (A : Fin k → Fin n → ℝ) (Y : Fin n → ℝ) :=
  ∑ j ∈ o.C, (A j ⬝ᵥ Y)^2 / o.uSq D j

theorem rows_nn (A : Fin k → Fin n → ℝ) (S : Finset (Fin k)) (Y : Fin n → ℝ) :
    0 ≤ rows A S Y := sum_nonneg fun _ _ => sq_nonneg _

theorem norm_add (X Y : Fin n → ℝ) :
    (∑ i, ((X+Y) i)^2) ≤ 2*((∑ i, (X i)^2) + ∑ i, (Y i)^2) := by
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.add_apply]
  linarith only [sq_nonneg (X i-Y i)]

theorem rows_add (A : Fin k → Fin n → ℝ) (S : Finset (Fin k)) (X Y : Fin n → ℝ) :
    rows A S (X+Y) ≤ 2*(rows A S X + rows A S Y) := by
  rw [rows,rows,rows,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [dotProduct_add]
  linarith only [sq_nonneg (A j ⬝ᵥ X - A j ⬝ᵥ Y)]

variable (o : OrderData N n k) {D : ℝ} {j : Fin k}

include o in
theorem T_strict : 1 < T N := by linarith only [o.ht]

theorem scale_pos (hD : 1 < D) (j : Fin k) : 0 < o.uSq D j := by
  have hp := eta_pos (T_strict o) hD
  have hl := o.lp
  have ha := o.ap
  unfold OrderData.uSq
  split_ifs <;> positivity

theorem scale_le (D : ℝ) (j : Fin k) :
    o.uSq D j ≤ eta N D^2 * max (1/L N) (o.q j) := by
  unfold OrderData.uSq
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  split
  · exact max_le_max le_rfl (min_le_left _ _)
  split
  next hj =>
    exact ((mem_filter.mp hj).2.2.1.trans (o.d_le_q hj)).trans (le_max_right _ _)
  split
  next hj => exact max_le_max le_rfl (o.ω_le_q hj)
  exact le_max_left _ _

theorem scale_nonheavy (D : ℝ) (ha : 1/L N ≤ o.a) (hj : j ∉ o.heavy) :
    o.uSq D j ≤ eta N D^2*o.a := by
  unfold OrderData.uSq
  rw [ite_eq_right hj]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  split
  · exact le_rfl
  next hm =>
    split
    next hb =>
      have hf := o.nonheavy_f (mem_filter.mp hb).1 hj
      have hd : o.d j < o.a := lt_of_not_ge fun hd =>
        hm (mem_filter.mpr ⟨hb,hf,hd,o.nonheavy_d hb hj⟩)
      exact max_le ha ((min_le_left _ _).trans hd.le)
    exact ha

theorem scaled_nn (hD : 1 < D) (A : Fin k → Fin n → ℝ) (Y : Fin n → ℝ) :
    0 ≤ scaled o D A Y :=
  sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (scale_pos o hD j).le

theorem fixed_split (hD : 1 < D) {C : ℝ} (hC : 0 ≤ C)
    {A : Fin k → Fin n → ℝ} {Y : Fin n → ℝ}
    (hb : ∀ j ∈ o.C, (A j ⬝ᵥ Y)^2 ≤ C*o.uSq D j) :
    rows A o.C Y ≤ C*eta N D^2*o.Q + eta N D^2/L N * scaled o D A Y := by
  have hq : (∑ j ∈ o.C, o.q j) ≤ o.Q :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ hj _ => (o.q_pos hj).le)
  have hl := o.lp
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity :
    0 ≤ C*eta N D^2)) (le_refl _))
  rw [rows,scaled,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hu := scale_pos o hD j
  have hp := o.q_pos (mem_filter.mp hj).1
  rcases le_total (1/L N) (o.q j) with h|h
  · have hs := scale_le o D j
    rw [max_eq_right h] at hs
    exact ((hb j hj).trans (mul_le_mul_of_nonneg_left hs hC)).trans
      (by rw [← mul_assoc]; exact le_add_of_nonneg_right (by positivity))
  · have hs := scale_le o D j
    rw [max_eq_left h,← mul_div_assoc,mul_one] at hs
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ C*eta N D^2*o.q j))
    exact (le_of_eq (mul_div_cancel₀ ((A j ⬝ᵥ Y)^2) hu.ne').symm).trans
      (mul_le_mul_of_nonneg_right hs (by positivity))

variable {C V : ℝ} {A : Fin k → Fin n → ℝ} {Y : Fin n → ℝ}

theorem fixed_rows (hD : 1 < D) (hC : 0 ≤ C) (ha : 1/L N ≤ o.a) (hV : 0 ≤ V)
    (hb : ∀ j ∈ o.C, (A j ⬝ᵥ Y)^2 ≤ C*o.uSq D j)
    (hs : scaled o D A Y ≤ C*(Real.sqrt (L N/o.a)*o.Q + T N*V)) :
    rows A o.C Y ≤ 2*C*(eta N D^2*(o.Q + T N*o.a*V)) := by
  have hl := o.lp
  have ht := o.tp
  have hp := o.ap
  have hq := o.Q_nn
  have hm : Real.sqrt (L N/o.a) ≤ L N := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hl.le,(div_le_iff₀ hp).mpr ?_⟩
    have h := (div_le_iff₀ hl).mp ha
    nlinarith only [mul_le_mul_of_nonneg_left h hl.le]
  have hr : Real.sqrt (L N/o.a)*o.Q + T N*V ≤ L N*(o.Q + T N*o.a*V) := by
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right hm hq) ?_
    have h := (div_le_iff₀ hl).mp ha
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg ht.le hV)]
  refine (fixed_split o hD hC hb).trans ?_
  have hx := mul_le_mul_of_nonneg_left
    (hs.trans (mul_le_mul_of_nonneg_left hr hC)) (by positivity : 0 ≤ eta N D^2/L N)
  rw [show eta N D^2/L N * (C*(L N*(o.Q + T N*o.a*V))) =
      C*(eta N D^2*(o.Q + T N*o.a*V)) by field_simp] at hx
  have hv : 0 ≤ C*eta N D^2*T N*o.a*V := by positivity
  linarith only [hv,hx]

theorem variable_split (hD : 1 < D) (ha : 1/L N ≤ o.a) (A : Fin k → Fin n → ℝ)
    (Y : Fin n → ℝ) :
    rows A o.C Y ≤ rows A o.heavy Y + eta N D^2*o.a * scaled o D A Y := by
  have hp := o.ap
  have hh : rows A (o.C ∩ o.heavy) Y ≤ rows A o.heavy Y :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ (add_le_add hh (le_refl _))
  rw [rows,rows,scaled,mul_sum,← filter_mem_eq_inter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hu := scale_pos o hD j
  by_cases hj' : j ∈ o.heavy
  · rw [ite_eq_left hj']
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right hj',zero_add]
  exact (le_of_eq (mul_div_cancel₀ ((A j ⬝ᵥ Y)^2) hu.ne').symm).trans
    (mul_le_mul_of_nonneg_right (scale_nonheavy o D ha hj') (by positivity))

include o in
theorem eta_sq (hD : 1 < D) :
    eta N D^2 = T N ^ (-1-2*varsigma N D) := by
  have ht := o.tp
  rw [eta_eq (T_strict o) hD,div_pow,one_pow,one_div,
    ← Real.rpow_mul_natCast ht.le,← Real.rpow_neg ht.le]
  congr 1
  push_cast
  ring

end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # Section 9.1, page 24. The powers in (58)

The factor T from the number of components multiplies η² only for the
variable displacement. Its product is exactly the inverse square of
the slack, hence tends to zero along the countersequence. -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Matrix Finset Filter Topology
variable {N n k : ℕ} (o : OrderData N n k) {D : ℝ}

include o
theorem tilt_eta (hD : 1 < D) : T N * eta N D^2 = T N ^ (-2*varsigma N D) := by
  rw [eta_sq o hD]
  rw [show -2*varsigma N D = 1+(-1-2*varsigma N D) by ring,Real.rpow_add o.tp,Real.rpow_one]

theorem eta_slack (D : ℝ) : T N * eta N D^2 = 1/slack N D^2 := by
  have ht := o.tp
  unfold eta
  rw [div_pow,one_pow,mul_pow,Real.sq_sqrt ht.le]
  field_simp

theorem eta_range (hD : 1 < D) : 1/L N ≤ eta N D^2 ∧ eta N D^2 ≤ 1 := by
  obtain ⟨hv,hv'⟩ := varsigma_bounds (T_strict o) hD
  have ht := o.tp
  rw [eta_sq o hD]
  constructor
  · have h₂ : T N^2 ≤ L N :=
      (pow_le_pow_right₀ o.tg (by decide : 2 ≤ 3)).trans o.log_cube
    refine (one_div_le_one_div_of_le (by positivity) h₂).trans ?_
    rw [one_div,← Real.rpow_ofNat,← Real.rpow_neg ht.le]
    exact Real.rpow_le_rpow_of_exponent_le o.tg (by linarith only [hv'])
  · exact Real.rpow_le_one_of_one_le_of_nonpos o.tg (by linarith only [hv])

theorem eta_error (hD : 1 < D) : o.Q/L N^14 ≤ eta N D^2*o.Q := by
  have hp := o.lp
  rw [div_eq_mul_one_div,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((one_div_le_one_div_of_le hp (le_self_pow₀ o.hl (by decide))).trans (eta_range o hD).1)
    o.Q_nn

theorem eta_fixed (hD : 1 < D) {V E : ℝ}
    (hE : T N^2*o.a*V + T N*o.Q ≤ E) :
    eta N D^2*(o.Q + T N*o.a*V) ≤ T N^(-2-2*varsigma N D)*E := by
  have he : T N^(-2-2*varsigma N D)*T N = eta N D^2 := by
    rw [eta_sq o hD,show -1-2*varsigma N D = (-2-2*varsigma N D)+1 by ring,
      Real.rpow_add_one o.tp.ne']
  have ht := o.tp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hE
    (by positivity : 0 ≤ T N ^ (-2-2*varsigma N D)))
  rw [← he]
  ring

theorem variable_rows (hD : 1 < D) (ha : 1/L N ≤ o.a) (ha' : o.a ≤ 1)
    {C R : ℝ} (hC : 0 ≤ C) {A : Fin k → Fin n → ℝ} {Y : Fin n → ℝ}
    (hs : scaled o D A Y ≤ C*(o.p*R + o.Q/L N^16))
    (hh : rows A o.heavy Y ≤ C*(eta N D^2*(o.a*o.p*R) + o.Q/L N^14)) :
    rows A o.C Y ≤ 2*C*(eta N D^2*(o.a*o.p*R) + o.Q/L N^14) := by
  have hp := o.ap
  have hl := o.lp
  have hq := o.Q_nn
  have h₁ := (mul_le_of_le_one_left hp.le (eta_range o hD).2).trans ha'
  have h₂ : eta N D^2*o.a * (o.Q/L N^16) ≤ o.Q/L N^14 :=
    (mul_le_of_le_one_left (by positivity) h₁).trans
      (div_le_div_of_nonneg_left hq (by positivity)
        (pow_le_pow_right₀ o.hl (by decide)))
  refine (variable_split o hD ha A Y).trans ?_
  have h₃ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ eta N D^2*o.a)
  linarith only [hh,h₃,mul_le_mul_of_nonneg_left h₂ hC]

omit o in
theorem vanishing {ι : Type*} {F : Filter ι} {d : ι → ℕ} {R : ι → ℝ}
    (hd : Tendsto d F atTop) (hD : Tendsto R F atTop) :
    Tendsto (fun i => T (d i) * eta (d i) (R i)^2) F (𝓝 0) := by
  have hd' := tendsto_T.comp hd
  have h := (slack_grows hd hD).atTop_mul_atTop₀ (slack_grows hd hD)
  refine h.inv_tendsto_atTop.congr' ?_
  filter_upwards [hd'.eventually (eventually_gt_atTop 0)] with i hi
  change 0 < T (d i) at hi
  change (slack (d i) (R i) * slack (d i) (R i))⁻¹ = _
  unfold eta
  rw [div_pow,one_pow,mul_pow,Real.sq_sqrt hi.le, sq]
  field_simp

end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # Section 9.1, page 24. Equation (58) for the sum of both corrections -/
noncomputable section
namespace Slicing.Paper
open Matrix Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {d : LogData n k} {D X B : ℝ}

namespace MaxInput

theorem W_lower (w : Move s.data) (o : OrderData N n k)
    (hl : s.late = true) (hc : 0 ≤ s.cp) (ha : o.a = s.d.a) (hX : 0 ≤ X) :
    T N^2*o.a*w.V + T N*o.Q ≤ s.W w o + X := by
  have hT := o.tp
  have hL := o.lp
  have hH : 0 ≤ o.H := (Nat.cast_nonneg _).trans o.H_ge_card
  have hP := s.Pi_nn (ha ▸ o.ap.le) hc w.z
  refine le_trans ?_ (le_add_of_nonneg_right hX)
  rw [W,Qs,Hs,hl,ite_eq_left rfl,ite_eq_left rfl,ha,mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) le_rfl
  exact ((le_add_of_nonneg_right hP).trans (le_add_of_nonneg_right (by positivity))).trans
    (le_add_of_nonneg_right (by positivity))

theorem V_nonneg_lift (w : Move s.data) (ha : 0 ≤ s.d.a) : 0 ≤ w.V :=
  add_nonneg (add_nonneg s.q.bn w.energy_nn) (div_nonneg w.star_nn ha)

end MaxInput

namespace LiftEnergy

private theorem combine {T R A B Yb Yc Y Ab Ac S O : ℝ}
    (hT : 1 ≤ T) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : Yb ≤ B*R) (hc : Yc ≤ B*(T*A+R)) (hy : Y ≤ 2*(Yb+Yc))
    (hab : Ab ≤ 2*B*R) (hac : Ac ≤ 2*B*(A+R)) (hs : S ≤ 2*(Ab+Ac))
    (ho : O ≤ B*Y/T^5) :
    Y ≤ 4*B*(R+T*A) ∧ S+O ≤ (8*B + 4*B^2)*(R+A) := by
  have ht := zero_lt_one.trans_le hT
  have hY : Y ≤ 4*B*(R+T*A) := by
    linarith only [hb,hc,hy,show 0 ≤ B*T*A by positivity]
  have hS : S ≤ 8*B*(R+A) := by
    linarith only [hab,hac,hs,mul_nonneg hB hA]
  have hO : O ≤ 4*B^2*(R+A) := by
    refine ho.trans ((div_le_iff₀ (by positivity : 0 < T^5)).mpr ?_)
    refine (mul_le_mul_of_nonneg_left hY hB).trans ?_
    have htr := le_mul_of_one_le_right hR (one_le_pow₀ hT (n := 5))
    have hta := mul_le_mul_of_nonneg_left (le_self_pow₀ hT (by decide : (5:ℕ) ≠ 0)) hA
    linarith only [mul_le_mul_of_nonneg_left (add_le_add htr hta) (sq_nonneg B)]
  exact ⟨hY,(add_le_add hS hO).trans_eq (by ring)⟩

end LiftEnergy

open LiftEnergy

theorem MaxInput.eq58 (w : Move s.data) (o : OrderData N n k) (t : d.Test)
    (hl : s.late = true) (hc : 0 ≤ s.cp) (ha : o.a = s.d.a) (hp : o.p = s.d.p)
    (hD : 1 < D) (hX : 0 ≤ X) (hB : 0 ≤ B) (haL : 1/L N ≤ o.a) (ha1 : o.a ≤ 1)
    {A Aold : Fin k → Fin n → ℝ} {old : Finset (Fin k)}
    {Yb Yc : Fin n → ℝ}
    (hb : o.a*o.p*(∑ i, (Yb i)^2) ≤ B*(eta N D^2*(o.Q + T N*o.a*w.V)))
    (hbmax : ∀ j ∈ o.C, (A j ⬝ᵥ Yb)^2 ≤ B*o.uSq D j)
    (hbs : scaled o D A Yb ≤ B*(Real.sqrt (L N/o.a)*o.Q + T N*w.V))
    (hy : o.a*o.p*(∑ i, (Yc i)^2) ≤ B*(T N*eta N D^2*(o.a*o.p*t.N) + o.Q/L N^14))
    (hcs : scaled o D A Yc ≤ B*(o.p*t.N + o.Q/L N^16))
    (hh : LiftEnergy.rows A o.heavy Yc ≤ B*(eta N D^2*(o.a*o.p*t.N) + o.Q/L N^14))
    (hout : LiftEnergy.rows Aold old (Yb+Yc) + LiftEnergy.rows A (o.recent \ o.C) (Yb+Yc) ≤
      B*(o.a*o.p*(∑ i, ((Yb+Yc) i)^2))/T N^5) :
    let Y := Yb + Yc
    let E := s.W w o + X
    s.d.a*s.d.p*(∑ i, (Y i)^2) ≤
      4*B*(T N^(-2-2*varsigma N D)*E + T N^(-2*varsigma N D)*(s.d.a*s.d.p*t.N)) ∧
    LiftEnergy.rows A o.C Y + LiftEnergy.rows Aold old Y + LiftEnergy.rows A (o.recent \ o.C) Y ≤
      (8*B+4*B^2)*(T N^(-2-2*varsigma N D)*E + T N^(-1-2*varsigma N D)*(s.d.a*s.d.p*t.N)) := by
  intro Y E
  have ht := o.tp
  have hV := MaxInput.V_nonneg_lift w (ha ▸ o.ap.le)
  have hE := MaxInput.W_lower w o hl hc ha hX
  have h₀ := eta_fixed o hD hE
  let R := T N^(-2-2*varsigma N D)*E
  let Z := eta N D^2*(o.a*o.p*t.N)
  have hz : 0 ≤ Z := mul_nonneg (sq_nonneg _) (mul_nonneg (mul_pos o.ap o.pp).le t.nn)
  have hr : eta N D^2*o.Q ≤ R :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (mul_pos ht o.ap).le hV)) (sq_nonneg _)).trans h₀
  have hr' := (eta_error o hD).trans hr
  have h1 := hb.trans (mul_le_mul_of_nonneg_left h₀ hB)
  have h2 : o.a*o.p*(∑ i, (Yc i)^2) ≤ B*(T N*Z+R) := by
    unfold Z
    rw [← mul_assoc (T N)]
    exact hy.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr') hB)
  have h3 := mul_le_mul_of_nonneg_left (norm_add Yb Yc) (mul_pos o.ap o.pp).le
  rw [mul_left_comm,mul_add] at h3
  have h4 := (fixed_rows o hD hB haL hV hbmax hbs).trans
    (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 2*B))
  have h5 := (variable_rows o hD haL ha1 hB hcs hh).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr') (by positivity : 0 ≤ 2*B))
  have result := LiftEnergy.combine o.tg ((mul_nonneg (sq_nonneg _) o.Q_nn).trans hr) hz hB
    h1 h2 h3 h4 h5 (rows_add A o.C Yb Yc) hout
  rw [← hp,← ha,← tilt_eta o hD,← eta_sq o hD,mul_assoc (T N) (eta N D^2),
    add_assoc (LiftEnergy.rows A o.C Y)]
  exact result

end Slicing.Paper
end
end

@[expose] public section

/-! # §11. Retaining a positive coefficient of the outgoing test size

Combine the two positive quadratic terms in (27) with (58).
The outgoing displacement and covariance are in the original coordinates.
The only test-dependent small coefficient required below is uniform in t. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Filter Slicing.Frame
open scoped Topology
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {d : LogData n k} {w : Move s.data}

theorem lift_coefficient {α : Type*} {F : Filter α} {n : α → ℕ} {D : α → ℝ}
    (hn : Tendsto n F atTop) (hD : Tendsto D F atTop) (B : ℝ) :
    ∀ᶠ i in F, 4*B*T (n i)^(-2*varsigma (n i) (D i)) ≤ 1/1000 := by
  have hs := slack_grows hn hD
  have hv := ((hs.atTop_mul_atTop₀ hs).inv_tendsto_atTop).const_mul (4*B)
  rw [mul_zero] at hv
  filter_upwards [hv.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/1000)),
    (tendsto_T.comp hn).eventually (eventually_gt_atTop 1),
    hD.eventually (eventually_gt_atTop 1)] with i hi ht hd
  change 1 < T (n i) at ht
  rw [show -2*varsigma (n i) (D i) = -(varsigma (n i) (D i)+varsigma (n i) (D i)) by ring,
    Real.rpow_neg (zero_le_one.trans ht.le),Real.rpow_add (zero_lt_one.trans ht),
    rpow_varsigma ht hd]
  exact hi

namespace Height.Input
variable (x : Input w)

theorem price_margin : x.price ≤ (2-5*s.d.a)*s.d.p := by
  change (1+2*s.d.a)*(2*(1-5*s.d.a))*s.d.p ≤ _
  apply mul_le_mul_of_nonneg_right _ s.d.p_pos.le
  have ha : 0 < s.d.a := x.ha
  nlinarith only [ha,sq_nonneg s.d.a]

theorem prescribed_trace :
    x.U.trace = x.S.trace + x.θ*((∑ i, w.Dstar i^2) +
      (∑ i, x.D i^2) + ∑ i, x.Y i^2) := by
  simp only [U,free,base,trace_add,trace_smul,smul_eq_mul,trace_vecMulVec,dotProduct,← sq]
  ring

theorem split_norm :
    (∑ i, ((x.D+x.Y) i)^2) ≤ 17/16*(∑ i, (x.D i)^2) + 17*(∑ i, (x.Y i)^2) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.add_apply]
  linarith only [sq_nonneg (x.D i - 16*x.Y i)]

private theorem margin_arith {a p a' ω θ D Y S Z B : ℝ}
    (ha : 0 < a) (hp : 0 < p) (ha' : 19/20*a ≤ a')
    (hw : ω ≤ (2-5*a)*p) (hw' : ω ≤ 2*p)
    (ht : 0 ≤ θ) (ht' : θ ≤ a/10000)
    (hd : 0 ≤ D) (hy : 0 ≤ Y) (hs : 0 ≤ S) (hz : 0 ≤ Z)
    (hy' : a*p*Y ≤ B + a*p*(D+S)/1000) :
    8/5*a*p*(17/16*D+17*Y) + ω*(S+θ*(Z+D+Y)) + a*p*(D+S)/10 ≤
      a'*(2*p)*D + 2*p*S + 28*B + a*(p*Z)/5000 := by
  have hu : 0 ≤ Z+D+Y := by positivity
  have h₁ := mul_le_mul_of_nonneg_right hw hs
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul hw' ht' ht (by positivity)) hu
  have h₃ := mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ 2*p*D)
  linarith only [hy',h₁,h₂,h₃,show 0 ≤ a*p*Y by positivity,
    show 0 ≤ a*p*D by positivity,show 0 ≤ a*p*S by positivity]

theorem test_margin (t : d.Test) (hd : x.D = t.D) (hs : x.S = t.S)
    (hp : d.p = 2*s.d.p) (ha : 19/20*s.d.a ≤ d.a) (ht : x.θ ≤ s.d.a/10000)
    {B E δ : ℝ} (hc : 4*B*T N^(-2*varsigma N δ) ≤ 1/1000)
    (h58 : s.d.a*s.d.p*(∑ i, (x.Y i)^2) ≤
      4*B*(T N^(-2-2*varsigma N δ)*E + T N^(-2*varsigma N δ)*(s.d.a*s.d.p*t.N))) :
    8/5*s.d.a*s.d.p*(∑ i, ((x.D+x.Y) i)^2) + x.price*x.U.trace +
        s.d.a*s.d.p*t.N/10 ≤
      d.a*d.p*(∑ i, (t.D i)^2) + d.p*t.S.trace +
        112*B*(T N^(-2-2*varsigma N δ)*E) + s.d.a*w.E/5000 := by
  have ha₀ : 0 < s.d.a := x.ha
  have hp₀ := s.d.p_pos
  have h58' := mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_pos ha₀ hp₀).le t.nn)
  have hy : s.d.a*s.d.p*(∑ i, (x.Y i)^2) ≤
      4*B*(T N^(-2-2*varsigma N δ)*E) + s.d.a*s.d.p*t.N/1000 := by
    linarith only [h58,h58']
  rw [x.prescribed_trace,hp]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left x.split_norm
    (by positivity : 0 ≤ 8/5*s.d.a*s.d.p)) le_rfl) le_rfl).trans ?_
  rw [hd,hs]
  have hm := margin_arith ha₀ hp₀ ha x.price_margin x.price_le x.hθ ht
    (sum_nonneg (s := univ) fun i _ => sq_nonneg (t.D i))
    (sum_nonneg (s := univ) fun i _ => sq_nonneg (x.Y i))
    t.ok.2.1.trace_nonneg (sum_nonneg (s := univ) fun i _ => sq_nonneg (w.Dstar i)) hy
  refine hm.trans_eq ?_
  change _ = _ + _ + _ + s.d.a*(s.d.p*(∑ i, w.Dstar i^2))/5000
  ring

end Height.Input
end Slicing.Paper
end
end

@[expose] public section

/-! # §11. The outgoing allowance after applying (27), (58), and (63)

All logarithmic estimates are in parent coordinates. The comparison uses
one functional, including on temporarily omitted rows. The two errors
below measure the exit estimate and the signed row estimate separately. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {d : LogData n k}
namespace Signing
variable (u : Signing s w r) (t : d.Test)

def correction63 (o : OrderData N n k) (Y₀ : Finset (Fin k)) (Yb : Fin n → ℝ) :=
  ∑ j ∈ u.linearRows o Y₀, u.coeff63 j (u.fixedShift o Yb j) * (s.d.v j ⬝ᵥ t.D)

theorem sum_psi_in (Y : Fin n → ℝ) (U : Cov n) :
    (∑ j, u.psiIn t Y U j) =
      s.d.Fx (w.Dstar + (t.D+Y)) U - s.d.Fx w.Dstar 0 := by
  simp only [psiIn,Zin,LogData.Fx,Move.g_eq,quad,Matrix.zero_mulVec,dotProduct_zero,
    add_zero,dotProduct_add,sum_sub_distrib,add_assoc]
  rfl

end Signing

namespace Height.Input
variable (x : Input w)

/-- The right side of (27) after removing its principal terms is bounded
by K. In particular K still includes γ/m and the signed jump contribution. -/
def ExitEstimate (K : ℝ) : Prop :=
  s.d.Fx (w.Dstar+(x.D+x.Y)) x.U - s.d.Fx w.Dstar 0 ≤
    w.Az (x.D+x.Y) + 8/5*s.d.a*s.d.p*(∑ i, ((x.D+x.Y) i)^2) +
      x.price*x.U.trace + K - s.d.a*w.E/(40*x.height) -
        w.Pstar/4 - s.Phi w.z - s.Pi w.z

theorem retained {K : ℝ} (hK : x.ExitEstimate K) :
    s.d.Fx (w.Dstar+(x.D+x.Y)) x.U - s.d.Fx w.Dstar 0 +
      s.d.a*w.E/80 + w.Pstar/4 + s.Phi w.z + s.Pi w.z ≤
    w.Az (x.D+x.Y) + 8/5*s.d.a*s.d.p*(∑ i, ((x.D+x.Y) i)^2) +
      x.price*x.U.trace + K := by
  have ha : 0 < s.d.a := x.ha
  have hh : 0 < x.height := by linarith only [x.height_bounds.1]
  have he : s.d.a*w.E/80 ≤ s.d.a*w.E/(40*x.height) :=
    div_le_div_of_nonneg_left (mul_nonneg ha.le w.energy_nn) (by positivity)
      (by linarith only [x.height_bounds.2])
  unfold ExitEstimate at hK
  linarith only [hK,he]

end Height.Input

namespace Signing
variable {u : Signing s w r} {t : d.Test}

def RowEstimate (u : Signing s w r) (o : OrderData N n k) (Y₀ : Finset (Fin k))
    (Yb : Fin n → ℝ) (t : d.Test) (x : Height.Input w) (H : ℝ) : Prop :=
  (∑ j ∈ u.ordinary, u.psiOut t j) + w.Az x.Y ≤
    (∑ j, u.psiIn t x.Y x.U j) + u.correction63 t o Y₀ Yb + H

theorem row_transfer {o : OrderData N n k} {Y₀ : Finset (Fin k)} {Yb : Fin n → ℝ}
    {x : Height.Input w} {K H : ℝ}
    (hA : d.A = u.linear63 o Y₀ Yb) (ht : t.Free u.J) (hd : x.D = t.D)
    (hK : x.ExitEstimate K) (hH : u.RowEstimate o Y₀ Yb t x H) :
    (∑ j ∈ u.ordinary, u.psiOut t j) - d.A t.D + s.d.a*w.E/80 +
        w.Pstar/4 + s.Phi w.z + s.Pi w.z ≤
      8/5*s.d.a*s.d.p*(∑ i, ((x.D+x.Y) i)^2) + x.price*x.U.trace + K + H := by
  have hc : d.A t.D = w.Az t.D + u.correction63 t o Y₀ Yb := by
    rw [hA]
    exact u.linear63_apply _ _ _ ht.1
  have h := x.retained hK
  unfold RowEstimate at hH
  rw [sum_psi_in,← hd] at hH
  rw [map_add] at h
  rw [← hd] at hc ⊢
  linarith only [h,hH,hc]

private theorem extra_trace (t : d.Test)
    (hp : d.p = 2*s.d.p) (hL : d.L = s.d.L)
    (hl : 100 ≤ s.d.L) (ha : 1/s.d.L ≤ s.d.a) :
    d.p/d.L^8*t.N ≤ s.d.a*s.d.p*t.N/100 := by
  have h := zero_lt_one.trans_le s.d.L_ge
  have h₂ : 200 ≤ s.d.L^7 := by
    have h₀ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hl 2
    exact (le_trans (by norm_num) h₀).trans (pow_le_pow_right₀ s.d.L_ge (by norm_num))
  have hpp := s.d.p_pos
  rw [hp,hL,← div_mul_eq_mul_div (s.d.a*s.d.p) 100 t.N]
  refine mul_le_mul_of_nonneg_right ?_ t.nn
  calc
    _ ≤ 1/s.d.L*s.d.p/100 := by
      field_simp
      linarith only [h₂]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha s.d.p_pos.le)
      (by norm_num)

theorem retained_test {o : OrderData N n k} {Y₀ : Finset (Fin k)} {Yb : Fin n → ℝ}
    {x : Height.Input w} {K H B E δ : ℝ}
    (hn : u.Normalized d) (hA : d.A = u.linear63 o Y₀ Yb)
    (hp : d.p = 2*s.d.p) (ha : 19/20*s.d.a ≤ d.a)
    (hL : d.L = s.d.L) (hl : 100 ≤ s.d.L) (haL : 1/s.d.L ≤ s.d.a)
    (hT : d.T = Real.log d.L) (ht : 1 ≤ d.T)
    (hΓ : d.Γ ≤ d.Λ^2) (hr : d.r ≤ d.T*d.Λ/d.p) (hΛ : 0 ≤ d.Λ)
    (hf : t.Free u.J) (hd : x.D = t.D) (hs : x.S = t.S)
    (hθ : x.θ ≤ s.d.a/10000)
    (hc : 4*B*T N^(-2*varsigma N δ) ≤ 1/1000)
    (h58 : s.d.a*s.d.p*(∑ i, (x.Y i)^2) ≤
      4*B*(T N^(-2-2*varsigma N δ)*E + T N^(-2*varsigma N δ)*(s.d.a*s.d.p*t.N)))
    (hK : x.ExitEstimate K) (hH : u.RowEstimate o Y₀ Yb t x H) :
    d.beta - t.gap + s.d.a*w.E/100 + w.Pstar/4 + s.Phi w.z + s.Pi w.z +
        9/100*s.d.a*s.d.p*t.N ≤
      K + H + 112*B*(T N^(-2-2*varsigma N δ)*E) + 15*d.T*d.E.card := by
  have h₁ := hn.outgoing_bound t hf hT ht hΓ hr hΛ
  have h₂ := row_transfer hA hf hd hK hH
  have h₃ := x.test_margin t hd hs hp ha hθ hc h58
  have h₄ := extra_trace t hp hL hl haL
  have h₅ : 0 ≤ s.d.a*w.E := mul_nonneg x.ha.le w.energy_nn
  rw [LogData.Test.gap,LogData.gap]
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §9.1, page 24. The signed sum after deleting failures

The sign orientation concerns the entire list of unmarked falls.
On the removed entries, the inequality 2x ≤ 1+x² uses that same list's
second moments. The linear terms on the retained entries use the
orientation and the signed reserved sum only once.
-/
noncomputable section
namespace Slicing.Paper.SignedFall
open Finset
variable {k : ℕ} {D K : Finset (Fin k)} {C : ℝ}

/-- The raw, terminal, and principal reserved terms enter quadratically.
The remaining terms need only absolute first moments, by the two
relative bounds on successful rows. -/
theorem signed_row {r y a b v e g d : ℝ} (hC : 0 ≤ C)
    (hr : r = a + v + e + g) (hy : y = a - b + d)
    (h₁ : |r| ≤ 1/4) (h₂ : |y| ≤ 1/16) :
    -2*(r-y)+C*(r^2+y^2) ≤ -2*b - 2*v +
      (1+8*C)*(a^2+b^2+v^2) + (2+C)*(|e|+|g|+|d|) := by
  have small {x z : ℝ} (hx : |x| ≤ 1/2) : 2*x*z ≤ |z| := calc
    _ ≤ |2*x*z| := le_abs_self _
    _ = 2*|x| * |z| := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ |z| := mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hx])
  have h₃ : r^2 ≤ 2*(a^2+v^2) + |e|+|g| := by
    linarith only [congrArg (fun x => 2*r*x) hr,sq_nonneg (r-(a+v)),sq_nonneg (a-v),
      small (z:=e) (by linarith only [h₁] : |r| ≤ 1/2),
      small (z:=g) (by linarith only [h₁] : |r| ≤ 1/2)]
  have h₄ : y^2 ≤ 2*(a^2+b^2)+|d| := by
    linarith only [congrArg (fun x => 2*y*x) hy,sq_nonneg (y-(a-b)),sq_nonneg (a+b),
      small (z:=d) (by linarith only [h₂] : |y| ≤ 1/2)]
  have h₅ : r^2+y^2 ≤ 8*(a^2+b^2+v^2) + (|e|+|g|+|d|) := by
    linarith only [h₃,h₄,sq_nonneg a,sq_nonneg b,sq_nonneg v]
  linarith only [hr,hy,neg_le_abs e,neg_le_abs g,le_abs_self d,
    mul_le_mul_of_nonneg_left h₅ hC,sq_nonneg a,sq_nonneg b,sq_nonneg v]

/-- The contribution of the omitted entries of the two signed lists. -/
theorem omitted (a b v : Fin k → ℝ) (hC : 0 ≤ C) (S : Finset (Fin k)) :
    (∑ j ∈ S, (2*b j + 2*v j)) ≤
      2*S.card + (1+8*C)*(∑ j ∈ S, ((a j)^2+(b j)^2+(v j)^2)) := by
  have h (j : Fin k) :
      2*b j + 2*v j ≤ 2 + (1+8*C)*((a j)^2+(b j)^2+(v j)^2) := by
    linarith only [sq_nonneg (b j-1),sq_nonneg (v j-1),sq_nonneg (a j),
      show 0 ≤ C*((a j)^2+(b j)^2+(v j)^2) by positivity]
  refine (sum_le_sum (s:=S) (fun j _ => h j)).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,mul_comm _ (2:ℝ)]

theorem signed_sum (r y a b v e g d : Fin k → ℝ) (hC : 0 ≤ C) (hk : K ⊆ D)
    (hr : ∀ j ∈ K, r j = a j + v j + e j + g j)
    (hy : ∀ j ∈ K, y j = a j - b j + d j)
    (h₁ : ∀ j ∈ K, |r j| ≤ 1/4) (h₂ : ∀ j ∈ K, |y j| ≤ 1/16)
    (ho : -(∑ j ∈ D, b j) ≤ 0) :
    (∑ j ∈ K, (-2*(r j-y j)+C*((r j)^2+(y j)^2))) ≤
      2*(D \ K).card + 2*|∑ j ∈ D, v j| +
      (1+8*C)*(∑ j ∈ D, ((a j)^2+(b j)^2+(v j)^2)) +
      (2+C)*(∑ j ∈ K, (|e j|+|g j|+|d j|)) := by
  let E (j) := (a j)^2+(b j)^2+(v j)^2
  let B (j) := 2*b j+2*v j
  let F (j) := |e j|+|g j|+|d j|
  have h (j) (hj : j ∈ K) :
      -2*(r j-y j)+C*((r j)^2+(y j)^2) ≤
        -B j + (1+8*C)*E j + (2+C)*F j := by
    refine (signed_row hC (hr j hj) (hy j hj) (h₁ j hj) (h₂ j hj)).trans_eq ?_
    unfold B E F
    ring
  have hs := sum_le_sum h
  conv_rhs at hs => rw [sum_add_distrib,sum_add_distrib,sum_neg_distrib,← mul_sum,← mul_sum]
  have ht : -(∑ j ∈ D, B j) ≤ 2*|∑ j ∈ D, v j| := by
    unfold B
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    linarith only [ho,neg_le_abs (∑ j ∈ D, v j)]
  have he : (∑ j ∈ D \ K, B j) ≤ 2*(D \ K).card + (1+8*C)*(∑ j ∈ D \ K, E j) :=
    omitted a b v hC _
  rw [← sum_sdiff hk] at ht
  change _ ≤ _ + (1+8*C)*(∑ j ∈ D, E j) + (2+C)*(∑ j ∈ K, F j)
  rw [← sum_sdiff (f:=E) hk]
  linarith only [hs,ht,he]

/-- The contribution of a residual bounded in target units. -/
theorem residual_sum (z : Fin k → ℝ) {θ δ : ℝ} (hθ : 0 < θ)
    (hz : ∀ j ∈ K, |z j| ≤ δ) :
    (∑ j ∈ K, (z j)^2/θ) ≤ K.card*δ^2/θ := by
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ hθ.le
  simpa only [sum_const,nsmul_eq_mul,sq_abs] using
    sum_le_sum (s:=K) (fun j hj => pow_le_pow_left₀ (abs_nonneg _) (hz j hj) 2)

end Slicing.Paper.SignedFall
end
end

@[expose] public section

/-! # §9.1. Normalizations of the signed estimate and the residual estimate -/
noncomputable section
namespace Slicing.Paper.SignedFall
open Finset
variable {t s L W X a V A θ δ : ℝ}

/-- Here s = T^ς. This form avoids fractional powers in the algebra. -/
def scale (t s X W : ℝ) := t*X/s + W/(t^2*s)

theorem scale_eq (ht : 0 < t) (ς : ℝ) (X W : ℝ) :
    scale t (t^ς) X W = t^(1-ς)*X + t^(-2-ς)*W := by
  rw [scale,Real.rpow_sub ht,Real.rpow_one,Real.rpow_sub ht,
    Real.rpow_neg ht.le,Real.rpow_ofNat]
  ring

theorem small_terms (ht : 1 ≤ t) (hs : 1 ≤ s) (hst : s ≤ t)
    (hX : 0 ≤ X) (hW : 0 ≤ W) :
    X + W/(t^3*s) ≤ scale t s X W ∧
    X/s + W/(t^2*s) ≤ scale t s X W := by
  have htp := zero_lt_one.trans_le ht
  have hsp := zero_lt_one.trans_le hs
  refine ⟨add_le_add ((le_div_iff₀ hsp).mpr ?_)
    (div_le_div_of_nonneg_left hW (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 2 ≤ 3)) hsp.le)),?_⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hst hX
  · exact add_le_add (div_le_div_of_nonneg_right (le_mul_of_one_le_left hX ht) hsp.le) le_rfl

/-- The common tolerance L^(-9/5) dominates the terminal, matching
and Gaussian errors. Constants can be absorbed for sufficiently large L. -/
theorem tolerance (ht : 1 ≤ t) (hst : s ≤ t) (hL : t^3 ≤ L) :
    L^(-9/5:ℝ)*t*s*L ≤ 1 := by
  have hL1 := (one_le_pow₀ ht (n:=3)).trans hL
  have hl := zero_lt_one.trans_le hL1
  have hc : t*s ≤ L^((4:ℝ)/5) := by
    have h₁ : t*s ≤ t^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hst (zero_le_one.trans ht)
    refine h₁.trans ?_
    have hh := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0:ℝ) ≤ 4/5)
    rw [← Real.rpow_natCast_mul (zero_le_one.trans ht)] at hh
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le ht (by norm_num : ((2:ℕ):ℝ) ≤ ↑(3:ℕ)*(4/5:ℝ))).trans hh
  rw [mul_assoc _ t s]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity))
    hl.le).trans_eq ?_
  rw [← Real.rpow_add hl,show (-9/5:ℝ)+4/5 = -1 by norm_num,Real.rpow_neg_one,
    inv_mul_cancel₀ hl.ne']

theorem small_linear (ht : 0 < t) (hs : 0 < s) (hL : 0 < L) (hX : 0 ≤ X)
    (hV : 0 ≤ V) (ha : 1/L ≤ a) (hw : t^2*(a*V) ≤ W) (hδ : δ*t*s*L ≤ 1) :
    δ*(t*V) ≤ scale t s X W := by
  have h : δ*t*s ≤ a := ((le_div_iff₀ hL).mpr hδ).trans ha
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ t*X/s))
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hV) (sq_nonneg t)).trans hw)

theorem small_quadratic (ht : 0 < t) (hs : 0 < s) (hL : 0 < L)
    (ha : 1/L ≤ a) (hA : 0 ≤ A) (hθ : θ⁻¹ ≤ A*L*t^2)
    (hd : 0 ≤ δ) (hδ : δ*t*s*L ≤ 1) :
    (3*δ)^2/θ ≤ 9*A*(a/s^2) := by
  have h : (δ*t*s*L)^2 ≤ 1 := (pow_le_pow_left₀ (by positivity) hδ 2).trans_eq (one_pow _)
  have h' : δ^2*L*t^2 ≤ a/s^2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right ha (sq_nonneg _))
    field_simp
    linarith only [h]
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left hθ (sq_nonneg _)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 9*A))

end Slicing.Paper.SignedFall
end
end

@[expose] public section

/-! # §9.1. The two sets of falls and the data of a late signing -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix SignedFall
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} (u : Signing s w r)

/-- The list D for both chains, before any signing failures. -/
def falls (_u : Signing s w r) :=
  (s.q.ordinary \ r.X).filter fun j => w.fall s.q.ordinary j

/-- The list K ∩ D. The incoming ordinary condition is already part of D. -/
def passingFalls := u.falls ∩ u.ordinary

def fallRatio (_u : Signing s w r) (Y : Fin n → ℝ) (j : Fin k) :=
  (s.d.v j ⬝ᵥ Y) / w.g j

def fallResidual (ζ Y : Fin n → ℝ) (j : Fin k) :=
  (u.delta j - s.d.v j ⬝ᵥ ζ - s.d.v j ⬝ᵥ Y) / s.target j

theorem passing_sub : u.passingFalls ⊆ u.falls := inter_subset_left

theorem fall_target {j : Fin k} (hj : j ∈ u.falls) : 0 < s.target j :=
  (r.rows.ordinary_target (mem_sdiff.mp (mem_filter.mp hj).1).1).1

theorem fall_omitted :
    ((u.falls \ u.passingFalls).card:ℝ) ≤ (u.earlier.card:ℝ) + u.last.card := by
  have h : (u.falls \ u.passingFalls) ⊆ u.earlier ∪ u.last := by
    intro j hj
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hj
    by_contra he
    have hne := not_or.mp (mt mem_union.mpr he)
    exact hn (mem_inter.mpr ⟨hd,u.mem_ordinary.mpr ⟨(mem_sdiff.mp (mem_filter.mp hd).1).2,hne⟩⟩)
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

/-- The row corrections and the decomposition of the rounding error.
The four vectors are chosen before the outgoing test. Only the
correction Y below may depend on the test. -/
structure FallParts (u : Signing s w r) where
  ξ : Fin n → ℝ
  ζ : Fin n → ℝ
  G : Fin n → ℝ
  endξ : Fin n → ℝ
  G₀ζ : Fin k → ℝ
  Yb : Fin n → ℝ
  split : ∀ j ∈ u.falls, u.delta j = s.d.v j ⬝ᵥ ξ + s.d.v j ⬝ᵥ ζ + s.d.v j ⬝ᵥ G

namespace FallParts
variable {u} (p : u.FallParts)

/-- The reserved terminal and G₁ terms. -/
def tail (j : Fin k) := u.fallRatio p.ζ j - p.G₀ζ j

/-- The difference from matching A(I − R_end)ξ, in input score units. -/
def mismatch (Y : Fin n → ℝ) (j : Fin k) :=
  s.d.v j ⬝ᵥ Y - s.d.v j ⬝ᵥ p.ξ + s.d.v j ⬝ᵥ p.endξ

theorem delta_split {j : Fin k} (hj : j ∈ u.falls) :
    u.delta j / w.g j = u.fallRatio p.ξ j + p.G₀ζ j + p.tail j + u.fallRatio p.G j := by
  rw [p.split j hj,tail]
  unfold fallRatio
  ring

theorem Y_split (Y : Fin n → ℝ) (j : Fin k) :
    u.fallRatio Y j = u.fallRatio p.ξ j - u.fallRatio p.endξ j + p.mismatch Y j / w.g j := by
  unfold fallRatio mismatch
  ring

theorem residual_split (Y : Fin n → ℝ) {j : Fin k} (hj : j ∈ u.falls) :
    u.fallResidual p.ζ Y j =
      s.d.v j ⬝ᵥ p.endξ / s.target j + s.d.v j ⬝ᵥ p.G / s.target j -
      p.mismatch Y j / s.target j := by
  rw [fallResidual,p.split j hj,mismatch]
  ring

end FallParts

/-- Estimates at the input to (59) and (60). A single A majorizes the
absolute constants in (35), (53), (54), and the counts of failures.
The positive tolerance δ majorizes all three errors in target units. -/
structure FallBounds (u : Signing s w r) (p : u.FallParts) (o : OrderData N n k)
    (D A θ δ : ℝ) (Y : Fin n → ℝ) : Prop where
  hD : 1 < D
  hA : 1 ≤ A
  hθ : 0 < θ
  invθ : θ⁻¹ ≤ A*L N*T N^2
  hd : 0 ≤ δ
  tolerance : δ*T N*T N^(varsigma N D)*L N ≤ 1
  ha : 1/L N ≤ s.d.a
  hV : 0 ≤ w.V
  hW : T N^2*(s.d.a*w.V) ≤ s.W w o
  count : (u.falls.card:ℝ) ≤ A*w.V
  eq35 : (∑ j ∈ u.falls, |s.target j/w.g j|) ≤ A*(T N*w.V)
  orient : -(∑ j ∈ u.falls, u.fallRatio p.endξ j) ≤ 0
  eq54 : (∑ j ∈ u.falls, (u.fallRatio p.ξ j)^2) +
      (∑ j ∈ u.falls, (u.fallRatio p.endξ j)^2) ≤ A*(s.W w o/(T N^2*T N^(varsigma N D)))
  reserve_sq : (∑ j ∈ u.falls, (p.G₀ζ j)^2) ≤ A*(u.X/T N^(varsigma N D))
  reserve_sum : |∑ j ∈ u.falls, p.G₀ζ j| ≤ A*scale (T N) (T N^(varsigma N D)) u.X (s.W w o)
  reserve_tail : (∑ j ∈ u.passingFalls, |p.tail j|) ≤
      A*scale (T N) (T N^(varsigma N D)) u.X (s.W w o)
  earlier : (u.earlier.card:ℝ) ≤ u.X
  last : (u.last.card:ℝ) ≤ A*(u.X/T N^(varsigma N D) + s.W w o/(T N^3*T N^(varsigma N D)))
  fixed : ∀ j ∈ u.passingFalls, |u.fallRatio p.Yb j| ≤ 1/32
  variable_part : ∀ j ∈ u.passingFalls, |u.fallRatio (Y-p.Yb) j| ≤ 1/32
  gaussian : ∀ j ∈ u.passingFalls, |s.d.v j ⬝ᵥ p.G / s.target j| ≤ δ
  terminal : ∀ j ∈ u.passingFalls, |s.d.v j ⬝ᵥ p.endξ / s.target j| ≤ δ
  matching : ∀ j ∈ u.passingFalls, |p.mismatch Y j / s.target j| ≤ δ

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # Section 10. The row inequality with the fixed linear correction (63)

Start from the cancellation after changing the reference score to g + y.
The positive semidefinite reserve in the prescribed covariance only
increases the incoming logarithm. In the early comparison y is zero.
For the late comparison restore the coefficient fixed before the test. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame
open Manuscript (massFree log_scaled)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {d : LogData n k} (t : d.Test) (Y : Fin n → ℝ) {θ : ℝ} {j : Fin k}

def error63 (θ : ℝ) (j : Fin k) :=
  let g := w.g j + s.d.v j ⬝ᵥ Y
  let δ := (u.delta j - s.d.v j ⬝ᵥ Y) / g
  1000*(|δ| + (s.d.ε/g)^2 + δ^2/θ)*
    (((s.d.v j ⬝ᵥ t.D)^2 + quad t.S (s.d.v j))/g^2)

theorem eps_ratio63 (hj : j ∈ u.ordinary) (he : s.d.ε = 1/(N:ℝ)^10) :
    (s.d.ε/w.g j)^2 ≤ 1/(N:ℝ)^14 := by
  have hn : (0:ℝ) < N := by
    apply Nat.cast_pos.mpr
    apply Nat.pos_of_ne_zero
    intro hz
    have := s.q.hl
    norm_num [hz,L] at this
  have hf := r.floor j (u.mem_ordinary.mp hj).1
  change 1/(N:ℝ)^3 ≤ |r.g j| at hf
  rw [u.score_eq] at hf
  rw [← sq_abs,abs_div,abs_of_pos s.d.eps_pos,he]
  refine (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hf) 2).trans_eq ?_
  field_simp

theorem row63 (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε^2 ≤ (w.g j + s.d.v j ⬝ᵥ Y)^2)
    (hr : |(u.delta j - s.d.v j ⬝ᵥ Y)/(w.g j + s.d.v j ⬝ᵥ Y)| ≤ 1/4)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    u.psiOut t j ≤ u.psiHat t Y (u.prescribedU t Y θ) j +
      u.coeff63 j (s.d.v j ⬝ᵥ Y) * (s.d.v j ⬝ᵥ t.D) + u.error63 t Y θ j := by
  let y := s.d.v j ⬝ᵥ Y
  have hg := sq_pos_iff.mp ((sq_pos_of_pos s.d.eps_pos).trans_le he)
  have hh : u.after j / (w.g j+y) - 1 = (u.delta j-y)/(w.g j+y) := by
    rw [div_sub_one hg,after,add_sub_add_left_eq_sub]
  have hs := quad_nn t.ok.2.1 (s.d.v j)
  have h := log_scaled hg (show |u.after j/(w.g j+y)-1| ≤ 1/4 by rwa [hh])
    (u.rowFloor_pos hpos).le (u.rowFloor_le hunit) he hs hθ hθ' (u.Zout_pos t hpos)
  rw [hh] at h
  refine h.trans (add_le_add (add_le_add (sub_le_sub ?_ le_rfl) le_rfl) le_rfl)
  have he' := s.d.eps_pos
  apply Real.log_le_log (by positivity)
  rw [Zin,dotProduct_add,add_comm (s.d.v j ⬝ᵥ t.D),← add_assoc (w.g j),
    add_assoc _ (quad t.S (s.d.v j)) (θ*(s.d.v j ⬝ᵥ t.D)^2)]
  exact add_le_add (add_le_add le_rfl (u.reserve_D t Y hθ.le j)) le_rfl

theorem row63_early (o : OrderData N n k) (Y₀ : Finset (Fin k)) (Yb : Fin n → ℝ)
    (hearly : s.late = false) (hj : j ∈ u.linearRows o Y₀)
    (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    u.psiOut t j ≤ u.psiIn t 0 (u.prescribedU t 0 θ) j +
      u.coeff63 j (u.fixedShift o Yb j) * (s.d.v j ⬝ᵥ t.D) +
      1000*(|u.delta j / w.g j| + 1/(N:ℝ)^14 + (u.delta j/w.g j)^2/θ)*
        u.testSize63 t j := by
  have hj' := (u.mem_linearRows o Y₀ hj).1
  have hge := sq_pos_of_ne_zero (u.g_ne_zero63 o Y₀ hj)
  have he' := u.eps_ratio63 hj' he
  have hN : (1:ℝ) ≤ N := by
    apply Nat.one_le_cast.mpr
    apply Nat.pos_of_ne_zero
    intro hz
    have := s.q.hl
    norm_num [hz,L] at this
  have hε : s.d.ε^2 ≤ (w.g j)^2 := by
    rw [← div_le_one hge,← div_pow]
    exact he'.trans (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hN) |>.trans_eq (by norm_num))
  have h := u.row63 t 0 hpos hunit (by simpa using hε)
    (by simpa using u.success_rel hj') hθ hθ'
  simp only [psiHat,dotProduct_zero,add_zero,error63,sub_zero] at h
  rw [u.fixedShift_early o Yb hearly]
  have hT : 0 ≤ u.testSize63 t j := div_nonneg
    (add_nonneg (sq_nonneg _) (quad_nn t.ok.2.1 _)) hge.le
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl he') le_rfl) (by norm_num)) hT))

theorem row63_fixed (o : OrderData N n k) (Yb : Fin n → ℝ)
    (hj : j ∈ u.ordinary) (hpos : 0 < massFree (s.d.v j) u.J)
    (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε^2 ≤ (w.g j + s.d.v j ⬝ᵥ Y)^2)
    (hr : |(u.delta j - s.d.v j ⬝ᵥ Y)/(w.g j + s.d.v j ⬝ᵥ Y)| ≤ 1/4)
    (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hb : |u.fixedShift o Yb j/w.g j| ≤ 1/2)
    (hy : |(s.d.v j ⬝ᵥ Y)/w.g j| ≤ 1/2) :
    u.psiOut t j ≤ u.psiHat t Y (u.prescribedU t Y θ) j +
      u.coeff63 j (u.fixedShift o Yb j) * (s.d.v j ⬝ᵥ t.D) + u.error63 t Y θ j +
      8*|((s.d.v j ⬝ᵥ Y) - u.fixedShift o Yb j)/w.g j| * |(s.d.v j ⬝ᵥ t.D)/w.g j| := by
  have h := u.row63 t Y hpos hunit he hr hθ hθ'
  have h' := (abs_le.mp (u.replace63 hj hb hy (s.d.v j ⬝ᵥ t.D))).1
  linarith only [h,h']

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # Section 10, page 26. Equation (64) for arbitrary outgoing tests

The estimate retains the sign of the first variation. The quadratic
error is proportional to min(1,√Tⱼ), with a separate numerator error
only on the large tests. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Outgoing
open Manuscript (massFree)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {d : LogData n k} (t : d.Test) (Y : Fin n → ℝ) {θ H : ℝ} {j : Fin k}

def test64 (_u : Signing s w r) {d : LogData n k} (t : d.Test) (j : Fin k) : ℝ × ℝ :=
  ((s.d.v j ⬝ᵥ t.D)/w.g j,Real.sqrt (quad t.S (s.d.v j)) / |w.g j|)

theorem test64_sq (j : Fin k) :
    (u.test64 t j).2^2 = quad t.S (s.d.v j)/(w.g j)^2 := by
  simp only [test64,div_pow,sq_abs,Real.sq_sqrt (quad_nn t.ok.2.1 _)]

theorem test64_norm (j : Fin k) :
    (u.test64 t j).1^2 + (u.test64 t j).2^2 = u.testSize63 t j := by
  rw [u.test64_sq,test64,testSize63]
  exact (congrArg (fun x => x + quad t.S (s.d.v j)/(w.g j)^2)
    (div_pow _ _ _)).trans (add_div _ _ _).symm

def square64 (j : Fin k) :=
  102448*((u.delta j/w.g j)^2 + (u.fallRatio Y j)^2)*min 1 (Real.sqrt (u.testSize63 t j))
    + 32*(1/(N:ℝ)^14)

theorem prescribedZ_pos (hθ : 0 ≤ θ) (j : Fin k) :
    0 < u.Zin t Y (u.prescribedU t Y θ) j := by
  have h := u.reserve_D t Y hθ j
  have h' : 0 ≤ quad (u.prescribedU t Y θ) (s.d.v j) :=
    (add_nonneg (quad_nn t.ok.2.1 _) (mul_nonneg hθ (sq_nonneg _))).trans h
  rw [Zin]
  exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_pos s.d.eps_pos)

theorem eq64_of_num (hj : j ∈ u.ordinary)
    (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hθ : 0 < θ) (hy : |u.fallRatio Y j| ≤ 1/4)
    (hH : 0 ≤ H)
    (hnum : 1/4 < |(u.test64 t j).1| →
      Real.log (u.Zout t j / u.Zin t Y (u.prescribedU t Y θ) j) ≤ H) :
    u.psiOut t j - u.psiHat t Y (u.prescribedU t Y θ) j ≤
      (u.delta j/w.g j-u.fallRatio Y j)*F64 (u.test64 t j) +
      u.square64 t Y j + if 1/4 < |(u.test64 t j).1| then H else 0 := by
  have hg := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp hj).1)
  have hε := u.eps_ratio63 hj he
  have hd := u.success_rel hj
  have hS := le_trans (le_add_of_nonneg_right
    (mul_nonneg hθ.le (sq_nonneg (s.d.v j ⬝ᵥ t.D)))) (u.reserve_D t Y hθ.le j)
  unfold fallRatio at hy
  apply signed_interpolate (t := (u.test64 t j).1) (s := (u.test64 t j).2) _ _ hH
  · intro ht
    have h := signed_small hg ht (u.test64_sq t j) hd hy (u.rowFloor_pos hpos).le
      (u.rowFloor_le hunit) hS
    rw [radius] at h
    rw [psiOut,Zout,psiHat,Zin,dotProduct_add,add_comm (s.d.v j ⬝ᵥ t.D),← add_assoc,
      after,square64,←u.test64_norm,←add_assoc]
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hε (by norm_num)))
  · intro ht
    have hm : 1/4 ≤ min 1 (Real.sqrt (u.testSize63 t j)) :=
      le_min (by norm_num) (ht.le.trans (Real.le_sqrt_of_sq_le (by
        rw [sq_abs,← u.test64_norm]
        exact le_add_of_nonneg_right (sq_nonneg _))))
    have hm' := mul_le_mul_of_nonneg_left hm
      (add_nonneg (sq_nonneg (u.delta j/w.g j)) (sq_nonneg (u.fallRatio Y j)))
    have h := hnum ht
    rw [Real.log_div (u.Zout_pos t hpos).ne' (u.prescribedZ_pos t Y hθ.le j).ne'] at h
    have hl := signed_denominator hg hd hy s.d.ε (u.rowFloor j)
    rw [psiOut,psiHat,square64,after]
    unfold fallRatio at hm' ⊢
    linarith only [h,hl,hε,hm',sq_nonneg (u.delta j/w.g j),
      sq_nonneg ((s.d.v j ⬝ᵥ Y)/w.g j),sq_nonneg (s.d.ε/w.g j)]

theorem eq64 (hj : j ∈ u.ordinary)
    (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hθ : 0 < θ) (hy : |u.fallRatio Y j| ≤ 1/4) :
    u.psiOut t j - u.psiHat t Y (u.prescribedU t Y θ) j ≤
      (u.delta j/w.g j-u.fallRatio Y j)*F64 (u.test64 t j) +
      u.square64 t Y j + if 1/4 < |(u.test64 t j).1| then
        16*(u.delta j/w.g j-u.fallRatio Y j)^2/θ else 0 := by
  refine u.eq64_of_num t Y hj hpos hunit he hθ hy (by positivity) ?_
  intro ht
  have ha : s.d.v j ⬝ᵥ t.D ≠ 0 := by
    intro hz
    norm_num [test64,hz] at ht
  have hg := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp hj).1)
  refine (u.eq62_D t Y hpos hunit hθ ha).trans ?_
  change 1/4 < |(s.d.v j ⬝ᵥ t.D)/w.g j| at ht
  have h := pow_le_pow_left₀ (by norm_num) ht.le 2
  rw [sq_abs,div_pow (s.d.v j ⬝ᵥ t.D),le_div_iff₀ (sq_pos_of_ne_zero hg)] at h
  rw [fallRatio,← sub_div,div_pow,← mul_div_assoc]
  field_simp
  rw [div_le_div_iff₀ (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hg)]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (u.delta j - s.d.v j ⬝ᵥ Y))]

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # Section 10. Linear comparison at a corrected reference, page 26

Write A, B for the corrected and outgoing denominators. The relative
change of the two ratios minus the linear part is an exact rational
function whose numerator contains only t², T and tT. Keeping T in its
denominator gives min(T,1) uniformly in the test variance. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Real
variable {r y t S e f : ℝ}

theorem late_coeffs (hr : |r| ≤ 1/4) (hy : |y| ≤ 1/4) (hf : f^2 ≤ e^2) :
    let A := (1+y)^2+e^2
    let B := (1+r)^2+f^2
    let q := |r-y|+e^2
    |(A-B)/B| ≤ 6*q ∧ |2*(1+r)/B-2*(1+y)/A| ≤ 52*q := by
  let A := (1+y)^2+e^2
  let B := (1+r)^2+f^2
  let q := |r-y|+e^2
  change |(A-B)/B| ≤ 6*q ∧ |2*(1+r)/B-2*(1+y)/A| ≤ 52*q
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  have ha : 1/2 ≤ A := by unfold A; linarith only [hy₁,sq_nonneg (y+1/4),sq_nonneg e]
  have hb : 1/2 ≤ B := by unfold B; linarith only [hr₁,sq_nonneg (r+1/4),sq_nonneg f]
  have hap : 0 < A := by linarith only [ha]
  have hbp : 0 < B := by linarith only [hb]
  have hqp : 0 ≤ q := by unfold q; positivity
  have hd : |(A-B)/B| ≤ 6*q := by
    rw [abs_div,abs_of_pos hbp,div_le_iff₀ hbp,
      show A-B = (e^2-f^2)-(r-y)*(2+r+y) by unfold A B; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hf),abs_mul]
    have h : |2+r+y| ≤ 3 := abs_le.mpr
      ⟨by linarith only [hr₁,hy₁],by linarith only [hr₂,hy₂]⟩
    have h₀ := mul_le_mul_of_nonneg_left hb hqp
    unfold q at h₀ ⊢
    linarith only [h₀,mul_le_mul_of_nonneg_left h (abs_nonneg (r-y)),sq_nonneg e,sq_nonneg f]
  have h₁ : |2*(r-y)/B| ≤ 4*q := by
    rw [abs_div,abs_mul,abs_of_pos hbp,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ hbp]
    have h₀ := mul_le_mul_of_nonneg_left hb hqp
    unfold q at h₀ ⊢
    linarith only [h₀,sq_nonneg e]
  have h₂ : |2*(1+y)/A| ≤ 8 := by
    rw [abs_div,abs_of_pos hap,div_le_iff₀ hap]
    exact abs_le.mpr ⟨by linarith only [hy₁,ha],by linarith only [hy₂,ha]⟩
  refine ⟨hd,?_⟩
  rw [show 2*(1+r)/B-2*(1+y)/A = 2*(r-y)/B + 2*(1+y)/A*((A-B)/B) by
    field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith only [h₁,mul_le_mul h₂ hd (abs_nonneg _) (by norm_num)]

private theorem late_identity {A B Q c d : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hd : 0 < A+2*c*t+Q) :
    let a := 2*d/B-2*c/A
    (((B+2*d*t+Q)/B)/((A+2*c*t+Q)/A))-1 =
      a*t + (((A-B)/B-a*t)*Q-2*c*a*t^2)/(A+2*c*t+Q) := by
  dsimp only
  rw [div_div_eq_mul_div]
  apply mul_right_cancel₀ hd.ne'
  rw [sub_mul,add_mul _ (_ / (A+2*c*t+Q)),div_mul_cancel₀ _ hd.ne',div_mul_cancel₀ _ hd.ne']
  field_simp
  ring

private theorem late_remainder {a b q D Q : ℝ} (ha : |a| ≤ 52*q) (hb : |b| ≤ 6*q)
    (hq : 0 ≤ q) (hy : |y| ≤ 1/4) (ht : |t| ≤ 1/4)
    (hQ : t^2 ≤ Q) (hD : 1/4 ≤ D) (hD' : Q ≤ D) :
    ((b-a*t)*Q-2*(1+y)*a*t^2)/D ≤ 1000*q*min 1 Q := by
  have hQ' := (sq_nonneg t).trans hQ
  have hD₀ : 0 < D := by linarith only [hD]
  have ha' := abs_le.mp ha
  have h₁ : b-a*t ≤ 19*q := by
    have h := mul_le_mul ha ht (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h
    linarith only [(abs_le.mp h).1,(abs_le.mp hb).2]
  have h₂ : |2*(1+y)*a| ≤ 156*q := by
    rw [abs_mul]
    have hy' : |2*(1+y)| ≤ 3 := abs_le.mpr
      ⟨by linarith only [(abs_le.mp hy).1],by linarith only [(abs_le.mp hy).2]⟩
    exact (mul_le_mul hy' ha (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h₃ : (b-a*t)*Q-2*(1+y)*a*t^2 ≤ 175*q*Q := by
    linarith only [mul_le_mul_of_nonneg_right h₁ hQ',
      mul_le_mul_of_nonneg_right (abs_le.mp h₂).1 (sq_nonneg t),
      mul_le_mul_of_nonneg_left hQ hq]
  rw [div_le_iff₀ hD₀]
  rcases le_total 1 Q with h|h
  · rw [min_eq_left h,mul_one]
    linarith only [h₃,mul_le_mul_of_nonneg_left hD' hq,mul_nonneg hq hQ']
  · rw [min_eq_right h]
    linarith only [h₃,mul_le_mul_of_nonneg_left hD (mul_nonneg hq hQ'),mul_nonneg hq hQ']

theorem late_small (hr : |r| ≤ 1/4) (hy : |y| ≤ 1/4) (ht : |t| ≤ 1/4)
    (hf : f^2 ≤ e^2) (hs : 0 ≤ S) :
    Real.log ((1+r+t)^2+S+f^2) - Real.log ((1+r)^2+f^2) ≤
      Real.log ((1+y+t)^2+S+e^2) - Real.log ((1+y)^2+e^2) +
      (2*(1+r)/((1+r)^2+f^2)-2*(1+y)/((1+y)^2+e^2))*t +
        1000*(|r-y|+e^2)*min 1 (t^2+S) := by
  have hp : 0 < 1+r := by linarith only [(abs_le.mp hr).1]
  have hq : 0 < 1+y := by linarith only [(abs_le.mp hy).1]
  have hz : 0 < 1+r+t := by linarith only [(abs_le.mp hr).1,(abs_le.mp ht).1]
  have ha : 0 < (1+y)^2+e^2 := by positivity
  have hb : 0 < (1+r)^2+f^2 := by positivity
  have hc : 0 < (1+r+t)^2+S+f^2 := by positivity
  have hd : 1/4 ≤ (1+y+t)^2+S+e^2 := by
    linarith only [(abs_le.mp hy).1,(abs_le.mp ht).1,sq_nonneg (y+t+1/2),hs,sq_nonneg e]
  have hd' : 0 < (1+y+t)^2+S+e^2 := by linarith only [hd]
  have hd'' : t^2+S ≤ (1+y+t)^2+S+e^2 := by
    have h : t^2 ≤ (1+y+t)^2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [ht,(abs_le.mp hy).1,(abs_le.mp ht).1]) 2
    linarith only [h,sq_nonneg e]
  have h := Real.log_le_sub_one_of_pos (div_pos (div_pos hc hb) (div_pos hd' ha))
  rw [Real.log_div (div_pos hc hb).ne' (div_pos hd' ha).ne',
    Real.log_div hc.ne' hb.ne', Real.log_div hd'.ne' ha.ne'] at h
  have hi := late_identity (t:=t) (Q:=t^2+S) (c:=1+y) (d:=1+r) ha hb
    (by linarith only [hd'])
  dsimp only at hi
  rw [show (1+r)^2+f^2+2*(1+r)*t+(t^2+S) = (1+r+t)^2+S+f^2 by ring,
    show (1+y)^2+e^2+2*(1+y)*t+(t^2+S) = (1+y+t)^2+S+e^2 by ring] at hi
  obtain ⟨hb',ha'⟩ := late_coeffs hr hy hf
  have hrm := late_remainder ha' hb' (by positivity) hy ht (le_add_of_nonneg_right hs) hd hd''
  linarith only [h,hi,hrm]

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! # Section 10. Late comparisons in parent score units -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Real
variable {g Δ y α e f S S' H : ℝ}

private theorem late_log_scale (hg : g ≠ 0) (_hu : |y/g| ≤ 1/4) (he : 0 < e)
    (hs : 0 ≤ S) (α : ℝ) :
    Real.log ((1+y/g+α/g)^2+S/g^2+(e/g)^2) - Real.log ((1+y/g)^2+(e/g)^2) =
      Real.log ((g+y+α)^2+S+e^2) - Real.log ((g+y)^2+e^2) := by
  rw [show 1+y/g = (g+y)/g by rw [add_div,div_self hg],← add_div,
    div_pow,div_pow,div_pow,← add_div,← add_div,← add_div,
    Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity)]
  ring

private theorem late_slope_scale (hg : g ≠ 0) (he : 0 < e) (α y : ℝ) :
    2*(1+y/g)/((1+y/g)^2+(e/g)^2)*(α/g) = slope (g+y) e*α := by
  rw [show 1+y/g = (g+y)/g by rw [add_div,div_self hg],div_pow,div_pow,← add_div,slope]
  field_simp

theorem late_small_scaled (hg : g ≠ 0) (hr : |Δ/g| ≤ 1/4) (hy : |y/g| ≤ 1/4)
    (ht : |α/g| ≤ 1/4) (hf : 0 < f) (he : f ≤ e)
    (hs : 0 ≤ S) (hs' : S ≤ S') :
    Real.log ((g+Δ+α)^2+S+f^2) - Real.log ((g+Δ)^2+f^2) ≤
      Real.log ((g+y+α)^2+S'+e^2) - Real.log ((g+y)^2+e^2) +
      (slope (g+Δ) f-slope (g+y) e)*α +
        1000*(|Δ/g-y/g|+(e/g)^2)*min 1 ((α^2+S)/g^2) := by
  have he' := hf.trans_le he
  have hh : (f/g)^2 ≤ (e/g)^2 := by
    rw [div_pow,div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hf.le he 2) (sq_nonneg _)
  have h := late_small hr hy ht hh (div_nonneg hs (sq_nonneg g))
  rw [late_log_scale hg hr hf hs,late_log_scale hg hy he' hs,sub_mul,
    late_slope_scale hg hf,late_slope_scale hg he',← sub_mul,div_pow α,
    ← add_div] at h
  exact h.trans (add_le_add (add_le_add
    (sub_le_sub (Real.log_le_log (by positivity) (add_le_add (add_le_add le_rfl hs') le_rfl))
      le_rfl) le_rfl) le_rfl)

theorem late_slope_bound (hg : g ≠ 0) (hr : |Δ/g| ≤ 1/4) (hy : |y/g| ≤ 1/4)
    (hf : 0 < f) (he : f ≤ e) (α : ℝ) :
    |(slope (g+Δ) f-slope (g+y) e)*α| ≤
      52*(|Δ/g-y/g|+(e/g)^2)*|α/g| := by
  have hh : (f/g)^2 ≤ (e/g)^2 := by
    rw [div_pow,div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hf.le he 2) (sq_nonneg _)
  rw [sub_mul,←late_slope_scale hg hf,←late_slope_scale hg (hf.trans_le he),
    ←sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (late_coeffs hr hy hh).2 (abs_nonneg _)

theorem late_denominator (hg : g ≠ 0) (hr : |Δ/g| ≤ 1/4) (hy : |y/g| ≤ 1/4)
    (hf : 0 < f) (he : f ≤ e) :
    Real.log ((g+y)^2+e^2) - Real.log ((g+Δ)^2+f^2) ≤
      6*(|Δ/g-y/g|+(e/g)^2) := by
  have he' := hf.trans_le he
  have hh : (f/g)^2 ≤ (e/g)^2 := by
    rw [div_pow,div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hf.le he 2) (sq_nonneg _)
  have h := (abs_le.mp (late_coeffs hr hy hh).1).2
  rw [show 1+Δ/g = (g+Δ)/g by rw [add_div,div_self hg],
    show 1+y/g = (g+y)/g by rw [add_div,div_self hg],
    div_pow,div_pow,div_pow,div_pow,←add_div,←add_div,←sub_div,
    div_div_div_cancel_right₀ (sq_pos_of_ne_zero hg).ne',sub_div,
    div_self (by positivity)] at h
  rw [←Real.log_div (by positivity) (by positivity),div_pow]
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans h

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! # Section 10. Linear and heavy late rows

Large tests use the numerator comparison separately. For small tests
the factor 1/θ never enters these estimates. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Outgoing
open Manuscript (massFree)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {d : LogData n k} (t : d.Test) (Y : Fin n → ℝ) {θ H : ℝ} {j : Fin k}

def diff63 (j : Fin k) := |u.delta j/w.g j-u.fallRatio Y j|+1/(N:ℝ)^14

def linErr (H : ℝ) (j : Fin k) :=
  if 1/4 < |(u.test64 t j).1| then
    6*u.diff63 Y j + H + 52*u.diff63 Y j*|(u.test64 t j).1|
  else 1000*u.diff63 Y j*min 1 (u.testSize63 t j)

def heavyErr (H : ℝ) (j : Fin k) :=
  if 1/4 < |(u.test64 t j).1| then 6*u.diff63 Y j + H
  else 1013*u.diff63 Y j

theorem late_slope (hj : j ∈ u.ordinary)
    (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hy : |u.fallRatio Y j| ≤ 1/4) :
    |u.coeff63 j (s.d.v j ⬝ᵥ Y) * (s.d.v j ⬝ᵥ t.D)| ≤
      52*u.diff63 Y j*|(u.test64 t j).1| := by
  have hg := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp hj).1)
  exact (late_slope_bound hg (u.success_rel hj) hy (u.rowFloor_pos hpos)
    (u.rowFloor_le hunit) (s.d.v j ⬝ᵥ t.D)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (u.eps_ratio63 hj he)) (by norm_num)) (abs_nonneg _))

theorem late_small_row (hj : j ∈ u.ordinary)
    (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hθ : 0 < θ) (hy : |u.fallRatio Y j| ≤ 1/4)
    (ht : |(u.test64 t j).1| ≤ 1/4) :
    u.psiOut t j - u.psiHat t Y (u.prescribedU t Y θ) j ≤
      u.coeff63 j (s.d.v j ⬝ᵥ Y) * (s.d.v j ⬝ᵥ t.D) +
      1000*u.diff63 Y j*min 1 (u.testSize63 t j) := by
  have hg := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp hj).1)
  have hS := le_trans (le_add_of_nonneg_right
    (mul_nonneg hθ.le (sq_nonneg (s.d.v j ⬝ᵥ t.D)))) (u.reserve_D t Y hθ.le j)
  have hs := quad_nn t.ok.2.1 (s.d.v j)
  have h := late_small_scaled hg (u.success_rel hj) hy ht (u.rowFloor_pos hpos)
    (u.rowFloor_le hunit) hs hS
  rw [psiOut,psiHat,Zout,Zin,dotProduct_add,add_comm (s.d.v j ⬝ᵥ t.D),← add_assoc,
    sub_le_iff_le_add',←add_assoc]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (u.eps_ratio63 hj he)) (by norm_num))
    (by positivity)))

theorem late_large_row (hj : j ∈ u.ordinary)
    (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hθ : 0 < θ) (hy : |u.fallRatio Y j| ≤ 1/4)
    (hnum : Real.log (u.Zout t j / u.Zin t Y (u.prescribedU t Y θ) j) ≤ H) :
    u.psiOut t j - u.psiHat t Y (u.prescribedU t Y θ) j ≤ 6*u.diff63 Y j + H := by
  have hg := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp hj).1)
  have hl := late_denominator hg (u.success_rel hj) hy (u.rowFloor_pos hpos)
    (u.rowFloor_le hunit)
  have hd : Real.log ((w.g j + s.d.v j ⬝ᵥ Y)^2+s.d.ε^2) -
      Real.log ((u.after j)^2+(u.rowFloor j)^2) ≤ 6*u.diff63 Y j :=
    hl.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (u.eps_ratio63 hj he)) (by norm_num))
  rw [Real.log_div (u.Zout_pos t hpos).ne' (u.prescribedZ_pos t Y hθ.le j).ne'] at hnum
  rw [psiOut,psiHat]
  linarith only [hnum,hd]

theorem late_heavy_row (hj : j ∈ u.ordinary)
    (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hθ : 0 < θ) (hy : |u.fallRatio Y j| ≤ 1/4)
    (hnum : 1/4 < |(u.test64 t j).1| →
      Real.log (u.Zout t j / u.Zin t Y (u.prescribedU t Y θ) j) ≤ H) :
    u.psiOut t j - u.psiHat t Y (u.prescribedU t Y θ) j ≤ u.heavyErr t Y H j := by
  rw [heavyErr]
  split
  · exact u.late_large_row t Y hj hpos hunit he hθ hy (hnum ‹_›)
  · have ht := le_of_not_gt (by assumption : ¬1/4 < |(u.test64 t j).1|)
    have h := u.late_small_row t Y hj hpos hunit he hθ hy ht
    have h₁ := (abs_le.mp (u.late_slope t Y hj hpos hunit he hy)).2
    have h₂ : 0 ≤ u.diff63 Y j := by unfold diff63; positivity
    linarith only [h,h₁,mul_le_mul_of_nonneg_left ht h₂,
      mul_le_mul_of_nonneg_left (min_le_left 1 (u.testSize63 t j)) h₂]

theorem late_linear_row (o : OrderData N n k) (Yb : Fin n → ℝ) (hj : j ∈ u.ordinary)
    (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hθ : 0 < θ) (hy : |u.fallRatio Y j| ≤ 1/4)
    (hb : |u.fixedShift o Yb j/w.g j| ≤ 1/2)
    (hnum : 1/4 < |(u.test64 t j).1| →
      Real.log (u.Zout t j / u.Zin t Y (u.prescribedU t Y θ) j) ≤ H) :
    u.psiOut t j - u.psiHat t Y (u.prescribedU t Y θ) j ≤
      u.coeff63 j (u.fixedShift o Yb j)*(s.d.v j ⬝ᵥ t.D) +
      (u.linErr t Y H j +
        8*|((s.d.v j ⬝ᵥ Y)-u.fixedShift o Yb j)/w.g j| * |(u.test64 t j).1|) := by
  have h : u.psiOut t j - u.psiHat t Y (u.prescribedU t Y θ) j ≤
      u.coeff63 j (s.d.v j ⬝ᵥ Y)*(s.d.v j ⬝ᵥ t.D) + u.linErr t Y H j := by
    rw [linErr]
    split
    · have h := u.late_large_row t Y hj hpos hunit he hθ hy (hnum ‹_›)
      linarith only [h,(abs_le.mp (u.late_slope t Y hj hpos hunit he hy)).1]
    · exact u.late_small_row t Y hj hpos hunit he hθ hy (le_of_not_gt ‹_›)
  have hr := (abs_le.mp (u.replace63 hj hb (hy.trans (by norm_num : (1:ℝ)/4 ≤ 1/2))
    (s.d.v j ⬝ᵥ t.D))).1
  rw [test64]
  dsimp only
  linarith only [h,hr]

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # Section 10. Omitting and reinserting rows

The same variance appears in the upper and lower comparisons. Consequently
the second temporary list with small displacement has a uniform estimate
even at arbitrarily large variance. Choosing a scale other than one is
useful for an incoming exception that becomes ordinary. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Frame
namespace Outgoing
variable {g Δ α y f e S θ a b A B scale : ℝ}

theorem lower_incoming (hθ : 0 < θ) (hθ' : θ ≤ 1) (hs : 0 ≤ S)
    (g α y e f : ℝ) :
    θ/4*(g^2+e^2+S) ≤ (g+(α+y))^2 + (θ*(f^2+y^2)+(S+θ*α^2)) + e^2 := by
  have hg : g^2 ≤ 4*((g+(α+y))^2+α^2+y^2) := by
    linarith only [sq_nonneg (g+2*(α+y)),sq_nonneg (α-y),sq_nonneg (g+(α+y))]
  linarith only [mul_le_mul_of_nonneg_left hg hθ.le,
    mul_le_mul_of_nonneg_right hθ' (sq_nonneg (g+(α+y))),
    mul_le_mul_of_nonneg_right hθ' (sq_nonneg e),mul_le_mul_of_nonneg_right hθ' hs,
    sq_nonneg e,hs,mul_nonneg hθ.le (sq_nonneg f)]

theorem gap_outgoing (hg : g ≠ 0) (hr : |Δ/g| ≤ 1/4) (he : e^2 ≤ g^2) (f : ℝ) :
    g^2+e^2 ≤ 4*((g+Δ)^2+f^2) := by
  have h : 3/4 ≤ (g+Δ)/g := by
    rw [add_div,div_self hg]
    linarith only [(abs_le.mp hr).1]
  have h' := pow_le_pow_left₀ (by norm_num) h 2
  rw [div_pow (g+Δ) g,le_div_iff₀ (sq_pos_of_ne_zero hg)] at h'
  linarith only [h',he,sq_nonneg g,sq_nonneg f]

theorem upper_outgoing (hg : g ≠ 0) (hr : |Δ/g| ≤ 1/4) (hs : 0 ≤ S) (hf : f^2 ≤ e^2)
    (α : ℝ) : (g+Δ+α)^2+S+f^2 ≤ 4*(1+(α/g)^2)*(g^2+e^2+S) := by
  have h : |(g+Δ)/g| ≤ 5/4 := by
    rw [add_div,div_self hg]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hr])
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,div_pow,div_le_iff₀ (sq_pos_of_ne_zero hg)] at h'
  have hα : (α/g)^2*g^2 = α^2 := by field_simp
  linarith only [h',sq_nonneg g,sq_nonneg (g+Δ-α),sq_nonneg α,hs,hf,sq_nonneg e,hα,
    mul_nonneg (sq_nonneg (α/g)) (sq_nonneg e),mul_nonneg (sq_nonneg (α/g)) hs]

theorem omit_scalar (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 < θ) (hscale : 1 ≤ scale) (hs : 0 ≤ S)
    (hl : θ/4*(A+S) ≤ a) (hg : A ≤ 4*B) (hu : b ≤ 4*(1+α^2)*(A+S)) :
    (Real.log b-Real.log B) - (Real.log a-Real.log A) ≤ Real.log (64*scale/θ)+α^2/scale := by
  have hscale' : 0 < scale := by linarith only [hscale]
  have h₁ : b/a ≤ 16*(scale+α^2)/θ := by
    rw [div_le_div_iff₀ ha hθ]
    have h := mul_le_mul_of_nonneg_right hscale (show 0 ≤ θ*(A+S) by positivity)
    linarith only [h,mul_le_mul_of_nonneg_right hu hθ.le,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ scale+α^2 by positivity)]
  have h₂ : A/B ≤ 4 := (div_le_iff₀ hB).mpr hg
  have h := Real.log_le_log (by positivity : 0 < b/a*(A/B))
    (mul_le_mul h₁ h₂ (by positivity) (by positivity))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div hb.ne' ha.ne',
    Real.log_div hA.ne' hB.ne',
    show 16*(scale+α^2)/θ*4 = (64*scale/θ)*(1+α^2/scale) by field_simp; ring,
    Real.log_mul (by positivity) (by positivity)] at h
  linarith only [h,Real.log_le_sub_one_of_pos (show 0 < 1+α^2/scale by positivity)]

end Outgoing
namespace Signing
open Outgoing
open Manuscript (massFree)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {d : LogData n k} (t : d.Test) (Y : Fin n → ℝ) {θ scale : ℝ} {j : Fin k}

theorem Zin_lower (hθ : 0 < θ) (hθ' : θ ≤ 1) (j : Fin k) :
    θ/4*((w.g j)^2+s.d.ε^2+quad t.S (s.d.v j)) ≤
      u.Zin t Y (u.prescribedU t Y θ) j := by
  rw [Zin,u.prescribed_quad,dotProduct_add]
  exact lower_incoming hθ hθ' (quad_nn t.ok.2.1 _) _ _ _ _ _

theorem omitted_late (hθ : 0 < θ) (hθ' : θ ≤ 1) (j : Fin k) :
    0 ≤ u.psiIn t Y (u.prescribedU t Y θ) j + Real.log (4/θ) := by
  have hp : 0 < (w.g j)^2+s.d.ε^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos s.d.eps_pos)
  have h := Real.log_le_log (show 0 < θ/4*((w.g j)^2+s.d.ε^2) by positivity)
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (quad_nn t.ok.2.1 (s.d.v j)))
      (show 0 ≤ θ/4 by positivity)).trans (u.Zin_lower t Y hθ hθ' j))
  rw [Real.log_mul (by positivity) hp.ne',Real.log_div hθ.ne' (by norm_num)] at h
  rw [psiIn,Real.log_div (by norm_num) hθ.ne']
  linarith only [h]

theorem omit_row (hj : j ∈ u.ordinary)
    (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hscale : 1 ≤ scale) :
    u.psiOut t j - u.psiIn t Y (u.prescribedU t Y θ) j ≤
      Real.log (64*scale/θ) + (u.test64 t j).1^2/scale := by
  have hg := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp hj).1)
  have hN : (1:ℝ) ≤ N := by
    apply Nat.one_le_cast.mpr
    apply Nat.pos_of_ne_zero
    intro hz
    have := s.q.hl
    norm_num [hz,L] at this
  have hε : s.d.ε^2 ≤ (w.g j)^2 := by
    rw [← div_le_one (sq_pos_of_ne_zero hg),← div_pow]
    exact (u.eps_ratio63 hj he).trans
      ((one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hN)).trans_eq (by norm_num))
  have hs := quad_nn t.ok.2.1 (s.d.v j)
  have hf := pow_le_pow_left₀ (u.rowFloor_pos hpos).le (u.rowFloor_le hunit) 2
  have hgap := gap_outgoing hg (u.success_rel hj) hε (u.rowFloor j)
  have htop := upper_outgoing hg (u.success_rel hj) hs hf (s.d.v j ⬝ᵥ t.D)
  have h₁ : 0 < (w.g j)^2+s.d.ε^2 := by positivity
  have h₂ : 0 < (w.g j+u.delta j)^2+(u.rowFloor j)^2 := by linarith only [hgap,h₁]
  exact omit_scalar h₁ h₂ (u.prescribedZ_pos t Y hθ.le j) (u.Zout_pos t hpos)
    hθ hscale hs (u.Zin_lower t Y hθ hθ' j) hgap htop

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 10. Removal of the correction in the linear form

Apply maximality at D* − vY, simultaneously for every v in [1/2,1].
On each retained row the two first variations cancel. The remaining
logarithmic sum runs only over the complementary list. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Frame
namespace Outgoing
variable {g y e v : ℝ}

theorem log_cancel_shift (hg : g ≠ 0) (hy : |y/g| ≤ 1/4) (he : 0 < e) :
    Real.log (g^2+e^2) - Real.log ((g+y)^2+e^2) ≤
      -slope g e*y + 18*(y/g)^2 := by
  let A := g^2+e^2
  let B := (g+y)^2+e^2
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hg₂ := sq_pos_of_ne_zero hg
  have h₁ : g^2 ≤ A := le_add_of_nonneg_right (sq_nonneg _)
  have h₂ : g^2 ≤ 2*B := by
    have h : 3/4 ≤ (g+y)/g := by
      rw [add_div,div_self hg]
      linarith only [(abs_le.mp hy).1]
    have h' := pow_le_pow_left₀ (by norm_num) h 2
    rw [div_pow (g+y) g,le_div_iff₀ hg₂] at h'
    unfold B
    linarith only [h',hg₂,sq_nonneg e]
  have h₃ : (B-A)^2 ≤ 9*g^2*y^2 := by
    have h : |2+y/g| ≤ 3 :=
      abs_le.mpr ⟨by linarith only [(abs_le.mp hy).1],by linarith only [(abs_le.mp hy).2]⟩
    rw [show B-A = (2+y/g)*g*y by unfold A B; field_simp; ring,mul_pow,mul_pow]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs,show (3:ℝ)^2 = 9 by norm_num] at h'
  have h₄ : (B-A)^2/(A*B) ≤ 18*(y/g)^2 := by
    rw [div_pow,←mul_div_assoc,div_le_div_iff₀ (by positivity) hg₂]
    have h := mul_le_mul h₁ h₂ hg₂.le ha.le
    linarith only [mul_le_mul_of_nonneg_right h₃ hg₂.le,
      mul_le_mul_of_nonneg_right h (sq_nonneg y)]
  have h₅ : A/B-1 = -slope g e*y - y^2/A + (B-A)^2/(A*B) := by
    rw [slope]
    change A/B-1 = -(2*g/A)*y - y^2/A + (B-A)^2/(A*B)
    field_simp
    unfold A B
    ring
  change Real.log A - Real.log B ≤ _
  rw [← Real.log_div ha.ne' hb.ne']
  exact (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans
    (by linarith only [h₄,h₅,div_nonneg (sq_nonneg y) ha.le])

theorem log_cancel (hg : g ≠ 0) (hy : |y/g| ≤ 1/4) (he : 0 < e)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v*(Real.log (g^2+e^2)-Real.log ((g+y)^2+e^2)) ≤
      (Real.log ((g-v*y)^2+e^2)-Real.log (g^2+e^2)) + v*36*(y/g)^2 := by
  have h : |(-(v*y))/g| ≤ 1/4 := by
    rw [neg_div,abs_neg,mul_div_assoc,abs_mul,abs_of_nonneg hv]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv').trans hy
  have h₁ := log_cancel_shift hg h he
  rw [←sub_eq_add_neg,neg_div,mul_div_assoc,neg_sq,mul_pow] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (log_cancel_shift hg hy he) hv
  have h₃ : v^2 ≤ v := by nlinarith
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (sq_nonneg (y/g))]

end Outgoing
namespace Move
variable {n k : ℕ} {m : MoveData n k} (w : Move m) (Y : Fin n → ℝ) {v : ℝ}

def trajectory (v : ℝ) (j : Fin k) :=
  Real.log ((w.g j - v*(m.d.v j ⬝ᵥ Y))^2+m.d.ε^2) - Real.log ((w.g j)^2+m.d.ε^2)

theorem trajectory_eq (v : ℝ) :
    (∑ j, w.trajectory Y v j) =
      m.d.Fx (w.Dstar-v • Y) 0 - m.d.Fx w.Dstar 0 := by
  simp only [trajectory,g_eq,LogData.Fx,quad,Matrix.zero_mulVec,dotProduct_zero,add_zero,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,sum_sub_distrib,add_sub_assoc]

theorem trajectory_feasible (hD : ‖w.Dstar‖ ≤ 7*m.d.r/8) (hY : ‖Y‖ ≤ m.d.r/8)
    (hv : 0 ≤ v) (hv' : v ≤ 1) : ‖w.Dstar-v • Y‖ ≤ m.d.r := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv]
  linarith only [hD,hY,mul_le_of_le_one_left (norm_nonneg Y) hv']

theorem test_back (hv : ‖w.Dstar-v • Y‖ ≤ m.d.r) :
    v*w.Az Y + (∑ j, w.trajectory Y v j) ≤
      m.penalties (w.Dstar-v • Y) - m.penalties w.Dstar +
      3/2*m.d.a*m.d.p*v^2*(∑ i, (Y i)^2) := by
  have h := w.maximal _ hv
  have hs : (∑ i, ((w.Dstar-v • Y) i)^2) =
      (∑ i, (w.Dstar i)^2) - 2*v*(w.Dstar ⬝ᵥ Y) + v^2*(∑ i, (Y i)^2) := by
    simp only [dotProduct,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [MoveData.objective,MoveData.objective,hs,map_sub,map_smul,smul_eq_mul] at h
  rw [w.trajectory_eq,Az_apply,MoveData.penalties,MoveData.penalties]
  linarith only [h]

end Move
namespace Signing
open Outgoing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {d : LogData n k} (t : d.Test) (Y : Fin n → ℝ)
  (K : Finset (Fin k)) {v : ℝ}

def liftRest (_u : Signing s w r) (Y : Fin n → ℝ) (K : Finset (Fin k)) (v : ℝ) :=
  s.data.penalties (w.Dstar-v • Y) - s.data.penalties w.Dstar +
    3/2*s.d.a*s.d.p*v^2*(∑ i, (Y i)^2) -
    (∑ j ∈ univ \ K, w.trajectory Y v j)

def liftErr (v : ℝ) := u.liftRest Y K v / v + 36*∑ j ∈ K, (u.fallRatio Y j)^2

theorem remove_lift (U : Cov n) (hk : K ⊆ u.ordinary)
    (hy : ∀ j ∈ K, |u.fallRatio Y j| ≤ 1/4)
    (hv : 1/2 ≤ v) (hv' : v ≤ 1) (hbox : ‖w.Dstar-v • Y‖ ≤ s.d.r) :
    (∑ j ∈ K, u.psiHat t Y U j) + w.Az Y ≤
      (∑ j ∈ K, u.psiIn t Y U j) + u.liftErr Y K v := by
  have hv₀ : 0 < v := by linarith only [hv]
  have hr (j) (hj : j ∈ K) :
      v*(u.psiHat t Y U j - u.psiIn t Y U j) ≤
        w.trajectory Y v j + v*36*(u.fallRatio Y j)^2 := by
    rw [psiHat,psiIn,sub_sub_sub_cancel_left]
    have hg := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp (hk hj)).1)
    exact log_cancel hg (hy j hj) s.d.eps_pos hv₀.le hv'
  have h := sum_le_sum hr
  rw [←mul_sum,sum_sub_distrib,sum_add_distrib,←mul_sum] at h
  have h' := w.test_back Y hbox
  rw [←sum_sdiff (subset_univ K)] at h'
  have h'' : v*w.Az Y + (∑ j ∈ K, w.trajectory Y v j) ≤ u.liftRest Y K v := by
    rw [liftRest,le_sub_iff_add_le]
    convert h' using 1
    ring
    rfl
  rw [liftErr,add_comm (u.liftRest Y K v / v),←add_assoc,←sub_le_iff_le_add',le_div_iff₀ hv₀]
  linarith only [h,h'']

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 10, pages 25–27. Removing rows while keeping one functional

The summand of (63) remains fixed through all omissions and refinements of
the large numerator estimate. The fallback numerator below uses just (62). -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Outgoing
open scoped Classical
open Manuscript (massFree)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (o : OrderData N n k) (Y₀ : Finset (Fin k)) (Yb : Fin n → ℝ)
  {d : LogData n k} (t : d.Test) (Y : Fin n → ℝ) {θ H scale : ℝ} {j : Fin k}

def term63 (j : Fin k) :=
  if j ∈ u.linearRows o Y₀ then u.coeff63 j (u.fixedShift o Yb j) * (s.d.v j ⬝ᵥ t.D)
  else 0

theorem term63_sum : (∑ j ∈ u.ordinary, u.term63 o Y₀ Yb t j) =
    u.correction63 t o Y₀ Yb := by
  have hs : u.ordinary.filter (· ∈ u.linearRows o Y₀) = u.linearRows o Y₀ := by
    ext j
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(u.mem_linearRows o Y₀ h).1,h⟩⟩
  unfold term63
  rw [←sum_filter,hs]
  rfl

def skippedErr (scale θ : ℝ) (j : Fin k) :=
  Real.log (64*scale/θ) + (u.test64 t j).1^2/scale +
    if j ∈ u.linearRows o Y₀ then 78*|(u.test64 t j).1| else 0

theorem skipped_row (hj : j ∈ u.ordinary)
    (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hscale : 1 ≤ scale)
    (hb : j ∈ u.linearRows o Y₀ → |u.fixedShift o Yb j / w.g j| ≤ 1/4) :
    u.psiOut t j - u.psiIn t Y (u.prescribedU t Y θ) j ≤
      u.term63 o Y₀ Yb t j + u.skippedErr o Y₀ t scale θ j := by
  have h := u.omit_row t Y hj hpos hunit he hθ hθ' hscale
  rw [term63,skippedErr]
  split
  next hl =>
    have hN : (1:ℝ) ≤ N := by
      apply Nat.one_le_cast.mpr
      apply Nat.pos_of_ne_zero
      intro hz
      have := s.q.hl
      norm_num [hz,L] at this
    have he' : (s.d.ε/w.g j)^2 ≤ 1 := (u.eps_ratio63 hj he).trans
      ((one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hN)).trans_eq (by norm_num))
    have hg := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp hj).1)
    have hd := u.success_rel hj
    have hl' : |u.coeff63 j (u.fixedShift o Yb j) * (s.d.v j ⬝ᵥ t.D)| ≤
        78*|(u.test64 t j).1| := by
      refine (late_slope_bound hg hd (hb hl) (u.rowFloor_pos hpos) (u.rowFloor_le hunit)
        (s.d.v j ⬝ᵥ t.D)).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      linarith only [he',hd,hb hl,abs_sub (u.delta j/w.g j) (u.fixedShift o Yb j/w.g j)]
    linarith only [h,(abs_le.mp hl').1]
  · simpa only [add_zero,zero_add] using h

def fallbackNum (θ : ℝ) (j : Fin k) :=
  (u.delta j - s.d.v j ⬝ᵥ Y)^2 /
    (θ * (if j ∈ u.passingFalls then (s.d.v j ⬝ᵥ w.Dstar)^2 else (s.d.v j ⬝ᵥ t.D)^2))

theorem fallback_valid (hpos : 0 < massFree (s.d.v j) u.J)
    (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1) (hθ : 0 < θ)
    (h : j ∈ u.passingFalls ∨ 1/4 < |(u.test64 t j).1|) :
    Real.log (u.Zout t j / u.Zin t Y (u.prescribedU t Y θ) j) ≤
      u.fallbackNum t Y θ j := by
  rw [fallbackNum]
  split
  next hj => exact u.eq62_fall t Y hpos hunit hθ (mem_filter.mp (mem_inter.mp hj).1).2
  next hj =>
    apply u.eq62_D t Y hpos hunit hθ
    intro hz
    have hx := h.resolve_left hj
    norm_num [test64,hz] at hx

def fallDen (j : Fin k) :=
  Real.log ((w.g j+s.d.v j ⬝ᵥ Y)^2 + s.d.ε^2) -
    Real.log ((u.after j)^2+(u.rowFloor j)^2)

def keptErr (H : ℝ) (j : Fin k) :=
  if j ∈ u.passingFalls then u.fallDen Y j + H
  else if j ∈ u.linearRows o Y₀ then
    u.linErr t Y H j + 8*|((s.d.v j ⬝ᵥ Y)-u.fixedShift o Yb j)/w.g j| * |(u.test64 t j).1|
  else if j ∈ o.heavy then u.heavyErr t Y H j
  else (u.delta j/w.g j-u.fallRatio Y j)*F64 (u.test64 t j) +
    u.square64 t Y j + if 1/4 < |(u.test64 t j).1| then H else 0

theorem kept_row (hj : j ∈ u.ordinary)
    (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hθ : 0 < θ) (hy : |u.fallRatio Y j| ≤ 1/4)
    (hb : j ∈ u.linearRows o Y₀ → |u.fixedShift o Yb j/w.g j| ≤ 1/4)
    (hH : 0 ≤ H)
    (hnum : j ∈ u.passingFalls ∨ 1/4 < |(u.test64 t j).1| →
      Real.log (u.Zout t j / u.Zin t Y (u.prescribedU t Y θ) j) ≤ H) :
    u.psiOut t j - u.psiHat t Y (u.prescribedU t Y θ) j ≤
      u.term63 o Y₀ Yb t j + u.keptErr o Y₀ Yb t Y H j := by
  rw [keptErr,term63]
  by_cases hf : j ∈ u.passingFalls
  · have hnl : j ∉ u.linearRows o Y₀ := fun h =>
      (mem_filter.mp (u.mem_linearRows o Y₀ h).2).2 (mem_filter.mp (mem_inter.mp hf).1).2
    rw [ite_eq_right hnl,ite_eq_left hf,zero_add,psiOut,psiHat,fallDen]
    have h := hnum (Or.inl hf)
    rw [Real.log_div (u.Zout_pos t hpos).ne' (u.prescribedZ_pos t Y hθ.le j).ne'] at h
    linarith only [h]
  rw [ite_eq_right hf]
  by_cases hl : j ∈ u.linearRows o Y₀
  · rw [ite_eq_left hl,ite_eq_left hl]
    exact u.late_linear_row t Y o Yb hj hpos hunit he hθ hy ((hb hl).trans (by norm_num))
      (fun ht => hnum (Or.inr ht))
  rw [ite_eq_right hl,ite_eq_right hl,zero_add]
  split
  · exact u.late_heavy_row t Y hj hpos hunit he hθ hy (fun ht => hnum (Or.inr ht))
  exact u.eq64_of_num t Y hj hpos hunit he hθ hy hH (fun ht => hnum (Or.inr ht))

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # Section 10. The late row comparison entering Section 11

All rows are restored. Only the two lists of comparison errors depend
on the test. The same outgoing functional serves all tests, retained
sets, numerator refinements, and values of the interpolation parameter. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Outgoing
open Manuscript (massFree)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (o : OrderData N n k) (Y₀ : Finset (Fin k)) (Yb : Fin n → ℝ)
  {d : LogData n k} (t : d.Test) (Y : Fin n → ℝ) (K : Finset (Fin k))
  (scale H : Fin k → ℝ) {θ v : ℝ}

def lateTotal (θ v : ℝ) :=
  u.liftErr Y K v + u.eNext*Real.log (4/θ) +
    (∑ j ∈ K, u.keptErr o Y₀ Yb t Y (H j) j) +
    (∑ j ∈ u.ordinary \ K, u.skippedErr o Y₀ t (scale j) θ j)

theorem compare_late (hk : K ⊆ u.ordinary)
    (hpos : ∀ j ∈ u.ordinary, 0 < massFree (s.d.v j) u.J)
    (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hy : ∀ j ∈ K, |u.fallRatio Y j| ≤ 1/4)
    (hb : ∀ j ∈ u.linearRows o Y₀, |u.fixedShift o Yb j/w.g j| ≤ 1/4)
    (hscale : ∀ j ∈ u.ordinary \ K, 1 ≤ scale j)
    (hH : ∀ j ∈ K, 0 ≤ H j)
    (hnum : ∀ j ∈ K, j ∈ u.passingFalls ∨ 1/4 < |(u.test64 t j).1| →
      Real.log (u.Zout t j / u.Zin t Y (u.prescribedU t Y θ) j) ≤ H j)
    (hv : 1/2 ≤ v) (hv' : v ≤ 1) (hbox : ‖w.Dstar-v • Y‖ ≤ s.d.r) :
    (∑ j ∈ u.ordinary, u.psiOut t j) + w.Az Y ≤
      (∑ j, u.psiIn t Y (u.prescribedU t Y θ) j) + u.correction63 t o Y₀ Yb +
      u.lateTotal o Y₀ Yb t Y K scale H θ v := by
  have h₁ := sum_le_sum (s := K) fun j hj =>
    u.kept_row o Y₀ Yb t Y (hk hj) (hpos j (hk hj)) (hunit j) he hθ (hy j hj)
      (hb j) (hH j hj) (hnum j hj)
  have h₂ := sum_le_sum (s := u.ordinary \ K) fun j hj =>
    u.skipped_row o Y₀ Yb t Y (mem_sdiff.mp hj).1 (hpos j (mem_sdiff.mp hj).1)
      (hunit j) he hθ hθ' (hscale j hj) (hb j)
  have h₃ := u.remove_lift t Y K (u.prescribedU t Y θ) hk hy hv hv' hbox
  have h₄ := sum_le_sum (s := u.exceptions) fun j _ => u.omitted_late t Y hθ hθ' j
  rw [sum_sub_distrib,sum_add_distrib] at h₁ h₂
  rw [sum_const_zero,sum_add_distrib,sum_const,nsmul_eq_mul] at h₄
  have h₅ := u.term63_sum o Y₀ Yb t
  rw [←sum_sdiff hk] at h₅
  have h₆ : (∑ j, u.psiIn t Y (u.prescribedU t Y θ) j) =
      ((∑ j ∈ u.ordinary \ K, u.psiIn t Y (u.prescribedU t Y θ) j) +
       (∑ j ∈ K, u.psiIn t Y (u.prescribedU t Y θ) j)) +
      (∑ j ∈ u.exceptions, u.psiIn t Y (u.prescribedU t Y θ) j) := by
    rw [sum_sdiff hk,ordinary,sum_sdiff (subset_univ _)]
  rw [←sum_sdiff hk,lateTotal,eNext]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem late_rowEstimate (x : Height.Input w)
    (hk : K ⊆ u.ordinary) (hn : u.Normalized d)
    (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hθ : 0 < x.θ) (hθ' : x.θ ≤ 1)
    (hy : ∀ j ∈ K, |u.fallRatio x.Y j| ≤ 1/4)
    (hb : ∀ j ∈ u.linearRows o Y₀, |u.fixedShift o Yb j/w.g j| ≤ 1/4)
    (hscale : ∀ j ∈ u.ordinary \ K, 1 ≤ scale j)
    (hv : 1/2 ≤ v) (hv' : v ≤ 1)
    (hbox : ‖w.Dstar‖ ≤ 7*s.d.r/8) (hY : ‖x.Y‖ ≤ s.d.r/8)
    (hD : x.D = t.D) (hS : x.S = t.S) :
    u.RowEstimate o Y₀ Yb t x
      (u.lateTotal o Y₀ Yb t x.Y K scale (u.fallbackNum t x.Y x.θ) x.θ v) := by
  rw [RowEstimate,← u.prescribedU_eq t x hD hS]
  refine u.compare_late o Y₀ Yb t x.Y K scale _ hk (fun j _ => hn.pos j) hunit
    he hθ hθ' hy hb hscale ?_ (fun j _ => u.fallback_valid t x.Y (hn.pos j) (hunit j) hθ)
    hv hv' (w.trajectory_feasible x.Y hbox hY (by linarith only [hv]) hv')
  intro j _
  unfold fallbackNum
  split <;> positivity

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # Section 10. Averaging the omitted logarithms on [1/2,1]

For each test there is one parameter simultaneously bounding the sum
of the positive losses over the omitted list. The same sum can be used
for changes of the logarithmic penalty. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix MeasureTheory Clip
namespace Outgoing

def speed (x : ℝ) := (3 + xi x)/4

theorem speed_bounds (x : ℝ) : 1/2 ≤ speed x ∧ speed x ≤ 1 := by
  unfold speed
  obtain ⟨h₁,h₂⟩ := abs_le.mp (xi_bound x)
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem speed_small (g y : ℝ) {e u : ℝ} (he : 0 < e) (hu : 0 < u) :
    unif.real {x | (g-speed x*y)^2+e^2 ≤ u^2*(g^2+e^2)} ≤ 16*u := by
  by_cases h : 1/16 ≤ u
  · exact measureReal_le_one.trans (by linarith only [h])
  let R := Real.sqrt (g^2+e^2)
  have hp : 0 < R := by unfold R; positivity
  have hs : R^2 = g^2+e^2 := Real.sq_sqrt (by positivity)
  by_cases hy : R/4 ≤ |y|
  · have ha : 0 < |y/4| := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
      exact div_pos (lt_of_lt_of_le (by positivity) hy) (by norm_num)
    refine (measureReal_mono ?_).trans ((unif_interval (y/4) (g-3*y/4)
      (u*R) ha (by positivity)).trans ?_)
    · intro x hx
      change (g-speed x*y)^2+e^2 ≤ u^2*(g^2+e^2) at hx
      change |y/4*xi x-(g-3*y/4)| ≤ u*R
      rw [show y/4*xi x-(g-3*y/4) = -(g-speed x*y) by unfold speed; ring,abs_neg]
      apply abs_le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,hs]
      exact (le_add_of_nonneg_right (sq_nonneg e)).trans hx
    rw [div_le_iff₀ ha,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [mul_le_mul_of_nonneg_left hy hu.le]
  · have hz : {x | (g-speed x*y)^2+e^2 ≤ u^2*(g^2+e^2)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      change (g-speed x*y)^2+e^2 ≤ u^2*(g^2+e^2) at hx
      have hu' := pow_le_pow_left₀ hu.le (le_of_not_ge h) 2
      have hy' := pow_le_pow_left₀ (abs_nonneg y) (le_of_not_ge hy) 2
      rw [sq_abs,div_pow,hs] at hy'
      have hv := speed_bounds x
      have hv' : (speed x)^2 ≤ 1 := by nlinarith
      linarith only [hx,mul_le_mul_of_nonneg_right hu' (show 0 ≤ g^2+e^2 by positivity),
        hy',mul_le_mul_of_nonneg_right hv' (sq_nonneg y),sq_nonneg (g-2*speed x*y),
        sq_nonneg g,sq_pos_of_pos he]
    rw [hz,measureReal_empty]
    positivity

theorem speed_loss (g y : ℝ) {e : ℝ} (he : 0 < e) :
    let Z := fun x => max (Real.log (g^2+e^2)-Real.log ((g-speed x*y)^2+e^2)) 0
    Integrable Z unif ∧ (∫ x, Z x ∂unif) ≤ 32 := by
  let Z := fun x => max ((Real.log (g^2+e^2)-Real.log ((g-speed x*y)^2+e^2))/2) 0
  have hm : Measurable Z := by
    have hv : Measurable speed := by unfold speed; have := xi_continuous.measurable; fun_prop
    unfold Z
    fun_prop
  have hb (t : ℝ) (ht : 0 < t) :
      unif.real {x | t < Z x} ≤ 16*Real.exp (-t) := by
    refine (measureReal_mono ?_).trans (speed_small g y he (Real.exp_pos (-t)))
    intro x hx
    have h := (lt_max_iff.mp hx).resolve_right ht.not_gt
    change (g-speed x*y)^2+e^2 ≤ Real.exp (-t)^2*(g^2+e^2)
    calc
      _ = Real.exp (Real.log ((g-speed x*y)^2+e^2)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((-t + -t) + Real.log (g^2+e^2)) :=
        Real.exp_le_exp.mpr (by linarith only [h])
      _ = _ := by rw [Real.exp_add,Real.exp_add,Real.exp_log (by positivity),sq (Real.exp (-t))]
  obtain ⟨hi,hh⟩ := exp_tail_mean hm (fun _ => le_max_right _ _) (by norm_num) hb
  have heq (x : ℝ) : max (Real.log (g^2+e^2)-Real.log ((g-speed x*y)^2+e^2)) 0 =
      2*Z x := by
    unfold Z
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_zero]
    congr 1
    ring
  dsimp only
  simp_rw [heq]
  exact ⟨hi.const_mul _,by rw [integral_const_mul]; linarith only [hh]⟩

end Outgoing
namespace Move
open Outgoing
variable {n k : ℕ} {m : MoveData n k} (w : Move m) (Y : Fin n → ℝ)

theorem trajectory_choice (S : Finset (Fin k)) :
    ∃ v : ℝ, 1/2 ≤ v ∧ v ≤ 1 ∧
      (∑ j ∈ S, max (-(w.trajectory Y v j)) 0) ≤ 32*S.card := by
  let f := fun j x => max (-(w.trajectory Y (speed x) j)) 0
  have h (j) : Integrable (f j) unif ∧ (∫ x, f j x ∂unif) ≤ 32 := by
    simp only [f,trajectory,neg_sub]
    exact speed_loss _ _ m.d.eps_pos
  have hi : Integrable (fun x => ∑ j ∈ S, f j x) unif :=
    integrable_finsetSum _ (fun j _ => (h j).1)
  obtain ⟨x,hx⟩ := exists_le_integral hi
  refine ⟨speed x,(speed_bounds x).1,(speed_bounds x).2,hx.trans ?_⟩
  rw [integral_finsetSum S (fun j _ => (h j).1)]
  exact (sum_le_sum (s:=S) fun j _ => (h j).2).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_comm])

end Move
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 10. Controlling Φ on the retained rows

The symmetric bound (7) and nonnegativity suffice. Extrapolate in
the opposite direction for b equal steps. This gives a first term
Φ/b with a freely chosen absolute constant b. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open RealMove
variable {L p e τ g y : ℝ}

theorem extrapolate (f : ℝ → ℝ) (A : ℝ) (b : ℕ)
    (h : ∀ i : ℕ, i < b → f (i+1) + f (i-1) - 2*f i ≤ A) :
    (b:ℝ) * (f (-1)-f 0) + f b ≤ f 0 + b*(b+1:ℝ)/2*A := by
  have hd (i : ℕ) (hi : i ≤ b) :
      f (i:ℝ) - f (i-1) ≤ f 0-f (-1)+i*A := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ := h i hi
      have h₂ := ih (Nat.le_of_succ_le hi)
      rw [Nat.cast_succ,add_sub_cancel_right]
      linarith only [h₁,h₂]
  have hs (i : ℕ) (hi : i ≤ b) :
      (i:ℝ) * (f (-1)-f 0) + f i ≤ f 0 + i*(i+1:ℝ)/2*A := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ := hd (i+1) hi
      have h₂ := ih (Nat.le_of_succ_le hi)
      rw [Nat.cast_succ,add_sub_cancel_right] at h₁
      rw [Nat.cast_succ]
      linarith only [h₁,h₂]
  exact hs b le_rfl

def phiLiftCoeff (b : ℕ) := 16*(b+1:ℝ)*phiConstant + 4*(b:ℝ)^2

theorem phiLiftCoeff_nn (b : ℕ) : 0 ≤ phiLiftCoeff b := by
  have := phiConstant_pos
  unfold phiLiftCoeff
  positivity

theorem phi_retained (b : ℕ) (hb : 1 ≤ b) (hL : 0 < L) (hp : 0 < p) (he : 0 < e)
    (ht : 0 ≤ τ) (hg : g ≠ 0) (y : ℝ) :
    phiSummand L p e τ (g-y) - phiSummand L p e τ g ≤
      phiSummand L p e τ g / b + phiLiftCoeff b * τ * (y/g)^2 := by
  let F := phiSummand L p e τ
  have hF (x) : 0 ≤ F x ∧ F x ≤ τ := phiSummand_bounds hL hp ht x
  have hc := phiConstant_pos
  have hb' : 0 < (b:ℝ) := zero_lt_one.trans_le (by exact_mod_cast hb)
  have hg' := sq_pos_of_ne_zero hg
  by_cases h : (b:ℝ)*|y| ≤ |g|/2
  · let f := fun z : ℝ => F (g+z*y)
    have hu (i : ℕ) (hi : i < b) :
        f (i+1) + f (i-1) - 2*f i ≤ 32*(phiConstant*τ)*(y/g)^2 := by
      have h₁ : |(i:ℝ)*y| ≤ |g|/2 := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg i)]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) (abs_nonneg _)).trans h
      have h₂ : |g|/2 ≤ |g+(i:ℝ)*y| := by
        apply shifted_gap hg
        rw [abs_div,div_le_iff₀ (abs_pos.mpr hg)]
        linarith only [h₁]
      have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
      rw [div_pow,sq_abs,sq_abs] at h₃
      have h₄ : y^2 / ((g+(i:ℝ)*y)^2+e^2) ≤ 4*(y/g)^2 := by
        rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) hg']
        linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg y),
          mul_nonneg (sq_nonneg y) (sq_nonneg e)]
      have hz := phi_central hL hp he ht (g+i*y) y
      change F (g+(i+1:ℝ)*y) + F (g+(i-1:ℝ)*y) - 2*F (g+i*y) ≤ _
      rw [show g+(i+1:ℝ)*y = g+i*y+y by ring,show g+(i-1:ℝ)*y = g+i*y-y by ring]
      refine hz.trans ?_
      exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans h₄)
        (show 0 ≤ 8*(phiConstant*τ) by positivity)).trans_eq (by ring)
    have hz := extrapolate f _ b hu
    simp only [f,neg_one_mul,←sub_eq_add_neg,zero_mul,add_zero] at hz
    change F (g-y)-F g ≤ F g/b + _
    rw [←sub_le_iff_le_add,le_div_iff₀ hb',phiLiftCoeff]
    linarith only [hz,(hF (g+b*y)).1,
      mul_nonneg (show 0 ≤ (b:ℝ)^3*τ by positivity) (sq_nonneg (y/g))]
  · have hm := pow_le_pow_left₀ (by positivity) (le_of_not_ge h) 2
    rw [div_pow,sq_abs,mul_pow,sq_abs] at hm
    have h₁ : 1 ≤ 4*(b:ℝ)^2*(y/g)^2 := by
      rw [div_pow,←mul_div_assoc,le_div_iff₀ hg']
      linarith only [hm]
    have h₂ := mul_le_mul_of_nonneg_right h₁ ht
    have h₃ : 0 ≤ 16*(b+1:ℝ)*phiConstant*τ*(y/g)^2 := by positivity
    change F (g-y)-F g ≤ F g/b + _
    unfold phiLiftCoeff
    linarith only [(hF (g-y)).2,(hF g).1,div_nonneg (hF g).1 hb'.le,h₂,h₃]

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! # Section 10. Controlling Π during removal of the lift

Only decreases of the regularized score contribute. On omitted rows
the bound uses the same negative logarithm as the uniform estimate. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Real
variable {L T a c₁ cp e t f g y A B W b : ℝ}

def dropLog (g y e : ℝ) :=
  max (Real.log (g^2+e^2) - Real.log ((g-y)^2+e^2)) 0

theorem dropLog_nn (g y e : ℝ) : 0 ≤ dropLog g y e := le_max_right _ _

theorem dropLog_le (hg : g ≠ 0) (hy : |y/g| ≤ 1/4) (he : 0 < e) :
    dropLog g y e ≤ 8*|y/g| := by
  have h := log_cancel_shift hg (by rw [neg_div,abs_neg]; exact hy : |(-y)/g| ≤ 1/4) he
  rw [←sub_eq_add_neg,neg_div,neg_sq,neg_mul_neg] at h
  have hs : slope g e*y ≤ 2*|y/g| := by
    refine (le_abs_self _).trans ?_
    rw [slope,abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by positivity : 0 < g^2+e^2),abs_div]
    have ha := abs_pos.mpr hg
    rw [div_mul_eq_mul_div,←mul_div_assoc,div_le_div_iff₀ (by positivity) ha]
    rw [←sq_abs g]
    linarith only [mul_nonneg (abs_nonneg y) (sq_nonneg e)]
  have h₁ := mul_le_mul_of_nonneg_left hy (abs_nonneg (y/g))
  rw [←sq,sq_abs] at h₁
  exact max_le (by linarith only [h,hs,h₁,abs_nonneg (y/g)]) (by positivity)

private theorem psi_change (hT : 1 ≤ T) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (W : ℝ) :
    let D := max (log A - log B) 0
    let x := log (W / √A)
    let y := log (W / √B)
    psi T y - psi T x ≤ 2*T*D ∧
    psi T y - psi T x ≤ psi T x / b + (b+1)*D^2/4 := by
  let D := max (log A-log B) 0
  let x := log (W / √A)
  let y := log (W / √B)
  have ht := zero_lt_one.trans_le hT
  have hp (z : ℝ) : 0 ≤ psi T z := le_min (sq_nonneg _) (by positivity)
  have hd : 0 ≤ D := le_max_right _ _
  have hy : y-x ≤ D/2 := by
    unfold x y
    by_cases hw : W=0
    · rw [hw,zero_div,zero_div,sub_self]
      positivity
    rw [log_div hw (by positivity),log_div hw (by positivity),log_sqrt hA.le,log_sqrt hB.le]
    linarith only [show log A-log B ≤ D from le_max_left _ _]
  have hs : √(psi T y)-√(psi T x) ≤ D/2 := by
    rcases le_total x y with h|h
    · have hl := sqrt_psi_lipschitz hT y x
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hl
      exact (le_abs_self _).trans (hl.trans hy)
    rw [sqrt_psi hT,sqrt_psi hT]
    exact (sub_nonpos.mpr (min_le_min_right _ (max_le_max h le_rfl))).trans
      (by positivity)
  change psi T y - psi T x ≤ 2*T*D ∧ psi T y - psi T x ≤ psi T x/b + (b+1)*D^2/4
  constructor
  · have h : √(psi T y)+√(psi T x) ≤ 4*T := by
      rw [sqrt_psi hT,sqrt_psi hT]
      linarith only [min_le_right (max y 0) (2*T),min_le_right (max x 0) (2*T)]
    have hh := mul_le_mul hs h (by positivity) (by positivity)
    rw [mul_comm (_ - _) (_ + _),←sq_sub_sq,sq_sqrt (hp y),sq_sqrt (hp x)] at hh
    exact hh.trans_eq (by ring)
  · rw [←sub_le_iff_le_add,le_div_iff₀ hb]
    have h := pow_le_pow_left₀ (sqrt_nonneg _) (sub_le_iff_le_add'.mp hs) 2
    rw [sq_sqrt (hp y)] at h
    linarith only [mul_le_mul_of_nonneg_right h hb.le,
      sq_nonneg (2*√(psi T x)-b*D),sq_sqrt (hp x),congrArg (fun z => b*z) (sq_sqrt (hp x))]

theorem pi_omitted (hL : 0 < L) (hT : 1 ≤ T) (ha : 0 ≤ a) (ha' : a ≤ T/L)
    (hc : 0 ≤ cp) (he : 0 < e) (hf : 0 < f) (c₁ t g y : ℝ) :
    piRow L T a c₁ cp e t f (g-y) - piRow L T a c₁ cp e t f g ≤
      2*cp*dropLog g y e := by
  obtain ⟨hb,hb'⟩ := piB_bounds hL hT ha ha' hf
  have h := (psi_change hT zero_lt_one (show 0 < g^2+e^2 by positivity)
    (show 0 < (g-y)^2+e^2 by positivity) (piW L T c₁ t f)).1
  rw [piRow,piRow,←mul_sub]
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg hc hb)).trans ?_
  have ht := zero_lt_one.trans_le hT
  have hu := (le_div_iff₀ ht).mp hb'
  change cp*piB L T a f * (2*T*dropLog g y e) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hc (dropLog_nn g y e))]

theorem pi_retained (hb : 0 < b) (hL : 0 < L) (hT : 1 ≤ T) (ha : 0 ≤ a)
    (ha' : a ≤ T/L) (hc : 0 ≤ cp) (he : 0 < e) (hf : 0 < f)
    (hg : g ≠ 0) (hy : |y/g| ≤ 1/4) (c₁ t : ℝ) :
    piRow L T a c₁ cp e t f (g-y) - piRow L T a c₁ cp e t f g ≤
      piRow L T a c₁ cp e t f g / b + 16*(b+1)*cp/T*(y/g)^2 := by
  obtain ⟨hb₀,hb₁⟩ := piB_bounds hL hT ha ha' hf
  have h := (psi_change hT hb (show 0 < g^2+e^2 by positivity)
    (show 0 < (g-y)^2+e^2 by positivity) (piW L T c₁ t f)).2
  rw [piRow,piRow,←mul_sub]
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg hc hb₀)).trans ?_
  rw [mul_add,←mul_div_assoc]
  refine add_le_add le_rfl ?_
  have ht := zero_lt_one.trans_le hT
  have hd := pow_le_pow_left₀ (dropLog_nn g y e) (dropLog_le hg hy he) 2
  rw [mul_pow,sq_abs] at hd
  change cp*piB L T a f*((b+1)*(dropLog g y e)^2/4) ≤ _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hb₁ hc)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ b+1))
      (by norm_num : (0:ℝ)≤4)) (by positivity) (by positivity)).trans_eq ?_
  ring

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! # Section 10. Summing penalty changes over the two frozen masks -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix
namespace Outgoing
variable {k : ℕ}

theorem mask_change (K I : Finset (Fin k)) (f g F G : Fin k → ℝ) {b : ℝ}
    (hb : 0 < b) (hf : ∀ j ∈ I, 0 ≤ f j)
    (hF : ∀ j, 0 ≤ F j) (hG : ∀ j, 0 ≤ G j)
    (hk : ∀ j ∈ I, j ∈ K → g j - f j ≤ f j/b + F j)
    (ho : ∀ j ∈ I, j ∉ K → g j - f j ≤ G j) :
    (∑ j ∈ I, g j) - (∑ j ∈ I, f j) ≤
      (∑ j ∈ I, f j)/b + (∑ j ∈ K, F j) + (∑ j ∈ univ \ K, G j) := by
  let E := fun j => if j ∈ K then F j else G j
  have h (j) (hj : j ∈ I) : g j-f j ≤ f j/b+E j := by
    unfold E
    split
    next h => exact hk j hj h
    next h => exact (ho j hj h).trans (le_add_of_nonneg_left (div_nonneg (hf j hj) hb.le))
  have h' := sum_le_sum h
  rw [sum_sub_distrib,sum_add_distrib,←sum_div] at h'
  rw [add_assoc]
  refine h'.trans (add_le_add le_rfl ?_)
  refine (sum_le_sum_of_subset_of_nonneg (f:=E) (subset_univ I) ?_).trans_eq ?_
  · intro j _ _
    unfold E
    split
    · exact hF j
    exact hG j
  rw [←sum_sdiff (subset_univ K),add_comm]
  exact congrArg₂ (· + ·) (sum_congr rfl fun j hj => ite_eq_left hj)
    (sum_congr rfl fun j hj => ite_eq_right (mem_sdiff.mp hj).2)

end Outgoing
namespace Signing
open Outgoing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (Y : Fin n → ℝ) (K : Finset (Fin k)) {v : ℝ}

theorem phi_change (b : ℕ) (hb : 1 ≤ b) (hk : K ⊆ u.ordinary)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    s.Phi (s.x+(w.Dstar-v • Y)) - s.Phi w.z ≤
      s.Phi w.z/b + phiLiftCoeff b*s.τ * (∑ j ∈ K, (u.fallRatio Y j)^2) +
      (univ \ K).card*s.τ := by
  have hL := zero_lt_one.trans_le s.d.L_ge
  have hp := s.d.p_pos
  have hc := phiLiftCoeff_nn b
  have ht := s.ht
  rw [show w.z=s.x+w.Dstar from rfl,s.Phi_move,s.Phi_move,LogData.phiPenalty,LogData.phiPenalty]
  split
  next h =>
    simp only [Φ,dotProduct_sub,dotProduct_smul,smul_eq_mul,←add_sub_assoc,
      ←show ∀ j, w.g j = s.d.ell j+s.d.v j ⬝ᵥ w.Dstar from w.g_eq]
    rw [mul_sum,←nsmul_eq_mul,←sum_const]
    refine mask_change K _ _ _ _ (fun _ => s.τ) (zero_lt_one.trans_le (by exact_mod_cast hb))
      (fun j _ => (phiSummand_bounds hL hp ht _).1) (fun _ => by positivity)
      (fun _ => ht) ?_ ?_
    · intro j _ hj
      have hg := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp (hk hj)).1)
      refine (phi_retained b hb hL hp s.d.eps_pos ht hg (v*(s.d.v j ⬝ᵥ Y))).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      rw [mul_div_assoc,mul_pow,fallRatio]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    intro j _ _
    exact (sub_le_self _ (phiSummand_bounds hL hp ht _).1).trans (phiSummand_bounds hL hp ht _).2
  rw [sub_zero,zero_div]
  positivity

theorem pi_change (b : ℕ) (hb : 1 ≤ b) (hk : K ⊆ u.ordinary)
    (hy : ∀ j ∈ K, |u.fallRatio Y j| ≤ 1/4)
    (ha : 0 ≤ s.d.a) (hc : 0 ≤ s.cp) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    s.Pi (s.x+(w.Dstar-v • Y)) - s.Pi w.z ≤
      s.Pi w.z/b + 16*(b+1:ℝ)*s.cp/s.d.T * (∑ j ∈ K, (u.fallRatio Y j)^2) +
      2*s.cp * (∑ j ∈ univ \ K, max (-(w.trajectory Y v j)) 0) := by
  have hL := zero_lt_one.trans_le s.d.L_ge
  have hT : 1 ≤ s.d.T := by rw [s.hT]; exact s.q.tg
  have ht := s.T_pos
  have hb' : 0 < (b:ℝ) := zero_lt_one.trans_le (by exact_mod_cast hb)
  by_cases h : s.finalRange = false
  · rw [s.Pi_before h,s.Pi_before h,sub_zero,zero_div]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => le_max_right _ _))
  have h' : s.finalRange = true := by simpa using h
  have ha' : s.d.a ≤ s.d.T/s.d.L := by rw [s.hT,s.hL]; exact (s.final_iff.mp h').2
  have hf (j) (hj : j ∈ piRows s.d.L s.d.T s.q.ordinary s.q.rowRatio s.finalRange) :
      0 < s.q.rowRatio j := by
    rw [piRows,ite_eq_left h'] at hj
    exact lt_of_lt_of_le (by positivity : 0 < 1/(s.d.L*s.d.T)) (mem_filter.mp hj).2.1
  have hgj (j) : s.rows.g w.Dstar j = w.g j := (w.g_eq j).symm
  have hgj' (j) : s.rows.g (w.Dstar-v • Y) j = w.g j - v*(s.d.v j ⬝ᵥ Y) := by
    change s.d.ell j+s.d.v j ⬝ᵥ (w.Dstar-v • Y) = _
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,←add_sub_assoc]
    rw [w.g_eq]
    rfl
  rw [show w.z=s.x+w.Dstar from rfl,s.Pi_move,s.Pi_move,piPenalty,piPenalty,mul_sum,mul_sum]
  simp only [hgj,hgj']
  refine mask_change K _ _ _ _ _ hb' ?_ (fun _ => by positivity)
    (fun _ => mul_nonneg (by positivity) (le_max_right _ _)) ?_ ?_
  · intro j hj
    have hB := (piB_bounds hL hT ha ha' (hf j hj)).1
    exact mul_nonneg (mul_nonneg hc hB) (le_min (sq_nonneg _) (by positivity))
  · intro j hj hj'
    have hg := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp (hk hj')).1)
    have hsmall : |v*(s.d.v j ⬝ᵥ Y)/w.g j| ≤ 1/4 := by
      rw [mul_div_assoc,abs_mul,abs_of_nonneg hv]
      exact (mul_le_of_le_one_left (abs_nonneg _) hv').trans (hy j hj')
    refine (pi_retained hb' hL hT ha ha' hc s.d.eps_pos (hf j hj) hg hsmall
      s.c₁ (s.target j)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    rw [mul_div_assoc,mul_pow,fallRatio]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  intro j hj _
  rw [Move.trajectory,neg_sub]
  exact pi_omitted hL hT ha ha' hc s.d.eps_pos (hf j hj) _ _ _ _

end Signing
end Slicing.Paper
end
end
