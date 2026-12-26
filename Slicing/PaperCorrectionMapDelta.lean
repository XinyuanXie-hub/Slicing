module

public import Slicing.PaperCorrectionMapLists

@[expose] public section

/-! # §7. Optional deletions in a late preparation

The same face has to work for every test. The auxiliary tests can
contain both falling chains. Their potential is added before choosing
any column, so the count uses only the decrease along the common path. -/
noncomputable section
namespace Slicing.Paper.Correction
open Matrix Finset Slicing.Manuscript.MatrixDrop
variable {n m k b t l N : ℕ}

/-- A test on every surviving face together with a decreasing potential. -/
structure ColumnTest (n : ℕ) where
  score : ∀ {t : ℕ}, (Fin t ↪ Fin n) → Fin t → ℝ
  pot : ∀ {t : ℕ}, (Fin t ↪ Fin n) → ℝ
  nn : ∀ {t : ℕ} (e : Fin t ↪ Fin n) i, 0 ≤ score e i
  drop : ∀ {t : ℕ} (e : Fin (t+1) ↪ Fin n) (i : Fin (t+1)),
    score e i ≤ pot e - pot (i.succAboveEmb.trans e)

namespace ColumnTest

def empty (n : ℕ) : ColumnTest n where
  score _ _ := 0
  pot _ := 0
  nn _ _ := le_rfl
  drop _ _ := by simp

def join (p q : ColumnTest n) : ColumnTest n where
  score e i := p.score e i + q.score e i
  pot e := p.pot e + q.pot e
  nn e i := add_nonneg (p.nn e i) (q.nn e i)
  drop e i := by rw [add_sub_add_comm]; exact add_le_add (p.drop e i) (q.drop e i)

def total {α : Type*} (I : Finset α) (p : α → ColumnTest n) : ColumnTest n where
  score e i := ∑ j ∈ I, (p j).score e i
  pot e := ∑ j ∈ I, (p j).pot e
  nn e i := sum_nonneg fun j _ => (p j).nn e i
  drop e i := by rw [← sum_sub_distrib]; exact sum_le_sum fun j _ => (p j).drop e i

def scale (p : ColumnTest n) (w : ℝ) (hw : 0 ≤ w) : ColumnTest n where
  score e i := p.score e i*w
  pot e := p.pot e*w
  nn e i := mul_nonneg (p.nn e i) hw
  drop e i := by rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (p.drop e i) hw

theorem halt_from (p : ColumnTest n) (e : Fin t ↪ Fin n) :
    ∃ (l : ℕ) (e' : Fin l ↪ Fin n), (∀ i, p.score e' i ≤ 1) ∧
      (t:ℝ) - l ≤ p.pot e - p.pot e' := by
  induction t with
  | zero => exact ⟨0,e,fun i => Fin.elim0 i,by simp⟩
  | succ t ih =>
    by_cases h : ∀ i, p.score e i ≤ 1
    · exact ⟨_,e,h,by simp⟩
    push Not at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨l,e',he',hh⟩ := ih (i.succAboveEmb.trans e)
    refine ⟨l,e',he',?_⟩
    rw [Nat.cast_succ]
    linarith only [hh,hi,p.drop e i]

end ColumnTest

namespace Frozen
variable (f : Frozen k m n b)

theorem test_nn (i : Fin n) : 0 ≤ f.test i := by
  refine add_nonneg (add_nonneg (sum_nonneg ?_) (div_nonneg (normSq_nn _) (sq_nonneg _)))
    (div_nonneg (normSq_nn _) (sq_nonneg _))
  intro j hj
  have hh := Nat.le_of_lt_succ (mem_range.mp hj)
  exact div_nonneg (f.P_psd j hh).diag_nonneg (f.hp j hh).le

def column (u : ℝ) : ColumnTest n where
  score e := (f.face e).tests u
  pot e := (f.face e).potential u
  nn e i := ((f.face e).test_nn i).trans ((f.face e).test_le u i)
  drop e i := (f.face e).tests_drop u i

theorem halt (u : ℝ) (p : ColumnTest n) :
    ∃ (l : ℕ) (e : Fin l ↪ Fin n), (∀ i, (f.face e).test i ≤ 1) ∧
      (∀ i, (f.face e).tests u i + p.score e i ≤ 1) ∧
      (n:ℝ) - l ≤ (f.potential u - (f.face e).potential u) +
        (p.pot (Function.Embedding.refl _) - p.pot e) := by
  obtain ⟨l,e,he,hh⟩ := ((f.column u).join p).halt_from (Function.Embedding.refl _)
  refine ⟨l,e,fun i => ((f.face e).test_le u i).trans
    ((le_add_of_nonneg_right (p.nn e i)).trans (he i)),he,?_⟩
  rw [← add_sub_add_comm]
  exact hh

end Frozen
end Slicing.Paper.Correction
end
end

@[expose] public section

/-! # §7. Restoring zero columns after a preparation -/
noncomputable section
namespace Slicing.Paper.Correction.Frozen
open Matrix Finset Slicing.Manuscript.MatrixDrop
variable {n m k b t : ℕ} {A : Mat n}

theorem mul_embedding (M : Rows k n) (e : Fin t ↪ Fin n) (i : Fin k) (j : Fin t) :
    (M * inclusion e) i j = M i (e j) := by simp [mul_apply,inclusion]

theorem embedding_mul (M : Rows t k) (e : Fin t ↪ Fin n) (i : Fin t) (j : Fin k) :
    (inclusion e * M) (e i) j = M i j := by
  simp [mul_apply,inclusion,e.injective.eq_iff]

theorem R_face (e : Fin t ↪ Fin n) (ha : A.PosSemidef)
    (hz : ∀ i ∉ Set.range e, ∀ j, A i j = 0) :
    R A * inclusion e = inclusion e * R (A.submatrix e e) := by
  have he : A * inclusion e = inclusion e * A.submatrix e e := by
    ext i j
    rw [mul_embedding]
    by_cases h : i ∈ Set.range e
    · obtain ⟨l,rfl⟩ := h
      rw [embedding_mul,submatrix_apply]
    simp [hz i h,mul_apply,inclusion,show ∀ l, i ≠ e l from
      fun l hl => h ⟨l,hl.symm⟩]
  have hf : (1+A) * inclusion e = inclusion e * (1+A.submatrix e e) := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,he]
  calc
    _ = R A * (inclusion e * ((1+A.submatrix e e) * R (A.submatrix e e))) := by
      rw [R_left (ha.submatrix e),Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc (inclusion e),← hf,← Matrix.mul_assoc,← Matrix.mul_assoc,R_right ha,Matrix.one_mul]

theorem R_omitted (ha : A.PosSemidef) (i : Fin n) (hz : ∀ j, A j i = 0) :
    ∀ j, R A j i = if j = i then 1 else 0 := by
  intro j
  have h := congrArg (fun M : Mat n => M j i) (R_right ha)
  simpa [mul_add,Matrix.mul_one,mul_apply,hz,one_apply] using h

variable (f : Frozen k m n b) (e : Fin t ↪ Fin n)

def absent (i : Fin n) := (∀ j, f.D j i = 0) ∧ ∀ l j, f.A l j i = 0

theorem absent_base (i : Fin n) (hi : f.absent i) (l : ℕ) (j : Fin n) :
    f.base l i j = 0 ∧ f.base l j i = 0 := by
  have h (r : Fin m) : (gram f.D₀ * inclusion f.incl) r i = 0 := by
    rw [Slicing.Manuscript.MatrixDrop.gram,Matrix.mul_assoc]
    change (f.D₀ᵀ * f.D) r i = 0
    simp [mul_apply,hi.1]
  have hz (A : Rows k n) (ha : ∀ r, A r i = 0) :
      gram A i j = 0 ∧ gram A j i = 0 := by simp [Slicing.Manuscript.MatrixDrop.gram,Matrix.mul_apply,ha]
  have hc (A : Rows m n) (ha : ∀ r, A r i = 0) :
      gram A i j = 0 ∧ gram A j i = 0 := by simp [Slicing.Manuscript.MatrixDrop.gram,Matrix.mul_apply,ha]
  simp [base,frozenBase,(hz _ (hi.2 l)).1,(hz _ (hi.2 l)).2,(hc _ h).1,(hc _ h).2]

theorem absent_test (i : Fin n) (hi : f.absent i) :
    f.test i = 0 := by
  have he (l : ℕ) (j : Fin n) : R (f.base l) j i = if j = i then 1 else 0 :=
    R_omitted (f.base_psd l) i (fun j => (f.absent_base i hi l j).2) j
  have hp (l : ℕ) : R (f.prev l) i i = 1 := by
    cases l with
    | zero => simp [prev,R]
    | succ l => simp [prev,he]
  have hz : f.D.col i = 0 := funext hi.1
  have hm : f.D *ᵥ (R (f.base 0)).col i = 0 := by
    ext j
    simp [mulVec,dotProduct,col,he,hi.1]
  simp [test,hz,hm,P,he,hp,normSq]

theorem face_test (hz : ∀ i ∉ Set.range e, f.absent i) (i : Fin t) :
    f.test (e i) = (f.face e).test i := by
  have hh (j : ℕ) : R (f.base j) * inclusion e = inclusion e * R ((f.face e).base j) :=
    R_face e (f.base_psd j) (fun l hl p => (f.absent_base l (hz l hl) j p).1)
  have hb (l : ℕ) : R (f.base l) (e i) (e i) = R ((f.face e).base l) i i := by
    rw [← mul_embedding (R (f.base l)) e (e i) i,hh,embedding_mul]
  have hp (l : ℕ) : R (f.prev l) (e i) (e i) = R ((f.face e).prev l) i i := by
    cases l with
    | zero => simp [prev,R]
    | succ l => exact hb l
  have hd : f.D * inclusion e = (f.face e).D := by
    ext l j
    rw [mul_embedding]
    rfl
  have hm : f.D *ᵥ (R (f.base 0)).col (e i) =
      (f.face e).D *ᵥ (R ((f.face e).base 0)).col i := by
    ext l
    change (f.D * R (f.base 0)) l (e i) = ((f.face e).D * R ((f.face e).base 0)) l i
    rw [← mul_embedding (f.D * R (f.base 0)) e l i,Matrix.mul_assoc,hh,← Matrix.mul_assoc,hd]
  simp only [test,P,Matrix.sub_apply,hb,hp,hm]
  rfl

end Slicing.Paper.Correction.Frozen
end
end

@[expose] public section

/-! # §7. Using the halted face in the original system of rows

The order still uses the lengths before optional deletion. To continue
using that order with the original coordinate type, append n zero
columns and send each deleted coordinate to its own zero column. -/
noncomputable section
namespace Slicing.Paper.Correction
open Matrix Finset Slicing.Manuscript.MatrixDrop
variable {n k N t : ℕ} {o : OrderData N n k} {D : ℝ}

def padded (K : Finset (Fin n)) : Fin n ↪ Fin (n+n) where
  toFun i := if i ∈ K then Fin.castAdd n i else Fin.natAdd n i
  inj' := by
    intro i j h
    dsimp only at h
    split at h <;> split at h <;> apply Fin.ext <;>
      have := congrArg Fin.val h <;> simp only [Fin.val_castAdd,Fin.val_natAdd] at this <;> omega

def extend (A : Fin k → Fin n → ℝ) (j : Fin k) : Fin (n+n) → ℝ :=
  Fin.append (A j) (fun _ => 0)

theorem padded_left (K : Finset (Fin n)) {i : Fin n} (hi : i ∈ K) :
    padded K i = Fin.castAdd n i := ite_eq_left hi

theorem padded_right (K : Finset (Fin n)) {i : Fin n} (hi : i ∉ K) :
    padded K i = Fin.natAdd n i := ite_eq_right hi

namespace Dyadic
variable (d : Dyadic o) (hD : 1 < D)

def paddedChain (K : Finset (Fin n)) := d.chain hD (padded K) (extend o.c)

theorem padded_A (K : Finset (Fin n)) : (d.paddedChain hD K).A = o.restrict K := by
  funext j i
  change extend o.c j (padded K i) = _
  by_cases hi : i ∈ K
  · rw [padded_left K hi,extend,Fin.append_left,OrderData.restrict,ite_eq_left hi]
  rw [padded_right K hi,extend,Fin.append_right,OrderData.restrict,ite_eq_right hi]

theorem padded_absent (K : Finset (Fin n)) (i : Fin n) (hi : i ∉ K) :
    ((d.paddedChain hD K).freeze D).absent i := by
  have hz (j) : (d.paddedChain hD K).A j i = 0 := by
    rw [d.padded_A,OrderData.restrict,ite_eq_right hi]
  constructor
  · intro j
    by_cases hj : j ∈ o.C
    · rw [Chain.scaled _ _ _ hj,hz,zero_div]
    exact Chain.scaled_out _ _ _ hj _
  · intro l j
    change mask (d.paddedChain hD K).A _ j i = _
    simp [mask,hz]

theorem padded_face (e : Fin t ↪ Fin n) (K : Finset (Fin n))
    (hk : ∀ i, e i ∈ K) :
    ((d.paddedChain hD K).freeze D).face e =
      ((d.paddedChain hD univ).freeze D).face e := by
  have h₁ : e.trans (padded K) = e.trans (padded univ) := by
    ext i
    simp only [Function.Embedding.trans_apply,padded_left _ (hk i),padded_left univ (mem_univ _)]
  have h₂ : ∀ l : ℕ, (((d.paddedChain hD K).freeze D).A l).submatrix id e =
      (((d.paddedChain hD univ).freeze D).A l).submatrix id e := by
    intro l
    ext j i
    change mask (d.paddedChain hD K).A (d.cumulative l) j (e i) =
      mask (d.paddedChain hD univ).A (d.cumulative l) j (e i)
    simp [d.padded_A,mask,OrderData.restrict,hk]
  unfold Frozen.face
  congr 1
  · exact funext h₂

theorem padded_test (e : Fin t ↪ Fin n)
    (ht : ∀ i, (((d.paddedChain hD univ).freeze D).face e).test i ≤ 1) :
    ∀ i, ((d.paddedChain hD (univ.map e)).freeze D).test i ≤ 1 := by
  let K := univ.map e
  have hK (i : Fin n) : i ∈ K ↔ i ∈ Set.range e := by
    simp only [K,mem_map,mem_univ,true_and,Set.mem_range]
  let f := (d.paddedChain hD K).freeze D
  have hz (i) (hi : i ∉ Set.range e) : f.absent i :=
    d.padded_absent hD K i (mt (hK i).mp hi)
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [f.face_test e hz j,d.padded_face hD e K (fun i => (hK _).mpr ⟨i,rfl⟩)]
    exact ht j
  rw [f.absent_test i (hz i hi)]
  exact zero_le_one

def beforeFace (F₁ : Finset (Fin n)) :=
  ((d.paddedChain hD univ).freeze D).face (F₁.orderEmbOfFin rfl).toEmbedding

theorem halt (F₁ : Finset (Fin n)) (p : ColumnTest F₁.card) :
    let f := d.beforeFace hD F₁
    let u := eta N D / L N^2
    ∃ (K : Finset (Fin n)) (l : ℕ) (e : Fin l ↪ Fin F₁.card),
      K ⊆ F₁ ∧ (d.paddedChain hD K).A = o.restrict K ∧
      (∀ i, ((d.paddedChain hD K).freeze D).test i ≤ 1) ∧
      (∀ i, (f.face e).tests u i + p.score e i ≤ 1) ∧
      K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding) ∧
      ((F₁ \ K).card:ℝ) ≤ (f.potential u - (f.face e).potential u) +
        (p.pot (Function.Embedding.refl _) - p.pot e) := by
  intro f u
  obtain ⟨l,e,ht,hall,hcount⟩ := f.halt u p
  let v := e.trans (F₁.orderEmbOfFin rfl).toEmbedding
  let K := univ.map v
  have hK : K ⊆ F₁ := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact F₁.orderEmbOfFin_mem rfl (e j)
  refine ⟨K,l,e,hK,d.padded_A hD K,d.padded_test hD v ht,hall,rfl,?_⟩
  rw [card_sdiff_of_subset hK,Nat.cast_sub (card_le_card hK),
    show K.card = l by simp [K]]
  exact hcount

end Dyadic
end Slicing.Paper.Correction
end
end

@[expose] public section

/-! # §7. Both insertion chains in the same deletion test -/
noncomputable section
namespace Slicing.Paper.Correction.ColumnTest
open Finset Matrix Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {n m k t l : ℕ}

def stageFace (s : Stage m n) (e : Fin t ↪ Fin n) : Stage m t where
  base := s.base.submatrix e e
  psd := s.psd.submatrix e
  rows := s.rows.submatrix id e

def traceTest (s : Stage m n) : ColumnTest n where
  score e i := (stageFace s e).residual i
  pot e := (stageFace s e).trace
  nn _ _ := sum_nonneg fun _ _ => sq_nonneg _
  drop e i := (stageFace s e).residual_le i

def blockTest (s : Stage m n) : ColumnTest n where
  score e i := (stageFace s e).K i
  pot e := (stageFace s e).block
  nn e i := (stageFace s e).K_nn i
  drop e i := (stageFace s e).K_le i

def subchain (c : Insertions n m l) (e : Fin t ↪ Fin n) : Insertions t m l where
  start := c.start.submatrix e e
  psd := c.psd.submatrix e
  feature j := (c.feature j).submatrix id e
  κ := c.κ
  pos := c.pos

theorem subchain_base (c : Insertions n m l) (e : Fin t ↪ Fin n) (j : ℕ) :
    (subchain c e).base j = (c.base j).submatrix e e := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Insertions.base,ih,Insertions.base]
    rfl

theorem subchain_stage (c : Insertions n m l) (e : Fin t ↪ Fin n) (j : ℕ) :
    (subchain c e).stage j = stageFace (c.stage j) e := by
  unfold Insertions.stage stageFace
  congr 1
  exact subchain_base c e j

def insertTest (c : Insertions n m l) (j : Fin l) : ColumnTest n :=
  (if j.val == 0 then traceTest (c.stage j.val) else blockTest (c.stage j.val)).scale
    (c.κ j.val)⁻¹ (inv_nonneg.mpr (c.pos j.val j.isLt).le)

theorem insert_score (c : Insertions n m l) (e : Fin t ↪ Fin n) (j : Fin l) (i : Fin t) :
    (insertTest c j).score e i =
      (if j.val == 0 then ((subchain c e).stage j.val).residual i
        else ((subchain c e).stage j.val).K i) / (subchain c e).κ j.val := by
  rw [subchain_stage,div_eq_mul_inv,insertTest]
  split <;> rfl

def terminalTest (c : Insertions n m l) (A : Rows k n) (u : ℝ) : ColumnTest n :=
  (traceTest ⟨c.base l,A,c.base_psd l⟩).scale (u^2)⁻¹ (inv_nonneg.mpr (sq_nonneg _))

theorem terminal_score (c : Insertions n m l) (e : Fin t ↪ Fin n)
    (A : Rows k n) (u : ℝ) (i : Fin t) :
    (terminalTest c A u).score e i =
      ∑ j, (((A.submatrix id e) * R ((subchain c e).base l)) j i / u)^2 := by
  rw [subchain_base]
  simp only [terminalTest,scale,traceTest,Frozen.residual_eq,normSq,dotProduct,
    Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [div_pow,div_eq_mul_inv]
  simp only [sq]
  rfl

def pair (c : Fin 2 → Insertions n m l) (A : Rows k n) (u : ℝ) : ColumnTest n :=
  total univ fun b =>
    (total univ (insertTest (c b))).join (terminalTest (c b) A u)

theorem pair_score (c : Fin 2 → Insertions n m l) (e : Fin t ↪ Fin n)
    (A : Rows k n) (u : ℝ) (i : Fin t) :
    (pair c A u).score e i = ∑ b,
      charge (fun a => subchain (c a) e) (A.submatrix id e) u b i := by
  simp only [pair,total,join,insert_score,terminal_score,charge,path]

theorem pair_stack (c : Fin 2 → Insertions n m l) (e : Fin t ↪ Fin n)
    (A : Rows k n) (u : ℝ) (i : Fin t) :
    (pair c A u).score e i = ∑ a,
      (stack (fun b => subchain (c b) e) (A.submatrix id e) u a i)^2 := by
  rw [pair_score,stack_column]

theorem vertical_le (c : Fin 2 → Insertions n m l) (e : Fin t ↪ Fin n)
    (A : Rows k n) (u : ℝ) (i : Fin t) (Df : Rows k t) :
    (∑ b, charge (fun a => subchain (c a) e) Df 0 b i) ≤ (pair c A u).score e i := by
  rw [pair_score]
  refine sum_le_sum fun b _ => ?_
  rw [charge,charge]
  apply add_le_add le_rfl
  simp only [div_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero]
  exact sum_nonneg fun _ _ => sq_nonneg _

end Slicing.Paper.Correction.ColumnTest
end
end

@[expose] public section

/-! # §7. Transfer of the charge on a restricted face to ambient coordinates -/
noncomputable section
namespace Slicing.Paper.Correction.ColumnTest
open Finset Matrix Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
open Function.Embedding (refl)
variable {n m k t l : ℕ} {e : Fin t ↪ Fin n}

/-- A test which uses just the surviving coordinates. -/
structure Supported (p : ColumnTest n) (e : Fin t ↪ Fin n) : Prop where
  on : ∀ i, p.score (refl _) (e i) = p.score e i
  off : ∀ i ∉ Set.range e, p.score (refl _) i = 0

theorem Supported.join {p q : ColumnTest n} (hp : Supported p e) (hq : Supported q e) :
    Supported (p.join q) e := by
  constructor
  · intro i
    exact congrArg₂ (· + ·) (hp.on i) (hq.on i)
  · intro i hi
    simp only [ColumnTest.join,hp.off i hi,hq.off i hi,add_zero]

theorem Supported.scale {p : ColumnTest n} (hp : Supported p e) (w : ℝ) (hw : 0 ≤ w) :
    Supported (p.scale w hw) e := by
  constructor
  · intro i
    exact congrArg (· * w) (hp.on i)
  · intro i hi
    simp only [ColumnTest.scale,hp.off i hi,zero_mul]

theorem Supported.total {α : Type*} (I : Finset α) (p : α → ColumnTest n)
    (hp : ∀ j ∈ I, Supported (p j) e) : Supported (total I p) e := by
  constructor
  · exact fun i => sum_congr rfl fun j hj => (hp j hj).on i
  · exact fun i hi => sum_eq_zero fun j hj => (hp j hj).off i hi

def NullBase (A : Mat n) (e : Fin t ↪ Fin n) :=
  ∀ i ∉ Set.range e, ∀ j, A i j = 0

def NullCols (M : Rows k n) (e : Fin t ↪ Fin n) :=
  ∀ i ∉ Set.range e, ∀ j, M j i = 0

theorem null_update {A : Mat n} {M : Rows k n} (ha : NullBase A e) (hm : NullCols M e) :
    NullBase (A + gram M) e := by
  intro i hi j
  simp [ha i hi,Slicing.Manuscript.MatrixDrop.gram,mul_apply,hm i hi]

theorem null_inverse {A : Mat n} (ha : NullBase A e) (hp : A.PosSemidef)
    (i : Fin n) (hi : i ∉ Set.range e) (j) : R A j i = if j = i then 1 else 0 := by
  refine Frozen.R_omitted hp i (fun k => ?_) j
  exact (congrArg (fun M : Mat n => M i k) (real_symm hp)).trans (ha _ hi k)

theorem trace_support {u : Stage m n} (ha : NullBase u.base e) (hm : NullCols u.rows e) :
    Supported (traceTest u) e := by
  constructor
  · intro i
    change u.residual (e i) = (stageFace u e).residual i
    rw [Frozen.residual_eq,Frozen.residual_eq]
    congr 1
    ext j
    have hd : u.rows * inclusion e = (stageFace u e).rows := by
      ext r s
      rw [Frozen.mul_embedding]
      rfl
    change (u.rows * R u.base) j (e i) =
      ((stageFace u e).rows * R (u.base.submatrix e e)) j i
    rw [← Frozen.mul_embedding (u.rows * R u.base) e j i,Matrix.mul_assoc,
      Frozen.R_face e u.psd ha,← Matrix.mul_assoc,hd]
  · intro i hi
    change u.residual i = 0
    rw [Frozen.residual_eq]
    have hz : u.rows *ᵥ (R u.base).col i = 0 := by
      ext j
      simp [mulVec,dotProduct,col,null_inverse ha u.psd i hi,hm i hi]
    simp [hz,normSq]

theorem block_support {u : Stage m n} (ha : NullBase u.base e) (hm : NullCols u.rows e) :
    Supported (blockTest u) e := by
  have ht : NullBase u.total e := null_update ha hm
  constructor
  · intro i
    have hd {A : Mat n} (hz : NullBase A e) (hp : A.PosSemidef) :
        R A (e i) (e i) = R (A.submatrix e e) i i := by
      rw [← Frozen.mul_embedding (R A) e _ i,Frozen.R_face e hp hz,Frozen.embedding_mul]
    change u.K (e i) = (stageFace u e).K i
    rw [Stage.K,hd ha u.psd,hd ht u.pd]
    rfl
  · intro i hi
    change u.K i = 0
    rw [Stage.K,null_inverse ha u.psd i hi,null_inverse ht u.pd i hi,sub_self]

theorem pair_support {c : Fin 2 → Insertions n m l} {A : Rows k n} (u : ℝ)
    (hs : ∀ b, NullBase (c b).start e) (hf : ∀ b j, NullCols ((c b).feature j) e)
    (ha : NullCols A e) : Supported (pair c A u) e := by
  have hb (b : Fin 2) (j : ℕ) : NullBase ((c b).base j) e := by
    induction j with
    | zero => exact hs b
    | succ j ih => exact null_update ih (hf b j)
  refine Supported.total _ _ fun b _ => Supported.join ?_ ?_
  · refine Supported.total _ _ fun j _ => ?_
    rw [insertTest]
    apply Supported.scale
    split
    · exact trace_support (u:=(c b).stage j) (hb b j) (hf b j)
    exact block_support (u:=(c b).stage j) (hb b j) (hf b j)
  · unfold terminalTest
    apply Supported.scale
    exact trace_support (u:=⟨(c b).base l,A,(c b).base_psd l⟩) (hb b l) ha

theorem Supported.transfer {p : ColumnTest n} (hp : Supported p e)
    (ht : ∀ i, p.score e i ≤ 1) (i : Fin n) : p.score (refl _) i ≤ 1 := by
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    exact (hp.on j).trans_le (ht j)
  exact (hp.off _ hi).trans_le zero_le_one

end Slicing.Paper.Correction.ColumnTest
end
end

@[expose] public section

/-! # §7. The changing norm test, raw recent rows and old proposals -/
noncomputable section
namespace Slicing.Paper.Correction.ColumnTest
open Finset Matrix Slicing.Manuscript.MatrixDrop
variable {n m k t l : ℕ}

def mass (x : Fin n → ℝ) (e : Fin t ↪ Fin n) := ∑ i, (x (e i))^2

theorem mass_nn (x : Fin n → ℝ) (e : Fin t ↪ Fin n) : 0 ≤ mass x e :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem mass_erase (x : Fin n → ℝ) (e : Fin (t+1) ↪ Fin n) (i : Fin (t+1)) :
    mass x e = (x (e i))^2 + mass x (i.succAboveEmb.trans e) :=
  Fin.sum_univ_succAbove (fun j => (x (e j))^2) i

def raw (x : Fin n → ℝ) (w : ℝ) : ColumnTest n where
  score e i := (x (e i))^2/w^2
  pot e := mass x e / w^2
  nn _ _ := div_nonneg (sq_nonneg _) (sq_nonneg _)
  drop e i := by rw [← sub_div,mass_erase x e i,add_sub_cancel_right]

theorem moving_drop {M P y z r : ℝ} (hm : 0 < M) (hp : 0 < P)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h : y = r + z) :
    r/(1/M + y/P) ≤ P*Real.log (1 + M*y/P) - P*Real.log (1 + M*z/P) := by
  have ha : 0 < 1 + M*y/P := by positivity
  have hb : 0 < 1 + M*z/P := by positivity
  have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hh
  have he : r/(1/M + y/P) = P*(1 - (1 + M*z/P)/(1 + M*y/P)) := by
    rw [show r = y-z by linarith only [h]]
    field_simp
    ring
  rw [he,← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith only [hh]) hp.le

def moving (x : Fin n → ℝ) {M P : ℝ} (hm : 0 < M) (hp : 0 < P) (u : ℝ) : ColumnTest n where
  score e i := (x (e i))^2 / (1/M + mass x e/P) / u^2
  pot e := P * Real.log (1 + M*mass x e/P) / u^2
  nn e _ := by have := mass_nn x e; positivity
  drop e i := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right
      (moving_drop hm hp (mass_nn x e) (mass_nn x _) (mass_erase x e i)) (sq_nonneg _)

end Slicing.Paper.Correction.ColumnTest
end
end

@[expose] public section

/-! # §3, page 6. Counting columns and the first determinant

Each index represents one occurrence of a row. Repeated copies can
have different prices. The index set of columns is F₁, before optional
deletion. Columns outside S are set to zero. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix
variable {m n k : ℕ} {R : Type*}

def atPrice (c : Fin m → ℝ) (ρ : ℝ) : Fin m → ℝ :=
  fun i => c i / Real.sqrt ρ

def survivingMatrix (D : R → Fin m → ℝ) (S : Finset (Fin m)) : Matrix R (Fin m) ℝ :=
  Matrix.of (fun j i => if i ∈ S then D j i else 0)

section Determinant
variable [Fintype R] (D : R → Fin m → ℝ) (S : Finset (Fin m))

def columnLogDet := Real.log (1 + (survivingMatrix D S)ᵀ * survivingMatrix D S).det

def deltaJ := columnLogDet D univ - columnLogDet D S

omit [Fintype R] in
theorem survivingMatrix_univ : survivingMatrix D univ = Matrix.of D := by
  ext j i
  simp [survivingMatrix]

theorem columnLogDet_univ : columnLogDet D univ =
    Real.log (1 + (Matrix.of D)ᵀ * Matrix.of D).det := by
  rw [columnLogDet,survivingMatrix_univ]

theorem deltaJ_univ : deltaJ D univ = 0 := sub_self _

/-- Sylvester's determinant identity turns restriction of columns into
removal of positive semidefinite summands on the row space. -/
theorem columnLogDet_row [DecidableEq R] : columnLogDet D S =
    Real.log (1 + ∑ i ∈ S, vecMulVec (fun j => D j i) (fun j => D j i)).det := by
  have he : survivingMatrix D S * (survivingMatrix D S)ᵀ =
      ∑ i ∈ S, vecMulVec (fun j => D j i) (fun j => D j i) := by
    ext j j'
    simp only [Matrix.mul_apply,Matrix.transpose_apply,survivingMatrix,Matrix.of_apply,
      Matrix.sum_apply,vecMulVec_apply]
    simp [ite_mul,mul_ite,Finset.sum_ite_mem]
  rw [columnLogDet,Matrix.det_one_add_mul_comm,he]

private theorem logDet_insert [DecidableEq R] {A : Matrix R R ℝ} (ha : A.PosDef)
    (x : R → ℝ) : Real.log A.det ≤ Real.log (A + vecMulVec x x).det := by
  have he : (A + vecMulVec x x).det = A.det * (1 + x ⬝ᵥ A⁻¹ *ᵥ x) := by
    erw [Matrix.vecMulVec_eq (Fin 1),Matrix.det_add_mul _ _
      (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),det_fin_one,
      Matrix.add_apply, Matrix.one_apply_eq,Matrix.mul_assoc]
    rfl
  have hx : 0 ≤ x ⬝ᵥ A⁻¹ *ᵥ x := by
    simpa only [star_trivial] using ha.inv.posSemidef.dotProduct_mulVec_nonneg x
  rw [he]
  exact Real.log_le_log ha.det_pos
    (le_mul_of_one_le_right ha.det_pos.le (le_add_of_nonneg_right hx))

private theorem columnPSD : (∑ i ∈ S,
    vecMulVec (fun j => D j i) (fun j => D j i)).PosSemidef := by
  apply posSemidef_sum
  intro i _
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (fun j => D j i)

theorem columnLogDet_mono : Monotone (columnLogDet D) := by
  classical
  intro S T h
  change S ⊆ T at h
  rw [columnLogDet_row,columnLogDet_row]
  let g (i : Fin m) := vecMulVec (fun j => D j i) (fun j => D j i)
  have aux (A : Finset (Fin m)) :
      Real.log (1 + ∑ i ∈ S, g i).det ≤ Real.log ((1 + ∑ i ∈ S, g i) + ∑ i ∈ A, g i).det := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      rw [sum_insert hi,add_comm (g i),← add_assoc]
      exact ih.trans (logDet_insert
        ((PosDef.one.add_posSemidef (columnPSD D S)).add_posSemidef (columnPSD D A))
        (fun j => D j i))
  have hh := aux (T \ S)
  rw [add_assoc,add_comm (∑ i ∈ S, g i),Finset.sum_sdiff h] at hh
  exact hh

theorem deltaJ_nonneg : 0 ≤ deltaJ D S :=
  sub_nonneg.mpr (columnLogDet_mono D (subset_univ S))

theorem deltaJ_antitone : Antitone (deltaJ D) :=
  fun _ _ h => sub_le_sub_left (columnLogDet_mono D h) _

/-- The zero-column convention agrees with physically removing every
deleted column, including the case where no column survives. -/
theorem columnLogDet_submatrix : columnLogDet D S =
    Real.log (1 + ((Matrix.of D).submatrix id ((↑) : ↥S → Fin m))ᵀ *
      (Matrix.of D).submatrix id ((↑) : ↥S → Fin m)).det := by
  classical
  let A := (Matrix.of D).submatrix id ((↑) : ↥S → Fin m)
  have he : A * Aᵀ = ∑ i ∈ S, vecMulVec (fun j => D j i) (fun j => D j i) := by
    ext j l
    simp only [Matrix.mul_apply,Matrix.transpose_apply,A,Matrix.submatrix_apply,
      Matrix.of_apply,id_eq,Matrix.sum_apply,vecMulVec_apply]
    exact S.sum_attach (fun i => D j i * D l i)
  rw [columnLogDet_row,Matrix.det_one_add_mul_comm,he]

theorem deltaJ_telescope (U : ℕ → Finset (Fin m)) (h₀ : U 0 = univ) (t : ℕ) :
    (∑ i ∈ range t, (columnLogDet D (U i) - columnLogDet D (U (i+1)))) = deltaJ D (U t) := by
  induction t with
  | zero => simp [h₀,deltaJ_univ]
  | succ t ih =>
    rw [sum_range_succ,ih,deltaJ,deltaJ]
    ring

end Determinant

namespace OrderData
variable (o : OrderData n m k) {i l : ℕ} {j : Fin k}

/-- All of B⁺ satisfying the strict test, including qualifying heavy
rows. This uses the original f, before clipping to the dyadic order. -/
def firstRows (i : ℕ) := o.Bplus.filter (fun j => F i / 2 < o.f j)
def firstPrice := o.p / L n^14
def firstMatrix (i : ℕ) (j : ↥(o.firstRows i)) : Fin m → ℝ :=
  atPrice (o.c j) o.firstPrice

theorem firstPrice_pos : 0 < o.firstPrice := div_pos o.pp (pow_pos o.lp _)

theorem mem_firstRows :
    j ∈ o.firstRows i ↔ j ∈ o.Bplus ∧ F i/2 < o.f j := mem_filter

theorem firstRows_mono : Monotone o.firstRows := by
  intro i l hil j hj
  obtain ⟨hb,hf⟩ := o.mem_firstRows.mp hj
  exact o.mem_firstRows.mpr ⟨hb,(div_le_div_of_nonneg_right (F_anti hil)
    (by norm_num : (0:ℝ) ≤ 2)).trans_lt hf⟩

theorem firstRows_last : o.firstRows o.lastScale = o.Bplus := by
  ext j
  rw [o.mem_firstRows]
  exact ⟨And.left,fun h => ⟨h,o.last_interval.1.trans_le (mem_filter.mp h).2⟩⟩

/-- One preparation's contribution to the first determinant. -/
def Pstar (S : Finset (Fin m)) :=
  ∑ i ∈ o.scales, o.p * F i * deltaJ (o.firstMatrix i) S

theorem Pstar_nonneg (S : Finset (Fin m)) : 0 ≤ o.Pstar S :=
  sum_nonneg fun i _ => mul_nonneg (mul_pos o.pp (F_pos i)).le (deltaJ_nonneg _ _)

theorem Pstar_univ : o.Pstar univ = 0 := by simp [Pstar,deltaJ_univ]

theorem Pstar_antitone : Antitone o.Pstar := by
  intro S T h
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (deltaJ_antitone (o.firstMatrix i) h) (mul_pos o.pp (F_pos i)).le

/-- The two nondeterminant sums over late preparations in (40). -/
def columnFirst := o.p * (o.Q + o.Dlow + o.D0 + o.J0)
def columnSecond := o.p * (o.a * o.Alow.card + T n * o.H)

theorem columnFirst_nonneg : 0 ≤ o.columnFirst :=
  mul_nonneg o.pp.le (add_nonneg (add_nonneg (add_nonneg o.Q_nn o.Dlow_nn) o.D0_nn) o.J0_nn)

theorem columnSecond_nonneg : 0 ≤ o.columnSecond :=
  mul_nonneg o.pp.le (add_nonneg (mul_nonneg o.ap.le (Nat.cast_nonneg _))
    (mul_nonneg o.tp.le ((Nat.cast_nonneg _).trans o.H_ge_card)))

end OrderData

variable {ι : Type*} (I : Finset ι) (o : ι → OrderData n m k) (S : ι → Finset (Fin m))

/-- The prefix may include a preparation whose optional deletions are
unfinished. S s is the list of columns still present at that point. -/
def firstDeterminant := ∑ s ∈ I, (o s).Pstar (S s)

theorem firstDeterminant_nonneg : 0 ≤ firstDeterminant I o S :=
  sum_nonneg (fun s _ => (o s).Pstar_nonneg _)

theorem firstDeterminant_antitone : Antitone (firstDeterminant I o) :=
  fun _ _ h => sum_le_sum fun s _ => (o s).Pstar_antitone (h s)

/-- The right side of the column count on page 6, repeated as (40).
I runs over the late preparations of the prefix. Mearly1 is the weight
of the level-one assignments made in early phase two. Jstar is the
second determinant sum. Prescribed, mark, early and old deletions are
counted separately. -/
def columnCountRHS (C D Mearly1 Jstar : ℝ) :=
  C / eta n D^2 *
    (L n * (Mearly1 + Jstar + ∑ s ∈ I, (o s).columnFirst) +
      (∑ s ∈ I, (o s).columnSecond) + firstDeterminant I o S)

theorem columnCountRHS_nonneg {C D Mearly1 Jstar : ℝ}
    (hc : 0 ≤ C) (hl : 0 ≤ L n) (he : 0 ≤ Mearly1) (hj : 0 ≤ Jstar) :
    0 ≤ columnCountRHS I o S C D Mearly1 Jstar :=
  mul_nonneg (div_nonneg hc (sq_nonneg _))
    (add_nonneg (add_nonneg (mul_nonneg hl (add_nonneg (add_nonneg he hj)
      (sum_nonneg fun s _ => (o s).columnFirst_nonneg)))
        (sum_nonneg fun s _ => (o s).columnSecond_nonneg)) (firstDeterminant_nonneg I o S))

theorem columnCountRHS_mono {C D Mearly1 J J' : ℝ} {S S' : ι → Finset (Fin m)}
    (hc : 0 ≤ C) (hl : 0 ≤ L n) (hj : J ≤ J') (hs : S' ≤ S) :
    columnCountRHS I o S C D Mearly1 J ≤ columnCountRHS I o S' C D Mearly1 J' := by
  have hh := firstDeterminant_antitone I o hs
  unfold columnCountRHS
  gcongr

end Slicing.Paper
end
end

@[expose] public section

/-! # §3, pp. 6–7. The second determinant in the column count

A copy carries its insertion time, a Boolean distinguishing an extra
feature from a central feature, and the index of the proposed row.
Retaining the time distinguishes repeated copies of the same row. -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {n m k r t : ℕ}

namespace OrderData
variable (o : OrderData n m k) {j : Fin k} {final : Bool}

def intermediate := Icc 1 o.lastScale
def terminalStage := o.lastScale+1
def stages := Icc 1 o.terminalStage
def stageWeight (r : ℕ) := F (min r o.lastScale)

theorem mem_intermediate : r ∈ o.intermediate ↔ 0 < r ∧ r ∈ o.scales := by
  simp only [intermediate,mem_Icc,scales,mem_range,Nat.lt_succ_iff,Nat.succ_le_iff]

theorem mem_stages : r ∈ o.stages ↔ r ∈ o.intermediate ∨ r = o.terminalStage := by
  simp only [stages,mem_Icc,intermediate,terminalStage]
  omega

theorem terminal_mem : o.terminalStage ∈ o.stages := o.mem_stages.mpr (Or.inr rfl)

theorem stageWeight_pos (r : ℕ) : 0 < o.stageWeight r := F_pos _

theorem stageWeight_intermediate (hr : r ∈ o.intermediate) : o.stageWeight r = F r := by
  rw [stageWeight,min_eq_left (mem_Icc.mp hr).2]

theorem stageWeight_terminal : o.stageWeight o.terminalStage = F o.lastScale := by
  rw [stageWeight,terminalStage,min_eq_right (Nat.le_succ _)]

theorem stageWeight_ge (r : ℕ) : o.fend ≤ o.stageWeight r :=
  o.mem_scales.mp (mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)))

theorem stageWeight_anti : Antitone o.stageWeight :=
  fun _ _ h => F_anti (min_le_min_right _ h)

/-- The final-range proposals use the same range and parameter R as (8). -/
def extraRows (final : Bool) := piRows (L n) (T n) o.recent o.f final
def Rf (j : Fin k) := piR (L n) (T n) (o.f j)
def upperRange (j : Fin k) := T n^50 / L n ≤ o.f j
def qAt (j : Fin k) (t : ℕ) := o.Rf j * o.f j / F t
def sPrime (j : Fin k) := L n * T n * o.f j

theorem mem_extraRows : j ∈ o.extraRows final ↔
    final = true ∧ j ∈ o.recent ∧ 1/(L n*T n) ≤ o.f j ∧ o.f j < 1 := by
  cases final <;> simp [extraRows,piRows]

theorem sPrime_ge (hj : j ∈ o.extraRows final) : 1 ≤ o.sPrime j :=
  (div_le_iff₀' (mul_pos o.lp o.tp)).mp (o.mem_extraRows.mp hj).2.2.1

theorem Rf_ge (hj : j ∈ o.extraRows final) : 1 ≤ o.Rf j := by
  rw [Rf,piR]
  split
  · apply Real.le_sqrt_of_sq_le
    rw [one_pow]
    exact one_le_mul_of_one_le_of_one_le o.tg (piH_ge _)
  · exact Real.one_le_rpow (o.sPrime_ge hj) (by norm_num)

theorem qAt_pos (hj : j ∈ o.extraRows final) (t : ℕ) : 0 < o.qAt j t :=
  div_pos (mul_pos (zero_lt_one.trans_le (o.Rf_ge hj))
    (o.f_pos (o.mem_extraRows.mp hj).2.1)) (F_pos t)

theorem qAt_le (hj : j ∈ o.extraRows final) (h : o.f j ≤ F t) : o.qAt j t ≤ o.Rf j :=
  (div_le_iff₀ (F_pos t)).mpr (mul_le_mul_of_nonneg_left h (zero_le_one.trans (o.Rf_ge hj)))

theorem qAt_mono (hj : j ∈ o.extraRows final) : Monotone (o.qAt j) :=
  fun _ _ h => div_le_div_of_nonneg_left (mul_nonneg (zero_le_one.trans (o.Rf_ge hj))
    (o.f_pos (o.mem_extraRows.mp hj).2.1).le) (F_pos _) (F_anti h)

/-- Central rows are inserted at every qualifying intermediate stage,
and each row of B⁺ receives a separate terminal copy. -/
def centralAt (j : Fin k) (t : ℕ) :=
  (t ∈ o.intermediate ∧ F t ≤ o.f j) ∨ (t = o.terminalStage ∧ j ∈ o.Bplus)

def extraAt (final : Bool) (j : Fin k) (t : ℕ) :=
  t ∈ o.intermediate ∧ j ∈ o.extraRows final ∧ o.f j ≤ F t ∧ 1 ≤ o.qAt j t ∧
    (o.upperRange j ∨ ∀ u ∈ o.intermediate, u < t → o.qAt j u < 1)

theorem extraAt_upper (hu : o.upperRange j) :
    o.extraAt final j t ↔ t ∈ o.intermediate ∧ j ∈ o.extraRows final ∧
      o.f j ≤ F t ∧ 1 ≤ o.qAt j t := by simp [extraAt,hu]

theorem extraAt_lower (hl : ¬ o.upperRange j) :
    o.extraAt final j t ↔ t ∈ o.intermediate ∧ j ∈ o.extraRows final ∧
      o.f j ≤ F t ∧ 1 ≤ o.qAt j t ∧ ∀ u ∈ o.intermediate, u < t → o.qAt j u < 1 := by
  simp [extraAt,hl]

theorem lower_unique (hl : ¬ o.upperRange j)
    (hr : o.extraAt final j r) (ht : o.extraAt final j t) : r = t := by
  obtain ⟨hr,_,_,hqr,hfr⟩ := (o.extraAt_lower hl).mp hr
  obtain ⟨ht,_,_,hqt,hft⟩ := (o.extraAt_lower hl).mp ht
  exact le_antisymm (le_of_not_gt fun h => hqt.not_gt (hfr t ht h))
    (le_of_not_gt fun h => hqr.not_gt (hft r hr h))

theorem lower_first (hl : ¬ o.upperRange j) (hj : j ∈ o.extraRows final)
    (ht : t ∈ o.intermediate) (hf : o.f j ≤ F t) (hq : 1 ≤ o.qAt j t) :
    ∃! r, o.extraAt final j r := by
  let I := o.intermediate.filter fun r => 1 ≤ o.qAt j r
  have hI : I.Nonempty := ⟨t,mem_filter.mpr ⟨ht,hq⟩⟩
  have hmin := mem_filter.mp (I.min'_mem hI)
  have h₁ : o.extraAt final j (I.min' hI) := by
    refine (o.extraAt_lower hl).mpr ⟨hmin.1,hj,
      hf.trans (F_anti (I.min'_le t (mem_filter.mpr ⟨ht,hq⟩))),hmin.2,?_⟩
    exact fun u hu h => lt_of_not_ge fun hq' =>
      h.not_ge (I.min'_le u (mem_filter.mpr ⟨hu,hq'⟩))
  exact ⟨_,h₁,fun _ h => o.lower_unique hl h h₁⟩

/-- A row index tagged by insertion time and feature type. -/
abbrev StageCopy (k : ℕ) := ℕ × Bool × Fin k

def stageRows (final : Bool) (r : ℕ) :=
  (o.stages ×ˢ (univ : Finset Bool) ×ˢ o.recent).filter fun c =>
    c.1 ≤ r ∧ if c.2.1 then o.extraAt final c.2.2 c.1 else o.centralAt c.2.2 c.1

theorem mem_stageRows {b : Bool} :
    (t,b,j) ∈ o.stageRows final r ↔ t ∈ o.stages ∧ j ∈ o.recent ∧ t ≤ r ∧
      (if b then o.extraAt final j t else o.centralAt j t) := by
  simp [stageRows,and_assoc]

theorem stageRows_mono (final : Bool) : Monotone (o.stageRows final) := by
  intro r t h
  rintro ⟨u,b,j⟩ hc
  obtain ⟨hs,hj,hu,hb⟩ := o.mem_stageRows.mp hc
  exact o.mem_stageRows.mpr ⟨hs,hj,hu.trans h,hb⟩

theorem stageRows_new {b : Bool} :
    (t,b,j) ∈ o.stageRows final (r+1) \ o.stageRows final r ↔
      t = r+1 ∧ t ∈ o.stages ∧ j ∈ o.recent ∧
      (if b then o.extraAt final j t else o.centralAt j t) := by
  rw [mem_sdiff,o.mem_stageRows,o.mem_stageRows]
  constructor
  · rintro ⟨⟨ht,hj,htr,hb⟩,hn⟩
    have h : ¬ t ≤ r := fun h => hn ⟨ht,hj,h,hb⟩
    exact ⟨by omega,ht,hj,hb⟩
  · rintro ⟨he,ht,hj,hb⟩
    exact ⟨⟨ht,hj,he.le,hb⟩,fun hh => by have := hh.2.2.1; omega⟩

theorem stageRows_initial (final : Bool) : o.stageRows final 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨t,b,j⟩ hc
  obtain ⟨ht,_,h,_⟩ := o.mem_stageRows.mp hc
  exact Nat.not_succ_le_zero _ ((mem_Icc.mp ht).1.trans h)

theorem stageRows_terminal (final : Bool) :
    o.stageRows final o.terminalStage \ o.stageRows final o.lastScale =
      o.Bplus.image (fun j => (o.terminalStage,false,j)) := by
  ext ⟨t,b,j⟩
  change (t,b,j) ∈ o.stageRows final (o.lastScale+1) \ o.stageRows final o.lastScale ↔ _
  rw [o.stageRows_new,mem_image]
  have hn : o.terminalStage ∉ o.intermediate := by simp [terminalStage,intermediate]
  constructor
  · rintro ⟨rfl,_,_,hb⟩
    cases b
    · refine ⟨j,?_,rfl⟩
      exact ((show o.centralAt j o.terminalStage from hb).resolve_left
        (fun h => hn h.1)).2
    · exact (hn (show o.extraAt final j o.terminalStage from hb).1).elim
  · rintro ⟨l,hl,he⟩
    cases he
    exact ⟨rfl,o.terminal_mem,(mem_filter.mp hl).1,Or.inr ⟨rfl,hl⟩⟩

theorem central_copies (final : Bool) (hj : j ∈ o.recent) (hr : r ∈ o.intermediate) :
    (o.stages.filter fun t => (t,false,j) ∈ o.stageRows final r) =
      (Icc 1 r).filter fun t => F t ≤ o.f j := by
  ext t
  rw [mem_filter,o.mem_stageRows,mem_filter,mem_Icc]
  have hr' := (mem_Icc.mp hr).2
  constructor
  · rintro ⟨ht,_,_,htr,hc⟩
    refine ⟨⟨(mem_Icc.mp ht).1,htr⟩,?_⟩
    have hn : t ≠ o.terminalStage := by unfold terminalStage; omega
    exact ((show o.centralAt j t from hc).resolve_right (fun h => hn h.1)).2
  · rintro ⟨⟨ht,htr⟩,hf⟩
    have hi : t ∈ o.intermediate := mem_Icc.mpr ⟨ht,htr.trans hr'⟩
    have hs := o.mem_stages.mpr (Or.inl hi)
    exact ⟨hs,hs,hj,htr,Or.inl ⟨hi,hf⟩⟩

def centralPrice := o.p / L n^10
def upperPrice (j : Fin k) (t : ℕ) :=
  (o.w j/L n) * (o.Rf j/T n) * Real.exp (-Real.sqrt (o.qAt j t))
def lowerPrice (j : Fin k) :=
  o.w j * Real.exp (-4*T n/Real.sqrt (o.sPrime j)) / (L n*T n^300)

def copyPrice (c : StageCopy k) :=
  if c.2.1 then
    if o.upperRange c.2.2 then o.upperPrice c.2.2 c.1 else o.lowerPrice c.2.2
  else o.centralPrice

theorem centralPrice_pos : 0 < o.centralPrice := div_pos o.pp (pow_pos o.lp _)

theorem upperPrice_pos (hj : j ∈ o.extraRows final) (t : ℕ) : 0 < o.upperPrice j t :=
  mul_pos (mul_pos (div_pos (o.wp j (o.mem_extraRows.mp hj).2.1) o.lp)
    (div_pos (zero_lt_one.trans_le (o.Rf_ge hj)) o.tp)) (Real.exp_pos _)

theorem lowerPrice_pos (hj : j ∈ o.extraRows final) : 0 < o.lowerPrice j :=
  div_pos (mul_pos (o.wp j (o.mem_extraRows.mp hj).2.1) (Real.exp_pos _))
    (mul_pos o.lp (pow_pos o.tp _))

theorem copyPrice_pos {c : StageCopy k} (hc : c ∈ o.stageRows final r) :
    0 < o.copyPrice c := by
  rcases c with ⟨t,b,j⟩
  cases b
  · exact o.centralPrice_pos
  · have he : o.extraAt final j t := (o.mem_stageRows.mp hc).2.2.2
    change 0 < if o.upperRange j then o.upperPrice j t else o.lowerPrice j
    split
    · exact o.upperPrice_pos he.2.1 _
    · exact o.lowerPrice_pos he.2.1

def Csr (final : Bool) (r : ℕ) (c : o.stageRows final r) :=
  atPrice (o.c c.val.2.2) (o.copyPrice c.val)

theorem Csr_retained (h : r ≤ t) (c : o.stageRows final r) :
    o.Csr final t ⟨c.val,o.stageRows_mono final h c.property⟩ = o.Csr final r c := rfl

def Jstar (final : Bool) (S : Finset (Fin m)) :=
  ∑ r ∈ o.stages, o.p*o.a*o.stageWeight r * deltaJ (o.Csr final r) S

theorem Jstar_split (final : Bool) (S : Finset (Fin m)) :
    o.Jstar final S =
      (∑ r ∈ o.intermediate, o.p*o.a*F r * deltaJ (o.Csr final r) S) +
      o.p*o.a*F o.lastScale * deltaJ (o.Csr final o.terminalStage) S := by
  have he : o.stages = insert o.terminalStage o.intermediate := by
    ext r
    rw [o.mem_stages,mem_insert,or_comm]
  have hn : o.terminalStage ∉ o.intermediate := by simp [terminalStage,intermediate]
  rw [Jstar,he,sum_insert hn,o.stageWeight_terminal,add_comm]
  exact congrArg (· + _) (sum_congr rfl fun r hr => by rw [o.stageWeight_intermediate hr])

theorem Jstar_nonneg (final : Bool) (S : Finset (Fin m)) : 0 ≤ o.Jstar final S :=
  sum_nonneg fun r _ => mul_nonneg
    (mul_pos (mul_pos o.pp o.ap) (o.stageWeight_pos r)).le (deltaJ_nonneg _ _)

theorem Jstar_univ (final : Bool) : o.Jstar final univ = 0 := by
  simp [Jstar,deltaJ_univ]

theorem Jstar_antitone (final : Bool) : Antitone (o.Jstar final) := by
  intro S S' h
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (deltaJ_antitone _ h)
    (mul_pos (mul_pos o.pp o.ap) (o.stageWeight_pos r)).le

end OrderData

variable {ι : Type*}

/-- Second determinant over all late preparations in the prefix. -/
def Jstar (I : Finset ι) (o : ι → OrderData n m k) (final : ι → Bool)
    (S : ι → Finset (Fin m)) := ∑ s ∈ I, (o s).Jstar (final s) (S s)

theorem Jstar_nonneg (I : Finset ι) (o : ι → OrderData n m k) (final : ι → Bool)
    (S : ι → Finset (Fin m)) : 0 ≤ Jstar I o final S :=
  sum_nonneg fun s _ => (o s).Jstar_nonneg _ _

end Slicing.Paper
end
end

@[expose] public section

/-! # §7. The literal two chains, including (38) and the terminal copies -/
noncomputable section
namespace Slicing.Paper.Correction
open Matrix Finset Slicing.Manuscript.MatrixDrop OrderData
open scoped Classical
variable {N n k m t : ℕ} {o : OrderData N n k} {D : ℝ}

namespace Dyadic
variable (d : Dyadic o) (hD : 1 < D) (F₁ : Finset (Fin n))

def moderateAt (o : OrderData N n k) (j : Fin k) (r : ℕ) :=
  r < o.terminalStage ∧
    (j ∈ o.C \ o.B ∨ (o.a ≤ o.f j ∧
      if r = 0 then j ∈ o.B \ o.heavy else j ∈ o.B ∧ o.f j < F r))

theorem moderate_zero (j : Fin k) :
    moderateAt o j 0 ↔ j ∈ o.C \ o.B ∨ o.a ≤ o.f j ∧ j ∈ o.B \ o.heavy := by
  simp [moderateAt,terminalStage]

theorem moderate_terminal (j : Fin k) : ¬moderateAt o j o.terminalStage := by
  simp [moderateAt]

def insertionRows (o : OrderData N n k) (final : Bool) (r : ℕ) : Rows (k+(k+k)) n :=
  Matrix.of (Fin.append
    (fun j : Fin k => if moderateAt o j r then atPrice (o.c j) (o.p*o.a) else 0)
    (Fin.append
      (fun j : Fin k => if j ∈ o.recent ∧ o.centralAt j r then
        atPrice (o.c j) o.centralPrice else 0)
      (fun j : Fin k => if o.extraAt final j r then
        atPrice (o.c j) (o.copyPrice (r,true,j)) else 0)))

def stageCap (o : OrderData N n k) (D : ℝ) (r : ℕ) :=
  eta N D^2 / (o.p*L N*F (r-1)*o.a)

theorem stageCap_pos (o : OrderData N n k) (hD : 1 < D) (r : ℕ) :
    0 < stageCap o D r :=
  div_pos (pow_pos (eta_pos (by linarith only [o.ht]) hD) _)
    (mul_pos (mul_pos (mul_pos o.pp o.lp) (F_pos _)) o.ap)

theorem stageCap_initial (o : OrderData N n k) (D : ℝ) :
    stageCap o D 0 = eta N D^2 / (o.p*L N*o.a) ∧ stageCap o D 1 = stageCap o D 0 := by
  simp [stageCap,F]

theorem stageCap_double (o : OrderData N n k) (D : ℝ) (r : ℕ) (hr : 0 < r) :
    2*stageCap o D r = stageCap o D (r+1) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [stageCap,Nat.succ_sub_one,F_succ]
  ring

theorem stageCap_mono (o : OrderData N n k) (hD : 1 < D) (r : ℕ) :
    stageCap o D r ≤ stageCap o D (r+1) := by
  cases r with
  | zero => exact (stageCap_initial o D).2.symm.le
  | succ r =>
    rw [← stageCap_double o D _ (Nat.succ_pos _)]
    linarith only [stageCap_pos o hD (r+1)]

def chains (final : Bool) (a : Fin 2) :
    Insertions F₁.card (k+(k+k)) (o.terminalStage+1) where
  start := if a = 0 then 0 else (d.beforeFace hD F₁).base d.last
  psd := by split; exact PosSemidef.zero; exact (d.beforeFace hD F₁).base_psd _
  feature j := (insertionRows o final j).submatrix id (F₁.orderEmbOfFin rfl)
  κ := stageCap o D
  pos j _ := stageCap_pos o hD j

theorem chains_zero (final : Bool) : (d.chains hD F₁ final 0).start = 0 := by
  simp [chains]

theorem chains_one (final : Bool) :
    (d.chains hD F₁ final 1).start = (d.beforeFace hD F₁).base d.last := by
  simp [chains]

theorem chains_double (final : Bool) (b : Fin 2) (j : ℕ) (hj : 0 < j) :
    2*(d.chains hD F₁ final b).κ j ≤ (d.chains hD F₁ final b).κ (j+1) :=
  (stageCap_double o D j hj).le

open ColumnTest

def unscaled (o : OrderData N n k) (F₁ : Finset (Fin n)) (j : Fin k) (i : Fin F₁.card) :=
  o.c j (F₁.orderEmbOfFin rfl i)

def terminalRows (o : OrderData N n k) (F₁ : Finset (Fin n)) :=
  mask (unscaled o F₁) o.Bplus

def other (o : OrderData N n k) (D : ℝ) (F₁ : Finset (Fin n))
    (old : Finset (Fin k)) : ColumnTest F₁.card :=
  ((total (o.recent \ o.C) (fun j => raw (unscaled o F₁ j) (width N D))).join
    (total old (fun j => raw (unscaled o F₁ j) (oldWidth N)))).join
      (total o.B (fun j => moving (unscaled o F₁ j) o.lp o.pp (eta N D)))

def more (final : Bool) (old : Finset (Fin k)) : ColumnTest F₁.card :=
  (pair (d.chains hD F₁ final) (terminalRows o F₁) (eta N D/L N^2)).join
    (other o D F₁ old)

open Slicing.Manuscript.MatrixDrop.TwoChains

theorem halt_chains (final : Bool) (old : Finset (Fin k)) :
    let f := d.beforeFace hD F₁
    let u := eta N D/L N^2
    let p := d.more hD F₁ final old
    ∃ (K : Finset (Fin n)) (l : ℕ) (e : Fin l ↪ Fin F₁.card),
      K ⊆ F₁ ∧ (d.paddedChain hD K).A = o.restrict K ∧
      (∀ i, ((d.paddedChain hD K).freeze D).test i ≤ 1) ∧
      (∀ i, (f.face e).tests u i + p.score e i ≤ 1) ∧
      (∀ i, (∑ a, (stack (fun b => subchain (d.chains hD F₁ final b) e)
        ((terminalRows o F₁).submatrix id e) u a i)^2) ≤ 1) ∧
      (∀ Df : Rows k l, ∀ i,
        (∑ b, charge (fun a => subchain (d.chains hD F₁ final a) e) Df 0 b i) ≤ 1) ∧
      K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding) ∧
      ((F₁ \ K).card:ℝ) ≤ (f.potential u - (f.face e).potential u) +
        (p.pot (Function.Embedding.refl _) - p.pot e) := by
  intro f u p
  obtain ⟨K,l,e,hk,ha,ht,hh,he,hc⟩ := d.halt hD F₁ p
  have hs (i : Fin l) :
      (pair (d.chains hD F₁ final) (terminalRows o F₁) u).score e i ≤ 1 :=
    (le_add_of_nonneg_right ((other o D F₁ old).nn e i)).trans
      ((le_add_of_nonneg_left ((f.column u).nn e i)).trans (hh i))
  refine ⟨K,l,e,hk,ha,ht,hh,fun i => ?_,fun Df i => ?_,he,hc⟩
  · rw [← pair_stack]
    exact hs i
  exact (vertical_le _ _ _ _ _ Df).trans (hs i)

end Dyadic
end Slicing.Paper.Correction
end
end

@[expose] public section

/-! # §7. The two simultaneous fall chains on the original coordinates -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix Slicing.Manuscript.MatrixDrop OrderData ColumnTest
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N n k l : ℕ} {o : OrderData N n k} {D : ℝ}
  (d : Dyadic o) (hD : 1 < D) (K : Finset (Fin n)) (final : Bool)

/-- Same prices and lists as before deletion. Deleted columns are zeroed. -/
def ambient (a : Fin 2) : Insertions n (k+(k+k)) (o.terminalStage+1) where
  start := if a = 0 then 0 else ((d.paddedChain hD K).freeze D).base d.last
  psd := by split; exact PosSemidef.zero; exact ((d.paddedChain hD K).freeze D).base_psd _
  feature j := survivingMatrix (insertionRows o final j) K
  κ := stageCap o D
  pos j _ := stageCap_pos o hD j

def terminal (o : OrderData N n k) (K : Finset (Fin n)) : Rows k n :=
  survivingMatrix (mask o.c o.Bplus) K

theorem ambient_first : (d.ambient hD K final 0).start = 0 := by simp [ambient]

theorem ambient_second :
    (d.ambient hD K final 1).start = ((d.paddedChain hD K).freeze D).base d.last := by
  simp [ambient]

theorem ambient_mono (b : Fin 2) (j : ℕ) :
    (d.ambient hD K final b).κ j ≤ (d.ambient hD K final b).κ (j+1) :=
  stageCap_mono o hD j

theorem ambient_double (b : Fin 2) (j : ℕ) (hj : 0 < j) :
    2*(d.ambient hD K final b).κ j ≤ (d.ambient hD K final b).κ (j+1) :=
  (stageCap_double o D j hj).le

theorem ambient_support (u : ℝ) (v : Fin l ↪ Fin n) (hk : K = univ.map v) :
    Supported (pair (d.ambient hD K final) (terminal o K) u) v := by
  have hm (i : Fin n) (hi : i ∉ Set.range v) : i ∉ K := by
    rw [hk,mem_map]
    exact fun ⟨j,_,hj⟩ => hi ⟨j,hj⟩
  apply pair_support
  · intro a i hi j
    simp only [ambient]
    split
    · rfl
    exact (((d.paddedChain hD K).freeze D).absent_base i
      (d.padded_absent hD K i (hm i hi)) d.last j).1
  · intro a r i hi j
    simp [ambient,survivingMatrix,hm i hi]
  · intro i hi j
    simp [terminal,survivingMatrix,hm i hi]

variable (F₁ : Finset (Fin n)) (e : Fin l ↪ Fin F₁.card)

theorem ambient_subchain (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (b : Fin 2) :
    subchain (d.ambient hD K final b) (e.trans (F₁.orderEmbOfFin rfl).toEmbedding) =
      subchain (d.chains hD F₁ final b) e := by
  let v := e.trans (F₁.orderEmbOfFin rfl).toEmbedding
  have hm (i) : v i ∈ K := hk.symm ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hb : ((d.ambient hD K final b).start).submatrix v v =
      ((d.chains hD F₁ final b).start).submatrix e e := by
    simp only [chains,ambient]
    split
    · rfl
    rw [← Frozen.face_base,← Frozen.face_base,d.padded_face hD v K hm]
    rfl
  have hf : (fun j => ((d.ambient hD K final b).feature j).submatrix id v) =
      fun j => ((d.chains hD F₁ final b).feature j).submatrix id e := by
    funext j
    ext a i
    simp only [ambient,chains,submatrix_apply,survivingMatrix,of_apply,hm,ite_true]
    rfl
  unfold subchain
  congr 1

theorem terminal_submatrix (o : OrderData N n k)
    (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding)) :
    (terminal o K).submatrix id (e.trans (F₁.orderEmbOfFin rfl).toEmbedding) =
      (terminalRows o F₁).submatrix id e := by
  let v := e.trans (F₁.orderEmbOfFin rfl).toEmbedding
  have hm (i) : v i ∈ K := hk.symm ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  ext j i
  change (if v i ∈ K then mask o.c o.Bplus j (v i) else 0) = _
  rw [ite_eq_left (hm i)]
  rfl

theorem transfer_caps (u : ℝ)
    (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (ht : ∀ i, (∑ a, (stack (fun b => subchain (d.chains hD F₁ final b) e)
      ((terminalRows o F₁).submatrix id e) u a i)^2) ≤ 1) :
    (∀ i, (∑ a, (stack (d.ambient hD K final) (terminal o K) u a i)^2) ≤ 1) ∧
    (∀ Df : Rows k n, ∀ i, (∑ b, charge (d.ambient hD K final) Df 0 b i) ≤ 1) := by
  let v := e.trans (F₁.orderEmbOfFin rfl).toEmbedding
  have hh (i : Fin l) :
      (pair (d.ambient hD K final) (terminal o K) u).score v i ≤ 1 := by
    rw [pair_stack,show (fun b => subchain (d.ambient hD K final b) v) =
      (fun b => subchain (d.chains hD F₁ final b) e) from
        funext (d.ambient_subchain hD K final F₁ e hk),terminal_submatrix K F₁ e o hk]
    exact ht i
  have ha := (d.ambient_support hD K final u v hk).transfer hh
  constructor
  · intro i
    have h := ha i
    rw [pair_stack] at h
    exact h
  · intro Df i
    exact (vertical_le (d.ambient hD K final) (Function.Embedding.refl _)
      (terminal o K) u i Df).trans (ha i)

theorem halt_ambient (old : Finset (Fin k)) :
    let f := d.beforeFace hD F₁
    let u := eta N D/L N^2
    let p := d.more hD F₁ final old
    ∃ (K : Finset (Fin n)) (l : ℕ) (e : Fin l ↪ Fin F₁.card),
      K ⊆ F₁ ∧ (d.paddedChain hD K).A = o.restrict K ∧
      (∀ i, ((d.paddedChain hD K).freeze D).test i ≤ 1) ∧
      (∀ i, (f.face e).tests u i + p.score e i ≤ 1) ∧
      (∀ i, (∑ a, (stack (d.ambient hD K final) (terminal o K) u a i)^2) ≤ 1) ∧
      (∀ Df : Rows k n, ∀ i, (∑ b, charge (d.ambient hD K final) Df 0 b i) ≤ 1) ∧
      K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding) ∧
      ((F₁ \ K).card:ℝ) ≤ (f.potential u - (f.face e).potential u) +
        (p.pot (Function.Embedding.refl _) - p.pot e) := by
  intro f u p
  obtain ⟨K,l,e,hk,ha,ht,hh,hs,_,he,hc⟩ := d.halt_chains hD F₁ final old
  obtain ⟨hs',hv⟩ := d.transfer_caps hD K final F₁ e u he hs
  exact ⟨K,l,e,hk,ha,ht,hh,hs',hv,he,hc⟩

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-!
The two quadratic Gram estimates. The rank-one change in the rectangular
factor induces a rank-at-most-two change in the Gram matrix.
-/

noncomputable section
namespace Slicing

open Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
private lemma transpose_self_psd (X : Matrix m n ℝ) : (Xᵀ * X).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X

/-- Compression identity (G2), for any isometric inclusion. -/
theorem G2 (G : Matrix n n ℝ) (J : Matrix n m ℝ) (hG : Gᵀ = G) (hJ : Jᵀ * J = 1) :
    Jᵀ * G ^ 2 * J - (Jᵀ * G * J) ^ 2 = Jᵀ * G * (1 - J * Jᵀ) * G * J ∧
    (Jᵀ * G ^ 2 * J - (Jᵀ * G * J) ^ 2).PosSemidef := by
  have he : Jᵀ * G ^ 2 * J - (Jᵀ * G * J) ^ 2 = Jᵀ * G * (1 - J * Jᵀ) * G * J := by
    simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  refine ⟨he, ?_⟩
  let C := 1 - J * Jᵀ
  have hs : Cᵀ = C := by simp [C]
  have hi : C * C = C := by
    have hp : J * Jᵀ * (J * Jᵀ) = J * Jᵀ := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc J Jᵀ J, hJ, Matrix.mul_one]
    unfold C
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hp, sub_self, sub_zero]
  have h := transpose_self_psd (C * (G * J))
  rw [transpose_mul, hs, transpose_mul, hG, Matrix.mul_assoc, ← Matrix.mul_assoc C C, hi] at h
  rw [he]
  simpa only [C, Matrix.mul_assoc] using h

private def prec (X A : Matrix n n ℝ) : Matrix n n ℝ :=
  1 + Xᵀ * X + A

private lemma prec_pd (X : Matrix n n ℝ) {A : Matrix n n ℝ} (ha : A.PosSemidef) :
    (prec X A).PosDef :=
  (PosDef.one.add_posSemidef (transpose_self_psd X)).add_posSemidef ha

omit [DecidableEq n] in
private lemma dot_nonneg (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

omit [DecidableEq n] in
private lemma dot_diff (v w : n → ℝ) : 2 * (v ⬝ᵥ w) ≤ v ⬝ᵥ v + w ⬝ᵥ w := by
  have h := dot_nonneg (v - w)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w v] at h
  linarith

/-- Contractivity of both the identity and the X block in the Gram metric. -/
private lemma prec_bounds (X : Matrix n n ℝ) {A : Matrix n n ℝ} (ha : A.PosSemidef)
    (z : n → ℝ) :
    z ⬝ᵥ (prec X A)⁻¹ *ᵥ z ≤ z ⬝ᵥ z ∧
    (z ᵥ* X) ⬝ᵥ (prec X A)⁻¹ *ᵥ (z ᵥ* X) ≤ z ⬝ᵥ z := by
  let M := prec X A
  have hm : IsUnit M.det := isUnit_iff_ne_zero.mpr (prec_pd X ha).det_pos.ne'
  have h (v : n → ℝ) :
      let u := M⁻¹ *ᵥ v
      u ⬝ᵥ u + (X *ᵥ u) ⬝ᵥ (X *ᵥ u) ≤ v ⬝ᵥ u := by
    let u := M⁻¹ *ᵥ v
    have hu : M *ᵥ u = v := by
      unfold u
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv M hm, one_mulVec]
    have he : u ⬝ᵥ u + (X *ᵥ u) ⬝ᵥ (X *ᵥ u) + u ⬝ᵥ A *ᵥ u = v ⬝ᵥ u := by
      conv_rhs => rw [dotProduct_comm, ← hu]
      unfold M prec
      rw [add_mulVec, add_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_add,
        dotProduct_add, dotProduct_transpose_mulVec]
    have hn : 0 ≤ u ⬝ᵥ A *ᵥ u := by
      simpa only [star_trivial] using ha.dotProduct_mulVec_nonneg u
    exact (le_add_of_nonneg_right hn).trans_eq he
  constructor
  · let u := M⁻¹ *ᵥ z
    change z ⬝ᵥ u ≤ z ⬝ᵥ z
    have hu : u ⬝ᵥ u + (X *ᵥ u) ⬝ᵥ (X *ᵥ u) ≤ z ⬝ᵥ u := h z
    linarith only [hu, dot_nonneg (X *ᵥ u), dot_diff z u]
  · let u := M⁻¹ *ᵥ (z ᵥ* X)
    change (z ᵥ* X) ⬝ᵥ u ≤ z ⬝ᵥ z
    have hu : u ⬝ᵥ u + (X *ᵥ u) ⬝ᵥ (X *ᵥ u) ≤ (z ᵥ* X) ⬝ᵥ u := h _
    rw [← dotProduct_mulVec] at hu ⊢
    linarith only [hu, dot_nonneg u, dot_diff z (X *ᵥ u)]

/-- Sylvester's determinant identity evaluated on the two update directions. -/
private lemma det_two {M : Matrix n n ℝ} (hm : M.PosDef) (x z : n → ℝ) (c : ℝ) :
    (M + (vecMulVec x z + vecMulVec z (x + c • z))).det =
    M.det * ((1 + z ⬝ᵥ M⁻¹ *ᵥ x)^2 + (z ⬝ᵥ M⁻¹ *ᵥ z) * (c - x ⬝ᵥ M⁻¹ *ᵥ x)) := by
  let U : Matrix n (Fin 2) ℝ := Matrix.of fun i => ![x i, z i]
  let V : Matrix (Fin 2) n ℝ := Matrix.of ![z, x + c • z]
  have huv : U * V = vecMulVec x z + vecMulVec z (x + c • z) := by
    ext i j
    simp [U, V, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply]
  have he (i j : Fin 2) : (V * M⁻¹ * U) i j = V i ⬝ᵥ M⁻¹ *ᵥ Uᵀ j := by
    rw [Matrix.mul_assoc]
    rfl
  have hs : x ⬝ᵥ M⁻¹ *ᵥ z = z ⬝ᵥ M⁻¹ *ᵥ x := by
    simpa only [star_trivial] using hm.inv.isHermitian.star_dotProduct_mulVec_comm x z
  rw [← huv, Matrix.det_add_mul U V (isUnit_iff_ne_zero.mpr hm.det_pos.ne'), det_fin_two]
  have h0 : Uᵀ 0 = x := rfl
  have h1 : Uᵀ 1 = z := rfl
  have k0 : V 0 = z := rfl
  have k1 : V 1 = x + c • z := rfl
  simp only [Matrix.add_apply, he, h0, h1, k0, k1, add_dotProduct, smul_dotProduct,
    smul_eq_mul, hs, Matrix.one_apply, ite_true, ite_false, zero_ne_one, one_ne_zero]
  ring

private lemma det_scalar {a b c d t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (ha' : a ≤ c) (hd : d ≤ t^2 * c) (hcs : b * b ≤ a * d) :
    (1 + b)^2 + a * (t^2 * c - d) ≤ (1 + t * c)^2 := by
  have hac := mul_le_mul_of_nonneg_right ha' (mul_nonneg (sq_nonneg t) hc)
  have hb2 : b ^ 2 ≤ (t * c)^2 := by
    linarith only [hcs, mul_le_mul_of_nonneg_left hd ha, hac]
  have hb : b ≤ t * c := by
    by_contra! h
    have htc := mul_nonneg ht hc
    linarith only [hb2, mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (htc.trans_lt h) htc)]
  linarith only [hb, hcs, hac]

private lemma det_step (X : Matrix n n ℝ) {A : Matrix n n ℝ} (ha : A.PosSemidef)
    (z : n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (prec (X + t • vecMulVec z z) A).det ≤ (prec X A).det * (1 + t * (z ⬝ᵥ z))^2 := by
  let w := t • z
  let x := w ᵥ* X
  let M := prec X A
  have hm : M.PosDef := prec_pd X ha
  have hw : w ⬝ᵥ w = t^2 * (z ⬝ᵥ z) := by
    simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hu : prec (X + t • vecMulVec z z) A =
      M + (vecMulVec x z + vecMulVec z (x + (w ⬝ᵥ w) • z)) := by
    rw [← smul_vecMulVec]
    change prec (X + vecMulVec w z) A = _
    unfold M prec
    rw [transpose_add, transpose_vecMulVec, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      mul_vecMulVec, mulVec_transpose, vecMulVec_mul_vecMulVec, vecMulVec_mul, vecMulVec_add]
    unfold x
    ac_rfl
  have hz : 0 ≤ z ⬝ᵥ M⁻¹ *ᵥ z := by
    simpa only [star_trivial] using hm.inv.posSemidef.dotProduct_mulVec_nonneg z
  have hd : x ⬝ᵥ M⁻¹ *ᵥ x ≤ t^2 * (z ⬝ᵥ z) := (prec_bounds X ha w).2.trans_eq hw
  have hcs : (z ⬝ᵥ M⁻¹ *ᵥ x) * (z ⬝ᵥ M⁻¹ *ᵥ x) ≤ (z ⬝ᵥ M⁻¹ *ᵥ z) * (x ⬝ᵥ M⁻¹ *ᵥ x) := by
    simpa only [star_trivial] using hm.inv.star_dotProduct_mulVec_mul_le z x
  rw [hu, det_two hm, hw]
  exact mul_le_mul_of_nonneg_left (det_scalar hz (dot_nonneg z) ht (prec_bounds X ha z).1 hd hcs)
    hm.det_pos.le

private lemma log_step (X : Matrix n n ℝ) {A : Matrix n n ℝ} (ha : A.PosSemidef)
    (z : n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.log (prec (X + t • vecMulVec z z) A).det - Real.log (prec X A).det ≤
      2 * Real.log (1 + t * (z ⬝ᵥ z)) := by
  have hp : 0 < 1 + t * (z ⬝ᵥ z) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (dot_nonneg z))
  have h := Real.log_le_log (prec_pd _ ha).det_pos (det_step X ha z ht)
  rw [Real.log_mul (prec_pd X ha).det_pos.ne' (pow_ne_zero 2 hp.ne'), Real.log_pow,
    Nat.cast_ofNat] at h
  linarith only [h]

/-- Logarithm of the determinant in the quadratic Gram estimate. -/
def logGramDet (P : ℝ) (G A : Matrix n n ℝ) : ℝ :=
  Real.log (1 + (P⁻¹ • G) ^ 2 + A).det

/-- The rank-one estimate (G1). The scalar z ⬝ᵥ z is the squared Euclidean length. -/
theorem G1 (G A : Matrix n n ℝ) (hG : G.PosSemidef) (ha : A.PosSemidef)
    (z : n → ℝ) (P : ℝ) (hp : 0 < P) :
    |logGramDet P (G + vecMulVec z z) A - logGramDet P G A| ≤
      2 * Real.log (1 + (z ⬝ᵥ z) / P) := by
  let X := P⁻¹ • G
  let Y := X + P⁻¹ • vecMulVec z z
  have hg : Gᵀ = G := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hx : Xᵀ = X := by simp [X, hg]
  have hy : Yᵀ = Y := by simp [Y, hx, transpose_vecMulVec]
  have hx' : logGramDet P G A = Real.log (prec X A).det := by
    rw [prec, hx, logGramDet, sq]
  have hy' : logGramDet P (G + vecMulVec z z) A = Real.log (prec Y A).det := by
    rw [prec, hy, logGramDet, smul_add, sq]
  have hrev : -Y + P⁻¹ • vecMulVec z z = -X := by
    unfold Y
    rw [neg_add_rev, add_comm, ← add_assoc, add_neg_cancel, zero_add]
  have hneg (W : Matrix n n ℝ) : prec (-W) A = prec W A := by simp [prec]
  rw [hx', hy', div_eq_mul_inv, mul_comm _ P⁻¹, abs_le]
  refine ⟨?_, log_step X ha z (inv_nonneg.mpr hp.le)⟩
  have h := log_step (-Y) ha z (inv_nonneg.mpr hp.le)
  rw [hrev, hneg, hneg] at h
  linarith only [h]

private lemma det_outer_mono {M : Matrix n n ℝ} (hm : M.PosDef) (z : n → ℝ) :
    M.det ≤ (M + vecMulVec z z).det := by
  have h : (M + vecMulVec z z).det = M.det * (1 + z ⬝ᵥ M⁻¹ *ᵥ z) := by
    simpa using det_two hm 0 z 1
  have hz : 0 ≤ z ⬝ᵥ M⁻¹ *ᵥ z := by
    simpa only [star_trivial] using hm.inv.posSemidef.dotProduct_mulVec_nonneg z
  rw [h]
  exact le_mul_of_one_le_right hm.det_pos.le (le_add_of_nonneg_right hz)

section CoordinateDeletion

variable {d : ℕ}

/-- The log determinant drop under deletion of one principal row and column. -/
theorem log_cofactor {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hm : M.PosDef) (i : Fin (d + 1)) :
    1 - M⁻¹ i i ≤ Real.log M.det - Real.log (M.submatrix i.succAbove i.succAbove).det := by
  have hp := (hm.submatrix (e := i.succAbove) Fin.succAbove_right_injective).det_pos
  have h : M⁻¹ i i = (M.submatrix i.succAbove i.succAbove).det / M.det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul]
    simp [div_eq_mul_inv, mul_comm]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp hm.det_pos)
  rw [Real.log_div hp.ne' hm.det_pos.ne', ← h] at hlog
  linarith only [hlog]

/-- The frozen principal matrix is a rank-one addition to the recomputed matrix. -/
private lemma prec_submatrix (X A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (i : Fin (d + 1)) :
    (prec X A).submatrix i.succAbove i.succAbove =
      prec (X.submatrix i.succAbove i.succAbove) (A.submatrix i.succAbove i.succAbove) +
      vecMulVec (fun j => X i (i.succAbove j)) (fun j => X i (i.succAbove j)) := by
  ext j k
  simp only [prec, submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
    transpose_apply, vecMulVec_apply, Fin.succAbove_right_inj]
  rw [Fin.sum_univ_succAbove _ i]
  ring

/-- Deleting coordinate i and recomputing the square can only improve the
cofactor bound in (G2). -/
theorem G2_drop (G A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hG : G.PosSemidef) (ha : A.PosSemidef) (P : ℝ) (i : Fin (d + 1)) :
    1 - ((1 + (P⁻¹ • G)^2 + A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)⁻¹) i i ≤
      logGramDet P G A - logGramDet P (G.submatrix i.succAbove i.succAbove)
        (A.submatrix i.succAbove i.succAbove) := by
  let X := P⁻¹ • G
  have hg : Gᵀ = G := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hx : Xᵀ = X := by simp [X, hg]
  have hm := prec_pd X ha
  have hn := prec_pd (X.submatrix i.succAbove i.succAbove) (ha.submatrix i.succAbove)
  have h := log_cofactor hm i
  rw [prec_submatrix] at h
  have hle := (h.trans (sub_le_sub_left
    (Real.log_le_log hn.det_pos (det_outer_mono hn (fun j => X i (i.succAbove j)))) _))
  have hx' : (X.submatrix i.succAbove i.succAbove)ᵀ = X.submatrix i.succAbove i.succAbove := by
    rw [transpose_submatrix, hx]
  simp only [prec, hx, hx'] at hle
  unfold logGramDet
  rw [sq, sq]
  exact hle

end CoordinateDeletion

private lemma weighted_log (c P : ℝ) (hc : 0 ≤ c) (hp : 0 < P) :
    P * (2 * Real.log (1 + c / P)) ≤ 4 * Real.sqrt c * Real.sqrt P := by
  have hx := div_nonneg hc hp.le
  have h1 : 1 + c / P ≤ (1 + Real.sqrt (c / P)) ^ 2 := by
    linarith only [Real.sq_sqrt hx, Real.sqrt_nonneg (c / P)]
  have h2 := Real.log_le_log (add_pos_of_pos_of_nonneg one_pos hx) h1
  rw [Real.log_pow, Nat.cast_ofNat] at h2
  have h3 := Real.log_le_sub_one_of_pos
    (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg (c / P)))
  calc
    _ ≤ P * (4 * Real.sqrt (c / P)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, h3]) hp.le
    _ = 4 * Real.sqrt c * (P / Real.sqrt P) := by rw [Real.sqrt_div hc]; ring
    _ = _ := by rw [Real.div_sqrt]

/-- (S18)–(S19). The extra matrices may vary arbitrarily over the scales.
Weights decrease by a factor of at least 1.8, including the dyadic case. -/
theorem G1_geometric (G : Matrix n n ℝ) (hG : G.PosSemidef) (z : n → ℝ)
    (A : ℕ → Matrix n n ℝ) (P : ℕ → ℝ) (s : ℕ)
    (ha : ∀ k < s, (A k).PosSemidef) (hp : ∀ k < s, 0 < P k)
    (hr : ∀ k < s, 9 * P (k+1) ≤ 5 * P k) :
    (∑ k ∈ Finset.range s, P k * |logGramDet (P k) (G + vecMulVec z z) (A k) -
      logGramDet (P k) G (A k)|) ≤ 16 * Real.sqrt (z ⬝ᵥ z) * Real.sqrt (P 0) := by
  let B : ℕ → ℝ := fun k => 16 * Real.sqrt (z ⬝ᵥ z) * Real.sqrt (P k)
  calc
    _ ≤ ∑ k ∈ Finset.range s, (B k - B (k+1)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hl := Finset.mem_range.mp hk
      have h := (mul_le_mul_of_nonneg_left (G1 G (A k) hG (ha k hl) z (P k) (hp k hl))
        (hp k hl).le).trans (weighted_log _ _ (dot_nonneg z) (hp k hl))
      refine h.trans ?_
      have hs : Real.sqrt (P (k+1)) ≤ 3 / 4 * Real.sqrt (P k) := by
        apply Real.sqrt_le_iff.mpr
        constructor
        · linarith only [Real.sqrt_nonneg (P k)]
        · linarith only [Real.sq_sqrt (hp k hl).le, hr k hl, hp k hl]
      unfold B
      linarith only [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (z ⬝ᵥ z))]
    _ = B 0 - B s := Finset.sum_range_sub' B s
    _ ≤ B 0 := sub_le_self _ (mul_nonneg
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

end Slicing
end
end

@[expose] public section

/-!
Finite telescoping with adaptive restrictions. The dimension is an index of the
state and can decrease. One common sequence of row changes and coordinate
deletions is evaluated at any number of prices, each with its own extra matrix.
-/

noncomputable section
namespace Slicing

open Matrix

structure GramState (d : ℕ) where
  G : Matrix (Fin d) (Fin d) ℝ
  A : ℕ → Matrix (Fin d) (Fin d) ℝ
  hg : G.PosSemidef
  ha : ∀ k, (A k).PosSemidef

namespace GramState

variable {d : ℕ}

def insert (X : GramState d) (z : Fin d → ℝ) : GramState d where
  G := X.G + vecMulVec z z
  A := X.A
  hg := X.hg.add (by simpa only [star_trivial] using posSemidef_vecMulVec_self_star z)
  ha := X.ha

def erase (X : GramState (d+1)) (i : Fin (d+1)) : GramState d where
  G := X.G.submatrix i.succAbove i.succAbove
  A := fun k => (X.A k).submatrix i.succAbove i.succAbove
  hg := X.hg.submatrix _
  ha := fun k => (X.ha k).submatrix _

def value (X : GramState d) (P : ℕ → ℝ) (k : ℕ) : ℝ :=
  logGramDet (P k) X.G (X.A k)

def weight (X : GramState d) (P : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ k ∈ Finset.range s, P k * X.value P k

def diagonal (X : GramState d) (i : Fin d) (P : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 - ((1 + ((P k)⁻¹ • X.G)^2 + X.A k : Matrix (Fin d) (Fin d) ℝ)⁻¹) i i

theorem diagonal_le_drop (X : GramState (d+1)) (i : Fin (d+1)) (P : ℕ → ℝ) (k : ℕ) :
    X.diagonal i P k ≤ X.value P k - (X.erase i).value P k :=
  G2_drop X.G (X.A k) X.hg (X.ha k) (P k) i

theorem diagonal_nonneg (X : GramState d) (i : Fin d) (P : ℕ → ℝ) (k : ℕ) :
    0 ≤ X.diagonal i P k := by
  let Y := (P k)⁻¹ • X.G
  let B := Y^2 + X.A k
  let M := 1 + B
  have hy : Yᴴ = Y := by simp only [Y, conjTranspose_smul, star_trivial, X.hg.isHermitian.eq]
  have hb : B.PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self Y
    rw [hy, ← sq] at h
    exact h.add (X.ha k)
  have hm : M.PosDef := PosDef.one.add_posSemidef hb
  let v : Fin d → ℝ := Pi.single i 1
  let u := M⁻¹ *ᵥ v
  have hu : M *ᵥ u = v := by
    unfold u
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm.det_pos.ne'),
      one_mulVec]
  have hu' : u + B *ᵥ u = v := by
    simpa only [M, add_mulVec, one_mulVec] using hu
  have hq : 0 ≤ u ⬝ᵥ B *ᵥ u := by
    simpa only [star_trivial] using hb.dotProduct_mulVec_nonneg u
  have he := congrArg (fun w => u ⬝ᵥ w) hu'
  change u ⬝ᵥ (u + B *ᵥ u) = u ⬝ᵥ v at he
  rw [dotProduct_add] at he
  have hh : 0 ≤ (u-v) ⬝ᵥ (u-v) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v u] at hh
  have hv : v ⬝ᵥ v = 1 := by simp [v]
  have hvu : u ⬝ᵥ v = M⁻¹ i i := by simp [u, v]
  unfold diagonal
  rw [add_assoc]
  change 0 ≤ 1 - M⁻¹ i i
  linarith only [he, hq, hh, hv, hvu]

theorem value_nonneg (X : GramState d) (P : ℕ → ℝ) (k : ℕ) : 0 ≤ X.value P k := by
  induction d with
  | zero => simp [value, logGramDet, Matrix.det_isEmpty]
  | succ d ih =>
    exact (ih (X.erase 0)).trans (sub_nonneg.mp <|
      (X.diagonal_nonneg 0 P k).trans (X.diagonal_le_drop 0 P k))

theorem weight_nonneg (X : GramState d) {P : ℕ → ℝ} {s : ℕ} (hp : ∀ k < s, 0 < P k) :
    0 ≤ X.weight P s :=
  Finset.sum_nonneg fun k hk =>
    mul_nonneg (hp k (Finset.mem_range.mp hk)).le (X.value_nonneg P k)

end GramState

/-- A finite run from X to Y. The function D records the sum of the deleted
diagonal terms at each price. The list L contains one squared row length per
insertion or removal. No order, independence or stopping rule is required. -/
inductive GramRun (P : ℕ → ℝ) :
    {d e : ℕ} → GramState d → GramState e → (ℕ → ℝ) → List ℝ → Prop
  | stop {d} (X : GramState d) : GramRun P X X 0 []
  | insert {d e} {X : GramState d} {Y : GramState e} {D L}
      (z : Fin d → ℝ) (tail : GramRun P (X.insert z) Y D L) :
      GramRun P X Y D ((z ⬝ᵥ z) :: L)
  | remove {d e} {X : GramState d} {Y : GramState e} {D L}
      (z : Fin d → ℝ) (tail : GramRun P X Y D L) :
      GramRun P (X.insert z) Y D ((z ⬝ᵥ z) :: L)
  | delete {d e} {X : GramState (d+1)} {Y : GramState e} {D L}
      (i : Fin (d+1)) (tail : GramRun P (X.erase i) Y D L) :
      GramRun P X Y (X.diagonal i P + D) L

namespace GramRun

variable {P : ℕ → ℝ} {d e : ℕ} {X : GramState d} {Y : GramState e}
  {D : ℕ → ℝ} {L : List ℝ}

/-- Consecutive runs compose without inserting the intermediate potential. -/
theorem append {f : ℕ} {Z : GramState f} {E : ℕ → ℝ} {K : List ℝ}
    (h : GramRun P X Y D L) (tail : GramRun P Y Z E K) :
    GramRun P X Z (D + E) (L ++ K) := by
  induction h with
  | stop X => simpa using tail
  | insert z _ ih => exact .insert z (ih tail)
  | remove z _ ih => exact .remove z (ih tail)
  | delete i _ ih =>
    rw [add_assoc]
    exact .delete i (ih tail)

/-- At one price the exact logarithmic bound charges each changed row once. -/
theorem telescope (h : GramRun P X Y D L) (k : ℕ) (hp : 0 < P k) :
    D k + Y.value P k ≤ X.value P k +
      (L.map (fun c => 2 * Real.log (1 + c / P k))).sum := by
  induction h with
  | stop X => simp
  | @insert d e X Y D L z tail ih =>
    have ht : |(X.insert z).value P k - X.value P k| ≤
        2 * Real.log (1 + (z ⬝ᵥ z) / P k) := G1 _ _ X.hg (X.ha k) z _ hp
    simp only [List.map_cons, List.sum_cons]
    linarith only [ih, (abs_le.mp ht).2]
  | @remove d e X Y D L z tail ih =>
    have ht : |(X.insert z).value P k - X.value P k| ≤
        2 * Real.log (1 + (z ⬝ᵥ z) / P k) := G1 _ _ X.hg (X.ha k) z _ hp
    simp only [List.map_cons, List.sum_cons]
    linarith only [ih, (abs_le.mp ht).1]
  | @delete d e X Y D L i tail ih =>
    simp only [Pi.add_apply]
    linarith only [ih, X.diagonal_le_drop i P k]

/-- At every finite collection of positive prices, without any additions or
removals, only the difference of the two endpoint potentials occurs. -/
theorem deletions (h : GramRun P X Y D []) (s : ℕ) (hp : ∀ k < s, 0 < P k) :
    (∑ k ∈ Finset.range s, P k * D k) ≤ X.weight P s - Y.weight P s := by
  unfold GramState.weight
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k hk
  have hpk := hp k (Finset.mem_range.mp hk)
  have ht := h.telescope k hpk
  simp only [List.map_nil, List.sum_nil, add_zero] at ht
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr ht) hpk.le

private lemma at_price_step (X : GramState d) (z : Fin d → ℝ) (k : ℕ)
    (hp : 0 < P k) :
    |(X.insert z).value P k - X.value P k| ≤ 2 * (z ⬝ᵥ z) / P k := by
  refine (G1 _ _ X.hg (X.ha k) z _ hp).trans ?_
  have hz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hlog := Real.log_le_sub_one_of_pos
    (add_pos_of_pos_of_nonneg one_pos (div_nonneg hz hp.le))
  rw [mul_div_assoc]
  linarith only [hlog]

/-- A single-price bound independent of the number of intermediate states. -/
theorem at_price (h : GramRun P X Y D L) (k : ℕ) (hp : 0 < P k) :
    P k * D k ≤ P k * X.value P k + 2 * L.sum := by
  induction h with
  | stop X =>
    simpa using mul_nonneg hp.le (X.value_nonneg P k)
  | @insert d e X Y D L z tail ih =>
    have ht := (abs_le.mp (at_price_step X z k hp)).2
    rw [List.sum_cons]
    linarith only [ih, (le_div_iff₀ hp).mp ht]
  | @remove d e X Y D L z tail ih =>
    have ht := (abs_le.mp (at_price_step X z k hp)).1
    have hstep : X.value P k - (X.insert z).value P k ≤ 2 * (z ⬝ᵥ z) / P k := by
      linarith only [ht]
    rw [List.sum_cons]
    linarith only [ih, (le_div_iff₀ hp).mp hstep]
  | @delete d e X Y D L i tail ih =>
    simp only [Pi.add_apply]
    linarith only [ih, mul_le_mul_of_nonneg_left (X.diagonal_le_drop i P k) hp.le]

private lemma weight_insert (X : GramState d) (z : Fin d → ℝ) (s : ℕ)
    (hp : ∀ k < s, 0 < P k) (hr : ∀ k < s, 9 * P (k+1) ≤ 5 * P k) :
    |(X.insert z).weight P s - X.weight P s| ≤
      16 * Real.sqrt (z ⬝ᵥ z) * Real.sqrt (P 0) := by
  unfold GramState.weight
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (G1_geometric X.G X.hg z X.A P s (fun k _ => X.ha k) hp hr)
  apply Finset.sum_le_sum
  intro k hk
  rw [← mul_sub, abs_mul, abs_of_pos (hp k (Finset.mem_range.mp hk))]
  exact le_rfl

/-- The weighted diagonal sum plus the remaining potential is bounded by the
initial potential and the lengths of the changed rows. Each update counts once
over all geometric prices, even if the extra matrices differ across prices. -/
theorem geometric (h : GramRun P X Y D L) (s : ℕ)
    (hp : ∀ k < s, 0 < P k) (hr : ∀ k < s, 9 * P (k+1) ≤ 5 * P k) :
    (∑ k ∈ Finset.range s, P k * D k) + Y.weight P s ≤
      X.weight P s + 16 * Real.sqrt (P 0) * (L.map Real.sqrt).sum := by
  induction h with
  | stop X => simp
  | @insert d e X Y D L z tail ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith only [ih, (abs_le.mp (weight_insert X z s hp hr)).2]
  | @remove d e X Y D L z tail ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith only [ih, (abs_le.mp (weight_insert X z s hp hr)).1]
  | @delete d e X Y D L i tail ih =>
    have hd : (∑ k ∈ Finset.range s, P k * X.diagonal i P k) ≤
        X.weight P s - (X.erase i).weight P s := by
      unfold GramState.weight
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro k hk
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (X.diagonal_le_drop i P k)
        (hp k (Finset.mem_range.mp hk)).le
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    linarith only [ih, hd]

theorem geometric_bound (h : GramRun P X Y D L) (s : ℕ)
    (hp : ∀ k < s, 0 < P k) (hr : ∀ k < s, 9 * P (k+1) ≤ 5 * P k) :
    (∑ k ∈ Finset.range s, P k * D k) ≤
      X.weight P s + 16 * Real.sqrt (P 0) * (L.map Real.sqrt).sum :=
  (le_add_of_nonneg_right (Y.weight_nonneg hp)).trans (h.geometric s hp hr)

end GramRun
end Slicing
end
end

@[expose] public section

/-!
The extra features in the shared Gram determinants can contract between
preparations. A new feature contributes at most one scalar logarithm.
-/

noncomputable section
namespace Slicing.GramState

open Matrix
open scoped MatrixOrder

variable {d : ℕ}

private lemma gram_extra_psd (X : GramState d) (P : ℕ → ℝ) (k : ℕ) :
    (((P k)⁻¹ • X.G)^2 + X.A k).PosSemidef := by
  have hs : ((P k)⁻¹ • X.G)ᴴ = (P k)⁻¹ • X.G := by
    rw [conjTranspose_smul, star_trivial, X.hg.isHermitian.eq]
  have h := posSemidef_conjTranspose_mul_self ((P k)⁻¹ • X.G)
  rw [hs, ← sq] at h
  exact h.add (X.ha k)

private lemma log_one_add_nonneg {B : Matrix (Fin d) (Fin d) ℝ} (hb : B.PosSemidef) :
    0 ≤ Real.log (1 + B).det := by
  let Z : GramState d := ⟨0, fun _ => B, PosSemidef.zero, fun _ => hb⟩
  simpa [Z, value, logGramDet] using Z.value_nonneg (fun _ => 1) 0

/-- The determinant lemma reduces a general positive semidefinite addition
to an identity plus a positive semidefinite matrix. -/
private lemma log_add_psd {M B : Matrix (Fin d) (Fin d) ℝ}
    (hm : M.PosDef) (hb : B.PosSemidef) :
    Real.log M.det ≤ Real.log (M + B).det := by
  obtain ⟨C, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  rw [star_eq_conjTranspose] at hc
  have hs := hm.inv.posSemidef.mul_mul_conjTranspose_same C
  have ht := (PosDef.one.add_posSemidef hs).det_pos
  rw [hc, Matrix.det_add_mul Cᴴ C (isUnit_iff_ne_zero.mpr hm.det_pos.ne'),
    Real.log_mul hm.det_pos.ne' ht.ne']
  exact le_add_of_nonneg_right (log_one_add_nonneg hs)

/-- Contracting the extra positive form does not increase the potential. -/
theorem contract_value (X Y : GramState d) (P : ℕ → ℝ) (k : ℕ)
    (hg : Y.G = X.G) (ha : (X.A k - Y.A k).PosSemidef) :
    Y.value P k ≤ X.value P k := by
  have h := log_add_psd (PosDef.one.add_posSemidef (gram_extra_psd Y P k)) ha
  rw [hg, add_assoc, add_assoc, add_sub_cancel] at h
  unfold value logGramDet
  rw [hg, add_assoc, add_assoc]
  exact h

private lemma inv_quad_le {B : Matrix (Fin d) (Fin d) ℝ} (hb : B.PosSemidef)
    (z : Fin d → ℝ) :
    z ⬝ᵥ (1 + B)⁻¹ *ᵥ z ≤ z ⬝ᵥ z := by
  let M := 1 + B
  have hm : M.PosDef := PosDef.one.add_posSemidef hb
  let u := M⁻¹ *ᵥ z
  have hu : M *ᵥ u = z := by
    unfold u
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm.det_pos.ne'),
      one_mulVec]
  have hu' : u + B *ᵥ u = z := by
    simpa only [M, add_mulVec, one_mulVec] using hu
  have hq : 0 ≤ u ⬝ᵥ B *ᵥ u := by
    simpa only [star_trivial] using hb.dotProduct_mulVec_nonneg u
  have he := congrArg (fun w => u ⬝ᵥ w) hu'
  change u ⬝ᵥ (u + B *ᵥ u) = u ⬝ᵥ z at he
  rw [dotProduct_add] at he
  have hh : 0 ≤ (u-z) ⬝ᵥ (u-z) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm z u] at hh
  change z ⬝ᵥ u ≤ z ⬝ᵥ z
  rw [dotProduct_comm z u]
  linarith only [he, hq, hh]

private lemma log_outer_le {B : Matrix (Fin d) (Fin d) ℝ} (hb : B.PosSemidef)
    (z : Fin d → ℝ) :
    Real.log (1 + B + vecMulVec z z).det ≤ Real.log (1 + B).det + Real.log (1 + z ⬝ᵥ z) := by
  let M := 1 + B
  have hm : M.PosDef := PosDef.one.add_posSemidef hb
  have hdet : (M + vecMulVec z z).det = M.det * (1 + z ⬝ᵥ M⁻¹ *ᵥ z) := by
    erw [Matrix.vecMulVec_eq (Fin 1), Matrix.det_add_mul _ _
      (isUnit_iff_ne_zero.mpr hm.det_pos.ne'), det_fin_one, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.mul_assoc]
    rfl
  have hz : 0 ≤ z ⬝ᵥ M⁻¹ *ᵥ z := by
    simpa only [star_trivial] using hm.inv.posSemidef.dotProduct_mulVec_nonneg z
  have hp := add_pos_of_pos_of_nonneg one_pos hz
  change Real.log (M + vecMulVec z z).det ≤ Real.log M.det + _
  rw [hdet, Real.log_mul hm.det_pos.ne' hp.ne']
  exact add_le_add_right (Real.log_le_log hp (add_le_add_right (inv_quad_le hb z) _)) _

/-- Adding the feature z zᵀ has a bound independent of the scale and G. -/
theorem feature_value (X Y : GramState d) (P : ℕ → ℝ) (k : ℕ) (z : Fin d → ℝ)
    (hg : Y.G = X.G) (ha : Y.A k = X.A k + vecMulVec z z) :
    Y.value P k ≤ X.value P k + Real.log (1 + z ⬝ᵥ z) := by
  have h := log_outer_le (gram_extra_psd X P k) z
  unfold value logGramDet
  rw [hg, ha, ← add_assoc]
  simpa only [add_assoc] using h

end Slicing.GramState
end
end

@[expose] public section

/-!
The prices used in successive preparations need not coincide. A transition
identifies retained prices, drops arbitrary old prices, and keeps the exact
initial log determinant on every new price. The matrix at a retained price
may contract or acquire a new rank-one feature between preparations.
-/
noncomputable section
namespace Slicing
open Matrix Finset

structure Grid where
  P : ℕ → ℝ
  s : ℕ
  pos : ∀ k < s, 0 < P k
  ratio : ∀ k < s, 9 * P (k+1) ≤ 5 * P k

def Grid.mass (p : Grid) (f : ℕ → ℝ) := ∑ k ∈ range p.s, p.P k * f k

variable {d e : ℕ}

def Grid.potential (p : Grid) (X : GramState d) := X.weight p.P p.s

/-- Retained indices use the new indexing. Each refers to a distinct
index of the previous grid with identical price and extra matrix. -/
structure Overlap (p q : Grid) (X Y : GramState d) where
  identical : Y.G = X.G
  kept : Finset ℕ
  sub : kept ⊆ range q.s
  old : ℕ → ℕ
  inj : Set.InjOn old kept
  inside : kept.image old ⊆ range p.s
  same : ∀ k ∈ kept, q.P k = p.P (old k) ∧ Y.A k = X.A (old k)

def Overlap.fresh {p q : Grid} {X Y : GramState d} (t : Overlap p q X Y) :=
  ∑ k ∈ range q.s \ t.kept, q.P k * Y.value q.P k

theorem Overlap.le {p q : Grid} {X Y : GramState d} (t : Overlap p q X Y) :
    q.potential Y ≤ p.potential X + t.fresh := by
  unfold Grid.potential GramState.weight Overlap.fresh
  rw [← Finset.sum_sdiff t.sub, add_comm]
  apply add_le_add_left
  refine Finset.sum_le_sum_of_injOn t.old t.inj t.inside ?_ ?_
  · intro k hk
    obtain ⟨hp, ha⟩ := t.same k hk
    simp only [GramState.value, hp, ha, t.identical, le_refl]
  · intro i hi _
    exact mul_nonneg (p.pos i (mem_range.mp hi)).le (X.value_nonneg p.P i)

/-- The three scalar indices record the diagonal sum, the weighted lengths
of changed rows of G, and the contributions of new prices and features. -/
inductive Evolution : {d e : ℕ} → Grid → GramState d → Grid → GramState e →
    ℝ → ℝ → ℝ → Prop
  | stop {d : ℕ} (p : Grid) (X : GramState d) : Evolution p X p X 0 0 0
  | run {d f e : ℕ} {p q : Grid} {X : GramState d} {Y : GramState f} {Z : GramState e}
      {D : ℕ → ℝ} {L : List ℝ} {a b c : ℝ} (h : GramRun p.P X Y D L) (tail : Evolution p Y q Z a b c) :
      Evolution p X q Z (p.mass D + a) (Real.sqrt (p.P 0) * (L.map Real.sqrt).sum + b) c
  | regrid {d e : ℕ} {p r q : Grid} {X Y : GramState d} {Z : GramState e} {a b c : ℝ}
      (t : Overlap p r X Y) (tail : Evolution r Y q Z a b c) :
      Evolution p X q Z a b (t.fresh + c)
  | contract {d e : ℕ} {p q : Grid} {X Y : GramState d} {Z : GramState e} {a b c : ℝ}
      (hg : Y.G = X.G) (ha : ∀ k < p.s, (X.A k - Y.A k).PosSemidef)
      (tail : Evolution p Y q Z a b c) : Evolution p X q Z a b c
  | feature {d e : ℕ} {p q : Grid} {X Y : GramState d} {Z : GramState e} {a b c : ℝ}
      (z : ℕ → Fin d → ℝ) (hg : Y.G = X.G)
      (ha : ∀ k < p.s, Y.A k = X.A k + vecMulVec (z k) (z k))
      (tail : Evolution p Y q Z a b c) :
      Evolution p X q Z a b (p.mass (fun k => Real.log (1 + z k ⬝ᵥ z k)) + c)

theorem Evolution.sum {p q : Grid} {X : GramState d} {Y : GramState e}
    {a b c : ℝ} (h : Evolution p X q Y a b c) :
    a + q.potential Y ≤ p.potential X + 16 * b + c := by
  induction h with
  | stop => simp
  | @run d f e p q X Y Z D L a b c run _ ih =>
    have hstep : p.mass D + p.potential Y ≤ p.potential X +
        16 * Real.sqrt (p.P 0) * (L.map Real.sqrt).sum :=
      run.geometric p.s p.pos p.ratio
    linarith only [ih, hstep]
  | regrid t _ ih => linarith only [ih, t.le]
  | @contract d e p q X Y Z a b c hg ha _ ih =>
    have hstep : p.potential Y ≤ p.potential X := by
      unfold Grid.potential GramState.weight
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left
        (X.contract_value Y p.P k hg (ha k (mem_range.mp hk))) (p.pos k (mem_range.mp hk)).le
    linarith only [ih, hstep]
  | @feature d e p q X Y Z a b c z hg ha _ ih =>
    have hstep : p.potential Y ≤ p.potential X +
        p.mass (fun k => Real.log (1 + z k ⬝ᵥ z k)) := by
      unfold Grid.potential GramState.weight Grid.mass
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k hk
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (X.feature_value Y p.P k (z k) hg (ha k (mem_range.mp hk))) (p.pos k (mem_range.mp hk)).le
    linarith only [ih, hstep]

theorem Evolution.bound {p q : Grid} {X : GramState d} {Y : GramState e}
    {a b c : ℝ} (h : Evolution p X q Y a b c) :
    a ≤ p.potential X + 16 * b + c :=
  (le_add_of_nonneg_right (Y.weight_nonneg q.pos)).trans h.sum

end Slicing
end
end

@[expose] public section

/-! Initial Gram determinants summed over all prices, estimate (E6). -/

noncomputable section
namespace Slicing
open Matrix Finset

/- Above the eigenvalue x, the summand is bounded by x²/P. Below x it is
bounded by 4√x√P. The function below makes both bounds telescope, including
the one step at which the price crosses x. -/
private def scalarBudget (x P : ℝ) :=
  if x ≤ P then 20*x - 2*(x^2/P) else 16 * Real.sqrt x * Real.sqrt P

private lemma sqrt_price_le {x P : ℝ} (hx : 0 ≤ x) (h : P ≤ x) :
    Real.sqrt x * Real.sqrt P ≤ x :=
  (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt hx)

private lemma scalarBudget_bounds {x : ℝ} (hx : 0 < x) (P : ℝ) :
    0 ≤ scalarBudget x P ∧ scalarBudget x P ≤ 20*x := by
  unfold scalarBudget
  split
  next h =>
    have hp := hx.trans_le h
    have hu : x^2 / P ≤ x := (div_le_iff₀ hp).mpr (by
      rw [sq]; exact mul_le_mul_of_nonneg_left h hx.le)
    constructor <;> linarith only [hu, hx, div_nonneg (sq_nonneg x) hp.le]
  next h =>
    refine ⟨mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _), ?_⟩
    linarith only [sqrt_price_le hx.le (le_of_not_ge h), hx]

private lemma scalar_log_le_sqrt {y : ℝ} (hy : 0 ≤ y) :
    Real.log (1+y^2) ≤ 4 * Real.sqrt y := by
  have h1 : 1+y^2 ≤ (1 + Real.sqrt y)^4 := by
    calc
      1+y^2 ≤ (1+y)^2 := by linarith only [hy]
      _ ≤ ((1 + Real.sqrt y)^2)^2 := by
        apply pow_le_pow_left₀ (add_nonneg zero_le_one hy) _ 2
        linarith only [Real.sq_sqrt hy, Real.sqrt_nonneg y]
      _ = _ := by ring
  have h2 := Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (sq_nonneg y)) h1
  rw [Real.log_pow, Nat.cast_ofNat] at h2
  linarith only [h2, Real.log_le_sub_one_of_pos
    (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg y))]

private lemma scalarBudget_step {x P Q : ℝ} (hx : 0 < x) (hp : 0 < P)
    (hr : 9 * Q ≤ 5 * P) :
    P * Real.log (1+(x/P)^2) ≤ scalarBudget x P - scalarBudget x Q := by
  by_cases h : x ≤ P
  · have hu : P * Real.log (1+(x/P)^2) ≤ x^2/P := by
      calc
        _ ≤ P * (x/P)^2 := mul_le_mul_of_nonneg_left (by
          simpa using Real.log_le_sub_one_of_pos
            (add_pos_of_pos_of_nonneg one_pos (sq_nonneg (x/P)))) hp.le
        _ = (x/P*P) * (x/P) := by ring
        _ = x^2/P := by rw [div_mul_cancel₀ x hp.ne']; ring
    refine hu.trans ?_
    unfold scalarBudget
    rw [ite_eq_left h]
    split
    next hq =>
      have hd : 3 * (x^2/P) ≤ 2 * (x^2/Q) := by
        rw [← mul_div_assoc, ← mul_div_assoc]
        apply (div_le_div_iff₀ hp (hx.trans_le hq)).mpr
        linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg x),
          mul_nonneg (sq_nonneg x) hp.le]
      linarith only [hd]
    next hq =>
      have hv : x^2/P ≤ x := (div_le_iff₀ hp).mpr (by
        rw [sq]; exact mul_le_mul_of_nonneg_left h hx.le)
      linarith only [hv, sqrt_price_le hx.le (le_of_not_ge hq), hx]
  · have hq : ¬ x ≤ Q := by linarith only [h, hp, hr]
    have hs : Real.sqrt Q ≤ 3/4 * Real.sqrt P := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · linarith only [Real.sqrt_nonneg P]
      · linarith only [Real.sq_sqrt hp.le, hr, hp]
    unfold scalarBudget
    rw [ite_eq_right h, ite_eq_right hq]
    calc
      _ ≤ P * (4 * Real.sqrt (x/P)) :=
        mul_le_mul_of_nonneg_left (scalar_log_le_sqrt (div_nonneg hx.le hp.le)) hp.le
      _ = 4 * Real.sqrt x * (P / Real.sqrt P) := by rw [Real.sqrt_div hx.le]; ring
      _ ≤ _ := by
        rw [Real.div_sqrt]
        linarith only [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg x)]

theorem initial_scalar (x : ℝ) (hx : 0 ≤ x) (p : Grid) :
    (∑ k ∈ range p.s, p.P k * Real.log (1 + (x / p.P k)^2)) ≤ 20*x := by
  rcases hx.eq_or_lt with he | h
  · subst x
    simp
  calc
    _ ≤ ∑ k ∈ range p.s, (scalarBudget x (p.P k) - scalarBudget x (p.P (k+1))) := by
      apply sum_le_sum
      intro k hk
      exact scalarBudget_step h (p.pos k (mem_range.mp hk)) (p.ratio k (mem_range.mp hk))
    _ = scalarBudget x (p.P 0) - scalarBudget x (p.P p.s) :=
      sum_range_sub' (fun k => scalarBudget x (p.P k)) _
    _ ≤ _ := (sub_le_self _ (scalarBudget_bounds h _).1).trans (scalarBudget_bounds h _).2

variable {d : ℕ}

/-- Spectral expansion of the initial log determinant. -/
theorem logGramDet_zero (G : Matrix (Fin d) (Fin d) ℝ) (hg : G.IsHermitian) (P : ℝ) :
    logGramDet P G 0 = ∑ i, Real.log (1 + (hg.eigenvalues i / P)^2) := by
  let e := hg.eigenvalues
  let F := Unitary.conjStarAlgAut ℝ _ hg.eigenvectorUnitary
  have he : G = F (diagonal e) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hg.spectral_theorem
  have hd : 1 + (P⁻¹ • diagonal e)^2 =
      diagonal (fun i => 1 + (e i / P)^2) := by
    rw [← diagonal_smul, diagonal_pow, ← diagonal_one, diagonal_add]
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm P⁻¹]
  have hs : 1 + (P⁻¹ • G)^2 = F (diagonal (fun i => 1 + (e i / P)^2)) := by
    rw [← hd, map_add, map_one, map_pow, map_smul, ← he]
  have hu (B : Matrix (Fin d) (Fin d) ℝ) : (F B).det = B.det := by
    unfold F
    rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [logGramDet, add_zero, hs, hu, Matrix.det_diagonal, Real.log_prod]
  exact fun i _ => (add_pos_of_pos_of_nonneg one_pos (sq_nonneg (e i / P))).ne'

/-- (E6). The trace controls the initial determinant on the entire price grid. -/
theorem initial_bound_twenty (G : Matrix (Fin d) (Fin d) ℝ) (hg : G.PosSemidef) (p : Grid) :
    (∑ k ∈ Finset.range p.s, p.P k * logGramDet (p.P k) G 0) ≤ 20 * G.trace := by
  simp_rw [logGramDet_zero G hg.isHermitian, Finset.mul_sum]
  rw [sum_comm, hg.isHermitian.trace_eq_sum_eigenvalues, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have h := hg.eigenvalues_nonneg i
  rw [RCLike.ofReal_real_eq_id, id_eq]
  exact initial_scalar _ h p

theorem initial_bound (G : Matrix (Fin d) (Fin d) ℝ) (hg : G.PosSemidef) (p : Grid) :
    (∑ k ∈ Finset.range p.s, p.P k * logGramDet (p.P k) G 0) ≤ 32 * G.trace :=
  (initial_bound_twenty G hg p).trans (mul_le_mul_of_nonneg_right (by norm_num) hg.trace_nonneg)


private lemma outer_sum_psd {ι : Type*} (s : Finset ι) (z : ι → Fin d → ℝ) :
    (∑ i ∈ s, vecMulVec (z i) (z i)).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (z i)

/-- Inherited rows are counted by their squared lengths just once. -/
theorem initial_rows {ι : Type*} (s : Finset ι) (z : ι → Fin d → ℝ) (p : Grid) :
    (∑ k ∈ range p.s, p.P k * logGramDet (p.P k) (∑ i ∈ s, vecMulVec (z i) (z i)) 0) ≤
      20 * ∑ i ∈ s, z i ⬝ᵥ z i := by
  simpa only [Matrix.trace_sum, Matrix.trace_vecMulVec] using
    initial_bound_twenty _ (outer_sum_psd s z) p

/-- Extra features at a price have separate logarithmic contributions. -/
theorem logGramDet_features {ι : Type*} (s : Finset ι) (z : ι → Fin d → ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (hg : G.PosSemidef) (P : ℝ) :
    logGramDet P G (∑ i ∈ s, vecMulVec (z i) (z i)) ≤
      logGramDet P G 0 + ∑ i ∈ s, Real.log (1 + z i ⬝ᵥ z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let X : GramState d :=
      ⟨G, fun _ => ∑ j ∈ s, vecMulVec (z j) (z j), hg, fun _ => outer_sum_psd s z⟩
    let Y : GramState d :=
      ⟨G, fun _ => ∑ j ∈ insert i s, vecMulVec (z j) (z j), hg,
        fun _ => outer_sum_psd (insert i s) z⟩
    have h : Y.A 0 = X.A 0 + vecMulVec (z i) (z i) := by
      simp only [X, Y, sum_insert hi]
      rw [add_comm]
    have ht := X.feature_value Y (fun _ => P) 0 (z i) rfl h
    simp only [GramState.value, X, Y] at ht
    rw [sum_insert hi (f := fun j => Real.log (1 + z j ⬝ᵥ z j))]
    linarith only [ih, ht]

/-- Initial estimate for a grid with arbitrary finite feature lists. -/
theorem initial_features {ι : Type*} (p : Grid) (X : GramState d)
    (s : ℕ → Finset ι) (z : ℕ → ι → Fin d → ℝ)
    (ha : ∀ k < p.s, X.A k = ∑ i ∈ s k, vecMulVec (z k i) (z k i)) :
    p.potential X ≤ 20 * X.G.trace +
      p.mass (fun k => ∑ i ∈ s k, Real.log (1 + z k i ⬝ᵥ z k i)) := by
  refine le_trans ?_ (add_le_add_left (initial_bound_twenty X.G X.hg p) _)
  unfold Grid.potential GramState.weight GramState.value Grid.mass
  rw [← sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  rw [ha k (mem_range.mp hk), ← mul_add]
  exact mul_le_mul_of_nonneg_left (logGramDet_features (s k) (z k) _ X.hg _)
    (p.pos k (mem_range.mp hk)).le

/-- Evolution with inherited rows and any finite extra lists at the first grid. -/
theorem Evolution.from_rows {ι κ : Type*} {e : ℕ} {p q : Grid}
    {X : GramState d} {Y : GramState e} {a b c : ℝ} (h : Evolution p X q Y a b c)
    (S : Finset κ) (w : κ → Fin d → ℝ) (hg : X.G = ∑ i ∈ S, vecMulVec (w i) (w i))
    (s : ℕ → Finset ι) (z : ℕ → ι → Fin d → ℝ)
    (ha : ∀ k < p.s, X.A k = ∑ i ∈ s k, vecMulVec (z k i) (z k i)) :
    a + q.potential Y ≤
      20 * (∑ i ∈ S, w i ⬝ᵥ w i) +
      p.mass (fun k => ∑ i ∈ s k, Real.log (1 + z k i ⬝ᵥ z k i)) + 16 * b + c := by
  have hi := initial_features p X s z ha
  rw [hg, Matrix.trace_sum] at hi
  simp only [Matrix.trace_vecMulVec] at hi
  exact h.sum.trans (add_le_add_left (add_le_add_left hi _) _)

end Slicing
end
end

@[expose] public section

/-! # Determinant products and row prices in §7

The central and correction lists are sublists of the full tests. We
separate their determinant decreases from the other rows in each test. -/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop
open Matrix Finset
variable {m n t : ℕ} {B A : Mat n}

/-- Diminishing returns for an entire list of rows. -/
theorem diminishing (hb : B.PosSemidef) (ha : A.PosSemidef) (u : Rows m n) :
    J (B+A+gram u) - J (B+A) ≤ J (B+gram u) - J B := by
  rw [gram_sum]
  suffices h : ∀ s : Finset (Fin m),
      J (B+A + ∑ j ∈ s, vecMulVec (u j) (u j)) - J (B+A) ≤
      J (B + ∑ j ∈ s, vecMulVec (u j) (u j)) - J B from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let E := ∑ j ∈ s, vecMulVec (u j) (u j)
    have he : E.PosSemidef := gram_part_psd u s
    have h₁ := insert_one ((hb.add ha).add he) (u i)
    have h₂ := insert_one (hb.add he) (u i)
    have h₃ := anti (hb.add he) ha (u i)
    rw [add_right_comm B E A] at h₃
    have h₄ := Real.log_le_log
      (add_pos_of_pos_of_nonneg one_pos (energy_nn ((hb.add ha).add he) (u i)))
      (add_le_add_right h₃ 1)
    rw [sum_insert hi,add_comm (vecMulVec (u i) (u i)),← add_assoc,← add_assoc B]
    linarith only [ih,h₁,h₂,h₄]

theorem product (hb : B.PosSemidef) (u : Rows m n) :
    J (B+gram u) ≤ J B + J (gram u) := by
  have h := diminishing PosSemidef.zero hb u
  rw [zero_add,zero_add,zeroJ] at h
  linarith only [h]

theorem insert_energy (hb : B.PosSemidef) (u : Rows m n) :
    J (B+gram u) - J B ≤ ∑ j, energy B (u j) := by
  rw [gram_sum]
  suffices h : ∀ s : Finset (Fin m), J (B + ∑ j ∈ s, vecMulVec (u j) (u j)) - J B ≤
      ∑ j ∈ s, energy B (u j) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have he := gram_part_psd u s
    have hl := Real.log_le_sub_one_of_pos
      (add_pos_of_pos_of_nonneg one_pos (energy_nn (hb.add he) (u i)))
    rw [sum_insert hi,sum_insert hi,add_comm (vecMulVec (u i) (u i)),← add_assoc]
    linarith only [ih,hl,insert_one (hb.add he) (u i),anti hb he (u i)]

namespace Sweep
variable {x : Stage m n} {y : Stage m t} {r k f : ℝ}

/-- The numerator in (39). Here x.base is the central Gram matrix and
x.rows contains the other rows. Only the former is telescoped. -/
theorem split_full (h : Sweep x y r k f) :
    f ≤ J x.base - J y.base + J (gram x.rows) := by
  have hd := h.telescope.2.2.1
  rw [Stage.total,Stage.total] at hd
  linarith only [hd,product x.psd x.rows,mono y.psd (gram_psd y.rows)]

theorem split_K (h : Sweep x y r k f) :
    k ≤ J x.base - J y.base + J (gram x.rows) :=
  h.telescope.2.2.2.1.trans h.split_full

theorem already_inserted (h : Sweep x y r k f) (ρ : Fin m → ℝ)
    (hp : ∀ j, 0 < ρ j)
    (hf : ∀ j, (x.base - (ρ j)⁻¹ • vecMulVec (x.rows j) (x.rows j)).PosSemidef) :
    r ≤ ∑ j, ρ j ∧ k ≤ ∑ j, ρ j := by
  have he : x.trace ≤ ∑ j, ρ j :=
    sum_le_sum (s := univ) fun j _ => feature_cap x.psd (x.rows j) (hp j) (hf j)
  have hr := h.telescope.1.trans ((sub_le_self _ y.trace_nn).trans he)
  exact ⟨hr,h.telescope.2.2.2.2.trans hr⟩

end Sweep

/-- Changes allowed to the continuing features before the next
preparation. The dimensions can decrease when other tests delete a
coordinate in the meantime. -/
inductive Restricts : {n t : ℕ} → Mat n → Mat t → Prop
  | shrink {n : ℕ} {A B : Mat n} (hb : B.PosSemidef) (h : (A-B).PosSemidef) :
      Restricts A B
  | delete {n t : ℕ} {D : Mat (n+1)} {B : Mat t} (hd : D.PosSemidef)
      (i : Fin (n+1)) (h : Restricts (cut D i) B) : Restricts D B

theorem Restricts.le {D : Mat t} (h : Restricts B D) : J D ≤ J B := by
  induction h with
  | shrink hb h => exact contract hb h
  | delete hd i _ ih =>
    linarith only [ih,full_drop hd i,(diag_bounds hd i).2]

/-- Rows may be removed or scaled down independently. Coefficients are
squared row multipliers. -/
def weightedGram (u : Rows m n) (a : Fin m → ℝ) : Mat n :=
  ∑ j, a j • vecMulVec (u j) (u j)

theorem weightedGram_psd (u : Rows m n) {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) :
    (weightedGram u a).PosSemidef := by
  suffices h : ∀ s : Finset (Fin m), (∑ j ∈ s, a j • vecMulVec (u j) (u j)).PosSemidef from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact PosSemidef.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact ((psd_self _).smul (ha i)).add ih

theorem Restricts.weighted (u : Rows m n) {a b : Fin m → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hab : ∀ j, b j ≤ a j) :
    Restricts (weightedGram u a) (weightedGram u b) := by
  apply Restricts.shrink (weightedGram_psd u hb)
  rw [weightedGram,weightedGram,← sum_sub_distrib]
  simp only [← sub_smul]
  exact weightedGram_psd u (a := fun j => a j - b j) fun j => sub_nonneg.mpr (hab j)

end Slicing.Manuscript.MatrixDrop
end
end

@[expose] public section

/-! # §7. The determinant of the frozen feature over all scales in (40) -/
noncomputable section
namespace Slicing.Paper.Correction
open Finset Matrix Slicing.Manuscript.MatrixDrop
variable {N n m k : ℕ} {o : OrderData N n k} {D : ℝ}

theorem gram_on_face (M : Rows k n) (e : Fin m ↪ Fin n) :
    J (gram (M * inclusion e)) = columnLogDet M (univ.map e) := by
  rw [columnLogDet_row M (univ.map e),sum_map,Slicing.Manuscript.MatrixDrop.J,Slicing.Manuscript.MatrixDrop.gram,Matrix.det_one_add_mul_comm]
  have he : (M * inclusion e) * (M * inclusion e)ᵀ =
      ∑ i, vecMulVec (fun r => M r (e i)) (fun r => M r (e i)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [transpose_apply,Matrix.sum_apply,vecMulVec_apply,
      Frozen.mul_embedding]
  rw [he]

theorem gram_on_face_le (M : Rows k n) (e : Fin m ↪ Fin n) :
    J (gram (M * inclusion e)) ≤ J (gram M) := by
  rw [gram_on_face]
  exact (columnLogDet_mono M (subset_univ _)).trans_eq (columnLogDet_univ M)

theorem frozen_le (G : Mat n) (hg : G.PosSemidef) (e : Fin m ↪ Fin n) (h : ℝ) :
    J (h^2 • gram (G * inclusion e)) ≤ logGramDet (1/h) G 0 := by
  have he : ∀ {l : ℕ} (A : Rows n l), gram (h • A) = h^2 • gram A := by
    intro l A
    rw [Slicing.Manuscript.MatrixDrop.gram,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,sq]
    rfl
  rw [← he,← Matrix.smul_mul]
  refine (gram_on_face_le (h • G) e).trans_eq ?_
  rw [Slicing.Manuscript.MatrixDrop.J,Slicing.Manuscript.MatrixDrop.gram,transpose_smul,real_symm hg,
    logGramDet,one_div,inv_inv,sq,add_zero]

/-- A dyadic chain can end at any index. The terminal reciprocal
outside the range is zero, so there is no junction hypothesis. -/
theorem grid_bound (G : Mat n) (hg : G.PosSemidef) (e : Fin m ↪ Fin n)
    (h : ℕ → ℝ) (r : ℕ) (hp : ∀ j < r, 0 < h j)
    (hd : ∀ j, j+1 < r → 2*h j ≤ h (j+1)) :
    (∑ j ∈ range r, J (h j ^ 2 • gram (G * inclusion e))/h j) ≤ 20*G.trace := by
  let p : Grid := {
    P := fun j => if j < r then 1/h j else 0
    s := r
    pos := fun j hj => by rw [ite_eq_left hj]; exact one_div_pos.mpr (hp j hj)
    ratio := by
      intro j hj
      rw [ite_eq_left hj]
      split
      next hh =>
        have hq := hp j hj
        have hs := hp (j+1) hh
        field_simp
        linarith only [hd j hh,hq]
      next => have := hp j hj; rw [mul_zero]; positivity }
  refine le_trans (sum_le_sum ?_) (initial_bound_twenty G hg p)
  intro i hi
  have hh := mem_range.mp hi
  change _ ≤ (if i < r then 1/h i else 0)*logGramDet (if i < r then 1/h i else 0) G 0
  rw [ite_eq_left hh,mul_comm (1/h i),← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (frozen_le _ hg _ _) (hp _ hh).le

namespace Dyadic

theorem price_twice (d : Dyadic o) (D : ℝ) (j : ℕ) (hj : j ≠ d.r) :
    2*d.height D (j+1) = d.height D (j+2) := by
  rw [height,height,d.twice j hj]
  ring

theorem frozen_bound {b : ℕ} (d : Dyadic o) (hD : 1 < D) (G : Mat b) (hg : G.PosSemidef)
    (e : Fin m ↪ Fin b) :
    (∑ j ∈ range (d.last+1), J (d.height D j ^ 2 • gram (G * inclusion e))/d.height D j)
      ≤ 60*G.trace := by
  have h₀ := grid_bound G hg e (d.height D) 1 (fun j _ => d.height_pos D hD j)
    (fun _ hj => by omega)
  have h₁ := grid_bound G hg e (fun j => d.height D (1+j)) (d.r+1)
    (fun _ _ => d.height_pos D hD _) (fun j hj => by
      rw [add_comm 1 j,add_comm 1 (j+1)]
      exact (d.price_twice D j (by omega)).le)
  have h₂ := grid_bound G hg e (fun j => d.height D (1+(d.r+1)+j)) o.scales.card
    (fun _ _ => d.height_pos D hD _) (fun j _ => by
      rw [show 1+(d.r+1)+j = (d.r+1+j)+1 by omega,
        show 1+(d.r+1)+(j+1) = (d.r+1+j)+2 by omega]
      exact (d.price_twice D _ (by omega)).le)
  rw [show d.last+1 = 1+(d.r+1)+o.scales.card by unfold last; omega,
    sum_range_add,sum_range_add]
  exact (add_le_add (add_le_add h₀ h₁) h₂).trans_eq (by ring)

end Dyadic

end Slicing.Paper.Correction
end
end

@[expose] public section

/-! # §7. Splitting off a sublist before summing determinant decreases -/
noncomputable section
namespace Slicing.Paper.Correction
open Finset Slicing.Manuscript.MatrixDrop
open Matrix hiding gram J
variable {N n m k t b : ℕ} {o : OrderData N n k} {D : ℝ}

theorem root_gram {A : Mat n} (ha : A.PosSemidef) : gram (root A) = A := by
  rw [gram,root_transpose,root_sq ha]

theorem principal_le {A : Mat n} (ha : A.PosSemidef) (e : Fin t ↪ Fin n) :
    J (A.submatrix e e) ≤ J A := by
  have hm : root A * inclusion e = (root A).submatrix id e := by
    ext i j
    exact Frozen.mul_embedding _ _ _ _
  rw [← root_gram ha]
  have h := gram_on_face_le (root A) e
  rw [hm] at h
  exact h

theorem det_add {A B : Mat n} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    J (A+B) ≤ J A + J B := by
  simpa only [root_gram hb] using product ha (root B)

theorem det_split {A B C : Mat n} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (e : Fin t ↪ Fin n) :
    J (A+B+C) - J ((A+B+C).submatrix e e) ≤ J A - J (A.submatrix e e) + J B + J C := by
  have he : J (A.submatrix e e) ≤ J ((A+B+C).submatrix e e) := by
    rw [add_assoc]
    exact mono (ha.submatrix e) ((hb.add hc).submatrix e)
  linarith only [he,det_add ha hb,det_add (ha.add hb) hc]

theorem face_rows {α : Type*} [Fintype α] [DecidableEq α] (M : α → Fin n → ℝ)
    (e : Fin t ↪ Fin n) :
    columnLogDet M (univ.map e) =
      J (∑ j, vecMulVec (M j ∘ e) (M j ∘ e)) := by
  let A : Matrix α (Fin t) ℝ := Matrix.of (fun j => M j ∘ e)
  have he : Aᵀ*A = ∑ j, vecMulVec (M j ∘ e) (M j ∘ e) := by
    ext i j
    simp [A,mul_apply,Matrix.sum_apply,vecMulVec_apply]
  have hf : A*Aᵀ = ∑ i, vecMulVec (fun j => M j (e i)) (fun j => M j (e i)) := by
    ext i j
    simp [A,mul_apply,Matrix.sum_apply,vecMulVec_apply]
  rw [columnLogDet_row M _,sum_map,← hf,Matrix.det_one_add_mul_comm,he]
  rfl

theorem face_delta {α : Type*} [Fintype α] [DecidableEq α] (M : α → Fin n → ℝ)
    (e : Fin m ↪ Fin n) (v : Fin t ↪ Fin m) :
    let A := ∑ j, vecMulVec (M j ∘ e) (M j ∘ e)
    J A - J (A.submatrix v v) ≤ deltaJ M (univ.map (v.trans e)) := by
  intro A
  have h := columnLogDet_mono M (subset_univ (univ.map e))
  rw [face_rows] at h
  rw [deltaJ,face_rows]
  refine sub_le_sub h (le_of_eq ?_)
  congr 1
  ext i j
  simp only [A,submatrix_apply,Matrix.sum_apply]
  rfl

theorem mask_sum (A : Fin k → Fin n → ℝ) (S : Finset (Fin k)) :
    gram (mask A S) = ∑ j ∈ S, vecMulVec (A j) (A j) := by
  rw [gram_sum]
  ext i j
  simp [mask,Matrix.sum_apply,vecMulVec_apply,ite_mul,mul_ite]

theorem mask_at (A : Fin k → Fin n → ℝ) (S : Finset (Fin k)) {ρ : ℝ} (hp : 0 < ρ) :
    ρ⁻¹ • gram (mask A S) = gram (mask (fun j => atPrice (A j) ρ) S) := by
  rw [mask_sum,mask_sum,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  ext a b
  simp only [Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,atPrice]
  rw [div_mul_div_comm,Real.mul_self_sqrt hp.le,div_eq_inv_mul]

theorem mask_price_sum (A : Fin k → Fin n → ℝ) (S : Finset (Fin k)) {ρ : ℝ} (hp : 0 < ρ)
    (e : Fin t ↪ Fin n) :
    ρ⁻¹ • gram (mask (fun j => A j ∘ e) S) =
      ∑ j : S, vecMulVec (atPrice (A j) ρ ∘ e) (atPrice (A j) ρ ∘ e) := by
  rw [mask_at _ _ hp,mask_sum]
  exact (S.sum_attach (fun j => vecMulVec (atPrice (A j) ρ ∘ e) (atPrice (A j) ρ ∘ e))).symm

theorem mask_upper (A : Fin k → Fin n → ℝ) (S : Finset (Fin k)) :
    J (gram (mask A S)) ≤ ∑ j ∈ S, Real.log (1+normSq (A j)) := by
  have hh := insert_rows PosSemidef.zero (mask A S)
  rw [zero_add,zeroJ,sub_zero] at hh
  refine hh.trans_eq ?_
  conv_rhs => rw [← show univ.filter (fun j => j ∈ S) = S by simp,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S <;> simp [mask,normSq,dotProduct,hj]

theorem norm_price (x : Fin n → ℝ) {ρ : ℝ} (hp : 0 < ρ) :
    normSq (atPrice x ρ) = normSq x / ρ := by
  rw [normSq,normSq,dotProduct,dotProduct,Finset.sum_div]
  exact sum_congr rfl fun i _ => by rw [atPrice,div_mul_div_comm,Real.mul_self_sqrt hp.le]

theorem norm_restrict (x : Fin n → ℝ) (e : Fin t ↪ Fin n) :
    normSq (x ∘ e) ≤ normSq x := by
  have hh := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map e)) (f:=fun i => x i*x i)
    (fun _ _ _ => mul_self_nonneg _)
  rw [sum_map] at hh
  exact hh

theorem mask_price_upper (A : Fin k → Fin n → ℝ) (S : Finset (Fin k)) {ρ : ℝ}
    (hp : 0 < ρ) (e : Fin t ↪ Fin n) :
    J (ρ⁻¹ • gram (mask (fun j => A j ∘ e) S)) ≤
      ∑ j ∈ S, Real.log (1+normSq (A j)/ρ) := by
  rw [mask_at _ _ hp]
  refine (mask_upper _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_price _ hp]
  exact Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (div_nonneg (normSq_nn _) hp.le))
    (add_le_add_right (div_le_div_of_nonneg_right (norm_restrict _ _) hp.le) _)

theorem mask_price_split (A : Fin k → Fin n → ℝ) {S I : Finset (Fin k)}
    (hs : I ⊆ S) {ρ : ℝ} (hp : 0 < ρ) (e : Fin m ↪ Fin n) (v : Fin t ↪ Fin m)
    {B : Mat m} (hb : B.PosSemidef) :
    let H := ρ⁻¹ • gram (mask (fun j => A j ∘ e) S) + B
    J H - J (H.submatrix v v) ≤
      deltaJ (fun j : I => atPrice (A j) ρ) (univ.map (v.trans e)) +
      (∑ j ∈ S \ I, Real.log (1 + normSq (A j)/ρ)) + J B := by
  intro H
  let X (R : Finset (Fin k)) := ρ⁻¹ • gram (mask (fun j => A j ∘ e) R)
  have hx (R) : (X R).PosSemidef := (gram_psd _).smul (inv_nonneg.mpr hp.le)
  have he : H = X I + X (S \ I) + B := by
    unfold H X
    rw [← smul_add,← mask_gram _ hs,add_sub_cancel]
  rw [he]
  refine (det_split (hx I) (hx _) hb v).trans
    (add_le_add (add_le_add ?_ (mask_price_upper _ _ hp e)) le_rfl)
  unfold X
  rw [mask_price_sum A I hp e]
  exact face_delta (fun j : I => atPrice (A j) ρ) e v

end Slicing.Paper.Correction
end
end

@[expose] public section

/-! # §7. The first determinant in (40) is indexed by the original f -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Slicing.Manuscript.MatrixDrop OrderData
open Matrix hiding gram J
variable {N n k t : ℕ} {o : OrderData N n k} {D : ℝ}
  (d : Dyadic o) (hD : 1 < D) (F₁ : Finset (Fin n))

def saved (K : Finset (Fin n)) (i : ℕ) :=
  if i < d.r+2 then 0 else deltaJ (o.firstMatrix (i-(d.r+2))) K

def extra (i : ℕ) :=
  d.cumulative i \ (if i < d.r+2 then ∅ else o.firstRows (i-(d.r+2)))

def logRow (o : OrderData N n k) (j : Fin k) :=
  Real.log (1+normSq (o.c j)/o.firstPrice)

def rowMass (D : ℝ) :=
  ∑ i ∈ range (d.last+1), (∑ j ∈ d.extra i, logRow o j)/d.height D i

theorem first_subset (i : ℕ) (hi : d.r+2 ≤ i) :
    o.firstRows (i-(d.r+2)) ⊆ d.cumulative i := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hi
  subst i
  rw [show d.r+2+s = d.r+1+s+1 by omega,cumulative,
    ite_eq_right (show ¬d.r+1+s ≤ d.r by omega),
    Nat.add_sub_cancel_left,show d.r+1+s+1-(d.r+2) = s by omega]
  intro j hj
  obtain ⟨hb,hf⟩ := o.mem_firstRows.mp hj
  by_cases hh : j ∈ o.heavy
  · exact mem_union_left _ hh
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,hh⟩,
    lt_min ((div_lt_one (by norm_num : (0:ℝ) < 2)).mpr
      ((F_le_one _).trans_lt (by norm_num))) (hf.trans_le (le_max_left _ _))⟩)

theorem saved_sum (K : Finset (Fin n)) (D : ℝ) :
    (∑ i ∈ range (d.last+1), d.saved K i/d.height D i) = o.Pstar K/eta N D^2 := by
  rw [show d.last+1 = (d.r+2)+o.scales.card by unfold last; omega,sum_range_add,
    sum_eq_zero (s:=range (d.r+2)) (fun i hi => by rw [saved,ite_eq_left (mem_range.mp hi),zero_div]),
    zero_add,Pstar,Finset.sum_div,show range o.scales.card = o.scales by simp [scales]]
  refine sum_congr rfl fun i _ => ?_
  rw [saved,ite_eq_right (by omega : ¬ d.r+2+i < d.r+2),Nat.add_sub_cancel_left,
    show d.r+2+i = d.r+1+i+1 by omega,height,multiplier,
    ite_eq_right (show ¬d.r+1+i ≤ d.r by omega),Nat.add_sub_cancel_left]
  ring_nf; simp only [inv_inv]; ring

theorem base_split (e : Fin t ↪ Fin F₁.card) (i : ℕ) :
    let f := d.beforeFace hD F₁
    let K := univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding)
    J (f.base i) - J ((f.face e).base i) ≤
      d.saved K i + (∑ j ∈ d.extra i, logRow o j) +
      J (d.height D i ^ 2 • gram (gram f.D₀ * inclusion f.incl)) := by
  intro f K
  let v := (F₁.orderEmbOfFin rfl).toEmbedding
  have ha : f.A i = mask (fun j => o.c j ∘ v) (d.cumulative i) := by
    ext j l
    change mask (d.paddedChain hD univ).A (d.cumulative i) j (v l) = _
    simp [d.padded_A,mask,OrderData.restrict]
  let B := d.height D i ^ 2 • gram (gram f.D₀ * inclusion f.incl)
  have hb : B.PosSemidef := (gram_psd _).smul (sq_nonneg _)
  have he : f.base i = o.firstPrice⁻¹ • gram (mask (fun j => o.c j ∘ v) (d.cumulative i)) + B := by
    rw [Frozen.base,ha]
    rfl
  by_cases hi : i < d.r+2
  · refine (sub_le_self _ (J_nn ((f.face e).base_psd i))).trans ?_
    rw [he,saved,extra,ite_eq_left hi,ite_eq_left hi,sdiff_empty,zero_add]
    exact (det_add ((gram_psd _).smul (inv_nonneg.mpr o.firstPrice_pos.le)) hb).trans
      (add_le_add (mask_price_upper o.c _ o.firstPrice_pos v) le_rfl)
  rw [Frozen.face_base,he,saved,extra,ite_eq_right hi,ite_eq_right hi]
  exact mask_price_split o.c (d.first_subset i (not_lt.mp hi)) o.firstPrice_pos v e hb

theorem diagonal_split (e : Fin t ↪ Fin F₁.card) :
    let f := d.beforeFace hD F₁
    let K := univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding)
    f.diagonal - (f.face e).diagonal ≤
      o.Pstar K / eta N D^2 + d.rowMass D + 60*(gram f.D₀).trace := by
  intro f K
  have h := d.frozen_bound hD _ (gram_psd f.D₀) f.incl
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [← d.saved_sum K D,rowMass,Frozen.diagonal,Frozen.diagonal,
    ← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h₀ : J ((f.face e).prev i) ≤ J (f.prev i) := by
    rw [Frozen.face_prev]
    exact principal_le (f.prev_psd i) e
  rw [show (f.face e).h = d.height D from rfl,show f.h = d.height D from rfl,
    ← sub_div,← add_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ (d.height_pos D hD i).le
  rw [sub_sub_sub_comm]
  exact (sub_le_self _ (sub_nonneg.mpr h₀)).trans (d.base_split hD F₁ e i)

end Slicing.Paper.Correction.Dyadic
end
end
