module

public import Slicing.PaperGaussianDisplaceNumeric

@[expose] public section

/-! # §8, page 19. The crude sum of recent weights from (10) and (22).

The only count not supplied by (1) is the level one count at birth.
The estimate here is deliberately uniform in the age and the schedule.
-/
noncomputable section
namespace Slicing.Paper
open Finset RealMove
open scoped Classical
variable {N n k : ℕ} {ι : Type*}

namespace Groups
variable (q : Groups N k ι)

/-- The level-one count at a phase-two birth, retained until the age cutoff. -/
def UnitBirths : Prop :=
  ∀ i ∈ q.I, ¬(q.G i).old N → q.phaseOne i = false → q.h i = 1 →
    q.size i ≤ L N^2*(q.G i).birth.B

def recentLabels := q.I.filter fun i => ¬(q.G i).old N

theorem recentLabels_count : 2*(q.recentLabels.card:ℝ) ≤ L N^2 := by
  let t := fun i => ((q.G i).age,q.h i)
  have hcard : q.recentLabels.card ≤ ((range (oldAge N)) ×ˢ q.levelsUsed).card := by
    apply card_le_card_of_injOn t
    · intro i hi
      obtain ⟨hi,ha⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨mem_range.mpr (lt_of_not_ge ha),q.level_mem i hi⟩
    · intro i hi j hj he
      have hi' := (mem_filter.mp hi).1
      have hj' := (mem_filter.mp hj).1
      have hi'' := q.born i hi'
      have hj'' := q.born j hj'
      have ha : (q.G i).age = (q.G j).age := congrArg Prod.fst he
      exact q.unique i hi' j hj' (by omega) (congrArg Prod.snd he)
  rw [card_product,card_range] at hcard
  have ha : (oldAge N:ℝ) ≤ 101*T N := by
    rw [oldAge]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 100*T N by linarith only [q.ht]),q.ht]
  have ht : q.levelScale ≤ T N := by
    unfold levelScale
    split
    · exact (Real.log_le_sub_one_of_pos q.tp).trans (sub_le_self _ zero_le_one)
    · exact le_rfl
  have hb := q.level_count.trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  have ht' : 4848 ≤ T N^4 := by
    exact le_trans (by norm_num : (4848:ℝ) ≤ 100^4)
      (pow_le_pow_left₀ (by norm_num) q.ht _)
  have ht0 := q.tp
  calc
    _ ≤ 2*((oldAge N:ℝ)*q.levelsUsed.card) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)
    _ ≤ 2*(101*T N*(24*T N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ha hb (by positivity) (by positivity)) (by norm_num)
    _ = 4848*T N^2 := by ring
    _ ≤ T N^4*T N^2 := mul_le_mul_of_nonneg_right ht' (by positivity)
    _ = (T N^3)^2 := by ring
    _ ≤ L N^2 := pow_le_pow_left₀ (by positivity) q.hcube _

theorem recent_weight_sum (hl : q.lateStart ≤ q.now)
    (hc : ∀ i ∈ q.recentLabels, q.size i ≤ L N^2*(q.G i).birth.B/q.h i) :
    (∑ i ∈ q.recentLabels, q.size i*(q.w i/q.p)) ≤ L N^4*q.B := by
  have hp := q.pp
  have hb := q.bn
  calc
    _ ≤ ∑ _i ∈ q.recentLabels, 2*L N^2*q.B := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi',hy⟩ := mem_filter.mp hi
      have hh := zero_lt_one.trans_le (q.level_bounds i hi').1
      have ht : (q.G i).birth.phaseOne = false := by
        by_contra! h
        exact hy (q.first_old i hi' (by simpa [phaseOne] using h) hl).1
      have hw : q.w i = 2*(q.G i).birth.p*q.h i := by
        rw [w,Group.recent_weight _ _ _ hy,Birth.weight,Birth.factor,ite_eq_right (by simp [ht])]
        rfl
      refine le_trans (mul_le_mul_of_nonneg_right (hc i hi) (div_nonneg
        (q.weight_pos i hi').le hp.le)) ?_
      rw [hw,show L N^2*(q.G i).birth.B/q.h i * (2*(q.G i).birth.p*q.h i/q.p) =
        2*L N^2*((q.G i).birth.p*(q.G i).birth.B)/q.p by field_simp,div_le_iff₀ hp]
      exact (mul_le_mul_of_nonneg_left (q.product_birth i hi') (by positivity :
        0 ≤ 2*L N^2)).trans_eq (by ring)
    _ = (2*(q.recentLabels.card:ℝ))*(L N^2*q.B) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ L N^2*(L N^2*q.B) :=
      mul_le_mul_of_nonneg_right q.recentLabels_count (by positivity)
    _ = _ := by ring

end Groups

namespace Proposal
variable {q : Groups N k ι} {x : RowData n k} (r : Proposal q x)

theorem proposed_birth_counts (hph : r.phaseOne = false) (hl : q.lateStart ≤ q.now+1)
    (hb : q.UnitBirths) (hC : 2*r.C ≤ L N^2) (hu : ((r.newRows 1).card:ℝ) ≤ L N^2*q.B) :
    let Q := r.proposed hph
    ∀ i ∈ Q.recentLabels, Q.size i ≤ L N^2*(Q.G i).birth.B/Q.h i := by
  intro Q i hi
  obtain ⟨hi',hy⟩ := mem_filter.mp hi
  have hp : Q.phaseOne i = false := by
    by_contra! h
    exact hy (Q.first_old i hi' (by simpa using h) hl).1
  rcases i with i|h
  · have hi₀ := (r.left_label.mp hi').1
    have hage : ¬(q.G i).old N := by
      intro hx
      apply hy
      exact Nat.le.step hx
    have hcard : Q.size (.inl i) ≤ q.size i := Nat.cast_le.mpr
      (card_le_card (inter_subset_left (s₁:=(q.G i).rows) (s₂:=r.keep)))
    refine hcard.trans ?_
    change q.size i ≤ L N^2*(q.G i).birth.B/q.h i
    rcases (q.level_bounds i hi₀).1.eq_or_lt with hh|hh
    · rw [← hh,div_one]
      exact hb i hi₀ hage hp hh.symm
    have hnn : 0 ≤ (q.G i).birth.B := by
      rw [q.budgets i hi₀]
      exact q.budget_nn _ (by have := q.born i hi₀; omega)
    exact ((r.rows.eq1 i hi₀).count hh).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hC,r.rows.constants.2] : r.C ≤ L N^2) hnn)
      (zero_le_one.trans hh.le))
  · change ((r.newRows h).card:ℝ) ≤ L N^2*q.B/h
    by_cases he : h = 1
    · simpa only [he,div_one] using hu
    have hmem := (r.right_label.mp hi').1
    exact (r.higher hmem he).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC q.bn) (zero_le_one.trans (dyadic_bounds q.star_ge hmem).1))

end Proposal

namespace MaxInput
variable {s : MaxInput N n k ι} {w : Move s.data} (r : Proposal s.q s.rows)

theorem unit_birth (hph : r.phaseOne = false) (hd : r.Dstar = w.Dstar)
    (hc : r.Counts) (he : w.Eq22) (ha : 1/L N ≤ s.d.a)
    (hK : 1056*r.bandK*s.q.M*T N ≤ L N) :
    ((r.newRows 1).card:ℝ) ≤ L N^2*s.q.B := by
  have hl : 0 < L N := zero_lt_one.trans_le s.q.hl
  have hp := s.q.pp
  have hb := s.q.bn
  have ht := s.q.tp
  have hm := zero_lt_one.trans_le s.q.hm
  have hk := r.bandK_pos
  have ha' : 0 < s.d.a := (one_div_pos.mpr hl).trans_le ha
  have hE : w.E ≤ 2*s.q.B*L N := by
    change w.E ≤ 2*s.data.B*L N
    refine he.1.trans ?_
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by change 0 ≤ 2*s.q.B; positivity)
    exact (one_div_le_one_div_of_le (one_div_pos.mpr hl) ha).trans_eq (by field_simp)
  have hE' : r.E = w.E := by
    rw [Proposal.E,hd,Move.E]
    change _ = s.d.p * _
    rw [s.hp]
  have hV : s.q.B+r.E ≤ 4*L N*s.q.B := by
    rw [hE']
    linarith only [hE,le_mul_of_one_le_left hb s.q.hl,hb]
  have hc' := r.eq10_two hc hph hV
  rw [r.charged_two hph] at hc'
  have hnn : 0 ≤ ∑ h ∈ (dyadicLevels s.q.mStar).erase 1,
      2*s.q.p*h*((r.newRows h).card:ℝ) := by
    apply sum_nonneg
    intro h hh
    have h₀ := zero_lt_one.trans_le (dyadic_bounds s.q.star_ge (mem_erase.mp hh).2).1
    positivity
  refine le_of_mul_le_mul_left (le_trans ((le_add_of_nonneg_right hnn).trans hc') ?_)
    (by positivity : 0 < 2*s.q.p)
  calc
    _ = 1056*r.bandK*s.q.M*T N*(2*s.q.p*L N*s.q.B) := by ring
    _ ≤ L N*(2*s.q.p*L N*s.q.B) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by ring

end MaxInput
end Slicing.Paper
end
end

@[expose] public section

/-! # §8, page 19. Bounding Q and H on all proposed recent rows. -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {N n k : ℕ} {ι : Type*}

namespace OrderData
variable (o : OrderData N n k)

theorem heavy_q_floor (ha : 1/L N ≤ o.a) {j : Fin k} (hj : j ∈ o.heavy) :
    1/L N ≤ o.q j := by
  obtain ⟨hb,hj⟩ := mem_filter.mp hj
  rcases hj with hf|hd
  · exact (ha.trans (le_mul_of_one_le_right o.ap.le hf)).trans (o.af_le_q _)
  have hl := o.lp
  have ht : 1 ≤ o.bStar := by unfold bStar; split; exact le_rfl; exact o.tg
  have h : 1/L N ≤ o.d j := (ha.trans (le_mul_of_one_le_left o.ap.le ht)).trans hd
  refine le_trans ?_ (o.ω_le_q hb)
  apply le_min h
  refine le_min (Real.le_sqrt_of_sq_le ?_) ((div_le_iff₀ hl).mpr (by simpa using o.hl))
  rw [sq,show 1/L N*(1/L N) = (1/L N)/L N by field_simp]
  exact div_le_div_of_nonneg_right h hl.le

theorem H_upper (ha : 1/L N ≤ o.a) (hu : o.a ≤ 1) : o.H ≤ L N^2*o.Q := by
  have hl := o.lp
  have hs : o.heavy ⊆ o.recent := fun _ hj => (mem_filter.mp (mem_filter.mp hj).1).1
  rw [H,Q,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun j => L N^2*o.q j) (fun j hj _ => mul_nonneg (sq_nonneg _) (o.q_pos hj).le))
  apply sum_le_sum
  intro j hj
  have h := (div_le_iff₀ hl).mp (o.heavy_q_floor ha hj)
  have hb : L N ≤ L N^2*o.q j := by
    simpa only [mul_one] using ((mul_le_mul_of_nonneg_left h hl.le).trans_eq
      (show L N*(o.q j*L N) = L N^2*o.q j by ring))
  refine (max_le o.hl ?_).trans hb
  rw [div_le_iff₀ (o.q_pos (hs hj)),mul_comm]
  exact hu.trans h

theorem Q_upper {C B : ℝ} (h : o.Prepared C) (hC : C ≤ L N) (ha : o.a ≤ 1)
    (hf : (∑ j ∈ o.recent, o.f j) ≤ L N^4*B) : o.Q ≤ L N^5*B := by
  have hl := o.lp
  calc
    o.Q ≤ L N*∑ j ∈ o.recent, o.f j := by
      rw [Q,mul_sum]
      apply sum_le_sum
      intro j hj
      have hp := o.f_pos hj
      have hd := (h.row j hj).trans (mul_le_mul_of_nonneg_right hC hp.le)
      apply max_le (mul_le_mul_of_nonneg_right (ha.trans o.hl) hp.le)
      apply max_le
      · split
        · exact (min_le_left _ _).trans hd
        · positivity
      · split
        · exact hd
        · positivity
    _ ≤ L N*(L N^4*B) := mul_le_mul_of_nonneg_left hf hl.le
    _ = _ := by ring

end OrderData

namespace Proposal
variable {q : Groups N k ι} {x : RowData n k} (r : Proposal q x)

theorem order_weight_sum (hph : r.phaseOne = false) (hl : q.lateStart ≤ q.now+1)
    (a : ℝ) (ha : 0 < a) (pl : Bool) (hb : q.UnitBirths) (hC : 2*r.C ≤ L N^2)
    (hu : ((r.newRows 1).card:ℝ) ≤ L N^2*q.B) :
    let o := r.order hph a ha pl
    (∑ j ∈ o.recent, o.f j) ≤ L N^4*(q.B/2) := by
  intro o
  let Q := r.proposed hph
  have hm : ∀ j ∈ o.recent, r.labelOf j ∈ Q.recentLabels :=
    fun j hj => mem_filter.mpr ⟨(r.label_recent hj).1,(mem_filter.mp hj).2⟩
  have he : Q.B = q.B/2 := Function.update_self _ _ _
  rw [← he]
  refine le_trans ?_ (Q.recent_weight_sum hl (r.proposed_birth_counts hph hl hb hC hu))
  rw [← sum_fiberwise_of_maps_to hm o.f]
  refine sum_le_sum fun i hi => ?_
  let S := o.recent.filter fun j => r.labelOf j = i
  have hs : S ⊆ (Q.G i).rows := by
    intro j hj
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hj
    rw [← h₁]
    exact (r.label_recent h₀).2
  have heq : ∀ j ∈ S, o.f j = Q.w i/Q.p := by
    intro j hj
    rw [← (mem_filter.mp hj).2]
    change Q.w (r.labelOf j)/(2*q.p) = _
    rw [← r.proposed_price hph]
  change (∑ j ∈ S, o.f j) ≤ _
  rw [sum_congr rfl heq,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs))
    (div_nonneg (Q.weight_pos i (mem_filter.mp hi).1).le Q.pp.le)

end Proposal
end Slicing.Paper
end
end

@[expose] public section

/-! # §8. The frame bound obtained from any preceding feature matrix.
The first block already sees the feature at stage zero. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions
variable {n m l : ℕ} (c : Insertions n m l)

private theorem forward_bound {U : Mat n} (h : DualContraction U) (z : Fin n → ℝ) :
    normSq (U *ᵥ z) ≤ normSq z := by
  have h₁ := h.bound (U *ᵥ z)
  have h₂ := normSq_cross (Uᵀ *ᵥ U *ᵥ z) z
  rw [dotProduct_comm,dotProduct_transpose_mulVec] at h₂
  unfold normSq at *
  linarith only [h₁,h₂]

private theorem base_bound (j r : ℕ) (hr : r < j) (z : Fin n → ℝ) :
    normSq (c.feature r *ᵥ z) ≤ z ⬝ᵥ c.base j *ᵥ z := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [base,add_mulVec,dotProduct_add,gram_apply]
    rcases (Nat.le_of_lt_succ hr).eq_or_lt with h|h
    · rw [h]
      exact le_add_of_nonneg_left (psd_eval (c.base_psd _) _)
    exact (ih h).trans (le_add_of_nonneg_right (normSq_nn _))

private theorem feature_root (j r : ℕ) (hr : r < j) (x : Fin n → ℝ) :
    normSq (c.feature r *ᵥ (Slicing.Manuscript.MatrixDrop.root (R (c.base j)) *ᵥ x))
        ≤ normSq x := by
  let z := Slicing.Manuscript.MatrixDrop.root (R (c.base j)) *ᵥ x
  have he : z ⬝ᵥ (1+c.base j) *ᵥ z = normSq x := by
    unfold z
    rw [dotProduct_comm,← dotProduct_transpose_mulVec,root_transpose,mulVec_mulVec,
      mulVec_mulVec,root_sandwich (c.base_psd j),one_mulVec]
    rfl
  rw [add_mulVec,dotProduct_add,one_mulVec] at he
  exact (base_bound c j r hr z).trans ((le_add_of_nonneg_left (normSq_nn z)).trans_eq he)

theorem feature_cap (j r : ℕ) (hj : j < l) (hr : r < max 1 j) (z : Fin n → ℝ) :
    normSq (c.feature r *ᵥ (c.factorL j *ᵥ z)) ≤ c.κ j * normSq z := by
  rw [factorL,smul_mulVec,mulVec_smul,normSq_smul,Real.sq_sqrt (c.pos j hj).le,
    ← mulVec_mulVec]
  apply mul_le_mul_of_nonneg_left _ (c.pos j hj).le
  refine le_trans ?_ (forward_bound ((c.stage j).contraction (j == 0)) z)
  by_cases h : j = 0
  · subst j
    have hr' : r = 0 := by omega
    rw [hr']
    exact (c.stage 0).inserted_gram _
  have hj' : 1 ≤ j := Nat.one_le_of_lt (Nat.pos_of_ne_zero h)
  rw [max_eq_right hj'] at hr
  simp only [Stage.leftFactor,beq_iff_eq,h,ite_false]
  exact feature_root c j r hr _

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. Matrix bounds at the inserted prices, after passing to the current face. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {D P : ℝ} {K : Finset (Fin n)} {final : Bool}
    {S : Finset (Fin k)} (d : Dyadic o) (hD : 1 < D)

theorem input_price (b : Fin 2) (r : ℕ) (ha : o.Agrees K s)
    {j : Fin k} (hj : j ∈ o.recent) (hs : j ∈ s.q.ordinary) {ρ : ℝ} (hp : 0 < ρ)
    (i : Fin (k+(k+k))) (he : insertionRows o final r i = atPrice (o.c j) ρ)
    (x : Fin n → ℝ) :
    (s.rows.c j ⬝ᵥ x)^2 = ρ*(((d.ambient hD K final b).feature r *ᵥ x) i)^2 := by
  have hr : (d.ambient hD K final b).feature r i = (Real.sqrt ρ)⁻¹ • s.rows.c j := by
    rw [← ha _ hj hs]
    funext u
    simp only [ambient,survivingMatrix,of_apply,he,Pi.smul_apply,smul_eq_mul,
      atPrice,OrderData.restrict]
    split <;> simp [div_eq_inv_mul]
  change _ = ρ*(((d.ambient hD K final b).feature r i) ⬝ᵥ x)^2
  rw [hr,smul_dotProduct,smul_eq_mul,mul_pow,inv_pow,Real.sq_sqrt hp.le]
  field_simp

theorem inserted_price (final : Bool) (b : Fin 2) (j r : ℕ)
    (hj : j < o.terminalStage+1) (hr : r < max 1 j) (ha : o.Agrees K s)
    (hs : S ⊆ o.recent) (hu : S ⊆ s.q.ordinary)
    (hP : 0 ≤ P)
    (hrow : ∀ i ∈ S, ∃ ρ, 0 < ρ ∧ ρ ≤ P ∧
      (insertionRows o final r (Fin.castAdd (k+k) i) = atPrice (o.c i) ρ ∨
       insertionRows o final r (Fin.natAdd k (Fin.castAdd k i)) = atPrice (o.c i) ρ ∨
       insertionRows o final r (Fin.natAdd k (Fin.natAdd k i)) = atPrice (o.c i) ρ))
    (z : Fin n → ℝ) :
    (∑ i ∈ S, (s.rows.c i ⬝ᵥ ((d.ambient hD K final b).factorL j *ᵥ z))^2) ≤
       P*stageCap o D j*normSq z := by
  let c := d.ambient hD K final b
  let x := c.factorL j *ᵥ z
  let y := c.feature r *ᵥ x
  let f (i : Fin k) := (y (Fin.castAdd (k+k) i))^2 +
    ((y (Fin.natAdd k (Fin.castAdd k i)))^2+(y (Fin.natAdd k (Fin.natAdd k i)))^2)
  have h : ∑ i, f i = normSq y := by
    rw [normSq,dotProduct,Fin.sum_univ_add,Fin.sum_univ_add]
    simp only [f,sum_add_distrib,sq]
  rw [mul_assoc]
  have hbound := mul_le_mul_of_nonneg_left (feature_cap c j r hj hr z) hP
  change P*normSq y ≤ _ at hbound
  rw [← h,mul_sum] at hbound
  refine (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => mul_nonneg hP (show 0 ≤ f i by unfold f; positivity)))).trans hbound
  refine sum_le_sum fun i hi => ?_
  have h₀ (v : Fin (k+(k+k))) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ P)
      (he : insertionRows o final r v = atPrice (o.c i) ρ) :
      (s.rows.c i ⬝ᵥ x)^2 ≤ P*(y v)^2 :=
    (d.input_price hD b r ha (hs hi) (hu hi) hρ v he x).trans_le
      (mul_le_mul_of_nonneg_right hρ' (sq_nonneg _))
  obtain ⟨ρ,hρ,hρ',he | he | he⟩ := hrow i hi
  · exact (h₀ _ _ hρ hρ' he).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _))) hP)
  · exact (h₀ _ _ hρ hρ' he).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))) hP)
  · exact (h₀ _ _ hρ hρ' he).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))) hP)

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The range of m_K and the error left by clipping. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Real Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions Slicing.Manuscript.MatrixDrop.Cutoff
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {D δ : ℝ} {K : Finset (Fin n)} {final : Bool}
  (d : Dyadic o) (hD : 1 < D)

theorem stage_count (hm : o.M ≤ T N) : ((o.terminalStage+1:ℕ):ℝ) ≤ L N := by
  unfold OrderData.terminalStage
  have hc := o.scale_count hm
  rw [OrderData.scales,card_range] at hc
  push_cast at hc
  push_cast
  linarith only [hc,o.sq_le_L,
    mul_le_mul_of_nonneg_right o.ht o.tp.le,o.ht]

theorem stage_height (b : Fin 2) (ha : 1/L N ≤ o.a) (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N)
    (hd : 1/L N^3 ≤ δ) (hd' : δ ≤ L N^6) {j : ℕ} (hj : j < o.terminalStage+1) :
    let m := TwoChains.height (d.ambient hD K final) b (o.a*o.p) δ j
    1/L N^4 ≤ m ∧ m ≤ L N^8 := by
  have hl := o.lp
  have ht := o.tp
  have hp := o.pp
  have ha₀ := o.ap
  have hs : 1 < T N := by linarith only [o.ht]
  have hη := eta_pos hs hD
  intro m
  have he : m = δ / (o.a * o.p * stageCap o D j) := ite_eq_left hj
  rw [he]
  constructor
  · have hc := stageCap_pos o hD j
    have h : o.a*o.p*stageCap o D j ≤ L N := by
      refine (mul_le_mul_of_nonneg_left (stageCap_upper hD ha hm j hj) (by positivity :
        0 ≤ o.a*o.p)).trans ?_
      calc
        _ = (o.a*T N)*L N := by field_simp
        _ ≤ 1*L N := mul_le_mul_of_nonneg_right ((le_div_iff₀ ht).mp ha') hl.le
        _ = _ := one_mul _
    exact (show 1/L N^4 = 1/L N^3/L N by field_simp).trans_le
      (div_le_div₀ ((by positivity : 0 ≤ 1/L N^3).trans hd) hd (by positivity) h)
  · have hsl : slack N D ≤ T N :=
      (min_le_right _ _).trans (Real.rpow_le_self_of_one_le o.tg (by norm_num))
    have hsl' := zero_lt_one.trans (slack_gt_one hs hD)
    have hf := OrderData.F_pos (j-1)
    have hd₀ : 0 < δ := lt_of_lt_of_le (by positivity) hd
    have he' : 1/(eta N D)^2 ≤ L N := by
      rw [eta,div_pow,one_pow,mul_pow,Real.sq_sqrt ht.le,one_div_one_div]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsl'.le hsl 2) ht.le).trans
        ((show T N*T N^2 = T N^3 by ring).trans_le ((pow_le_pow_right₀ o.tg
          (by decide : (3:ℕ) ≤ 7)).trans (SignedFall.seventh o.ht o.hl)))
    calc
      _ = δ*L N*OrderData.F (j-1)*(1/(eta N D)^2) := by rw [stageCap]; field_simp
      _ ≤ L N^6*L N*1*L N := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hd' hl.le)
        (OrderData.F_le_one _) hf.le (by positivity)) he' (by positivity) (by positivity)
      _ = _ := by ring

include hD in
theorem size_lower (hl : s.late = true) (hc : 0 ≤ s.cp) (ha : o.a = s.d.a)
    (hmin : 1/L N ≤ o.a) :
    s.q.B/L N^2 ≤ fallSize w o D := by
  have hv := MaxInput.V_nonneg_lift w (ha ▸ o.ap.le)
  have ht : 1 < T N := by linarith only [o.ht]
  have ht' := o.tp
  have hs : T N^(varsigma N D) ≤ T N := (Real.rpow_le_rpow_of_exponent_le ht.le
    ((varsigma_bounds ht hD).2.trans (by norm_num : (1:ℝ)/8 ≤ 1))).trans_eq (Real.rpow_one _)
  have hL := o.lp
  have hw := MaxInput.W_lower w o hl hc ha (le_refl (0:ℝ))
  rw [add_zero,mul_assoc] at hw
  have hw' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmin hv)
    (sq_nonneg _)).trans ((le_add_of_nonneg_right (mul_nonneg ht'.le o.Q_nn)).trans hw)
  have hu : T N^3 ≤ L N := s.q.hcube
  have hb : s.q.B ≤ w.V := (le_add_of_nonneg_right w.energy_nn).trans
    (le_add_of_nonneg_right (div_nonneg w.star_nn (show 0 ≤ s.data.d.a from ha ▸ o.ap.le)))
  rw [fallSize,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ w.V*(T N^3*T N^2) := mul_le_mul hb
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (by positivity))
      (by positivity) hv
    _ = T N^2*w.V*T N^3 := by ring
    _ ≤ T N^2*w.V*L N := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = T N^2*(1/L N*w.V)*L N^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hw' (sq_nonneg _)

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. Coordinate size for the chain directions of the halted matrices. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Real Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions Slicing.Manuscript.MatrixDrop.Cutoff
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N n k l m t : ℕ}

theorem vertical_cap (c : Fin 2 → Insertions n m l) (Df : Rows k n)
    (hc : ∀ i, ∑ b, charge c Df 0 b i ≤ 1) (b : Fin 2) (j : ℕ) (hj : j < l) (i : Fin n) :
    (if j == 0 then ((c b).stage j).residual i else ((c b).stage j).K i) ≤ (c b).κ j := by
  let f (b : Fin 2) (p : Fin l) := ∑ a, ((c b).factorH p a i)^2
  have hn (b : Fin 2) (p : Fin l) : 0 ≤ f b p := sum_nonneg fun _ _ => sq_nonneg _
  have he (b : Fin 2) : charge c Df 0 b i = ∑ p, f b p := by
    simp only [charge,div_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      sum_const_zero,add_zero]
    exact sum_congr rfl fun p _ => ((c b).column_sq p p.isLt i).symm
  rw [← div_le_one ((c b).pos j hj),← (c b).column_sq j hj i]
  have hh := hc i
  simp_rw [he] at hh
  exact (single_le_sum (f:=f b) (fun p _ => hn b p) (mem_univ ⟨j,hj⟩)).trans
    ((single_le_sum (f:=fun a => ∑ p, f a p) (fun a _ => sum_nonneg fun p _ => hn a p)
      (mem_univ b)).trans hh)

variable {o : OrderData N n k} {D : ℝ} {K : Finset (Fin n)} {final : Bool}
  (d : Dyadic o) (hD : 1 < D)

theorem direction_caps (ha : 1/L N ≤ o.a) (hm : o.M ≤ T N) (Df : Rows k n)
    (hc : ∀ i, ∑ b, charge (d.ambient hD K final) Df 0 b i ≤ 1)
    (b : Fin 2) (G : ℕ → Rows n t)
    (hop : ∀ p < o.terminalStage+1, ∀ z,
      normSq ((G p)ᵀ *ᵥ z) ≤ (L N^153)^2*normSq z)
    (j : ℕ) (hj : j < o.terminalStage+1) (i : Fin n) :
    let Y := TwoChains.slice (d.ambient hD K final) b G
    normSq ((Y j).row i) ≤ (L N^156/o.p)^2 ∧
    normSq ((accum Y (j+1)).row i) ≤ (L N^156/o.p)^2 := by
  intro Y
  have ht := o.tp
  have hl := o.lp
  have hp := o.pp
  have hh : T N ≤ L N := (Real.log_le_sub_one_of_pos hl).trans (sub_le_self _ zero_le_one)
  have hb (p : ℕ) (hp' : p < o.terminalStage+1) :
      normSq ((Y p).row i) ≤ (L N^155/o.p)^2 := by
    refine ((d.ambient hD K final b).Y_row_bound p hp' (G p) (sq_nonneg _)
      (hop p hp') i (vertical_cap _ Df hc b p hp' i)).trans ?_
    have hκ : stageCap o D p ≤ L N^2/o.p := (stageCap_upper hD ha hm p hp').trans
      (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hh hl.le).trans_eq (sq _).symm) hp.le)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (stageCap_pos o hD p).le)
      ((mul_le_mul_of_nonneg_left hκ (by positivity : 0 ≤ L N^153)).trans_eq (by ring)) _
  constructor
  · exact (hb j hj).trans (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ o.hl (by decide)) hp.le) _)
  · have hj' : ((j+1:ℕ):ℝ) ≤ L N :=
      (Nat.cast_le.mpr (Nat.succ_le_of_lt hj)).trans (stage_count hm)
    refine (row_accum Y (j+1) i (by positivity : 0 ≤ L N^155/o.p)
      (fun p hp => hb p (hp.trans_le hj))).trans ?_
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right hj'
      (by positivity : 0 ≤ L N^155/o.p)).trans_eq (by ring)) _

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. Summing the clipping error in (45) over the ordered partial sums. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real
variable {N n k l : ℕ} {o : OrderData N n k} {r m : ℕ → ℝ}
    {C A δ B γ : ℝ}

def allowance43 (C : ℝ) := 100+5*C

def paddedError (E : ℝ) (r m : ℕ → ℝ) (j : ℕ) := r j+E*max 1 (m j)

theorem maxlog_bound (o : OrderData N n k)
    (hc : 0 ≤ C) (hg : 0 ≤ γ) (hg' : γ ≤ 1/T N) (j : ℕ) (hh : m j ≤ L N^8) :
    10*γ*log (max 1 (m j)) ≤ allowance43 C := by
  have ht := o.tp
  have h := Real.log_le_log (zero_lt_one.trans_le (le_max_left _ (m j)))
    (max_le (one_le_pow₀ o.hl) hh)
  rw [Real.log_pow] at h
  have hp : γ*T N ≤ 1 := (le_div_iff₀ ht).mp hg'
  change log _ ≤ _ * T N at h
  push_cast at h
  unfold allowance43
  linarith only [mul_le_mul_of_nonneg_left h hg,hp,hc]

theorem padded_sum (o : OrderData N n k) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hd : 0 < δ) (hd' : δ ≤ L N^6) (ha : B/L N^2 ≤ A)
    (hl : (l:ℝ) ≤ L N) (hh : ∀ j < l, 1/L N^4 ≤ m j)
    (hr : ∑ j ∈ range l, r j/m j ≤ C*(A/δ)) :
    (∑ j ∈ range l, paddedError (B/L N^20) r m j/m j) ≤ allowance43 C*(A/δ) := by
  have hp := o.lp
  have ha' : 0 ≤ A := (by positivity : 0 ≤ B/L N^2).trans ha
  have he (j) (hj : j ∈ range l) : max 1 (m j)/m j ≤ L N^4 := by
    have h := hh j (mem_range.mp hj)
    have h' := (by positivity : 0 < 1/L N^4).trans_le h
    exact (div_le_iff₀ h').mpr (max_le (by simpa only [mul_comm] using
      (div_le_iff₀ (by positivity : 0 < L N^4)).mp h)
      (le_mul_of_one_le_left h'.le (one_le_pow₀ o.hl)))
  have hm : (∑ j ∈ range l, B/L N^20*(max 1 (m j)/m j)) ≤ A/δ := by
    calc
      _ ≤ ∑ _ ∈ range l, B/L N^20*L N^4 := sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (he j hj) (by positivity)
      _ = (l:ℝ)*(B/L N^20*L N^4) := by rw [sum_const,card_range,nsmul_eq_mul]
      _ ≤ L N*(B/L N^20*L N^4) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = B/L N^15 := by field_simp
      _ ≤ B/L N^8 := div_le_div_of_nonneg_left hb (by positivity)
        (pow_le_pow_right₀ o.hl (by decide))
      _ = B/L N^2/L N^6 := by field_simp
      _ ≤ _ := div_le_div₀ ha' ha hd hd'
  simp only [paddedError,add_div,mul_div_assoc,sum_add_distrib]
  refine (add_le_add hr hm).trans ?_
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by unfold allowance43; linarith only [hc]) (by positivity)

theorem padded_bounds {E : ℝ} (he : 0 ≤ E) (j : ℕ)
    (hr : 0 ≤ r j) (hm : 0 < m j) :
    r j ≤ paddedError E r m j ∧ E ≤ paddedError E r m j ∧
      E ≤ paddedError E r m j/m j*max 1 (m (j+1)) := by
  have hp : 0 ≤ max 1 (m j) := zero_le_one.trans (le_max_left _ _)
  have hh := (le_add_of_nonneg_left hr : E*max 1 (m j) ≤ paddedError E r m j)
  have hu : E ≤ paddedError E r m j/m j :=
    (le_div_iff₀ hm).mpr ((mul_le_mul_of_nonneg_left (le_max_right _ _) he).trans hh)
  exact ⟨le_add_of_nonneg_right (mul_nonneg he hp),
    (le_mul_of_one_le_right he (le_max_left _ _)).trans hh,
    hu.trans (le_mul_of_one_le_right (he.trans hu) (le_max_left _ _))⟩

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. From the row groups and (41), (45), (48) to the three static tests.
I contains the exceptional and falling rows and, at u=1, also the heavy rows. O j is the list omitted
in estimating the contribution of stage j to (48). -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Real Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions Slicing.Manuscript.MatrixDrop.Cutoff
open Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {D δ C γ : ℝ} {a : Fin k → ℝ}

structure OmissionData (d : Dyadic o) (hD : 1 < D) (K : Finset (Fin n)) (final : Bool)
    (w : Move s.data) (I : Finset (Fin k)) (C : ℝ) (b : Fin 2) (i : Fin 3) where
  count : ℕ
  O : ℕ → Finset (Fin k)
  r : ℕ → ℝ
  card : ∀ j < o.terminalStage+1, ((O j).card:ℝ) ≤ r j
  total : (∑ j ∈ range (o.terminalStage+1), r j*(o.a*o.p*stageCap o D j)) ≤
    C*fallSize w o D
  groups : ∀ j < o.terminalStage+1, blockTag j = i →
    Cutoff.Groups (regularRows w I * (d.ambient hD K final b).factorL j)
      (I \ O j) (o.a*o.p*stageCap o D j) C (r j) count
  outside : ∀ j < o.terminalStage+1, blockTag j = i → ∀ z,
    normSq ((regularRows w (univ \ I) * (d.ambient hD K final b).factorL j) *ᵥ z)
      ≤ C*(o.a*o.p*stageCap o D j)*normSq z

namespace OmissionData
variable {d : Dyadic o} {hD : 1 < D} {K : Finset (Fin n)} {final : Bool}
  {w : Move s.data} {I S : Finset (Fin k)} {b : Fin 2} {i : Fin 3}
  (g : d.OmissionData hD K final w I C b i)
  (h : ScalarBound w a γ (L N^8) (L N^156/o.p) (o.a*o.p) C (s.q.B/L N^20))
  (ha : 1/L N ≤ o.a) (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N)
  (hg : γ ≤ 1/T N) (hI : S ⊆ I) (hs : ∀ j ∈ S, s.d.ε ≤ |w.g j|)
  (hB : s.q.B/L N^2 ≤ fallSize w o D)
  (hd : 1/L N^3 ≤ δ) (hd' : δ ≤ L N^6)

theorem total_height (hp : 0 < δ) :
    (∑ j ∈ range (o.terminalStage+1), g.r j/
      TwoChains.height (d.ambient hD K final) b (o.a*o.p) δ j) ≤
      C*(fallSize w o D/δ) := by
  rw [← mul_div_assoc]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right g.total hp.le)
  rw [sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [TwoChains.height,ite_eq_left (mem_range.mp hj),div_div_eq_mul_div]
  rfl

def staticData : Static (d.ambient hD K final) (fallRows w S)
    b (regularRows w I) blockTag i (o.a*o.p) (allowance43 C) (fallSize w o D) δ
    (g.count+1) where
  sub := restriction w I hI hs
  O := g.O
  r := paddedError (s.q.B/L N^20) g.r (TwoChains.height (d.ambient hD K final) b (o.a*o.p) δ)
  γ := γ
  w := a
  gamma := h.gamma
  weights := h.weights
  maxlog j hj := maxlog_bound o h.hc h.gamma.1 hg j (d.stage_height hD b ha ha' hm hd hd' hj).2
  card j hj := (g.card j hj).trans (le_add_of_nonneg_right (mul_nonneg
    (div_nonneg s.q.bn (by positivity)) (zero_le_one.trans (le_max_left _ _))))
  total := by
    have hl := o.lp
    have hp := lt_of_lt_of_le (by positivity : 0 < 1/L N^3) hd
    exact padded_sum o h.hc s.q.bn hp hd' hB (stage_count hm)
      (fun j hj => (d.stage_height hD b ha ha' hm hd hd' hj).1) (g.total_height hp)
  groups j hj hi := by
    let v := groupPad w I _ (g.groups j hj hi)
    exact { v with
      total := v.total.trans (by unfold allowance43; linarith only [h.hc])
      coefficient := v.coefficient.trans (le_add_of_nonneg_right (mul_nonneg
        (div_nonneg s.q.bn (by positivity)) (zero_le_one.trans (le_max_left _ _)))) }


private theorem single_error {r E y v C : ℝ} (hc : 0 ≤ C) (hv : 0 ≤ v)
    (he : 0 ≤ E) (hr : E ≤ r) :
    5*C*y^2*v+E ≤ allowance43 C*(r+y^2*v) := by
  unfold allowance43
  linarith only [he,hr,mul_nonneg hc (he.trans hr),mul_nonneg (sq_nonneg y) hv]

set_option maxHeartbeats 800000 in
theorem comparison (hc : ∀ i, ∑ b, charge (d.ambient hD K final) (fallRows w S) 0 b i ≤ 1)
    : Comparison (g.staticData h ha ha' hm hg hI hs hB hd hd') (L N) := by
  intro G htag hop f m B Z j hj
  have hout := fun p hp (hn : G p ≠ 0) => g.outside p hp (of_not_not (fun h => hn (htag p h)))
  have hp := o.lp
  have he := div_nonneg s.q.bn (by positivity : 0 ≤ L N^20)
  have hi := d.direction_caps hD ha hm _ hc b G hop j hj
  have ht := d.stage_height (K:=K) (final:=final) hD b ha ha' hm hd hd' hj
  have hp' : 0 < m j := lt_of_lt_of_le (by positivity : 0 < 1/L N^4) ht.1
  have hv : 0 ≤ B j := mul_nonneg
    (mul_pos h.pos ((d.ambient hD K final b).pos j hj)).le (frob_nn _)
  have herr := padded_bounds (r:=g.r) (m:=m) he j ((Nat.cast_nonneg _).trans (g.card j hj)) hp'
  constructor
  · exact (h.single (G:=G) hout j hj (fun i => (hi i).1) hp'.le ht.2).trans
      (single_error h.hc hv he herr.2.1)
  · intro v hv'
    have h₀ := zero_le_one.trans ((le_max_left _ _).trans hv'.1)
    have h₁ : v ≤ L N^8 := hv'.2.trans (max_le (one_le_pow₀ o.hl) ht.2)
    refine (h.partial_sum (G:=G) hout (j+1) hj
      (fun i => (hi i).2) h₀ h₁).trans (add_le_add ?_ herr.2.2)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold allowance43; linarith : 5*C ≤ allowance43 C)
      (sq_nonneg _)) (sq_nonneg _)

end OmissionData
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8, p. 19. The upper estimate W ≤ L¹⁰ V used to split the falls. -/
noncomputable section
namespace Slicing.Paper.MaxInput
open Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {C d : ℝ}
    (w : Move s.data) (o : OrderData N n k)

theorem Baseline.Pi_le (b : s.Baseline C d) (hB : s.data.d.betaPlus ≤ s.q.B)
    (hc : 385 ≤ s.d.Cf*s.d.T) (ha : 0 < s.d.a) : s.Pi w.z ≤ s.q.B := by
  have hh := (w.energy_penalties (b.eq23 w)).trans (s.gamma_le hB hc)
  have hg := s.d.gap_nonneg (D:=w.Dstar) (S:=0) w.allowed_Dstar
  have hp : 0 ≤ s.data.P w.Dstar := by
    have hb : 0 ≤ s.data.B := s.q.bn
    unfold MoveData.P
    split <;> positivity
  have hp' : 0 ≤ s.data.Phi (s.data.x+w.Dstar) := s.Phi_nn _
  have ha' : 0 < s.data.d.a := ha
  change s.data.Pi (s.data.x+w.Dstar) ≤ _
  linarith only [hh,hp,hp',hg,mul_nonneg ha'.le w.energy_nn]

private theorem budget_arith {L T V : ℝ} (ht : 100 ≤ T) (hL : T ≤ L)
    (ht' : T^2 ≤ L) (hv : 0 ≤ V) :
    T^2*(V+V+T*V+L^2*(L^5*V)/L) + T*(L^5*V) ≤ L^10*V := by
  have ht₀ : 0 < T := by linarith only [ht]
  have hl₀ := ht₀.trans_le hL
  have hl : 1 ≤ L := by linarith only [ht,hL]
  have ht₆ : T ≤ L^6 := hL.trans (le_self_pow₀ hl (by decide))
  have h₆ : 1 ≤ L^6 := one_le_pow₀ hl
  have h₁ : V+V+T*V+L^2*(L^5*V)/L ≤ 4*L^6*V := by
    rw [show L^2*(L^5*V)/L = L^6*V by field_simp]
    linarith only [mul_le_mul_of_nonneg_right ht₆ hv,le_mul_of_one_le_left hv h₆]
  have h₂ := add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg T) |>.trans
    (mul_le_mul_of_nonneg_right ht' (by positivity)))
    (mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ L^5*V))
  have h₃ : 5 ≤ L^3 := (by linarith only [ht,hL] : 5 ≤ L).trans (le_self_pow₀ hl (by decide))
  exact h₂.trans (by linarith only [
    mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ L^7*V),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by decide : (6:ℕ) ≤ 7)) hv])

theorem W_upper (hl : s.late = true) (ha : o.a = s.d.a)
    (ha' : 1/L N ≤ o.a) (ha'' : o.a ≤ 1/T N) (hb : s.HasBudget)
    (hPi : s.Pi w.z ≤ s.q.B) (hQ : o.Q ≤ L N^5*s.q.B) : s.W w o ≤ L N^10*w.V := by
  have ht := o.tp
  have hp := o.lp
  have hu : o.a ≤ 1 := ha''.trans ((div_le_iff₀ ht).mpr (by simpa using o.tg))
  have hV : s.q.B ≤ w.V := (le_add_of_nonneg_right w.energy_nn).trans
    (le_add_of_nonneg_right (div_nonneg w.star_nn (show 0 ≤ s.data.d.a from ha ▸ o.ap.le)))
  have hv := s.q.bn.trans hV
  have hQ' := hQ.trans (mul_le_mul_of_nonneg_left hV (by positivity))
  have hH := (o.H_upper ha' hu).trans (mul_le_mul_of_nonneg_left hQ' (by positivity))
  have hE : (s.d.E.card:ℝ) ≤ w.V := by rw [s.hE]; exact (exception_bound hb).trans hV
  have ht' : T N ≤ L N := (Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)
  rw [W,Hs,Qs,hl,ite_eq_left rfl,ite_eq_left rfl,← ha]
  refine le_trans ?_ (budget_arith o.ht ht' o.sq_le_L hv)
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (add_le_add (mul_le_of_le_one_left hv hu) (hPi.trans hV))
    (mul_le_mul_of_nonneg_left hE ht.le)) (div_le_div_of_nonneg_right hH hp.le)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hQ' ht.le)

variable {κ : Type*} {s₀ : MaxInput N n k κ} {w₀ : Move s₀.data}

theorem W_upper_order (hl : s.late = true) (b : s.Baseline C d)
    (hb : s.data.d.betaPlus ≤ s.q.B) (hc : 385 ≤ s.d.Cf*s.d.T)
    (ha : 0 < s.d.a) (ha' : 1/L N ≤ o.a) (ha'' : o.a ≤ 1/T N)
    (prev : Proposal s₀.q s₀.rows) (hd : prev.Dstar = w₀.Dstar)
    (hph : prev.phaseOne = false) (hl₀ : s₀.q.lateStart ≤ s₀.q.now+1)
    (pl : Bool) (ho : o = prev.order hph s.d.a ha pl)
    (hprev : s₀.q.B/2 ≤ s.q.B) (hbirth : s₀.q.UnitBirths)
    (hprevA : 1/L N ≤ s₀.d.a) (hprevC : prev.C*T N ≤ L N)
    (hcount : prev.Counts) (h22 : w₀.Eq22) (hK : 1056*prev.bandK*s₀.q.M*T N ≤ L N) :
    s.W w o ≤ L N^10*w.V := by
  have ht := o.tp
  have hp := o.lp
  have hu : o.a ≤ 1 := ha''.trans ((div_le_iff₀ ht).mpr (by simpa using o.tg))
  have hc' : prev.C ≤ L N := (le_mul_of_one_le_right prev.rows.constants.2.le o.tg).trans hprevC
  have hC : 2*prev.C ≤ L N^2 := by
    rw [sq]
    exact mul_le_mul (by linarith only [o.ht] : 2 ≤ T N) le_rfl prev.rows.constants.2.le ht.le
      |>.trans (by linarith only [hprevC,le_self_pow₀ o.hl (by decide : (2:ℕ) ≠ 0)])
  have hnew := unit_birth prev hph hd hcount h22 hprevA hK
  have hsum : (∑ j ∈ o.recent, o.f j) ≤ L N^4*s.q.B := by
    rw [ho]
    exact (prev.order_weight_sum hph hl₀ _ ha pl hbirth hC hnew).trans
      (mul_le_mul_of_nonneg_left hprev (by positivity))
  have hp' : o.Prepared prev.C := by rw [ho]; exact prev.order_prepared hph hl₀ _ ha pl
  exact W_upper w o hl (by rw [ho]; rfl) ha' ha'' (.inr hb) (b.Pi_le w hb hc ha)
    (o.Q_upper hp' hc' hu hsum)

end Slicing.Paper.MaxInput
end
end

@[expose] public section

/-! # §§7–8. The two chain tests on the actual unmarked ordinary falls. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {D C γ : ℝ} {a : Fin k → ℝ}
    {w : Move s.data} {I : Fin 3 → Finset (Fin k)} {S : Finset (Fin k)} {r : Proposal s.q s.rows}
    {d : Dyadic o} {hD : 1 < D} {K : Finset (Fin n)} {final : Bool}

def tests_from_rows (g : ∀ b i, d.OmissionData hD K final w (I i) C b i)
    (h : ScalarBound w a γ (L N^8) (L N^156/o.p) (o.a*o.p) C (s.q.B/L N^20))
    (ha : 1/L N ≤ o.a) (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N)
    (hg : γ ≤ 1/T N) (hI : ∀ i, S ⊆ I i) (hs : ∀ j ∈ S, s.d.ε ≤ |w.g j|)
    (hl : s.late = true) (hp : 0 ≤ s.cp) (ho : o.a = s.d.a)
    (hc : 4*comparisonConstant (allowance43 C) ≤ L N) (hcount : (S.card:ℝ) ≤ T N*w.V)
    (ht : ∀ j ∈ S, s.target j ≠ 0)
    (hcap : ∀ i, ∑ b, charge (d.ambient hD K final) (fallRows w S) 0 b i ≤ 1) :
    d.Tests hD K final w S where
  C := allowance43 C
  hc := by unfold allowance43; linarith only [h.hc]
  large := hc
  late := hl
  cp := hp
  price := ho
  min := ha
  count := hcount
  target := ht
  uniform := by
    intro b i δ hd hd'
    have hB := size_lower (w:=w) hD hl hp ho ha
    exact ⟨k,(g b i).count+1,regularRows w (I i),
      (g b i).staticData h ha ha' hm hg (hI i) hs hB hd hd',
      (g b i).comparison h ha ha' hm hg (hI i) hs hB hd hd' hcap⟩

def initialRows (w : Move s.data) :=
  s.q.exceptional ∪ s.q.ordinary.filter (w.fall s.q.ordinary)

def testRows (w : Move s.data) (o : OrderData N n k) (i : Fin 3) :=
  if i = 2 then initialRows w else initialRows w ∪ o.heavy

def tests_of_eq35 {X₀ H : Finset (Fin k)} {C₃₂ : ℝ}
    (g : ∀ b i, d.OmissionData hD K final w (testRows w o i) C b i)
    (h : ScalarBound w a γ (L N^8) (L N^156/o.p) (o.a*o.p) C (s.q.B/L N^20))
    (ha : 1/L N ≤ o.a) (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N)
    (hg : γ ≤ 1/T N) (hl : s.late = true) (hp : 0 ≤ s.cp) (ho : o.a = s.d.a)
    (hc : 4*comparisonConstant (allowance43 C) ≤ L N)
    (hd : r.Dstar = w.Dstar) (hph : r.phaseOne = false)
    (he : s.d.ε = 1/(N:ℝ)^10) (hprice : 8*(r.C*s.q.p*s.q.mStar) ≤ (N:ℝ)^6)
    (h₀ : 0 ≤ C₃₂) (hM : FallMoments.coefficient C₃₂ r.c₁ ≤ T N)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V))
    (hS : S = (s.q.ordinary \ X₀).filter fun j => w.fall s.q.ordinary j)
    (hI : r.I s.q.mStar ⊆ X₀)
    (hn : FallMoments.Survival w X₀)
    (hs : ((s.q.ordinary ∪ H).filter fun j =>
      w.fall (s.q.ordinary ∪ H) j ∧ s.q.mStar ≤ w.Z j) ⊆ X₀)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card) (old : Finset (Fin k))
    (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace hD F₁).face e).tests (eta N D/L N^2) i +
      (d.more hD F₁ final old).score e i ≤ 1) :
    d.Tests hD K final w S := by
  have hcount := (FallMoments.eq35_of_survival (H:=H) (ho ▸ o.ap)
    hd hph he hprice h₀ hM h32 hS hI hn hs).1
  refine tests_from_rows g h ha ha' hm hg ?_ ?_ hl hp ho hc hcount ?_ ?_
  · intro i j hj
    rw [hS] at hj
    have hf := (mem_filter.mp hj).2
    have hh : j ∈ initialRows w := mem_union_right _ (mem_filter.mpr ⟨hf.1,hf⟩)
    unfold testRows
    split
    · exact hh
    · exact mem_union_left _ hh
  · intro j hj
    rw [hS] at hj
    have hu := (mem_filter.mp hj).1
    exact hn j hu (mem_filter.mp hj).2
  · intro j hj
    rw [hS] at hj
    exact (r.rows.ordinary_target (mem_filter.mp hj).2.1).1.ne'
  · intro i
    have h₁ := d.combined_test hD K final F₁ e old hk hall (fallRows w S) i
    have h₂ := ((d.paddedChain hD K).freeze D).column_test i
    rw [← stack_column]
    simp only [normSq,dotProduct,Matrix.col,transpose_apply,sq] at h₁ ⊢
    exact (le_add_of_nonneg_left ((add_nonneg (normSq_nn _)
      (sum_nonneg (fun _ _ => normSq_nn _))).trans h₂)).trans h₁

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The three parts of the nonfall frame.
Rows that have reached the age cutoff use (2). The recent rows below a
use (11). Each of the remaining rows has a copy in the preceding stage.
-/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Slicing.Manuscript.MatrixDrop OrderData
open Slicing.Manuscript.MatrixDrop.Insertions
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {D C μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {S : Finset (Fin k)} (d : Dyadic o) (hD : 1 < D) (final : Bool)

theorem preceding_insertion {j : ℕ} (hj : j < o.terminalStage+1)
    {i : Fin k} (hi : i ∈ o.recent) (ha : 1/L N ≤ o.a) (hf : o.a ≤ o.f i)
    (hh : j ≤ 1 → i ∉ o.heavy) :
    moderateAt o i (j-1) ∨ o.centralAt i (j-1) := by
  have hb : i ∈ o.B := mem_filter.mpr ⟨hi,ha.trans hf⟩
  by_cases hj₀ : j ≤ 1
  · rw [Nat.sub_eq_zero_of_le hj₀,moderate_zero]
    exact Or.inl (Or.inr ⟨hf,mem_sdiff.mpr ⟨hb,hh hj₀⟩⟩)
  have hr : j-1 < o.terminalStage := by omega
  have hr' : j-1 ∈ o.intermediate := mem_Icc.mpr ⟨by omega,Nat.le_of_lt_succ hr⟩
  rcases le_or_gt (F (j-1)) (o.f i) with h|h
  · exact Or.inr (Or.inl ⟨hr',h⟩)
  · exact Or.inl ⟨hr,Or.inr ⟨hf,by rw [ite_eq_right (by omega : j-1 ≠ 0)]; exact ⟨hb,h⟩⟩⟩

theorem high_nonfalls (b : Fin 2) {j : ℕ} (hj : j < o.terminalStage+1) (ha : o.Agrees K s)
    (hmin : 1/L N ≤ o.a) (hs : S ⊆ o.recent) (hu : S ⊆ s.q.ordinary)
    (hf : ∀ i ∈ S, o.a ≤ o.f i) (hh : j ≤ 1 → ∀ i ∈ S, i ∉ o.heavy)
    (z : Fin n → ℝ) :
    (∑ i ∈ S, (s.rows.c i ⬝ᵥ ((d.ambient hD K final b).factorL j *ᵥ z))^2)
      ≤ o.p*o.a*stageCap o D j*normSq z := by
  refine d.inserted_price hD final b j (j-1) hj (by omega) ha hs hu
    (mul_pos o.pp o.ap).le (fun i hi => ?_) z
  rcases preceding_insertion hj (hs hi) hmin (hf i hi) (fun h => hh h i hi) with h|h
  · exact ⟨o.p*o.a,mul_pos o.pp o.ap,le_rfl,Or.inl
      (by funext z; simp only [insertionRows,of_apply,Fin.append_left,ite_eq_left h])⟩
  · refine ⟨o.centralPrice,o.centralPrice_pos,?_,Or.inr (Or.inl ?_)⟩
    · rw [centralPrice,div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left
        ((one_div_le_one_div_of_le o.lp (le_self_pow₀ o.hl (by decide))).trans hmin) o.pp.le
    · funext z; simp only [insertionRows,of_apply,Fin.append_right,Fin.append_left,ite_eq_left (And.intro (hs hi) h)]

theorem low_nonfalls (hprep : o.Prepared C) (ha : o.Agrees K s)
    (hmin : 1/L N ≤ o.a) (hmax : o.a ≤ 1) (hs : S ⊆ o.recent) (hu : S ⊆ s.q.ordinary)
    (hf : ∀ i ∈ S, o.f i < o.a) (x : Fin n → ℝ) :
    (∑ i ∈ S, (s.rows.c i ⬝ᵥ x)^2) ≤ 4*C*o.p*o.a*normSq x := by
  let z := fun i => if i ∈ K then x i else 0
  have hz : ∑ i, z i^2 ≤ normSq x := by
    rw [normSq,dotProduct]
    exact sum_le_sum fun i _ => by by_cases hi : i ∈ K <;> simp [z,hi,sq,mul_self_nonneg]
  have he (j : Fin k) (hj : j ∈ S) : s.rows.c j ⬝ᵥ x = ∑ i, o.c j i*z i := by
    rw [← ha j (hs hj) (hu hj),dotProduct]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ K <;> simp [z,OrderData.restrict,hi]
  have hi : S ⊆ o.recent.filter fun j => o.f j < o.a :=
    fun j hj => mem_filter.mpr ⟨hs hj,hf j hj⟩
  have hC := hprep.pos
  have hp := o.pp
  have ha' := o.ap
  rw [sum_congr rfl (fun j hj => congrArg (fun t : ℝ => t^2) (he j hj))]
  exact (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sq_nonneg _)).trans
    ((hprep.light _ (o.fend_lower.trans (o.fend_le.trans hmin)) hmax z).trans
      (mul_le_mul_of_nonneg_left hz (by positivity)))

theorem old_nonfalls (hr : s.q.Rows s.rows s.c₁ C μ) (hl : s.late = true)
    (hmin : 1/L N ≤ o.a) (hp : o.p = s.q.p) (hs : S ⊆ s.q.oldRows)
    (x : Fin n → ℝ) :
    (∑ i ∈ S, (s.rows.c i ⬝ᵥ x)^2) ≤ C*o.p*o.a*normSq x := by
  have hc := hr.constants.2
  have hpp := o.pp
  have hb := hr.old_frame (s.late_iff.mp hl) x
  change (∑ j ∈ s.q.oldRows, (s.rows.c j ⬝ᵥ x)^2) ≤ _ at hb
  rw [← hp,div_eq_mul_one_div] at hb
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans (hb.trans ?_)
  rw [show normSq x = ∑ i, x i^2 by simp [normSq,dotProduct,sq]]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((one_div_le_one_div_of_le o.lp (le_self_pow₀ o.hl (by decide))).trans hmin) (by positivity))
    (sum_nonneg fun _ _ => sq_nonneg _)

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The full ordinary nonfall estimate used on the complement of I. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {D C μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {S : Finset (Fin k)} (d : Dyadic o) (hD : 1 < D) (final : Bool)

theorem nonfall_frame (b : Fin 2) {j : ℕ} (hj : j < o.terminalStage+1)
    (hr : s.q.Rows s.rows s.c₁ C μ) (hl : s.late = true)
    (hprep : o.Prepared C) (ha : o.Agrees K s) (hp : o.p = s.q.p)
    (hmin : 1/L N ≤ o.a) (hmax : o.a ≤ 1) (hu : S ⊆ s.q.ordinary)
    (hs : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows) (hh : j ≤ 1 → ∀ i ∈ S, i ∉ o.heavy)
    (z : Fin n → ℝ) :
    (∑ i ∈ S, (s.rows.c i ⬝ᵥ ((d.ambient hD K final b).factorL j *ᵥ z))^2)
      ≤ (5*C+1)*(o.a*o.p*stageCap o D j)*normSq z := by
  let A := d.ambient hD K final b
  let x := A.factorL j *ᵥ z
  have hc := hprep.pos
  have ha' := o.ap
  have hp' := o.pp
  have h₀ := A.factorL_bound j hj z
  change normSq x ≤ stageCap o D j*normSq z at h₀
  let T₀ := S.filter fun i => i ∈ o.recent
  let T₁ := S.filter fun i => i ∉ o.recent
  have h₁ : T₁ ⊆ s.q.oldRows := fun i hi => (mem_union.mp
    (hs (hu (mem_filter.mp hi).1))).resolve_left (mem_filter.mp hi).2
  have h₂ := old_nonfalls hr hl hmin hp h₁ x
  have h₃ := low_nonfalls hprep ha hmin hmax
    (S:=T₀.filter (fun i => o.f i < o.a)) (fun i hi => (mem_filter.mp
      (mem_filter.mp hi).1).2) ((filter_subset _ _).trans ((filter_subset _ _).trans hu))
      (fun i hi => (mem_filter.mp hi).2) x
  have h₄ := d.high_nonfalls hD final b hj ha hmin
    (S:=T₀.filter (fun i => ¬ o.f i < o.a)) (fun i hi => (mem_filter.mp
      (mem_filter.mp hi).1).2) ((filter_subset _ _).trans ((filter_subset _ _).trans hu))
      (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
      (fun h i hi => hh h i (mem_filter.mp (mem_filter.mp hi).1).1) z
  change (∑ i ∈ S, (s.rows.c i ⬝ᵥ x)^2) ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun i => i ∈ o.recent),
    ← sum_filter_add_sum_filter_not T₀ (fun i => o.f i < o.a)]
  refine (add_le_add (add_le_add h₃ h₄) h₂).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₀
    (by positivity : 0 ≤ C*o.p*o.a)]

theorem norm_regular (w : Move s.data) (S : Finset (Fin k)) (x : Fin n → ℝ) :
    normSq (regularRows w S *ᵥ x) =
      ∑ i ∈ S, ((s.d.v i ⬝ᵥ x)/root w i)^2 := by
  rw [normSq,dotProduct,← sum_subset (subset_univ S) (fun i _ h => by
    simp [regularRows,Slicing.Manuscript.Fall.rows,mulVec,dotProduct,h])]
  refine sum_congr rfl fun i hi => ?_
  have he : regularRows w S i = (root w i)⁻¹ • s.d.v i := by
    funext u
    simp [regularRows,Slicing.Manuscript.Fall.rows,hi]
  change (regularRows w S i ⬝ᵥ x) * (regularRows w S i ⬝ᵥ x) = _
  rw [he,smul_dotProduct,smul_eq_mul,div_eq_inv_mul,sq]

theorem score_transfer {R : ℝ} (ht : ∀ i ∈ S, 0 < s.target i)
    (hb : ∀ i ∈ S, s.target i/root w i ≤ R) (x : Fin n → ℝ) :
    normSq (regularRows w S *ᵥ x) ≤ R^2*∑ i ∈ S, (s.rows.c i ⬝ᵥ x)^2 := by
  rw [norm_regular,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have ht' := ht i hi
  have he : (s.d.v i ⬝ᵥ x)/root w i = s.target i/root w i*(s.rows.c i ⬝ᵥ x) := by
    change _ = _ * (∑ j, s.d.v i j / s.target i * x j)
    simp only [div_mul_eq_mul_div,← sum_div]
    rw [dotProduct]
    field_simp
  rw [he,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg ht'.le (root_pos w i).le) (hb i hi) 2) (sq_nonneg _)

theorem nonfall_outside (b : Fin 2) (hr : s.q.Rows s.rows s.c₁ C μ)
    (hl : s.late = true) (hprep : o.Prepared C) (ha : o.Agrees K s) (hp : o.p = s.q.p)
    (hmin : 1/L N ≤ o.a) (hmax : o.a ≤ 1) (hs : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    {C' : ℝ} (hC : (2/s.c₁)^2*(5*C+1) ≤ C') {i : Fin 3}
    (j : ℕ) (hj : j < o.terminalStage+1) (htag : blockTag j = i) (z : Fin n → ℝ) :
    normSq ((regularRows w (univ \ testRows w o i) * (d.ambient hD K final b).factorL j) *ᵥ z) ≤
      C'*(o.a*o.p*stageCap o D j)*normSq z := by
  let T₀ := univ \ testRows w o i
  have hh (t : Fin k) (ht : t ∈ T₀) : t ∉ initialRows w := by
    intro h
    apply (mem_sdiff.mp ht).2
    unfold testRows
    split
    · exact h
    · exact mem_union_left _ h
  have hu : T₀ ⊆ s.q.ordinary := by
    intro t ht
    by_contra h
    exact hh t ht (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,h⟩))
  have hv (h : j ≤ 1) (t : Fin k) (ht : t ∈ T₀) : t ∉ o.heavy := by
    have h₀ : i ≠ 2 := by rw [← htag]; interval_cases j <;> decide
    intro h'
    apply (mem_sdiff.mp ht).2
    rw [testRows,ite_eq_right h₀]
    exact mem_union_right _ h'
  have hc := hr.constants.1
  have htarget (t) (ht : t ∈ T₀) : s.target t/root w t ≤ 2/s.c₁ := by
    have h₁ : |s.d.ell t|/2 ≤ |w.g t| := le_of_not_gt fun h =>
      hh t ht (mem_union_right _ (mem_filter.mpr ⟨hu ht,hu ht,h⟩))
    have h₂ : |w.g t| ≤ root w t := Real.le_sqrt_of_sq_le
      ((sq_abs _).trans_le (le_add_of_nonneg_right (sq_nonneg _)))
    rw [div_le_div_iff₀ (root_pos w t) hc]
    linarith! only [h₁,h₂,(hr.ordinary_target (hu ht)).2]
  rw [← mulVec_mulVec]
  refine (score_transfer (fun t ht => (hr.ordinary_target (hu ht)).1) htarget _).trans ?_
  refine (mul_le_mul_of_nonneg_left (d.nonfall_frame hD final b hj hr hl hprep ha hp hmin
    hmax hu hs hv z) (sq_nonneg _)).trans ?_
  have hp' := o.pp
  have ha' := o.ap
  have hκ := stageCap_pos o hD j
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ o.a*o.p*stageCap o D j)) (normSq_nn z))

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The two differences at threshold one.
Here the omitted list consists of all exceptions, all ordinary falls
and all heavy rows. Its size is charged just once in each test.
-/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {D C C₃₂ C' μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {S : Finset (Fin k)} {i : Fin 3} (d : Dyadic o) (hD : 1 < D) (final : Bool)

theorem all_falls_bound (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V))
    (hε : ∀ i ∈ s.q.ordinary, s.d.ε ≤ |s.d.ell i|/2) :
    ((s.q.ordinary.filter (w.fall s.q.ordinary)).card:ℝ) ≤ 5*(C₃₂*w.V) := by
  apply h32.count (one_le_pow₀ s.q.hl)
  intro i hi
  obtain ⟨ho,_,hf⟩ := mem_filter.mp hi
  have he := hε i ho
  have hscore : w.g i = s.d.ell i + s.d.v i ⬝ᵥ w.Dstar := w.g_eq _
  change |w.g i| < |s.d.ell i|/2 at hf
  have hd := abs_add_le (w.g i) (-(s.d.v i ⬝ᵥ w.Dstar))
  rw [hscore,add_neg_cancel_right,abs_neg] at hd
  rw [hscore] at hf
  have hr : root w i ≤ |s.d.ell i| := by
    have h₁ := pow_le_pow_left₀ s.d.eps_pos.le he 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hf.le 2
    rw [sq_abs] at h₂
    rw [root,hscore]
    exact Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by linarith only [h₁,h₂,sq_nonneg |s.d.ell i|]⟩
  change (1:ℝ)/2 ≤ |s.d.v i ⬝ᵥ w.Dstar|/root w i
  rw [le_div_iff₀ (root_pos _ _)]
  linarith only [hd,hf,hr]

theorem initial_count (hl : s.late = true) (hp : 0 ≤ s.cp)
    (ha : o.a = s.d.a) (hmin : 1/L N ≤ o.a)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V))
    (hε : ∀ i ∈ s.q.ordinary, s.d.ε ≤ |s.d.ell i|/2)
    (h₀ : 1 ≤ C') (h₁ : 5*C₃₂ ≤ C') :
    ((testRows w o i).card:ℝ)/L N ≤ C'*(s.W w o/T N^2) := by
  have ht := o.tp
  have hL := o.lp
  have hv := MaxInput.V_nonneg_lift w (ha ▸ o.ap.le)
  have he : (s.q.exceptional.card:ℝ) = s.d.E.card := by rw [s.hE]
  have hcard : ((testRows w o i).card:ℝ) ≤
      ((s.d.E.card:ℝ) + 5*(C₃₂*w.V)) + o.H := by
    have hsub : testRows w o i ⊆ initialRows w ∪ o.heavy := by
      rw [testRows]; split; exact subset_union_left; exact Subset.rfl
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans
      ((Nat.cast_le.mpr (card_union_le _ _)).trans ?_)
    rw [Nat.cast_add]
    refine add_le_add ?_ o.H_ge_card
    rw [initialRows,← he]
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    exact add_le_add le_rfl (all_falls_bound h32 hε)
  have he' := div_le_self (Nat.cast_nonneg (α:=ℝ) s.d.E.card) o.hl
  have hH : 0 ≤ o.H := (Nat.cast_nonneg _).trans o.H_ge_card
  have hva := div_le_div_of_nonneg_right hcard hL.le
  rw [add_div,add_div] at hva
  have hv' : 5*(C₃₂*w.V)/L N ≤ C'*(s.d.a*w.V) := by
    rw [← ha,show 5*(C₃₂*w.V)/L N = (5*C₃₂)*w.V*(1/L N) by ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h₁ hv) hmin (by positivity)
      (mul_nonneg (zero_le_one.trans h₀) hv)).trans_eq (by ring)
  have hPi := s.Pi_nn (ha ▸ o.ap.le) hp w.z
  have hW : s.d.a*w.V + s.Pi w.z + T N*s.d.E.card + o.H/L N ≤ s.W w o/T N^2 := by
    rw [MaxInput.W,MaxInput.Qs,MaxInput.Hs,hl,ite_eq_left rfl,ite_eq_left rfl,
      le_div_iff₀' (sq_pos_of_pos ht)]
    exact le_add_of_nonneg_right (mul_nonneg ht.le o.Q_nn)
  have he'' := (he'.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) o.tg)).trans
    (le_mul_of_one_le_left (by positivity) h₀)
  refine hva.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hW (zero_le_one.trans h₀)))
  linarith only [hv', he'',
    le_mul_of_one_le_left (div_nonneg hH hL.le) h₀,
    mul_nonneg (zero_le_one.trans h₀) hPi]

include hD in
theorem size_eq_eta (s : MaxInput N n k ι) (w : Move s.data) (o : OrderData N n k) :
    fallSize w o D = s.W w o/T N^2 * (eta N D)^2 := by
  have ht : 1 < T N := by linarith only [o.ht]
  have ht' := o.tp
  have hs := zero_lt_one.trans (slack_gt_one ht hD)
  rw [fallSize,rpow_varsigma ht hD,eta,div_pow,one_pow,mul_pow,Real.sq_sqrt ht'.le]
  field_simp

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The complete omission records for the two unit thresholds. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {D C C₃₂ C' μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {S : Finset (Fin k)} {i : Fin 3} (d : Dyadic o) (hD : 1 < D) (final : Bool)

theorem tag_slot {j : ℕ} (hi : i ≠ 2) (h : blockTag j = i) : j = i.val := by
  subst i
  match j with
  | 0 => rfl
  | 1 => rfl
  | j+2 => exact (hi rfl).elim

include hD in
theorem initial_total (hi : i ≠ 2) (hl : s.late = true) (hp : 0 ≤ s.cp)
    (ha : o.a = s.d.a) (hmin : 1/L N ≤ o.a)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V))
    (hε : ∀ i ∈ s.q.ordinary, s.d.ε ≤ |s.d.ell i|/2)
    (h₀ : 1 ≤ C') (h₁ : 5*C₃₂ ≤ C') :
    (∑ j ∈ range (o.terminalStage+1),
      ((if j = i.val then testRows w o i else ∅).card:ℝ) * (o.a*o.p*stageCap o D j))
      ≤ C'*fallSize w o D := by
  have hv : i.val ≤ 1 := by omega
  have hh : i.val ∈ range (o.terminalStage+1) := by
    rw [mem_range,OrderData.terminalStage]
    omega
  rw [sum_eq_single_of_mem i.val hh (fun j _ hj => by simp [hj]),ite_eq_left rfl,
    stageCap,Nat.sub_eq_zero_of_le hv,OrderData.F,pow_zero,mul_one,size_eq_eta hD]
  have hu := initial_count (i:=i) hl hp ha hmin h32 hε h₀ h₁
  have ht := o.tp
  have hL := o.lp
  have hp' := o.pp
  have ha' := o.ap
  convert mul_le_mul_of_nonneg_right hu (sq_nonneg (eta N D)) using 1
  · field_simp
  · ring

def initial_data (hi : i ≠ 2) (b : Fin 2)
    (hr : s.q.Rows s.rows s.c₁ C μ)
    (hl : s.late = true) (hp : 0 ≤ s.cp)
    (hprep : o.Prepared C) (hK : o.Agrees K s) (hpp : o.p = s.q.p)
    (ha : o.a = s.d.a) (hmin : 1/L N ≤ o.a) (hmax : o.a ≤ 1)
    (hs : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V))
    (hε : ∀ i ∈ s.q.ordinary, s.d.ε ≤ |s.d.ell i|/2)
    (h₀ : 1 ≤ C') (h₁ : 5*C₃₂ ≤ C') (hC : (2/s.c₁)^2*(5*C+1) ≤ C') :
    d.OmissionData hD K final w (testRows w o i) C' b i where
  count := 0
  O j := if j = i.val then testRows w o i else ∅
  r j := ((if j = i.val then testRows w o i else ∅).card:ℝ)
  card _ _ := le_rfl
  total := initial_total hD hi hl hp ha hmin h32 hε h₀ h₁
  groups j _ ht := {
    G := Fin.elim0
    F := Fin.elim0
    nonneg := fun i => Fin.elim0 i
    cover := by simp [tag_slot hi ht]
    bound := fun i => Fin.elim0 i
    total := by simp [zero_le_one.trans h₀]
    coefficient := by simp }
  outside := d.nonfall_outside hD final b hr hl hprep hK hpp hmin hmax hs hC

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. A frame estimate for any group of nonomitted rows.
Every row is tested at one insertion price. The insertion time may
vary across the group, as happens for the lower range in §8. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions
open scoped Classical
variable {N n k l m : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {D C P μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {S I : Finset (Fin k)} {i : Fin 3} (d : Dyadic o) (hD : 1 < D) (final : Bool)

private theorem base_sum (c : Insertions n m l) (j : ℕ) (z : Fin n → ℝ) :
    (∑ r ∈ range j, normSq (c.feature r *ᵥ z)) ≤ z ⬝ᵥ c.base j *ᵥ z := by
  induction j with
  | zero => rw [sum_range_zero]; exact psd_eval c.psd z
  | succ j ih =>
    rw [sum_range_succ,base,add_mulVec,dotProduct_add,gram_apply]
    exact add_le_add ih le_rfl

private theorem feature_sum (c : Insertions n m l) (j : ℕ) (hj : j < l) (hj' : 0 < j)
    (z : Fin n → ℝ) :
    (∑ r ∈ range j, normSq (c.feature r *ᵥ (c.factorL j *ᵥ z))) ≤ c.κ j*normSq z := by
  let U := (c.stage j).middleFactor (j == 0)
  let v := U *ᵥ z
  let u := Slicing.Manuscript.MatrixDrop.root (R (c.base j)) *ᵥ v
  have he : c.factorL j *ᵥ z = Real.sqrt (c.κ j) • u := by
    rw [factorL,smul_mulVec,← mulVec_mulVec]
    simp only [Stage.leftFactor,beq_iff_eq,hj'.ne',ite_false]
    rfl
  have hh : u ⬝ᵥ (1+c.base j) *ᵥ u = normSq v := by
    unfold u
    rw [dotProduct_comm,← dotProduct_transpose_mulVec,root_transpose,mulVec_mulVec,
      mulVec_mulVec,root_sandwich (c.base_psd j),one_mulVec]
    rfl
  have h₁ : normSq (Uᵀ *ᵥ v) ≤ normSq v := ((c.stage j).contraction (j == 0)).bound v
  have h₂ := normSq_cross (Uᵀ *ᵥ v) z
  rw [dotProduct_comm,dotProduct_transpose_mulVec] at h₂
  change 2*normSq v ≤ _ at h₂
  rw [add_mulVec,dotProduct_add,one_mulVec] at hh
  simp only [he,mulVec_smul,normSq_smul,Real.sq_sqrt (c.pos j hj).le,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (c.pos j hj).le
  refine (base_sum c j u).trans ?_
  change normSq u + _ = _ at hh
  linarith only [hh,h₁,h₂,normSq_nn u]

def activePrice (o : OrderData N n k) (final : Bool) (r : ℕ) (i : Fin k) (ρ : ℝ) : Prop :=
  (o.centralAt i r ∧ ρ = o.centralPrice) ∨
  (o.extraAt final i r ∧ ρ = o.copyPrice (r,true,i))

theorem active_frame (b : Fin 2) {j : ℕ} (hj : j < o.terminalStage+1) (hj' : 0 < j)
    (ha : o.Agrees K s) (hs : S ⊆ o.recent) (hu : S ⊆ s.q.ordinary) (hI : S ⊆ I)
    (ht : ∀ i ∈ S, 0 < s.target i) (hP : 0 ≤ P)
    (hrow : ∀ i ∈ S, ∃ r < j, ∃ ρ, 0 < ρ ∧ activePrice o final r i ρ ∧
      (s.target i/root w i)^2*ρ ≤ P) (z : Fin n → ℝ) :
    (∑ i ∈ S, (((regularRows w I * (d.ambient hD K final b).factorL j) *ᵥ z) i)^2) ≤
       P*stageCap o D j*normSq z := by
  let c := d.ambient hD K final b
  let x := c.factorL j *ᵥ z
  let y := fun r => c.feature r *ᵥ x
  let f (r : ℕ) (i : Fin k) :=
    (y r (Fin.natAdd k (Fin.castAdd k i)))^2+(y r (Fin.natAdd k (Fin.natAdd k i)))^2
  have hn (r : ℕ) (i : Fin k) : 0 ≤ f r i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hf (r : ℕ) : ∑ i ∈ S, f r i ≤ normSq (y r) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hn r i)).trans ?_
    rw [normSq,dotProduct,Fin.sum_univ_add,Fin.sum_univ_add]
    simp only [f,sum_add_distrib,sq]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [mul_assoc]
  have hbound := (sum_le_sum (s:=range j) (fun r _ => hf r)).trans (feature_sum c j hj hj' z)
  rw [sum_comm] at hbound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbound hP)
  rw [← mulVec_mulVec,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h₀ : regularRows w I i = (s.target i/root w i) • s.rows.c i := by
    have ht₀ := ht i hi
    have hr := root_pos w i
    funext u
    simp only [regularRows,Slicing.Manuscript.Fall.rows,of_apply,ite_eq_left (hI hi),
      Pi.smul_apply,smul_eq_mul,RowData.c,MaxInput.rows]
    field_simp
  obtain ⟨r,hr,ρ,hρ,he,hp⟩ := hrow i hi
  change (regularRows w I i ⬝ᵥ x)^2 ≤ _
  rw [h₀,smul_dotProduct,smul_eq_mul,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun p => f p i) (fun p _ => hn p i) (mem_range.mpr hr)) hP)
  have hw (v : Fin (k+(k+k))) (hv : insertionRows o final r v = atPrice (o.c i) ρ) :
      (s.target i/root w i)^2*(s.rows.c i ⬝ᵥ x)^2 ≤ P*(y r v)^2 := by
    rw [d.input_price hD b r ha (hs hi) (hu hi) hρ v hv x,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  rcases he with ⟨h,rfl⟩|⟨h,rfl⟩
  · refine (hw (Fin.natAdd k (Fin.castAdd k i)) ?_).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hP)
    funext u
    simp only [insertionRows,of_apply,Fin.append_right,Fin.append_left,ite_eq_left (And.intro (hs hi) h)]
  · refine (hw (Fin.natAdd k (Fin.natAdd k i)) ?_).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hP)
    funext u
    simp only [insertionRows,of_apply,Fin.append_right,ite_eq_left h]

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The pointwise price bounds for the three parts of (48). -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Real Slicing.Manuscript.MatrixDrop
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {o : OrderData N n k} {w : Move s.data} {c₁ : ℝ} {i : Fin k} {r : ℕ}
  {final : Bool}

def floorAt (s : MaxInput N n k ι) (o : OrderData N n k) (r : ℕ) (i : Fin k) :=
  piW (L N) (T N) s.c₁ (s.target i) (o.f i) *
    if o.upperRange i then exp (-√(o.qAt i r)/4)
    else exp (-T N/√(o.sPrime i))

private theorem by_floor {W B P : ℝ} (hh : W ≤ |w.g i|) (hp : 0 ≤ W)
    (hb : 0 ≤ B) (hm : s.target i ^ 2 * P ≤ B * W ^ 2) :
    (s.target i/root w i)^2 * P ≤ B := by
  have h : W ≤ root w i := hh.trans (le_sqrt_of_sq_le
    ((sq_abs _).trans_le (le_add_of_nonneg_right (sq_nonneg _))))
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos (root_pos w i))]
  exact hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp h _) hb)

theorem upper_frame_price (ha : 1/L N ≤ o.a) (hc : 0 < s.c₁)
    (ht : 0 < s.target i) (he : i ∈ o.extraRows final) (hu : o.upperRange i)
    (hh : floorAt s o r i ≤ |w.g i|) :
    (s.target i/root w i)^2*o.upperPrice i r ≤
      ((100/s.c₁)^2*exp (-√(o.qAt i r)/2))*(o.a*o.p) := by
  have hp := o.pp
  have hl := o.lp
  have ht' := o.tp
  have hR := zero_lt_one.trans_le (o.Rf_ge he)
  have hf := o.f_pos (o.mem_extraRows.mp he).2.1
  rw [floorAt,piW,ite_eq_left hu,ite_eq_left (show T N^50/L N ≤ o.f i from hu)] at hh
  have h₁ := o.ap
  refine by_floor hh (by positivity) (by positivity) ?_
  let q := √(o.qAt i r)
  have hq : exp (-q) = exp (-q/2) * exp (-q/4)^2 := by
    rw [sq,← exp_add,← exp_add]
    ring_nf
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ha hp.le) (by positivity)) (sq_nonneg _))
  rw [OrderData.upperPrice,show o.w i = o.f i*o.p from (div_mul_cancel₀ _ hp.ne').symm,
    hq,mul_pow,div_pow,div_pow,mul_pow,Real.sq_sqrt (show 0 ≤ o.f i*piR (L N) (T N) (o.f i)/T N from div_nonneg (mul_nonneg hf.le hR.le) ht'.le)]
  apply le_of_eq
  unfold q OrderData.Rf
  field_simp

theorem lower_frame_price (ha : 1/L N ≤ o.a) (hc : 0 < s.c₁)
    (ht : 0 < s.target i) (he : i ∈ o.extraRows final) (hu : ¬ o.upperRange i)
    (hh : floorAt s o r i ≤ |w.g i|) :
    (s.target i/root w i)^2*o.lowerPrice i ≤
      ((1/s.c₁)^2/T N^60)*(o.a*o.p) := by
  have hp := o.pp
  have hl := o.lp
  have ht' := o.tp
  have hS := Real.sqrt_pos.mpr (zero_lt_one.trans_le (o.sPrime_ge he))
  have hf := o.f_pos (o.mem_extraRows.mp he).2.1
  rw [floorAt,piW,ite_eq_right hu,ite_eq_right (show ¬ T N^50/L N ≤ o.f i from hu)] at hh
  have h₁ := o.ap
  refine by_floor hh (by positivity) (by positivity) ?_
  have hq : exp (-4*T N/√(o.sPrime i)) ≤ exp (-T N/√(o.sPrime i))^2 := by
    rw [sq,← exp_add,← add_div,Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (by linarith only [ht']) hS.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ha hp.le) (by positivity)) (sq_nonneg _))
  rw [OrderData.lowerPrice,show o.w i = o.f i*o.p from (div_mul_cancel₀ _ hp.ne').symm]
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq (by positivity)) (by positivity)) (sq_nonneg _)) ?_
  rw [mul_pow,div_pow,div_pow,mul_pow,Real.sq_sqrt hf.le]
  apply le_of_eq
  field_simp


theorem central_frame_price (ha : 1/L N ≤ o.a) (hm : o.M ≤ T N)
    (hc : 0 < s.c₁) (ht : s.c₁*s.target i ≤ |s.d.ell i|) (ht' : 0 < s.target i)
    (hf : w.fall s.q.ordinary i) (hr : r ∈ o.scales)
    (hz : w.Z i ≤ T N/OrderData.F r) :
    (s.target i/root w i)^2*o.centralPrice ≤
      ((2/s.c₁)^2/L N^6)*(o.a*o.p) := by
  have hscore : w.g i = s.d.ell i + s.d.v i ⬝ᵥ w.Dstar := w.g_eq _
  have he := abs_add_le (w.g i) (-(s.d.v i ⬝ᵥ w.Dstar))
  rw [hscore,add_neg_cancel_right,abs_neg,← hscore] at he
  have hf' : |w.g i| < |s.d.ell i|/2 := hf.2
  have ht₀ : s.target i ≤ (2/s.c₁)*|s.d.v i ⬝ᵥ w.Dstar| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [ht,he,hf']
  have hp := o.pp
  have hl := o.lp
  have hT := o.tp
  have hF := OrderData.F_pos r
  have hM := o.mp
  have hu : s.target i/root w i ≤ (2/s.c₁)*(T N^3*L N) := by
    refine (div_le_div_of_nonneg_right ht₀ (root_pos w i).le).trans ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine hz.trans ((div_le_div_of_nonneg_left hT.le (by positivity)
      (o.fend_lower.trans (o.mem_scales.mp hr))).trans ?_)
    rw [div_div_eq_mul_div,div_one]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm hl.le) hT.le) hT.le).trans_eq (by ring)
  have hw := pow_le_pow_left₀ (div_nonneg ht'.le (root_pos w i).le) hu 2
  refine (mul_le_mul_of_nonneg_right hw o.centralPrice_pos.le).trans ?_
  calc
    _ = ((2/s.c₁)^2/L N^6)*((T N^6/L N^2)*o.p) := by
      rw [OrderData.centralPrice]
      field_simp
    _ ≤ _ := by
      have h : T N^6 ≤ L N := (pow_le_pow_right₀ o.tg (by decide : (6:ℕ) ≤ 7)).trans
        (SignedFall.seventh o.ht o.hl)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right h (sq_nonneg _)).trans
        ((show L N/L N^2 = 1/L N by field_simp).trans_le ha)) hp.le
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The central, lower and upper frame estimates used in (48).
The parameter of an upper group is a lower bound on q for that group. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Real Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {D C μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {S : Finset (Fin k)} {i : Fin k} {r : ℕ} {final : Bool}

inductive Band43
  | central
  | lower
  | upper (q : ℝ)

namespace Band43

def coeff (s : MaxInput N n k ι) : Band43 → ℝ
  | central => (2/s.c₁)^2/L N^6
  | lower => (1/s.c₁)^2/T N^60
  | upper q => (100/s.c₁)^2*exp (-√q/2)

theorem coeff_nn (s : MaxInput N n k ι) (B : Band43) : 0 ≤ B.coeff s := by
  cases B <;> simp only [coeff] <;> positivity

def membership (w : Move s.data) (o : OrderData N n k) (final : Bool)
    (r : ℕ) (i : Fin k) : Band43 → Prop
  | central => OrderData.F r ≤ o.f i ∧ w.Z i < T N/OrderData.F r
  | lower => i ∈ o.extraRows final ∧ o.f i < OrderData.F r ∧ 1 ≤ o.qAt i r ∧
      ¬o.upperRange i ∧ floorAt s o r i ≤ |w.g i|
  | upper q => i ∈ o.extraRows final ∧ o.f i < OrderData.F r ∧ 1 ≤ o.qAt i r ∧
      o.upperRange i ∧ q ≤ o.qAt i r ∧ floorAt s o r i ≤ |w.g i|

theorem price (ha : 1/L N ≤ o.a) (hm : o.M ≤ T N)
    (hc : 0 < s.c₁) (ht : s.c₁*s.target i ≤ |s.d.ell i|) (ht' : 0 < s.target i)
    (hf : w.fall s.q.ordinary i) (hr : r ∈ o.intermediate)
    (B : Band43) (h : B.membership w o final r i) :
    ∃ t < r+1, ∃ ρ, 0 < ρ ∧ activePrice o final t i ρ ∧
      (s.target i/root w i)^2*ρ ≤ B.coeff s*(o.a*o.p) := by
  cases B with
  | central =>
    obtain ⟨h₁,h₂⟩ := h
    exact ⟨r,Nat.lt_succ_self _,o.centralPrice,o.centralPrice_pos,
      Or.inl ⟨Or.inl ⟨hr,h₁⟩,rfl⟩,central_frame_price ha hm hc ht ht' hf
        (o.mem_intermediate.mp hr).2 h₂.le⟩
  | lower =>
    obtain ⟨he,hl,hq,hu,hh⟩ := h
    obtain ⟨t,ht₀,_⟩ := o.lower_first hu he hr hl.le hq
    have ht₁ : t ≤ r := le_of_not_gt fun h =>
      hq.not_gt (((o.extraAt_lower hu).mp ht₀).2.2.2.2 r hr h)
    refine ⟨t,Nat.lt_succ_of_le ht₁,o.lowerPrice i,o.lowerPrice_pos he,
      Or.inr ⟨ht₀,?_⟩,lower_frame_price ha hc ht' he hu hh⟩
    simp [OrderData.copyPrice,hu]
  | upper q =>
    obtain ⟨he,hl,hq,hu,h₀,hh⟩ := h
    refine ⟨r,Nat.lt_succ_self _,o.upperPrice i r,o.upperPrice_pos he _,
      Or.inr ⟨(o.extraAt_upper hu).mpr ⟨hr,he,hl.le,hq⟩,by simp [OrderData.copyPrice,hu]⟩,?_⟩
    exact (upper_frame_price ha hc ht' he hu hh).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (sqrt_le_sqrt h₀))
          (by norm_num))) (sq_nonneg _)) (mul_pos o.ap o.pp).le)

theorem frame (d : Dyadic o) (hD : 1 < D) (final : Bool)
    (b : Fin 2) (hr : r ∈ o.intermediate) (ha : o.Agrees K s) (hm : o.M ≤ T N)
    (hmin : 1/L N ≤ o.a) (hrec : S ⊆ o.recent)
    (hrows : s.q.Rows s.rows s.c₁ C μ) (hf : ∀ i ∈ S, w.fall s.q.ordinary i)
    (B : Band43) (h : ∀ i ∈ S, B.membership w o final r i)
    (z : Fin n → ℝ) :
    (∑ i ∈ S, (((regularRows w (initialRows w) *
      (d.ambient hD K final b).factorL (r+1)) *ᵥ z) i)^2)
      ≤ B.coeff s*(o.a*o.p*stageCap o D (r+1))*normSq z := by
  have hu : S ⊆ s.q.ordinary := fun i hi => (hf i hi).1
  have hi : S ⊆ initialRows w :=
    fun i hi => mem_union_right _ (mem_filter.mpr ⟨hu hi,hf i hi⟩)
  have ht (i) (h : i ∈ S) := hrows.ordinary_target (hu h)
  have hm' : r+1 < o.terminalStage+1 := Nat.succ_lt_succ
    (Nat.lt_succ_of_le (mem_Icc.mp hr).2)
  rw [← mul_assoc (B.coeff s)]
  refine d.active_frame hD final b hm' (Nat.succ_pos _) ha hrec hu hi
    (fun i hi => (ht i hi).1) (mul_nonneg (coeff_nn _ _) (mul_pos o.ap o.pp).le) ?_ z
  intro i hi
  exact B.price hmin hm hrows.constants.1 (ht i hi).2 (ht i hi).1 (hf i hi) hr (h i hi)

end Band43
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The remaining scalar counts in (41) and (48).

For u < 1 the tests need only the cardinalities of the omitted lists
and of the central, lower and upper classes. The matrix inequalities
for all three parts are proved in Band43.frame. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Real Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {D C C₃₂ C' μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {i : Fin 3} {final : Bool}

structure RowCounts (w : Move s.data) (o : OrderData N n k) (final : Bool) (C' : ℝ) where
  t : ℕ
  O : ℕ → Finset (Fin k)
  bands : ℕ → Fin t → Band43
  rows : ℕ → Fin t → Finset (Fin k)
  cover : ∀ r ∈ o.intermediate, ∀ i ∈ initialRows w \ O r, ∃ z, i ∈ rows r z
  recent : ∀ r ∈ o.intermediate, ∀ z, rows r z ⊆ o.recent
  falling : ∀ r ∈ o.intermediate, ∀ z, ∀ i ∈ rows r z, w.fall s.q.ordinary i
  condition : ∀ r ∈ o.intermediate, ∀ z, ∀ i ∈ rows r z, (bands r z).membership w o final r i
  frame : ∀ r ∈ o.intermediate, ∑ z, (bands r z).coeff s ≤ C'
  total : (∑ r ∈ o.intermediate,
      ((O r).card + (∑ z, √((rows r z).card*(bands r z).coeff s))^2) / (L N*OrderData.F r))
      ≤ C'*(s.W w o/T N^2)

namespace RowCounts
variable (g : RowCounts w o final C') (hD : 1 < D)

def costAt (r : ℕ) :=
  ((g.O r).card:ℝ) + (∑ z, √((g.rows r z).card*(g.bands r z).coeff s))^2

def amount (j : ℕ) := if 2 ≤ j then g.costAt (j-1) else 0

include hD in
theorem total_cap :
    (∑ j ∈ range (o.terminalStage+1), g.amount j*(o.a*o.p*stageCap o D j)) ≤
      C'*fallSize w o D := by
  have hk : 0 < o.p := o.pp
  have ha := o.ap
  have hl := o.lp
  have hh := mul_le_mul_of_nonneg_right g.total (sq_nonneg (eta N D))
  rw [sum_mul,mul_assoc C',← size_eq_eta hD] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [← sum_filter_of_ne (p:=fun j => 2 ≤ j) (fun j _ h => by
    by_contra h'
    exact h (by simp [amount,h']))]
  refine sum_bij (fun j _ => j-1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter,mem_range,OrderData.terminalStage] at hj
    rw [OrderData.intermediate,mem_Icc]
    omega
  · intro j hj a ha he
    simp only [mem_filter,mem_range] at hj ha
    omega
  · intro r hr
    rw [OrderData.intermediate,mem_Icc] at hr
    refine ⟨r+1,?_,rfl⟩
    simp only [mem_filter,mem_range,OrderData.terminalStage]
    omega
  · intro j hj
    have hf := OrderData.F_pos (j-1)
    rw [amount,ite_eq_left (mem_filter.mp hj).2,stageCap,costAt]
    field_simp

def data (d : Dyadic o) (b : Fin 2) (hr : s.q.Rows s.rows s.c₁ C μ)
    (hl : s.late = true) (hprep : o.Prepared C) (hK : o.Agrees K s) (hpp : o.p = s.q.p)
    (hm : o.M ≤ T N) (hmin : 1/L N ≤ o.a) (hmax : o.a ≤ 1)
    (hs : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    (hC : (2/s.c₁)^2*(5*C+1) ≤ C') :
    d.OmissionData hD K final w (testRows w o 2) C' b 2 where
  count := g.t
  O j := if 2 ≤ j then g.O (j-1) else ∅
  r := g.amount
  card j _ := by
    rw [amount]
    split
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · simp
  total := g.total_cap hD
  groups j hj h := by
    have h₂ : 2 ≤ j := by
      by_contra! hx
      interval_cases j <;> contradiction
    have h₃ : j-1 ∈ o.intermediate := by
      rw [OrderData.terminalStage] at hj
      rw [OrderData.intermediate,mem_Icc]
      omega
    rw [ite_eq_left h₂,testRows,ite_eq_left rfl,amount,ite_eq_left h₂]
    refine ⟨g.rows (j-1),fun z => (g.bands (j-1) z).coeff s,
      fun _ => Band43.coeff_nn _ _,g.cover _ h₃,?_,g.frame _ h₃,le_add_of_nonneg_left
        (Nat.cast_nonneg _)⟩
    intro z x
    have hw := Band43.frame d hD final b h₃ hK hm hmin (g.recent _ h₃ z)
      hr (g.falling _ h₃ z) (g.bands (j-1) z) (g.condition _ h₃ z) x
    rw [show j-1+1=j by omega] at hw
    exact hw
  outside := d.nonfall_outside hD final b hr hl hprep hK hpp hmin hmax hs hC


/-- The same row counts work on both chains. Each collection uses the
appropriate complement in the estimate for the ordinary nonfalls. -/
def complete (d : Dyadic o) (hr : s.q.Rows s.rows s.c₁ C μ)
    (hl : s.late = true) (hp : 0 ≤ s.cp)
    (hprep : o.Prepared C) (hK : o.Agrees K s) (hpp : o.p = s.q.p)
    (hm : o.M ≤ T N) (ha : o.a = s.d.a) (hmin : 1/L N ≤ o.a) (hmax : o.a ≤ 1)
    (hs : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V))
    (hε : ∀ i ∈ s.q.ordinary, s.d.ε ≤ |s.d.ell i|/2)
    (h₀ : 1 ≤ C') (h₁ : 5*C₃₂ ≤ C') (hC : (2/s.c₁)^2*(5*C+1) ≤ C') :
    ∀ b i, d.OmissionData hD K final w (testRows w o i) C' b i := by
  intro b i
  by_cases hi : i = 2
  · subst i
    exact g.data hD d b hr hl hprep hK hpp hm hmin hmax hs hC
  · exact d.initial_data hD final hi b hr hl hp hprep hK hpp ha hmin hmax hs h32 hε h₀ h₁ hC

end RowCounts
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The size estimates for central falls and for rows below one level. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Real Slicing.Manuscript.MatrixDrop OrderData
open Slicing.Manuscript.Assign (Separated geometric_sum)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C A μ u : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {S : Finset (Fin k)} {i : Fin k} {r : ℕ}

theorem recip_sum (o : OrderData N n k) :
    (∑ r ∈ o.intermediate, 1/F r) ≤ 2*(o.M*L N*T N) := by
  have hs : Separated o.intermediate (fun r => 1/F r) 2 := by
    intro i hi j hj hij
    rcases F_separated _ i hi j hj hij with h|h
    · right
      rw [← mul_div_assoc,div_le_div_iff₀ (F_pos _) (F_pos _)]
      linarith only [h]
    · left
      rw [← mul_div_assoc,div_le_div_iff₀ (F_pos _) (F_pos _)]
      linarith only [h]
  have hm := o.mp
  have ht := o.tp
  have hl := o.lp
  have hu (r) (hr : r ∈ o.intermediate) : 1/F r ≤ o.M*L N*T N := by
    have h := o.fend_lower.trans (o.mem_scales.mp (o.mem_intermediate.mp hr).2)
    exact (one_div_le_one_div_of_le (by positivity) h).trans_eq (one_div_one_div _)
  exact (geometric_sum hs (by norm_num) (by positivity)
    (fun r _ => (one_div_pos.mpr (F_pos r)).le) hu).trans_eq (by ring)

theorem fall_count_of_frame (hr : s.q.Rows s.rows s.c₁ C μ)
    (hf : ∀ i ∈ S, w.fall s.q.ordinary i)
    (hb : (∑ i ∈ S, (s.rows.c i ⬝ᵥ w.Dstar)^2) ≤ A) :
    (S.card:ℝ) ≤ (2/s.c₁)^2*A := by
  have hc := hr.constants.1
  have h (i : Fin k) (hi : i ∈ S) : (s.c₁/2)^2 ≤ (s.rows.c i ⬝ᵥ w.Dstar)^2 := by
    obtain ⟨ho,hf'⟩ := hf i hi
    have ht : 0 < s.target i := (hr.ordinary_target ho).1
    have hgap : s.c₁*s.target i ≤ |s.d.ell i| := (hr.ordinary_target ho).2
    have hs : w.g i = s.d.ell i + s.d.v i ⬝ᵥ w.Dstar := w.g_eq _
    have hd := abs_add_le (w.g i) (-(s.d.v i ⬝ᵥ w.Dstar))
    rw [hs,add_neg_cancel_right,abs_neg,← hs] at hd
    have he : s.rows.c i ⬝ᵥ w.Dstar = s.d.v i ⬝ᵥ w.Dstar / s.target i := by
      simp only [RowData.c,MaxInput.rows,dotProduct,div_mul_eq_mul_div,← sum_div]
    rw [he,← sq_abs (_ / s.target _)]
    apply pow_le_pow_left₀ (by positivity)
    rw [abs_div,abs_of_pos ht,le_div_iff₀ ht]
    change |w.g i| < |s.d.ell i|/2 at hf'
    linarith only [hgap,hf',hd]
  have hh := (sum_le_sum h).trans hb
  rw [sum_const,nsmul_eq_mul] at hh
  exact le_trans (le_of_eq (by field_simp))
    (mul_le_mul_of_nonneg_left hh (sq_nonneg (2/s.c₁)))

theorem central_many (h32 : FallMoments.Tail w.Z (L N^3) A)
    (hm : o.M ≤ T N) (hr : r ∈ o.intermediate)
    (hs : ∀ i ∈ S, T N/F r ≤ w.Z i) :
    (S.card:ℝ) ≤ 2*A*F r/T N := by
  have ht := o.tp
  have hl := o.lp
  have hM := o.mp
  have hf := F_pos r
  have h₁ : 1 ≤ T N/F r := (one_le_div hf).mpr ((F_le_one _).trans o.tg)
  have h₂ : T N/F r ≤ L N^3 := by
    refine (div_le_div_of_nonneg_left ht.le (by positivity)
      (o.fend_lower.trans (o.mem_scales.mp (o.mem_intermediate.mp hr).2))).trans ?_
    rw [div_div_eq_mul_div,div_one]
    have h : T N^3 ≤ L N := s.q.hcube
    calc
      _ ≤ T N*(T N*L N*T N) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hl.le) ht.le) ht.le
      _ = T N^3*L N := by ring
      _ ≤ L N*L N := mul_le_mul_of_nonneg_right h hl.le
      _ ≤ L N^3 := by rw [← sq]; exact pow_le_pow_right₀ o.hl (by decide)
  have hh := h32.restrict S h₁ h₂
  have hi (i) (hi : i ∈ S) :
      1/2 ≤ log (1+(w.Z i)^2/(T N/F r)^2) :=
    (by linarith only [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans
      (Real.log_le_log (by norm_num) (by
        have h := (one_le_div (sq_pos_of_pos (zero_lt_one.trans_le h₁))).mpr
          (pow_le_pow_left₀ (zero_le_one.trans h₁) (hs i hi) 2)
        linarith only [h]))
  have h := (sum_le_sum hi).trans hh
  rw [sum_const,nsmul_eq_mul,div_div_eq_mul_div] at h
  rw [show 2*A*F r/T N = 2*(A*F r/T N) by ring]
  linarith only [h]

theorem old_many (hr : s.q.Rows s.rows s.c₁ C μ)
    (hl : s.late = true) (hs : S ⊆ s.q.oldRows)
    (hf : ∀ i ∈ S, w.fall s.q.ordinary i) :
    (S.card:ℝ) ≤ (2/s.c₁)^2*(C*w.E/L N^20) := by
  apply fall_count_of_frame hr hf
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sq_nonneg _)).trans
    ((hr.old_frame (s.late_iff.mp hl) w.Dstar).trans_eq ?_)
  change _ = C*(s.d.p*∑ i, w.Dstar i^2)/L N^20
  rw [s.hp]
  ring

theorem below_many (hr : s.q.Rows s.rows s.c₁ C μ)
    (hp : o.p = s.q.p) (hprep : o.Prepared C) (ha : o.Agrees K s)
    (hu : 1/(o.M*L N*T N) ≤ u) (hu' : u ≤ 1)
    (hs : S ⊆ o.recent) (hf : ∀ i ∈ S, w.fall s.q.ordinary i)
    (hb : ∀ i ∈ S, o.f i < u) :
    (S.card:ℝ) ≤ (2/s.c₁)^2*(4*C*u*w.E) := by
  apply fall_count_of_frame hr hf
  let z := fun i => if i ∈ K then w.Dstar i else 0
  have hz : ∑ i, z i^2 ≤ ∑ i, w.Dstar i^2 :=
    sum_le_sum fun i _ => by by_cases hi : i ∈ K <;> simp [z,hi,sq_nonneg]
  have he (j : Fin k) (hj : j ∈ S) : s.rows.c j ⬝ᵥ w.Dstar = ∑ i, o.c j i*z i := by
    rw [← ha j (hs hj) (hf j hj).1,dotProduct]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ K <;> simp [z,OrderData.restrict,hi]
  have hi : S ⊆ o.recent.filter fun j => o.f j < u :=
    fun j hj => mem_filter.mpr ⟨hs hj,hb j hj⟩
  have hC := hprep.pos
  have hp' := o.pp
  have hu₀ := (one_div_pos.mpr (mul_pos (mul_pos o.mp o.lp) o.tp)).trans_le hu
  rw [sum_congr rfl (fun j hj => congrArg (fun t : ℝ => t^2) (he j hj))]
  refine (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sq_nonneg _)).trans
    ((hprep.light _ hu hu' z).trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq ?_))
  change _ = 4*C*u*(s.d.p*∑ i, w.Dstar i^2)
  rw [s.hp,hp]
  ring

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The central part of the scalar count in (41) and (48).
The estimates are uniform over each choice of remaining lower groups. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real OrderData
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C C₃₂ μ : ℝ} {w : Move s.data} {r : ℕ}

def centralPart (w : Move s.data) (o : OrderData N n k) (r : ℕ) :=
  o.recent.filter fun i => w.fall s.q.ordinary i ∧ F r ≤ o.f i ∧ w.Z i < T N/F r

def centralDrop (w : Move s.data) (o : OrderData N n k) (r : ℕ) :=
  o.recent.filter fun i => w.fall s.q.ordinary i ∧ F r ≤ o.f i ∧ T N/F r ≤ w.Z i

def belowPart (w : Move s.data) (o : OrderData N n k) (r : ℕ) :=
  o.recent.filter fun i => w.fall s.q.ordinary i ∧ o.f i < F r

def oldPart (w : Move s.data) := s.q.oldRows.filter (w.fall s.q.ordinary)

def commonDrop (w : Move s.data) (o : OrderData N n k) (r : ℕ) :=
  (s.q.exceptional ∪ oldPart w) ∪ centralDrop w o r

theorem common_cover (hs : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows) {j : Fin k}
    (hj : j ∈ initialRows w \ commonDrop w o r) :
    j ∈ centralPart w o r ∨ j ∈ belowPart w o r := by
  obtain ⟨hi,hh⟩ := mem_sdiff.mp hj
  obtain ⟨ho,hf⟩ := mem_filter.mp ((mem_union.mp hi).resolve_left fun h =>
    hh (mem_union_left _ (mem_union_left _ h)))
  have hr := (mem_union.mp (hs ho)).resolve_right fun h =>
    hh (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,hf⟩)))
  rcases le_or_gt (F r) (o.f j) with h|h
  · exact Or.inl (mem_filter.mpr ⟨hr,hf,h,lt_of_not_ge fun hz =>
      hh (mem_union_right _ (mem_filter.mpr ⟨hr,hf,h,hz⟩))⟩)
  exact Or.inr (mem_filter.mpr ⟨hr,hf,h⟩)

theorem common_count (hr : s.q.Rows s.rows s.c₁ C μ) (hl : s.late = true)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V))
    (hm : o.M ≤ T N) (h : r ∈ o.intermediate) :
    ((commonDrop w o r).card:ℝ) ≤ (s.d.E.card:ℝ) + (2/s.c₁)^2*(C*w.E/L N^20)
      + 2*(C₃₂*w.V)*F r/T N := by
  rw [commonDrop,s.hE]
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  refine add_le_add ?_ (central_many h32 hm h (fun i hi => (mem_filter.mp hi).2.2.2))
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  exact add_le_add le_rfl (old_many hr hl (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2))

theorem constant_sum (o : OrderData N n k) {b : ℝ} (hb : 0 ≤ b) :
    (∑ r ∈ o.intermediate, b/(L N*F r)) ≤ 2*(o.M*T N)*b := by
  have hp := o.lp
  have h := mul_le_mul_of_nonneg_left (recip_sum o) (show 0 ≤ b/L N by positivity)
  rw [mul_sum] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq (by field_simp))
  exact sum_congr rfl fun r _ => by ring

theorem level_sum (o : OrderData N n k) (hm : o.M ≤ T N) {b : ℝ} (hb : 0 ≤ b) :
    (∑ r ∈ o.intermediate, b*F r/(L N*F r)) ≤ 5*T N*(b/L N) := by
  have hp := o.lp
  have hi : o.intermediate ⊆ o.scales := fun r hr => (o.mem_intermediate.mp hr).2
  have hu := (Nat.cast_le.mpr (card_le_card hi)).trans (o.scale_count hm)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ b/L N))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun r _ => by
    have := F_pos r
    field_simp

theorem size_parts (w : Move s.data) (o : OrderData N n k) (hl : s.late = true)
    (hp : 0 ≤ s.cp) (ha : o.a = s.d.a) (hmin : 1/L N ≤ o.a) :
    w.E ≤ w.V ∧ o.a*w.V ≤ s.W w o/T N^2 ∧
      w.V/L N ≤ s.W w o/T N^2 ∧ T N*s.d.E.card ≤ s.W w o/T N^2 ∧
      s.Pi w.z ≤ s.W w o/T N^2 := by
  have ht := o.tp
  have hL := o.lp
  have ha₀ := o.ap
  have he : w.E ≤ w.V := (le_add_of_nonneg_left s.q.bn).trans
    (le_add_of_nonneg_right (div_nonneg w.star_nn (show 0 ≤ s.data.d.a from ha ▸ o.ap.le)))
  have hv := w.energy_nn.trans he
  have hPi := s.Pi_nn (ha ▸ ha₀.le) hp w.z
  have hW : o.a*w.V+s.Pi w.z+T N*s.d.E.card ≤ s.W w o/T N^2 := by
    rw [MaxInput.W,MaxInput.Qs,MaxInput.Hs,hl,ite_eq_left rfl,ite_eq_left rfl,← ha,
      le_div_iff₀' (sq_pos_of_pos ht)]
    have hH : 0 ≤ o.H := (Nat.cast_nonneg _).trans o.H_ge_card
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (div_nonneg hH hL.le)) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg ht.le o.Q_nn))
  have hh := show 0 ≤ T N*s.d.E.card by positivity
  have ha₁ := ((le_add_of_nonneg_right hPi).trans (le_add_of_nonneg_right hh)).trans hW
  exact ⟨he,ha₁,((show w.V/L N = (1/L N)*w.V by ring).trans_le
    (mul_le_mul_of_nonneg_right hmin hv)).trans ha₁,
    (le_add_of_nonneg_left (add_nonneg (mul_nonneg ha₀.le hv) hPi)).trans hW,
    ((le_add_of_nonneg_left (mul_nonneg ha₀.le hv)).trans
      (le_add_of_nonneg_right hh)).trans hW⟩

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The weighted sums of exceptional, old and central contributions. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real OrderData
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C C₃₂ μ R : ℝ} {w : Move s.data} {r : ℕ}

private theorem small_constant (o : OrderData N n k) (hm : o.M ≤ T N)
    (p : ℕ) (hp : 2 ≤ p) {X V : ℝ} (hx : 0 ≤ X) (hv : 0 ≤ V) :
    (∑ r ∈ o.intermediate, (X*V/L N^p)/(L N*F r)) ≤ 2*X*(V/L N) := by
  have hL := o.lp
  have ht := o.tp
  have hh : o.M*T N ≤ L N := (mul_le_mul_of_nonneg_right hm ht.le).trans
    ((sq _).symm.trans_le o.sq_le_L)
  refine (constant_sum o (by positivity : 0 ≤ X*V/L N^p)).trans ?_
  calc
    _ ≤ 2*L N*(X*V/L N^2) := mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num))
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ o.hl hp)) (by positivity) (by positivity)
    _ = _ := by field_simp

def coreConst (s : MaxInput N n k ι) (o : OrderData N n k) (C C₃₂ : ℝ) :=
  2*o.M + 2*((2/s.c₁)^2*C) + 10*C₃₂

theorem common_weight (hr : s.q.Rows s.rows s.c₁ C μ) (hl : s.late = true)
    (hp : 0 ≤ s.cp) (ha : o.a = s.d.a) (hmin : 1/L N ≤ o.a)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V)) (hc : 0 ≤ C₃₂)
    (hm : o.M ≤ T N) :
    (∑ r ∈ o.intermediate, ((commonDrop w o r).card:ℝ)/(L N*F r))
      ≤ coreConst s o C C₃₂ * (s.W w o/T N^2) := by
  obtain ⟨he,_,hv,hh,_⟩ := size_parts w o hl hp ha hmin
  have hE := w.energy_nn
  have hV := hE.trans he
  have hL := o.lp
  have ht := o.tp
  have hC := hr.constants.2
  have hM := o.mp
  have h₁ := (constant_sum o (Nat.cast_nonneg s.d.E.card)).trans
    ((show 2*(o.M*T N)*(s.d.E.card:ℝ) = 2*o.M*(T N*s.d.E.card) by ring).trans_le
      (mul_le_mul_of_nonneg_left hh (by positivity)))
  have h₂ := (small_constant o hm 20 (by decide)
    (by positivity : 0 ≤ (2/s.c₁)^2*C) hE).trans
    (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right he hL.le).trans hv) (by positivity))
  have h₃ := (level_sum o hm (by positivity : 0 ≤ 2*(C₃₂*w.V)/T N)).trans
    ((show 5*T N*(2*(C₃₂*w.V)/T N/L N) = 10*C₃₂*(w.V/L N) by field_simp; ring).trans_le
      (mul_le_mul_of_nonneg_left hv (by positivity)))
  rw [coreConst,add_mul,add_mul]
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro r hr'
  have hf := F_pos r
  exact (div_le_div_of_nonneg_right (common_count hr hl h32 hm hr')
    (mul_nonneg hL.le hf.le)).trans_eq (by ring)

def centerConst (s : MaxInput N n k ι) (C₃₂ : ℝ) := 10*C₃₂*(2/s.c₁)^2

theorem central_weight (hl : s.late = true)
    (hp : 0 ≤ s.cp) (ha : o.a = s.d.a) (hmin : 1/L N ≤ o.a)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V)) (hc : 0 ≤ C₃₂)
    (hm : o.M ≤ T N) (hε : ∀ i ∈ s.q.ordinary, s.d.ε ≤ |s.d.ell i|/2) :
    (∑ r ∈ o.intermediate, ((centralPart w o r).card*Band43.central.coeff s)/(L N*F r))
      ≤ centerConst s C₃₂ * (s.W w o/T N^2) := by
  obtain ⟨he,_,hv,_⟩ := size_parts w o hl hp ha hmin
  have hL := o.lp
  have h := small_constant o hm 6 (by decide)
    (by positivity : 0 ≤ 5*C₃₂*(2/s.c₁)^2) (w.energy_nn.trans he)
  refine le_trans ?_ (h.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_))
  · refine sum_le_sum fun r _ => ?_
    have hs : centralPart w o r ⊆ s.q.ordinary.filter (w.fall s.q.ordinary) := by
      intro i hi
      have h₁ := (mem_filter.mp hi).2.1
      exact mem_filter.mpr ⟨h₁.1,h₁⟩
    have h₂ := (Nat.cast_le.mpr (card_le_card hs)).trans (all_falls_bound h32 hε)
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h₂ (Band43.coeff_nn s .central)).trans_eq
        (by rw [Band43.coeff]; ring)) (mul_nonneg hL.le (F_pos _).le)
  · unfold centerConst
    ring

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The small-ratio omissions and the lower part of (48). -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real OrderData
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {S : Finset (Fin k)} {r : ℕ}

def belowConst (s : MaxInput N n k ι) (C : ℝ) := (2/s.c₁)^2*(4*C)

theorem below_count (hr : s.q.Rows s.rows s.c₁ C μ)
    (hp : o.p = s.q.p) (hprep : o.Prepared C) (ha : o.Agrees K s)
    (h : r ∈ o.intermediate) (hs : S ⊆ belowPart w o r) :
    (S.card:ℝ) ≤ belowConst s C*w.E*F r := by
  refine (below_many hr hp hprep ha (o.fend_lower.trans (o.mem_scales.mp
    (o.mem_intermediate.mp h).2)) (F_le_one r)
    (fun i hi => (mem_filter.mp (hs hi)).1)
    (fun i hi => (mem_filter.mp (hs hi)).2.1)
    (fun i hi => (mem_filter.mp (hs hi)).2.2)).trans_eq ?_
  unfold belowConst
  ring

def tinyRows (w : Move s.data) (o : OrderData N n k) :=
  o.recent.filter fun i => w.fall s.q.ordinary i ∧ o.f i < 1/(L N*T N)

def smallDrop (w : Move s.data) (o : OrderData N n k) (final : Bool) (r : ℕ) :=
  if final then tinyRows w o else belowPart w o r

theorem small_weight (hr : s.q.Rows s.rows s.c₁ C μ)
    (hp : o.p = s.q.p) (hprep : o.Prepared C) (hK : o.Agrees K s)
    (hm : o.M ≤ T N) (hl : s.late = true)
    (hc : 0 ≤ s.cp) (ha : o.a = s.d.a) (hmin : 1/L N ≤ o.a)
    {final : Bool} (hfin : final = false → T N/L N ≤ o.a) :
    (∑ r ∈ o.intermediate, ((smallDrop w o final r).card:ℝ)/(L N*F r))
      ≤ 5*o.M*belowConst s C * (s.W w o/T N^2) := by
  obtain ⟨he,ha₀,hv,_⟩ := size_parts w o hl hc ha hmin
  have hL := o.lp
  have ht := o.tp
  have hM := o.mp
  have hE := w.energy_nn
  have hV := hE.trans he
  have hB : 0 ≤ belowConst s C := by have := hprep.pos; unfold belowConst; positivity
  have hW := (div_nonneg hV hL.le).trans hv
  cases final with
  | false =>
    have hb := level_sum o hm (mul_nonneg hB hE)
    refine le_trans ?_ (hb.trans ?_)
    · refine sum_le_sum fun r h => ?_
      exact div_le_div_of_nonneg_right (below_count (w:=w) hr hp hprep hK h Subset.rfl)
        (mul_nonneg hL.le (F_pos r).le)
    have h := (mul_le_mul (hfin rfl) he hE o.ap.le).trans ha₀
    exact (show 5*T N*(belowConst s C*w.E/L N) =
        5*belowConst s C*(T N/L N*w.E) by ring).trans_le
      (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 5) o.hm) hB) h
        (by positivity) (by positivity))
  | true =>
    have hu : 1/(o.M*L N*T N) ≤ 1/(L N*T N) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hL.le o.hm) ht.le)
    have hu' : 1/(L N*T N) ≤ 1 := div_le_self zero_le_one
      (one_le_mul_of_one_le_of_one_le o.hl o.tg)
    have hh := below_many hr hp hprep hK hu hu' (S:=tinyRows w o) (filter_subset _ _)
      (fun i hi => (mem_filter.mp hi).2.1) (fun i hi => (mem_filter.mp hi).2.2)
    refine (constant_sum o (Nat.cast_nonneg (α:=ℝ) (tinyRows w o).card)).trans
      ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_)
    have h := (div_le_div_of_nonneg_right he hL.le).trans hv
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ 2*o.M*belowConst s C) |>.trans ?_)
    · unfold belowConst
      field_simp
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) hM.le) hB) hW

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. Both logarithmic projection tests outside the final range.
Below the preceding threshold u all falls are omitted. The only
remaining group consists of central falls with Z < T/u. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real OrderData
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {D C C₃₂ C' γ μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {a : Fin k → ℝ}

def beforeConst (s : MaxInput N n k ι) (o : OrderData N n k) (C C₃₂ : ℝ) :=
  coreConst s o C C₃₂ + 5*o.M*belowConst s C + centerConst s C₃₂

variable (hr : s.q.Rows s.rows s.c₁ C μ)
    (hp : o.p = s.q.p) (hprep : o.Prepared C) (hK : o.Agrees K s)
    (hm : o.M ≤ T N) (hl : s.late = true)
    (hc : 0 ≤ s.cp) (ha : o.a = s.d.a) (hmin : 1/L N ≤ o.a)
    (hfin : T N/L N ≤ o.a) (hs : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V)) (h₀ : 0 ≤ C₃₂)
    (hε : ∀ i ∈ s.q.ordinary, s.d.ε ≤ |s.d.ell i|/2)
    (hC : (2/s.c₁)^2*(5*C+1) ≤ C') (h₁ : beforeConst s o C C₃₂ ≤ C')

def beforeCounts : RowCounts w o false C' where
  t := 1
  O r := commonDrop w o r ∪ belowPart w o r
  bands _ _ := .central
  rows r _ := centralPart w o r
  cover := by
    intro r _ i hi
    obtain ⟨h,h'⟩ := mem_sdiff.mp hi
    rw [mem_union,not_or] at h'
    exact ⟨0,(common_cover hs (r:=r) (w:=w) (j:=i)
      (mem_sdiff.mpr ⟨h,h'.1⟩)).resolve_right h'.2⟩
  recent _ _ _ := filter_subset _ _
  falling _ _ _ _ h := (mem_filter.mp h).2.1
  condition _ _ _ _ h := (mem_filter.mp h).2.2
  frame := by
    intro r _
    rw [Fin.sum_univ_one,Band43.coeff]
    have hpos := hprep.pos
    exact (div_le_self (sq_nonneg _) (one_le_pow₀ o.hl)).trans
      ((le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hpos])).trans hC)
  total := by
    have hA := common_weight hr hl hc ha hmin h32 h₀ hm
    have hB := small_weight (w:=w) hr hp hprep hK hm hl hc ha hmin (final:=false) (fun _ => hfin)
    have hD := central_weight hl hc ha hmin h32 h₀ hm hε
    have hW : 0 ≤ s.W w o/T N^2 := (mul_nonneg o.tp.le (Nat.cast_nonneg _)).trans
      (size_parts w o hl hc ha hmin).2.2.2.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ hW)
    rw [beforeConst,add_mul,add_mul]
    refine le_trans ?_ (add_le_add (add_le_add hA hB) hD)
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    rw [Fin.sum_univ_one,Real.sq_sqrt
      (mul_nonneg (Nat.cast_nonneg _) (Band43.coeff_nn _ _)),
      ← add_div,← add_div]
    refine div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) (mul_nonneg o.lp.le (F_pos _).le)
    exact_mod_cast card_union_le (commonDrop w o r) (belowPart w o r)


def beforeData (d : Dyadic o) (hD : 1 < D) (hmax : o.a ≤ 1)
    (h₀' : 1 ≤ C') (h₁' : 5*C₃₂ ≤ C') :
    ∀ b i, d.OmissionData hD K false w (testRows w o i) C' b i :=
  (beforeCounts hr hp hprep hK hm hl hc ha hmin hfin hs h32 h₀ hε hC h₁).complete
    hD d hr hl hc hprep hK hp hm ha hmin hmax hs h32 hε h₀' h₁' hC

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (41). Reciprocal weights of dyadic age intervals. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real OrderData
open Slicing.Manuscript.Assign (Separated geometric_sum)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {j : Fin k} {b r : ℕ}

def ages (o : OrderData N n k) := ({o with plateau := false}.scales).filter
  fun b => 1/(L N*T N) ≤ F b

theorem mem_ages (o : OrderData N n k) : b ∈ ages o ↔ 1/(L N*T N) ≤ F b := by
  rw [ages,mem_filter,OrderData.mem_scales]
  refine and_iff_right_of_imp fun h => le_trans ?_ h
  change 1/(o.M*L N*T N) ≤ _
  exact one_div_le_one_div_of_le (mul_pos o.lp o.tp)
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left o.lp.le o.hm) o.tp.le)

def ageWeight (N b : ℕ) :=
  2/√(T N*((b:ℝ)+1)) + 2/(L N*T N*F b)^(1/204:ℝ)

def ageConst : ℝ := 12 + 2*((2:ℝ)^(1/204:ℝ)/((2:ℝ)^(1/204:ℝ)-1))

theorem ageWeight_nn (o : OrderData N n k) (b : ℕ) : 0 ≤ ageWeight N b := by
  have := F_pos b
  have := o.lp
  have := o.tp
  unfold ageWeight
  positivity

private theorem upper_sum (o : OrderData N n k) (hm : o.M ≤ T N) :
    (∑ b ∈ ages o, 2/√(T N*((b:ℝ)+1))) ≤ 12 := by
  let u := {o with plateau := false}
  have h := u.scale_count hm
  rw [scales,card_range] at h
  have ht := o.tp
  have hh (b : ℕ) : 2/√(T N*((b:ℝ)+1)) ≤ 4/√(T N)*(√↑(b+1)-√(b:ℝ)) := by
    have hm : √(b:ℝ) ≤ √((b:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have hn : 0 ≤ (√((b:ℝ)+1)-√(b:ℝ))*(√((b:ℝ)+1)-√(b:ℝ)) := mul_self_nonneg _
    rw [Nat.cast_succ,Real.sqrt_mul ht.le]
    field_simp
    nlinarith only [hn,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) b),
      Real.sq_sqrt (by positivity : 0 ≤ (b:ℝ)+1)]
  refine (sum_le_sum_of_subset_of_nonneg (show ages o ⊆ range (u.lastScale+1) from
    filter_subset _ _) (fun _ _ _ => by positivity)).trans ((sum_le_sum (fun b _ => hh b)).trans ?_)
  rw [← mul_sum,sum_range_sub (fun i => √(i:ℝ)),Nat.cast_zero,sqrt_zero,sub_zero]
  have hl : √(↑(u.lastScale+1)) ≤ 3*√(T N) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, h.trans ?_⟩
    rw [mul_pow,sq_sqrt ht.le]
    linarith
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4/√(T N))).trans_eq ?_
  field_simp
  ring

private theorem lower_sum (o : OrderData N n k) :
    (∑ b ∈ ages o, 2/(L N*T N*F b)^(1/204:ℝ)) ≤
      2*((2:ℝ)^(1/204:ℝ)/((2:ℝ)^(1/204:ℝ)-1)) := by
  let f := fun b => L N*T N*F b
  let p : ℝ := 1/204
  have hf (i) : 0 < f i := mul_pos (mul_pos o.lp o.tp) (F_pos _)
  have hp : 0 < p := by unfold p; norm_num
  have hb (i j) (h : 2*F i ≤ F j) : 2^p*(2/(f j)^p) ≤ 2/(f i)^p := by
    have h₀ : 2*f i ≤ f j :=
      (show 2*f i = L N*T N*(2*F i) by unfold f; ring).trans_le
        (mul_le_mul_of_nonneg_left h (mul_pos o.lp o.tp).le)
    have h₁ := Real.rpow_le_rpow (mul_nonneg (by norm_num) (hf i).le) h₀ hp.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hf i).le] at h₁
    rw [← mul_div_assoc,div_le_div_iff₀ (Real.rpow_pos_of_pos (hf _) _)
      (Real.rpow_pos_of_pos (hf _) _)]
    linarith only [h₁]
  have hs : Separated (ages o) (fun i => 2/(f i)^p) ((2:ℝ)^p) := by
    intro i hi j hj hij
    rcases F_separated _ i hi j hj hij with h|h
    · exact Or.inr (hb i j h)
    exact Or.inl (hb j i h)
  refine (geometric_sum hs (Real.one_lt_rpow (by norm_num) hp)
    (by norm_num : (0:ℝ) ≤ 2) (fun i _ => div_nonneg (by norm_num)
      (Real.rpow_nonneg (hf _).le _)) (fun i hi => ?_)).trans_eq (mul_comm _ _)
  exact div_le_self (by norm_num) (Real.one_le_rpow
    ((div_le_iff₀' (mul_pos o.lp o.tp)).mp ((mem_ages o).mp hi)) hp.le)

theorem ages_sum (o : OrderData N n k) (hm : o.M ≤ T N) :
    (∑ b ∈ ages o, ageWeight N b) ≤ ageConst := by
  unfold ageWeight
  rw [sum_add_distrib]
  exact add_le_add (upper_sum o hm) (lower_sum o)

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (41). The sum of 1/(Rf f) over the actual falling rows. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real OrderData
open Slicing.Manuscript.Assign (Separated geometric_sum)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C μ : ℝ} {K : Finset (Fin n)} {w : Move s.data}
    {j : Fin k} {b r : ℕ}

theorem age_le (hj : j ∈ o.extraRows true) (hb : F b/2 < o.f j) (hb' : o.f j ≤ F b) :
    1/o.Rf j ≤ ageWeight N b := by
  have h₀ := o.mem_extraRows.mp hj
  have hf := o.f_pos h₀.2.1
  have ht := o.tp
  have hl := o.lp
  have hF := F_pos b
  have hπ := zero_lt_one.trans_le (piH_ge (o.f j))
  rw [ageWeight,Rf,piR]
  split
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hl₁ : (b:ℝ) ≤ logb 2 (1/o.f j) := by
      rw [Real.logb,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)),
        ← Real.log_pow,Real.log_le_log_iff (by positivity) (by positivity),
        le_div_iff₀ hf,mul_comm,← le_div_iff₀ (by positivity)]
      simpa only [F,div_pow,one_pow] using hb'
    have hu : (b:ℝ)+1 ≤ 4*piH (o.f j) := by
      linarith only [hπ,hl₁,(piH_spec hf h₀.2.2.2).2]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow,sq_sqrt (by positivity)]
                             linarith only [mul_le_mul_of_nonneg_left hu ht.le]⟩
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hl₀ : L N*T N*F b ≤ 2*(L N*T N*o.f j) := by
    linarith only [mul_le_mul_of_nonneg_left hb.le (mul_pos hl ht).le]
  refine (Real.rpow_le_rpow (by positivity) hl₀ (by norm_num : (0:ℝ) ≤ 1/204)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)

def extraFalls (w : Move s.data) (o : OrderData N n k) :=
  (o.extraRows true).filter (w.fall s.q.ordinary)

theorem age_amount (hr : s.q.Rows s.rows s.c₁ C μ)
    (hp : o.p = s.q.p) (hprep : o.Prepared C) (ha : o.Agrees K s)
    (hm : o.M ≤ T N) :
    (∑ j ∈ extraFalls w o, 1/(o.Rf j*o.f j)) ≤ 4*ageConst*belowConst s C*w.E := by
  have hb (j) (hj : j ∈ extraFalls w o) : ∃ b, F b/2 < o.f j ∧ o.f j ≤ F b := by
    have h₀ := o.mem_extraRows.mp (mem_filter.mp hj).1
    exact (F_unique (o.f_pos h₀.2.1) h₀.2.2.2.le).exists
  choose! g hg hg' using hb
  have hs (j) (hj : j ∈ extraFalls w o) : g j ∈ ages o :=
    (mem_ages o).mpr ((o.mem_extraRows.mp (mem_filter.mp hj).1).2.2.1.trans (hg' j hj))
  have ht := o.tp
  have hl := o.lp
  have hC := hprep.pos
  have hB : 0 ≤ belowConst s C := by unfold belowConst; positivity
  have he := w.energy_nn
  rw [← sum_fiberwise_of_maps_to hs]
  refine le_trans ?_ (show (∑ b ∈ ages o, ageWeight N b*(4*belowConst s C*w.E))
    ≤ 4*ageConst*belowConst s C*w.E by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (ages_sum o hm) (by positivity)).trans_eq (by ring))
  refine sum_le_sum fun b hb => ?_
  let S := (extraFalls w o).filter fun j => g j = b
  have hi (j) (hj : j ∈ S) := (o.mem_extraRows.mp (mem_filter.mp (mem_filter.mp hj).1).1)
  have hF (j) (hj : j ∈ S) : o.f j ≤ F b := by
    rw [← (mem_filter.mp hj).2]; exact hg' j (mem_filter.mp hj).1
  have hf (j) (hj : j ∈ S) : F b/2 < o.f j := by
    rw [← (mem_filter.mp hj).2]; exact hg j (mem_filter.mp hj).1
  have hF₀ := F_pos b
  have hW := ageWeight_nn o b
  have hi' (j) (hj : j ∈ S) : 1/(o.Rf j*o.f j) ≤ ageWeight N b * (2/F b) := by
    have hr' := zero_lt_one.trans_le (o.Rf_ge (mem_filter.mp (mem_filter.mp hj).1).1)
    have hj' := o.f_pos (hi j hj).2.1
    rw [← one_div_mul_one_div]
    exact mul_le_mul (age_le (mem_filter.mp (mem_filter.mp hj).1).1 (hf j hj) (hF j hj))
      ((div_le_div_iff₀ hj' hF₀).mpr (by linarith only [hf j hj])) (by positivity) hW
  have hu : 1/(o.M*L N*T N) ≤ min 1 (2*F b) := by
    have h₀ := (one_div_le_one_div_of_le (mul_pos hl ht)
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hl.le o.hm) ht.le)).trans
        ((mem_ages o).mp hb)
    exact le_min (h₀.trans (F_le_one b)) (h₀.trans (by linarith))
  have hcount : (S.card:ℝ) ≤ 2*belowConst s C*w.E*F b := by
    refine (below_many hr hp hprep ha hu (min_le_left _ _) (fun j hj => (hi j hj).2.1)
      (fun j hj => (mem_filter.mp (mem_filter.mp hj).1).2)
      (fun j hj => lt_min (hi j hj).2.2.2 (by linarith only [hF j hj,hF₀]))).trans ?_
    unfold belowConst
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (2*F b)) (show 0 ≤ 4*C by positivity))
      he) (sq_nonneg _)).trans_eq (by ring)
  refine (sum_le_sum hi').trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcount (by positivity)).trans_eq (by field_simp; ring)

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §11. The joint frame for (71) on prepared rows with a ratio cutoff -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix OrderData Slicing.Frame Correction.Dyadic
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C μ : ℝ} {K : Finset (Fin n)}
    {j : Fin k} {J : Finset (Fin k)} {S : Cov n}

structure PenaltyFrame (s : MaxInput N n k ι) (o : OrderData N n k) (K : Finset (Fin n))
    (C : ℝ) : Prop where
  prep : o.Prepared C
  agree : o.Agrees K s
  price : o.p = s.d.p
  ratio : ∀ j ∈ s.q.ordinary, s.q.rowRatio j = o.f j
  cover : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows
  late : s.q.lateStart ≤ s.q.now
  rows : ∃ μ, s.q.Rows s.rows s.c₁ C μ
  M : o.M ≤ T N
  apos : 0 < s.d.a

namespace PenaltyFrame
variable (p : PenaltyFrame s o K C)
include p

theorem active (hj : j ∈ piRows (L N) (T N) s.q.ordinary s.q.rowRatio true) :
    j ∈ o.extraRows true := by
  obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp (show j ∈ s.q.ordinary.filter
    (fun j => 1/(L N*T N) ≤ s.q.rowRatio j ∧ s.q.rowRatio j < 1) from hj)
  have hf := p.ratio j h₀
  refine o.mem_extraRows.mpr ⟨rfl,?_,h₁.trans_eq hf,hf.symm.trans_lt h₂⟩
  refine (mem_union.mp (p.cover h₀)).resolve_right ?_
  intro hold
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hold
  obtain ⟨hi,hage⟩ := mem_filter.mp hi
  have hs : ({i} : Finset ι) ⊆ s.q.eligible := by
    rw [s.q.eligible_late p.late]
    exact singleton_subset_iff.mpr hi
  have h₃ := s.q.old_weights hs (fun l h => (mem_singleton.mp h).symm ▸ hage)
  rw [sum_singleton] at h₃
  obtain ⟨_,hr⟩ := p.rows
  rw [s.q.rowRatio_eq hr hi hj,le_div_iff₀ s.q.pp,div_mul_eq_mul_div,one_mul] at h₁
  have ht : T N ≤ L N := (le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube
  have hl : 1 < L N := by linarith only [s.q.ht,ht]
  have hu : L N*T N < L N^20 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht o.lp.le) ?_
    rw [← sq]
    exact pow_lt_pow_right₀ hl (by decide)
  exact (div_lt_div_of_pos_left s.q.pp (mul_pos o.lp o.tp) hu).not_ge (h₁.trans h₃)

omit p in
theorem active_ord (hj : j ∈ piRows (L N) (T N) s.q.ordinary s.q.rowRatio true) :
    j ∈ s.q.ordinary :=
  (mem_filter.mp (show j ∈ s.q.ordinary.filter
    (fun j => 1/(L N*T N) ≤ s.q.rowRatio j ∧ s.q.rowRatio j < 1) from hj)).1

theorem joint {u : ℝ} (hu : 0 ≤ u)
    (hj : J ⊆ piRows (L N) (T N) s.q.ordinary s.q.rowRatio true)
    (hf : ∀ j ∈ J, s.q.rowRatio j < u)
    (z : Fin n → ℝ) (hs : S.PosSemidef) :
    (∑ j ∈ J, ((s.d.v j ⬝ᵥ z)^2 + quad S (s.d.v j))/(s.target j)^2) ≤
      4*C*s.d.p*u*((∑ i, z i^2)+S.trace) := by
  have hC := p.prep.pos
  have hp := s.d.p_pos
  rcases J.eq_empty_or_nonempty with rfl|⟨l,hl⟩
  · rw [sum_empty]
    exact mul_nonneg (by positivity) (add_nonneg
      (sum_nonneg fun i _ => sq_nonneg _) hs.trace_nonneg)
  have hsub : J ⊆ o.recent.filter (fun j => o.f j < min u 1) := by
    intro i hi
    have h := (o.mem_extraRows.mp (p.active (hj hi)))
    refine mem_filter.mpr ⟨h.2.1,lt_min ?_ h.2.2.2⟩
    rw [← p.ratio i (active_ord (hj hi))]
    exact hf i hi
  have hlo : 1/(o.M*L N*T N) ≤ min u 1 :=
    ((one_div_le_one_div_of_le (mul_pos o.lp o.tp) (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left o.lp.le o.hm) o.tp.le)).trans
      (o.mem_extraRows.mp (p.active (hj hl))).2.2.1).trans (mem_filter.mp (hsub hl)).2.le
  have hframe : s.rows.frame J s.target (4*C*s.d.p*u) := by
    intro y
    let Y := fun i => if i ∈ K then y i else 0
    have hY : ∑ i, Y i^2 ≤ ∑ i, y i^2 :=
      sum_le_sum fun i _ => by by_cases hi : i ∈ K <;> simp [Y,hi,sq_nonneg]
    have he (j : Fin k) (h : j ∈ J) : s.rows.c j ⬝ᵥ y = ∑ i, o.c j i*Y i := by
      rw [← p.agree j (mem_filter.mp (hsub h)).1 (active_ord (hj h)),dotProduct]
      exact sum_congr rfl fun i _ => by by_cases hi : i ∈ K <;> simp [Y,OrderData.restrict,hi]
    change (∑ j ∈ J, (s.rows.c j ⬝ᵥ y)^2) ≤ _
    rw [sum_congr rfl (fun j h => congrArg (fun t : ℝ => t^2) (he j h))]
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      ((p.prep.light _ hlo (min_le_right _ _) Y).trans ?_)
    rw [p.price]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) hY
      (sum_nonneg fun i _ => sq_nonneg _) (by positivity)
  have hquad := hframe.quad_bound hs
  have hvec : (∑ j ∈ J, (s.d.v j ⬝ᵥ z)^2/(s.target j)^2) ≤
      4*C*s.d.p*u*∑ i, z i^2 := by
    simpa only [MaxInput.rows,div_mul_eq_mul_div,←Finset.sum_div,div_pow,dotProduct] using hframe z
  simp only [add_div,sum_add_distrib,mul_add]
  exact add_le_add hvec hquad

end PenaltyFrame
end Slicing.Paper
end
end

@[expose] public section

/-! # §11. The weighted joint frames of the two ranges in (71) -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix OrderData Slicing.Frame Correction.Dyadic
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {C μ : ℝ} {K : Finset (Fin n)}
    {j : Fin k} {J : Finset (Fin k)} {S : Cov n}

namespace PenaltyFrame
variable (p : PenaltyFrame s o K C)
    (hj : J ⊆ piRows (L N) (T N) s.q.ordinary s.q.rowRatio true)
include p hj

theorem lower (hf : ∀ j ∈ J, s.q.rowRatio j < T N^50/L N)
    (z : Fin n → ℝ) (hs : S.PosSemidef) :
    (∑ j ∈ J, ((s.d.v j ⬝ᵥ z)^2 + quad S (s.d.v j))/(s.target j)^2) ≤
      4*C*s.d.p*(T N^50/L N)*((∑ i, z i^2)+S.trace) :=
  p.joint (div_nonneg (pow_nonneg o.tp.le 50) o.lp.le) hj hf z hs

theorem lower_sq (hf : ∀ j ∈ J, s.q.rowRatio j < T N^50/L N)
    (z : Fin n → ℝ) (hs : S.PosSemidef) :
    (∑ j ∈ J, s.q.rowRatio j*(((s.d.v j ⬝ᵥ z)^2+quad S (s.d.v j))/(s.target j)^2)) ≤
      4*C*s.d.p*(T N^50/L N)^2*((∑ i, z i^2)+S.trace) := by
  have h₁ := p.lower hj hf z hs
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₁
    (div_nonneg (pow_nonneg o.tp.le 50) o.lp.le)).trans_eq (by ring))
  rw [mul_sum]
  exact sum_le_sum fun j h => mul_le_mul_of_nonneg_right (hf j h).le
    (div_nonneg (add_nonneg (sq_nonneg _) (quad_nn hs _)) (sq_nonneg _))

theorem upper (hf : ∀ j ∈ J, T N^50/L N ≤ s.q.rowRatio j)
    (z : Fin n → ℝ) (hs : S.PosSemidef) :
    (∑ j ∈ J, piB (L N) (T N) s.d.a (s.q.rowRatio j) *
      (((s.d.v j ⬝ᵥ z)^2 + quad S (s.d.v j))/(s.target j)^2)) ≤
      16*C*ageConst*s.d.a*s.d.p*((∑ i, z i^2)+S.trace) := by
  have he (j) (h : j ∈ J) := p.active (hj h)
  have hb (j) (h : j ∈ J) : ∃ b, F b/2 < o.f j ∧ o.f j ≤ F b := by
    have h₀ := o.mem_extraRows.mp (he j h)
    exact (F_unique (o.f_pos h₀.2.1) h₀.2.2.2.le).exists
  choose! g hg hg' using hb
  have hm (j) (h : j ∈ J) : g j ∈ ages o :=
    (mem_ages o).mpr ((o.mem_extraRows.mp (he j h)).2.2.1.trans (hg' j h))
  have hC := p.prep.pos
  have hp := s.d.p_pos
  have ha := p.apos
  let W := (∑ i, z i^2)+S.trace
  have hW : 0 ≤ W := add_nonneg (sum_nonneg fun i _ => sq_nonneg _) hs.trace_nonneg
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (show (∑ b ∈ ages o, ageWeight N b*(16*C*s.d.a*s.d.p*W))
    ≤ 16*C*ageConst*s.d.a*s.d.p*W by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (ages_sum o p.M) (by positivity)).trans_eq (by ring))
  refine sum_le_sum fun b _ => ?_
  let I := J.filter fun j => g j = b
  have hF (j) (h : j ∈ I) : o.f j ≤ F b := by
    rw [← (mem_filter.mp h).2]; exact hg' j (mem_filter.mp h).1
  have hf' (j) (h : j ∈ I) : F b/2 < o.f j := by
    rw [← (mem_filter.mp h).2]; exact hg j (mem_filter.mp h).1
  have hF₀ := F_pos b
  have hA := ageWeight_nn o b
  have hB (j) (h : j ∈ I) :
      piB (L N) (T N) s.d.a (s.q.rowRatio j) ≤ s.d.a*(ageWeight N b*(2/F b)) := by
    have hj' := (mem_filter.mp h).1
    have hf₀ := he j hj'
    have hj₁ := o.f_pos (o.mem_extraRows.mp hf₀).2.1
    rw [piB,ite_eq_left (hf j hj'),p.ratio j (active_ord (hj hj'))]
    rw [mul_comm (o.f j),div_eq_mul_one_div,← one_div_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (age_le hf₀ (hf' j h) (hF j h))
        ((div_le_div_iff₀ hj₁ hF₀).mpr (by linarith only [hf' j h])) (by positivity) hA) ha.le
  have hframe := p.joint (by positivity : 0 ≤ 2*F b)
    ((show I ⊆ J from filter_subset _ _).trans hj) (fun j h => by
      rw [p.ratio j (active_ord (hj (mem_filter.mp h).1))]
      linarith only [hF j h,hF₀]) z hs
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hframe
    (show 0 ≤ s.d.a*(ageWeight N b*(2/F b)) by positivity)).trans_eq ?_)
  · rw [mul_sum]
    exact sum_le_sum fun j h => mul_le_mul_of_nonneg_right (hB j h)
      (div_nonneg (add_nonneg (sq_nonneg _) (quad_nn hs _)) (sq_nonneg _))
  unfold W
  field_simp
  ring

end PenaltyFrame
end Slicing.Paper
end
end

@[expose] public section

/-! # §11 (71). Assumptions on active rows and the absolute penalty coefficient -/
noncomputable section
namespace Slicing.Paper
open Correction.Dyadic
variable {N n k : ℕ} {ι : Type*}

def piExitConst (C c₁ c : ℝ) :=
  10^30 * (1 + Real.exp 3) * (1 + 1/c + (1+ageConst)*C/c₁^2)

structure MaxInput.PiReady (s : MaxInput N n k ι) (P : Height.Params s.data) (C : ℝ) : Prop where
  frame : ∃ (o : OrderData N n k) (K : Finset (Fin n)), PenaltyFrame s o K C
  floor : ∀ i ∈ s.q.ordinary, s.d.ε ≤ s.c₁*s.target i/(L N)^40
  cp : 0 ≤ s.cp
  small : s.cp * piExitConst C s.c₁ P.c ≤ 1/10000

end Slicing.Paper
end
end

@[expose] public section

/-! # §11 (71). Summing the two ranges into a common coefficient -/
noncomputable section
namespace Slicing.Paper
open Correction.Dyadic

set_option maxHeartbeats 1200000 in
theorem pi_absorb_long {L a E B G H Y W Z R Q U V C c₁ c : ℝ}
    (hl : 1 ≤ L) (ha : 1/L ≤ a) (hB : 0 ≤ B) (hE : B ≤ E)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (hc : 0 < c) (hAge : 0 ≤ ageConst)
    (hw : W ≤ 32*a*E + 16*(1/c)*Y)
    (hz : Z ≤ 64*(C/c₁^2)*a*E)
    (hr : R ≤ L*E) (hq : Q ≤ L^12*E)
    (hu : U ≤ 32*a*E + 16*(1/c)*Y)
    (hv : V ≤ 32*ageConst*(C/c₁^2)*a*E) :
    16*(Real.exp 10 * (10^11*(W + Z + R/L^16 + Q*1/L^80) + 100000000*G +
        1*(6*H + B/L^100))) + 4*L^41*((B+H)/L^190) + 4*W +
      10^20*(U + V + 20*(H+B/L^90)) ≤
      piExitConst C c₁ c*(a*E + Y + G + H) := by
  have hp := zero_lt_one.trans_le hl
  have hap := lt_of_lt_of_le (by positivity) ha
  have he := hB.trans hE
  have hdiv {n m : ℕ} (h : m+1 ≤ n) :
      L^m*E/L^n ≤ a*E := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha he)
    rw [one_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_right
      (show L^m*L ≤ L^n by rw [←pow_succ];exact pow_le_pow_right₀ hl h) he]
  have hr' := (div_le_div_of_nonneg_right hr (by positivity : 0 ≤ L^16)).trans
    (by simpa only [pow_one] using hdiv (m:=1) (n:=16) (by decide))
  have hq' := (div_le_div_of_nonneg_right hq (by positivity : 0 ≤ L^80)).trans
    (hdiv (by decide))
  have hb {n : ℕ} (h : 1 ≤ n) : B/L^n ≤ a*E :=
    (div_le_div_of_nonneg_right hE (by positivity)).trans
      (by simpa only [pow_zero,one_mul] using hdiv (m:=0) h)
  have hclip : L^41*((B+H)/L^190) ≤ a*E + H := by
    rw [←mul_div_assoc,mul_add,add_div]
    refine add_le_add ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE (by positivity)) (by positivity)).trans (hdiv (by decide))) ?_
    rw [div_le_iff₀ (by positivity),mul_comm H]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by decide)) hH
  let S := (1 + 1/c + (1+ageConst)*C/c₁^2)*(a*E+Y+G+H)
  have hbase : 0 ≤ a*E + Y + G + H := by positivity
  have hj : 0 ≤ (1+ageConst)*C/c₁^2 := div_nonneg (by positivity) (sq_nonneg _)
  have hs : a*E + Y + G + H ≤ S := le_mul_of_one_le_left hbase
    (by linarith only [hj,show 0 ≤ 1/c by positivity])
  have hsy : 1/c*Y ≤ S := mul_le_mul
    (by linarith only [hj] : 1/c ≤ 1 + 1/c + (1+ageConst)*C/c₁^2)
    (by linarith only [mul_nonneg hap.le he,hG,hH]) hY (by positivity)
  have hsz : (1+ageConst)*C/c₁^2*(a*E) ≤ S := mul_le_mul
    (le_add_of_nonneg_left (by positivity)) (by linarith only [hY,hG,hH])
    (by positivity) (by positivity)
  have hs₁ : C/c₁^2*(a*E) ≤ S := (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hC (le_add_of_nonneg_right hAge))
      (sq_nonneg _)) (mul_nonneg hap.le he)).trans hsz
  have hs₂ : ageConst*C/c₁^2*(a*E) ≤ S := (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hC) (sq_nonneg _)) (mul_nonneg hap.le he)).trans hsz
  have hsn := hbase.trans hs
  have h₁ : 10^11*(W + Z + R/L^16 + Q*1/L^80) + 100000000*G +
      1*(6*H+B/L^100) ≤ 10^16*S := by
    rw [mul_one Q]
    linarith only [hw,hz,hr',hq',hb (n:=100) (by decide),hs,hsy,hs₁,hsn,hH,hG,hY,mul_nonneg hap.le he]
  have h₂ : 4*L^41*((B+H)/L^190) + 4*W +
      10^20*(U + V + 20*(H+B/L^90)) ≤ 10^25*S := by
    rw [mul_div_assoc] at hs₂
    linarith only [hclip,hw,hu,hv,hb (n:=90) (by decide),hs,hsy,hs₂,hsn,hH,hG,hY,mul_nonneg hap.le he]
  rw [piExitConst,mul_assoc _ _ (a*E+Y+G+H)]
  change _ ≤ 10^30*(1+Real.exp 3)*S
  have hexp : Real.exp 10 ≤ 60000 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le
      (show Real.exp 1 ≤ 3 by linarith only [Real.exp_one_lt_d9]) 10
    rw [←Real.exp_nat_mul] at h
    norm_num at h
    linarith only [h]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Real.exp_pos 10).le,
    mul_le_mul_of_nonneg_right hexp hsn,
    hsn,mul_nonneg (Real.exp_pos 3).le hsn]

end Slicing.Paper
end
end
