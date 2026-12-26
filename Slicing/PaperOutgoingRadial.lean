module

public import Slicing.PaperClipParams
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-! # Phase one groups during phase two, equation (12)

The age of a phase one group is at least the current phase two index.
While no late restriction has been completed, each unit of that age
gives a factor of two in the comparison with the current price. -/
noncomputable section
namespace Slicing.Paper
open Finset RealMove Manuscript.Assign
open scoped Classical
variable {n k i : ℕ} {ι : Type*}

/-- The steps up to and including the end of the plateau number at most 352 T. -/
theorem plateauEnd_bound (hT : 100 ≤ T n) :
    (plateauEnd n : ℝ) + 1 ≤ 352*T n := by
  have ht : 0 < T n := by linarith only [hT]
  have hs : (plateauStart n : ℝ) / T n ≤ 1 := by
    apply le_trans _ (aTwo_sum_before n)
    calc
      _ = ∑ _i ∈ range (plateauStart n), 1/T n := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      _ ≤ _ := sum_le_sum fun j hj => by
        rw [aTwo, ite_eq_left (mem_range.mp hj)]
        exact (firstTwo_before ht (mem_range.mp hj)).le
  rw [plateauEnd, Nat.cast_add]
  linarith only [(div_le_iff₀ ht).mp hs, hT,
    Nat.ceil_lt_add_one (show 0 ≤ 350*T n by positivity)]

theorem aTwo_through (hL : 0 < L n) (hT : 100 ≤ T n) (hi : i ≤ plateauEnd n) :
    1/T n ≤ aTwo n i := by
  rw [← aTwo_plateau hL hT (plateauStart_le_end n) le_rfl]
  exact aTwo_antitone hL hT hi

theorem decay_through (hL : 0 < L n) (hT : 100 ≤ T n) (hi : i ≤ plateauEnd n) :
    Slicing.Manuscript.Assign.decay i ≤ 100*aTwo n i := by
  apply a_decay (aTwo_zero hL hT).ge
  intro j hj
  rcases lt_or_ge j (plateauStart n) with h|h
  · rw [aTwo_first_update hL hT h]
    exact le_max_right _ _
  · rw [aTwo_hold hL hT h (hj.trans_le hi)]
    exact mul_le_of_le_one_left (aTwo_pos hL hT j).le (by norm_num)

namespace Groups
variable (q : Groups n k ι)

theorem one_age (i : ι) (hi : i ∈ q.I) (hp : q.phaseOne i = true) (j : ℕ)
    (hj : j ≤ (q.G i).age) (hnow : q.now ≤ q.lateStart) :
    q.w i / q.p * (2:ℝ)^j ≤ (T n)^(1/4:ℝ)*(q.M*((T n)^(1/4:ℝ))^2)^10 := by
  let x := (T n)^(1/4:ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow q.tg (by norm_num)
  have hx4 : x^4 = T n := by
    unfold x
    rw [← Real.rpow_mul_natCast q.tp.le, show (1/4:ℝ)*((4:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one]
  have hm := one_le_mul_of_one_le_of_one_le q.hm (one_le_pow₀ hx (n:=2))
  have hh := dyadic_bounds q.first_ge (q.one_level i hi hp)
  have hd : q.h i ≤ (q.M*x^2)^8 := by
    rw [mul_pow, ← pow_mul, show (2:ℕ)*8 = 4*4 by decide, pow_mul _ 4 4, hx4]
    exact hh.2.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ q.hm (by decide))
      (by positivity))
  have he : q.h i ^ (9/8:ℝ) ≤ (q.M*x^2)^10 := by
    refine (Real.rpow_le_rpow (zero_le_one.trans hh.1) hd (by norm_num : (0:ℝ) ≤ 9/8)).trans ?_
    rw [← Real.rpow_natCast_mul (zero_le_one.trans hm),
      show ((8:ℕ):ℝ)*(9/8:ℝ) = 9 by norm_num, Real.rpow_ofNat]
    exact pow_le_pow_right₀ hm (by decide)
  rw [div_mul_eq_mul_div, div_le_iff₀ q.pp, mul_comm _ q.p]
  refine (q.decay_plateau i hi j (by simpa [lateSteps, Nat.sub_eq_zero_of_le hnow] using hj)).trans ?_
  unfold phaseOne at hp
  rw [Birth.factor, ite_eq_left hp]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (zero_le_one.trans hx)) q.pp.le

theorem one_late_ratio (i : ι) (hi : i ∈ q.I) (hp : q.phaseOne i = true)
    (hnow : q.lateStart ≤ q.now) : q.w i / q.p ≤ 1 / L n^20 := by
  have hw : q.w i ≤ q.p / L n^30 := by
    have h := q.one_late (S := {i}) (by rw [q.eligible_late hnow]; exact singleton_subset_iff.mpr hi)
      (by simpa using hp)
    simpa using h
  have hl := zero_lt_one.trans_le q.hl
  rw [div_le_iff₀ q.pp, div_mul_eq_mul_div, one_mul]
  exact hw.trans (div_le_div_of_nonneg_left q.pp.le (by positivity)
    (pow_le_pow_right₀ q.hl (by decide)))

end Groups
end Slicing.Paper
end
end

@[expose] public section

/-! # §1, page 4. Counts at a single birth level in (10)
The sets count every drop, including a drop already covered by a mark.
Birth budgets are converted to current units only in the large-ratio case. -/
noncomputable section
namespace Slicing.Paper.Proposal
open Finset RealMove Slicing.Manuscript.Assign
open scoped Classical
variable {n m k : ℕ} {ι : Type*} {q : Groups n k ι} {x : RowData m k}
  (r : Proposal q x) {i : ι}

def oneGroups (_r : Proposal q x) (h : ℝ) :=
  q.I.filter fun i => q.phaseOne i = true ∧ q.h i = h

def twoGroups (_r : Proposal q x) :=
  q.I.filter fun i => q.phaseOne i = false ∧ q.h i = 1

def bandK := max (2*r.C) (256*r.C/r.c₁^2)

theorem bandK_ge : 2*r.C ≤ r.bandK := le_max_left _ _

theorem bandK_pos : 0 < r.bandK :=
  (mul_pos (by norm_num) r.rows.constants.2).trans_le r.bandK_ge

theorem band_energy : 0 ≤ r.E := mul_nonneg q.pp.le (sum_nonneg fun _ _ => sq_nonneg _)

theorem band_f_pos (hi : i ∈ q.I) : 0 < r.f i := div_pos (q.weight_pos i hi) q.pp

theorem two_ratio (hi : i ∈ r.twoGroups) : r.f i ≤ 1 := by
  obtain ⟨hi,hph,hh⟩ := mem_filter.mp hi
  exact (div_le_one q.pp).mpr ((q.phase_two_cap i hi hph).trans_eq (by rw [hh,mul_one]))

theorem one_ratio (hi : i ∈ r.oneGroups 1) : r.f i ≤ T n^(1/4:ℝ) := by
  obtain ⟨hi,hph,hh⟩ := mem_filter.mp hi
  have he : (q.G i).birth.factor n = T n^(1/4:ℝ) := by
    unfold Groups.phaseOne at hph
    unfold Groups.h at hh
    simp [Birth.factor,hph,hh]
  unfold f
  rw [div_le_iff₀ q.pp,mul_comm]
  exact (le_mul_of_one_le_right (q.weight_pos i hi).le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9/5))).trans
      ((q.decay_age i hi).trans_eq (by rw [he]))

/-- In a phase-one birth group with ratio above the threshold, the
age is below the first permitted increase of the weight. -/
theorem one_recent {h : ℝ} (hi : i ∈ r.oneGroups h) (hf : T n^(1/4:ℝ) < r.f i) :
    ¬(q.G i).old n := by
  obtain ⟨hi,hph,_⟩ := mem_filter.mp hi
  have ht : T n ≤ L n := (le_self_pow₀ q.tg (by decide : (3:ℕ) ≠ 0)).trans q.hcube
  have ht' : T n^(1/2:ℝ) ≤ L n :=
    (Real.rpow_le_rpow_of_exponent_le q.tg (by norm_num : (1/2:ℝ) ≤ 1)).trans
      (by rw [Real.rpow_one]; exact ht)
  have hm := q.hm'.trans ht
  have hh := (q.level_bounds i hi).2.trans q.star_le
  have hm₀ := zero_lt_one.trans_le q.hm
  have ht₀ := q.tp
  have hh₀ := zero_lt_one.trans_le (q.level_bounds i hi).1
  have hl₀ := zero_lt_one.trans_le q.hl
  have hfac : (q.G i).birth.factor n ≤ L n^40 := by
    calc
      _ ≤ _ := q.one_factor i hi hph
      _ ≤ L n*(L n*L n)*L n^2 := by gcongr
      _ = L n^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ q.hl (by decide)
  intro ho
  have h₁ := (Real.one_le_rpow q.tg (by norm_num : (0:ℝ) ≤ 1/4)).trans_lt hf
  have hw := (one_lt_div q.pp).mp h₁
  exact (mul_lt_mul_of_pos_right hw (q.factor_pos i hi)).not_ge
    ((mul_le_mul_of_nonneg_left (hfac.trans (q.old_decay i ho))
      (q.weight_pos i hi).le).trans (q.decay_age i hi))

theorem one_large {h : ℝ} (hi : i ∈ r.oneGroups h) (hf : T n^(1/4:ℝ) < r.f i) :
    ((r.drops i).card:ℝ) ≤ r.bandK*q.B*eighth h*(T n^(1/4:ℝ)/r.f i) := by
  have hr := r.one_recent hi hf
  obtain ⟨hi,hph,hh⟩ := mem_filter.mp hi
  have hh' : 1 < q.h i := by
    refine lt_of_le_of_ne (q.level_bounds i hi).1 ?_
    exact fun he => hf.not_ge (r.one_ratio (mem_filter.mpr ⟨hi,hph,he.symm⟩))
  have hp : 0 < h := zero_lt_one.trans (hh'.trans_eq hh)
  have hw : q.w i = 2*(q.G i).birth.p*T n^(1/4:ℝ)*h*eighth h := by
    unfold Groups.phaseOne at hph
    unfold Groups.h at hh
    rw [Groups.w,Group.recent_weight _ _ _ hr,Birth.weight,Birth.factor,ite_eq_left hph,
      hh,show (9/8:ℝ) = 1+1/8 by norm_num,Real.rpow_add hp,Real.rpow_one,eighth]
    ring
  have hc : ((r.drops i).card:ℝ) ≤ r.C*(q.G i).birth.B/h := by
    rw [← hh]
    exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
      ((r.rows.eq1 i hi).count hh')
  have hb := Real.rpow_nonneg q.tp.le (1/4:ℝ)
  have ht : 0 ≤ eighth h := Real.rpow_nonneg hp.le _
  have hfi := r.band_f_pos hi
  exact (convert_count q.pp hfi hp r.rows.constants.2.le hb ht (q.product_birth i hi)
    hc hw rfl).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right r.bandK_ge q.bn) ht) (div_nonneg hb hfi.le))

def levelBand (S : Finset ι) (b t : ℝ) (hs : S ⊆ q.I)
    (he : ∀ i ∈ S, ∀ j ∈ S, q.phaseOne i = q.phaseOne j ∧ q.h i = q.h j)
    (hb : ∀ i ∈ S, r.b i = b)
    (hl : ∀ i ∈ S, b < r.f i → ((r.drops i).card:ℝ) ≤ r.bandK*q.B*t*(b/r.f i)) :
    Band r.bandK b t r.E q.B where
  n := S.card
  f := fun i => r.f (S.equivFin.symm i).val
  N := fun i => (r.drops (S.equivFin.symm i).val).card
  pos := fun i => r.band_f_pos (hs (S.equivFin.symm i).property)
  nn := fun _ => Nat.cast_nonneg _
  geom := by
    intro i _ j _ hne
    have hg := q.separated hs he _ (S.equivFin.symm i).property _
      (S.equivFin.symm j).property (fun e => hne (S.equivFin.symm.injective (Subtype.ext e)))
    simp only [f,← mul_div_assoc]
    exact hg.imp (fun h => div_le_div_of_nonneg_right h q.pp.le)
      (fun h => div_le_div_of_nonneg_right h q.pp.le)
  small := by
    intro i hf
    have hi := (S.equivFin.symm i).property
    have hc := r.trigger_count (hs hi) (hf.trans_eq (hb _ hi).symm)
    rw [hb _ hi] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) r.band_energy)
  large := fun i => hl _ (S.equivFin.symm i).property

def oneBand (h : ℝ) : Band r.bandK (T n^(1/4:ℝ)) (eighth h) r.E q.B :=
  r.levelBand (r.oneGroups h) _ _ (filter_subset _ _)
    (fun i hi j hj => by
      obtain ⟨_,hp,hh⟩ := mem_filter.mp hi
      obtain ⟨_,hp',hh'⟩ := mem_filter.mp hj
      exact ⟨hp.trans hp'.symm,hh.trans hh'.symm⟩)
    (fun _ hi => ite_eq_left (mem_filter.mp hi).2.1)
    (fun _ hi => r.one_large hi)

def twoBand : Band r.bandK 1 1 r.E q.B :=
  r.levelBand r.twoGroups _ _ (filter_subset _ _)
    (fun i hi j hj => by
      obtain ⟨_,hp,hh⟩ := mem_filter.mp hi
      obtain ⟨_,hp',hh'⟩ := mem_filter.mp hj
      exact ⟨hp.trans hp'.symm,hh.trans hh'.symm⟩)
    (fun _ hi => by simp [b,(mem_filter.mp hi).2.1])
    (fun _ hi hf => (hf.not_ge (r.two_ratio hi)).elim)

theorem oneBand_all (h : ℝ) {P : ℝ → Prop}
    (hP : ∀ i ∈ r.oneGroups h, P (r.f i)) (j) : P ((r.oneBand h).f j) :=
  hP _ ((r.oneGroups h).equivFin.symm j).property

theorem oneBand_one : ∀ i, (r.oneBand 1).f i ≤ T n^(1/4:ℝ) :=
  r.oneBand_all 1 (P := fun f => f ≤ T n^(1/4:ℝ)) (fun _ hi => r.one_ratio hi)

theorem twoBand_one : ∀ i, r.twoBand.f i ≤ 1 :=
  fun i => r.two_ratio (r.twoGroups.equivFin.symm i).property

private theorem level_total (S : Finset ι) :
    (∑ i : Fin S.card, ((r.drops (S.equivFin.symm i).val).card:ℝ)) =
      ∑ i ∈ S, ((r.drops i).card:ℝ) := by
  rw [← S.sum_attach (fun i => ((r.drops i).card:ℝ))]
  exact Equiv.sum_comp S.equivFin.symm (fun i : S => ((r.drops i.val).card:ℝ))

theorem oneBand_total (h : ℝ) :
    (r.oneBand h).total = ∑ i ∈ r.oneGroups h, ((r.drops i).card:ℝ) :=
  r.level_total _

theorem twoBand_total :
    r.twoBand.total = ∑ i ∈ r.twoGroups, ((r.drops i).card:ℝ) :=
  r.level_total _

end Slicing.Paper.Proposal
end
end

@[expose] public section

/-! # Section 1, page 4. The count at level one in (10)
At a change of endpoint the previous endpoint might not be a current
level. The unused index 1 accommodates just that endpoint. -/
noncomputable section
namespace Slicing.Paper.Proposal
open Finset RealMove
open scoped Classical
variable {n m k : ℕ} {ι : Type*} {q : Groups n k ι} {x : RowData m k}
    (r : Proposal q x) {K : ℝ}

def forcedAt (slot : ι → ℝ) (h : ℝ) :=
  q.I.filter fun i => r.forced i ∧ slot i = h

def forcedSum (slot : ι → ℝ) (h : ℝ) :=
  ∑ i ∈ r.forcedAt slot h, q.size i

def highSlot (_r : Proposal q x) (i : ι) :=
  if q.h i ∈ dyadicLevels q.mStar then q.h i else 1

def forcedCount := r.forcedSum r.highSlot

theorem slot_mem (i : ι) : r.highSlot i ∈ dyadicLevels q.mStar := by
  unfold highSlot
  split
  · assumption
  · exact unit_mem _

theorem unmatched {i : ι} (hi : i ∈ q.I) (hm : q.h i ∉ dyadicLevels q.mStar) :
    q.h i = q.M*T n^4 := by
  have ho := (mem_union.mp (q.level_mem i hi)).resolve_right hm
  rcases (dyadic_mem q.first_ge).mp ho with he | ⟨j,hj,hle⟩
  · exact he
  · exact (hm ((dyadic_mem q.star_ge).mpr (Or.inr ⟨j,hj,hle.trans q.first_le⟩))).elim

theorem forcedCount_high {h : ℝ} (hh : h ∈ dyadicLevels q.mStar) (ho : 1 < h) :
    r.forcedCount h = r.forcedSum q.h h := by
  unfold forcedCount forcedSum forcedAt
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  rw [mem_filter,mem_filter]
  by_cases he : q.h i ∈ dyadicLevels q.mStar
  · simp [highSlot,he]
  · have hn : q.h i ≠ h := fun ht => he (ht.symm ▸ hh)
    simp [highSlot,he,hn,ho.ne]

theorem slot_le {i : ι} (hi : i ∈ q.I) : r.highSlot i ≤ q.h i := by
  unfold highSlot
  split
  · exact le_rfl
  · exact (q.level_bounds i hi).1

theorem slot_inj {i j : ι} (hi : i ∈ q.I) (hj : j ∈ q.I) (hfi : r.forced i)
    (hfj : r.forced j) (he : r.highSlot i = r.highSlot j) : q.h i = q.h j := by
  by_cases h₁ : q.h i ∈ dyadicLevels q.mStar <;>
    by_cases h₂ : q.h j ∈ dyadicLevels q.mStar <;> simp only [highSlot,h₁,h₂,ite_true,ite_false] at he
  · exact he
  · exact (hfi.2.2.ne he.symm).elim
  · exact (hfj.2.2.ne he).elim
  · exact (unmatched hi h₁).trans (unmatched hj h₂).symm

variable (hf : ∀ i ∈ q.I, q.phaseOne i = false → 1 < q.h i → (q.G i).age = 0)
  (hB : ∀ i < q.now, q.BAt i ≤ 2*q.BAt (i+1))

include hf hB in
theorem prevAt (hK : r.C ≤ K) (slot : ι → ℝ)
    (hslot : ∀ i ∈ q.I, r.forced i → slot i ≤ q.h i)
    (hinj : ∀ i ∈ q.I, ∀ j ∈ q.I, r.forced i → r.forced j → slot i = slot j → q.h i = q.h j)
    (h : ℝ) (hh : 0 < h) : r.forcedSum slot h ≤ K*(2*q.B)/h := by
  have hk := r.rows.constants.2.trans_le hK
  have hb := q.bn
  have age (i) (hi : i ∈ r.forcedAt slot h) : (q.G i).birth.step + 1 = q.now := by
    obtain ⟨hi,he,_⟩ := mem_filter.mp hi
    have ha := hf i hi he.2.1 he.2.2
    simpa only [ha,Nat.add_zero] using q.born i hi
  unfold forcedSum
  rcases (r.forcedAt slot h).eq_empty_or_nonempty with hn | ⟨i,hi⟩
  · rw [hn,sum_empty]
    positivity
  rw [sum_eq_single_of_mem i hi]
  · have ht := age i hi
    obtain ⟨hi,he,hj⟩ := mem_filter.mp hi
    have hu : (q.G i).birth.B ≤ 2*q.B := by
      rw [q.budgets i hi,Groups.B]
      exact (hB _ (by omega)).trans_eq (by rw [ht])
    have hl : h ≤ q.h i := hj ▸ hslot i hi he
    exact ((r.rows.eq1 i hi).count he.2.2).trans
      ((div_le_div_of_nonneg_right (mul_le_mul hK hu
        (by rw [q.budgets i hi]; exact q.budget_nn _ (by omega)) hk.le)
        (hh.le.trans hl)).trans (div_le_div_of_nonneg_left (by positivity) hh hl))
  · intro j hj hn
    have ht := age i hi
    have hu := age j hj
    obtain ⟨hi,he,hsi⟩ := mem_filter.mp hi
    obtain ⟨hj,he',hsj⟩ := mem_filter.mp hj
    exact (hn (q.unique j hj i hi (by omega)
      (hinj j hj i hi he' he (hsj.trans hsi.symm)))).elim

include hf hB in
theorem prev (hK : 2*r.C ≤ K) (h : ℝ) (hh : h ∈ dyadicLevels q.mStar) :
    r.forcedCount h ≤ K*(2*q.B)/h :=
  r.prevAt hf hB (by linarith only [r.rows.constants.2,hK]) r.highSlot (fun _ hi _ => r.slot_le hi)
    (fun _ hi _ hj => r.slot_inj hi hj) h (zero_lt_one.trans_le (dyadic_bounds q.star_ge hh).1)

include hf hB in
theorem forced_total :
    (∑ i ∈ q.I with r.forced i, q.size i) ≤ 6*r.C*q.B := by
  have hh (h : ℝ) (hm : h ∈ dyadicLevels q.mStar) : r.forcedCount h ≤ r.C*(2*q.B)/h :=
    r.prevAt hf hB le_rfl r.highSlot (fun _ hi _ => r.slot_le hi)
      (fun _ hi _ hj => r.slot_inj hi hj) h (zero_lt_one.trans_le (dyadic_bounds q.star_ge hm).1)
  have hs := sum_le_sum hh
  simp_rw [show ∀ h : ℝ, r.C*(2*q.B)/h = r.C*(2*q.B)*(1/h) from fun _ => by ring,
    ← mul_sum] at hs
  have hk := r.rows.constants.2
  have hb := q.bn
  have hu := hs.trans (mul_le_mul_of_nonneg_left (Manuscript.Assign.reciprocal_sum q.star_ge)
    (by positivity))
  rw [← sum_fiberwise_of_maps_to (s:=q.I.filter r.forced) (fun i _ => r.slot_mem i) q.size]
  simp only [filter_filter]
  exact hu.trans_eq (by ring)

private theorem union_card (A B : Finset (Fin k)) :
    ((A ∪ B).card:ℝ) ≤ (A.card:ℝ) + B.card := by exact_mod_cast card_union_le A B

private theorem bi_card {α : Type*} (S : Finset α) (f : α → Finset (Fin k)) :
    ((S.biUnion f).card:ℝ) ≤ ∑ i ∈ S, ((f i).card:ℝ) := by
  exact_mod_cast card_biUnion_le (s:=S) (t:=f)

/-- The partition needs only coverage. Neither order nor disjointness
of the lists is needed for this upper bound. -/
theorem partition_cover (H D : Finset ℝ) (slot : ι → ℝ)
    (unit : Finset ι) (old : ℝ → Finset ι)
    (hslot : ∀ i ∈ q.I, r.forced i → slot i ∈ H)
    (cover : ∀ i ∈ q.I, ¬ r.forced i → i ∈ unit ∨ ∃ h ∈ D, i ∈ old h) :
    ((r.newRows 1).card:ℝ) ≤ (q.exceptional.card:ℝ) + (∑ h ∈ H, r.forcedSum slot h) +
      (∑ i ∈ unit, ((r.drops i).card:ℝ)) +
      ∑ h ∈ D, ∑ i ∈ old h, ((r.drops i).card:ℝ) := by
  let A (h : ℝ) := (r.forcedAt slot h).biUnion (fun i => (q.G i).rows)
  let U := unit.biUnion r.drops
  let O (h) := (old h).biUnion r.drops
  have hs : r.newRows 1 ⊆ q.exceptional ∪ H.biUnion A ∪ U ∪ D.biUnion O := by
    intro j hj
    rcases (r.mem_reassign.mp (r.mem_new.mp hj).1).2 with he | ⟨i,hi,hj,h⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ he))
    by_cases hf : r.forced i
    · have ha : j ∈ H.biUnion A := mem_biUnion.mpr
        ⟨_,hslot i hi hf,mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hf,rfl⟩,hj⟩⟩
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ ha))
    have hd : j ∈ r.drops i := mem_filter.mpr ⟨hj,h.resolve_right hf⟩
    rcases cover i hi hf with hu | ⟨t,ht,ho⟩
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,hu,hd⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨i,ho,hd⟩⟩)
  have ha : ((H.biUnion A).card:ℝ) ≤ ∑ h ∈ H, r.forcedSum slot h :=
    (bi_card H A).trans (sum_le_sum fun h _ => bi_card (r.forcedAt slot h) (fun i => (q.G i).rows))
  have hu := bi_card unit r.drops
  have ho : ((D.biUnion O).card:ℝ) ≤ ∑ h ∈ D, ∑ i ∈ old h, ((r.drops i).card:ℝ) :=
    (bi_card D O).trans (sum_le_sum fun h _ => bi_card (old h) r.drops)
  exact (Nat.cast_le.mpr (card_le_card hs)).trans
    ((union_card _ _).trans (add_le_add
      ((union_card _ _).trans (add_le_add ((union_card _ _).trans (add_le_add le_rfl ha)) hu)) ho))

theorem partition (ho : r.phaseOne = true → ∀ i ∈ q.I, q.phaseOne i = true) :
    ((r.newRows 1).card:ℝ) ≤ (q.exceptional.card:ℝ) +
      (∑ h ∈ dyadicLevels q.mStar, r.forcedCount h) + r.twoBand.total +
      ∑ h ∈ dyadicLevels (q.M*T n^4), (r.oneBand h).total := by
  simp_rw [r.twoBand_total,r.oneBand_total]
  apply r.partition_cover _ _ r.highSlot r.twoGroups r.oneGroups (fun i _ _ => r.slot_mem i)
  intro i hi hf
  cases he : q.phaseOne i with
  | true => exact Or.inr ⟨_,q.one_level i hi he,mem_filter.mpr ⟨hi,he,rfl⟩⟩
  | false =>
    have hp : r.phaseOne = false := Bool.eq_false_iff.mpr
      (fun h => Bool.noConfusion (he.symm.trans (ho h i hi)))
    exact Or.inl (mem_filter.mpr ⟨hi,he,le_antisymm
      (le_of_not_gt (fun h => hf ⟨hp,he,h⟩)) (q.level_bounds i hi).1⟩)

end Slicing.Paper.Proposal
end
end

@[expose] public section

/-! # §1, page 4. The light group bound (11)

The input and proposed lists use the same geometric summation. At a
phase-two input the preceding restriction doubles the price exactly.
The weaker inequality in Groups.double allows the earlier restarts. -/

noncomputable section
namespace Slicing.Paper
open Finset RealMove Manuscript.Assign
open scoped Classical
variable {n m k : ℕ} {ι : Type*}

namespace Groups
variable (q : Groups n k ι)

def HighRule : Prop :=
  ∀ i ∈ q.I, q.phaseOne i = false → 1 < q.h i → (q.G i).age = 0

theorem high_weight (hr : q.HighRule) (hd : q.p = 2*q.pAt (q.now-1))
    (i : ι) (hi : i ∈ q.I) (ht : q.phaseOne i = false) (hh : 1 < q.h i) :
    q.w i = q.p*q.h i := by
  have ha := hr i hi ht hh
  have hb := q.born i hi
  have hs : (q.G i).birth.step = q.now-1 := by omega
  unfold phaseOne at ht
  simp [w,Group.weight,Group.updates,ha,Birth.weight,Birth.factor,ht,q.prices i hi,hs,hd,h]

theorem range_le : q.M*L n*T n ≤ L n^3 := by
  have hTL : T n ≤ L n :=
    (pow_one (T n)).symm.le.trans ((pow_le_pow_right₀ q.tg (by norm_num : 1 ≤ 3)).trans q.hcube)
  have hl := zero_le_one.trans q.hl
  calc
    _ ≤ L n*L n*L n :=
      mul_le_mul (mul_le_mul_of_nonneg_right (q.hm'.trans hTL) hl)
        hTL q.tp.le (mul_nonneg hl hl)
    _ = _ := by ring

/-- The phase-one part already satisfies the desired bound by itself. -/
theorem first_light (hlate : q.lateStart ≤ q.now) {u : ℝ}
    (hu : 1/(q.M*L n*T n) ≤ u) :
    (∑ i ∈ q.I with q.phaseOne i = true, q.w i) ≤ u*q.p := by
  have hl := zero_lt_one.trans_le q.hl
  have hm := zero_lt_one.trans_le q.hm
  have ht := q.tp
  have h := (one_div_le_one_div_of_le (by positivity : 0 < q.M*L n*T n)
    (q.range_le.trans (pow_le_pow_right₀ q.hl (by norm_num : 3 ≤ 30)))).trans hu
  refine ((q.first_plateau_bound hlate).1.trans (q.first_plateau_bound hlate).2).trans ?_
  simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using mul_le_mul_of_nonneg_right h q.pp.le

/-- Equation (11) at the late input. The constant 4 works throughout. -/
theorem eq11 (hlate : q.lateStart ≤ q.now) (hr : q.HighRule)
    (hd : q.p = 2*q.pAt (q.now-1)) {u : ℝ}
    (hu : 1/(q.M*L n*T n) ≤ u) (hu' : u ≤ 1) :
    (∑ i ∈ q.I with q.w i < u*q.p, q.w i) ≤ 4*u*q.p := by
  let O := q.I.filter fun i => q.phaseOne i = true
  let S := q.I.filter fun i => ¬ q.phaseOne i = true
  let A := S.filter fun i => q.h i = 1
  let H := S.filter fun i => ¬ q.h i = 1
  have ph (i) (hi : i ∈ S) : q.phaseOne i = false := by
    simpa using (mem_filter.mp hi).2
  have inc (i) (hi : i ∈ A) := (mem_filter.mp (mem_filter.mp hi).1).1
  have geo : Separated A q.w (9/5) := by
    refine q.separated (fun i hi => inc i hi) ?_
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact ⟨(ph i hi).trans (ph j hj).symm,hi'.trans hj'.symm⟩
  have high (i) (hi : i ∈ H) : q.p ≤ q.w i := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hi
    have hI := (mem_filter.mp hs).1
    have hh := lt_of_le_of_ne (q.level_bounds i hI).1 (Ne.symm hn)
    rw [q.high_weight hr hd i hI (ph i hs) hh]
    exact le_mul_of_one_le_right q.pp.le hh.le
  have hl := zero_lt_one.trans_le q.hl
  have hm := zero_lt_one.trans_le q.hm
  have ht := q.tp
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  have ht := Manuscript.Assign.eq11 A O H q.w q.pp hu0 hu'
    (fun i hi => (q.weight_pos i (inc i hi)).le)
    (fun i hi => (q.weight_pos i (mem_filter.mp hi).1).le) (q.first_light hlate hu) geo high
  rw [sum_filter,← sum_filter_add_sum_filter_not q.I (fun i => q.phaseOne i = true),
    ← sum_filter_add_sum_filter_not S (fun i => q.h i = 1),← add_assoc]
  rw [sum_filter (s := O),sum_filter (s := A),sum_filter (s := H)] at ht
  exact ht

end Groups

namespace Proposal
variable {q : Groups n k ι} {x : RowData m k} (r : Proposal q x)

/-- Group labels before any signing failures are known. -/
def labels : Finset (ι ⊕ ℝ) :=
  (q.I.filter fun i => (r.retained i).rows.Nonempty).disjSum
    ((dyadicLevels q.mStar).filter fun h => (r.newRows h).Nonempty)

def proposedGroup : ι ⊕ ℝ → Group k := Sum.elim r.retained r.newGroup

theorem left_label {i : ι} : Sum.inl i ∈ r.labels ↔
    i ∈ q.I ∧ (r.retained i).rows.Nonempty := by
  rw [labels,inl_mem_disjSum,mem_filter]

theorem right_label {h : ℝ} : Sum.inr h ∈ r.labels ↔
    h ∈ dyadicLevels q.mStar ∧ (r.newRows h).Nonempty := by
  rw [labels,inr_mem_disjSum,mem_filter]

theorem high_new (hph : r.phaseOne = false) (i : ι ⊕ ℝ) (hi : i ∈ r.labels)
    (ht : (r.proposedGroup i).birth.phaseOne = false) (hh : 1 < (r.proposedGroup i).birth.h) :
    (r.proposedGroup i).age = 0 := by
  cases i with
  | inl i =>
    obtain ⟨hi,hne⟩ := r.left_label.mp hi
    exact (hne.ne_empty (r.phase_two_high hi hph ht hh)).elim
  | inr h => rfl

/-- Extend the histories for the proposed list. The prospective budget
entry B/2 only preserves pB and is never used to compute any weight.
The next budget need not have been chosen. -/
def proposed (hph : r.phaseOne = false) : Groups n k (ι ⊕ ℝ) where
  I := r.labels
  G := r.proposedGroup
  now := q.now+1
  lateStart := q.lateStart
  throughPlateau := q.throughPlateau
  pAt := Function.update q.pAt (q.now+1) (2*q.p)
  BAt := Function.update q.BAt (q.now+1) (q.B/2)
  M := q.M
  Cd := q.Cd
  ht := q.ht
  hl := q.hl
  hcube := q.hcube
  hm := q.hm
  hm' := q.hm'
  grow := q.grow
  grow_le := q.grow_le
  price_pos := by
    intro i hi
    rcases hi.eq_or_lt with h|h
    · rw [h,Function.update_self]
      exact mul_pos (by norm_num) q.pp
    · rw [Function.update_of_ne h.ne]
      exact q.price_pos i (by omega)
  budget_nn := by
    intro i hi
    rcases hi.eq_or_lt with h|h
    · rw [h,Function.update_self]
      exact div_nonneg q.bn (by norm_num)
    · rw [Function.update_of_ne h.ne]
      exact q.budget_nn i (by omega)
  double := by
    intro i hi
    rw [Function.update_of_ne hi.ne]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with h|h
    · rw [h,Function.update_self]
      exact le_rfl
    · rw [Function.update_of_ne (by omega : i+1 ≠ q.now+1)]
      exact q.double i h
  product := by
    intro i hi
    rw [Function.update_of_ne hi.ne,Function.update_of_ne hi.ne]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with h|h
    · rw [h,Function.update_self,Function.update_self,Groups.p,Groups.B]
      exact le_of_eq (by ring)
    · rw [Function.update_of_ne (by omega : i+1 ≠ q.now+1),
        Function.update_of_ne (by omega : i+1 ≠ q.now+1)]
      exact q.product i h
  born := by
    rintro (i|h) hi
    · change (q.G i).birth.step + 1 + ((q.G i).age+1) = q.now+1
      rw [← Nat.add_assoc, q.born i (r.left_label.mp hi).1]
    · rfl
  prices := by
    rintro (i|h) hi
    · have hb := q.born i (r.left_label.mp hi).1
      change (q.G i).birth.p = Function.update q.pAt (q.now+1) (2*q.p) (q.G i).birth.step
      rw [Function.update_of_ne (by omega : (q.G i).birth.step ≠ q.now+1)]
      exact q.prices i (r.left_label.mp hi).1
    · change q.p = Function.update q.pAt (q.now+1) (2*q.p) q.now
      rw [Function.update_of_ne (by omega : q.now ≠ q.now+1)]
      rfl
  budgets := by
    rintro (i|h) hi
    · have hb := q.born i (r.left_label.mp hi).1
      change (q.G i).birth.B = Function.update q.BAt (q.now+1) (q.B/2) (q.G i).birth.step
      rw [Function.update_of_ne (by omega : (q.G i).birth.step ≠ q.now+1)]
      exact q.budgets i (r.left_label.mp hi).1
    · change q.B = Function.update q.BAt (q.now+1) (q.B/2) q.now
      rw [Function.update_of_ne (by omega : q.now ≠ q.now+1)]
      rfl
  unique := by
    rintro (i|h) hi (j|t) hj hs hh
    · exact congrArg Sum.inl (q.unique i (r.left_label.mp hi).1 j (r.left_label.mp hj).1 hs hh)
    · have hb := q.born i (r.left_label.mp hi).1
      change (q.G i).birth.step = q.now at hs
      omega
    · have hb := q.born j (r.left_label.mp hj).1
      change q.now = (q.G j).birth.step at hs
      omega
    · exact congrArg Sum.inr (show h = t from hh)
  plateau := by
    rintro (i|h) hi hp
    · exact q.plateau i (r.left_label.mp hi).1 hp
    · exact (Bool.false_ne_true (hph.symm.trans hp)).elim
  levels := by
    rintro (i|h) hi
    · exact q.levels i (r.left_label.mp hi).1
    · have hh := (r.right_label.mp hi).1
      cases hp : q.throughPlateau
      · exact Or.inr ⟨hph,rfl,by simp [Groups.mStar,hp] at hh; exact hh⟩
      · exact Or.inl (by simp [Groups.mStar,hp] at hh; exact hh)

theorem proposed_rule (hph : r.phaseOne = false) : (r.proposed hph).HighRule :=
  r.high_new hph

theorem proposed_price (hph : r.phaseOne = false) : (r.proposed hph).p = 2*q.p := by
  exact Function.update_self _ _ _

theorem proposed_double (hph : r.phaseOne = false) :
    (r.proposed hph).p = 2*(r.proposed hph).pAt ((r.proposed hph).now-1) := by
  rw [r.proposed_price hph]
  change 2*q.p = 2*Function.update q.pAt (q.now+1) (2*q.p) q.now
  rw [Function.update_of_ne (by omega : q.now ≠ q.now+1)]
  rfl

def proposedWeight (i : ι ⊕ ℝ) : ℝ :=
  (r.proposedGroup i).weight n (q.now+1-q.lateStart) q.Cd

theorem proposed_left (i : ι) :
    r.proposedWeight (.inl i) =
      q.w i * (if q.lateStart ≤ q.now ∧ (q.G i).old n then growth n q.Cd else 1) :=
  q.next_weight i r.keep

theorem proposed_right (h : ℝ) :
    r.proposedWeight (.inr h) = (r.birth h).weight n :=
  Group.assign_weight _ _ _ _

/-- Equation (11) for the proposed groups, before any failures. -/
theorem eq11 (hph : r.phaseOne = false) (hlate : q.lateStart ≤ q.now+1) {u : ℝ}
    (hu : 1/(q.M*L n*T n) ≤ u) (hu' : u ≤ 1) :
    (∑ i ∈ r.labels with r.proposedWeight i < u*(2*q.p), r.proposedWeight i) ≤
      4*u*(2*q.p) := by
  have h := (r.proposed hph).eq11 hlate (r.proposed_rule hph) (r.proposed_double hph) hu hu'
  rw [r.proposed_price] at h
  exact h

theorem labels_cover :
    r.labels.biUnion (fun i => (r.proposedGroup i).rows) = univ \ r.X := by
  rw [← r.proposals_cover]
  ext j
  rw [mem_biUnion,mem_union,mem_biUnion,mem_biUnion]
  constructor
  · rintro ⟨i|h,hi,hj⟩
    · exact Or.inr ⟨i,(r.left_label.mp hi).1,hj⟩
    · exact Or.inl ⟨h,(r.right_label.mp hi).1,hj⟩
  · rintro (⟨h,hh,hj⟩|⟨i,hi,hj⟩)
    · exact ⟨.inr h,r.right_label.mpr ⟨hh,j,hj⟩,hj⟩
    · exact ⟨.inl i,r.left_label.mpr ⟨hi,j,hj⟩,hj⟩

theorem labels_disjoint (i : ι ⊕ ℝ) (hi : i ∈ r.labels)
    (j : ι ⊕ ℝ) (hj : j ∈ r.labels) (hn : i ≠ j) :
    Disjoint (r.proposedGroup i).rows (r.proposedGroup j).rows := by
  apply disjoint_left.mpr
  intro a ha hb
  cases i <;> cases j
  · exact disjoint_left.mp (r.rows.disjoint _ (r.left_label.mp hi).1
      _ (r.left_label.mp hj).1 (fun e => hn (congrArg Sum.inl e)))
      (r.mem_retained.mp ha).1 (r.mem_retained.mp hb).1
  · exact (r.mem_retained.mp ha).2.2 (r.mem_new.mp hb).1
  · exact (r.mem_retained.mp hb).2.2 (r.mem_new.mp ha).1
  · exact disjoint_left.mp (r.new_disjoint (fun e => hn (congrArg Sum.inr e))) ha hb

theorem labels_matrix (i : ι ⊕ ℝ) (hi : i ∈ r.labels) :
    x.frameOn r.F₁ (r.proposedGroup i).rows r.target (r.C*r.proposedWeight i) := by
  cases i with
  | inl i => exact r.proposed_retain_matrix (r.left_label.mp hi).1
  | inr h => exact r.proposed_new_matrix (r.right_label.mp hi).1

end Proposal
end Slicing.Paper
end
end

@[expose] public section

/-! # §1. The charge before signing, equations (10) and (12) -/
noncomputable section
namespace Slicing.Paper.Proposal
open Finset RealMove Manuscript.Assign
open scoped Classical
variable {n m k : ℕ} {ι : Type*} {q : Groups n k ι} {x : RowData m k}
  (r : Proposal q x) {V : ℝ}

/-- Input hypotheses for (10). The exception estimate follows from (5)
on noninitial inputs. -/
structure Counts : Prop where
  hc : 1 ≤ r.C
  exc : (q.exceptional.card:ℝ) ≤ q.B
  high : q.HighRule
  budget : ∀ i < q.now, q.BAt i ≤ 2*q.BAt (i+1)
  phase : r.phaseOne = true → ∀ i ∈ q.I, q.phaseOne i = true
  early : r.phaseOne = true → q.throughPlateau = true

theorem fourth (ht : 0 < T n) : (T n ^ (1/4:ℝ))^4 = T n := by
  rw [← Real.rpow_mul_natCast ht.le, show (1/4:ℝ)*((4:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one]

def incoming (h : r.Counts) :
    Incoming r.bandK q.M (q.M*T n^4) (T n^(1/4:ℝ)) q.B r.E where
  old := r.oneBand
  unit := r.twoBand
  unit_ratio := r.twoBand_one
  exceptions := q.exceptional.card
  exc := h.exc.trans (le_mul_of_one_le_left q.bn (by linarith only [h.hc,r.bandK_ge]))
  high := q.mStar
  high_ge := q.star_ge
  forced := r.forcedCount
  prev := r.prev h.high h.budget r.bandK_ge
  new := (r.newRows 1).card
  partition := r.partition h.phase
  hk := r.bandK_pos.le
  hm := q.hm
  hx := Real.one_le_rpow q.tg (by norm_num)
  hd := q.first_ge
  hD := by
    rw [mul_pow, ← pow_mul, show (2:ℕ)*8 = 4*4 by decide, pow_mul _ 4 4, fourth q.tp]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ q.hm (by decide)) (by positivity)
  hb := q.bn
  he := r.band_energy

theorem charge_higher (t : ℝ) (ht : t ∈ (dyadicLevels q.mStar).erase 1) :
    ((r.newRows t).card:ℝ) ≤ r.bandK*q.B/t := by
  obtain ⟨hn,hh⟩ := mem_erase.mp ht
  exact (r.higher hh hn).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right r.bandK_ge q.bn)
    (zero_le_one.trans (dyadic_bounds q.star_ge hh).1))

theorem eq10_one (h : r.Counts) (ho : r.phaseOne = true) (hv : q.B+r.E ≤ V) :
    r.charged ≤ 550*r.bandK*q.M*T n^(3/4:ℝ)*(q.p*V) := by
  have hs : q.mStar = q.M*T n^4 := by rw [Groups.mStar,ite_eq_left (h.early ho)]
  rw [r.charged_one ho,hs]
  have hc := r.charge_higher
  rw [hs] at hc
  exact (r.incoming h).eq10_one (N := fun t => ((r.newRows t).card:ℝ))
    q.pp.le hv (fourth q.tp) hc

theorem eq10_two (h : r.Counts) (ho : r.phaseOne = false) (hv : q.B+r.E ≤ V) :
    r.charged ≤ 528*r.bandK*q.M*T n*(q.p*V) := by
  rw [r.charged_two ho]
  exact (r.incoming h).eq10_two (N := fun t => ((r.newRows t).card:ℝ))
    q.pp.le hv (fourth q.tp) (L := L n) rfl q.star_ge q.star_le r.charge_higher

/-- Weight offered at level one in phase two, before failures are known. -/
def Mone := 2*q.p*((r.newRows 1).card:ℝ)

theorem eq12_late (h : r.Counts) (hlate : q.lateStart ≤ q.now) (hv : q.B+r.E ≤ V) :
    r.Mone ≤ 414*r.bandK*q.M*(q.p*V) := by
  have hx : T n^(1/4:ℝ) ≤ L n :=
    (Real.rpow_le_rpow_of_exponent_le q.tg (by norm_num : (1/4:ℝ) ≤ 3)).trans
      (by rw [Real.rpow_ofNat]; exact q.hcube)
  refine (r.incoming h).eq12_late q.pp.le hv hx ?_
  intro t _
  refine r.oneBand_all t (P := fun f => f ≤ 1/L n^20) ?_
  intro i hi
  obtain ⟨hi,hp,_⟩ := mem_filter.mp hi
  exact q.one_late_ratio i hi hp hlate

theorem first_weight (h : r.Counts) {i : ℕ} (hi : i ≤ plateauEnd n)
    (hage : ∀ j ∈ q.I, q.phaseOne j = true → i ≤ (q.G j).age)
    {W : ℝ} (hw : q.p*q.B ≤ W) :
    r.Mone ≤ 414*r.bandK*q.M*W + 502*r.bandK*q.M^2*T n*W*Slicing.Manuscript.Assign.decay i +
      50214*r.bandK*q.M^2*T n*(q.p*(aTwo n i*r.E)) := by
  have lp := zero_lt_one.trans_le q.hl
  have ha := aTwo_through lp q.ht hi
  have had := decay_through lp q.ht hi
  have hk := r.bandK_pos
  have hm := q.hm
  have hm' := zero_lt_one.trans_le hm
  have hw' := (mul_nonneg q.pp.le q.bn).trans hw
  have he := r.band_energy
  rcases le_total q.now q.lateStart with hl|hl
  · refine le_trans ((r.incoming h).early (fourth q.tp) q.pp.le hw ha had ?_) ?_
    · intro t _
      refine r.oneBand_all t
        (P := fun f => f*2^i ≤ T n^(1/4:ℝ)*(q.M*(T n^(1/4:ℝ))^2)^10) ?_
      intro j hj
      obtain ⟨hj,hp,_⟩ := mem_filter.mp hj
      exact q.one_age j hj hp i (hage j hj hp) hl
    · exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_left hm hk.le,hk] :
          14*r.bandK ≤ 414*r.bandK*q.M) hw') _) _

  · have ht := q.tp
    have hp := q.pp
    have hd := decay_pos i
    have hmta := one_le_mul_of_one_le_of_one_le hm ((div_le_iff₀ ht).mp ha)
    have hl := r.eq12_late h hl (le_refl _)
    linarith only [hl, mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 414*r.bandK*q.M),
      mul_le_mul_of_nonneg_left hmta (by positivity : 0 ≤ r.bandK*q.M*q.p*r.E),
      show 0 ≤ r.bandK*q.M*q.p*r.E by positivity,
      show 0 ≤ r.bandK*q.M^2*T n*W*Slicing.Manuscript.Assign.decay i by positivity]


/-- The prefix may end at an unfinished move. We allow the group type
and the free dimension to vary with the input. W bounds pB on it. -/
theorem eq12_prefix {n s : ℕ} {M K W : ℝ} {p B E first : ℕ → ℝ}
    (hT : 100 ≤ T n) (hm : 1 ≤ M) (hk : 0 ≤ K) (hw : 0 ≤ W)
    (hs : s ≤ plateauEnd n + 1)
    (hw' : ∀ i < s, p i * B i ≤ W)
    (hr : ∀ i < s, ∃ (k m : ℕ) (ι : Type) (q : Groups n k ι) (x : RowData m k)
        (r : Proposal q x), r.Counts ∧ r.phaseOne = false ∧
        (∀ j ∈ q.I, q.phaseOne j = true → i ≤ (q.G j).age) ∧
        r.bandK = K ∧ q.M = M ∧ p i = q.p ∧ B i = q.B ∧ E i = r.E ∧ first i = r.Mone) :
    (∑ i ∈ range s, first i) ≤ 195928*K*M^2*T n *
      (W + ∑ i ∈ range s, p i*(aTwo n i*E i)) := by
  have ht : 0 < T n := by linarith only [hT]
  have hm' := zero_lt_one.trans_le hm
  have hh (i : ℕ) (hi : i ∈ range s) :
      first i ≤ 414*K*M*W + 502*K*M^2*T n*W*Slicing.Manuscript.Assign.decay i +
        50214*K*M^2*T n*(p i*(aTwo n i*E i)) ∧ 0 ≤ p i*(aTwo n i*E i) := by
    have his := mem_range.mp hi
    obtain ⟨k,m,ι,q,x,r,h,_,ha,hK,hM,hp,hB,he,hf⟩ := hr i his
    have hwi := hw' i his
    rw [hp,hB] at hwi
    rw [hf,hp,he,← hK,← hM]
    exact ⟨r.first_weight h (by omega) ha hwi, mul_nonneg q.pp.le
      (mul_nonneg (aTwo_pos (zero_lt_one.trans_le q.hl) hT i).le r.band_energy)⟩
  have he := sum_nonneg (fun i hi => (hh i hi).2)
  have hsum := sum_le_sum fun i hi => (hh i hi).1
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum,← mul_sum] at hsum
  have hlen : (s:ℝ) ≤ 352*T n := by
    apply le_trans _ (plateauEnd_bound hT)
    exact_mod_cast hs
  have hlen' := hlen.trans (le_mul_of_one_le_right (by positivity) hm)
  linarith only [hsum,mul_le_mul_of_nonneg_right hlen' (by positivity : 0 ≤ 414*K*M*W),
    mul_le_mul_of_nonneg_left (sum_decay s) (by positivity : 0 ≤ 502*K*M^2*T n*W),
    mul_nonneg (by positivity : 0 ≤ K*M^2*T n) he]

end Slicing.Paper.Proposal
end
end

@[expose] public section

/-! # Restricting a family to a signed face, pages 1–2
Fixed coordinates remain in the ambient index set. Their normal
entries vanish. This implements extension of tests by zero. -/
noncomputable section
namespace Slicing.Paper
open Finset Manuscript
variable {f : Family}

structure SignedFace (f : Family) where
  fixed : Finset (Fin f.n)
  x : Fin f.n → ℝ
  free : fixed ≠ univ
  pinned : ∀ i ∈ fixed, |x i| = 1
  inside : ∀ i ∉ fixed, |x i| ≤ 1/10

namespace SignedFace
variable (s : SignedFace f)

def length (j : Fin f.k) := massFree (f.a j) s.fixed

theorem length_pos (j) : 0 < s.length j := free_pos (f.normal j) s.free

def rows (t : Fin f.k → ℝ) : RowData f.n f.k where
  v := fun j => onFace (f.a j) s.fixed
  ell := fun j => score (f.a j) (f.b j) s.x / s.length j
  target := t

variable (t : Fin f.k → ℝ)

theorem unit (j) : (∑ i, ((s.rows t).v j i)^2) = 1 :=
  onFace_unit (s.length_pos j)

theorem fixed_zero (j i) (hi : i ∈ s.fixed) : (s.rows t).v j i = 0 := ite_eq_left hi

theorem free_nonzero (j i) (hi : i ∉ s.fixed) : (s.rows t).v j i ≠ 0 := by
  change onFace _ _ _ ≠ _
  rw [onFace,ite_eq_right hi]
  exact div_ne_zero (f.normal j i) (s.length_pos j).ne'

theorem box (i) : |s.x i| ≤ 1 := by
  by_cases hi : i ∈ s.fixed
  · exact (s.pinned i hi).le
  exact (s.inside i hi).trans (by norm_num)

theorem target {C c₁ : ℝ} (hn : (s.fixed.card:ℝ) ≤ C*f.k/Paper.price f.n f.D)
    (ht : ∀ j, 0 < t j) (hg : ∀ j, c₁*t j ≤ |(s.rows t).ell j|)
    (hc : (s.rows t).columns univ (c₁/100)) : f.TargetFace C c₁ := by
  refine ⟨s.fixed,s.x,fun j => s.length j*t j,hn,s.box,s.pinned,
    fun j => mul_pos (s.length_pos j) (ht j),?_,?_⟩
  · intro j
    have h := hg j
    change c₁*t j ≤ |score _ _ _ / s.length j| at h
    rw [abs_div,abs_of_pos (s.length_pos j),le_div_iff₀ (s.length_pos j)] at h
    exact le_trans (le_of_eq (by ring)) h
  · intro i hi
    refine le_trans ?_ (hc i)
    apply sum_le_sum
    intro j _
    simp only [RowData.c,rows,onFace,ite_eq_right hi,length,div_mul_eq_div_div,le_refl]

theorem before {D : Fin f.n → ℝ} (hd : ∀ i ∈ s.fixed, D i = 0) (j) :
    (s.rows t).g D j = score (f.a j) (f.b j) (s.x+D) / s.length j := by
  have hw (i) : f.a j i * D i / s.length j = (s.rows t).v j i * D i := by
    by_cases hi : i ∈ s.fixed
    · simp [hd i hi]
    simp only [rows,onFace,ite_eq_right hi,length,div_mul_eq_mul_div]
  unfold RowData.g
  change score _ _ _ / s.length j + _ = _
  simp only [score,Pi.add_apply,mul_add,sum_add_distrib,sub_div,add_div,sum_div,hw]
  ring

/-- A restriction changes the coordinates in J to their chosen signs. -/
structure Step (s y : SignedFace f) where
  D : Fin f.n → ℝ
  J : Finset (Fin f.n)
  fresh : Disjoint s.fixed J
  fixed : y.fixed = s.fixed ∪ J
  zero : ∀ i ∈ s.fixed, D i = 0
  outside : ∀ i ∉ J, y.x i = s.x i + D i

namespace Step
variable {s y : SignedFace f} (r : Step s y)

include r in
theorem old (i) (hi : i ∈ s.fixed) : y.x i = s.x i := by
  rw [r.outside i (disjoint_left.mp r.fresh hi),r.zero i hi,add_zero]

def ratio (_r : Step s y) (j) := y.length j / s.length j

theorem ratio_pos (j) : 0 < r.ratio j := div_pos (y.length_pos j) (s.length_pos j)

theorem ratio_le (j) : r.ratio j ≤ 1 := by
  apply (div_le_one (s.length_pos j)).mpr
  apply Real.sqrt_le_sqrt
  rw [r.fixed]
  exact sum_le_sum_of_subset_of_nonneg
    (sdiff_subset_sdiff (Subset.refl _) subset_union_left) (fun _ _ _ => sq_nonneg _)

def rescale (t : Fin f.k → ℝ) (j) := t j / r.ratio j

theorem after (j) :
    (s.rows t).after r.D r.J (s.x+r.D) y.x j =
      r.ratio j * (y.rows (r.rescale t)).ell j := by
  rw [RowData.after,s.before t r.zero,ratio]
  change _ = y.length j / s.length j * (score _ _ _ / y.length j)
  rw [show y.length j / s.length j * (score (f.a j) (f.b j) y.x / y.length j) =
    score (f.a j) (f.b j) y.x / s.length j by have := y.length_pos j; field_simp]
  rw [add_comm,← eq_sub_iff_add_eq,← sub_div]
  simp only [score,sub_sub_sub_cancel_right,← sum_sub_distrib,sum_div]
  rw [← sum_subset (subset_univ r.J) (fun i _ hi => by simp [r.outside i hi])]
  apply sum_congr rfl
  intro i hi
  have hn : i ∉ s.fixed := fun h => disjoint_left.mp r.fresh h hi
  simp only [rows,onFace,ite_eq_right hn,length,div_mul_eq_mul_div,mul_sub,sub_div]

theorem columns (j i) (hi : i ∉ y.fixed) :
    (y.rows (r.rescale t)).c j i = (s.rows t).c j i := by
  have hs : i ∉ s.fixed := fun h => hi (by rw [r.fixed]; exact mem_union_left _ h)
  simp only [RowData.c,rows,rescale,ratio,onFace,ite_eq_right hi,ite_eq_right hs]
  have hm := y.length_pos j
  change f.a j i / y.length j / (t j / (y.length j / s.length j)) = f.a j i / s.length j / t j
  rw [div_div_eq_mul_div,div_mul_div_comm,mul_comm (y.length j) (s.length j),
    mul_div_mul_right _ _ hm.ne']

theorem gap (j) {c₁ : ℝ} (h : c₁*t j ≤ |(s.rows t).after r.D r.J (s.x+r.D) y.x j|) :
    c₁ * r.rescale t j ≤ |(y.rows (r.rescale t)).ell j| := by
  rw [r.after,abs_mul,abs_of_pos (r.ratio_pos _)] at h
  rwa [rescale,← mul_div_assoc,div_le_iff₀' (r.ratio_pos _)]

end Step
end SignedFace
end Slicing.Paper
end
end

@[expose] public section

/-! # §1, pages 2–3. Targets, exceptional rows and column bounds

Here n is the original dimension and m is the number of free coordinates.
A missing target is encoded by zero. The unprotected matrix is therefore
defined separately in units √p, independently of the target matrix. -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {n m k : ℕ} {ι : Type*}

/-- The stage is that of the input being prepared, including at the
transition to the first late input. Initialization belongs to first. -/
inductive RowStage where
  | first | second | earlyTwo | lateTwo
  deriving DecidableEq

def RowStage.early (s : RowStage) := s ≠ .lateTwo

structure RowWidths (n : ℕ) where
  D : ℝ
  ce : ℝ
  cw : ℝ
  cu : ℝ
  J : ℝ
  hd : 1 < D
  he : 0 < ce
  hw : 0 < cw
  hu : 0 < cu
  hj : 1 ≤ J

namespace RowWidths
variable (w : RowWidths n)

def δ₀ := w.ce / (L n * T n)
def δ₁ := w.ce * price n w.D * T n ^ (3/2:ℝ)
def W₀ := w.cw * w.δ₀
def W₁ := w.cw * w.δ₁
def σ (n : ℕ) (p : ℝ) := 1 / L n^3 / Real.sqrt p

def Wu : RowStage → ℝ
  | .first => w.cu * price n w.D * Real.sqrt (T n) / Real.sqrt w.J
  | .second => w.cu * price n w.D * Real.sqrt (T n)
  | .earlyTwo => w.W₁
  | .lateTwo => w.cu * price n w.D * Real.sqrt (T n)

def δu : RowStage → ℝ
  | .lateTwo => w.ce * price n w.D * Real.sqrt (T n)
  | _ => w.δ₁

def ordinaryWidth (s : RowStage) (C : ℝ) :=
  if s = .lateTwo then C * eta n w.D else w.W₁

theorem δu_early {s : RowStage} (h : s.early) : w.δu s = w.δ₁ := by
  cases s <;> first | rfl | exact (h rfl).elim

theorem ordinaryWidth_early {s : RowStage} (h : s.early) (C : ℝ) :
    w.ordinaryWidth s C = w.W₁ := ite_eq_right h

theorem restart₁ : Real.sqrt w.J * w.Wu .first = w.Wu .second := by
  have hj := Real.sqrt_pos.mpr (zero_lt_one.trans_le w.hj)
  exact mul_div_cancel₀ _ hj.ne'

theorem δ₁_eq (ht : 0 < T n) : w.δ₁ = T n * w.δu .lateTwo := by
  rw [δ₁,δu,Real.sqrt_eq_rpow,show (3/2:ℝ) = 1 + 1/2 by norm_num,Real.rpow_add ht,
    Real.rpow_one]
  ring

theorem restart₂ (hl : 0 < L n) (ht : 1 < T n)
    (hj : Real.sqrt w.J * w.cu ≤ w.cw * w.ce * T n) :
    Real.sqrt w.J * w.Wu .second ≤ w.Wu .earlyTwo := by
  have ht' := zero_lt_one.trans ht
  have hp := price_pos hl ht w.hd
  rw [Wu,Wu,W₁,w.δ₁_eq ht',δu]
  convert mul_le_mul_of_nonneg_right hj
    (mul_nonneg hp.le (Real.sqrt_nonneg (T n))) using 1 <;> ring

end RowWidths

namespace Groups
variable {q : Groups n k ι} {x : RowData m k} {c₁ C multiplier : ℝ}

def oldRows (q : Groups n k ι) :=
  (q.I.filter (fun i => (q.G i).old n)).biUnion fun i => (q.G i).rows

theorem oldRows_subset (q : Groups n k ι) : q.oldRows ⊆ q.ordinary := by
  intro j hj
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨i,(mem_filter.mp hi).1,hj⟩

theorem Rows.ordinary_target (h : q.Rows x c₁ C multiplier)
    {j : Fin k} (hj : j ∈ q.ordinary) :
    0 < x.target j ∧ c₁*x.target j ≤ |x.ell j| := by
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  exact ⟨(h.eq1 i hi).positive j hj,(h.eq1 i hi).gap j hj⟩

theorem Rows.all_targets (h : q.Rows x c₁ C multiplier) (hE : q.exceptional = ∅) :
    ∀ j, 0 < x.target j ∧ c₁*x.target j ≤ |x.ell j| := by
  intro j
  apply h.ordinary_target
  by_contra hj
  have he : j ∈ q.exceptional := mem_sdiff.mpr ⟨mem_univ _,hj⟩
  simp [hE] at he

/-- The protected rows have targets. Deferred and unprotected rows have
no target. The disjoint union of these three sets is exactly E. -/
structure Exceptions (q : Groups n k ι) (x : RowData m k) where
  prot : Finset (Fin k)
  deferred : Finset (Fin k)
  unprotected : Finset (Fin k)
  cover : prot ∪ (deferred ∪ unprotected) = q.exceptional
  disjoint : Disjoint prot (deferred ∪ unprotected)
  disjoint_du : Disjoint deferred unprotected
  protect : ∀ j ∈ prot, 1 / Real.sqrt q.p ≤ x.target j ∧ x.target j ≤ |x.ell j|
  omitted : ∀ j ∈ deferred ∪ unprotected, x.target j = 0

namespace Exceptions
variable (r : q.Exceptions x)

abbrev E (_ : q.Exceptions x) := q.exceptional
def e := r.E.card
def ed := r.deferred.card

theorem card : r.e = r.prot.card + (r.deferred.card + r.unprotected.card) := by
  rw [e,E,← r.cover,card_union_of_disjoint r.disjoint,card_union_of_disjoint r.disjoint_du]

theorem ed_le : r.ed ≤ q.exceptional.card := by
  change r.deferred.card ≤ r.e
  rw [r.card]
  omega

theorem prot_pos {j : Fin k} (hj : j ∈ r.prot) : 0 < x.target j :=
  (one_div_pos.mpr (Real.sqrt_pos.mpr q.pp)).trans_le (r.protect j hj).1

theorem partition : q.ordinary ∪ (r.prot ∪ (r.deferred ∪ r.unprotected)) = univ := by
  rw [r.cover,exceptional,union_sdiff_self_eq_union]
  simp

theorem ordinary_disjoint : Disjoint q.ordinary (r.prot ∪ (r.deferred ∪ r.unprotected)) := by
  rw [r.cover,exceptional]
  exact disjoint_sdiff_self_right

theorem ordinary_prot : Disjoint q.ordinary r.prot :=
  r.ordinary_disjoint.mono_right subset_union_left

theorem assigned_disjoint :
    Disjoint (q.ordinary ∪ r.prot) (r.deferred ∪ r.unprotected) :=
  disjoint_union_left.mpr ⟨r.ordinary_disjoint.mono_right subset_union_right,r.disjoint⟩

theorem target_on (h : q.Rows x c₁ C multiplier) {j : Fin k}
    (hj : j ∈ q.ordinary ∪ r.prot) :
    0 < x.target j ∧ min c₁ 1*x.target j ≤ |x.ell j| := by
  rcases mem_union.mp hj with hj|hj
  · obtain ⟨hp,hg⟩ := h.ordinary_target hj
    exact ⟨hp,(mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans hg⟩
  · have hp := r.prot_pos hj
    exact ⟨hp,(mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans
      (by simpa using (r.protect j hj).2 : 1*x.target j ≤ |x.ell j|)⟩

theorem target_zero_iff (h : q.Rows x c₁ C multiplier) (j : Fin k) :
    x.target j = 0 ↔ j ∈ r.deferred ∪ r.unprotected := by
  refine ⟨fun hj => ?_, r.omitted j⟩
  have hm : j ∈ (q.ordinary ∪ r.prot) ∪ (r.deferred ∪ r.unprotected) := by
    rw [union_assoc,r.partition]
    exact mem_univ _
  exact (mem_union.mp hm).resolve_left (fun hs => (r.target_on h hs).1.ne' hj)

theorem target_pos_iff (h : q.Rows x c₁ C multiplier) (j : Fin k) :
    0 < x.target j ↔ j ∈ q.ordinary ∪ r.prot := by
  refine ⟨fun hj => ?_,fun hm => (r.target_on h hm).1⟩
  have hm : j ∈ (q.ordinary ∪ r.prot) ∪ (r.deferred ∪ r.unprotected) := by
    rw [union_assoc,r.partition]
    exact mem_univ _
  exact (mem_union.mp hm).resolve_right (fun hs => hj.ne' (r.omitted j hs))


theorem empty_iff : r.E = ∅ ↔ r.prot = ∅ ∧ r.deferred = ∅ ∧ r.unprotected = ∅ := by
  rw [E,← r.cover]
  simp

/-- The row lists and scores used for (4) and (5) are precisely those
of the current input. -/
structure Matches (d : LogData m k) : Prop where
  v : d.v = x.v
  ell : d.ell = x.ell
  p : d.p = q.p
  L_eq : d.L = L n
  T_eq : d.T = T n
  exceptional : d.E = r.E
  deferred : d.ed = r.ed

variable {r} {d : LogData m k} {B : ℝ}

theorem Matches.betaPlus (h : r.Matches d) :
    d.betaPlus = d.beta + d.Cf*T n*r.e + d.Ch*T n*r.ed + d.Φ := by
  rw [LogData.betaPlus,h.T_eq,h.exceptional,h.deferred]
  rfl

theorem Matches.counts (h : r.Matches d) (hb : d.betaPlus ≤ B) :
    (r.ed:ℝ) ≤ r.e ∧ (r.e:ℝ) ≤ B := by
  simpa only [h.exceptional,h.deferred,e] using d.exception_count hb

theorem Matches.exception_bound (h : r.Matches d) (hb : d.betaPlus ≤ B) :
    d.Cf*T n*r.e ≤ B := by
  have hh := d.extra_nn
  rw [h.T_eq,h.deferred] at hh
  rw [h.betaPlus] at hb
  linarith only [d.beta_nonneg, hh, hb]

theorem Matches.no_exceptions (h : r.Matches d) (hb : d.betaPlus ≤ B) (hB : B < 1) :
    r.E = ∅ := by
  have hl := (h.counts hb).2.trans_lt hB
  have he : r.e < 1 := by exact_mod_cast hl
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ he))

theorem Matches.terminal_targets (h : r.Matches d) (hr : q.Rows x c₁ C multiplier)
    (hb : d.betaPlus ≤ B) (hB : B < 1) :
    ∀ j, 0 < x.target j ∧ c₁*x.target j ≤ |d.ell j| := by
  rw [h.ell]
  exact hr.all_targets (h.no_exceptions hb hB)

end Exceptions
end Groups

namespace RowData
variable (x : RowData m k)

def rawColumns (S : Finset (Fin k)) (p W : ℝ) : Prop :=
  ∀ i, (∑ j ∈ S, (Real.sqrt p * x.v j i)^2) ≤ W^2

theorem rawColumns_iff (S : Finset (Fin k)) {p W : ℝ} (hp : 0 ≤ p) :
    x.rawColumns S p W ↔ ∀ i, p * (∑ j ∈ S, (x.v j i)^2) ≤ W^2 := by
  simp only [rawColumns,mul_pow,Real.sq_sqrt hp,Finset.mul_sum]

theorem rawColumns_scale {S : Finset (Fin k)} {p W J W' : ℝ}
    (h : x.rawColumns S p W) (hp : 0 ≤ p) (hj : 0 ≤ J)
    (hw : 0 ≤ W) (hle : Real.sqrt J * W ≤ W') : x.rawColumns S (J*p) W' := by
  rw [x.rawColumns_iff S hp] at h
  rw [x.rawColumns_iff S (mul_nonneg hj hp)]
  intro i
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (h i) hj).trans
  simpa only [mul_pow,Real.sq_sqrt hj] using
    (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg J) hw) hle 2)

end RowData

namespace Groups.Exceptions
variable {q : Groups n k ι} {x : RowData m k} {c₁ C multiplier : ℝ}
variable (r : q.Exceptions x)

/-- The four column requirements from §1. The late ordinary conditions
record the two consequences of the deletion bounds of §7. -/
structure Caps (w : RowWidths n) (s : RowStage) (C : ℝ) : Prop where
  protected_cap : x.columns r.prot w.W₀
  unprotected_cap : x.rawColumns r.unprotected q.p (w.Wu s)
  ordinary_cap : x.columns q.ordinary (w.ordinaryWidth s C)
  old_cap : s = .lateTwo → x.columns q.oldRows (oldWidth n)

/-- A zero target contributes zero to the target matrix, even though
an unprotected row still contributes to the separate raw matrix. -/
theorem split_target_column (i : Fin m) :
    (∑ j, (x.c j i)^2) =
      (∑ j ∈ q.ordinary, (x.c j i)^2) + ∑ j ∈ r.prot, (x.c j i)^2 := by
  have hz : (∑ j ∈ r.deferred ∪ r.unprotected, (x.c j i)^2) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [RowData.c,r.omitted j hj]
  rw [← r.partition,sum_union r.ordinary_disjoint,sum_union r.disjoint,hz,add_zero]

/-- The matrix in which all nondeferred rows occur once in their
respective units. -/
def scaled (j : Fin k) (i : Fin m) :=
  if j ∈ r.unprotected then Real.sqrt q.p * x.v j i else x.c j i

theorem split_scaled_column (i : Fin m) :
    (∑ j, (r.scaled j i)^2) =
      (∑ j, (x.c j i)^2) + ∑ j ∈ r.unprotected, (Real.sqrt q.p * x.v j i)^2 := by
  rw [← sum_add_sum_compl r.unprotected (fun j => (r.scaled j i)^2),add_comm]
  congr 1
  · rw [← sum_add_sum_compl r.unprotected (fun j => (x.c j i)^2)]
    have hz : (∑ j ∈ r.unprotected, (x.c j i)^2) = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [RowData.c,r.omitted j (mem_union_right _ hj)]
    rw [hz,zero_add]
    exact sum_congr rfl (fun j hj => by simp [scaled,mem_compl.mp hj])
  · exact sum_congr rfl (fun j hj => by simp [scaled,hj])

variable {r} {w : RowWidths n} {s : RowStage} {A : ℝ}

theorem Caps.target_columns (h : r.Caps w s A) (i : Fin m) :
    (∑ j, (x.c j i)^2) ≤ (w.ordinaryWidth s A)^2 + w.W₀^2 := by
  rw [r.split_target_column]
  exact add_le_add (h.ordinary_cap i) (h.protected_cap i)

theorem Caps.early_target_columns (h : r.Caps w s A) (hs : s.early) (i : Fin m) :
    (∑ j, (x.c j i)^2) ≤ w.W₁^2 + w.W₀^2 := by
  simpa only [w.ordinaryWidth_early hs] using h.target_columns i

theorem Caps.early_columns (h : r.Caps w s A) (hs : s.early) (i : Fin m) :
    (∑ j, (r.scaled j i)^2) ≤ w.W₁^2 + w.W₀^2 + (w.Wu s)^2 := by
  rw [r.split_scaled_column]
  exact add_le_add (h.early_target_columns hs i) (h.unprotected_cap i)

theorem Caps.late_columns (h : r.Caps w .lateTwo A) (i : Fin m) :
    (∑ j, (r.scaled j i)^2) ≤ (A*eta n w.D)^2 + w.W₀^2 + (w.Wu .lateTwo)^2 := by
  rw [r.split_scaled_column]
  exact add_le_add (h.target_columns i) (h.unprotected_cap i)

theorem Caps.all_columns (h : r.Caps w s A) (hE : r.E = ∅) :
    x.columns univ (w.ordinaryWidth s A) := by
  have he := r.partition
  rw [r.cover, show q.exceptional = ∅ from hE,union_empty] at he
  exact he ▸ h.ordinary_cap

theorem Caps.terminal (h : r.Caps w s A) {d : LogData m k} (hd : r.Matches d)
    (hr : q.Rows x c₁ C multiplier) {B : ℝ} (hb : d.betaPlus ≤ B) (hB : B < 1) :
    (∀ j, 0 < x.target j ∧ c₁*x.target j ≤ |d.ell j|) ∧
      x.columns univ (w.ordinaryWidth s A) :=
  ⟨hd.terminal_targets hr hb hB,h.all_columns (hd.no_exceptions hb hB)⟩

end Groups.Exceptions
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 1, page 2. The two runs of phase one
Each run's input indices start at zero. The first crossing is an output,
so a run of length m uses exactly the input indices 0 through m - 1.
The symbol q denotes λ, and J denotes the fixed restart multiplier.
-/
noncomputable section
namespace Slicing.Paper
open Finset
variable {n i m : ℕ} {Λ H q J : ℝ}

def phaseOnePrice (Λ : ℝ) (i : ℕ) := Λ*(2:ℝ)^i
def phaseOneD (n i : ℕ) := min ((1.04:ℝ)^i) (T n)
def phaseOneA (n i : ℕ) := max (1/(100*phaseOneD n i)) (1/T n)
def phaseOneRadius (n : ℕ) (Λ : ℝ) (i : ℕ) :=
  phaseOneD n i * Λ / (9 * phaseOnePrice Λ i)
def phaseOneGamma (cR Λ : ℝ) := cR * Λ^2

def phaseOneLength (Λ H : ℝ) := ⌈Real.log (H/Λ) / Real.log 2⌉₊
def phaseOneSteps (Λ H : ℝ) := List.range (phaseOneLength Λ H)
def phaseOneOutput (Λ H : ℝ) := phaseOnePrice Λ (phaseOneLength Λ H)
def secondStart (n : ℕ) (q J : ℝ) := J * phaseOneOutput q (q*T n^3)
def phaseTwoStart (n : ℕ) (q J : ℝ) :=
  J * phaseOneOutput (secondStart n q J) (L n^220)

theorem phaseOnePrice_zero (Λ : ℝ) : phaseOnePrice Λ 0 = Λ := by simp [phaseOnePrice]

theorem phaseOnePrice_succ (Λ : ℝ) (i : ℕ) :
    phaseOnePrice Λ (i+1) = 2*phaseOnePrice Λ i := by
  rw [phaseOnePrice,phaseOnePrice,pow_succ]
  ring

theorem phaseOneSteps_length (Λ H : ℝ) :
    (phaseOneSteps Λ H).length = phaseOneLength Λ H := by simp [phaseOneSteps]

theorem phaseOneLength_le (hΛ : 0 < Λ) (hH : 0 < H) (i : ℕ) :
    phaseOneLength Λ H ≤ i ↔ H ≤ phaseOnePrice Λ i := by
  rw [phaseOneLength,Nat.ceil_le,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)),
    ← Real.log_pow,Real.log_le_log_iff (div_pos hH hΛ) (by positivity),
    div_le_iff₀ hΛ,phaseOnePrice,mul_comm]

theorem phaseOneSteps_mem (hΛ : 0 < Λ) (hH : 0 < H) (i : ℕ) :
    i ∈ phaseOneSteps Λ H ↔ phaseOnePrice Λ i < H := by
  rw [phaseOneSteps,List.mem_range,← not_le,phaseOneLength_le hΛ hH,not_le]

theorem phaseOneD_bounds (hT : 1 ≤ T n) (i : ℕ) :
    1 ≤ phaseOneD n i ∧ phaseOneD n i ≤ T n :=
  ⟨le_min (one_le_pow₀ (by norm_num)) hT,min_le_right _ _⟩

theorem phaseOneD_next (hT : 1 ≤ T n) (i : ℕ) :
    phaseOneD n (i+1) = min (1.04 * phaseOneD n i) (T n) := by
  rw [phaseOneD,phaseOneD,pow_succ',mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1.04),
    min_assoc,min_eq_right (le_mul_of_one_le_left (zero_le_one.trans hT) (by norm_num))]

theorem phaseOneA_zero (hT : 100 ≤ T n) : phaseOneA n 0 = 1/100 := by
  rw [phaseOneA,phaseOneD,pow_zero,min_eq_left (by linarith only [hT]),mul_one]
  exact max_eq_left (one_div_le_one_div_of_le (by norm_num) hT)

theorem phaseOneA_bounds (hL : 1 ≤ L n) (hT : 100 ≤ T n) (i : ℕ) :
    1/L n ≤ phaseOneA n i ∧ phaseOneA n i ≤ 1/100 ∧
      0.95*phaseOneA n i ≤ phaseOneA n (i+1) := by
  have ht : 1 ≤ T n := by linarith only [hT]
  have ht' := zero_lt_one.trans_le ht
  have hd := (phaseOneD_bounds ht i).1
  have hd' := zero_lt_one.trans_le hd
  have hnext := zero_lt_one.trans_le (phaseOneD_bounds ht (i+1)).1
  have hstep : phaseOneD n (i+1) ≤ 1.04 * phaseOneD n i := by
    rw [phaseOneD_next ht]
    exact min_le_left _ _
  have htl : T n ≤ L n :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hL)).trans (by linarith)
  refine ⟨(one_div_le_one_div_of_le ht' htl).trans (le_max_right _ _),
    max_le (one_div_le_one_div_of_le (by norm_num) (by linarith only [hd]))
      (one_div_le_one_div_of_le (by norm_num) hT),?_⟩
  rw [phaseOneA,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 0.95)]
  refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
  · field_simp
    linarith only [hstep,hd']
  · exact mul_le_of_le_one_left (by positivity) (by norm_num)

private theorem one_geo {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (m : ℕ) :
    (∑ i ∈ range m, x^i) ≤ 1/(1-x) := by
  rw [geom_sum_eq hx'.ne,show x-1 = -(1-x) by ring,div_neg,← neg_div]
  exact div_le_div_of_nonneg_right (by linarith only [pow_nonneg hx m]) (sub_nonneg.mpr hx'.le)

theorem phaseOneA_sum (hT : 1 ≤ T n) (hm : (m:ℝ) ≤ 500*T n) :
    (∑ i ∈ range m, phaseOneA n i) ≤ 501 := by
  have ht := zero_lt_one.trans_le hT
  have ha (i : ℕ) :
      phaseOneA n i ≤ ((1.04:ℝ)⁻¹)^i / 100 + 1/T n := by
    rw [phaseOneA,phaseOneD,inv_pow]
    refine max_le ?_ (le_add_of_nonneg_left (by positivity))
    rcases le_total ((1.04:ℝ)^i) (T n) with hi|hi
    · rw [min_eq_left hi]
      exact (show (1:ℝ)/(100*1.04^i) = (1.04^i)⁻¹/100 by field_simp).trans_le
        (le_add_of_nonneg_right (by positivity))
    · rw [min_eq_right hi]
      exact (one_div_le_one_div_of_le ht (by linarith only [ht] : T n ≤ 100*T n)).trans
        (le_add_of_nonneg_left (by positivity))
  refine (sum_le_sum (s:=range m) (fun i _ => ha i)).trans ?_
  rw [sum_add_distrib,← sum_div,sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one]
  have hgeo := one_geo (by norm_num : (0:ℝ) ≤ (1.04:ℝ)⁻¹) (by norm_num) m
  have hlen := (div_le_iff₀ ht).mpr hm
  linarith only [hgeo,hlen]

theorem phaseOneRadius_sum (hΛ : 0 < Λ) (n m : ℕ) :
    (∑ i ∈ range m, phaseOneRadius n Λ i/8) ≤ 1/0.48/72 := by
  have hr (i : ℕ) : phaseOneRadius n Λ i/8 ≤ (0.52:ℝ)^i/72 := by
    have hd : phaseOneD n i ≤ 1.04^i := min_le_left _ _
    rw [phaseOneRadius,phaseOnePrice,show (0.52:ℝ)=1.04/2 by norm_num,div_pow]
    field_simp
    linarith only [hd]
  refine (sum_le_sum (s:=range m) (fun i _ => hr i)).trans ?_
  rw [← sum_div]
  exact div_le_div_of_nonneg_right ((one_geo (by norm_num : (0:ℝ) ≤ 0.52)
    (by norm_num) m).trans_eq (by norm_num)) (by norm_num)

private theorem len_bound (hΛ : 0 < Λ) (hs : Λ < H) :
    (phaseOneLength Λ H : ℝ) ≤ 2*Real.log (H/Λ)+1 := by
  have h₂ : 1/2 ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have hp : 0 < Real.log 2 := by linarith only [h₂]
  have hl := Real.log_nonneg ((one_le_div hΛ).mpr hs.le)
  refine (Nat.ceil_lt_add_one (div_nonneg hl hp.le)).le.trans
    (add_le_add ?_ le_rfl)
  rw [div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left h₂ hl]

/-- The first crossing, its price, and the within-run estimates. -/
structure PhaseOneRun (n : ℕ) (Λ H : ℝ) : Prop where
  pos : 0 < Λ
  start : Λ < H
  nonempty : 0 < phaseOneLength Λ H
  before : ∀ i < phaseOneLength Λ H, phaseOnePrice Λ i < H
  crossing : H ≤ phaseOneOutput Λ H
  upper : phaseOneOutput Λ H < 2*H
  length : (phaseOneLength Λ H : ℝ) ≤ 500*T n
  sum : (∑ i ∈ range (phaseOneLength Λ H), phaseOneA n i) ≤ 501
  displacement : (∑ i ∈ range (phaseOneLength Λ H), phaseOneRadius n Λ i/8) ≤ 1/0.48/72

theorem phaseOneRun (hT : 1 ≤ T n) (hΛ : 0 < Λ) (hs : Λ < H)
    (hN : (phaseOneLength Λ H : ℝ) ≤ 500*T n) : PhaseOneRun n Λ H := by
  have hH := hΛ.trans hs
  have hne : 0 < phaseOneLength Λ H := by
    rw [← not_le,phaseOneLength_le hΛ hH,phaseOnePrice_zero]
    exact hs.not_ge
  have hmin (i) (hi : i < phaseOneLength Λ H) : phaseOnePrice Λ i < H :=
    lt_of_not_ge (fun h => hi.not_ge ((phaseOneLength_le hΛ hH i).mpr h))
  refine ⟨hΛ,hs,hne,hmin,(phaseOneLength_le hΛ hH _).mp le_rfl,?_,hN,
    phaseOneA_sum hT hN,phaseOneRadius_sum hΛ n _⟩
  unfold phaseOneOutput
  cases hm : phaseOneLength Λ H with
  | zero => exact ((hm ▸ hne : 0 < (0:ℕ)).false).elim
  | succ m =>
    rw [phaseOnePrice_succ]
    exact mul_lt_mul_of_pos_left (hmin m (hm.symm ▸ Nat.lt_succ_self m)) (by norm_num)

private theorem short_run (hT : 100 ≤ T n) (hq : 0 < q) :
    PhaseOneRun n q (q*T n^3) ∧
    (phaseOneLength q (q*T n^3) : ℝ) ≤ 8*Real.log (T n) := by
  have ht : 1 < T n := by linarith only [hT]
  have ht' := zero_lt_one.trans ht
  have hs : q < q*T n^3 :=
    lt_mul_of_one_lt_right hq (one_lt_pow₀ ht (by decide))
  have hlog : 1/2 ≤ Real.log (T n) := by
    have h₂ : 1/2 ≤ Real.log 2 := by
      linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    exact h₂.trans (Real.log_le_log (by norm_num) (by linarith only [hT]))
  have hn := len_bound hq hs
  rw [mul_div_cancel_left₀ _ hq.ne',Real.log_pow] at hn
  push_cast at hn
  have hU : (phaseOneLength q (q*T n^3):ℝ) ≤ 8*Real.log (T n) := by
    linarith only [hn,hlog]
  exact ⟨phaseOneRun ht.le hq hs
    (by linarith only [hU,Real.log_le_sub_one_of_pos ht',ht']),hU⟩

theorem PhaseOneRun.first_d (h : PhaseOneRun n q (q*T n^3))
    (hT : 100 ≤ T n) (hi : i ≤ phaseOneLength q (q*T n^3)) :
    phaseOneD n i ≤ T n ^ (1/4:ℝ) := by
  have ht : 0 < T n := by linarith only [hT]
  have hpow : (2:ℝ)^i ≤ 2*T n^3 := by
    apply le_of_mul_le_mul_left _ h.pos
    have hq := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) h.pos.le
    exact (hq.trans h.upper.le).trans_eq (by ring)
  have hx : ((1.04:ℝ)^i)^16 ≤ T n^4 := by
    calc
      _ = ((1.04:ℝ)^16)^i := by rw [← pow_mul,← pow_mul,mul_comm]
      _ ≤ (2:ℝ)^i := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ ≤ 2*T n^3 := hpow
      _ ≤ _ := by
        rw [show T n^4 = T n*T n^3 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by positivity)
  apply le_trans (min_le_left _ _)
  by_contra! hbad
  have hlt := pow_lt_pow_left₀ hbad (Real.rpow_nonneg ht.le _) (by decide : (16:ℕ) ≠ 0)
  rw [← Real.rpow_mul_natCast ht.le,show (1/4:ℝ)*((16:ℕ):ℝ) = ((4:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hlt
  exact hx.not_gt hlt

private theorem second_run (hL : 1 ≤ L n) (hT : 100 ≤ T n)
    (hΛ : 1/L n^3 ≤ Λ) (hΛ' : Λ < L n^220) :
    PhaseOneRun n Λ (L n^220) := by
  have hl := zero_lt_one.trans_le hL
  have hp := (by positivity : (0:ℝ)<1/L n^3).trans_le hΛ
  have hq : L n^220/Λ ≤ L n^223 := by
    calc
      _ ≤ L n^220/(1/L n^3) := div_le_div_of_nonneg_left (by positivity) (by positivity) hΛ
      _ = _ := by field_simp
  have hlog := Real.log_le_log (by positivity) hq
  rw [Real.log_pow] at hlog
  change _ ≤ ((223:ℕ):ℝ) * T n at hlog
  push_cast at hlog
  exact phaseOneRun (by linarith only [hT]) hp hΛ'
    (by linarith only [len_bound hp hΛ',hlog,hT])

structure PhaseOneSchedule (n : ℕ) (q J : ℝ) : Prop where
  first : PhaseOneRun n q (q*T n^3)
  first_length : (phaseOneLength q (q*T n^3):ℝ) ≤ 8*Real.log (T n)
  first_radius : ∀ i ≤ phaseOneLength q (q*T n^3), phaseOneD n i ≤ T n ^ (1/4:ℝ)
  restart : J*(q*T n^3) ≤ secondStart n q J ∧ secondStart n q J < J*(2*(q*T n^3))
  second : PhaseOneRun n (secondStart n q J) (L n^220)
  next : J*L n^220 ≤ phaseTwoStart n q J ∧ phaseTwoStart n q J < J*(2*L n^220)
  a : ∀ i, 1/L n ≤ phaseOneA n i ∧ phaseOneA n i ≤ 1/100 ∧
      0.95*phaseOneA n i ≤ phaseOneA n (i+1)
  displacement :
    (∑ i ∈ range (phaseOneLength q (q*T n^3)), phaseOneRadius n q i/8) +
    (∑ i ∈ range (phaseOneLength (secondStart n q J) (L n^220)),
      phaseOneRadius n (secondStart n q J) i/8) ≤ 2/0.48/72

theorem phaseOneSchedule (hL : 1 ≤ L n) (hT : 100 ≤ T n)
    (hJ : 1 ≤ J) (hJ' : J ≤ T n) (hq : 1/L n^3 ≤ q) (hq' : q ≤ 1) :
    PhaseOneSchedule n q J := by
  have hl := zero_lt_one.trans_le hL
  have ht : 0 < T n := by linarith only [hT]
  have htL : T n ≤ L n := (Real.log_le_sub_one_of_pos hl).trans (by linarith)
  have hp := (by positivity : (0:ℝ) < 1/L n^3).trans_le hq
  have hj := zero_lt_one.trans_le hJ
  obtain ⟨f,hlen⟩ := short_run hT hp
  have lo : J*(q*T n^3) ≤ secondStart n q J := mul_le_mul_of_nonneg_left f.crossing hj.le
  have hi : secondStart n q J < J*(2*(q*T n^3)) := mul_lt_mul_of_pos_left f.upper hj
  have hs : 1/L n^3 ≤ secondStart n q J :=
    hq.trans (f.start.le.trans ((le_mul_of_one_le_left (by positivity) hJ).trans lo))
  have hs' : secondStart n q J < L n^220 := by
    refine hi.trans_le ?_
    calc
      _ ≤ L n*(2*(1*L n^3)) := by have := hJ'.trans htL; gcongr
      _ ≤ L n*(L n*(1*L n^3)) := by gcongr; linarith only [hT,htL]
      _ = L n^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ hL (by decide)
  have g := second_run hL hT hs hs'
  exact ⟨f,hlen,fun _ => f.first_d hT,⟨lo,hi⟩,g,
    ⟨mul_le_mul_of_nonneg_left g.crossing hj.le,mul_lt_mul_of_pos_left g.upper hj⟩,
    phaseOneA_bounds hL hT,by linarith only [f.displacement,g.displacement]⟩

def mStarOne (M : ℝ) (n : ℕ) := M*T n^4

theorem phaseOneD_zero (hT : 1 ≤ T n) : phaseOneD n 0 = 1 := by
  rw [phaseOneD,pow_zero,min_eq_left hT]

theorem PhaseOneSchedule.first_untruncated (s : PhaseOneSchedule n q J)
    (hT : 100 ≤ T n) (hi : i ≤ phaseOneLength q (q*T n^3)) :
    phaseOneD n i = 1.04^i := by
  have ht : 1 < T n := by linarith only [hT]
  have hu : T n^(1/4:ℝ) < T n :=
    (Real.rpow_lt_rpow_of_exponent_lt ht (by norm_num : (1/4:ℝ) < 1)).trans_eq (Real.rpow_one _)
  have h := (s.first_radius i hi).trans_lt hu
  unfold phaseOneD at h ⊢
  exact min_eq_left (le_of_not_gt (fun hb => h.not_ge (le_min hb.le le_rfl)))

theorem PhaseOneSchedule.restart_zero (s : PhaseOneSchedule n q J)
    (hT : 100 ≤ T n) :
    phaseOnePrice (secondStart n q J) 0 = J*phaseOneOutput q (q*T n^3) ∧
      phaseOneD n 0 = 1 ∧ phaseOneA n 0 = 1/100 ∧
      phaseOneRadius n (secondStart n q J) 0 = 1/9 := by
  have ht : 1 ≤ T n := by linarith only [hT]
  refine ⟨phaseOnePrice_zero _,phaseOneD_zero ht,phaseOneA_zero hT,?_⟩
  rw [phaseOneRadius,phaseOneD_zero ht,phaseOnePrice_zero]
  have hp := s.second.pos
  field_simp

end Slicing.Paper
end
end

@[expose] public section

/-! # Section 1. Shrinking Λ in the final range of phase two
The price keeps doubling from the original starting value. Only
the radius and the covariance parameter use the updated Λ. -/
noncomputable section
namespace Slicing.Paper
open Finset Filter
variable {n i m : ℕ} {Λ₀ M cR : ℝ}

private theorem two_T_squared (hL : 0 < L n) (hT : 100 ≤ T n) :
    2*T n^2 ≤ L n := by
  have ht : 0 < T n := by linarith only [hT]
  have h₁ : 10 ≤ Real.sqrt (T n) := Real.le_sqrt_of_sq_le (by linarith only [hT])
  have h₂ := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  rw [Real.log_sqrt ht.le] at h₂
  calc
    _ ≤ T n*T n^2 := mul_le_mul_of_nonneg_right (by linarith only [hT]) (sq_nonneg _)
    _ = T n^3 := by ring
    _ ≤ L n := by
      rw [← Real.log_le_log_iff (pow_pos ht _) hL,Real.log_pow]
      change ((3:ℕ):ℝ)*Real.log (T n) ≤ T n
      push_cast
      linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (T n)),
        Real.sq_sqrt ht.le]

private theorem log_shrink {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    -2*z ≤ Real.log (1-z) := by
  have hp : 0 < 1-z := by linarith only [hz']
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [← one_div,le_sub_comm,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hz' hz]

private theorem sum_halves (m : ℕ) :
    (∑ i ∈ range m, (1/2:ℝ)^i) ≤ 2 := by
  have h : (∑ i ∈ range m, (1/2:ℝ)^i) + 2*(1/2:ℝ)^m = 2 := by
    induction m with
    | zero => norm_num
    | succ j ih =>
      rw [sum_range_succ,pow_succ]
      linarith only [ih]
  exact (le_add_of_nonneg_right (by positivity)).trans_eq h

def lambdaTwo (n : ℕ) (Λ₀ : ℝ) : ℕ → ℝ
  | 0 => Λ₀
  | i+1 => if finalTwo n i then (1-aTwo n i*T n)*lambdaTwo n Λ₀ i
           else lambdaTwo n Λ₀ i

def radiusTwo (n : ℕ) (Λ₀ : ℝ) (i : ℕ) := lambdaTwo n Λ₀ i/(9*priceTwo Λ₀ i)
def gammaTwo (n : ℕ) (cR Λ₀ : ℝ) (i : ℕ) := cR*(lambdaTwo n Λ₀ i)^2/T n^2
def mStarTwo (M : ℝ) (n i : ℕ) := if i ≤ plateauEnd n then M*T n^4 else M*L n*T n

theorem lambdaTwo_zero (n : ℕ) (Λ₀ : ℝ) : lambdaTwo n Λ₀ 0 = Λ₀ := rfl

theorem lambdaTwo_final (Λ₀ : ℝ) (hi : finalTwo n i) :
    lambdaTwo n Λ₀ (i+1) = (1-aTwo n i*T n)*lambdaTwo n Λ₀ i := by
  rw [lambdaTwo,ite_eq_left hi]

theorem lambdaTwo_up_to_final (Λ₀ : ℝ) (hi : ¬finalTwo n i) :
    lambdaTwo n Λ₀ (i+1) = lambdaTwo n Λ₀ i := by
  rw [lambdaTwo,ite_eq_right hi]

theorem final_factor (hL : 0 < L n) (hT : 100 ≤ T n) (hi : finalTwo n i) :
    0 ≤ aTwo n i*T n ∧ aTwo n i*T n ≤ 1/2 := by
  have ht : 0 < T n := by linarith only [hT]
  refine ⟨(mul_pos (aTwo_pos hL hT i) ht).le,
    (mul_le_mul_of_nonneg_right (finalTwo_le hi) ht.le).trans ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hL]
  linarith only [two_T_squared hL hT]

theorem lambdaTwo_bounds (hL : 0 < L n) (hT : 100 ≤ T n) (hΛ : 0 < Λ₀) (i : ℕ) :
    0 < lambdaTwo n Λ₀ i ∧ lambdaTwo n Λ₀ i ≤ Λ₀ := by
  induction i with
  | zero => exact ⟨hΛ,le_rfl⟩
  | succ i ih =>
    by_cases hi : finalTwo n i
    · rw [lambdaTwo_final _ hi]
      obtain ⟨h₁,h₂⟩ := final_factor hL hT hi
      exact ⟨mul_pos (by linarith only [h₂]) ih.1,
        (mul_le_of_le_one_left ih.1.le (sub_le_self _ h₁)).trans ih.2⟩
    · rw [lambdaTwo_up_to_final _ hi]
      exact ih

theorem lambdaTwo_log (hL : 0 < L n) (hT : 100 ≤ T n) (hΛ : 0 < Λ₀) (m : ℕ) :
    Real.log Λ₀ - 2*T n*(∑ i ∈ (range m).filter (finalTwo n), aTwo n i) ≤
      Real.log (lambdaTwo n Λ₀ m) := by
  rw [sum_filter]
  induction m with
  | zero => simp [lambdaTwo]
  | succ i ih =>
    rw [sum_range_succ]
    by_cases hi : finalTwo n i
    · obtain ⟨h₁,h₂⟩ := final_factor hL hT hi
      have h₃ : 0 < 1-aTwo n i*T n := by linarith only [h₂]
      rw [ite_eq_left hi,lambdaTwo_final _ hi,
        Real.log_mul h₃.ne' (lambdaTwo_bounds hL hT hΛ i).1.ne']
      linarith only [ih,log_shrink h₁ h₂]
    · rw [ite_eq_right hi,add_zero,lambdaTwo_up_to_final _ hi]
      exact ih

theorem late_reciprocal (hL : 0 < L n) (hT : 100 ≤ T n) (hM : 0 < M) (hi : lateTwo n i) :
    1/mStarTwo M n i ≤ aTwo n i/(M*T n) := by
  have ht : 0 < T n := by linarith only [hT]
  by_cases he : i ≤ plateauEnd n
  · have hs : plateauStart n ≤ i := (Nat.le_add_right _ _).trans hi
    rw [mStarTwo,ite_eq_left he,aTwo_plateau hL hT hs he]
    field_simp
    exact one_le_pow₀ (by linarith only [hT])
  · rw [mStarTwo,ite_eq_right he]
    exact (show 1/(M*L n*T n) = (1/L n)/(M*T n) by ring).trans_le
      (div_le_div_of_nonneg_right (aTwo_lower hL hT i) (by positivity))

theorem radiusTwo_pos (hL : 0 < L n) (hT : 100 ≤ T n) (hΛ : 0 < Λ₀) (i : ℕ) :
    0 < radiusTwo n Λ₀ i :=
  div_pos (lambdaTwo_bounds hL hT hΛ i).1 (by unfold priceTwo; positivity)

theorem gammaTwo_pos (hL : 0 < L n) (hT : 100 ≤ T n) (hΛ : 0 < Λ₀) (hc : 0 < cR) (i : ℕ) :
    0 < gammaTwo n cR Λ₀ i := by
  have ht : 0 < T n := by linarith only [hT]
  have := (lambdaTwo_bounds hL hT hΛ i).1
  unfold gammaTwo
  positivity

theorem gammaTwo_cap (hL : 0 < L n) (hT : 100 ≤ T n) (hΛ : 0 < Λ₀)
    (hc : cR ≤ 1/324) (i : ℕ) :
    gammaTwo n cR Λ₀ i / priceTwo Λ₀ i^2 ≤ (radiusTwo n Λ₀ i/2)^2 := by
  have ht : 0 < T n := by linarith only [hT]
  have := (lambdaTwo_bounds hL hT hΛ i).1
  have hp : 0 < priceTwo Λ₀ i := by unfold priceTwo; positivity
  rw [gammaTwo,radiusTwo]
  field_simp
  linarith only [hc,one_le_pow₀ (show 1 ≤ T n by linarith only [hT]) (n:=2)]

theorem radiusTwo_sum (hL : 0 < L n) (hT : 100 ≤ T n) (hΛ : 0 < Λ₀) (m : ℕ) :
    (∑ i ∈ range m, radiusTwo n Λ₀ i/8) ≤ 2/72 := by
  have hr (i : ℕ) : radiusTwo n Λ₀ i/8 ≤ (1/2:ℝ)^i/72 := by
    rw [radiusTwo,priceTwo,div_pow,one_pow]
    field_simp
    linarith only [(lambdaTwo_bounds hL hT hΛ i).2]
  refine (sum_le_sum (s:=range m) (fun i _ => hr i)).trans ?_
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (sum_halves m) (by norm_num)

theorem radius_sum_all (hL : 0 < L n) (hT : 100 ≤ T n) {q₁ q₂ : ℝ}
    (h₁ : 0 < q₁) (h₂ : 0 < q₂) (hΛ : 0 < Λ₀) (r₁ r₂ m : ℕ) :
    (∑ i ∈ range r₁, phaseOneRadius n q₁ i/8) +
    (∑ i ∈ range r₂, phaseOneRadius n q₂ i/8) +
    (∑ i ∈ range m, radiusTwo n Λ₀ i/8) ≤ (2/0.48+2)/72 ∧
    (2/0.48+2:ℝ)/72 ≤ 1/10 := by
  refine ⟨?_,by norm_num⟩
  linarith only [phaseOneRadius_sum h₁ n r₁,phaseOneRadius_sum h₂ n r₂,
    radiusTwo_sum hL hT hΛ m]

theorem gammaTwo_base (hL : 1 ≤ L n) (hT : 100 ≤ T n)
    (hc : 1/T n ≤ cR) (Λ₀ : ℝ) (i : ℕ) :
    lambdaTwo n Λ₀ i^2/L n^12 ≤ gammaTwo n cR Λ₀ i := by
  have hl := zero_lt_one.trans_le hL
  have ht : 0 < T n := by linarith only [hT]
  have htl : T n ≤ L n := (Real.log_le_sub_one_of_pos hl).trans (sub_le_self _ zero_le_one)
  have h₃ : T n^3 ≤ L n^12 :=
    (pow_le_pow_left₀ ht.le htl 3).trans (pow_le_pow_right₀ hL (by decide))
  rw [gammaTwo]
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h₃).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (sq_nonneg _))
  exact le_of_eq (by field_simp)

theorem lambdaTwo_lower (hL : 0 < L n) (hT : 100 ≤ T n)
    (hΛ : L n^220 ≤ Λ₀) (hi : i ≤ horizonTwo n) :
    L n^200 ≤ lambdaTwo n Λ₀ i := by
  have hΛ' := (pow_pos hL 220).trans_le hΛ
  have ht : 0 < T n := by linarith only [hT]
  have hsum : (∑ j ∈ (range i).filter (finalTwo n), aTwo n j) < 4 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (range_mono hi))
      (fun j _ _ => (aTwo_pos hL hT j).le)).trans_lt (sum_finalTwo hL hT)
  have hstart := Real.log_le_log (pow_pos hL 220) hΛ
  rw [← Real.log_le_log_iff (pow_pos hL _) (lambdaTwo_bounds hL hT hΛ' i).1]
  refine le_trans ?_ (lambdaTwo_log hL hT hΛ' i)
  rw [Real.log_pow] at hstart ⊢
  change ((220:ℕ):ℝ)*T n ≤ Real.log Λ₀ at hstart
  change ((200:ℕ):ℝ)*T n ≤ _
  push_cast at hstart ⊢
  linarith only [hstart,ht,mul_lt_mul_of_pos_left hsum ht]

theorem eventually_lambdaTwo_lower :
    ∀ᶠ n : ℕ in atTop, ∀ Λ₀ : ℝ, L n^220 ≤ Λ₀ →
      ∀ i ≤ horizonTwo n, L n^200 ≤ lambdaTwo n Λ₀ i := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 0),
    tendsto_T.eventually (eventually_ge_atTop 100)] with n hL hT Λ₀ hΛ i hi
  exact lambdaTwo_lower hL hT hΛ hi

variable {q J : ℝ}

theorem PhaseOneSchedule.start_two (s : PhaseOneSchedule n q J) (hJ : 1 ≤ J) :
    L n^220 ≤ phaseTwoStart n q J :=
  (le_mul_of_one_le_left (by positivity) hJ).trans s.next.1

theorem PhaseOneSchedule.lambda_bound (s : PhaseOneSchedule n q J) (hJ : 1 ≤ J)
    (hL : 0 < L n) (hT : 100 ≤ T n) (hi : i ≤ horizonTwo n) :
    L n^200 ≤ lambdaTwo n (phaseTwoStart n q J) i :=
  lambdaTwo_lower hL hT (s.start_two hJ) hi

theorem PhaseOneSchedule.total_radius (s : PhaseOneSchedule n q J) (hJ : 1 ≤ J)
    (hL : 0 < L n) (hT : 100 ≤ T n) (m : ℕ) :
    (∑ i ∈ range (phaseOneLength q (q*T n^3)), phaseOneRadius n q i/8) +
    (∑ i ∈ range (phaseOneLength (secondStart n q J) (L n^220)),
      phaseOneRadius n (secondStart n q J) i/8) +
    (∑ i ∈ range m, radiusTwo n (phaseTwoStart n q J) i/8) ≤ 1/10 :=
  (add_le_add s.displacement (radiusTwo_sum hL hT
    ((pow_pos hL 220).trans_le (s.start_two hJ)) m)).trans (by norm_num)

end Slicing.Paper
end
end

@[expose] public section

/-! # Both restarts on the contradiction sequence, page 2
The budget in phase two determines how much of the prescribed
schedule is used. The bounds hold simultaneously for every prefix. -/
noncomputable section
namespace Slicing.Paper
open Finset Filter

namespace Family
variable (f : Family) (J : ℝ)
def initialPrice := price f.n f.D
def secondPrice := secondStart f.n f.initialPrice J
def lastPrice := phaseTwoStart f.n f.initialPrice J
def firstLength := phaseOneLength f.initialPrice (f.initialPrice*T f.n^3)
def secondLength := phaseOneLength (f.secondPrice J) (L f.n^220)

structure Schedule (f : Family) (J : ℝ) : Prop where
  factor : 1 ≤ J
  diverging : 1 < f.D
  firstRuns : PhaseOneSchedule f.n f.initialPrice J

namespace Schedule
variable {f J} (s : f.Schedule J)
include s

theorem sum_a (m : ℕ) (hm : m ≤ horizonTwo f.n) :
    (∑ i ∈ range f.firstLength, phaseOneA f.n i) +
    (∑ i ∈ range (f.secondLength J), phaseOneA f.n i) +
    (∑ i ∈ range m, aTwo f.n i) ≤ 1357 :=
  (add_le_add (add_le_add s.firstRuns.first.sum s.firstRuns.second.sum)
    (aTwo_sum (zero_lt_one.trans_le f.large) f.logs hm)).trans (by norm_num)

theorem total_radius (m : ℕ) :
    (∑ i ∈ range f.firstLength, phaseOneRadius f.n f.initialPrice i/8) +
    (∑ i ∈ range (f.secondLength J), phaseOneRadius f.n (f.secondPrice J) i/8) +
    (∑ i ∈ range m, radiusTwo f.n (f.lastPrice J) i/8) ≤ 1/10 :=
  s.firstRuns.total_radius s.factor (zero_lt_one.trans_le f.large) f.logs m

theorem lambda_lower {i} (hi : i ≤ horizonTwo f.n) :
    L f.n^200 ≤ lambdaTwo f.n (f.lastPrice J) i :=
  s.firstRuns.lambda_bound s.factor (zero_lt_one.trans_le f.large) f.logs hi

omit s in
theorem first_restart :
    f.secondPrice J = J*phaseOnePrice f.initialPrice f.firstLength := rfl

omit s in
theorem second_restart :
    f.lastPrice J = J*phaseOnePrice (f.secondPrice J) (f.secondLength J) := rfl

end Schedule

theorem schedule (hD : 1 < f.D) (hJ : 1 ≤ J) (hT : J ≤ T f.n) : f.Schedule J := by
  obtain ⟨h₁,h₂⟩ := price_bounds f.large (by linarith only [f.logs]) hD
  exact ⟨hJ,hD,phaseOneSchedule f.large f.logs hJ hT h₁ h₂⟩

theorem eventually_schedule {f : ℕ → Family} (hd : Tendsto (fun i => (f i).n) atTop atTop)
    (hD : Tendsto (fun i => (f i).D) atTop atTop) {J : ℝ} (hJ : 1 ≤ J) :
    ∀ᶠ i in atTop, (f i).Schedule J := by
  filter_upwards [hD.eventually (eventually_gt_atTop 1),
    (tendsto_T.comp hd).eventually (eventually_ge_atTop J)] with i h₁ h₂
  exact (f i).schedule J h₁ hJ h₂

theorem pins_lt_minimum {C : ℝ} (hc : 0 < C) (hD : C^2 < f.D) :
    C*f.k/f.initialPrice < f.minimum := by
  have hp := (sq_nonneg C).trans_lt hD
  have hs := mul_le_mul_of_nonneg_left (show slack f.n f.D ≤ Real.sqrt f.D from min_le_left _ _) hc.le
  have hr : C < Real.sqrt f.D := (Real.lt_sqrt hc.le).mpr hD
  have hh := mul_lt_mul_of_pos_right hr (Real.sqrt_pos.mpr hp)
  rw [← sq,Real.sq_sqrt hp.le] at hh
  have hk : 0 < (f.k:ℝ) := Nat.cast_pos.mpr f.pos
  have hh' := mul_lt_mul_of_pos_right (hs.trans_lt hh)
    (mul_pos hk (zero_lt_one.trans_le f.H_ge))
  rw [initialPrice,price,one_div,div_inv_eq_mul,f.minimum_eq]
  linarith only [hh']

end Family
end Slicing.Paper
end
end

@[expose] public section

/-! # Stopping in phase two and the terminal face

The bound on pB is needed only at the chosen stopping input. The
ordinary column estimate and (5) suffice there, since B < 1 eliminates
all the exceptional rows. -/
noncomputable section
namespace Slicing.Paper
open Finset Filter
open scoped Topology
variable {n k : ℕ} {ι : Type*} {Λ₀ J lam₀ : ℝ} {B : ℕ → ℝ}

/-- Stage of the input prepared after i steps of phase two. -/
def phaseTwoStage (n i : ℕ) := if lateTwo n i then RowStage.lateTwo else .earlyTwo

theorem phaseTwoStage_early (n i : ℕ) :
    (phaseTwoStage n i).early ↔ earlyTwo n i := by
  simp [RowStage.early,phaseTwoStage,lateTwo_iff]

theorem priceTwo_horizon (hΛ : 1 ≤ Λ₀) (n : ℕ) :
    (n:ℝ)^2 ≤ priceTwo Λ₀ (horizonTwo n) := by
  apply le_trans _ (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2^horizonTwo n) hΛ)
  rcases eq_or_ne n 0 with hn|hn
  · simp [hn]
  have hn' : 0 < (n:ℝ) := by positivity
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  rw [← div_le_iff₀ h₂,mul_div_assoc]
  exact Nat.le_ceil (2*Real.logb 2 n)

/-- Even a stop at the prescribed horizon has budget strictly below one. -/
theorem stopTwo_budget (hΛ : 1 ≤ Λ₀)
    (hprod : priceTwo Λ₀ (stopTwo n B) * B (stopTwo n B) < (n:ℝ)^2) :
    B (stopTwo n B) < 1 := by
  rcases stopTwo_spec n B with h|h
  · exact h
  by_contra! hB
  have hp := (priceTwo_horizon hΛ n)
  rw [← h] at hp
  exact hprod.not_ge (hp.trans (le_mul_of_one_le_right ((sq_nonneg _).trans hp) hB))

theorem PhaseOneSchedule.stopTwo_budget (sch : PhaseOneSchedule n lam₀ J)
    (hl : 1 ≤ L n) (hj : 1 ≤ J)
    (hprod : ∀ i ≤ stopTwo n B, priceTwo (phaseTwoStart n lam₀ J) i * B i < (n:ℝ)^2) :
    B (stopTwo n B) < 1 :=
  Paper.stopTwo_budget ((one_le_pow₀ hl).trans (sch.start_two hj)) (hprod _ le_rfl)

namespace RowWidths
variable (w : RowWidths n) (q : Groups n k ι)

include q
theorem W₁_bound : w.W₁ ≤ w.cw*w.ce*eta n w.D := by
  have ht : 1 < T n := by linarith only [q.ht]
  have hs := zero_lt_one.trans (slack_gt_one ht w.hd)
  have hl := zero_lt_one.trans_le q.hl
  have hrt := Real.sqrt_pos.mpr q.tp
  have hrl := Real.sqrt_pos.mpr hl
  have ht' := q.tp
  have htl : T n ≤ Real.sqrt (L n) :=
    Real.le_sqrt_of_sq_le ((pow_le_pow_right₀ q.tg (by decide : 2 ≤ 3)).trans q.hcube)
  rw [W₁,w.δ₁_eq ht',δu,mul_assoc w.cw]
  apply mul_le_mul_of_nonneg_left _ w.hw.le
  rw [show T n * (w.ce * price n w.D * Real.sqrt (T n)) =
      w.ce * (price n w.D * T n * Real.sqrt (T n)) by ring]
  apply mul_le_mul_of_nonneg_left _ w.he.le
  rw [price,H,eta]
  field_simp
  simpa [Real.sq_sqrt ht'.le] using htl

theorem ordinaryWidth_bound (s : RowStage) (A : ℝ) :
    |w.ordinaryWidth s A| ≤ max (w.cw*w.ce) |A| * eta n w.D := by
  have ht : 1 < T n := by linarith only [q.ht]
  have he := eta_pos ht w.hd
  by_cases hl : s = .lateTwo
  · rw [ordinaryWidth,ite_eq_left hl,abs_mul,abs_of_pos he]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) he.le
  · have hp := price_pos (zero_lt_one.trans_le q.hl) ht w.hd
    have hw := w.hw
    have hc := w.he
    have ht' := q.tp
    have hpos : 0 ≤ w.W₁ := by unfold W₁ δ₁; positivity
    rw [ordinaryWidth,ite_eq_right hl,abs_of_nonneg hpos]
    exact (w.W₁_bound q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)

end RowWidths

variable {f : Family} {C c₁ C₁ μ A : ℝ} {s : SignedFace f} {t : Fin f.k → ℝ}
variable {q : Groups f.n f.k ι} {r : q.Exceptions (s.rows t)} {d : LogData f.n f.k}
variable {w : RowWidths f.n} {stage : RowStage}

/-- A terminal input needs only the ordinary part of the column bound. -/
theorem SignedFace.terminal (hr : q.Rows (s.rows t) c₁ C₁ μ) (hd : r.Matches d)
    {b : ℝ} (hb : d.betaPlus ≤ b) (hB : b < 1)
    (hc : (s.rows t).columns q.ordinary (c₁/100))
    (hn : (s.fixed.card:ℝ) ≤ C*f.k/price f.n f.D) : f.TargetFace C c₁ := by
  have he := hd.no_exceptions hb hB
  have h := hr.all_targets he
  apply s.target t hn (fun j => (h j).1) (fun j => (h j).2)
  have hu := r.partition
  rw [r.cover,show q.exceptional = ∅ from he,union_empty] at hu
  rwa [hu] at hc

theorem SignedFace.terminal_of_caps (hr : q.Rows (s.rows t) c₁ C₁ μ)
    (hd : r.Matches d) {b : ℝ} (hb : d.betaPlus ≤ b) (hB : b < 1)
    (hc : r.Caps w stage A) (hw : |w.ordinaryWidth stage A| ≤ c₁/100)
    (hn : (s.fixed.card:ℝ) ≤ C*f.k/price f.n f.D) : f.TargetFace C c₁ := by
  apply SignedFace.terminal hr hd hb hB _ hn
  intro i
  apply (hc.ordinary_cap i).trans
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2

theorem SignedFace.stopTwo_target (hr : q.Rows (s.rows t) c₁ C₁ μ)
    (hd : r.Matches d) (hb : d.betaPlus ≤ B (stopTwo f.n B))
    (hΛ : 1 ≤ Λ₀)
    (hprod : ∀ i ≤ stopTwo f.n B, priceTwo Λ₀ i * B i < (f.n:ℝ)^2)
    (hc : r.Caps w (phaseTwoStage f.n (stopTwo f.n B)) A)
    (hw : |w.ordinaryWidth (phaseTwoStage f.n (stopTwo f.n B)) A| ≤ c₁/100)
    (hn : (s.fixed.card:ℝ) ≤ C*f.k/price f.n f.D) : f.TargetFace C c₁ :=
  SignedFace.terminal_of_caps hr hd hb (stopTwo_budget hΛ (hprod _ le_rfl)) hc hw hn


theorem Family.Schedule.stop_budget (sch : f.Schedule J)
    (hprod : ∀ i ≤ stopTwo f.n B, priceTwo (f.lastPrice J) i * B i < (f.n:ℝ)^2) :
    B (stopTwo f.n B) < 1 :=
  sch.firstRuns.stopTwo_budget f.large sch.factor hprod

/-- In particular a single bound on the coefficients of η applies
uniformly to every possible stopping stage along the sequence. -/
theorem Family.eventually_column_size {g : ℕ → Family}
    (hn : Tendsto (fun i => (g i).n) atTop atTop)
    (hD : Tendsto (fun i => (g i).D) atTop atTop) (K : ℝ) (hc : 0 < c₁) :
    ∀ᶠ i in atTop, K*eta (g i).n (g i).D ≤ c₁/100 := by
  have ht : Tendsto (fun i => K*eta (g i).n (g i).D) atTop (𝓝 0) := by
    simpa using (tendsto_eta hn hD).const_mul K
  exact ht.eventually (ge_mem_nhds (by positivity))

theorem SignedFace.schedule_target (sch : f.Schedule J)
    (hr : q.Rows (s.rows t) c₁ C₁ μ) (hd : r.Matches d)
    (hb : d.betaPlus ≤ B (stopTwo f.n B))
    (hprod : ∀ i ≤ stopTwo f.n B, priceTwo (f.lastPrice J) i * B i < (f.n:ℝ)^2)
    (hc : r.Caps w (phaseTwoStage f.n (stopTwo f.n B)) A)
    (hD : w.D = f.D) {K : ℝ} (hk : max (w.cw*w.ce) |A| ≤ K)
    (hw : K*eta f.n f.D ≤ c₁/100)
    (hn : (s.fixed.card:ℝ) ≤ C*f.k/f.initialPrice) : f.TargetFace C c₁ := by
  apply SignedFace.terminal_of_caps hr hd hb (sch.stop_budget hprod) hc _ hn
  refine (w.ordinaryWidth_bound q _ A).trans ?_
  rw [hD]
  have he := eta_pos (by linarith only [f.logs] : 1 < T f.n) sch.diverging
  exact (mul_le_mul_of_nonneg_right hk he.le).trans hw

end Slicing.Paper
end
end

@[expose] public section

/-! # §1. From the least allowance and the actual maximizer to (10)–(12)

The estimate is before signing. The level lists in a proposal obey (31),
which is established in §6 of the manuscript. -/
noncomputable section
namespace Slicing.Paper.MaxInput
open Finset
variable {n m k : ℕ} {ι : Type*} {s : MaxInput n m k ι}

/-- At initialization the budget is C₀ k. At every other input use (5). -/
def HasBudget (s : MaxInput n m k ι) :=
  (s.q.now = 0 ∧ ∃ C₀ : ℝ, 1 ≤ C₀ ∧ s.q.B = initialBetaPlus C₀ k) ∨
    s.data.d.betaPlus ≤ s.q.B

theorem exception_bound (hb : s.HasBudget) :
    (s.q.exceptional.card:ℝ) ≤ s.q.B := by
  rcases hb with ⟨_,C₀,hc,h⟩ | h
  · rw [h,initialBetaPlus]
    exact (Nat.cast_le.mpr (show s.q.exceptional.card ≤ k by
      simpa using card_le_univ s.q.exceptional)).trans (le_mul_of_one_le_left (by positivity) hc)
  · rw [← s.hE]
    exact (s.data.d.exception_count h).2

variable (w : Move s.data) (r : Proposal s.q s.rows)

theorem V_lower (hd : r.Dstar = w.Dstar) (ha : 0 < s.d.a) :
    s.q.B + r.E ≤ w.V := by
  have he : r.E = w.E := by
    rw [Proposal.E,hd,Move.E]
    change _ = s.d.p * _
    rw [s.hp]
  have hn : 0 ≤ w.Pstar := by
    have hB : 0 ≤ s.data.B := s.q.bn
    rw [Move.Pstar]
    split
    · unfold MoveData.P
      split <;> positivity
    · exact le_rfl
  rw [he,Move.V]
  exact le_add_of_nonneg_right (div_nonneg hn ha.le)

/-- The constants are uniform in the input, the move and the choice of marked rows. -/
theorem assignment_bounds (hb : s.HasBudget) (ha : 0 < s.d.a) (hd : r.Dstar = w.Dstar)
    (hc : 1 ≤ r.C) (hh : s.q.HighRule)
    (hp : ∀ i < s.q.now, s.q.BAt i ≤ 2*s.q.BAt (i+1))
    (ho : r.phaseOne = true → ∀ i ∈ s.q.I, s.q.phaseOne i = true)
    (he : r.phaseOne = true → s.q.throughPlateau = true) :
    (r.phaseOne = true → r.charged ≤ 550*r.bandK*s.q.M*T n^(3/4:ℝ)*(s.q.p*w.V)) ∧
    (r.phaseOne = false → r.charged ≤ 528*r.bandK*s.q.M*T n*(s.q.p*w.V)) ∧
    (s.q.lateStart ≤ s.q.now → r.Mone ≤ 414*r.bandK*s.q.M*(s.q.p*w.V)) := by
  have h : r.Counts := ⟨hc,exception_bound hb,hh,hp,ho,he⟩
  have hv := V_lower w r hd ha
  exact ⟨fun h₁ => r.eq10_one h h₁ hv, fun h₂ => r.eq10_two h h₂ hv,
    fun hl => r.eq12_late h hl hv⟩

end Slicing.Paper.MaxInput
end
end

@[expose] public section

/-! # §2, p. 5. Tests and ordinary nonfalls in the input face -/
noncomputable section
namespace Slicing.Paper
open Finset Slicing.Frame Matrix
open scoped Classical
variable {n m k : ℕ} {ι : Type*}

namespace LogData
structure Test (d : LogData m k) where
  D : Fin m → ℝ
  S : Cov m
  ok : d.allowed D S

namespace Test
variable {d : LogData m k} (t : d.Test)
def N := (∑ i, t.D i^2) + t.S.trace
def gap := d.gap t.D t.S

theorem norm_le : (∑ i, t.D i^2) ≤ t.N :=
  le_add_of_nonneg_right t.ok.2.1.trace_nonneg

theorem nn : 0 ≤ t.N := (sum_nonneg (fun _ _ => sq_nonneg _)).trans t.norm_le

theorem gap_nn : 0 ≤ t.gap := d.gap_nonneg t.ok
end Test

theorem zero_test (d : LogData m k) : ∃ t : d.Test, t.gap = 0 := by
  obtain ⟨D,S,h,hg⟩ := d.gap_zero
  exact ⟨⟨D,S,h⟩,hg⟩
end LogData

namespace MaxInput
variable {s : MaxInput n m k ι} (w : Move s.data) {j : Fin k}

def nonfalls (s : MaxInput n m k ι) (w : Move s.data) :=
  s.q.ordinary.filter fun j => ¬ w.fall s.q.ordinary j

def inUnits (s : MaxInput n m k ι) (w : Move s.data) (j : Fin k) :=
  w.g j / s.target j

theorem nonfall_gap {C μ : ℝ} (hr : s.q.Rows s.rows s.c₁ C μ)
    (hj : j ∈ s.nonfalls w) :
    s.c₁/2 ≤ |s.inUnits w j| := by
  obtain ⟨ho,hn⟩ := mem_filter.mp hj
  have hl : |s.d.ell j|/2 ≤ |w.g j| :=
    le_of_not_gt fun h => hn ⟨ho,h⟩
  have ht : 0 < s.target j := (hr.ordinary_target ho).1
  have hg : s.c₁*s.target j ≤ |s.d.ell j| := (hr.ordinary_target ho).2
  rw [inUnits,abs_div,abs_of_pos ht,le_div_iff₀ ht]
  linarith only [hl,hg]

theorem test_ratio {C μ : ℝ} (hr : s.q.Rows s.rows s.c₁ C μ)
    (hj : j ∈ s.q.ordinary) (D : Fin m → ℝ) :
    (∑ i, s.rows.c j i * D i) / s.inUnits w j = (s.d.v j ⬝ᵥ D) / w.g j := by
  have ht : 0 < s.target j := (hr.ordinary_target hj).1
  simp only [inUnits,RowData.c,rows,div_mul_eq_mul_div,← sum_div,dotProduct]
  exact div_div_div_cancel_right₀ ht.ne' _ _

end MaxInput
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 3, page 6. The score of an outgoing test and (14)

The correction and the optimized covariance can depend on the outgoing
test. The input rows, input scale, maximizer, and frozen list do not. -/
noncomputable section
namespace Slicing.Paper
open Finset Slicing.Frame Matrix
variable {n m k : ℕ} {ι : Type*}

def MaxInput.active (s : MaxInput n m k ι) : Prop :=
  s.q.lateStart ≤ s.q.now ∧ oldAge n ≤ s.q.lateSteps

instance (s : MaxInput n m k ι) : Decidable s.active := by
  unfold MaxInput.active
  infer_instance

theorem MaxInput.active_iff (s : MaxInput n m k ι) :
    s.active ↔ s.late = true ∧ ⌈100*s.d.T⌉₊ ≤ s.q.lateSteps := by
  rw [s.late_iff,s.hT]
  rfl

structure Corrections (s : MaxInput n m k ι) (w : Move s.data) (d : LogData m k) where
  Y : d.Test → Fin m → ℝ
  U : d.Test → Cov m
  psd : ∀ t, (U t).PosSemidef

namespace Corrections
variable {s : MaxInput n m k ι} {w : Move s.data} {d : LogData m k}
  (r : Corrections s w d)

/-- The optimized squared score ℓⱼ², in parent units. -/
def sqScore (t : d.Test) (j : Fin k) :=
  (w.g j + s.d.v j ⬝ᵥ (t.D + r.Y t))^2 + s.d.ε^2 + quad (r.U t) (s.d.v j)

def nu (t : d.Test) (j : Fin k) := (s.d.p*r.sqScore t j)⁻¹

def V (t : d.Test) :=
  ∑ j ∈ s.d.frozenI.filter (fun j => (L n)^(-5/2:ℝ) ≤ r.nu t j), min 1 (r.nu t j)

def testErr (C : ℝ) (t : d.Test) := max (C*s.τ*r.V t - t.gap / T n) 0

def err (C : ℝ) := if s.active then sSup (Set.range (r.testErr C)) else 0

theorem sqScore_pos (t : d.Test) (j : Fin k) : 0 < r.sqScore t j :=
  add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos s.d.eps_pos))
    (quad_nn (r.psd t) _)

theorem nu_pos (t : d.Test) (j : Fin k) : 0 < r.nu t j :=
  inv_pos.mpr (mul_pos s.d.p_pos (r.sqScore_pos t j))

theorem V_nn (t : d.Test) : 0 ≤ r.V t :=
  sum_nonneg (fun j _ => le_min zero_le_one (r.nu_pos t j).le)

theorem V_le (t : d.Test) : r.V t ≤ k := by
  let J := s.d.frozenI.filter (fun j => (L n)^(-5/2:ℝ) ≤ r.nu t j)
  calc
    r.V t ≤ ∑ _j ∈ J, (1:ℝ) := sum_le_sum (fun j _ => min_le_left _ _)
    _ = J.card := by simp
    _ ≤ (k:ℝ) := Nat.cast_le.mpr (by simpa using card_le_univ J)

theorem testErr_nn (C : ℝ) (t : d.Test) : 0 ≤ r.testErr C t := le_max_right _ _

theorem testErr_le (C : ℝ) (t : d.Test) : r.testErr C t ≤ max C 0 * s.τ * k := by
  have h : 0 ≤ max C 0 * s.τ := mul_nonneg (le_max_right _ _) s.ht
  apply max_le _ (mul_nonneg h (Nat.cast_nonneg _))
  calc
    _ ≤ C*s.τ*r.V t := sub_le_self _ (div_nonneg t.gap_nn s.q.tp.le)
    _ ≤ max C 0*s.τ*r.V t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) s.ht) (r.V_nn t)
    _ ≤ _ := mul_le_mul_of_nonneg_left (r.V_le t) h

/-- No regularity of the choices Y and U is needed for finiteness. -/
theorem bddAbove (C : ℝ) : BddAbove (Set.range (r.testErr C)) := by
  refine ⟨max C 0*s.τ*k,?_⟩
  rintro _ ⟨t,rfl⟩
  exact r.testErr_le C t

theorem range_nonempty (C : ℝ) : (Set.range (r.testErr C)).Nonempty := by
  obtain ⟨t,_⟩ := d.zero_test
  exact ⟨_,Set.mem_range_self t⟩

theorem err_off (C : ℝ) (h : ¬ s.active) : r.err C = 0 := ite_eq_right h

theorem err_early (C : ℝ) (h : s.q.now < s.q.lateStart) : r.err C = 0 :=
  r.err_off C fun ha => (not_le.mpr h) ha.1

theorem err_wait (C : ℝ) (h : s.q.lateSteps < oldAge n) : r.err C = 0 :=
  r.err_off C fun ha => (not_le.mpr h) ha.2

theorem err_active (C : ℝ) (h : s.active) :
    r.err C = sSup (Set.range (r.testErr C)) := ite_eq_left h

theorem testErr_le_err (C : ℝ) (h : s.active) (t : d.Test) : r.testErr C t ≤ r.err C := by
  rw [r.err_active C h]
  exact le_csSup (r.bddAbove C) (Set.mem_range_self t)

theorem err_nn (C : ℝ) : 0 ≤ r.err C := by
  by_cases h : s.active
  · obtain ⟨t,_⟩ := d.zero_test
    exact (r.testErr_nn C t).trans (r.testErr_le_err C h t)
  · exact (r.err_off C h).symm.le

theorem err_le {C : ℝ} (hC : 0 ≤ C) : r.err C ≤ C*s.τ*k := by
  by_cases h : s.active
  · rw [r.err_active C h]
    refine csSup_le (r.range_nonempty C) ?_
    rintro _ ⟨t,rfl⟩
    simpa only [max_eq_left hC] using r.testErr_le C t
  · rw [r.err_off C h]
    exact mul_nonneg (mul_nonneg hC s.ht) (Nat.cast_nonneg _)

/-- The inequality from (14), simultaneously for every outgoing test. -/
theorem eq14 (C : ℝ) (h : s.active) (t : d.Test) :
    C*s.τ*r.V t ≤ r.err C + t.gap / T n :=
  sub_le_iff_le_add.mp ((le_max_left _ _).trans (r.testErr_le_err C h t))

theorem zero_gap (C : ℝ) (h : s.active) (t : d.Test) (ht : t.gap = 0) :
    C*s.τ*r.V t ≤ r.err C := by
  simpa only [ht,zero_div,add_zero] using r.eq14 C h t

/-- To bound the supremum it suffices to make the estimate on individual tests. -/
theorem err_le_iff (C : ℝ) (h : s.active) {A : ℝ} (hA : 0 ≤ A) :
    r.err C ≤ A ↔ ∀ t : d.Test, C*s.τ*r.V t ≤ A + t.gap / T n := by
  constructor
  · intro h' t
    exact (r.eq14 C h t).trans (add_le_add_left h' _)
  · intro h'
    rw [r.err_active C h]
    refine csSup_le (r.range_nonempty C) ?_
    rintro _ ⟨t,rfl⟩
    exact max_le (sub_le_iff_le_add.mpr (h' t)) hA

end Corrections
end Slicing.Paper
end
end

@[expose] public section

/-! # §2, page 5. The fixed order data of the proposed recent rows

All lengths here are measured on F₁ before optional deletion. The
index set includes the proposals which later fail. The ratios f can
also be evaluated on old rows, but all sums use the recent list.
The parameter D of uSq is the same as in η(n,D) of §1. -/
noncomputable section
namespace Slicing.Paper
open Finset
variable {n m k : ℕ}

structure OrderData (n m k : ℕ) where
  recent : Finset (Fin k)
  c : Fin k → Fin m → ℝ
  w : Fin k → ℝ
  p : ℝ
  a : ℝ
  M : ℝ
  plateau : Bool
  pp : 0 < p
  ap : 0 < a
  hm : 1 ≤ M
  ht : 100 ≤ T n
  hl : 1 ≤ L n
  wp : ∀ j ∈ recent, 0 < w j

namespace OrderData
variable (o : OrderData n m k) {j : Fin k}

def bStar := if 1 / T n^4 < o.a then (1:ℝ) else T n
def fStar := if o.plateau then 1 / L n else 1 / (L n * T n^6)
def fend := if o.plateau then 1 / L n else 1 / (o.M * L n * T n)

/-- Ratios, lengths, and the three terms in (13). -/
def f (j : Fin k) := o.w j / o.p
def d (j : Fin k) := (∑ i, (o.c j i)^2) / o.p
def ω (n : ℕ) (d : ℝ) := min d (min (Real.sqrt (d / L n)) 1)

def Bplus := o.recent.filter (fun j => o.fend ≤ o.f j)
def B := o.recent.filter (fun j => 1 / L n ≤ o.f j)
def middle := o.B.filter (fun j => o.f j < 1 ∧ o.a ≤ o.d j ∧ o.d j < o.bStar*o.a)
def heavy := o.B.filter (fun j => 1 ≤ o.f j ∨ o.bStar*o.a ≤ o.d j)

def q (j : Fin k) := max (o.a * o.f j)
  (max (if 1 / L n ≤ o.f j then ω n (o.d j) else 0)
    (if j ∈ o.middle then o.d j else 0))
def Q := ∑ j ∈ o.recent, o.q j

def uSq (D : ℝ) (j : Fin k) := (eta n D)^2 *
  (if j ∈ o.heavy then max (1 / L n) (min (o.q j) 1)
   else if j ∈ o.middle then o.a
   else if j ∈ o.B then max (1 / L n) (ω n (o.d j))
   else 1 / L n)

def C := o.recent.filter (fun j => o.fStar ≤ o.f j)
def H := ∑ j ∈ o.heavy, max 1 (o.a / o.q j)
def D0 := ∑ j ∈ (o.B \ o.heavy).filter (fun j => o.a ≤ o.f j), o.d j
def J0 := o.a * ∑ j ∈ o.B.filter (fun j => o.a ≤ o.f j), Real.log (1 + o.d j/o.a)
def Dlow := ∑ j ∈ o.C \ o.B, o.d j
def Alow := o.Bplus \ o.B

/-- Dyadic intervals after the heavy rows use the clipped length. -/
def Fhat (j : Fin k) := min 1 (max (o.f j) (T n * o.d j))

include o
theorem tp : 0 < T n := by linarith only [o.ht]
theorem lp : 0 < L n := zero_lt_one.trans_le o.hl
theorem tg : 1 ≤ T n := by linarith only [o.ht]
theorem mp : 0 < o.M := zero_lt_one.trans_le o.hm

theorem f_pos (hj : j ∈ o.recent) : 0 < o.f j := div_pos (o.wp j hj) o.pp
theorem d_nn (j : Fin k) : 0 ≤ o.d j := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) o.pp.le

theorem af_le_q (j : Fin k) : o.a*o.f j ≤ o.q j := le_max_left _ _
theorem q_pos (hj : j ∈ o.recent) : 0 < o.q j :=
  (mul_pos o.ap (o.f_pos hj)).trans_le (o.af_le_q j)

theorem ω_le_q (hj : j ∈ o.B) : ω n (o.d j) ≤ o.q j := by
  rw [q,ite_eq_left (mem_filter.mp hj).2]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem d_le_q (hj : j ∈ o.middle) : o.d j ≤ o.q j := by
  rw [q,ite_eq_left hj]
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem fend_lower : 1/(o.M*L n*T n) ≤ o.fend := by
  rw [fend]
  split
  · exact one_div_le_one_div_of_le o.lp
      ((le_mul_of_one_le_left o.lp.le o.hm).trans
        (le_mul_of_one_le_right (mul_nonneg o.mp.le o.lp.le) o.tg))
  exact le_rfl

theorem fend_le : o.fend ≤ 1/L n := by
  rw [fend]
  split
  · exact le_rfl
  exact one_div_le_one_div_of_le o.lp
    ((le_mul_of_one_le_left o.lp.le o.hm).trans
      (le_mul_of_one_le_right (mul_nonneg o.mp.le o.lp.le) o.tg))

theorem fend_pos : 0 < o.fend :=
  (one_div_pos.mpr (mul_pos (mul_pos o.mp o.lp) o.tp)).trans_le o.fend_lower

theorem B_subset_Bplus : o.B ⊆ o.Bplus := by
  intro j hj
  obtain ⟨hr,hf⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hr,o.fend_le.trans hf⟩

theorem nonheavy_f (hj : j ∈ o.recent) (hh : j ∉ o.heavy) : o.f j < 1 := by
  by_contra! hf
  have h1 := (one_div_le_one_div_of_le zero_lt_one o.hl).trans (by norm_num : (1:ℝ)/1 ≤ 1)
  exact hh (mem_filter.mpr ⟨mem_filter.mpr ⟨hj,h1.trans hf⟩,Or.inl hf⟩)

theorem nonheavy_d (hj : j ∈ o.B) (hh : j ∉ o.heavy) : o.d j < o.bStar*o.a :=
  lt_of_not_ge fun hd => hh (mem_filter.mpr ⟨hj,Or.inr hd⟩)

theorem bStar_mul (ha : o.a ≤ 1/T n) : o.bStar*o.a ≤ 1/T n := by
  rw [bStar]
  split
  · simpa using ha
  next h =>
    have ht := o.tp
    refine (mul_le_mul_of_nonneg_left (le_of_not_gt h) ht.le).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) ht,one_mul,← sq]
    exact pow_le_pow_right₀ o.tg (by decide)


/-- T ≥ 100 suffices for the plateau estimate M T² ≤ L when M ≤ T. -/
theorem log_cube : T n^3 ≤ L n := by
  have ht := o.tp
  rw [← Real.log_le_log_iff (by positivity) o.lp,Real.log_pow]
  push_cast
  change 3 * Real.log (T n) ≤ T n
  have h₁ : 10 ≤ Real.sqrt (T n) := Real.le_sqrt_of_sq_le (by linarith only [o.ht])
  have h₂ := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  rw [Real.log_sqrt ht.le] at h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (T n)),
    Real.sq_sqrt ht.le]

theorem fend_le_accel (ha : 1/L n ≤ o.a)
    (hpl : o.plateau = true → o.a = 1/T n) (hM : o.M ≤ T n) :
    o.fend ≤ o.a/(o.M*T n) := by
  have hm := o.mp
  have ht := o.tp
  have hl := o.lp
  rw [fend]
  split
  next h =>
    rw [hpl h]
    field_simp
    have h₁ := (mul_le_mul_of_nonneg_right hM (sq_nonneg (T n))).trans
      ((show T n*T n^2 = T n^3 by ring).le.trans o.log_cube)
    linarith only [h₁]
  refine le_trans ?_ (div_le_div_of_nonneg_right ha (mul_pos hm ht).le)
  exact le_of_eq (by field_simp)

/-- The window includes the last plateau input. The bound applies to
the input where the schedule stops even if no further move is made. -/
theorem fend_le_schedule {i : ℕ} (hi : lateTwo n i) (ha : o.a = aTwo n i)
    (hpl : o.plateau = true ↔ i ≤ plateauEnd n) (hM : o.M ≤ T n) :
    o.fend ≤ o.a/(o.M*T n) := by
  apply o.fend_le_accel ((aTwo_lower o.lp o.ht i).trans_eq ha.symm) _ hM
  intro hp
  have hstart : plateauStart n ≤ i := (Nat.le_add_right _ _).trans hi
  exact ha.trans (aTwo_plateau o.lp o.ht hstart (hpl.mp hp))

theorem bStar_mul_schedule {i : ℕ} (hi : lateTwo n i) (ha : o.a = aTwo n i) :
    o.bStar*o.a ≤ 1/T n := by
  have hstart : plateauStart n ≤ i := (Nat.le_add_right _ _).trans hi
  exact o.bStar_mul ((ha.trans_le (aTwo_antitone o.lp o.ht hstart)).trans_eq
    (aTwo_plateau o.lp o.ht le_rfl (plateauStart_le_end _)))

theorem heavy_middle_disjoint : Disjoint o.heavy o.middle := by
  apply disjoint_left.mpr
  intro j hj hm
  obtain ⟨_,hf,_,hd⟩ := mem_filter.mp hm
  exact ((mem_filter.mp hj).2.elim hf.not_ge hd.not_ge)

theorem mem_Alow : j ∈ o.Alow ↔ j ∈ o.recent ∧ o.fend ≤ o.f j ∧ o.f j < 1/L n := by
  simp only [Alow,Bplus,B,mem_sdiff,mem_filter]
  constructor
  · rintro ⟨⟨hr,hf⟩,hb⟩
    exact ⟨hr,hf,lt_of_not_ge fun h => hb ⟨hr,h⟩⟩
  rintro ⟨hr,hf,hl⟩
  exact ⟨⟨hr,hf⟩,fun h => hl.not_ge h.2⟩

theorem low_q (hj : j ∈ o.recent) (hb : j ∉ o.B) : o.q j = o.a*o.f j := by
  have h₁ : ¬1/L n ≤ o.f j := fun h => hb (mem_filter.mpr ⟨hj,h⟩)
  have h₂ : j ∉ o.middle := fun h => hb (mem_filter.mp h).1
  rw [q,ite_eq_right h₁,ite_eq_right h₂,max_self,max_eq_left (mul_pos o.ap (o.f_pos hj)).le]

theorem uSq_heavy (D : ℝ) (hj : j ∈ o.heavy) :
    o.uSq D j = eta n D^2 * max (1/L n) (min (o.q j) 1) := by
  rw [uSq,ite_eq_left hj]

theorem uSq_middle (D : ℝ) (hj : j ∈ o.middle) : o.uSq D j = eta n D^2*o.a := by
  have hh : j ∉ o.heavy := fun h => disjoint_left.mp o.heavy_middle_disjoint h hj
  rw [uSq,ite_eq_right hh,ite_eq_left hj]

theorem uSq_rest (D : ℝ) (hj : j ∈ o.B \ (o.heavy ∪ o.middle)) :
    o.uSq D j = eta n D^2 * max (1/L n) (ω n (o.d j)) := by
  obtain ⟨hb,hu⟩ := mem_sdiff.mp hj
  rw [uSq,ite_eq_right (fun h => hu (mem_union_left _ h)),
    ite_eq_right (fun h => hu (mem_union_right _ h)),ite_eq_left hb]

theorem uSq_outside (D : ℝ) (hj : j ∉ o.B) : o.uSq D j = width n D ^ 2 := by
  have hh : j ∉ o.heavy := fun h => hj (mem_filter.mp h).1
  have hm : j ∉ o.middle := fun h => hj (mem_filter.mp h).1
  rw [uSq,ite_eq_right hh,ite_eq_right hm,ite_eq_right hj,width,div_pow,Real.sq_sqrt o.lp.le]
  ring

theorem Bplus_subset_C (hM : o.M ≤ T n) : o.Bplus ⊆ o.C := by
  intro j hj
  obtain ⟨hr,hf⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hr,le_trans ?_ hf⟩
  rw [fStar,fend]
  split
  · exact le_rfl
  refine one_div_le_one_div_of_le (mul_pos (mul_pos o.mp o.lp) o.tp) ?_
  calc
    _ ≤ T n*L n*T n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM o.lp.le) o.tp.le
    _ = L n*T n^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ o.tg (by decide)) o.lp.le

theorem Alow_sum (hM : o.M ≤ T n) : (∑ j ∈ o.Alow, o.d j) ≤ o.Dlow :=
  sum_le_sum_of_subset_of_nonneg (fun _ hj =>
    mem_sdiff.mpr ⟨o.Bplus_subset_C hM (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩)
    (fun j _ _ => o.d_nn j)

theorem plateau_low (hpl : o.plateau = true) : o.Alow = ∅ ∧ o.Dlow = 0 := by
  simp [Alow,Dlow,C,Bplus,B,fStar,fend,hpl]

theorem Q_nn : 0 ≤ o.Q := sum_nonneg fun _ hj => (o.q_pos hj).le

theorem H_ge_card : (o.heavy.card : ℝ) ≤ o.H := by
  simpa only [H,sum_const,nsmul_eq_mul,mul_one] using
    (sum_le_sum (s := o.heavy) (fun j _ => le_max_left 1 (o.a / o.q j)))

theorem D0_nn : 0 ≤ o.D0 := sum_nonneg fun j _ => o.d_nn j

theorem J0_nn : 0 ≤ o.J0 := mul_nonneg o.ap.le (sum_nonneg fun j _ =>
  Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (o.d_nn j) o.ap.le)))

theorem Dlow_nn : 0 ≤ o.Dlow := sum_nonneg fun j _ => o.d_nn j

end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # §3, p. 6. The nonnegative terms in (16) -/
noncomputable section
namespace Slicing.Paper
open Finset
variable {n m k : ℕ} {ι : Type*}

namespace MaxInput
variable (s : MaxInput n m k ι)

def joint := if s.q.now = 0 then s.q.B else s.data.d.betaPlus

theorem joint_le (hb : s.HasBudget) : s.joint ≤ s.q.B := by
  rw [joint]
  split
  · exact le_rfl
  next h => exact hb.resolve_left (fun t => h t.1)

/-- The activation time is an absolute step index. -/
def transition := s.q.lateStart + oldAge n
def iota := if s.q.now + 1 = s.transition then (1:ℝ) else 0

theorem active_time : s.active ↔ s.transition ≤ s.q.now := by
  unfold active transition Groups.lateSteps
  omega

theorem iota_nonneg : 0 ≤ s.iota := by unfold iota; split <;> norm_num

theorem Phi_nn (z : Fin m → ℝ) : 0 ≤ s.Phi z :=
  (s.d.phiPenalty_bounds s.ht _ _ _).1

theorem Pi_nn (ha : 0 ≤ s.d.a) (hc : 0 ≤ s.cp) (z : Fin m → ℝ) : 0 ≤ s.Pi z := by
  by_cases h : s.finalRange = false
  · rw [s.Pi_before h]
  have h : s.finalRange = true := by simpa using h
  have hv := (s.final_iff.mp h).2
  have hL := zero_lt_one.trans_le s.q.hl
  have hT := s.q.tp
  have h' : z = s.x + (z-s.x) := by abel
  rw [h',s.Pi_final h,s.hL,s.hT]
  apply mul_nonneg hc
  apply sum_nonneg
  intro j hj
  have hf := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/(L n*T n)) (mem_filter.mp hj).2.1
  apply mul_nonneg (piB_bounds hL s.q.tg ha hv hf).1
  exact le_min (sq_nonneg _) (by positivity)

end MaxInput
namespace Move
variable {s : MaxInput n m k ι} (w : Move s.data)

theorem energy_nn : 0 ≤ w.E :=
  mul_nonneg s.d.p_pos.le (sum_nonneg fun _ _ => sq_nonneg _)

theorem star_nn : 0 ≤ w.Pstar := by
  have hb : 0 ≤ s.data.B := s.q.bn
  rw [Pstar]
  split
  · unfold MoveData.P
    split <;> positivity
  · exact le_rfl

def stepTerms := s.d.a*w.E + s.Phi w.z + s.Pi w.z + w.Pstar

theorem terms_nn (ha : 0 ≤ s.d.a) (hc : 0 ≤ s.cp) :
    0 ≤ w.stepTerms := add_nonneg (add_nonneg (add_nonneg (mul_nonneg ha w.energy_nn)
      (s.Phi_nn _)) (s.Pi_nn ha hc _)) w.star_nn

theorem terms_early (h : s.q.now < s.q.lateStart) :
    w.stepTerms = s.d.a*w.E := by
  have hf : s.finalRange = false := by simp [MaxInput.finalRange,not_le.mpr h]
  have hm : s.data.finalRange = false := hf
  rw [stepTerms,s.Phi_early h,s.Pi_before hf,Pstar,ite_eq_right (by simp [hm])]
  ring

end Move
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 10. The change of the radial penalty -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix
namespace Outgoing

theorem rpow_change {x y p δ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y)
    (hd : y-x ≤ δ) (hδ : 0 ≤ δ) (hp : 1 ≤ p) (hsmall : p*δ ≤ 1) :
    y^p-x^p ≤ 3*p*δ := by
  have hp' := zero_lt_one.trans_le hp
  rcases le_or_gt y x with h|h
  · exact (sub_nonpos.mpr (Real.rpow_le_rpow hy h hp'.le)).trans (by positivity)
  have hpy := hx.trans_lt h
  have he : y^(p-1) ≤ 3 := by
    rw [Real.rpow_def_of_pos hpy]
    have hlog := Real.log_le_sub_one_of_pos hpy
    have hlog' : Real.log y ≤ δ := by linarith only [hlog,hd,hx']
    refine (Real.exp_le_exp.mpr ?_).trans
      (show Real.exp 1 ≤ 3 by linarith only [Real.exp_one_lt_d9])
    linarith only [mul_le_mul_of_nonneg_right hlog' (sub_nonneg.mpr hp),hsmall,hδ]
  have hb := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ x/y-1 by linarith only [div_nonneg hx hpy.le]) hp
  rw [add_sub_cancel,Real.div_rpow hx hy] at hb
  have hb' := (le_div_iff₀ (Real.rpow_pos_of_pos hpy p)).mp hb
  have hid : (1+p*(x/y-1))*y^p = y^p - p*(y-x)*y^(p-1) := by
    rw [Real.rpow_sub_one hpy.ne']
    field_simp
    ring
  rw [hid] at hb'
  have h' := mul_le_mul (mul_le_mul_of_nonneg_left hd hp'.le) he
    (Real.rpow_nonneg hy _) (mul_nonneg hp'.le hδ)
  linarith only [hb',h']

end Outgoing
namespace Move
open Outgoing
variable {n k : ℕ} {m : MoveData n k} (w : Move m) (Y : Fin n → ℝ)
  {v : ℝ}

theorem radial_change (hB : 0 ≤ m.B) (hr : 0 < m.d.r) (ht : 1 ≤ m.d.T)
    (hl : 160*m.d.T ≤ m.d.L^10) (hD : ‖w.Dstar‖ ≤ 7*m.d.r/8)
    (hY : ‖Y‖ ≤ m.d.r/m.d.L^10) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    m.P (w.Dstar-v • Y) - m.P w.Dstar ≤ 480*m.B*m.d.T/m.d.L^10 := by
  let x := 8*max (‖w.Dstar‖/m.d.r - 3/4) 0
  let y := 8*max (‖w.Dstar-v • Y‖/m.d.r - 3/4) 0
  let δ := 8/m.d.L^10
  have hL := zero_lt_one.trans_le m.d.L_ge
  have hT := zero_lt_one.trans_le ht
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hs : 20*m.d.T*δ ≤ 1 := by
    unfold δ
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hl]
  have hx' : x ≤ 1 := by
    have hh : ‖w.Dstar‖/m.d.r ≤ 7/8 :=
      (div_le_iff₀ hr).mpr (by linarith only [hD])
    have hh' : max (‖w.Dstar‖/m.d.r-3/4) 0 ≤ 1/8 :=
      max_le (by linarith only [hh]) (by norm_num)
    unfold x
    linarith only [hh']
  have hδ' : y-x ≤ δ := by
    have h₀ : ‖w.Dstar-v • Y‖ ≤ ‖w.Dstar‖+m.d.r/m.d.L^10 := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv]
      exact (mul_le_of_le_one_left (norm_nonneg _) hv').trans hY
    have h₁ := (div_le_div_of_nonneg_right h₀ hr.le)
    rw [add_div,div_right_comm m.d.r,div_self hr.ne'] at h₁
    have h₂ := le_max_left (‖w.Dstar‖/m.d.r-3/4) 0
    unfold y
    rcases max_choice (‖w.Dstar-v • Y‖/m.d.r -3/4) 0 with h|h
    · unfold x δ
      rw [h]
      simp only [div_eq_mul_inv] at h₁ h₂ ⊢
      linarith only [h₁,h₂]
    rw [h]
    linarith only [hx,hδ]
  rw [MoveData.P,MoveData.P]
  split
  · change m.B*y^(20*m.d.T) - m.B*x^(20*m.d.T) ≤ _
    rw [←mul_sub]
    exact (mul_le_mul_of_nonneg_left
      (rpow_change hx hx' hy hδ' hδ (by linarith only [ht]) hs) hB).trans_eq
        (by unfold δ; ring)
  · have hsmall : 2*δ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith only [ht] : (2:ℝ) ≤ 20*m.d.T) hδ).trans hs
    have h := rpow_change hx hx' hy hδ' hδ (by norm_num : (1:ℝ) ≤ 2) hsmall
    rw [Real.rpow_two,Real.rpow_two] at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*m.B by positivity)
    have h₀ : 0 ≤ m.B*δ := by positivity
    have hc : 4*m.B*(3*2*δ) ≤ 480*m.B*m.d.T/m.d.L^10 := by
      have h'' := mul_le_mul_of_nonneg_left ht h₀
      unfold δ at h₀ h'' ⊢
      simp only [div_eq_mul_inv] at h₀ h'' ⊢
      linarith only [h₀,h'']
    exact (le_of_eq (by unfold x y; ring)).trans (h'.trans hc)

end Move
end Slicing.Paper
end
end
