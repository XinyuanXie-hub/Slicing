module

public import Slicing.PaperEarlyColumnCharge
public import Slicing.PaperInitialLog
public import Slicing.LevelsLate
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Slicing.PaperMove
public import Slicing.PaperBlockDual

@[expose] public section

/-! # §5, page 9. Summing the baseline perturbation on ordinary rows

The frame bound in (1) is applied separately to each column of a
covariance factor. The target gap then controls the denominators in
actual score units. Phase-one rows are counted separately before the
first late input. -/
noncomputable section
namespace Slicing.Paper
open Finset Slicing.Frame
open scoped Classical
variable {n N k : ℕ} {ι : Type*} {x : RowData n k} {S : Cov n}
  {c₁ C d ε : ℝ}

/-- Testing a row frame against a positive semidefinite covariance. -/
theorem RowData.frame.quad_bound {J : Finset (Fin k)} {t : Fin k → ℝ} {A : ℝ}
    (hf : x.frame J t A) (hs : S.PosSemidef) :
    (∑ j ∈ J, quad S (x.v j) / t j^2) ≤ A * S.trace := by
  obtain ⟨U,rfl⟩ := factor hs
  simp_rw [gram_quad,Finset.sum_div]
  rw [sum_comm,gram_trace,sum_comm (f := fun i l => U i l^2),mul_sum]
  refine sum_le_sum fun l _ => ?_
  have h := hf (fun i => U i l)
  simpa only [div_mul_eq_mul_div,← Finset.sum_div,div_pow] using h

namespace Groups
variable {q : Groups N k ι}

theorem baseline_weights (q : Groups N k ι) :
    (∑ i ∈ q.I, q.w i) ≤ q.earlyBound + 15*q.p*q.mStar := by
  by_cases hl : q.lateStart ≤ q.now
  · have hb : 0 ≤ q.earlyBound := by
      have ht := q.tp
      have hp := q.pp
      unfold earlyBound
      positivity
    exact (q.total_weights (q.eligible_late hl ▸ Subset.rfl : q.I ⊆ q.eligible)).trans
      (le_add_of_nonneg_left hb)
  rw [← sum_filter_add_sum_filter_not q.I (fun i => q.phaseOne i = true)]
  refine add_le_add (q.one_early (lt_of_not_ge hl).le) (q.total_weights ?_)
  intro i hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,Or.inl (Bool.eq_false_iff.mpr hp)⟩

namespace Rows
variable (h : q.Rows x c₁ C d)
include h

theorem baseline_group (hε : 0 < ε) (hs : S.PosSemidef) (i : ι) (hi : i ∈ q.I) :
    (∑ j ∈ (q.G i).rows, quad S (x.v j) / (x.ell j^2 + ε^2)) ≤
      (C/c₁^2) * q.w i * S.trace := by
  have hc := h.constants.1
  have hg := h.eq1 i hi
  calc
    _ ≤ ∑ j ∈ (q.G i).rows, (1/c₁^2)*(quad S (x.v j)/x.target j^2) := by
      refine sum_le_sum fun j hj => ?_
      have hp := mul_pos hc (hg.positive j hj)
      have he := (pow_le_pow_left₀ hp.le (hg.gap j hj) 2).trans_eq (sq_abs _)
      apply (div_le_div_of_nonneg_left (quad_nn hs (x.v j)) (pow_pos hp 2)
        (he.trans (le_add_of_nonneg_right (pow_pos hε 2).le))).trans_eq
      rw [mul_pow]
      ring
    _ ≤ (1/c₁^2) * (C * q.w i * S.trace) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hg.matrix.quad_bound hs) (by positivity)
    _ = _ := by ring

theorem baseline_frame (hε : 0 < ε) (hs : S.PosSemidef) :
    (∑ j ∈ q.ordinary, quad S (x.v j) / (x.ell j^2 + ε^2)) ≤
      (C/c₁^2) * (∑ i ∈ q.I, q.w i) * S.trace := by
  have hd : (↑q.I : Set ι).PairwiseDisjoint (fun i => (q.G i).rows) :=
    fun i hi j hj hn => h.disjoint i hi j hj hn
  rw [ordinary,sum_biUnion hd]
  refine (sum_le_sum (fun i hi => h.baseline_group hε hs i hi)).trans_eq ?_
  rw [← sum_mul,← mul_sum]

theorem baseline_frame_total (hε : 0 < ε) (hs : S.PosSemidef) :
    (∑ j ∈ q.ordinary, quad S (x.v j) / (x.ell j^2 + ε^2)) ≤
      (C/c₁^2) * (q.earlyBound + 15*q.p*q.mStar) * S.trace :=
  (h.baseline_frame hε hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left q.baseline_weights (div_nonneg h.constants.2.le (sq_nonneg _)))
    hs.trace_nonneg)

theorem baseline_frame_late (hε : 0 < ε) (hs : S.PosSemidef) (hl : q.lateStart ≤ q.now) :
    (∑ j ∈ q.ordinary, quad S (x.v j) / (x.ell j^2 + ε^2)) ≤
      (C/c₁^2) * (15*q.p*q.mStar) * S.trace := by
  have hw : q.I ⊆ q.eligible := by rw [q.eligible_late hl]
  exact (h.baseline_frame hε hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (q.total_weights hw) (div_nonneg h.constants.2.le (sq_nonneg _)))
    hs.trace_nonneg)

end Rows
end Groups
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 1, phase two

The index is the number of restrictions already made in phase two.
The first plateau input has a = 1/T. The following ⌈350T⌉ updates
leave a unchanged, including the first ⌈150T⌉ early updates.
The price uses the initial Λ₀ throughout.
-/
noncomputable section
namespace Slicing.Paper
open Finset Real
variable {n i j m : ℕ}

def priceTwo (Λ₀ : ℝ) (i : ℕ) := (2:ℝ)^i*Λ₀

theorem priceTwo_zero (Λ₀ : ℝ) : priceTwo Λ₀ 0 = Λ₀ := by simp [priceTwo]

theorem priceTwo_succ (Λ₀ : ℝ) (i : ℕ) : priceTwo Λ₀ (i+1) = 2*priceTwo Λ₀ i := by
  rw [priceTwo,priceTwo,pow_succ',mul_assoc]

def dRadTwo (_ : ℕ) : ℝ := 1

def firstTwo (i : ℕ) := (99/100:ℝ)^i/100

theorem reaches (ht : 0 < T n) : ∃ i : ℕ, firstTwo i ≤ 1/T n := by
  obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 100/T n)
    (by norm_num : (99/100:ℝ) < 1)
  exact ⟨i,(div_le_iff₀ (by norm_num : (0:ℝ)<100)).mpr
    (hi.le.trans_eq (by ring))⟩

def plateauStart (n : ℕ) := if ht : 0 < T n then Nat.find (reaches ht) else 0
def plateauEnd (n : ℕ) := plateauStart n + ⌈350*T n⌉₊

def aTwo (n i : ℕ) : ℝ :=
  if i < plateauStart n then firstTwo i
  else max (1/L n) ((19/20:ℝ)^(i-plateauEnd n)/T n)

def earlyTwo (n i : ℕ) := i < plateauStart n + ⌈150*T n⌉₊
def lateTwo (n i : ℕ) := plateauStart n + ⌈150*T n⌉₊ ≤ i
def finalTwo (n i : ℕ) := lateTwo n i ∧ aTwo n i ≤ T n/L n

instance (n i : ℕ) : Decidable (earlyTwo n i) := by unfold earlyTwo; infer_instance
instance (n i : ℕ) : Decidable (lateTwo n i) := by unfold lateTwo; infer_instance
instance (n i : ℕ) : Decidable (finalTwo n i) := by unfold finalTwo; infer_instance

theorem lateTwo_iff : lateTwo n i ↔ ¬ earlyTwo n i := not_lt.symm

theorem finalTwo_le (h : finalTwo n i) : aTwo n i ≤ T n/L n := h.2

def horizonTwo (n : ℕ) := ⌈2*Real.logb 2 n⌉₊

theorem firstTwo_hit (ht : 0 < T n) : firstTwo (plateauStart n) ≤ 1/T n := by
  rw [plateauStart,dite_eq_left ht]
  exact Nat.find_spec (reaches ht)

theorem firstTwo_before (ht : 0 < T n) (hi : i < plateauStart n) :
    1/T n < firstTwo i := by
  rw [plateauStart,dite_eq_left ht] at hi
  exact lt_of_not_ge (Nat.find_min (reaches ht) hi)

private theorem tp (hT : 100 ≤ T n) : 0 < T n := by linarith only [hT]

private theorem floors (hL : 0 < L n) (hT : 100 ≤ T n) : 1/L n ≤ 1/T n :=
  one_div_le_one_div_of_le (tp hT) ((log_le_sub_one_of_pos hL).trans (by linarith))

theorem aTwo_lower (hL : 0 < L n) (hT : 100 ≤ T n) (i : ℕ) : 1/L n ≤ aTwo n i := by
  unfold aTwo
  split
  next hi => exact (floors hL hT).trans (firstTwo_before (tp hT) hi).le
  exact le_max_left _ _

theorem aTwo_upper (hL : 0 < L n) (hT : 100 ≤ T n) (i : ℕ) : aTwo n i ≤ 1/100 := by
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<100) hT
  unfold aTwo
  split
  · exact div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
  · exact max_le ((floors hL hT).trans hh)
      ((div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (tp hT).le).trans hh)

theorem aTwo_pos (hL : 0 < L n) (hT : 100 ≤ T n) (i : ℕ) : 0 < aTwo n i :=
  (one_div_pos.mpr hL).trans_le (aTwo_lower hL hT i)

theorem aTwo_plateau (hL : 0 < L n) (hT : 100 ≤ T n)
    (hi : plateauStart n ≤ i) (hi' : i ≤ plateauEnd n) : aTwo n i = 1/T n := by
  rw [aTwo,ite_eq_right (not_lt.mpr hi),Nat.sub_eq_zero_of_le hi',pow_zero,max_eq_right (floors hL hT)]

theorem aTwo_zero (hL : 0 < L n) (hT : 100 ≤ T n) : aTwo n 0 = 1/100 := by
  by_cases hi : 0 < plateauStart n
  · rw [aTwo,ite_eq_left hi,firstTwo,pow_zero]
  · have hh := firstTwo_hit (tp hT)
    rw [Nat.eq_zero_of_not_pos hi,firstTwo,pow_zero] at hh
    exact le_antisymm (aTwo_upper hL hT _)
      (hh.trans_eq (aTwo_plateau hL hT (le_of_not_gt hi) (Nat.zero_le _)).symm)

theorem plateauStart_le_end (n : ℕ) : plateauStart n ≤ plateauEnd n := Nat.le_add_right _ _

theorem aTwo_first_update (hL : 0 < L n) (hT : 100 ≤ T n) (hi : i < plateauStart n) :
    aTwo n (i+1) = max (1/T n) (99/100*aTwo n i) := by
  have he : firstTwo (i+1) = 99/100 * aTwo n i := by
    rw [aTwo,ite_eq_left hi,firstTwo,firstTwo,pow_succ]
    ring
  rw [← he]
  rcases (show i+1 ≤ plateauStart n from hi).eq_or_lt with hh|hh
  · rw [hh,aTwo_plateau hL hT le_rfl (plateauStart_le_end _),
      max_eq_left (firstTwo_hit (tp hT))]
  · rw [aTwo,ite_eq_left hh,max_eq_right (firstTwo_before (tp hT) hh).le]

theorem aTwo_hold (hL : 0 < L n) (hT : 100 ≤ T n)
    (hi : plateauStart n ≤ i) (hi' : i < plateauEnd n) :
    aTwo n (i+1) = aTwo n i := by
  rw [aTwo_plateau hL hT (hi.trans (Nat.le_succ _)) hi',aTwo_plateau hL hT hi hi'.le]

theorem aTwo_last_update (hL : 0 < L n) (hi : plateauEnd n ≤ i) :
    aTwo n (i+1) = max (1/L n) (19/20*aTwo n i) := by
  have hh := (plateauStart_le_end n).trans hi
  rw [aTwo,ite_eq_right (not_lt.mpr (hh.trans (Nat.le_succ _))),aTwo,
    ite_eq_right (not_lt.mpr hh),Nat.succ_sub hi,pow_succ',mul_div_assoc,
    mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 19/20),← max_assoc,
    max_eq_left (mul_le_of_le_one_left (one_div_pos.mpr hL).le (by norm_num))]

theorem aTwo_adjacent (hL : 0 < L n) (hT : 100 ≤ T n) (i : ℕ) :
    19/20*aTwo n i ≤ aTwo n (i+1) ∧ aTwo n (i+1) ≤ aTwo n i := by
  have hp := aTwo_pos hL hT i
  by_cases hs : i < plateauStart n
  · have h : 1/T n ≤ aTwo n i := by
      rw [aTwo,ite_eq_left hs]
      exact (firstTwo_before (tp hT) hs).le
    rw [aTwo_first_update hL hT hs]
    exact ⟨(show 19/20*aTwo n i ≤ 99/100*aTwo n i by linarith only [hp]).trans
      (le_max_right _ _),max_le h (by linarith only [hp])⟩
  by_cases he : i < plateauEnd n
  · rw [aTwo_hold hL hT (le_of_not_gt hs) he]
    exact ⟨by linarith only [hp],le_rfl⟩
  rw [aTwo_last_update hL (le_of_not_gt he)]
  exact ⟨le_max_right _ _,max_le (aTwo_lower hL hT i) (by linarith only [hp])⟩

theorem aTwo_antitone (hL : 0 < L n) (hT : 100 ≤ T n) : Antitone (aTwo n) :=
  antitone_nat_of_succ_le fun i => (aTwo_adjacent hL hT i).2

theorem finalTwo_mono (hL : 0 < L n) (hT : 100 ≤ T n) (hi : finalTwo n i) (hij : i ≤ j) :
    finalTwo n j :=
  ⟨Nat.le_trans hi.1 hij,(aTwo_antitone hL hT hij).trans hi.2⟩

theorem two_log_bound (hL : 0 < L n) (hT : 100 ≤ T n) :
    T n ^ 2 < L n ∧ 100*T n ≤ L n := by
  have h := pow_le_pow_left₀ (show 0 ≤ T n/3 + 1 by linarith only [hT])
    (add_one_le_exp _) 3
  rw [← exp_nat_mul,show ((3:ℕ):ℝ)*(T n/3) = T n by norm_num; ring] at h
  have he : exp (T n) = L n := exp_log hL
  rw [he] at h
  have ht := tp hT
  have hs : T n^2 < L n := by
    linarith only [h,ht,mul_le_mul_of_nonneg_right hT (sq_nonneg (T n)),sq_nonneg (T n)]
  exact ⟨hs,by linarith only [hs,mul_le_mul_of_nonneg_right hT ht.le]⟩

theorem finalTwo_after (hL : 0 < L n) (hT : 100 ≤ T n) (hi : finalTwo n i) :
    plateauEnd n < i := by
  by_contra! hh
  have h₁ : plateauStart n ≤ i := le_trans (Nat.le_add_right _ _) hi.1
  have h := hi.2
  rw [aTwo_plateau hL hT h₁ hh,div_le_div_iff₀ (tp hT) hL] at h
  linarith only [h,(two_log_bound hL hT).1]

/-- The tail consists of a geometric part and the clamped floor. -/
theorem aTwo_tail_sum (hL : 0 < L n) (hT : 100 ≤ T n) (hi : plateauEnd n ≤ i) (m : ℕ) :
    ∑ j ∈ range m, aTwo n (i+j) ≤ m/L n + 20*aTwo n i := by
  let f j := aTwo n (i+j)
  have hs (j : ℕ) (_ : j ∈ range m) :
      f j ≤ 1/L n + 20*(f j-f (j+1)) := by
    have h₀ := aTwo_lower hL hT (i+j)
    have hh : f (j+1) = max (1/L n) (19/20*f j) := by
      unfold f
      rw [← Nat.add_assoc,aTwo_last_update hL (hi.trans (Nat.le_add_right _ _))]
    change 1/L n ≤ f j at h₀
    rw [hh]
    rcases le_total (1/L n) (19/20*f j) with h|h
    · rw [max_eq_right h]
      linarith only [one_div_pos.mpr hL]
    · rw [max_eq_left h]
      linarith only [h₀]
  have ht := sum_le_sum hs
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_range_sub',
    ← mul_div_assoc,mul_one] at ht
  change ∑ j ∈ range m, f j ≤ _
  have hz : f 0 = aTwo n i := rfl
  have hn : 0 ≤ f m := (aTwo_pos hL hT _).le
  linarith only [ht,hz,hn]

private theorem log_two_lower : 4/7 ≤ log 2 := by
  have h : (7:ℝ)/5 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have hp : 0 < √2 := by positivity
  have hi : (√2)⁻¹ ≤ 5/7 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith only [h]
  have hh := one_sub_inv_le_log_of_pos hp
  rw [log_sqrt (by norm_num)] at hh
  linarith only [hi,hh]

theorem horizonTwo_le (hL : 0 < L n) (hm : m ≤ horizonTwo n) :
    (m:ℝ)/L n ≤ 2/log 2 + 1/L n := by
  have hl : 0 < log 2 := by linarith only [log_two_lower]
  have he : horizonTwo n = ⌈2/log 2*L n⌉₊ := by
    rw [horizonTwo,logb,L]
    congr 1
    ring
  rw [div_le_iff₀ hL,add_mul,div_mul_cancel₀ _ hL.ne']
  refine (Nat.cast_le.mpr hm).trans ?_
  rw [he]
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-- The contribution from the clamped floor is at most 2/log 2 + 1/L.
The geometric part contributes at most 20T/L. -/
theorem sum_finalTwo_prefix (hL : 0 < L n) (hT : 100 ≤ T n) (hm : m ≤ horizonTwo n) :
    ∑ i ∈ (range m).filter (finalTwo n), aTwo n i ≤ 2/log 2 + (1+20*T n)/L n := by
  let I := (range m).filter (finalTwo n)
  have ht := tp hT
  have hl : 0 < log 2 := by linarith only [log_two_lower]
  by_cases hh : I.Nonempty
  · let r := I.min' hh
    have hfin : finalTwo n r := (mem_filter.mp (I.min'_mem hh)).2
    have hsub : I ⊆ (range m).image (fun j => r+j) := by
      intro i hi
      have hle : r ≤ i := I.min'_le i hi
      have hi' := mem_range.mp (mem_filter.mp hi).1
      exact mem_image.mpr ⟨i-r,mem_range.mpr (by omega),Nat.add_sub_of_le hle⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (aTwo_pos hL hT i).le)).trans ?_
    rw [sum_image (fun i _ j _ h => Nat.add_left_cancel h)]
    refine (aTwo_tail_sum hL hT (finalTwo_after hL hT hfin).le m).trans ?_
    rw [add_div,← add_assoc,mul_div_assoc]
    exact add_le_add (horizonTwo_le hL hm) (mul_le_mul_of_nonneg_left hfin.2 (by norm_num))
  · rw [show (range m).filter (finalTwo n) = ∅ from not_nonempty_iff_eq_empty.mp hh,sum_empty]
    positivity

theorem sum_finalTwo (hL : 0 < L n) (hT : 100 ≤ T n) :
    ∑ i ∈ (range (horizonTwo n)).filter (finalTwo n), aTwo n i < 4 := by
  apply (sum_finalTwo_prefix hL hT le_rfl).trans_lt
  have hl : 0 < log 2 := by linarith only [log_two_lower]
  have h₁ : 2/log 2 ≤ 7/2 := by rw [div_le_iff₀ hl]; linarith only [log_two_lower]
  have h₂ : (1+20*T n)/L n < 1/2 := by
    rw [div_lt_iff₀ hL]
    linarith only [hT,(two_log_bound hL hT).2]
  linarith only [h₁,h₂]

theorem aTwo_bounds (hL : 0 < L n) (hT : 100 ≤ T n) (i : ℕ) :
    1/L n ≤ aTwo n i ∧ aTwo n i ≤ 1/100 ∧ 0.95*aTwo n i ≤ aTwo n (i+1) :=
  ⟨aTwo_lower hL hT i,aTwo_upper hL hT i,by
    rw [show (0.95:ℝ)=19/20 by norm_num]
    exact (aTwo_adjacent hL hT i).1⟩

theorem aTwo_sum_before (n : ℕ) : (∑ i ∈ range (plateauStart n), aTwo n i) ≤ 1 := by
  let f (i : ℕ) := (99/100:ℝ)^i
  have h (i) (hi : i ∈ range (plateauStart n)) : aTwo n i = f i-f (i+1) := by
    unfold f
    rw [aTwo,ite_eq_left (mem_range.mp hi),firstTwo,pow_succ]
    ring
  rw [sum_congr rfl h,sum_range_sub']
  exact (sub_le_self _ (show 0 ≤ f (plateauStart n) by unfold f; positivity)).trans_eq (pow_zero _)

theorem aTwo_sum_hold (hL : 0 < L n) (hT : 100 ≤ T n) :
    (∑ j ∈ range ⌈350*T n⌉₊, aTwo n (plateauStart n+j)) = (⌈350*T n⌉₊:ℝ)/T n := by
  have h (j) (hj : j ∈ range ⌈350*T n⌉₊) :
      aTwo n (plateauStart n+j) = 1/T n :=
    aTwo_plateau hL hT (Nat.le_add_right _ _) (Nat.add_le_add_left (mem_range.mp hj).le _)
  rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one]

theorem aTwo_sum (hL : 0 < L n) (hT : 100 ≤ T n) (hm : m ≤ horizonTwo n) :
    (∑ i ∈ range m, aTwo n i) ≤ 355 := by
  have ht := tp hT
  have hsub : range m ⊆ range (plateauEnd n + m) := range_mono (Nat.le_add_left _ _)
  apply (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (aTwo_pos hL hT i).le).trans
  have h₀ := aTwo_sum_before n
  have h₁ := aTwo_tail_sum hL hT (le_refl (plateauEnd n)) m
  rw [aTwo_plateau hL hT (plateauStart_le_end n) le_rfl] at h₁
  have h₂ : (⌈350*T n⌉₊:ℝ)/T n ≤ 350+1/T n := by
    rw [div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne']
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hl : 0 < log 2 := by linarith only [log_two_lower]
  have h₃ : 2/log 2 ≤ 7/2 := by rw [div_le_iff₀ hl]; linarith only [log_two_lower]
  have h₄ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<100) hT
  have hpre : (∑ i ∈ range (plateauEnd n), aTwo n i) ≤ 1+(350+1/T n) := by
    rw [plateauEnd,sum_range_add,aTwo_sum_hold hL hT]
    exact add_le_add h₀ h₂
  rw [sum_range_add]
  linarith only [hpre,h₁,horizonTwo_le hL hm,h₃,h₄,floors hL hT]

theorem aTwo_reaches_floor (hL : 0 < L n) (hT : 100 ≤ T n) :
    ∃ i, ∀ j ≥ i, aTwo n j = 1/L n := by
  have ht := tp hT
  obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < T n/L n)
    (by norm_num : (19/20:ℝ)<1)
  refine ⟨plateauEnd n+i,fun j hj => le_antisymm ?_ (aTwo_lower hL hT j)⟩
  apply (aTwo_antitone hL hT hj).trans
  have h := (plateauStart_le_end n).trans (Nat.le_add_right _ i)
  rw [aTwo,ite_eq_right (not_lt.mpr h),Nat.add_sub_cancel_left]
  exact max_le le_rfl ((div_le_iff₀ ht).mpr (hi.le.trans_eq (by ring)))

/-- The budget at the first input below one takes precedence if it
occurs before the prescribed horizon. -/
def stopTwo (n : ℕ) (B : ℕ → ℝ) : ℕ :=
  Nat.find (show ∃ i, B i < 1 ∨ i = horizonTwo n from ⟨_,Or.inr rfl⟩)

theorem stopTwo_spec (n : ℕ) (B : ℕ → ℝ) :
    B (stopTwo n B) < 1 ∨ stopTwo n B = horizonTwo n :=
  Nat.find_spec (show ∃ i, B i < 1 ∨ i = horizonTwo n from ⟨_,Or.inr rfl⟩)

theorem stopTwo_le (n : ℕ) (B : ℕ → ℝ) : stopTwo n B ≤ horizonTwo n :=
  Nat.find_min' _ (Or.inr rfl)

theorem stopTwo_before (B : ℕ → ℝ) (hi : i < stopTwo n B) : 1 ≤ B i :=
  le_of_not_gt fun h => Nat.find_min _ hi (Or.inl h)

theorem aTwo_sum_stop (hL : 0 < L n) (hT : 100 ≤ T n) (B : ℕ → ℝ) :
    (∑ i ∈ range (stopTwo n B), aTwo n i) ≤ 355 :=
  aTwo_sum hL hT (stopTwo_le _ _)

theorem horizonTwo_price (n : ℕ) : (n:ℝ)^2 ≤ 2^horizonTwo n := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h : 2*Real.logb 2 n ≤ horizonTwo n := Nat.le_ceil _
  rw [logb,← mul_div_assoc,div_le_iff₀ (by linarith only [log_two_lower] : 0 < log 2)] at h
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat]
  exact h

open Filter

theorem finalTwo_remainder :
    Tendsto (fun n => (1+20*T n)/L n) atTop (nhds 0) := by
  have hh : Tendsto (fun n => 21 / T n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_T
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [tendsto_L.eventually (eventually_gt_atTop 0),
      tendsto_T.eventually (eventually_ge_atTop 100)] with n hl ht
    have := tp ht
    change 0 ≤ (1+20*T n)/L n
    positivity
  · filter_upwards [tendsto_L.eventually (eventually_gt_atTop 0),
      tendsto_T.eventually (eventually_ge_atTop 100)] with n hl ht
    rw [div_le_div_iff₀ hl (tp ht)]
    linarith only [(two_log_bound hl ht).1,(two_log_bound hl ht).2,tp ht]

theorem eventually_sum_finalTwo :
    ∀ᶠ n in atTop, ∑ i ∈ (range (horizonTwo n)).filter (finalTwo n), aTwo n i < 4 := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 0),
    tendsto_T.eventually (eventually_ge_atTop 100)] with n hl ht
  exact sum_finalTwo hl ht

end Slicing.Paper
end
end

@[expose] public section

/-! # The symmetric score-penalty estimate (7)
The constant τ below may include the absolute constants from both the
boundedness and curvature estimates of a summand of (6). The bound
uses two applications of the ordinary mean-value theorem. -/
noncomputable section
namespace Slicing.RealMove
open Finset

def ScorePenalty (φ : ℝ → ℝ) (ε τ : ℝ) : Prop :=
  (∀ g : ℝ, 0 ≤ φ g ∧ φ g ≤ τ) ∧
    ∃ f f' : ℝ → ℝ, (∀ g, HasDerivAt φ (f g) g) ∧
      (∀ g, HasDerivAt f (f' g) g) ∧ (∀ g, |f' g| * (g^2+ε^2) ≤ τ)

variable {φ : ℝ → ℝ} {ε τ : ℝ} {g u : ℝ}

private theorem ScorePenalty.central (h : ScorePenalty φ ε τ) (he : 0 < ε)
    (ht : 0 ≤ τ) (hu : 0 < u) (hq : 4*u^2 ≤ g^2+ε^2) :
    φ (g+u) + φ (g-u) - 2*φ g ≤ 8*τ*(u^2/(g^2+ε^2)) := by
  obtain ⟨_,f,f',h₁,h₂,h₃⟩ := h
  have hc : Continuous φ := continuous_iff_continuousAt.mpr
    (fun z => (h₁ z).continuousAt)
  have hc' : Continuous f := continuous_iff_continuousAt.mpr
    (fun z => (h₂ z).continuousAt)
  obtain ⟨a,ha,hfa⟩ := exists_hasDerivAt_eq_slope φ f
    (show g-u < g by linarith) hc.continuousOn (fun z _ => h₁ z)
  obtain ⟨b,hb,hfb⟩ := exists_hasDerivAt_eq_slope φ f
    (show g < g+u by linarith) hc.continuousOn (fun z _ => h₁ z)
  obtain ⟨c,hc,hfc⟩ := exists_hasDerivAt_eq_slope f f' (ha.2.trans hb.1)
    hc'.continuousOn (fun z _ => h₂ z)
  rw [sub_sub_cancel,eq_div_iff hu.ne'] at hfa
  rw [add_sub_cancel_left,eq_div_iff hu.ne'] at hfb
  have hba : 0 < b-a := sub_pos.mpr (ha.2.trans hb.1)
  rw [eq_div_iff hba.ne'] at hfc
  have heq : φ (g+u) + φ (g-u) - 2*φ g = f' c * (b-a)*u := by
    linarith only [hfa,hfb,congrArg (fun t => t*u) hfc]
  have hlen : b-a ≤ 2*u := by linarith only [ha.1,hb.2]
  have hdist : |g-c| ≤ u := abs_le.mpr
    ⟨by linarith only [hc.2,hb.2],by linarith only [hc.1,ha.1]⟩
  have hdist' := pow_le_pow_left₀ (abs_nonneg _) hdist 2
  rw [sq_abs] at hdist'
  have hg : g^2+ε^2 ≤ 4*(c^2+ε^2) := by
    linarith only [hq,hdist',sq_nonneg (g-2*c),sq_nonneg ε]
  have hg₀ : 0 < g^2+ε^2 := by positivity
  have hcur : f' c ≤ 4*τ / (g^2+ε^2) := by
    refine (le_abs_self _).trans ((le_div_iff₀ hg₀).mpr ?_)
    linarith only [h₃ c,mul_le_mul_of_nonneg_left hg (abs_nonneg (f' c))]
  rw [heq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hcur hlen hba.le
    (by positivity)) hu.le).trans_eq ?_
  ring

theorem ScorePenalty.symmetric_7 (h : ScorePenalty φ ε τ) (he : 0 < ε)
    (ht : 0 ≤ τ) (g u : ℝ) :
    φ (g+u) + φ (g-u) - 2*φ g ≤ 8*τ*min 1 (u^2/(g^2+ε^2)) := by
  have hg : 0 < g^2+ε^2 := by positivity
  have hsum : φ (g+u) + φ (g-u) - 2*φ g ≤ 2*τ := by
    linarith only [(h.1 (g+u)).2,(h.1 (g-u)).2,(h.1 g).1]
  by_cases hq : 4*u^2 ≤ g^2+ε^2
  · rw [min_eq_right ((div_le_one hg).mpr (by linarith only [hq,sq_nonneg u]))]
    rcases lt_trichotomy 0 u with hu | rfl | hu
    · exact h.central he ht hu hq
    · simp
      linarith
    · simpa only [neg_sq,sub_neg_eq_add,← sub_eq_add_neg,add_comm (φ (g-u))] using
        h.central (g := g) he ht (neg_pos.mpr hu) (by simpa using hq)
  · have hh : 1/4 ≤ u^2 / (g^2+ε^2) := (le_div_iff₀ hg).mpr (by linarith only [hq])
    have hlo := le_min (by norm_num : (1:ℝ)/4 ≤ 1) hh
    linarith only [hsum,mul_le_mul_of_nonneg_left hlo ht]

theorem min_le_log_twice {q : ℝ} (hq : 0 ≤ q) :
    min 1 q ≤ 2*Real.log (1+q) := by
  have hp : 0 < 1+q := by positivity
  have hh : q/(1+q) ≤ Real.log (1+q) := by
    rw [show q/(1+q) = 1-(1+q)⁻¹ by field_simp; ring]
    exact Real.one_sub_inv_le_log_of_pos hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_div_assoc,le_div_iff₀ hp]
  rcases le_total q 1 with q1 | q1
  · rw [min_eq_right q1]
    nlinarith
  rw [min_eq_left q1]
  linarith

variable {n k : ℕ} {x : Allowance n k} {P : (Fin n → ℝ) → ℝ}
   {B c t : ℝ} {u : Fin n → ℝ}

/-- Suppression on the large coordinates makes the radial summand
nonincreasing even if the objective contains other penalties. -/
theorem Optimum.radial_nonincrease (w : Optimum x P)
    (hb : 0 ≤ B) (hc : 0 ≤ c) (ht : 0 ≤ t) (hr : 0 < x.test.rad)
    (hcap : x.test.cap ≤ (x.test.rad/2)^2)
    (hu : ∀ i, (u i)^2 ≤ cutCap w.large x.test.cap i) :
    radial B x.test.rad c t (w.D + u) ≤ radial B x.test.rad c t w.D := by
  have hsup : ‖w.D+u‖ ≤ max ‖w.D‖ (3*x.test.rad/4) := by
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))).mpr
    intro i
    rw [Real.norm_eq_abs,Pi.add_apply]
    by_cases hi : i ∈ w.large
    · have he : (u i)^2 ≤ 0 := by simpa [cutCap,hi] using hu i
      rw [sq_eq_zero_iff.mp (he.antisymm (sq_nonneg _)),add_zero]
      exact le_max_of_le_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w.D i)
    have h₁ : |w.D i| ≤ x.test.rad/8 := le_of_not_gt
      (fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩))
    have h₂ : (u i)^2 ≤ x.test.cap := by simpa [cutCap,hi] using hu i
    have h₃ := abs_le_of_sq_le_sq (h₂.trans hcap) (by positivity)
    exact le_max_of_le_right ((abs_add_le _ _).trans (by linarith only [h₁,h₃,hr]))
  apply mul_le_mul_of_nonneg_left _ hb
  apply Real.rpow_le_rpow (mul_nonneg hc (le_max_right _ _)) _ ht
  apply mul_le_mul_of_nonneg_left _ hc
  refine max_le ?_ (le_max_right _ _)
  rcases le_max_iff.mp hsup with h | h
  · exact le_max_of_le_left (sub_le_sub (div_le_div_of_nonneg_right h hr.le) le_rfl)
  exact le_max_of_le_right (sub_nonpos.mpr ((div_le_iff₀ hr).mpr (by linarith)))

def withScores (x : LogTest n k) (B c t : ℝ) (φ : Fin k → ℝ → ℝ) (D : Fin n → ℝ) :=
  radial B x.rad c t D + ∑ j, φ j (eval x D j)

/-- The symmetric bound for the radial and Φ terms remains valid when
the objective minimized by the selected point also includes Π. -/
theorem withScores_variation {φ : Fin k → ℝ → ℝ}
    (w : Optimum x P)
    (hb : 0 ≤ B) (hc : 0 ≤ c) (ht : 0 ≤ t) (hr : 0 < x.test.rad)
    (hcap : x.test.cap ≤ (x.test.rad/2)^2)
    (hτ : 0 ≤ τ) (hφ : ∀ j, ScorePenalty (φ j) x.test.eps τ) :
    ∀ u : Fin n → ℝ, (∀ i, (u i)^2 ≤ cutCap w.large x.test.cap i) →
      withScores x.test B c t φ (w.D+u) + withScores x.test B c t φ (w.D-u) -
        2*withScores x.test B c t φ w.D ≤
        2*(8*τ)*∑ j, Real.log (1 + (response x.test u j)^2 / regular x.test w.D j) := by
  intro u hu
  have hp := w.radial_nonincrease hb hc ht hr hcap hu
  have hn := w.radial_nonincrease (u := -u) hb hc ht hr hcap
    (fun i => by simpa only [Pi.neg_apply,neg_sq] using hu i)
  rw [← sub_eq_add_neg] at hn
  have h₁ (j) : eval x.test (w.D + u) j = eval x.test w.D j + response x.test u j := by
    simpa using shift_eval x.test w.D u 1 j
  have h₂ (j) : eval x.test (w.D - u) j = eval x.test w.D j - response x.test u j := by
    simpa [sub_eq_add_neg] using shift_eval x.test w.D u (-1) j
  have hj (j) : φ j (eval x.test (w.D + u) j) + φ j (eval x.test (w.D - u) j) -
       2 * φ j (eval x.test w.D j) ≤ 2*(8*τ)*Real.log
        (1+(response x.test u j)^2 / regular x.test w.D j) := by
    rw [h₁,h₂]
    refine ((hφ j).symmetric_7 x.test.eps_pos hτ _ _).trans ?_
    have hlog := min_le_log_twice
      (div_nonneg (sq_nonneg (response x.test u j)) (reg_pos x.test w.D j).le)
    exact (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 8*τ)).trans_eq (by ring)
  have hsum := sum_le_sum (s := univ) (fun j _ => hj j)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum] at hsum
  unfold withScores
  linarith only [hp,hn,hsum]

theorem withScores_symmetric {φ : Fin k → ℝ → ℝ}
    (w : Optimum x (withScores x.test B c t φ))
    (hb : 0 ≤ B) (hc : 0 ≤ c) (ht : 0 ≤ t) (hr : 0 < x.test.rad)
    (hcap : x.test.cap ≤ (x.test.rad/2)^2)
    (hτ : 0 ≤ τ) (hφ : ∀ j, ScorePenalty (φ j) x.test.eps τ) :
    SymmetricPenalty w (8*τ) :=
  withScores_variation w hb hc ht hr hcap hτ hφ

end Slicing.RealMove
end
end

@[expose] public section

/-! # Scale-independent derivative bounds for the factors in (6) -/
noncomputable section
namespace Slicing.RealMove
open Real Filter Topology
variable {f g : ℝ → ℝ} {A B a : ℝ}

/-- Control of the first two derivatives in the positive variable q. -/
def Profile (f : ℝ → ℝ) (A : ℝ) : Prop :=
  1 ≤ A ∧ ∃ F G : ℝ → ℝ, ∀ q : ℝ, 0 < q →
    0 ≤ f q ∧ f q ≤ 1 ∧ HasDerivAt f (F q) q ∧ HasDerivAt F (G q) q ∧
    |F q| * q ≤ A ∧ |G q| * q^2 ≤ A

theorem Profile.mul (hf : Profile f A) (hg : Profile g B) :
    Profile (fun q => f q * g q) (A+B+2*A*B) := by
  obtain ⟨ha,F,G,h⟩ := hf
  obtain ⟨hb,U,V,k⟩ := hg
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  refine ⟨by nlinarith, fun q => F q * g q + f q * U q,
    fun q => G q*g q + F q*U q + (F q*U q+f q*V q),fun q hq => ?_⟩
  obtain ⟨f0,f1,dF,dG,bF,bG⟩ := h q hq
  obtain ⟨g0,g1,dU,dV,bU,bV⟩ := k q hq
  refine ⟨mul_nonneg f0 g0,(mul_le_of_le_one_right f0 g1).trans f1,dF.fun_mul dU,
    (dG.fun_mul dU).fun_add (dF.fun_mul dV),?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) hq.le).trans
    rw [abs_mul,abs_mul,abs_of_nonneg f0,abs_of_nonneg g0]
    have hu := mul_le_of_le_one_right (abs_nonneg (F q)) g1
    have hv := mul_le_of_le_one_left (abs_nonneg (U q)) f1
    linarith only [bF,bU,mul_le_mul_of_nonneg_right hu hq.le,
      mul_le_mul_of_nonneg_right hv hq.le,mul_nonneg ha'.le hb'.le]
  have h1 := (abs_add_le (G q*g q) (F q*U q))
  have h2 := (abs_add_le (F q*U q) (f q*V q))
  apply (mul_le_mul_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add h1 h2)) (sq_nonneg q)).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg f0,abs_of_nonneg g0]
  have hu := mul_le_of_le_one_right (abs_nonneg (G q)) g1
  have hv := mul_le_of_le_one_left (abs_nonneg (V q)) f1
  have hfu := mul_le_mul bF bU (by positivity) ha'.le
  linarith only [bG,bV,hfu,mul_le_mul_of_nonneg_right hu (sq_nonneg q),
    mul_le_mul_of_nonneg_right hv (sq_nonneg q)]

theorem Profile.reflect (hf : Profile f A) (ha : 0 < a) :
    Profile (fun q => f (a/q)) (3*A) := by
  obtain ⟨hA,F,G,h⟩ := hf
  refine ⟨by linarith,fun q => F (a/q)*(-a/q^2),
    fun q => G (a/q)*(-a/q^2)*(-a/q^2) + F (a/q)*(2*a/q^3),fun q hq => ?_⟩
  obtain ⟨h₀,h₁,hF,hG,bF,bG⟩ := h (a/q) (by positivity)
  have d : HasDerivAt (fun y => a/y) (-a/q^2) q := by
    simpa using (hasDerivAt_const q a).fun_div (hasDerivAt_id' q) hq.ne'
  have e : HasDerivAt (fun y => -a/y^2) (2*a/q^3) q := by
    convert (hasDerivAt_const q (-a)).fun_div ((hasDerivAt_id' q).fun_pow 2)
      (pow_ne_zero 2 hq.ne') using 1
    norm_num
    field_simp
  refine ⟨h₀,h₁,hF.comp q d,(hG.comp q d).fun_mul e,?_,?_⟩
  · rw [abs_mul,abs_div,abs_neg,abs_of_pos ha,abs_of_pos (sq_pos_of_pos hq)]
    rw [mul_assoc,div_mul_eq_mul_div,sq,mul_div_mul_right _ _ hq.ne']
    linarith only [bF,hA]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg q)).trans
  rw [abs_mul,abs_mul,abs_mul,abs_div,abs_neg,abs_of_pos ha,
    abs_of_pos (sq_pos_of_pos hq),abs_of_pos (show 0 < 2*a/q^3 by positivity)]
  have he : (|G (a/q)| * (a/q^2) * (a/q^2) + |F (a/q)| * (2*a/q^3)) * q^2 =
      |G (a/q)| * (a/q)^2 + 2*(|F (a/q)| *(a/q)) := by field_simp
  rw [he]
  linarith only [bF,bG]

def decay (a q : ℝ) := √(a / (a+q))

theorem decay_profile (ha : 0 < a) : Profile (decay a) 1 := by
  let F q := -decay a q / (2*(a+q))
  let G q := 3*decay a q / (4*(a+q)^2)
  refine ⟨le_rfl,F,G,fun q hq => ?_⟩
  have hp : 0 < a+q := by positivity
  have hn : 0 < decay a q := Real.sqrt_pos.mpr (by positivity)
  have hl : decay a q ≤ 1 := Real.sqrt_le_one.mpr
    ((div_le_one hp).mpr (by linarith))
  have hd := (hasDerivAt_id' q).const_add a
  have hF : HasDerivAt (decay a) (F q) q := by
    have h := ((hasDerivAt_const q a).fun_div hd hp.ne').sqrt
      (show a/(a+q) ≠ 0 by positivity)
    change HasDerivAt (decay a) ((_ / _) / (2 * decay a q)) q at h
    convert h using 1
    have hh : (decay a q)^2 = a/(a+q) := Real.sq_sqrt (by positivity)
    unfold F
    field_simp
    field_simp at hh
    linarith only [hh]
  have hG : HasDerivAt F (G q) q := by
    have he := hF.neg.fun_div (hd.const_mul 2) (show 2*(a+q) ≠ 0 by positivity)
    convert he using 1
    unfold F G
    simp only [Pi.neg_apply]
    field_simp
    ring
  refine ⟨hn.le,hl,hF,hG,?_,?_⟩
  ·
    unfold F
    rw [abs_div,abs_neg,abs_of_pos hn,abs_of_pos (by positivity : 0 < 2*(a+q)),
      div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  unfold G
  rw [abs_of_pos (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg q),
    pow_le_pow_left₀ hq.le (show q ≤ a+q by linarith) 2,sq_nonneg q]

/-- This explicit cutoff is the square of a smooth nondecreasing function. -/
def scoreCut (s : ℝ) := Real.smoothTransition (2*s-1) ^ 2

theorem scoreCut_mono : Monotone scoreCut :=
  fun _ _ h => pow_le_pow_left₀ (smoothTransition.nonneg _)
    (smoothTransition.monotone (by linarith)) _

theorem scoreCut_smooth {n : ℕ} : ContDiff ℝ n scoreCut := by
  unfold scoreCut
  have h : ContDiff ℝ n smoothTransition := by
    exact smoothTransition.contDiff
  exact (h.comp (by fun_prop : ContDiff ℝ n (fun s : ℝ => 2*s-1))).pow _

theorem scoreCut_zero {s : ℝ} (hs : s ≤ 1/2) : scoreCut s = 0 := by
  rw [scoreCut,smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem scoreCut_one {s : ℝ} (hs : 1 ≤ s) : scoreCut s = 1 := by
  rw [scoreCut,smoothTransition.one_of_one_le (by linarith),one_pow]

theorem scoreCut_profile : ∃ A, Profile scoreCut A := by
  let F := deriv scoreCut
  let G := deriv F
  have hc : ContDiff ℝ (1+1) scoreCut := by
    simpa [← one_add_one_eq_two] using (scoreCut_smooth (n := 2))
  have hf : ContDiff ℝ 1 F := hc.deriv'
  have hg : Continuous G := hf.continuous_deriv le_rfl
  let H (q : ℝ) := max (|F q| * q) (|G q| * q^2)
  have hcont : Continuous H := (hf.continuous.abs.mul continuous_id).max
    (hg.abs.mul (continuous_id.pow 2))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
    hcont.continuousOn
  refine ⟨max 1 C,le_max_left _ _,F,G,fun q hq => ?_⟩
  have hb : H q ≤ max 1 C := by
    rcases le_or_gt q 1 with hq' | hq'
    · exact le_max_of_le_right (hC (Set.mem_image_of_mem H ⟨hq.le,hq'⟩))
    have he : scoreCut =ᶠ[𝓝 q] fun _ => 1 :=
      (lt_mem_nhds hq').mono fun s hs => scoreCut_one (le_of_lt hs)
    have hF : F =ᶠ[𝓝 q] fun _ => 0 := by simpa using he.deriv
    have hG : G q = 0 := by simpa [G] using hF.deriv_eq
    exact le_max_of_le_left (by simp [H,hF.eq_of_nhds,hG])
  exact ⟨sq_nonneg _,(scoreCut_mono (le_max_left q 1)).trans_eq
    (scoreCut_one (le_max_right _ _)),(hc.differentiable (by norm_num) q).hasDerivAt,
    (hf.differentiable (by norm_num) q).hasDerivAt,(max_le_iff.mp hb).1,(max_le_iff.mp hb).2⟩

end Slicing.RealMove
end
end

@[expose] public section

/-! # The explicit penalty (6) and its common deleted set in (31) -/
noncomputable section
namespace Slicing.RealMove
open Real Finset

theorem Profile.toScore {f : ℝ → ℝ} {A ε τ : ℝ} (h : Profile f A)
    (he : 0 < ε) (ht : 0 ≤ τ) :
    ScorePenalty (fun g => τ * f (g^2+ε^2)) ε (6*A*τ) := by
  obtain ⟨ha,F,G,h⟩ := h
  let q (g : ℝ) := g^2+ε^2
  have hp (g : ℝ) : 0 < q g := by unfold q; positivity
  have hd (g : ℝ) : HasDerivAt q (2*g) g := by
    simpa [q] using ((hasDerivAt_id' g).fun_pow 2).add_const (ε^2)
  refine ⟨fun g => ?_,fun g => τ*(F (q g)*(2*g)),
    fun g => τ*(G (q g)*(2*g)*(2*g) + F (q g)*2),fun g => ?_,fun g => ?_,fun g => ?_⟩
  · obtain ⟨hf,hf',_⟩ := h (q g) (hp g)
    exact ⟨mul_nonneg ht hf,(mul_le_of_le_one_right ht hf').trans
      (le_mul_of_one_le_left ht (by linarith))⟩
  · exact (((h (q g) (hp g)).2.2.1.comp g (hd g)).const_mul τ)
  · have hd' : HasDerivAt (fun t : ℝ => 2*t) 2 g := by
      simpa using (hasDerivAt_id' g).const_mul 2
    exact (((h (q g) (hp g)).2.2.2.1.comp g (hd g)).fun_mul hd').const_mul τ
  obtain ⟨_,_,_,_,hf,hg⟩ := h (q g) (hp g)
  rw [abs_mul,abs_of_nonneg ht,mul_assoc,mul_comm (6*A)]
  apply mul_le_mul_of_nonneg_left _ ht
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (hp g).le).trans
  simp only [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hl : |g|^2 ≤ q g := by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hq := hp g
  linarith only [hf,hg,mul_le_mul_of_nonneg_left hl
    (show 0 ≤ |G (q g)| * q g by positivity)]

/-- A summand of (6) evaluated at the score g of a row. -/
def phi6 (L p ε τ g : ℝ) : ℝ :=
  let s := 1/(p*(g^2+ε^2))
  τ * √(s/(L+s)) * √(L*s/(1+L*s)) * scoreCut (L^(9/4:ℝ)*s)

theorem phi6_bound : ∃ C : ℝ, 0 < C ∧ ∀ {L p ε τ : ℝ},
    0 < L → 0 < p → 0 < ε → 0 ≤ τ → ScorePenalty (phi6 L p ε τ) ε (C*τ) := by
  obtain ⟨A,hA⟩ := scoreCut_profile
  have ha := zero_lt_one.trans_le hA.1
  refine ⟨6*((1+1+2*1*1)+3*A+2*(1+1+2*1*1)*(3*A)),by positivity,?_⟩
  intro L p ε τ hL hp he ht
  have h₁ := decay_profile (show 0 < 1/(L*p) by positivity)
  have h₂ := decay_profile (show 0 < L/p by positivity)
  have h₃ := hA.reflect (show 0 < L^(9/4:ℝ)/p by positivity)
  have heq : phi6 L p ε τ = fun g =>
      τ * (decay (1/(L*p)) (g^2+ε^2) * decay (L/p) (g^2+ε^2) *
        scoreCut ((L^(9/4:ℝ)/p)/(g^2+ε^2))) := by
    funext g
    generalize hq : g^2+ε^2 = q
    have hq' : 0 < q := hq ▸ by positivity
    unfold phi6 decay
    dsimp
    rw [hq,← mul_assoc,← mul_assoc]
    have h₁ : (1/(p*q))/(L+1/(p*q)) = (1/(L*p))/(1/(L*p)+q) := by field_simp; ring
    have h₂ : (L*(1/(p*q)))/(1+L*(1/(p*q))) = (L/p)/(L/p+q) := by field_simp; ring
    have h₃ : L^(9/4:ℝ)*(1/(p*q)) = L^(9/4:ℝ)/p/q := by field_simp
    rw [h₁,h₂,h₃]
  rw [heq]
  exact ((h₁.mul h₂).mul h₃).toScore he ht

variable {n k : ℕ} {L p τ ε B c t M Γ : ℝ} {x : Allowance n k}

/-- Universal constant for the estimate at every positive scale. -/
def phiConstant : ℝ := phi6_bound.choose

theorem phiConstant_pos : 0 < phiConstant := phi6_bound.choose_spec.1

def listedPhi (I : Finset (Fin k)) (L p ε τ : ℝ) (j : Fin k) (g : ℝ) :=
  if j ∈ I then phi6 L p ε τ g else 0

theorem listedPhi_bound (I : Finset (Fin k)) (hL : 0 < L) (hp : 0 < p)
    (he : 0 < ε) (hτ : 0 ≤ τ) (j : Fin k) :
    ScorePenalty (listedPhi I L p ε τ j) ε (phiConstant*τ) := by
  by_cases hj : j ∈ I
  · rw [show listedPhi I L p ε τ j = phi6 L p ε τ by funext g; simp [listedPhi,hj]]
    exact phi6_bound.choose_spec.2 hL hp he hτ
  have hn := mul_nonneg phiConstant_pos.le hτ
  rw [show listedPhi I L p ε τ j = fun _ => 0 by funext g; simp [listedPhi,hj]]
  exact ⟨fun _ => ⟨le_rfl,hn⟩,fun _ => 0,fun _ => 0,fun g => hasDerivAt_const g _,
    fun g => hasDerivAt_const g _,fun g => by simpa using hn⟩

theorem exists_phi_optimum (x : Allowance n k) (I : Finset (Fin k))
    (hL : 0 < L) (hp : 0 < x.test.p) (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    Nonempty (Optimum x (withScores x.test B c t
      (listedPhi I L x.test.p x.test.eps τ))) := by
  apply exists_optimum
  unfold withScores
  apply (continuous_radial ht).add
  apply continuous_finsetSum
  intro j _
  obtain ⟨_,f,_,hf,_⟩ := listedPhi_bound I hL hp x.test.eps_pos hτ j
  have hc := continuous_iff_continuousAt.mpr (fun g => (hf g).continuousAt)
  apply hc.comp (f := fun D => eval x.test D j)
  unfold eval
  fun_prop

/-- Equations (6), (7), (30), (31) with the actual frozen list I.
This is the late regime before the additional final penalty Π. -/
theorem phi_levels {I : Finset (Fin k)}
    (w : Optimum x (withScores x.test B c t (listedPhi I L x.test.p x.test.eps τ)))
    (ha : 0 ≤ x.test.ap) (hp : 6*x.test.ap ≤ x.test.p)
    (hb : 0 ≤ B) (hc : 0 ≤ c) (ht : 0 ≤ t) (hr : 0 < x.test.rad)
    (hδ : w.delta ≤ B) (hcap : x.test.cap ≤ (x.test.rad/2)^2)
    (hL : 0 < L) (hτ : 0 ≤ τ)
    (hsmall : 8*(phiConstant*τ)*Real.log L ≤ 1/(2*(1+6*Real.pi)))
    (hp' : 0 < x.test.p) (hΓ : 0 < Γ) (he : x.test.cap = Γ/x.test.p^2)
    (hM : 2 ≤ M) (hl : 1 ≤ Real.log L) (hm : M ≤ L^2) :
    AtLevels x.test w.D w.large (dyadicLevels M) (fun _ => 1) (2*B)
      (167772160*x.test.p*(2*B)/Γ * (6*Real.log L)) := by
  have hφ := listedPhi_bound I hL hp' x.test.eps_pos hτ
  have hn := mul_nonneg phiConstant_pos.le hτ
  have hsym := withScores_symmetric w hb hc ht hr hcap hn hφ
  have hd : 0 ≤ 8*(phiConstant*τ) := by positivity
  have hs := wave_small hl (show 0 < M by linarith) hm hd hsmall
  refine w.late_levels ha hp ?_ hb hδ hcap hsym hd hs hp' hΓ he hM hl hm
  exact add_nonneg (radial_nonneg hb hc _) (sum_nonneg (fun j _ => ((hφ j).1 _).1))

end Slicing.RealMove
end
end

@[expose] public section

/-! # §1, page 3. The penalty Φ, equations (6) and (7)

The index set is frozen at the input. The argument D of the penalty
is the displacement from that input, so its j-th score is ℓⱼ(x+D).
The number of completed late steps is zero at the first late input.
-/
noncomputable section
namespace Slicing.Paper
open Finset RealMove
open scoped ContDiff
variable {n k : ℕ} {L p ε τ s : ℝ}

def χRoot (s : ℝ) := Real.smoothTransition (2*s-1)
def χ (s : ℝ) := χRoot s ^ 2

theorem χRoot_smooth : ContDiff ℝ ∞ χRoot := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact h.comp (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ => 2*s-1))

theorem χ_smooth : ContDiff ℝ ∞ χ := χRoot_smooth.pow 2
theorem χ_mono : Monotone χ := scoreCut_mono
theorem χ_zero (h : s ≤ 1/2) : χ s = 0 := scoreCut_zero h
theorem χ_one (h : 1 ≤ s) : χ s = 1 := scoreCut_one h

theorem χ_bounds (s : ℝ) : 0 ≤ χ s ∧ χ s ≤ 1 :=
  ⟨sq_nonneg _,(χ_mono (le_max_left s 1)).trans_eq (χ_one (le_max_right _ _))⟩

/-- The scalar profile of (6). -/
def ϕ (L τ s : ℝ) :=
  τ * Real.sqrt (s/(L+s)) * Real.sqrt (L*s/(1+L*s)) * χ (L^(9/4:ℝ)*s)

def phiSummand (L p ε τ g : ℝ) := ϕ L τ (1/(p*(g^2+ε^2)))

theorem phiSummand_eq (L p ε τ : ℝ) : phiSummand L p ε τ = phi6 L p ε τ := rfl

def Φ (I : Finset (Fin k)) (L p ε τ : ℝ) (scores : Fin k → ℝ) :=
  ∑ j ∈ I, phiSummand L p ε τ (scores j)

theorem eq6 (I : Finset (Fin k)) (L p ε τ : ℝ) (scores : Fin k → ℝ) :
    Φ I L p ε τ scores = ∑ j ∈ I, ϕ L τ (1/(p*((scores j)^2+ε^2))) := rfl

theorem ϕ_bounds (hL : 0 < L) (ht : 0 ≤ τ) (hs : 0 ≤ s) :
    0 ≤ ϕ L τ s ∧ ϕ L τ s ≤ τ := by
  have h₁ : Real.sqrt (s/(L+s)) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left hL.le))
  have h₂ : Real.sqrt (L*s/(1+L*s)) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one))
  have h₃ := χ_bounds (L^(9/4:ℝ)*s)
  unfold ϕ
  refine ⟨mul_nonneg (by positivity) h₃.1,?_⟩
  exact (mul_le_of_le_one_right (by positivity) h₃.2).trans
    ((mul_le_of_le_one_right (by positivity) h₂).trans (mul_le_of_le_one_right ht h₁))

theorem phiSummand_bounds (hL : 0 < L) (hp : 0 < p) (ht : 0 ≤ τ) (g : ℝ) :
    0 ≤ phiSummand L p ε τ g ∧ phiSummand L p ε τ g ≤ τ :=
  ϕ_bounds hL ht (by positivity)

theorem Φ_bounds (I : Finset (Fin k)) (hL : 0 < L) (hp : 0 < p) (ht : 0 ≤ τ)
    (scores : Fin k → ℝ) :
    0 ≤ Φ I L p ε τ scores ∧ Φ I L p ε τ scores ≤ (I.card:ℝ)*τ := by
  refine ⟨sum_nonneg fun _ _ => (phiSummand_bounds hL hp ht _).1,?_⟩
  exact (sum_le_sum (s:=I) fun j _ => (phiSummand_bounds (ε:=ε) hL hp ht
    (scores j)).2).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem ϕ_smooth (hL : 0 < L) : ContDiffOn ℝ ∞ (ϕ L τ) (Set.Ioi 0) := by
  have h₁ : ContDiffOn ℝ ∞ (fun s => s/(L+s)) (Set.Ioi 0) :=
    contDiffOn_id.div (contDiffOn_const.add contDiffOn_id)
      (fun s hs => (add_pos hL (Set.mem_Ioi.mp hs)).ne')
  have hs : ContDiffOn ℝ ∞ (fun s => L*s) (Set.Ioi 0) := by fun_prop
  have h₂ : ContDiffOn ℝ ∞ (fun s => L*s/(1+L*s)) (Set.Ioi 0) :=
    hs.div (contDiffOn_const.add hs) (fun s h => (add_pos one_pos
      (mul_pos hL (Set.mem_Ioi.mp h))).ne')
  have h₃ : ContDiffOn ℝ ∞ (fun s => χ (L^(9/4:ℝ)*s)) (Set.Ioi 0) :=
    (χ_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun s => L^(9/4:ℝ)*s))).contDiffOn
  exact ((contDiffOn_const.mul (h₁.sqrt fun s h => by
    have := Set.mem_Ioi.mp h; positivity)).mul (h₂.sqrt fun s h => by
    have := Set.mem_Ioi.mp h; positivity)).mul h₃

theorem phiSummand_smooth (hL : 0 < L) (hp : 0 < p) (he : 0 < ε) :
    ContDiff ℝ ∞ (phiSummand L p ε τ) := by
  have h : ContDiff ℝ ∞ (fun g : ℝ => 1/(p*(g^2+ε^2))) :=
    contDiff_const.div (by fun_prop) (fun g => by positivity)
  exact contDiffOn_univ.mp ((ϕ_smooth hL).comp h.contDiffOn
    fun g _ => Set.mem_Ioi.mpr (by positivity))

theorem Φ_smooth (I : Finset (Fin k)) (hL : 0 < L) (hp : 0 < p) (he : 0 < ε) :
    ContDiff ℝ ∞ (Φ I L p ε τ) := by
  unfold Φ
  refine ContDiff.sum fun j _ => ?_
  exact (phiSummand_smooth hL hp he).comp (by fun_prop : ContDiff ℝ ∞ (fun v : Fin k → ℝ => v j))

namespace LogData
variable (d : LogData n k)

/-- Frozen using the input scores ℓⱼ(x), independently of every subsequent test. -/
def frozenI := (univ \ d.E).filter fun j => d.p*(d.ell j)^2 ≤ d.L^5

theorem mem_frozenI (j : Fin k) :
    j ∈ d.frozenI ↔ j ∉ d.E ∧ d.p*(d.ell j)^2 ≤ d.L^5 := by
  simp [frozenI]

def phiPenalty (τ : ℝ) (late : Bool) (lateSteps : ℕ) (D : Fin n → ℝ) :=
  if late = true ∧ ⌈100*d.T⌉₊ ≤ lateSteps then
    Paper.Φ d.frozenI d.L d.p d.ε τ (fun j => d.ell j + d.v j ⬝ᵥ D) else 0

theorem phiPenalty_early (τ : ℝ) (i : ℕ) (D : Fin n → ℝ) :
    d.phiPenalty τ false i D = 0 := by simp [phiPenalty]

theorem phiPenalty_wait {i : ℕ} (hi : i < ⌈100*d.T⌉₊) (τ : ℝ) (D : Fin n → ℝ) :
    d.phiPenalty τ true i D = 0 := by simp [phiPenalty,not_le.mpr hi]

theorem phiPenalty_active {i : ℕ} (hi : ⌈100*d.T⌉₊ ≤ i) (τ : ℝ) (D : Fin n → ℝ) :
    d.phiPenalty τ true i D =
      ∑ j ∈ d.frozenI, ϕ d.L τ (1/(d.p*((d.ell j + d.v j ⬝ᵥ D)^2+d.ε^2))) := by
  rw [phiPenalty,ite_eq_left ⟨rfl,hi⟩,eq6]

theorem phiPenalty_at_input (τ : ℝ) (late : Bool) (i : ℕ) :
    d.phiPenalty τ late i 0 =
      if late = true ∧ ⌈100*d.T⌉₊ ≤ i then Paper.Φ d.frozenI d.L d.p d.ε τ d.ell else 0 := by
  simp [phiPenalty]

theorem phiPenalty_bounds (ht : 0 ≤ τ) (late : Bool) (i : ℕ) (D : Fin n → ℝ) :
    0 ≤ d.phiPenalty τ late i D ∧ d.phiPenalty τ late i D ≤ (d.frozenI.card:ℝ)*τ := by
  unfold phiPenalty
  split
  · exact Φ_bounds d.frozenI (zero_lt_one.trans_le d.L_ge) d.p_pos ht _
  · exact ⟨le_rfl, by positivity⟩

theorem phiPenalty_smooth (τ : ℝ) (late : Bool) (i : ℕ) :
    ContDiff ℝ ∞ (d.phiPenalty τ late i) := by
  unfold phiPenalty
  by_cases h : late = true ∧ ⌈100*d.T⌉₊ ≤ i
  · simp only [ite_eq_left h]
    have hd : ContDiff ℝ ∞ (fun D : Fin n → ℝ => fun j => d.ell j + d.v j ⬝ᵥ D) := by
      unfold dotProduct
      fun_prop
    exact (Φ_smooth d.frozenI (zero_lt_one.trans_le d.L_ge) d.p_pos d.eps_pos).comp hd
  · simp only [ite_eq_right h]
    exact contDiff_const

/-- Substitute the penalty at the input into (5). -/
def withPhi (τ : ℝ) (late : Bool) (i : ℕ) (ht : 0 ≤ τ) (hCh : 0 ≤ d.Ch*d.T) :
    LogData n k := { d with
      Φ := d.phiPenalty τ late i 0
      extra_nn := add_nonneg (mul_nonneg hCh (Nat.cast_nonneg _)) (d.phiPenalty_bounds ht late i 0).1 }

theorem withPhi_betaPlus (τ : ℝ) (late : Bool) (i : ℕ) (ht : 0 ≤ τ) (hCh : 0 ≤ d.Ch*d.T) :
    (d.withPhi τ late i ht hCh).betaPlus =
      d.beta + d.Cf*d.T*d.E.card + d.Ch*d.T*d.ed + d.phiPenalty τ late i 0 := rfl

/-- The step index in the phase-two schedule is zero based. -/
def phiPenaltyTwo (τ : ℝ) (N i : ℕ) :=
  d.phiPenalty τ (decide (lateTwo N i)) (i-(plateauStart N+⌈150*Slicing.T N⌉₊))

theorem phiPenaltyTwo_early {N i : ℕ} (h : earlyTwo N i) (τ : ℝ) (D : Fin n → ℝ) :
    d.phiPenaltyTwo τ N i D = 0 := by
  rw [phiPenaltyTwo,decide_eq_false (fun h' => (lateTwo_iff.mp h') h),phiPenalty_early]

theorem phiPenaltyTwo_wait {N i : ℕ} (hd : d.T = Slicing.T N)
    (hl : lateTwo N i)
    (hi : i < plateauStart N + ⌈150*Slicing.T N⌉₊ + ⌈100*Slicing.T N⌉₊)
    (τ : ℝ) (D : Fin n → ℝ) : d.phiPenaltyTwo τ N i D = 0 := by
  rw [phiPenaltyTwo,decide_eq_true hl]
  unfold lateTwo at hl
  exact d.phiPenalty_wait (by rw [hd]; omega) _ _

theorem phiPenaltyTwo_active {N i : ℕ} (hd : d.T = Slicing.T N)
    (hi : plateauStart N + ⌈150*Slicing.T N⌉₊ + ⌈100*Slicing.T N⌉₊ ≤ i) (τ : ℝ) (D : Fin n → ℝ) :
    d.phiPenaltyTwo τ N i D =
      ∑ j ∈ d.frozenI, ϕ d.L τ (1/(d.p*((d.ell j + d.v j ⬝ᵥ D)^2+d.ε^2))) := by
  have hl : lateTwo N i := (Nat.le_add_right _ _).trans hi
  rw [phiPenaltyTwo,decide_eq_true hl]
  exact d.phiPenalty_active (by rw [hd]; omega) _ _

end LogData

/-- The first-derivative bound in regularized score units. -/
private theorem profile_first {f : ℝ → ℝ} {A : ℝ} (h : Profile f A)
    (he : 0 < ε) (ht : 0 ≤ τ) (g : ℝ) :
    |deriv (fun x => τ*f (x^2+ε^2)) g| * Real.sqrt (g^2+ε^2) ≤ 2*A*τ := by
  obtain ⟨_,F,G,hf⟩ := h
  let q := g^2+ε^2
  have hq : 0 < q := by unfold q; positivity
  have hd : HasDerivAt (fun x : ℝ => x^2+ε^2) (2*g) g := by
    simpa using ((hasDerivAt_id' g).fun_pow 2).add_const (ε^2)
  obtain ⟨_,_,hF,_,h₁,_⟩ := hf q hq
  have h₂ : deriv (fun x => τ*f (x^2+ε^2)) g = τ*(F q*(2*g)) :=
    ((hF.comp g hd).const_mul τ).deriv
  have hg : |g| ≤ Real.sqrt q :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))
  have h₃ : |g| * Real.sqrt q ≤ q :=
    (mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg _)).trans_eq (by rw [← sq,Real.sq_sqrt hq.le])
  rw [h₂,abs_mul,abs_mul,abs_mul,abs_of_nonneg ht,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change _ * Real.sqrt q ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₁ ht,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ τ*|F q| by positivity)]

private theorem uniform_profile : ∃ A : ℝ, 0 < A ∧ ∀ {L p : ℝ}, 0 < L → 0 < p →
    ∃ f : ℝ → ℝ, Profile f A ∧ ∀ {ε τ : ℝ}, 0 < ε →
      phiSummand L p ε τ = fun g => τ * f (g^2+ε^2) := by
  obtain ⟨C,hC⟩ := scoreCut_profile
  have hc := zero_lt_one.trans_le hC.1
  refine ⟨(1+1+2*1*1)+3*C+2*(1+1+2*1*1)*(3*C),by positivity,?_⟩
  intro L p hL hp
  have h₁ := decay_profile (show 0 < 1/(L*p) by positivity)
  have h₂ := decay_profile (show 0 < L/p by positivity)
  have h₃ := hC.reflect (show 0 < L^(9/4:ℝ)/p by positivity)
  refine ⟨_,(h₁.mul h₂).mul h₃,?_⟩
  intro ε τ he
  funext g
  generalize hq : g^2+ε^2 = q
  have hq' : 0 < q := hq ▸ by positivity
  rw [phiSummand_eq]
  unfold phi6 decay
  dsimp
  rw [hq,← mul_assoc,← mul_assoc]
  have r₁ : (1/(p*q))/(L+1/(p*q)) = (1/(L*p))/(1/(L*p)+q) := by field_simp; ring
  have r₂ : (L*(1/(p*q)))/(1+L*(1/(p*q))) = (L/p)/(L/p+q) := by field_simp; ring
  have r₃ : L^(9/4:ℝ)*(1/(p*q)) = L^(9/4:ℝ)/p/q := by field_simp
  rw [r₁,r₂,r₃]

/-- One absolute constant works for all parameters, including the score floor. -/
theorem phi_derivatives : ∃ C : ℝ, 0 < C ∧ ∀ {L p ε τ : ℝ}, 0 < L → 0 < p →
    0 < ε → 0 ≤ τ → ∀ g : ℝ,
      |deriv (phiSummand L p ε τ) g| ≤ C*τ/Real.sqrt (g^2+ε^2) ∧
      |deriv (deriv (phiSummand L p ε τ)) g| ≤ C*τ/(g^2+ε^2) := by
  obtain ⟨A,hA,h⟩ := uniform_profile
  refine ⟨6*A,by positivity,?_⟩
  intro L p ε τ hL hp he ht g
  obtain ⟨f,hf,heq⟩ := h hL hp
  rw [heq he]
  refine ⟨(le_div_iff₀ (by positivity)).mpr ((profile_first hf he ht g).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hA]) ht)),?_⟩
  obtain ⟨_,F,G,hF,hG,h₂⟩ := hf.toScore he ht
  rw [show deriv (fun x => τ*f (x^2+ε^2)) = F by funext x; exact (hF x).deriv,
    (hG g).deriv]
  exact (le_div_iff₀ (by positivity)).mpr (h₂ g)

/-- The symmetric second difference is controlled pointwise before averaging. -/
theorem phi_central (hL : 0 < L) (hp : 0 < p) (he : 0 < ε) (ht : 0 ≤ τ) (g u : ℝ) :
    phiSummand L p ε τ (g+u) + phiSummand L p ε τ (g-u) -
      2*phiSummand L p ε τ g ≤ 8*(phiConstant*τ)*min 1 (u^2/(g^2+ε^2)) :=
  (phi6_bound.choose_spec.2 hL hp he ht).symmetric_7 he
    (mul_nonneg phiConstant_pos.le ht) g u

open MeasureTheory ProbabilityTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Ω → ℝ}

/-- Equation (7) for any symmetric change. No moment condition is needed
because both integrands are bounded. -/
theorem eq7 (hL : 0 < L) (hp : 0 < p) (he : 0 < ε) (ht : 0 ≤ τ) (g : ℝ)
    (hs : IdentDistrib V (fun w => -V w) μ μ) :
    (∫ w, phiSummand L p ε τ (g + V w) ∂μ) - phiSummand L p ε τ g ≤
      (4*phiConstant)*τ * ∫ w, min 1 ((V w)^2/(g^2+ε^2)) ∂μ := by
  let f (u : ℝ) := phiSummand L p ε τ (g+u)
  let m (u : ℝ) := min 1 (u^2/(g^2+ε^2))
  let a (w : Ω) := f (V w)
  let b (w : Ω) := f (-V w)
  let r (w : Ω) := m (V w)
  have hf : Continuous f := (phiSummand_smooth (τ:=τ) hL hp he).continuous.comp
    (by fun_prop : Continuous (fun u : ℝ => g+u))
  have hm : Continuous m := by unfold m; fun_prop
  have hf' (u : ℝ) : ‖f u‖ ≤ τ := by
    obtain ⟨hn,hb⟩ := phiSummand_bounds (ε:=ε) hL hp ht (g+u)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact hb
  have hm' (u : ℝ) : ‖m u‖ ≤ 1 := by
    have hn : 0 ≤ m u := le_min zero_le_one (by positivity)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact min_le_left _ _
  have hid : IdentDistrib a b μ μ := hs.comp hf.measurable
  have ha : Integrable a μ := Integrable.of_bound hid.aestronglyMeasurable_fst τ
    (Eventually.of_forall fun _ => hf' _)
  have hb : Integrable b μ := Integrable.of_bound hid.symm.aestronglyMeasurable_fst τ
    (Eventually.of_forall fun _ => hf' _)
  have hr : Integrable r μ := Integrable.of_bound
    (hm.comp_aestronglyMeasurable hs.aestronglyMeasurable_fst) 1
      (Eventually.of_forall fun _ => hm' _)
  have hc := integrable_const (μ:=μ) (2*phiSummand L p ε τ g)
  have h := integral_mono ((ha.add hb).sub hc) (hr.const_mul (8*(phiConstant*τ)))
    (fun w => show f (V w) + f (-V w) - 2*phiSummand L p ε τ g ≤
      8*(phiConstant*τ)*m (V w) from phi_central hL hp he ht g (V w))
  simp only [Pi.sub_apply,Pi.add_apply] at h
  have hab : Integrable (fun w => a w + b w) μ := ha.add hb
  rw [integral_sub hab hc, integral_add ha hb, ← hid.integral_eq,
    integral_const,probReal_univ,one_smul,integral_const_mul] at h
  change (∫ w, a w ∂μ) - phiSummand L p ε τ g ≤ (4*phiConstant)*τ*(∫ w, r w ∂μ)
  linarith only [h]

end Slicing.Paper
end
end

@[expose] public section

/-! # Angular correction for the final penalty (8)
In the upper half-plane, the phase arctan(x/(ε+y)) is harmonic.
The cut extends the function smoothly to the rest of the plane so that
directional derivatives are globally defined. -/
noncomputable section
namespace Slicing.RealMove
open Slicing.Strip Slicing.StopLog Real Filter Topology
variable {ε b : ℝ}

def extendHeight (ε b : ℝ) :=
  scoreCut (2*b/ε)*b + (1-scoreCut (2*b/ε))*ε

private theorem height_eq (he : 0 < ε) (hb : ε/2 ≤ b) : extendHeight ε b = b := by
  rw [extendHeight,scoreCut_one ((one_le_div he).mpr (by linarith))]
  ring

private theorem height_pos (he : 0 < ε) (b : ℝ) : 0 < extendHeight ε b := by
  rcases le_or_gt b (ε/4) with h|h
  · rw [extendHeight,scoreCut_zero ((div_le_iff₀ he).mpr (by linarith))]
    linarith
  have hc : 0 ≤ scoreCut (2*b/ε) := sq_nonneg _
  have hc' := (scoreCut_mono (le_max_left (2*b/ε) 1)).trans_eq
    (scoreCut_one (le_max_right _ _))
  unfold extendHeight
  rcases hc.eq_or_lt with hc|hc
  · rw [← hc]; linarith
  exact add_pos_of_pos_of_nonneg (mul_pos hc (by linarith))
    (mul_nonneg (sub_nonneg.mpr hc') he.le)

def phaseAngle (ε x b : ℝ) := arctan (x / extendHeight ε b)

theorem angle_cont (he : 0 < ε) : Continuous (fun p : ℝ × ℝ => phaseAngle ε p.1 p.2) := by
  apply Real.continuous_arctan.comp
  refine Continuous.div continuous_fst ?_ (fun p => (height_pos he _).ne')
  have hc := (scoreCut_smooth (n := 1)).continuous
  unfold extendHeight
  fun_prop

private theorem angle_diff (he : 0 < ε) (x b u v : ℝ) :
    Differentiable ℝ (fun t => phaseAngle ε (x+t*u) (b+t*v)) := by
  apply Differentiable.arctan
  refine Differentiable.div (by fun_prop) ?_ (fun t => (height_pos he _).ne')
  have hc := (scoreCut_smooth (n := 1)).differentiable (by simp)
  unfold extendHeight
  fun_prop

private theorem lin_d (x u t : ℝ) : HasDerivAt (fun r => x+r*u) u t := by
  simpa using ((hasDerivAt_id' t).mul_const u).const_add x

private theorem angle_d (he : 0 < ε) (x b u v t : ℝ) (h : ε/2 < b+t*v) :
    HasDerivAt (fun r => phaseAngle ε (x+r*u) (b+r*v))
      ((u*b-x*v)/((x+t*u)^2+(b+t*v)^2)) t := by
  have hb : 0 < b+t*v := by linarith
  have hd := ((lin_d x u t).fun_div (lin_d b v t) hb.ne').arctan
  apply HasDerivAt.congr_deriv (hd.congr_of_eventuallyEq ?_)
  · field_simp
    ring
  have hv : Continuous (fun t : ℝ => b+t*v) := by fun_prop
  filter_upwards [hv.continuousAt (lt_mem_nhds h)] with r hr
  rw [phaseAngle,height_eq he (le_of_lt hr)]

private theorem angle_second (he : 0 < ε) (x b u v c : ℝ) (h : ε ≤ b) :
    Second (fun t => (phaseAngle ε (x+t*u) (b+t*v)-c)^2)
      (2*((u*b-x*v)/ (x^2+b^2))^2 -
       4*(phaseAngle ε x b-c)*(u*b-x*v)*(x*u+b*v)/(x^2+b^2)^2) := by
  let f (t : ℝ) := phaseAngle ε (x+t*u) (b+t*v)
  have hh : ε/2 < b+0*v := by linarith
  have hd : HasDerivAt f ((u*b-x*v)/((x+0*u)^2+(b+0*v)^2)) 0 := angle_d he _ _ _ _ _ hh
  have hD := ((lin_d x u 0).fun_pow 2).fun_add ((lin_d b v 0).fun_pow 2)
  have hpos := he.trans_le h
  have hhD := (hasDerivAt_const (0:ℝ) (u*b-x*v)).fun_div hD (by simp only [zero_mul,add_zero]; positivity)
  have heq : deriv f =ᶠ[𝓝 0] fun t => (u*b-x*v)/((x+t*u)^2+(b+t*v)^2) := by
    have hv : Continuous (fun t : ℝ => b+t*v) := by fun_prop
    filter_upwards [hv.continuousAt (lt_mem_nhds hh)] with r hr
    exact (angle_d he x b u v r hr).deriv
  have hd' := hhD.congr_of_eventuallyEq heq
  refine ⟨fun t => 2*(f t-c)*deriv f t,fun t => ?_,?_⟩
  · simpa [f] using (((angle_diff he x b u v t).hasDerivAt.sub_const c).fun_pow 2)
  apply (((hd.sub_const c).const_mul 2).fun_mul hd').congr_deriv
  simp [f,hd.deriv]
  field_simp
  ring

theorem angle_trace (he : 0 < ε) (g z c : ℝ) (x : Space 1) (y : ℝ) (hy : 0 ≤ y) :
    Trace line x y (fun p t => (phaseAngle ε (g+p 0*z) (ε+t*|z|)-c)^2)
      (2*z^2/((g+x 0*z)^2+(ε+y*|z|)^2)) := by
  have hb : ε ≤ ε+y*|z| := le_add_of_nonneg_right (by positivity)
  have hv := angle_second he (g+x 0*z) (ε+y*|z|) 0 |z| c hb
  have hw := angle_second he (g+x 0*z) (ε+y*|z|) z 0 c hb
  simp only [mul_zero,add_zero,zero_mul,zero_sub] at hv hw
  unfold Trace
  simp only [dir,line,mul_one,add_mul,← add_assoc]
  refine ⟨_,_,hv,fun _ => hw,?_⟩
  rw [Fin.sum_univ_one]
  have hp := he.trans_le hb
  generalize (g+x 0*z) = a
  generalize ε+y*|z| = b at hp ⊢
  field_simp
  ring_nf
  simp only [sq_abs]; ring

def angularConstant : ℝ := 64*(1+π^2)

theorem angular_pos : 0 < angularConstant := by unfold angularConstant; positivity

theorem angle_bound (he : 0 < ε) (g u v a : ℝ) (hv : 0 ≤ v)
    (hu : u^2 ≤ a^2) (hv' : v^2 ≤ a^2) :
    (phaseAngle ε (g+u) (ε+v) - phaseAngle ε g ε)^2 ≤
      angularConstant * log (1+a^2/(g^2+ε^2)) := by
  let G := g^2+ε^2
  have hp : 0 < G := by unfold G; positivity
  have hmin := min_le_log_twice (show 0 ≤ a^2/G by positivity)
  apply le_trans _ (show 32*(1+π^2)*min 1 (a^2/G) ≤ angularConstant * log (1+a^2/G) by
    unfold angularConstant
    linarith only [mul_le_mul_of_nonneg_left hmin (show 0 ≤ 1+π^2 by positivity)])
  rcases le_total G (8*a^2) with ha|ha
  · have hm : 1/8 ≤ min 1 (a^2/G) := le_min (by norm_num)
      ((le_div_iff₀ hp).mpr (by linarith))
    have han (x b) : |phaseAngle ε x b| ≤ π/2 :=
      abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩
    have hd := (abs_sub _ _).trans (add_le_add (han (g+u) (ε+v)) (han g ε))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hsq
    linarith only [hsq,mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 1+π^2 by positivity),sq_nonneg π]
  let f (t : ℝ) := phaseAngle ε (g+t*u) (ε+t*v)
  have hf := (angle_diff he g ε u v).continuous
  obtain ⟨t,⟨ht,ht'⟩,hd⟩ := exists_hasDerivAt_eq_slope f
    (fun t => (u*ε-g*v)/((g+t*u)^2+(ε+t*v)^2)) zero_lt_one hf.continuousOn
    (fun t ht => angle_d he _ _ _ _ _ (by linarith only [he,mul_nonneg ht.1.le hv]))
  simp only [f,one_mul,zero_mul,add_zero,sub_zero,div_one] at hd
  rw [← hd,min_eq_right ((div_le_one hp).mpr (by linarith only [ha,sq_nonneg a]))]
  let D := (g+t*u)^2+(ε+t*v)^2
  have ht'': (t*u)^2 ≤ a^2 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg u) (pow_le_one₀ ht.le ht'.le)).trans hu
  have hD : G ≤ 4*D := by
    unfold D
    unfold G at *
    nlinarith only [ha,ht'',sq_nonneg (g+2*(t*u)),sq_nonneg ε,
      mul_nonneg he.le (mul_nonneg ht.le hv),sq_nonneg (t*v)]
  have hp' : 0 < D := by linarith
  have hn : (u*ε-g*v)^2 ≤ G*(2*a^2) := by
    unfold G
    nlinarith only [sq_nonneg (u*g+v*ε),mul_le_mul_of_nonneg_left
      (add_le_add hu hv') (show 0 ≤ g^2+ε^2 by positivity)]
  change ((u*ε-g*v)/D)^2 ≤ _
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
  have hsq := pow_le_pow_left₀ hp.le hD 2
  linarith only [mul_le_mul_of_nonneg_right hn hp.le,
    mul_le_mul_of_nonneg_right hsq (sq_nonneg a),show 0 ≤ π^2*a^2*D^2 by positivity]

end Slicing.RealMove
end
end

@[expose] public section

/-! # A superharmonic majorant of the squared logarithmic penalty
For d = Q − log(X²+Y²+ε²)/2 with Q ≥ log ε the Laplacian of d² is at most
4/(X²+Y²+ε²). Four times the squared angle increment supplies that much
positive Laplacian. This allows a deterministic comparison in (29). -/
noncomputable section
namespace Slicing.RealMove
open Slicing.StopLog Slicing.Strip Real
variable {ε Q : ℝ}

private theorem sqLog_second (x v a Q : ℝ) (ha : 0 < a) :
    Second (fun t => (Q-log ((x+t*v)^2+a)/2)^2)
      (2*((x*v)/(x^2+a))^2 -
        2*(Q-log (x^2+a)/2)*(a-x^2)*v^2/(x^2+a)^2) := by
  have h (t : ℝ) : HasDerivAt (fun u => x+u*v) v t := by
    simpa using ((hasDerivAt_id' t).mul_const v).const_add x
  have q (t : ℝ) : HasDerivAt (fun u => (x+u*v)^2+a) (2*(x+t*v)*v) t := by
    simpa using ((h t).fun_pow 2).add_const a
  have d (t : ℝ) : HasDerivAt (fun u => Q-log ((x+u*v)^2+a)/2)
      (-((x+t*v)*v)/((x+t*v)^2+a)) t := by
    apply ((((q t).log (by positivity)).div_const 2).const_sub Q).congr_deriv
    ring
  refine ⟨fun t => 2*(Q-log ((x+t*v)^2+a)/2)*(-((x+t*v)*v)/((x+t*v)^2+a)),
    fun t => by simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using (d t).fun_pow 2,?_⟩
  apply (((d 0).const_mul 2).fun_mul
    (((h 0).mul_const v).neg.fun_div (q 0) (by positivity))).congr_deriv
  simp only [Pi.neg_apply,zero_mul,add_zero]
  field_simp
  ring

private theorem sqLog_upper (he : 0 < ε) (hQ : log ε ≤ Q) (x a z : ℝ) :
    let D := x^2+a^2+ε^2
    (2*(x*z/D)^2 - 2*(Q-log D/2)*(a^2+ε^2-x^2)*z^2/D^2) +
    (2*(a*z/D)^2 - 2*(Q-log D/2)*(x^2+ε^2-a^2)*z^2/D^2) ≤ 4*z^2/D := by
  intro D
  have hp : 0 < D := by unfold D; positivity
  have hlog := log_le_sub_one_of_pos (show 0 < D/ε^2 by positivity)
  rw [log_div hp.ne' (by positivity),log_pow] at hlog
  push_cast at hlog
  have hl := (le_div_iff₀ (sq_pos_of_pos he)).mp
    (show log D - 2*Q + 1 ≤ D/ε^2 by linarith only [hlog,hQ])
  field_simp
  have hh := mul_le_mul_of_nonneg_right hl (sq_nonneg z)
  unfold D at *
  linarith only [hh,show 0 ≤ ε^2*z^2 by positivity]

theorem sqLog_trace (he : 0 < ε) (hQ : log ε ≤ Q) (g z : ℝ) (x : Space 1) (y : ℝ) :
    ∃ L, Trace line x y (fun p t =>
      (Q-log ((g+p 0*z)^2 + (t*|z|)^2 + ε^2)/2)^2) L ∧
      L ≤ 4*z^2/((g+x 0*z)^2+(y*|z|)^2+ε^2) := by
  let X := g+x 0*z
  let Y := y*|z|
  have hv := sqLog_second Y |z| (X^2+ε^2) Q (by positivity)
  have hw := sqLog_second X z (Y^2+ε^2) Q (by positivity)
  have ev : (fun t => (Q-log ((g+x 0*z)^2+((y+t)*|z|)^2+ε^2)/2)^2) =
      fun t => (Q-log ((Y+t*|z|)^2+(X^2+ε^2))/2)^2 := by
    funext t
    simp only [X,Y,add_mul,← add_assoc]
    rw [add_comm ((y*|z|+t*|z|)^2)]
  have ew (l) : (fun t => (Q-log ((g+dir line x l t 0*z)^2+(y*|z|)^2+ε^2)/2)^2) =
      fun t => (Q-log ((X+t*z)^2+(Y^2+ε^2))/2)^2 := by
    funext t
    simp only [dir,line,X,Y,mul_one,add_mul,← add_assoc]
  rw [← ev] at hv
  refine ⟨_,⟨_,_,hv,fun l => (ew l).symm ▸ hw,rfl⟩,?_⟩
  rw [Fin.sum_univ_one]
  have h := sqLog_upper he hQ X Y z
  dsimp only at h
  rw [add_comm] at h
  change _ ≤ 4*z^2/(X^2+Y^2+ε^2)
  simp only [← add_assoc,add_comm (Y^2) (X^2),div_pow,mul_pow,sq_abs] at h ⊢
  exact h

def angleSupport (ε Q g z s y : ℝ) :=
  4*(phaseAngle ε (g+s*z) (ε+y*|z|) - phaseAngle ε g ε)^2 -
    (Q - log ((g+s*z)^2+(y*|z|)^2+ε^2)/2)^2

theorem angleSupport_trace (he : 0 < ε) (hQ : log ε ≤ Q) (g z : ℝ)
    (x : Space 1) (y : ℝ) (hy : 0 ≤ y) :
    ∃ L, Trace line x y (fun p t => angleSupport ε Q g z (p 0) t) L ∧ 0 ≤ L := by
  obtain ⟨L,hL,hl⟩ := sqLog_trace he hQ g z x y
  have ha := angle_trace he g z (phaseAngle ε g ε) x y hy
  refine ⟨_,(ha.mul 4).sub hL,sub_nonneg.mpr (hl.trans ?_)⟩
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h : (g+x 0*z)^2 + (ε+y*|z|)^2 ≤
      2*((g+x 0*z)^2+(y*|z|)^2+ε^2) := by
    linarith only [sq_nonneg (ε-y*|z|),sq_nonneg (g+x 0*z)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg z)]

end Slicing.RealMove
end
end

@[expose] public section

/-! # Capped penalty (8) at one row and its subharmonic correction -/
noncomputable section
namespace Slicing.RealMove
open Slicing.StopLog Slicing.Strip Real
variable {ε T : ℝ}

def logRadius (ε g : ℝ) := log (g^2+ε^2)/2
def psi8 (T ε W g : ℝ) := min ((max (log W - logRadius ε g) 0)^2) (4*T^2)

theorem psi8_eq (he : 0 < ε) {W : ℝ} (hW : 0 < W) (g : ℝ) :
    psi8 T ε W g = min ((max (log (W / √(g^2+ε^2))) 0)^2) (4*T^2) := by
  rw [psi8,logRadius,log_div hW.ne' (by positivity),log_sqrt (by positivity)]

theorem psi8_nonneg (T ε W g : ℝ) : 0 ≤ psi8 T ε W g :=
  le_min (sq_nonneg _) (by positivity)

theorem psi8_cont (he : 0 < ε) (T W : ℝ) : Continuous (psi8 T ε W) := by
  have h : Continuous (logRadius ε) := by
    unfold logRadius
    exact (Continuous.log (by fun_prop) (fun g => by positivity)).div_const _
  unfold psi8
  fun_prop

def supportQ (ε W g z : ℝ) := max (log W) (log (g^2+z^2+ε^2)/2)

private theorem supportQ_lb (he : 0 < ε) (W g z : ℝ) : log ε ≤ supportQ ε W g z := by
  have h := log_le_log (sq_pos_of_pos he)
    (show ε^2 ≤ g^2+z^2+ε^2 from le_add_of_nonneg_left (by positivity))
  rw [log_pow] at h
  push_cast at h
  exact le_max_of_le_right (by linarith only [h])

/-- At an initially capped row use the constant majorant.
Otherwise the square centered at supportQ touches the uncapped penalty
at the evaluation point (0,1). -/
def piCorr (T ε W g z s y : ℝ) :=
  if psi8 T ε W g = 4*T^2 then 0
  else psi8 T ε W g + angleSupport ε (supportQ ε W g z) g z s y

theorem piCorr_cont (he : 0 < ε) (T W g z : ℝ) :
    Continuous (fun p : Space 1 × ℝ => piCorr T ε W g z (p.1 0) p.2) := by
  unfold piCorr
  split
  · exact continuous_const
  unfold angleSupport
  have ha := (angle_cont he).comp (show Continuous (fun p : Space 1 × ℝ =>
      (g+p.1 0*z,ε+p.2*|z|)) by fun_prop)
  refine continuous_const.add (Continuous.sub (continuous_const.mul
    ((ha.sub continuous_const).pow 2)) ((continuous_const.sub
    ((Continuous.log (by fun_prop) (fun _ => by positivity)).div_const _)).pow 2))

theorem piCorr_trace (he : 0 < ε) (T W g z : ℝ) (x : Space 1) (y : ℝ) (hy : 0 ≤ y) :
    ∃ L, Trace line x y (fun p t => piCorr T ε W g z (p 0) t) L ∧ 0 ≤ L := by
  unfold piCorr
  split
  · exact ⟨_,Trace.const _,le_rfl⟩
  obtain ⟨L,hL,hl⟩ := angleSupport_trace he (supportQ_lb he W g z) g z x y hy
  exact ⟨_,(Trace.const _).add hL,by simpa using hl⟩

theorem piCorr_center (he : 0 < ε) (T W g z : ℝ) : 0 ≤ piCorr T ε W g z 0 1 := by
  unfold piCorr
  split
  · exact le_rfl
  next h =>
    have heq : psi8 T ε W g = (max (log W-logRadius ε g) 0)^2 :=
      (min_eq_left (le_of_not_ge (fun hh => h (min_eq_right hh))))
    have hl : logRadius ε g ≤ log (g^2+z^2+ε^2)/2 :=
      div_le_div_of_nonneg_right (log_le_log (by positivity)
        (by linarith only [sq_nonneg z])) (by norm_num)
    have hu : supportQ ε W g z-log (g^2+z^2+ε^2)/2 ≤ max (log W-logRadius ε g) 0 := by
      apply sub_le_iff_le_add.mpr
      exact max_le (by linarith only [hl,le_max_left (log W-logRadius ε g) 0])
        (le_add_of_nonneg_left (le_max_right _ _))
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr (le_max_right _ _)) hu 2
    rw [heq,angleSupport,zero_mul,add_zero,one_mul,sq_abs]
    linarith only [hs,sq_nonneg (phaseAngle ε g (ε+|z|)-phaseAngle ε g ε)]

theorem piCorr_bottom (he : 0 < ε) (T W g z s : ℝ) :
    piCorr T ε W g z s 0 ≤ psi8 T ε W g - psi8 T ε W (g+s*z) +
      4*angularConstant*log (1+(s*z)^2/(g^2+ε^2)) := by
  have hl := log_nonneg (show 1 ≤ 1+(s*z)^2/(g^2+ε^2) by
    exact le_add_of_nonneg_right (by positivity))
  have ha := angular_pos
  unfold piCorr
  split
  next h =>
    rw [h]
    exact add_nonneg (sub_nonneg.mpr (min_le_right _ _)) (by positivity)
  have hq : psi8 T ε W (g+s*z) ≤ (supportQ ε W g z-logRadius ε (g+s*z))^2 := by
    apply (min_le_left _ _).trans
    rw [← sq_abs (supportQ ε W g z-logRadius ε (g+s*z))]
    apply pow_le_pow_left₀ (le_max_right _ _)
    exact max_le ((sub_le_sub (show log W ≤ supportQ ε W g z from le_max_left _ _) le_rfl).trans (le_abs_self _)) (abs_nonneg _)
  have hh := angle_bound he g (s*z) 0 (s*z) le_rfl le_rfl (by rw [zero_pow (by decide : 2 ≠ 0)]; positivity)
  simp only [add_zero] at hh
  unfold logRadius at hq
  rw [angleSupport,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,add_zero]
  linarith only [hh,hq]

theorem piCorr_upper (he : 0 < ε) (T W g z s y a : ℝ) (hy : 0 ≤ y)
    (hs : (s*z)^2 ≤ a^2) (hy' : (y*z)^2 ≤ a^2) :
    piCorr T ε W g z s y ≤ psi8 T ε W g +
      4*angularConstant*log (1+a^2/(g^2+ε^2)) := by
  have hh := angle_bound he g (s*z) (y*|z|) a (by positivity) hs
    (by simpa only [mul_pow,sq_abs] using hy')
  unfold piCorr
  split
  · exact add_nonneg (psi8_nonneg _ _ _ _) (by
      have hp := angular_pos
      exact mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_right (by positivity))))
  apply add_le_add le_rfl
  exact (sub_le_self _ (sq_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

end Slicing.RealMove
end
end

@[expose] public section

/-! # The corrected strip comparison for (8) -/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.StopLog Slicing.Strip Real
variable {n k : ℕ} {x : LogTest n k} {D v : Fin n → ℝ}
  {m s y T η : ℝ} {W b : Fin k → ℝ}

/-- b includes the multiplier cₚ in (8). Rows outside the list have b = 0. -/
def piLoss (x : LogTest n k) (T : ℝ) (W b : Fin k → ℝ) (D : Fin n → ℝ) :=
  ∑ j, b j * psi8 T x.eps (W j) (eval x D j)

def finalPenalty (x : LogTest n k) (B c t : ℝ) (φ : Fin k → ℝ → ℝ) (T : ℝ)
    (W b : Fin k → ℝ) (D : Fin n → ℝ) :=
  withScores x B c t φ D + piLoss x T W b D

theorem piLoss_nonneg (hb : ∀ j, 0 ≤ b j) : 0 ≤ piLoss x T W b D :=
  sum_nonneg fun j _ => mul_nonneg (hb j) (psi8_nonneg _ _ _ _)

def piPlane (x : LogTest n k) (D : Fin n → ℝ) (T : ℝ) (W b : Fin k → ℝ)
    (v : Fin n → ℝ) (s y : ℝ) :=
  plane x D v s y +
    ∑ j, b j * piCorr T x.eps (W j) (eval x D j) (response x v j) s y

theorem piPlane_cont (x : LogTest n k) (D : Fin n → ℝ) (T : ℝ) (W b : Fin k → ℝ)
    (v : Fin n → ℝ) :
    Continuous (fun p : Space 1 × ℝ => piPlane x D T W b v (p.1 0) p.2) := by
  exact (plane_cont x D v).add (continuous_finsetSum _ fun j _ =>
    continuous_const.mul (piCorr_cont x.eps_pos T (W j) (eval x D j) (response x v j)))

theorem piPlane_trace (hb : ∀ j, 0 ≤ b j) (p : Space 1) (hy : 0 ≤ y) :
    ∃ L, Trace line p y (fun z t => piPlane x D T W b v (z 0) t) L ∧ 0 ≤ L := by
  obtain ⟨L,hL,hl⟩ := plane_trace x D v p y
  choose a ha ha' using fun j => piCorr_trace x.eps_pos T (W j) (eval x D j)
    (response x v j) p y hy
  have hs := Trace.sum (f := fun j z t => b j * piCorr T x.eps (W j) (eval x D j)
    (response x v j) (z 0) t) (c := fun j => b j * a j) (fun j => (ha j).mul (b j))
  exact ⟨_,hL.add hs,add_nonneg hl (sum_nonneg fun j _ => mul_nonneg (hb j) (ha' j))⟩

theorem piPlane_center (hb : ∀ j, 0 ≤ b j) :
    plane x D v 0 1 ≤ piPlane x D T W b v 0 1 :=
  le_add_of_nonneg_right (sum_nonneg fun j _ =>
    mul_nonneg (hb j) (piCorr_center x.eps_pos _ _ _ _))

private theorem scaled_log {a g b ε : ℝ} (he : 0 < ε) (hc : b*(4*angularConstant) ≤ η) :
    b*(4*angularConstant*log (1+a^2/(g^2+ε^2))) ≤ η * log (1+a^2/(g^2+ε^2)) := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (log_nonneg (le_add_of_nonneg_right (by positivity)))

theorem piPlane_bottom (hb : ∀ j, 0 ≤ b j) (hc : ∀ j, b j*(4*angularConstant) ≤ η) :
    piPlane x D T W b v s 0 ≤ plane x D v s 0 + piLoss x T W b D -
      piLoss x T W b (D+s • v) + η*Hline x D v s := by
  have hj (j) : b j * piCorr T x.eps (W j) (eval x D j) (response x v j) s 0 ≤
      b j * psi8 T x.eps (W j) (eval x D j) -
        b j * psi8 T x.eps (W j) (eval x (D+s • v) j) +
        η*log (1+(s*response x v j)^2/regular x D j) := by
    rw [shift_eval]
    apply (mul_le_mul_of_nonneg_left (piCorr_bottom x.eps_pos _ _ _ _ _) (hb j)).trans
    rw [mul_add,mul_sub]
    exact add_le_add le_rfl (scaled_log x.eps_pos (hc j))
  have hsum := sum_le_sum (s := univ) (fun j _ => hj j)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum] at hsum
  unfold piPlane piLoss Hline
  linarith only [hsum]

theorem resp_smul (x : LogTest n k) (v : Fin n → ℝ) (r : ℝ) (j : Fin k) :
    response x (r • v) j = r*response x v j := by
  simp only [response,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm (x.normal _ _) r]

theorem piPlane_upper (hb : ∀ j, 0 ≤ b j) (hc : ∀ j, b j*(4*angularConstant) ≤ η)
    {r : ℝ} (hy : 0 ≤ y) (hs : |s*r| ≤ m) (hy' : |y*r| ≤ m) :
    piPlane x D T W b (r • v) s y ≤
      plane x D (r • v) s y + piLoss x T W b D + η*Hline x D v m := by
  have hs' (t z : ℝ) (ht : |t*r| ≤ m) : (t*(r*z))^2 ≤ (m*z)^2 := by
    rw [← mul_assoc,mul_pow,mul_pow m]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hj (j) : b j * piCorr T x.eps (W j) (eval x D j) (response x (r • v) j) s y ≤
      b j * psi8 T x.eps (W j) (eval x D j) +
        η*log (1+(m*response x v j)^2/regular x D j) := by
    rw [resp_smul]
    apply (mul_le_mul_of_nonneg_left (piCorr_upper x.eps_pos _ _ _ _ _ _ _ hy
      (hs' _ _ hs) (hs' _ _ hy')) (hb j)).trans
    rw [mul_add]
    exact add_le_add le_rfl (scaled_log x.eps_pos (hc j))
  have hsum := sum_le_sum (s := univ) (fun j _ => hj j)
  rw [sum_add_distrib,← mul_sum] at hsum
  unfold piPlane piLoss Hline
  linarith only [hsum]

end Slicing.RealMove
end
end

@[expose] public section

/-! # Section 1, page 3. The penalty for a large score decrease (8)

For the scalar estimates L and T denote the two logarithms at the current
dimension. The coefficient, threshold and set of active rows are frozen
while the score varies. -/
noncomputable section
namespace Slicing.Paper
open Finset Real

/-- The dyadic h with h ≤ 1 + log₂(1/f) < 2h. -/
def piH (f : ℝ) := (2:ℝ)^⌊logb 2 (1 + logb 2 (1/f))⌋₊

def piR (L T f : ℝ) :=
  if T^50/L ≤ f then √(T*piH f) else (L*T*f)^(1/204:ℝ)

def piB (L T a f : ℝ) :=
  if T^50/L ≤ f then a/(f*piR L T f) else 1/T

def piW (L T c₁ t f : ℝ) :=
  if T^50/L ≤ f then c₁*t*√(f*piR L T f/T)/100 else c₁*t*√f/T^120

def psi (T q : ℝ) := min ((max q 0)^2) (4*T^2)

def piRow (L T a c₁ cp ε t f g : ℝ) :=
  cp * piB L T a f * psi T (log (piW L T c₁ t f / √(g^2+ε^2)))

variable {L T a c₁ cp ε t f : ℝ}

theorem piH_ge (f : ℝ) : 1 ≤ piH f := one_le_pow₀ (by norm_num)

theorem piH_spec (hf : 0 < f) (hf' : f < 1) :
    piH f ≤ 1 + logb 2 (1/f) ∧ 1 + logb 2 (1/f) < 2*piH f := by
  let u := 1 + logb 2 (1/f)
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hu : 1 ≤ u := le_add_of_nonneg_right
    (div_nonneg (log_nonneg ((one_le_div hf).mpr hf'.le)) h₂.le)
  have hu' := zero_lt_one.trans_le hu
  have hl : 0 ≤ logb 2 u := div_nonneg (log_nonneg hu) h₂.le
  let m := ⌊logb 2 u⌋₊
  change (2:ℝ)^m ≤ u ∧ u < 2*2^m
  rw [← pow_succ',← log_le_log_iff (by positivity) hu',← log_lt_log_iff hu' (by positivity),
    log_pow,log_pow,Nat.cast_succ]
  exact ⟨(le_div_iff₀ h₂).mp (Nat.floor_le hl),
    (div_lt_iff₀ h₂).mp (Nat.lt_floor_add_one (logb 2 u))⟩

private theorem piH_mul (hf : 0 < f) (hf' : f < 1) : f*piH f ≤ 2 := by
  have h₂ : 1/2 ≤ log 2 := by linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have h₂' : 0 < log 2 := by linarith only [h₂]
  have hm : logb 2 (1/f) ≤ 2*(1/f-1) := by
    rw [logb,div_le_iff₀ h₂']
    linarith only [log_le_sub_one_of_pos (one_div_pos.mpr hf),
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ((one_le_div hf).mpr hf'.le))]
  have hh : piH f ≤ 2/f := by rw [show 2/f = 2*(1/f) by ring]; linarith only [(piH_spec hf hf').1,hm]
  exact (le_div_iff₀' hf).mp hh

theorem piB_bounds (hL : 0 < L) (hT : 1 ≤ T) (ha : 0 ≤ a) (ha' : a ≤ T/L)
    (hf : 0 < f) : 0 ≤ piB L T a f ∧ piB L T a f ≤ 1/T := by
  have ht := zero_lt_one.trans_le hT
  by_cases hu : T^50/L ≤ f
  · have hr : 1 ≤ piR L T f := by
      rw [piR,ite_eq_left hu]
      simpa using Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hT (piH_ge f))
    rw [piB,ite_eq_left hu]
    refine ⟨div_nonneg ha (mul_nonneg hf.le (zero_le_one.trans hr)),?_⟩
    rw [div_le_div_iff₀ (mul_pos hf (zero_lt_one.trans_le hr)) ht,one_mul]
    exact (mul_le_mul_of_nonneg_right ha' ht.le).trans
      ((show T/L*T ≤ T^50/L by
        rw [div_mul_eq_mul_div,← sq]
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hT (by decide)) hL.le).trans
        (hu.trans (le_mul_of_one_le_right hf.le hr)))
  · rw [piB,ite_eq_right hu]
    exact ⟨by positivity,le_rfl⟩

theorem piW_bounds (hT : 1 ≤ T) (hc : 0 < c₁) (ht : 0 < t)
    (hf : 0 < f) (hf' : f < 1) :
    0 < piW L T c₁ t f ∧ piW L T c₁ t f ≤ c₁*t := by
  have htp := zero_lt_one.trans_le hT
  by_cases hu : T^50/L ≤ f
  · rw [piW,ite_eq_left hu,piR,ite_eq_left hu]
    have hh := zero_lt_one.trans_le (piH_ge f)
    have hz : f*√(T*piH f)/T ≤ 2 := by
      rw [div_le_iff₀ htp]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (by positivity)]
      have hb := mul_le_mul_of_nonneg_left (piH_mul hf hf') (mul_pos hf htp).le
      linarith only [hb,htp,mul_le_mul_of_nonneg_right hf'.le htp.le,le_self_pow₀ hT (by decide : 2 ≠ 0)]
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<100)]
    exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨by norm_num,hz.trans (by norm_num)⟩)
      (by positivity)
  · rw [piW,ite_eq_right hu]
    refine ⟨by positivity,?_⟩
    exact (div_le_self (by positivity) (one_le_pow₀ hT)).trans
      (mul_le_of_le_one_right (by positivity) (sqrt_le_iff.mpr ⟨by norm_num,by simpa using hf'.le⟩))

/-- A slope of the upper tangent to q ↦ ψ(q) − q².
At the corner q = 2T we choose the tangent of the uncapped branch. -/
def psiSlope (T q : ℝ) :=
  if (max q 0)^2 ≤ 4*T^2 then -2*min q 0 else -2*q

theorem psi_upper_tangent (T q y : ℝ) :
    psi T y - y^2 ≤ psi T q - q^2 + psiSlope T q * (y-q) := by
  unfold psi psiSlope
  split
  next h =>
    rw [min_eq_left h]
    have hl := min_le_left ((max y 0)^2) (4*T^2)
    rcases le_total q 0 with hq|hq
    · rw [max_eq_right hq,min_eq_left hq]
      rcases le_total y 0 with hy|hy
      · rw [max_eq_right hy] at hl
        rw [max_eq_right hy]
        linarith only [hl,sq_nonneg (y-q)]
      · rw [max_eq_left hy] at hl
        rw [max_eq_left hy]
        linarith only [hl,sq_nonneg q,mul_nonpos_of_nonpos_of_nonneg hq hy]
    · rw [max_eq_left hq,min_eq_right hq]
      have hx : (max y 0)^2 ≤ y^2 := by
        rcases le_total y 0 with hy|hy
        · rw [max_eq_right hy,zero_pow (by decide)]
          exact sq_nonneg _
        · rw [max_eq_left hy]
      linarith only [hl,hx]
  next h =>
    rw [min_eq_right (le_of_not_ge h)]
    linarith only [min_le_right ((max y 0)^2) (4*T^2),sq_nonneg (y-q)]

theorem psi_concave (T : ℝ) : ConcaveOn ℝ Set.univ (fun q => psi T q - q^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let q := a*x+b*y
  have h := add_le_add (mul_le_mul_of_nonneg_left (psi_upper_tangent T q x) ha)
    (mul_le_mul_of_nonneg_left (psi_upper_tangent T q y) hb)
  refine h.trans_eq ?_
  change _ = psi T q - q^2
  have he : a*(x-q)+b*(y-q) = 0 := by
    rw [mul_sub,mul_sub,sub_add_sub_comm,← add_mul,hab,one_mul]
    exact sub_self _
  calc
    _ = (a+b)*(psi T q-q^2) + psiSlope T q * (a*(x-q)+b*(y-q)) := by ring
    _ = _ := by rw [he,hab,one_mul,mul_zero,add_zero]

theorem psi_symmetric (T q h : ℝ) :
    psi T (q+h) + psi T (q-h) - 2*psi T q ≤ 2*h^2 := by
  linarith only [psi_upper_tangent T q (q+h),psi_upper_tangent T q (q-h)]

theorem sqrt_psi (hT : 1 ≤ T) (q : ℝ) :
    √(psi T q) = min (max q 0) (2*T) := by
  have ht := zero_lt_one.trans_le hT
  rw [psi,show 4*T^2 = (2*T)^2 by ring,(show Monotone Real.sqrt from fun _ _ h => Real.sqrt_le_sqrt h).map_min,
    sqrt_sq (le_max_right _ _),sqrt_sq (by positivity)]

theorem sqrt_psi_lipschitz (hT : 1 ≤ T) (x y : ℝ) :
    |√(psi T x)-√(psi T y)| ≤ |x-y| := by
  rw [sqrt_psi hT,sqrt_psi hT]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  exact max_le (abs_max_sub_max_le_abs _ _ _) (by simp)

theorem piRow_eq (hT : 1 ≤ T) (hc : 0 < c₁) (he : 0 < ε) (ht : 0 < t)
    (hf : 0 < f) (hf' : f < 1) (g : ℝ) :
    piRow L T a c₁ cp ε t f g =
      cp * piB L T a f * RealMove.psi8 T ε (piW L T c₁ t f) g := by
  rw [RealMove.psi8_eq he (piW_bounds hT hc ht hf hf').1]
  rfl

/-- In log regularized absolute score the Lipschitz constant is at most
√(cp/T), with no additional factor. -/
theorem piRow_lipschitz (hL : 0 < L) (hT : 1 ≤ T) (ha : 0 ≤ a) (ha' : a ≤ T/L)
    (hc : 0 < c₁) (hp : 0 ≤ cp) (he : 0 < ε) (ht : 0 < t)
    (hf : 0 < f) (hf' : f < 1) (g y : ℝ) :
    |√(piRow L T a c₁ cp ε t f g)-√(piRow L T a c₁ cp ε t f y)| ≤
      √(cp/T) * |log (√(g^2+ε^2)) - log (√(y^2+ε^2))| := by
  obtain ⟨hb,hb'⟩ := piB_bounds hL hT ha ha' hf
  have hw : 0 < piW L T c₁ t f := (piW_bounds hT hc ht hf hf').1
  have hcp := mul_nonneg hp hb
  rw [piRow,piRow,Real.sqrt_mul hcp,Real.sqrt_mul hcp,← mul_sub,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),log_div hw.ne' (by positivity),
    log_div hw.ne' (by positivity)]
  refine mul_le_mul (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hb' hp).trans_eq
    (by rw [← mul_div_assoc,mul_one]))) ?_ (abs_nonneg _) (Real.sqrt_nonneg _)
  exact (sqrt_psi_lipschitz hT _ _).trans_eq (by rw [sub_sub_sub_cancel_left,abs_sub_comm])

theorem piRow_zero (hT : 1 ≤ T) (hc : 0 < c₁) (he : 0 < ε) (ht : 0 < t)
    (hf : 0 < f) (hf' : f < 1) {g : ℝ} (hg : c₁*t ≤ |g|) :
    piRow L T a c₁ cp ε t f g = 0 := by
  obtain ⟨hw,hw'⟩ := piW_bounds (L:=L) hT hc ht hf hf'
  have hm : |g| ≤ √(g^2+ε^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hq := log_nonpos (by positivity : 0 ≤ piW L T c₁ t f / √(g^2+ε^2))
    ((div_le_one (by positivity)).mpr (hw'.trans (hg.trans hm)))
  rw [piRow,psi,max_eq_right hq,zero_pow (by decide),min_eq_left (by positivity),mul_zero]

variable {k n m : ℕ} {ι : Type*}

/-- Only ordinary rows with ratio w/p in [1/(LT),1) enter (8). -/
def piRows (L T : ℝ) (ordinary : Finset (Fin k)) (f : Fin k → ℝ) (final : Bool) :=
  if final then ordinary.filter (fun j => 1/(L*T) ≤ f j ∧ f j < 1) else ∅

def piPenalty (L T a c₁ cp ε : ℝ) (ordinary : Finset (Fin k))
    (target f g : Fin k → ℝ) (final : Bool) :=
  ∑ j ∈ piRows L T ordinary f final, piRow L T a c₁ cp ε (target j) (f j) (g j)

theorem eq8 (ordinary : Finset (Fin k)) (target f g : Fin k → ℝ) (final : Bool) :
    piPenalty L T a c₁ cp ε ordinary target f g final =
      cp * ∑ j ∈ piRows L T ordinary f final,
        piB L T a (f j) * psi T (log (piW L T c₁ (target j) (f j) / √((g j)^2+ε^2))) := by
  simp only [piPenalty,piRow,mul_sum,mul_assoc]

theorem piPenalty_off (ordinary : Finset (Fin k)) (target f g : Fin k → ℝ) :
    piPenalty L T a c₁ cp ε ordinary target f g false = 0 := by
  simp [piPenalty,piRows]

private theorem piRows_mem {ordinary : Finset (Fin k)} {f : Fin k → ℝ}
    {final : Bool} {j : Fin k} (hL : 0 < L) (hT : 1 ≤ T)
    (hj : j ∈ piRows L T ordinary f final) : j ∈ ordinary ∧ 0 < f j ∧ f j < 1 := by
  have ht := zero_lt_one.trans_le hT
  cases final
  · simp [piRows] at hj
  · obtain ⟨hj,hlo,hhi⟩ := mem_filter.mp (show j ∈ ordinary.filter
        (fun j => 1/(L*T) ≤ f j ∧ f j < 1) from hj)
    exact ⟨hj,(by positivity : 0 < 1/(L*T)).trans_le hlo,hhi⟩

/-- The mask in the correction from Section 6 assigns zero coefficient
to every inactive row, including every row outside the final range. -/
theorem piPenalty_eq_piLoss (hL : 0 < L) (hT : 1 ≤ T) (hc : 0 < c₁)
    (ordinary : Finset (Fin k)) (target f : Fin k → ℝ) (final : Bool)
    (ht : ∀ j ∈ ordinary, 0 < target j) (x : LogTest m k) (D : Fin m → ℝ) :
    piPenalty L T a c₁ cp x.eps ordinary target f (RealMove.eval x D) final =
      RealMove.piLoss x T (fun j => piW L T c₁ (target j) (f j))
        (fun j => if j ∈ piRows L T ordinary f final then cp*piB L T a (f j) else 0) D := by
  rw [RealMove.piLoss,← sum_subset (subset_univ (piRows L T ordinary f final))
    (fun i _ hi => by simp [hi])]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨hj',hf,hf'⟩ := piRows_mem hL hT hj
  rw [ite_eq_left hj]
  exact piRow_eq hT hc x.eps_pos (ht j hj') hf hf' _

namespace Groups
variable (q : Groups n k ι)
open scoped Classical

/-- Disjointness in the induction hypothesis makes this the unique ratio
of the group containing j, and zero on exceptional rows. -/
def rowRatio (j : Fin k) :=
  ∑ i ∈ q.I, if j ∈ (q.G i).rows then q.w i / q.p else 0

theorem rowRatio_eq {x : RowData m k} {C d : ℝ} (h : q.Rows x c₁ C d)
    {i : ι} (hi : i ∈ q.I) {j : Fin k} (hj : j ∈ (q.G i).rows) :
    q.rowRatio j = q.w i / q.p := by
  rw [rowRatio,sum_eq_single_of_mem i hi,ite_eq_left hj]
  intro i' hi' hn
  exact ite_eq_right (fun h' => disjoint_left.mp (h.disjoint i' hi' i hi hn) h' hj)

/-- At the current point (1) makes every summand in (8) vanish. -/
theorem piPenalty_zero {x : RowData m k} {C d : ℝ} (h : q.Rows x c₁ C d)
    (he : 0 < ε) (final : Bool) :
    piPenalty (Slicing.L n) (Slicing.T n) a c₁ cp ε q.ordinary x.target q.rowRatio
      x.ell final = 0 := by
  apply sum_eq_zero
  intro j hj
  obtain ⟨ho,hf,hf'⟩ := piRows_mem (zero_lt_one.trans_le q.hl) q.tg hj
  obtain ⟨i,hi,hj'⟩ := mem_biUnion.mp ho
  exact piRow_zero q.tg h.constants.1 he ((h.eq1 i hi).positive j hj') hf hf'
    ((h.eq1 i hi).gap j hj')

end Groups
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 1, page 3. Maximizing (9) with the penalties (6) and (8)

Here N is the original dimension, n is the number of free coordinates.
The input determines both masks and all targets before maximizing. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix
variable {N n k : ℕ} {ι : Type*}

theorem piRow_continuous {ε : ℝ} (he : 0 < ε) (L T a c₁ cp t f : ℝ) :
    Continuous (piRow L T a c₁ cp ε t f) := by
  unfold piRow psi
  by_cases hw : piW L T c₁ t f = 0
  · simp only [hw,zero_div]
    exact continuous_const
  have hd (g : ℝ) : Real.sqrt (g^2+ε^2) ≠ 0 := by positivity
  have hh (g : ℝ) : piW L T c₁ t f / Real.sqrt (g^2+ε^2) ≠ 0 :=
    div_ne_zero hw (hd g)
  fun_prop (disch := first | exact hd _ | exact hh _)

theorem piPenalty_continuous {ε : ℝ} (he : 0 < ε) (L T a c₁ cp : ℝ)
    (ordinary : Finset (Fin k)) (target f : Fin k → ℝ) (final : Bool) :
    Continuous (fun g => piPenalty L T a c₁ cp ε ordinary target f g final) := by
  unfold piPenalty
  apply continuous_finsetSum
  intro j _
  exact (piRow_continuous he _ _ _ _ _ _ _).comp (continuous_apply j)

/-- The real parameters, scores, targets, and group history at one input.
The Φ field of the incoming log data is recomputed from (6) below. -/
structure MaxInput (N n k : ℕ) (ι : Type*) where
  d : LogData n k
  q : Groups N k ι
  x : Fin n → ℝ
  target : Fin k → ℝ
  τ : ℝ
  c₁ : ℝ
  cp : ℝ
  hL : d.L = L N
  hT : d.T = T N
  hp : d.p = q.p
  hE : d.E = q.exceptional
  ht : 0 ≤ τ
  hCh : 0 ≤ d.Ch*d.T

namespace MaxInput
variable (s : MaxInput N n k ι)

def rows : RowData n k := ⟨s.d.v,s.d.ell,s.target⟩

def late := decide (s.q.lateStart ≤ s.q.now)

def finalRange := decide (s.q.lateStart ≤ s.q.now ∧ s.d.a ≤ s.d.T/s.d.L)

theorem late_iff : s.late = true ↔ s.q.lateStart ≤ s.q.now := by simp [late]

theorem final_iff :
    s.finalRange = true ↔ s.late = true ∧ s.d.a ≤ T N/L N := by
  simp [finalRange,s.hT,s.hL,s.late_iff]

theorem frozenI_eq :
    s.d.frozenI = s.q.ordinary.filter (fun j => s.q.p * (s.d.ell j)^2 ≤ L N^5) := by
  ext j
  simp [LogData.mem_frozenI,s.hE,Groups.exceptional,s.hp,s.hL]

def Phi (y : Fin n → ℝ) := s.d.phiPenalty s.τ s.late s.q.lateSteps (y-s.x)

def Pi (y : Fin n → ℝ) :=
  piPenalty s.d.L s.d.T s.d.a s.c₁ s.cp s.d.ε s.q.ordinary s.target
    s.q.rowRatio (s.rows.g (y-s.x)) s.finalRange

def data : MoveData n k where
  d := s.d.withPhi s.τ s.late s.q.lateSteps s.ht s.hCh
  x := s.x
  B := s.q.B
  finalRange := s.finalRange
  Phi := s.Phi
  Pi := s.Pi

theorem continuous_Phi : Continuous s.Phi :=
  (s.d.phiPenalty_smooth s.τ s.late s.q.lateSteps).continuous.comp
    (continuous_id.sub continuous_const)

theorem continuous_Pi : Continuous s.Pi := by
  have h : Continuous (fun y => s.rows.g (y-s.x)) := by
    unfold RowData.g
    fun_prop
  exact (piPenalty_continuous s.d.eps_pos _ _ _ _ _ _ _ _ _).comp h

theorem T_pos : 0 < s.d.T := s.hT.symm ▸ s.q.tp

theorem continuous_penalties : Continuous s.data.penalties :=
  s.data.continuous_penalties s.T_pos.le s.continuous_Phi s.continuous_Pi

/-- Both penalties here are the specific functions of (6) and (8). -/
theorem exists_move : Nonempty (Move s.data) :=
  s.data.exists_move s.T_pos.le s.continuous_Phi s.continuous_Pi

theorem scoreAt_move (Y : Fin n → ℝ) : s.data.scoreAt (s.x+Y) = s.rows.g Y := by
  ext j
  exact s.data.scoreAt_move Y j

theorem Phi_move (Y : Fin n → ℝ) :
    s.Phi (s.x+Y) = s.d.phiPenalty s.τ s.late s.q.lateSteps Y := by
  rw [Phi,add_sub_cancel_left]

theorem Pi_move (Y : Fin n → ℝ) :
    s.Pi (s.x+Y) = piPenalty s.d.L s.d.T s.d.a s.c₁ s.cp s.d.ε s.q.ordinary
      s.target s.q.rowRatio (s.rows.g Y) s.finalRange := by
  rw [Pi,add_sub_cancel_left]

theorem Phi_early (h : s.q.now < s.q.lateStart) (y : Fin n → ℝ) :
    s.Phi y = 0 := by
  rw [Phi,late,decide_eq_false (not_le.mpr h),LogData.phiPenalty_early]

theorem Phi_wait (h : s.q.lateSteps < oldAge N) (y : Fin n → ℝ) :
    s.Phi y = 0 := by
  have hh : s.q.lateSteps < ⌈100*s.d.T⌉₊ := by rw [s.hT]; exact h
  simp only [Phi,LogData.phiPenalty,not_le.mpr hh,and_false,ite_false]

theorem Phi_active (hl : s.q.lateStart ≤ s.q.now) (hi : oldAge N ≤ s.q.lateSteps)
    (Y : Fin n → ℝ) :
    s.Phi (s.x+Y) =
      ∑ j ∈ s.d.frozenI, ϕ s.d.L s.τ (1/(s.d.p*((s.rows.g Y j)^2+s.d.ε^2))) := by
  rw [s.Phi_move,s.late_iff.mpr hl]
  exact s.d.phiPenalty_active (by rw [s.hT]; exact hi) _ _

theorem Pi_before (h : s.finalRange = false) (y : Fin n → ℝ) :
    s.Pi y = 0 := by
  rw [Pi,h,piPenalty_off]

theorem Pi_final (h : s.finalRange = true) (Y : Fin n → ℝ) :
    s.Pi (s.x+Y) = s.cp * ∑ j ∈ s.q.ordinary.filter
      (fun j => 1/(s.d.L*s.d.T) ≤ s.q.rowRatio j ∧ s.q.rowRatio j < 1),
      piB s.d.L s.d.T s.d.a (s.q.rowRatio j) *
        psi s.d.T (Real.log (piW s.d.L s.d.T s.c₁ (s.target j) (s.q.rowRatio j) /
          Real.sqrt ((s.rows.g Y j)^2+s.d.ε^2))) := by
  rw [s.Pi_move,h,eq8,piRows,ite_eq_left rfl]

theorem Phi_input : s.Phi s.x = s.data.d.Φ := by
  rw [Phi,sub_self]
  rfl

theorem betaPlus :
    s.data.d.betaPlus = s.d.beta + s.d.Cf*s.d.T*s.d.E.card +
      s.d.Ch*s.d.T*s.d.ed + s.Phi s.x := by
  rw [s.Phi_input]
  rfl

theorem Pi_input {C r : ℝ} (h : s.q.Rows s.rows s.c₁ C r) : s.Pi s.x = 0 := by
  have h0 : s.rows.g 0 = s.rows.ell := by ext j; simp [RowData.g]
  rw [Pi,sub_self,h0,s.hL,s.hT]
  exact s.q.piPenalty_zero h s.d.eps_pos s.finalRange

theorem P_zero : s.data.P 0 = 0 := by
  have ht : 0 < s.data.d.T := s.T_pos
  have h : max (0/s.data.d.r - 3/4) 0 = 0 := by norm_num
  rw [MoveData.P,norm_zero,h]
  split
  · rw [mul_zero,Real.zero_rpow (by positivity),mul_zero]
  · simp

/-- The two score penalties as functions of the trial displacement Y. -/
theorem objective_eq (Y : Fin n → ℝ) :
    s.data.objective Y = s.d.Fx Y 0 - s.d.A Y - 3/2*s.d.a*s.d.p*(∑ i, (Y i)^2) -
      s.data.P Y - s.d.phiPenalty s.τ s.late s.q.lateSteps Y -
      piPenalty s.d.L s.d.T s.d.a s.c₁ s.cp s.d.ε s.q.ordinary s.target s.q.rowRatio
        (s.rows.g Y) s.finalRange := by
  rw [← s.Phi_move,← s.Pi_move]
  rfl

theorem eq9 (w : Move s.data) (Y : Fin n → ℝ) (hy : ‖Y‖ ≤ s.d.r) :
    s.d.Fx Y 0 - s.d.A Y - 3/2*s.d.a*s.d.p*(∑ i, (Y i)^2) - s.data.P Y -
      s.d.phiPenalty s.τ s.late s.q.lateSteps Y -
      piPenalty s.d.L s.d.T s.d.a s.c₁ s.cp s.d.ε s.q.ordinary s.target s.q.rowRatio
        (s.rows.g Y) s.finalRange ≤ w.Astar := by
  rw [← s.objective_eq]
  exact w.maximal Y hy

theorem objective_zero_early (he : s.q.now < s.q.lateStart) :
    s.data.objective 0 = s.d.Fx 0 0 := by
  have hf : s.finalRange = false := by simp [finalRange,not_le.mpr he]
  rw [MoveData.objective,map_zero,add_zero,s.P_zero]
  change s.d.Fx 0 0 - 0 - _ - 0 - s.Phi s.x - s.Pi s.x = _
  simp [s.Phi_early he,s.Pi_before hf]

theorem objective_zero {C r : ℝ} (h : s.q.Rows s.rows s.c₁ C r) :
    s.data.objective 0 = s.d.Fx 0 0 - s.Phi s.x := by
  rw [MoveData.objective,map_zero,add_zero,s.P_zero]
  change s.d.Fx 0 0 - 0 - _ - 0 - s.Phi s.x - s.Pi s.x = _
  simp [s.Pi_input h]

theorem lower {C r : ℝ} (h : s.q.Rows s.rows s.c₁ C r) (w : Move s.data) :
    s.d.Fx 0 0 - s.Phi s.x ≤ w.Astar := by
  rw [← s.objective_zero h]
  exact w.maximal 0 (norm_zero.trans_le s.d.r_nn)

end MaxInput
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 5, page 10. The bounds (22) from (23)

The comparison applies to the displacement maximizing (9) with zero
covariance. This single test bounds the energy, the three penalties
and the gap together. -/
noncomputable section
namespace Slicing.Paper.Move
open Finset Matrix Slicing.Frame
variable {n k : ℕ} {m : MoveData n k} (w : Move m)

def Eq23 (γ : ℝ) (gap : (Fin n → ℝ) → Cov n → ℝ) : Prop :=
  ∀ Y S, m.d.allowed Y S →
    m.d.Fx Y S - m.d.A Y - 3/2*m.d.a*m.d.p*(∑ i, (Y i)^2) ≤
      w.Astar + m.d.p*S.trace + γ - 1/2*m.d.a*m.d.p*(∑ i, (Y i)^2) - gap Y S

def Eq22 : Prop :=
  w.E ≤ 2*m.B/m.d.a ∧ m.P w.Dstar ≤ m.B ∧ ‖w.Dstar‖ ≤ 7*m.d.r/8

variable {γ : ℝ} {gap : (Fin n → ℝ) → Cov n → ℝ}

theorem allowed_Dstar : m.d.allowed w.Dstar 0 :=
  ⟨w.feasible,PosSemidef.zero,fun _ => m.d.test.cap_nn⟩

theorem energy_penalties (h23 : w.Eq23 γ gap) :
    1/2*m.d.a*w.E + m.P w.Dstar + m.Phi (m.x+w.Dstar) +
      m.Pi (m.x+w.Dstar) + gap w.Dstar 0 ≤ γ := by
  have h := h23 w.Dstar 0 w.allowed_Dstar
  rw [Astar,MoveData.objective,trace_zero,mul_zero] at h
  rw [E]
  linarith only [h]

theorem eq22_of_eq23 (h23 : w.Eq23 γ gap)
    (hgap : ∀ Y S, m.d.allowed Y S → 0 ≤ gap Y S) (hγ : γ ≤ m.B)
    (hb : 0 < m.B) (hr : 0 < m.d.r) (ha : 0 < m.d.a) (ht : 0 < m.d.T)
    (hPhi : 0 ≤ m.Phi (m.x+w.Dstar)) (hPi : 0 ≤ m.Pi (m.x+w.Dstar)) : w.Eq22 := by
  have hh := (w.energy_penalties h23).trans hγ
  have hg := hgap _ _ w.allowed_Dstar
  have hp : 0 ≤ m.P w.Dstar := by
    unfold MoveData.P
    split <;> positivity
  have he : 0 ≤ w.E := mul_nonneg m.d.p_pos.le (sum_nonneg fun i _ => sq_nonneg _)
  have hpen : m.P w.Dstar ≤ m.B := by
    linarith only [hh,hg,hPhi,hPi,mul_nonneg ha.le he]
  refine ⟨(le_div_iff₀ ha).mpr ?_,hpen,w.box hb hr ht hpen⟩
  linarith only [hh,hg,hPhi,hPi,hp]

/-- The first prescribed deletion, with the constant 8² · 9². -/
theorem J₀_count {drad : ℝ} (hr : m.d.r = drad*m.d.Λ/(9*m.d.p)) :
    (w.J₀.card:ℝ) ≤ 5184*m.d.p*w.E/(drad*m.d.Λ)^2 := by
  have hp := m.d.p_pos
  by_cases hz : drad*m.d.Λ = 0
  · rw [hz,zero_div] at hr
    have hw : w.Dstar = 0 := norm_le_zero_iff.mp (w.feasible.trans_eq hr)
    simp [J₀,hw,hr,hz]
  have h : (w.J₀.card:ℝ)*m.d.r^2 ≤ 64*∑ i, w.Dstar i ^ 2 := w.optimum.count_large
  rw [hr,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity),E]
  exact h.trans_eq (by ring)

end Slicing.Paper.Move
end
end

@[expose] public section

/-! # §5.1, page 10. Diagonal caps in the comparison at two heights

The lower bound for the prescribed cap leaves room for three outer
squares of coefficient θ. At the last heights the outgoing cap falls
by (1−aT)², permitting the additional direction in (24). -/
noncomputable section
namespace Slicing.Paper.Height

variable {a Γ p T r θ c x y z t β : ℝ}

theorem cap_lower (ha : 0 < a) (ha' : a ≤ 1/100) (hp : 0 < p) (hΓ : 0 < Γ) :
    (1+8*a)*Γ/(2*p)^2 ≤ (1-a)*Γ/(2*(1-5*a)*p)^2 := by
  have h₁ : 0 < 1-5*a := by linarith
  have h₂ : (1+8*a)*(1-5*a)^2 ≤ 1-a := by
    linarith only [ha,mul_nonneg (sq_nonneg a) (by linarith only [ha'] : 0 ≤ 55-200*a)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ Γ*(2*p)^2) using 1 <;> ring

private theorem theta_square (hθ : 0 ≤ θ) (hθr : θ*r^2 ≤ a*Γ/(100*p^2))
    (hr : 0 ≤ r) (hx : |x| ≤ r) : θ*x^2 ≤ (a/25)*(Γ/(2*p)^2) := by
  have hh : x^2 ≤ r^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hr])
  refine (mul_le_mul_of_nonneg_left hh hθ).trans (hθr.trans_eq ?_)
  ring

theorem test_cap (ha : 0 < a) (ha' : a ≤ 1/100) (hp : 0 < p) (hΓ : 0 < Γ)
    (hθ : 0 ≤ θ) (hθr : θ*r^2 ≤ a*Γ/(100*p^2)) (hr : 0 ≤ r)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hz : |z| ≤ r) (ht : t ≤ Γ/(2*p)^2) :
    θ*(x^2+y^2)+t+θ*z^2+a*Γ/p^2 ≤ (1-a)*Γ/(2*(1-5*a)*p)^2 := by
  refine le_trans ?_ (cap_lower ha ha' hp hΓ)
  rw [show a*Γ/p^2 = 4*a*(Γ/(2*p)^2) by ring,mul_div_assoc (1+8*a)]
  linarith only [theta_square hθ hθr hr hx,theta_square hθ hθr hr hy,
    theta_square hθ hθr hr hz,ht,(by positivity : 0 < a*(Γ/(2*p)^2))]

private theorem final_extra (ha : 0 < a) (hp : 0 < p) (hr : 0 ≤ r)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hz : |z| ≤ r) (hT : 100 ≤ T)
    (hc : 0 ≤ c) (hcr : c*r^2 ≤ T^2*Γ/(100*p^2)) :
    c*a/T*(x+y+z)^2 ≤ 9/25*(a*T)*(Γ/(2*p)^2) := by
  have ht : 0 < T := by linarith
  have h : |x+y+z| ≤ 3*r :=
    (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hz).trans_eq
      (by ring))
  have hs : (x+y+z)^2 ≤ (3*r)^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity : 0 ≤ 3*r)])
  calc
    _ ≤ c*a/T*(3*r)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 9*a/T*(c*r^2) := by ring
    _ ≤ 9*a/T*(T^2*Γ/(100*p^2)) := mul_le_mul_of_nonneg_left hcr (by positivity)
    _ = _ := by field_simp; ring

theorem final_cap (ha : 0 < a) (ha' : a ≤ 1/100) (hp : 0 < p) (hΓ : 0 < Γ)
    (hθ : 0 ≤ θ) (hθr : θ*r^2 ≤ a*Γ/(100*p^2)) (hr : 0 ≤ r)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hz : |z| ≤ r)
    (ht : t ≤ (1-a*T)^2*Γ/(2*p)^2) (hT : 100 ≤ T) (haT : a*T ≤ 1)
    (hc : 0 ≤ c) (hcr : c*r^2 ≤ T^2*Γ/(100*p^2)) :
    θ*(x^2+y^2)+t+θ*z^2+(c*a/T)*(x+y+z)^2 ≤ (1-a)*Γ/(2*(1-5*a)*p)^2 := by
  have ht' : 0 < T := by linarith
  have h₀ : (1-a*T)^2 ≤ 1-a*T :=
    (sq _).le.trans (mul_le_of_le_one_right (sub_nonneg.mpr haT) (sub_le_self _ (by positivity)))
  have h₁ := mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ Γ/(2*p)^2)
  rw [mul_div_assoc ((1-a*T)^2)] at ht
  refine le_trans ?_ (cap_lower ha ha' hp hΓ)
  rw [mul_div_assoc (1+8*a)]
  linarith only [theta_square hθ hθr hr hx,theta_square hθ hθr hr hy,
    theta_square hθ hθr hr hz,ht,h₁,final_extra ha hp hr hx hy hz hT hc hcr,
    (by positivity : 0 < a*(Γ/(2*p)^2)),(by positivity : 0 < a*T*(Γ/(2*p)^2))]

/-- On J₀ the other covariance terms vanish. Only the scalar
multiplier with cap c/T² and the two prescribed squares remain. -/
theorem diagonal_cap (ha : 0 < a) (ha' : a ≤ 1/100) (hp : 0 < p) (hΓ : 0 < Γ)
    (hθ : 0 ≤ θ) (hθr : θ*r^2 ≤ a*Γ/(100*p^2)) (hr : 0 ≤ r)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hT : 100 ≤ T)
    (_hc : 0 ≤ c) (hcr : c*r^2 ≤ T^2*Γ/(100*p^2)) (hβ : 0 ≤ β) (hβ' : β ≤ c/T^2) :
    θ*(x^2+y^2)+β*(x+y)^2 ≤ (1-a)*Γ/(2*(1-5*a)*p)^2 := by
  have ht : 0 < T := by linarith
  have h : |x+y| ≤ 2*r :=
    (abs_add_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))
  have hs : (x+y)^2 ≤ (2*r)^2 := sq_le_sq.mpr (h.trans (le_abs_self _))
  have he : β*(x+y)^2 ≤ 4/25*(Γ/(2*p)^2) := by
    calc
      _ ≤ β*(2*r)^2 := mul_le_mul_of_nonneg_left hs hβ
      _ ≤ c/T^2*(2*r)^2 := mul_le_mul_of_nonneg_right hβ' (sq_nonneg _)
      _ = 4/T^2*(c*r^2) := by ring
      _ ≤ 4/T^2*(T^2*Γ/(100*p^2)) := mul_le_mul_of_nonneg_left hcr (by positivity)
      _ = _ := by field_simp; ring
  refine le_trans ?_ (cap_lower ha ha' hp hΓ)
  rw [mul_div_assoc (1+8*a)]
  linarith only [theta_square hθ hθr hr hx,theta_square hθ hθr hr hy,he,
    (by positivity : 0 < a*(Γ/(2*p)^2)),(by positivity : 0 < Γ/(2*p)^2)]

end Slicing.Paper.Height
end
end

@[expose] public section

/-! # §5.1, page 10. Summing ρ before (24)

Write the input score as the current center minus the two displacements.
Multiplication by ρ bounds the squared center by the row variance.
Inequality (3) then sums the three resulting terms on the same row set.
-/
noncomputable section
namespace Slicing.Paper.MaxInput
open Finset Matrix Slicing.Frame
open scoped Classical

variable {N n k : ℕ} {ι : Type*} (s : MaxInput N n k ι) (w : Move s.data)
    (H : Fin n → ℝ) {S : Cov n} {C d : ℝ}

def rho (S : Cov n) (j : Fin k) :=
  quad S (s.d.v j) /
    (((w.g j + s.d.v j ⬝ᵥ H)^2 + s.d.ε^2) + quad S (s.d.v j))

def B' (S : Cov n) := s.q.B + s.d.p*(∑ i, H i^2) + s.d.p*S.trace

theorem B'_nonneg (hs : S.PosSemidef) : 0 ≤ s.B' H S :=
  add_nonneg (add_nonneg s.q.bn (mul_nonneg s.d.p_pos.le (sum_nonneg fun _ _ => sq_nonneg _)))
    (mul_nonneg s.d.p_pos.le hs.trace_nonneg)

theorem rho_nonneg (hs : S.PosSemidef) (j : Fin k) : 0 ≤ s.rho w H S j :=
  div_nonneg (quad_nn hs _) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (quad_nn hs _))

theorem rho_le_one (hs : S.PosSemidef) (j : Fin k) : s.rho w H S j ≤ 1 := by
  have hp := s.d.eps_pos
  have hq := quad_nn hs (s.d.v j)
  unfold rho
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))

private theorem centered {l x y q ε : ℝ} (hl : 0 < |l|) (hq : 0 ≤ q) (he : 0 < ε) :
    q / (((l+x+y)^2+ε^2)+q) ≤
      3*(q/l^2 + (x/l)^2 + (y/l)^2) := by
  let r := q / (((l+x+y)^2+ε^2)+q)
  have hp : 0 < ((l+x+y)^2+ε^2)+q := by positivity
  have hr : 0 ≤ r := div_nonneg hq hp.le
  have hr' : r ≤ 1 := (div_le_one hp).mpr (le_add_of_nonneg_left (by positivity))
  have hq' : r*(l+x+y)^2 ≤ q := by
    calc
      _ ≤ r*(((l+x+y)^2+ε^2)+q) := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right hq)) hr
      _ = q := div_mul_cancel₀ _ hp.ne'
  have hs : l^2 ≤ 3*((l+x+y)^2 + x^2 + y^2) := by
    linarith only [sq_nonneg (l+x+y+x),sq_nonneg (l+x+y+y),sq_nonneg (x-y)]
  rw [div_pow,div_pow,← add_div,← add_div,← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hl))).mpr
  change r*l^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hs hr,hq',
    mul_le_of_le_one_left (sq_nonneg x) hr',mul_le_of_le_one_left (sq_nonneg y) hr']

theorem rho_row (h : s.q.Rows s.rows s.c₁ C d) (hs : S.PosSemidef)
    {j : Fin k} (hj : j ∈ s.q.ordinary) :
    s.rho w H S j ≤ 3*(quad S (s.d.v j)/s.d.ell j^2 +
      (s.d.v j ⬝ᵥ w.Dstar / s.d.ell j)^2 + (s.d.v j ⬝ᵥ H / s.d.ell j)^2) := by
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  have hl : 0 < |s.d.ell j| := (mul_pos h.constants.1
    ((h.eq1 i hi).positive j hj)).trans_le ((h.eq1 i hi).gap _ hj)
  rw [rho,w.g_eq]
  exact centered hl (quad_nn hs _) s.d.eps_pos

private theorem displacement_bound {J : Finset (Fin k)} {M : ℝ}
    (hf : s.rows.frame J s.rows.ell M) (z : Fin n → ℝ) :
    (∑ j ∈ J, (s.d.v j ⬝ᵥ z / s.d.ell j)^2) ≤ M * ∑ i, z i^2 := by
  simpa only [rows,div_mul_eq_mul_div,← Finset.sum_div,dotProduct] using hf z


theorem rho_sum_sharp (h : s.q.Rows s.rows s.c₁ C d)
    (he : (s.d.E.card:ℝ) ≤ s.q.B) (hs : S.PosSemidef) :
    ∑ j, s.rho w H S j ≤ (1+C)*s.q.B +
      3*C*d*(w.E + s.d.p*(∑ i, H i^2) + s.d.p*S.trace) := by
  obtain ⟨Y,hY,hf⟩ := h.eq3
  let J := s.q.ordinary \ Y
  have hsub : univ \ J ⊆ s.d.E ∪ Y := by
    rw [s.hE,Groups.exceptional]
    intro j hj
    by_cases hj' : j ∈ Y
    · exact mem_union_right _ hj'
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,
      fun hj'' => (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨hj'',hj'⟩)⟩)
  have hbad : ∑ j ∈ univ \ J, s.rho w H S j ≤ (1+C)*s.q.B := by
    calc
      _ ≤ ∑ _j ∈ univ \ J, (1:ℝ) := sum_le_sum fun j _ => s.rho_le_one w H hs j
      _ = ((univ \ J).card:ℝ) := by simp
      _ ≤ (s.d.E.card:ℝ) + Y.card := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ _ := (add_le_add he hY).trans_eq (by ring)
  have hgood : ∑ j ∈ J, s.rho w H S j ≤
      3*C*d*(w.E + s.d.p*(∑ i, H i^2) + s.d.p*S.trace) := by
    refine (sum_le_sum (s := J) (fun j hj => s.rho_row w H h hs (mem_sdiff.mp hj).1)).trans ?_
    rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (hf.quad_bound hs) (s.displacement_bound hf w.Dstar))
      (s.displacement_bound hf H)) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
    rw [Move.E]
    change _ = 3*C*d*(s.d.p*(∑ i, w.Dstar i^2) + s.d.p*(∑ i, H i^2) + s.d.p*S.trace)
    rw [s.hp]
    ring
  rw [← sum_sdiff (subset_univ J)]
  exact add_le_add hbad hgood

theorem rho_sum (h : s.q.Rows s.rows s.c₁ C d) (hd : 0 ≤ d)
    (he : (s.d.E.card:ℝ) ≤ s.q.B) (hs : S.PosSemidef) :
    ∑ j, s.rho w H S j ≤ (1+C+3*C*d)*(w.E+s.B' H S) := by
  refine (s.rho_sum_sharp w H h he hs).trans ?_
  have hC := h.constants.2
  have hw : 0 ≤ w.E := mul_nonneg s.d.p_pos.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hh := mul_nonneg s.d.p_pos.le (sum_nonneg (s := univ) fun i _ => sq_nonneg (H i))
  have ht := mul_nonneg s.d.p_pos.le hs.trace_nonneg
  have h₁ := mul_nonneg (show 0 ≤ 1+C by positivity) (add_nonneg (add_nonneg hw hh) ht)
  have h₂ := mul_nonneg (show 0 ≤ 3*C*d by positivity) s.q.bn
  rw [B']
  linarith only [h₁,h₂]

end Slicing.Paper.MaxInput
end
end

@[expose] public section

/-! # §5.1, page 10. The two heights and the comparison covariance

The face is in the coordinates of the input. The outgoing displacement
and covariance are extended by zero off F₀. The scalar c is small enough
to be used for both of the rank-one perturbations in (24). -/
noncomputable section
namespace Slicing.Paper.Height
open Matrix Finset Slicing.Frame
variable {n k : ℕ} {m : MoveData n k} {w : Move m}

structure Input (w : Move m) where
  D : Fin n → ℝ
  Y : Fin n → ℝ
  S : Cov n
  θ : ℝ
  c : ℝ
  ha : 0 < m.d.a
  ha' : m.d.a ≤ 1/100
  hΓ : 0 < m.d.Γ
  ht : 100 ≤ m.d.T
  hθ : 0 ≤ θ
  hθr : θ*m.d.r^2 ≤ m.d.a*m.d.Γ/(100*m.d.p^2)
  hc : 0 < c
  hcr : c*m.d.r^2 ≤ m.d.T^2*m.d.Γ/(100*m.d.p^2)
  hY : ∀ i, |Y i| ≤ m.d.r
  hD : ∀ i, |D i| ≤ 52/100*m.d.r
  hD₀ : ∀ i ∉ w.F₀, D i = 0
  hS : S.PosSemidef
  hS₀ : ∀ i ∉ w.F₀, S i i = 0
  hcap : ∀ i, S i i ≤ m.d.Γ/(2*m.d.p)^2
  final : m.finalRange = true → m.d.a*m.d.T ≤ 1 ∧
    ∀ i, S i i ≤ (1-m.d.a*m.d.T)^2*m.d.Γ/(2*m.d.p)^2

namespace Input
variable (x : Input w)

def height (_x : Input w) := 2*(1-5*m.d.a)
def price := (1+2*m.d.a)*x.height*m.d.p
def cap := (1-m.d.a)*m.d.Γ/(x.height*m.d.p)^2
def base := x.θ • (vecMulVec w.Dstar w.Dstar + vecMulVec x.Y x.Y)
def free := x.S + x.θ • vecMulVec x.D x.D
def U := x.base + x.free
def slack (i : Fin n) := if i ∈ w.F₀ then x.cap - x.base i i else 0
def d (i : Fin n) := if i ∈ w.F₀ then 0 else w.Dstar i + x.Y i
def q (i : Fin n) := if i ∈ w.F₀ then w.Dstar i + x.Y i + x.D i else 0
def limit := if m.finalRange then x.c / m.d.T^2 else 0
def region := block x.base x.slack x.d x.limit
def μ (j : Fin k) := w.g j + m.d.v j ⬝ᵥ (x.D + x.Y)
def offset (j : Fin k) := (x.μ j)^2 + m.d.ε^2
def l2 (S : Cov n) (j : Fin k) := x.offset j + quad S (m.d.v j)
def opt (S : Cov n) := objective m.d.v x.offset x.price S
def derivative (S : Cov n) := remainder m.d.v x.offset x.price S x.U
def quotient (S : Cov n) := ratio m.d.v x.offset S x.U

theorem height_bounds : 19/10 ≤ x.height ∧ x.height < 2 := by
  unfold height
  constructor <;> linarith only [x.ha,x.ha']

theorem price_pos : 0 < x.price := by
  have hh : 0 < x.height := lt_of_lt_of_le (by norm_num) x.height_bounds.1
  exact mul_pos (mul_pos (by have := x.ha; positivity) hh) m.d.p_pos

theorem price_le : x.price ≤ 2*m.d.p := by
  unfold price height
  apply mul_le_mul_of_nonneg_right _ m.d.p_pos.le
  nlinarith only [x.ha,sq_nonneg m.d.a]

theorem offset_pos (j : Fin k) : 0 < x.offset j :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos m.d.eps_pos)

theorem limit_nn : 0 ≤ x.limit := by
  have := x.hc
  unfold limit
  split <;> positivity

theorem base_psd : x.base.PosSemidef := by
  apply PosSemidef.smul _ x.hθ
  exact PosSemidef.add (by simpa using posSemidef_vecMulVec_self_star w.Dstar)
    (by simpa using posSemidef_vecMulVec_self_star x.Y)

theorem free_psd : x.free.PosSemidef :=
  x.hS.add ((show (vecMulVec x.D x.D).PosSemidef by
    simpa using posSemidef_vecMulVec_self_star x.D).smul x.hθ)

theorem base_diag (i : Fin n) :
    x.base i i = x.θ*(w.Dstar i ^ 2 + x.Y i ^ 2) := by
  simp [base,sq,vecMulVec_apply]

theorem free_diag (i : Fin n) : x.free i i = x.S i i + x.θ*x.D i^2 := by
  simp [free,sq,vecMulVec_apply]

theorem dstar_bound (_x : Input w) (i : Fin n) : |w.Dstar i| ≤ m.d.r :=
  (Real.norm_eq_abs _).symm.trans_le ((pi_norm_le_iff_of_nonneg m.d.r_nn).mp w.feasible i)

theorem D_bound (i : Fin n) : |x.D i| ≤ m.d.r := by
  linarith only [x.hD i,m.d.r_nn]

end Input
end Slicing.Paper.Height
end
end

@[expose] public section

/-! # Section 5.1, page 10. The outgoing cap and the comparison parameters

At the second height the input price doubles. In the final range the
change of Λ also multiplies Γ by (1-aT)². The two estimates on the
outer squares below follow from the schedule formulas for r and Γ. -/
noncomputable section
namespace Slicing.Paper.Height
open Slicing.Frame Matrix
variable {n k : ℕ} {m : MoveData n k}

structure Params (m : MoveData n k) where
  drad : ℝ
  α : ℝ
  cR : ℝ
  c : ℝ
  hd : 1 ≤ drad
  hα : 0 < α
  hα' : α ≤ cR/2
  hR : 0 < cR
  hc : 0 < c
  hc' : c ≤ cR/2
  hΛ : 0 < m.d.Λ
  hr : m.d.r = drad*m.d.Λ/(9*m.d.p)
  hΓ : m.d.Γ = cR*m.d.Λ^2 ∨ m.d.Γ = cR*m.d.Λ^2/m.d.T^2
  ha : 0 < m.d.a
  ha' : m.d.a ≤ 1/100
  ht : 100 ≤ m.d.T
  hl : 2 ≤ m.d.L
  final : m.finalRange = true → m.d.a*m.d.T ≤ 1 ∧ drad = 1

namespace Params
variable (P : Params m)

def θ := P.α*m.d.a/(m.d.T*P.drad)^2

def Γnext (_P : Params m) :=
  if m.finalRange then (1-m.d.a*m.d.T)^2*m.d.Γ else m.d.Γ

/-- Phase one has d_rad at most T. Phase two has d_rad equal to one. -/
def scheduled : Prop :=
  (m.d.Γ = P.cR*m.d.Λ^2 ∧ P.drad ≤ m.d.T) ∨
  (m.d.Γ = P.cR*m.d.Λ^2/m.d.T^2 ∧ P.drad = 1)

theorem drad_pos : 0 < P.drad := zero_lt_one.trans_le P.hd

include P in
theorem T_pos : 0 < m.d.T := by linarith only [P.ht]

include P in
theorem Γ_pos : 0 < m.d.Γ := by
  have hR := P.hR
  have hΛ := P.hΛ
  have ht := P.T_pos
  rcases P.hΓ with h|h <;> rw [h] <;> positivity

theorem theta_pos : 0 < P.θ :=
  div_pos (mul_pos P.hα P.ha) (pow_pos (mul_pos P.T_pos P.drad_pos) _)

theorem Γ_scaled : P.cR*m.d.Λ^2 ≤ m.d.T^2*m.d.Γ := by
  rcases P.hΓ with h|h
  · rw [← h]
    exact le_mul_of_one_le_left P.Γ_pos.le (one_le_pow₀ (by linarith only [P.ht]))
  · rw [h,mul_div_cancel₀ _ (pow_ne_zero 2 P.T_pos.ne')]

theorem Γnext_le : P.Γnext ≤ m.d.Γ := by
  unfold Γnext
  split
  · rename_i hf
    have h₀ := sub_nonneg.mpr (P.final hf).1
    have h₁ := sub_le_self 1 (mul_nonneg P.ha.le P.T_pos.le)
    exact mul_le_of_le_one_left P.Γ_pos.le (pow_le_one₀ h₀ h₁)
  · exact le_rfl

private theorem reserve {b : ℝ} (hb : b*P.drad^2*m.d.Λ^2 ≤ m.d.T^2*m.d.Γ/2) :
    b*m.d.r^2 ≤ m.d.T^2*m.d.Γ/(100*m.d.p^2) := by
  have hp := m.d.p_pos
  have ht := P.T_pos
  have hg := P.Γ_pos
  calc
    _ = (100/81*(b*P.drad^2*m.d.Λ^2))/(100*m.d.p^2) := by rw [P.hr]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (by linarith only [hb,show 0 ≤ m.d.T^2*m.d.Γ by positivity]) (by positivity)

theorem small_reserve {b : ℝ} (hb : b ≤ P.cR/2) :
    b/P.drad^2*m.d.r^2 ≤ m.d.T^2*m.d.Γ/(100*m.d.p^2) := by
  apply P.reserve
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 P.drad_pos.ne')]
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans
    (by linarith only [P.Γ_scaled])

theorem theta_reserve : P.θ*m.d.r^2 ≤ m.d.a*m.d.Γ/(100*m.d.p^2) := by
  have ht := P.T_pos
  have hp := m.d.p_pos
  calc
    _ = (m.d.a/m.d.T^2)*(P.α/P.drad^2*m.d.r^2) := by
      rw [θ,mul_pow]
      ring
    _ ≤ (m.d.a/m.d.T^2)*(m.d.T^2*m.d.Γ/(100*m.d.p^2)) :=
      mul_le_mul_of_nonneg_left (P.small_reserve P.hα') (div_nonneg P.ha.le (sq_nonneg _))
    _ = _ := by field_simp

theorem c_reserve (h : P.scheduled) :
    P.c*m.d.r^2 ≤ m.d.T^2*m.d.Γ/(100*m.d.p^2) := by
  rcases h with ⟨hΓ,hd⟩|⟨_,hd⟩
  · apply P.reserve
    rw [hΓ]
    have h₁ := mul_le_mul P.hc' (pow_le_pow_left₀ P.drad_pos.le hd 2)
      (sq_nonneg _) (div_nonneg P.hR.le (by norm_num))
    exact (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans_eq (by ring)
  · simpa only [hd,one_pow,div_one] using P.small_reserve P.hc'

end Params

namespace Input
variable (w : Move m) (P : Params m) (D Y : Fin n → ℝ) (S : Cov n)
  (hD : ∀ i ∈ w.F₀, |D i| ≤ 52/100*m.d.r)
  (hD₀ : ∀ i ∉ w.F₀, D i = 0)
  (hY : ‖Y‖ ≤ m.d.r/m.d.L^10)
  (hS : S.PosSemidef)
  (hS₀ : ∀ i ∉ w.F₀, S i i = 0)
  (hcap : ∀ i, S i i ≤ P.Γnext/(2*m.d.p)^2)

/-- The coefficient c is used only in the final range, where d_rad = 1.
Dividing by d_rad² preserves that coefficient and supplies the reserve
also on inputs where no extra direction is allowed. -/
def ofOutgoing : Input w where
  D := D
  Y := Y
  S := S
  θ := P.θ
  c := P.c/P.drad^2
  ha := P.ha
  ha' := P.ha'
  hΓ := P.Γ_pos
  ht := P.ht
  hθ := P.theta_pos.le
  hθr := P.theta_reserve
  hc := div_pos P.hc (pow_pos P.drad_pos _)
  hcr := P.small_reserve P.hc'
  hY := by
    have h₁ : 1 ≤ m.d.L := by linarith only [P.hl]
    have hy : ‖Y‖ ≤ m.d.r := hY.trans
      (div_le_self m.d.r_nn (one_le_pow₀ h₁))
    intro i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm Y i).trans hy
  hD := by
    intro i
    by_cases hi : i ∈ w.F₀
    · exact hD i hi
    · rw [hD₀ i hi,abs_zero]
      exact mul_nonneg (by norm_num) m.d.r_nn
  hD₀ := hD₀
  hS := hS
  hS₀ := hS₀
  hcap := fun i => (hcap i).trans (div_le_div_of_nonneg_right P.Γnext_le (sq_nonneg _))
  final := fun hf => ⟨(P.final hf).1,fun i => by
    simpa only [Params.Γnext,ite_eq_left hf] using hcap i⟩

theorem ofOutgoing_limit :
    (ofOutgoing w P D Y S hD hD₀ hY hS hS₀ hcap).limit =
      if m.finalRange then P.c/m.d.T^2 else 0 := by
  rw [limit]
  split
  · rename_i hf
    change P.c/P.drad^2/m.d.T^2 = _
    rw [(P.final hf).2,one_pow,div_one]
  · rfl

/-- With the phase alternatives in the manuscript both reserves hold
for the same constant c on every input. -/
def ofSchedule (hs : P.scheduled) : Input w :=
  { ofOutgoing w P D Y S hD hD₀ hY hS hS₀ hcap with
    c := P.c
    hc := P.hc
    hcr := P.c_reserve hs }

end Input
end Slicing.Paper.Height
end
end

@[expose] public section

/-! # §5.1, page 11. One choice of the clipping constants for both phases -/
noncomputable section
namespace Slicing.Paper.Height.Params
open Matrix Slicing.Frame
variable {n k : ℕ} {m : MoveData n k} (P : Params m) (K R : ℝ)

/-- The two possible values of the scale used in the clipping estimates. -/
structure Scale : Prop where
  large : 100 ≤ K
  small : 10^8 * (Real.log K + 1) * Real.sqrt P.cR ≤ 1
  phase : (R = K*P.drad ∧ m.d.Γ = P.cR*m.d.Λ^2) ∨
    (R = m.d.L ∧ m.d.T = Real.log m.d.L ∧ m.d.Γ = P.cR*m.d.Λ^2/m.d.T^2)

theorem exists_small {K : ℝ} (hk : 100 ≤ K) :
    ∃ cR : ℝ, 0 < cR ∧ 10^8*(Real.log K+1)*Real.sqrt cR ≤ 1 := by
  have hl := Real.log_nonneg (show 1 ≤ K by linarith only [hk])
  let b := 10^8*(Real.log K+1)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨(1/b)^2,by positivity,?_⟩
  rw [Real.sqrt_sq (by positivity)]
  change b*(1/b) ≤ 1
  exact le_of_eq (by field_simp)

namespace Scale
variable {P K R} (sc : P.Scale K R)
include sc

theorem scale_ge : 100 ≤ R := by
  rcases sc.phase with ⟨rfl,_⟩|⟨rfl,ht,_⟩
  · exact sc.large.trans (le_mul_of_one_le_right (by linarith only [sc.large]) P.hd)
  · have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le m.d.L_ge)
    linarith only [ht,P.ht,h]

theorem log_nn : 0 ≤ Real.log R :=
  Real.log_nonneg (by linarith only [sc.scale_ge])

theorem logK_nn : 0 ≤ Real.log K :=
  Real.log_nonneg (by linarith only [sc.large])

private theorem log_one (hr : R = K*P.drad) :
    Real.log R ≤ (Real.log K + 1)*P.drad := by
  rw [hr,Real.log_mul (by linarith only [sc.large]) P.drad_pos.ne']
  linarith only [Real.log_le_sub_one_of_pos P.drad_pos,
    le_mul_of_one_le_right sc.logK_nn P.hd]

theorem log_bound : Real.log R ≤ (Real.log K+1)*(m.d.T*P.drad) := by
  have ht : 1 ≤ m.d.T := by linarith only [P.ht]
  have hk := sc.logK_nn
  rcases sc.phase with ⟨hr,_⟩|⟨rfl,ht',_⟩
  · exact (sc.log_one hr).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left P.drad_pos.le ht) (by positivity))
  · rw [← ht']
    exact (le_mul_of_one_le_right P.T_pos.le P.hd).trans
      (le_mul_of_one_le_left (mul_nonneg P.T_pos.le P.drad_pos.le) (by linarith only [hk]))

theorem gamma_bound :
    10^8 * Real.log R * Real.sqrt m.d.Γ ≤ P.drad*m.d.Λ := by
  have hΛ := P.hΛ
  have hd := P.drad_pos
  have hr := P.hR
  have ht := P.T_pos
  rcases sc.phase with ⟨hR,hg⟩|⟨rfl,he,hg⟩
  · rw [hg,Real.sqrt_mul hr.le,Real.sqrt_sq hΛ.le]
    calc
      _ ≤ 10^8*((Real.log K+1)*P.drad)*(Real.sqrt P.cR*m.d.Λ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sc.log_one hR) (by positivity)) (by positivity)
      _ = (10^8*(Real.log K+1)*Real.sqrt P.cR)*(P.drad*m.d.Λ) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) sc.small
  · rw [hg,Real.sqrt_div (by positivity),Real.sqrt_mul hr.le,Real.sqrt_sq hΛ.le,
      Real.sqrt_sq ht.le,← he]
    calc
      _ = (10^8*Real.sqrt P.cR)*m.d.Λ := by field_simp
      _ ≤ 1*m.d.Λ := by
        apply mul_le_mul_of_nonneg_right _ hΛ.le
        exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
          (by norm_num) (by linarith only [sc.logK_nn])) (Real.sqrt_nonneg _)) sc.small
      _ ≤ _ := mul_le_mul_of_nonneg_right P.hd hΛ.le

theorem coordinate {q : ℝ} (hq : q ≤ m.d.Γ/m.d.p^2) :
    1000*(30*Real.log R)*Real.sqrt q ≤ m.d.r/12 := by
  have hp := m.d.p_pos
  have hg := P.Γ_pos
  have hl := sc.log_nn
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by positivity :
    0 ≤ 1000*(30*Real.log R))).trans ?_
  rw [Real.sqrt_div hg.le,Real.sqrt_sq hp.le,P.hr]
  field_simp
  linarith only [sc.gamma_bound,mul_nonneg hl (Real.sqrt_nonneg m.d.Γ)]

theorem scalar {q : ℝ} (hq : q ≤ P.cR/(m.d.T*P.drad)^2) :
    1000*(30*Real.log R)*Real.sqrt q ≤ 1/32 := by
  have ht := P.T_pos
  have hd := P.drad_pos
  have hl := sc.log_nn
  have hk := sc.logK_nn
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sc.log_bound
    (by norm_num : (0:ℝ) ≤ 30)) (by norm_num : (0:ℝ) ≤ 1000))
    (Real.sqrt_le_sqrt hq) (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [Real.sqrt_div P.hR.le,Real.sqrt_sq (by positivity)]
  field_simp
  linarith only [sc.small,mul_nonneg (by positivity : 0 ≤ Real.log K + 1) (Real.sqrt_nonneg P.cR)]

theorem theta : 1000*(30*Real.log R)*Real.sqrt P.θ ≤ 1/32 := by
  apply sc.scalar
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (mul_le_of_le_one_right P.hα.le (by linarith only [P.ha'])).trans
    (by linarith only [P.hR,P.hα'])

theorem beta {β : ℝ} (hb : β ≤ if m.finalRange then P.c/m.d.T^2 else 0) :
    1000*(30*Real.log R)*Real.sqrt β ≤ 1/32 := by
  apply sc.scalar
  refine hb.trans ?_
  split
  · rename_i hf
    rw [(P.final hf).2,mul_one]
    exact div_le_div_of_nonneg_right (by linarith only [P.hR,P.hc']) (sq_nonneg _)
  · exact div_nonneg P.hR.le (sq_nonneg _)

end Scale
end Slicing.Paper.Height.Params
end
end
