module

public import Slicing.Levels

@[expose] public section

/-! # The level set of §6 and its two distinct summations
In the first phase the reciprocal price factors sum geometrically.
An exceptional level at a restart costs one extra summand.
In the second phase every multiplier is one and the sum is O(T). -/
noncomputable section
namespace Slicing.RealMove
open Finset
variable {n k : ℕ} {x : LogTest n k} {D : Fin n → ℝ} {J₀ : Finset (Fin n)}
  {H : Finset ℝ} {d : ℝ → ℝ} {B Γ N M L d₀ : ℝ}

/-- The endpoint M is included also when M is not a power of two. -/
def dyadicLevels (M : ℝ) : Finset ℝ :=
  insert M ((range (⌊Real.log M / Real.log 2⌋₊ + 1)).image (fun i => (2:ℝ)^i))

theorem endpoint_mem (M : ℝ) : M ∈ dyadicLevels M := mem_insert_self _ _

theorem unit_mem (M : ℝ) : (1:ℝ) ∈ dyadicLevels M :=
  mem_insert_of_mem (mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),pow_zero _⟩)

private theorem log2_bound : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  linarith only [h]

theorem dyadic_mem (hM : 1 ≤ M) {h : ℝ} :
    h ∈ dyadicLevels M ↔ (h = M ∨ ∃ i : ℕ, 2^i = h ∧ h ≤ M) := by
  have hm := zero_lt_one.trans_le hM
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn := div_nonneg (Real.log_nonneg hM) h2.le
  unfold dyadicLevels
  rw [mem_insert,mem_image]
  apply or_congr_right
  apply exists_congr
  intro i
  rw [mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hn,le_div_iff₀ h2,
    ← Real.log_pow, Real.log_le_log_iff (by positivity) hm]
  exact ⟨fun ⟨hl,he⟩ => ⟨he,he ▸ hl⟩,fun ⟨he,hl⟩ => ⟨he.symm ▸ hl,he⟩⟩

theorem dyadic_bounds (hM : 1 ≤ M) {h : ℝ} (hh : h ∈ dyadicLevels M) :
    1 ≤ h ∧ h ≤ M := by
  rcases (dyadic_mem hM).mp hh with rfl | ⟨i,rfl,hi⟩
  · exact ⟨hM,le_rfl⟩
  · exact ⟨one_le_pow₀ (by norm_num),hi⟩

theorem dyadic_card (hM : 1 ≤ M) :
    ((dyadicLevels M).card : ℝ) ≤ 2*Real.log M + 2 := by
  have hlog := Real.log_nonneg hM
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hfl := Nat.floor_le (div_nonneg hlog h2.le)
  have hc : (dyadicLevels M).card ≤ ⌊Real.log M / Real.log 2⌋₊ + 1 + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans_eq (card_range _)) _)
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  push_cast at hc'
  have hdiv : Real.log M / Real.log 2 ≤ 2 * Real.log M := by
    apply (div_le_iff₀ h2).mpr
    linarith only [mul_le_mul_of_nonneg_left log2_bound hlog]
  linarith only [hc',hfl,hdiv]

theorem phase_two_card (hM : 1 ≤ M) (ht : 1 ≤ Real.log L)
    (hm : M ≤ L^2) : ((dyadicLevels M).card : ℝ) ≤ 6*Real.log L := by
  have h := Real.log_le_log (zero_lt_one.trans_le hM) hm
  rw [Real.log_pow] at h
  push_cast at h
  linarith only [dyadic_card hM,h,ht]

/-- Phase one, with the stronger multiplier at level one on the last
step of either run. -/
def phaseOneFactor (d₀ : ℝ) (restart : Bool) (h : ℝ) : ℝ :=
  if restart = true ∧ h = 1 then 1 else d₀ * h ^ (1/8:ℝ)

theorem phaseOneFactor_ge (hd : 1 ≤ d₀) (b : Bool) {h : ℝ} (hh : 1 ≤ h) :
    1 ≤ phaseOneFactor d₀ b h := by
  unfold phaseOneFactor
  split
  · exact le_rfl
  · exact one_le_mul_of_one_le_of_one_le hd (Real.one_le_rpow hh (by norm_num))

private theorem geom_eighth (m : ℕ) :
    (∑ i ∈ range m, 1/((2:ℝ)^i)^(1/8:ℝ)) ≤ 16 := by
  have hroot : (16:ℝ)/15 ≤ (2:ℝ)^(1/8:ℝ) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hle (i : ℕ) : 1/((2:ℝ)^i)^(1/8:ℝ) ≤ ((15:ℝ)/16)^i := by
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (i:ℝ),
      Real.rpow_mul_natCast (by norm_num),one_div,← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by norm_num) hroot).trans_eq (by norm_num : 1 / ((16:ℝ)/15) = (15:ℝ)/16)
  refine (sum_le_sum (fun i (_ : i ∈ range m) => hle i)).trans ?_
  rw [geom_sum_eq (by norm_num : (15:ℝ)/16 ≠ 1)]
  rw [div_le_iff_of_neg (by norm_num : (15:ℝ)/16 - 1 < 0)]
  linarith only [show 0 ≤ ((15:ℝ)/16)^m by positivity]

theorem dyadic_eighths (hM : 1 ≤ M) :
    (∑ h ∈ dyadicLevels M, 1/h^(1/8:ℝ)) ≤ 17 := by
  let m := ⌊Real.log M / Real.log 2⌋₊ + 1
  let H := (range m).image (fun i => (2:ℝ)^i)
  have hH : (∑ h ∈ H, 1/h^(1/8:ℝ)) ≤ 16 := by
    rw [sum_image (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective.injOn]
    exact geom_eighth m
  change (∑ h ∈ insert M H, 1/h^(1/8:ℝ)) ≤ 17
  by_cases hh : M ∈ H
  · rw [insert_eq_of_mem hh]
    linarith only [hH]
  rw [sum_insert hh]
  have he := Real.one_le_rpow hM (by norm_num : (0:ℝ) ≤ 1/8)
  have h₁ : 1 / M^(1/8:ℝ) ≤ 1 := (div_le_one (zero_lt_one.trans_le he)).mpr he
  linarith only [hH,h₁]

theorem phase_one_sum (hM : 1 ≤ M) (hd : 1 ≤ d₀) (b : Bool) :
    (∑ h ∈ dyadicLevels M, 1/phaseOneFactor d₀ b h) ≤
      17/d₀ + (if b then 1 else 0) := by
  have hd₀ := zero_lt_one.trans_le hd
  have term (h : ℝ) (hh : h ∈ dyadicLevels M) :
      1/phaseOneFactor d₀ b h ≤
      1/h^(1/8:ℝ)/d₀ + (if h = 1 then (if b then 1 else 0) else 0) := by
    have hh₀ := zero_lt_one.trans_le (dyadic_bounds hM hh).1
    unfold phaseOneFactor
    split
    · rename_i he
      rw [he.1,he.2]
      simp only [ite_true,Real.one_rpow,div_one]
      linarith only [one_div_pos.mpr hd₀]
    · rw [div_div,mul_comm d₀]
      exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
  apply (sum_le_sum term).trans
  rw [sum_add_distrib,← sum_div,sum_ite_eq',ite_eq_left (unit_mem M)]
  exact add_le_add (div_le_div_of_nonneg_right (dyadic_eighths hM) hd₀.le) le_rfl

/-- Phase one needs a single union of columns of order pB/(d₀ Γ), plus
a term of order pB/Γ on the last step of each run. -/
theorem phase_one_levels (hB : 0 ≤ B) (hp : 0 < x.p) (hΓ : 0 < Γ)
    (hcap : x.cap = Γ/x.p^2) (hcov : CovarianceAt x D J₀ (dyadicLevels M) B)
    (hM : 1 ≤ M) (hd : 1 ≤ d₀) (b : Bool) :
    AtLevels x D J₀ (dyadicLevels M) (phaseOneFactor d₀ b) B
      (167772160*x.p*B/Γ * (17/d₀ + (if b then 1 else 0))) := by
  apply (levels_of_covariance hB hp hΓ hcap hcov
    (fun _ hh => (dyadic_bounds hM hh).1)
    (fun _ hh => phaseOneFactor_ge hd b (dyadic_bounds hM hh).1)).mono
  exact mul_le_mul_of_nonneg_left (phase_one_sum hM hd b) (by positivity)

theorem phase_two_levels (hB : 0 ≤ B) (hp : 0 < x.p) (hΓ : 0 < Γ)
    (hcap : x.cap = Γ/x.p^2) (hcov : CovarianceAt x D J₀ (dyadicLevels M) B)
    (hM : 1 ≤ M) (ht : 1 ≤ Real.log L) (hm : M ≤ L^2) :
    AtLevels x D J₀ (dyadicLevels M) (fun _ => 1) B
      (167772160*x.p*B/Γ * (6*Real.log L)) := by
  apply (levels_of_covariance (d := fun _ => 1) hB hp hΓ hcap hcov
    (fun _ hh => (dyadic_bounds hM hh).1) (fun _ _ => le_rfl)).mono
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using phase_two_card hM ht hm

/-- On any proposed rows with |g| ≥ ε one can use the score itself.
This includes the manuscript threshold n⁻³ when ε = n⁻¹⁰. The row
exception set is chosen before specifying the subset of unmarked rows. -/
theorem AtLevels.exact (f : AtLevels x D J₀ H d B N) :
    ∃ J₁ : Finset (Fin n), Disjoint J₀ J₁ ∧ (J₁.card:ℝ) ≤ N ∧
    ∀ h ∈ H, ∃ I : Finset (Fin k), (I.card:ℝ) ≤ 671088640*B/h ∧
      ∀ R : Finset (Fin k), (∀ j ∈ R, j ∉ I ∧ x.eps ≤ |eval x D j|) →
        ∀ z : Fin n → ℝ, (∀ i ∈ J₀ ∪ J₁, z i = 0) →
          (∑ j ∈ R, (response x z j)^2 / (eval x D j)^2) ≤
            72*d h*h*x.p*sqLen z := by
  obtain ⟨J,hJ,hc,hh⟩ := f
  refine ⟨J,hJ,hc,fun h ht => ?_⟩
  obtain ⟨I,hi,hz⟩ := hh h ht
  refine ⟨I,hi,fun R hr z hz₀ => ?_⟩
  have hsub : R ⊆ univ \ I := fun j hj =>
    mem_sdiff.mpr ⟨mem_univ _,(hr j hj).1⟩
  have hcomp (j) (hj : j ∈ R) :
      (response x z j)^2 / (eval x D j)^2 ≤ 2 * ((response x z j)^2 / regular x D j) := by
    have hg := (hr j hj).2
    have hn := abs_pos.mp (x.eps_pos.trans_le hg)
    have hs := pow_le_pow_left₀ x.eps_pos.le hg 2
    rw [sq_abs] at hs
    rw [← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_ne_zero hn) (reg_pos _ _ _),regular]
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (response x z j))]
  apply (sum_le_sum hcomp).trans
  rw [← mul_sum]
  have hne := sum_le_sum_of_subset_of_nonneg (f := fun j =>
    (response x z j)^2 / regular x D j) hsub (fun j _ _ =>
      div_nonneg (sq_nonneg _) (reg_pos _ _ _).le)
  exact (mul_le_mul_of_nonneg_left (hne.trans (hz z hz₀)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end Slicing.RealMove
