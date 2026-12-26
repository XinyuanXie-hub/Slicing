module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Slicing.PaperEarlyPreparedBudget

@[expose] public section

/-! # §9. A uniform target gap for the life of a group

Write y = (f/b)^(1/4). Since y decreases by a fixed factor at every
retention, 1/(1+y) increases by at least one third of γ. Its range
has length one, independently of the number of retentions. -/
noncomputable section
namespace Slicing.Paper.Gap
open Manuscript.Assign
variable {f g b e : ℝ}

def root (f b : ℝ) := (f/b)^(1/4:ℝ)
def potential (f b : ℝ) := 1/(1+root f b)

theorem root_pos (hf : 0 < f) (hb : 0 < b) : 0 < root f b := by
  unfold root
  positivity

theorem root_pow (hf : 0 < f) (hb : 0 < b) : root f b ^4 = f/b := by
  rw [root,← Real.rpow_mul_natCast (show 0 ≤ f/b by positivity),
    show (1/4:ℝ)*((4:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]

theorem potential_range (hf : 0 < f) (hb : 0 < b) :
    0 ≤ potential f b ∧ potential f b ≤ 1 := by
  have hr := root_pos hf hb
  exact ⟨by unfold potential; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem gamma_bounds (hf : 0 < f) (hb : 0 < b) :
    0 ≤ gamma f b ∧ 16*gamma f b ≤ root f b ∧ 16*gamma f b*root f b ≤ 1 := by
  unfold gamma root
  have hp : 0 < min (f/b) (b/f) := by positivity
  rw [mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0)]
  refine ⟨by positivity,Real.rpow_le_rpow hp.le (min_le_left _ _) (by norm_num),?_⟩
  rw [← Real.mul_rpow hp.le (by positivity)]
  apply Real.rpow_le_one (by positivity) _ (by norm_num)
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ f/b)).trans_eq
    (by field_simp)

theorem gamma_le (hf : 0 < f) (hb : 0 < b) : gamma f b ≤ 1/16 := by
  obtain ⟨h₀,h₁,h₂⟩ := gamma_bounds hf hb
  rcases le_total (root f b) 1 with h|h
  · linarith
  linarith only [h₂,le_mul_of_one_le_right (by positivity : 0 ≤ 16*gamma f b) h]

theorem step (hf : 0 < f) (hg : 0 < g) (hb : 0 < b)
    (hr : 9/5*g ≤ f) : gamma f b ≤ 3*(potential g b-potential f b) := by
  have hy := root_pos hf hb
  have hx := root_pos hg hb
  have hm : root g b ≤ 9/10*root f b := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    rw [root_pow hg hb,mul_pow,root_pow hf hb]
    field_simp
    linarith only [hr,hf]
  obtain ⟨h₀,h₁,h₂⟩ := gamma_bounds hf hb
  have hγ := gamma_le hf hb
  have h₃ := mul_le_mul_of_nonneg_right h₂ hy.le
  have h₄ := mul_le_mul_of_nonneg_right hγ hy.le
  have h₅ := mul_le_mul_of_nonneg_left (show 1+root g b ≤ 1+root f b by linarith only [hm,hy])
    (show 0 ≤ gamma f b * (1+root f b) by positivity)
  unfold potential
  field_simp
  linarith only [h₁,h₃,h₄,h₅,hm,hy]

theorem exponential (he : 0 ≤ e) (he' : e ≤ 1/2) :
    Real.exp (-(2*e)) ≤ 1-e := by
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*e)) (by linarith))
  nlinarith only [he,he']

end Slicing.Paper.Gap
end
end

@[expose] public section

/-! # §9. Maintaining the lower gap through all the early retentions -/
noncomputable section
namespace Slicing.Paper
open Finset RealMove Slicing.Manuscript.Assign
variable {N n k : ℕ} {ι : Type*}

namespace Groups
variable (q : Groups N k ι) {i : ι}

def base (i : ι) := if q.phaseOne i then T N^(1/4:ℝ) else 1

def reserveRatio (i : ι) := (3/4:ℝ)*Real.exp
  (-(6*Gap.potential (q.w i/q.p) (q.base i)) - 2*(q.now:ℝ)/T N^2)

def Reserve (x : RowData n k) : Prop :=
  ∀ i ∈ q.I, ∀ j ∈ (q.G i).rows, q.reserveRatio i * x.target j ≤ |x.ell j|

theorem base_pos (i : ι) : 0 < q.base i := by
  have := q.tp
  unfold base
  split <;> positivity

theorem ratio_pos (i : ι) : 0 < q.reserveRatio i := by unfold reserveRatio; positivity

theorem ratio_high (hi : i ∈ q.I) : q.reserveRatio i ≤ 3/4 := by
  have h₁ := (Gap.potential_range (div_pos (q.weight_pos _ hi) q.pp) (q.base_pos i)).1
  have h₂ : 0 ≤ 2*(q.now:ℝ)/T N^2 := by positivity
  unfold reserveRatio
  exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by linarith))

theorem ratio_low (hi : i ∈ q.I) (ht : (q.now:ℝ) ≤ T N^2) :
    3/4*Real.exp (-8) ≤ q.reserveRatio i := by
  have h₁ := (Gap.potential_range (div_pos (q.weight_pos _ hi) q.pp) (q.base_pos i)).2
  have hp := q.tp
  have h₂ : 2*(q.now:ℝ)/T N^2 ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h₁,h₂])) (by norm_num)

end Groups

namespace Signing
variable {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (a : Advance r) {i : ι} {j : Fin k}

theorem decrease (hi : i ∈ s.q.I) :
    9/5*((u.groups a).w (.inl i)/(u.groups a).p) ≤ s.q.w i/s.q.p := by
  rw [u.groups_price]
  exact s.q.relative_decrease i hi r.keep a.hp

theorem margin_step (hi : i ∈ s.q.I) :
    (u.groups a).reserveRatio (.inl i) ≤
      (1-1/T N^2)*((1-r.gamma i)*s.q.reserveRatio i) := by
  let f := s.q.w i/s.q.p
  let g := (u.groups a).w (.inl i)/(u.groups a).p
  let b := s.q.base i
  have hf : 0 < f := div_pos (s.q.weight_pos _ hi) s.q.pp
  have hg : 0 < g := div_pos ((u.groups a).weight_pos _ ((u.groups_left a).mpr hi))
    (u.groups a).pp
  have hb : 0 < b := s.q.base_pos i
  have h₁ : r.gamma i ≤ 3*(Gap.potential g b-Gap.potential f b) :=
    Gap.step hf hg hb (u.decrease a hi)
  have h₂ : Real.exp (-(2*r.gamma i)) ≤ 1-r.gamma i :=
    Gap.exponential (Gap.gamma_bounds hf hb).1 ((Gap.gamma_le hf hb).trans (by norm_num))
  have hh : 1/T N^2 ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) ((by linarith only [s.q.ht] : 2 ≤ T N).trans
      (le_self_pow₀ s.q.tg (by decide)))
  have h₃ := Gap.exponential (by positivity : 0 ≤ 1/T N^2) hh
  refine le_trans ?_ (mul_le_mul h₃ (mul_le_mul_of_nonneg_right h₂
    (s.q.ratio_pos i).le) (by have := s.q.ratio_pos i; positivity) (by linarith only [hh]))
  change 3/4*Real.exp (-(6*Gap.potential g b)-2*((s.q.now+1:ℕ):ℝ)/T N^2) ≤
    _ * (_ * (3/4*Real.exp (-(6*Gap.potential f b)-2*(s.q.now:ℝ)/T N^2)))
  rw [← mul_assoc,mul_comm _ ((3:ℝ)/4*_ ),mul_assoc,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,Nat.cast_add,Nat.cast_one]
  simp only [div_eq_mul_inv]
  linarith only [h₁]

theorem retained_margin (hi : i ∈ s.q.I) (hj : j ∈ (r.retained i).rows)
    (ho : j ∈ u.ordinary) (he : s.q.now < s.q.lateStart)
    (hprev : s.q.Reserve s.rows) (hδ : |u.delta j/w.g j| ≤ 1/T N^2) :
    (u.groups a).reserveRatio (.inl i)*u.nextTarget j ≤ |u.after j| := by
  have hq := r.retained_iff hi |>.mp hj
  have h₀ := hprev i hi j hq.1
  have hγ : r.gamma i ≤ 1/16 :=
    Gap.gamma_le (div_pos (s.q.weight_pos _ hi) s.q.pp) (s.q.base_pos _)
  have hs : (1-r.gamma i)*|s.rows.ell j| ≤ |w.g j| := by
    rw [← u.score_eq]
    exact le_of_not_gt hq.2.2.1
  have hd := (mul_le_mul_of_nonneg_left h₀
    (by linarith only [hγ] : 0 ≤ 1-r.gamma i)).trans hs
  have ht : 0 < s.rows.target j := (r.rows.eq1 i hi).positive _ hq.1
  rw [u.early_target he ho,r.retain_target hi hj,
    ite_eq_right (fun h => (not_le.mpr he) h.1),u.score_eq]
  rcases max_choice (s.rows.target j) |w.g j| with h|h
  · rw [h]
    have h₁ := mul_le_mul_of_nonneg_right (u.margin_step a hi) ht.le
    have ht' := one_le_pow₀ s.q.tg (n:=2)
    have h₂ := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr
      ((div_le_one (zero_lt_one.trans_le ht')).mpr ht'))
    have h₃ := mul_le_mul_of_nonneg_right (show 1-1/T N^2 ≤ |1+u.delta j/w.g j| by
      linarith only [le_abs_self (1+u.delta j/w.g j),neg_le_abs (u.delta j/w.g j),hδ])
      (abs_nonneg (w.g j))
    rw [u.factorization ho,abs_mul]
    linarith only [h₁,h₂,h₃]
  rw [h]
  exact (mul_le_mul_of_nonneg_right ((u.groups a).ratio_high ((u.groups_left a).mpr hi))
    (abs_nonneg _)).trans (u.success_gap ho)

theorem groupsReserve (h : u.Surviving) (he : s.q.now < s.q.lateStart)
    (hprev : s.q.Reserve s.rows) (hδ : ∀ j ∈ u.ordinary, |u.delta j/w.g j| ≤ 1/T N^2) :
    (u.groups a).Reserve u.restricted := by
  intro i hi j hj
  change _ * (u.nextTarget j/u.ρ j) ≤ |u.after j/u.ρ j|
  rw [abs_div,abs_of_pos (h.1 j),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (h.1 j).le
  cases i
  · obtain ⟨hh,ho⟩ := (u.advanced_left a).mp hj
    exact u.retained_margin a ((u.groups_left a).mp hi) hh ho he hprev (hδ _ ho)
  obtain ⟨hh,ho⟩ := (u.advanced_right a).mp hj
  obtain ⟨_,ht,hg⟩ := u.new_gap ho (r.mem_new.mp hh).1
  exact (mul_le_mul_of_nonneg_right ((u.groups a).ratio_high hi) ht.le).trans hg

theorem upper_after (h : u.Surviving) (he : s.q.now < s.q.lateStart)
    (hj : j ∈ u.ordinary) : |u.restricted.ell j| ≤ 2*u.restricted.target j := by
  have ht : |w.g j| ≤ u.nextTarget j := by
    rw [u.early_target he hj,← u.score_eq,Proposal.target,
      ite_eq_right (show ¬ r.keptOld j from fun h => not_le.mpr he h.1)]
    split
    · exact le_rfl
    exact le_max_right _ _
  have hh := u.success_factor hj
  have hs : |1+u.delta j/w.g j| ≤ 2 := abs_le.mpr ⟨by linarith only [hh],by linarith only [hh]⟩
  change |u.after j/u.ρ j| ≤ 2*(u.nextTarget j/u.ρ j)
  rw [abs_div,abs_of_pos (h.1 j),← mul_div_assoc,u.factorization hj,abs_mul,mul_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul hs ht (abs_nonneg _) (by norm_num)) (h.1 j).le

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §6. Padded coordinates do not move under the optimizer. -/
noncomputable section
namespace Slicing.Paper.EarlyInput
open Finset Slicing.Frame RealMove
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}

theorem off_face (h : EarlyInput s) (w : Move s.data) (P : Height.Params s.data)
    (i : Fin n) (hv : ∀ j, s.d.v j i = 0) (hA : s.d.A (Pi.single i 1) = 0) :
    w.Dstar i = 0 := by
  let y := Function.update w.Dstar i 0
  have hle (j) : |y j| ≤ |w.Dstar j| := by
    by_cases hj : j = i <;> simp [y,hj]
  have hnorm : ‖y‖ ≤ ‖w.Dstar‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
      rw [Real.norm_eq_abs]
      exact (hle j).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w.Dstar j)
  have hr : 0 < s.d.r := P.early_radius
  have hP : radial s.q.B s.d.r 16 2 y ≤ radial s.q.B s.d.r 16 2 w.Dstar := by
    unfold radial
    apply mul_le_mul_of_nonneg_left _ s.q.bn
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    gcongr
  have hlog : logs s.d.test y = logs s.d.test w.Dstar := by
    have hterm j l : s.d.test.normal j l * y l = s.d.test.normal j l * w.Dstar l := by
      by_cases hl : l = i
      · simp [hl,LogData.test,hv]
      simp [y,hl]
    simp only [logs,hterm]
  have hlin : (∑ j, s.d.test.slope j*y j) = ∑ j, s.d.test.slope j*w.Dstar j := by
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj,LogData.test,hA]
    simp [y,hj]
  have h₀ := (h.radialOpt w).maximal y (fun j => (hle j).trans (w.optimum.feasible j))
  rw [objective_eq,objective_eq] at h₀
  change logs s.d.test y - (∑ i, s.d.test.slope i * y i) - 3/2*s.d.test.ap*sqLen y -
      radial s.q.B s.d.r 16 2 y ≤ logs s.d.test w.Dstar - (∑ i, s.d.test.slope i * w.Dstar i) -
      3/2*s.d.test.ap * sqLen w.Dstar - radial s.q.B s.d.r 16 2 w.Dstar at h₀
  rw [hlin,hlog] at h₀
  have hsq : sqLen w.Dstar - sqLen y = (w.Dstar i)^2 := by
    rw [sqLen,sqLen,← sum_sub_distrib,sum_eq_single i]
    · simp [y]
    · intro j _ hj; simp [y,hj]
    simp
  have hp : 0 < s.d.test.ap := mul_pos P.ha s.d.p_pos
  by_contra hn
  have hu : 0 < s.d.test.ap * (sqLen w.Dstar - sqLen y) := by
    rw [hsq]
    exact mul_pos hp (sq_pos_of_ne_zero hn)
  linarith only [h₀,hP,hu]

end Slicing.Paper.EarlyInput
end
end

@[expose] public section

/-! # §6 (33). Small unprotected rows before the first deletion

Use the whole-face covariance on H with the radial strip bound. The
unprotected column inequality at either phase-one run supplies the
diagonal bound for this covariance. -/
noncomputable section
namespace Slicing.Paper
open Finset Slicing.Frame RealMove
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {b : RowWidths N}

namespace EarlyInput

theorem dim (q : Groups N k ι) : 1 ≤ (N:ℝ) := by
  have hN : N ≠ 0 := by
    intro e
    have h := q.hl
    norm_num [e,L] at h
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN

theorem eps_le (he : s.d.ε = 1/(N:ℝ)^10) : s.d.ε ≤ 1/(N:ℝ)^3 := by
  have hN := dim s.q
  rw [he]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hN (by decide))

theorem width {stage : RowStage} (hs : stage = .first ∨ stage = .second)
    (hΛ : Slicing.Paper.price N b.D ≤ s.d.Λ) (hu : b.cu ≤ 1) :
    (b.Wu stage)^2 ≤ s.d.Λ^2*T N := by
  have hp := price_pos (zero_lt_one.trans_le s.q.hl)
    (lt_of_lt_of_le (by norm_num) s.q.ht) b.hd
  have hc := b.hu
  have ht := s.q.tp
  have hm : 0 ≤ b.Wu stage := by
    rcases hs with rfl|rfl <;> rw [RowWidths.Wu] <;> positivity
  have hb : b.Wu stage ≤ b.cu*Slicing.Paper.price N b.D*Real.sqrt (T N) := by
    rcases hs with rfl|rfl
    · rw [RowWidths.Wu]
      exact div_le_self (by positivity) (Real.one_le_sqrt.mpr b.hj)
    rfl
  rw [← Real.sq_sqrt ht.le,← mul_pow]
  exact pow_le_pow_left₀ hm (hb.trans
    (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hp.le hu).trans hΛ)
      (Real.sqrt_nonneg _))) _

theorem diagonals (P : Height.Params s.data) (ht : 82944 ≤ T N)
    (H : Finset (Fin k)) (hH : ∀ i, s.d.p * (∑ j ∈ H, (s.d.v j i)^2) ≤ s.d.Λ^2*T N)
    (i : Fin n) :
    1024 * (∑ j ∈ H, (s.d.v j i)^2) ≤ s.d.p * T N^2 * s.d.r^2 := by
  have hp := s.d.p_pos
  have hl : 0 < s.d.Λ := P.hΛ
  have ht' := s.q.tp
  have hr : s.d.Λ/(9*s.d.p) ≤ s.d.r := by
    change _ ≤ s.data.d.r
    rw [P.hr]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hl.le P.hd) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left ht (show 0 ≤ s.d.Λ^2*T N by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) hr 2) (by positivity : 0 ≤ s.d.p*T N^2))
  field_simp
  linarith only [hH i,h₁]

variable (h : EarlyInput s) (w : Move s.data) (P : Height.Params s.data)
include h

theorem eq33 (e : s.q.Exceptions s.rows) (hs : P.scheduled)
    (ha : 1/P.α ≤ T N) (ht : 82944 ≤ T N)
    (hprice : T N^7*Real.sqrt s.d.p ≤ (N:ℝ)^3) (he : s.d.ε = 1/(N:ℝ)^10)
    (hu : ∀ j ∈ e.unprotected, ∑ i, (s.d.v j i)^2 = 1)
    (hc : ∀ i, s.d.p*(∑ j ∈ e.unprotected, (s.d.v j i)^2) ≤ s.d.Λ^2*T N) :
    ((e.unprotected.filter fun j => |w.g j| < 1/(T N^7*Real.sqrt s.d.p)).card:ℝ)
      ≤ 659456*s.q.B/T N^4 := by
  have hp := s.d.p_pos
  have ht' := s.q.tp
  have ht₀ : s.data.d.T = T N := s.hT
  have hcap : (s.d.r/T N^2)^2 ≤ s.d.Γ/s.d.p^2 := by
    rw [← ht₀]
    exact P.cap_lower hs (ht₀.symm ▸ ha)
  apply unprotected_small (h.radialOpt w) s.q.ht P.early_radius P.early_ap.1 P.early_ap.2
    hp s.q.bn (h.delta w) (h.eq22 w P).2.2 hcap
  · exact fun j hj => hu j (mem_filter.mp hj).1
  · intro j hj
    have h₁ := (mem_filter.mp hj).2.le
    have h₂ := (eps_le he).trans (one_div_le_one_div_of_le (by positivity) hprice)
    change (s.d.ell j + s.d.v j ⬝ᵥ w.Dstar)^2 + s.d.ε^2 ≤ 2*(1/(s.d.p*T N^14))
    rw [← (show w.g j = s.d.ell j + s.d.v j ⬝ᵥ w.Dstar from w.g_eq j)]
    have hg := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs] at hg
    have h₃ : (1/(T N^7*Real.sqrt s.d.p))^2 = 1/(s.d.p*T N^14) := by
      rw [div_pow,mul_pow,Real.sq_sqrt hp.le]
      ring
    rw [← h₃,two_mul]
    exact add_le_add hg (pow_le_pow_left₀ s.d.eps_pos.le h₂ 2)
  · refine diagonals P ht _ (fun i => ?_)
    exact (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)) hp.le).trans (hc i)

end EarlyInput
end Slicing.Paper
end
end

@[expose] public section

/-! # §6. Recovering the absolute floor before constructing the proposal

The target classes are covered by (1) and protection. The remaining
unprotected rows use the phase-one cutoff or the last test of (31). -/
noncomputable section
namespace Slicing.Paper.EarlyInput
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {C d : ℝ} {r : Proposal s.q s.rows} {j : Fin k}

def weights (s : MaxInput N n k ι) := s.q.earlyBound+15*s.q.p*s.q.mStar

theorem weight_ge (s : MaxInput N n k ι) : s.q.p ≤ weights s := by
  have hp := s.q.pp
  have ht := s.q.tp
  have hb := le_mul_of_one_le_right hp.le s.q.star_ge
  have he : 0 ≤ s.q.earlyBound := by unfold Groups.earlyBound; positivity
  unfold weights
  linarith only [hb,he,hp]

theorem weight_le (h : EarlyInput s) (i : ι) (hi : i ∈ s.q.I) : s.q.w i ≤ weights s := by
  have ht := s.q.tp
  have hp := s.q.pp
  have hm := zero_lt_one.trans_le s.q.star_ge
  cases h₀ : s.q.phaseOne i
  · have he : i ∈ s.q.eligible := mem_filter.mpr ⟨hi,Or.inl h₀⟩
    have ht := s.q.total_weights (singleton_subset_iff.mpr he : {i} ⊆ s.q.eligible)
    rw [sum_singleton] at ht
    exact ht.trans (le_add_of_nonneg_left (by unfold Groups.earlyBound; positivity))
  have he := s.q.one_early h.before.le
  refine (single_le_sum (f:=fun i => s.q.w i) (fun i hi =>
    (s.q.weight_pos _ (mem_filter.mp hi).1).le) (mem_filter.mpr ⟨hi,h₀⟩)).trans
      (he.trans (le_add_of_nonneg_right (by positivity)))

theorem target_lower (h : EarlyInput s) (e : s.q.Exceptions s.rows)
    (rows : s.q.Rows s.rows s.c₁ C d) (hC : 1 ≤ C)
    (hj : j ∈ s.q.ordinary ∪ e.prot) :
    1/Real.sqrt (weights s) ≤ C*s.target j := by
  rcases mem_union.mp hj with hj|hj
  · obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
    exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (s.q.weight_pos i hi))
      (Real.sqrt_le_sqrt (h.weight_le i hi))).trans ((rows.eq1 i hi).target j hj)
  exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr s.q.pp) (Real.sqrt_le_sqrt
    (weight_ge s))).trans ((e.protect j hj).1.trans
      (le_mul_of_one_le_left (e.prot_pos hj).le hC))

theorem assigned_score (h : EarlyInput s) (e : s.q.Exceptions s.rows)
    (rows : s.q.Rows s.rows s.c₁ C d) (hC : 1 ≤ C)
    (hw : 4*s.q.mStar * Real.sqrt (weights s)*C ≤ min s.c₁ 1*(N:ℝ)^3)
    (hj : j ∈ s.q.ordinary ∪ e.prot) :
    4*s.q.mStar*(1/(N:ℝ)^3) ≤ |s.d.ell j| := by
  have hc := rows.constants.2
  have hm := lt_min rows.constants.1 zero_lt_one
  have hn := zero_lt_one.trans_le (dim s.q)
  have hp := Real.sqrt_pos.mpr (s.q.pp.trans_le (weight_ge s))
  have h₁ := h.target_lower e rows hC hj
  have h₂ : 4*s.q.mStar*(1/(N:ℝ)^3) ≤ min s.c₁ 1 * (1/Real.sqrt (weights s))/C := by
    field_simp
    linarith only [hw]
  have h₃ : min s.c₁ 1 * (1/Real.sqrt (weights s))/C ≤ min s.c₁ 1 * s.target j :=
    (div_le_iff₀ hc).mpr ((mul_le_mul_of_nonneg_left h₁ hm.le).trans_eq (by ring))
  exact (h₂.trans h₃).trans (e.target_on rows hj).2

def steep (w : Move s.data) (e : s.q.Exceptions s.rows) :=
  (s.q.ordinary ∪ e.prot).filter fun j =>
    w.fall (s.q.ordinary ∪ e.prot) j ∧ s.q.mStar ≤ w.Z j

theorem assigned_floor (e : s.q.Exceptions s.rows)
    (he : s.d.ε = 1/(N:ℝ)^10) (hj : j ∈ s.q.ordinary ∪ e.prot)
    (h₀ : 4*s.q.mStar*(1/(N:ℝ)^3) ≤ |s.d.ell j|) (hs : j ∉ steep w e) :
    1/(N:ℝ)^3 ≤ |w.g j| := by
  by_contra! h
  have hp := s.d.eps_pos
  have hn := eps_le he
  have hm := s.q.star_ge
  have hm' := le_mul_of_one_le_left (hp.le.trans hn) hm
  have hf : w.fall (s.q.ordinary ∪ e.prot) j :=
    ⟨hj,show |w.g j| < |s.d.ell j|/2 by linarith only [h₀,h,hm',hp,hn]⟩
  have hsmall : Real.sqrt ((w.g j)^2+s.d.ε^2) ≤ 2*(1/(N:ℝ)^3) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have hh := pow_le_pow_left₀ (abs_nonneg _) h.le 2
    rw [sq_abs] at hh
    linarith only [hh,pow_le_pow_left₀ hp.le hn 2,sq_nonneg (1/(N:ℝ)^3)]
  have htri : |s.d.ell j| ≤ |w.g j| + |s.d.v j ⬝ᵥ w.Dstar| := by
    rw [show w.g j = s.d.ell j + s.d.v j ⬝ᵥ w.Dstar from w.g_eq j]
    simpa only [add_sub_cancel_right] using (abs_sub (s.d.ell j + s.d.v j ⬝ᵥ w.Dstar) (s.d.v j ⬝ᵥ w.Dstar))
  apply hs
  refine mem_filter.mpr ⟨hj,hf,?_⟩
  change s.q.mStar ≤ |s.d.v j ⬝ᵥ w.Dstar|/Real.sqrt ((w.g j)^2+s.d.ε^2)
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hsmall (zero_le_one.trans hm),htri,h,h₀,hm',hp,hn]

end Slicing.Paper.EarlyInput
end
end

@[expose] public section

/-! # §6. The simultaneous early proposal, including its mark set -/
noncomputable section
namespace Slicing.Paper.EarlyInput
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {C d : ℝ} {r : Proposal s.q s.rows} {j : Fin k}
  {P : Height.Params s.data} {one last : Bool}

def marks (w : Move s.data) (e : s.q.Exceptions s.rows) (r : Proposal s.q s.rows) :=
  e.deferred ∪ r.I s.q.mStar ∪ steep w e ∪
    (if r.phaseOne then e.unprotected.filter fun j => |w.g j| < 1/(T N^7*Real.sqrt s.d.p)
    else e.unprotected.filter fun j => (∑ i ∈ r.F₁, s.d.v j i^2) < 1/4)

structure Price (s : MaxInput N n k ι) (C : ℝ) : Prop where
  eps : s.d.ε = 1/(N:ℝ)^10
  raw : T N^7*Real.sqrt s.d.p ≤ (N:ℝ)^3
  last : 8*(C*s.q.p*s.q.mStar) ≤ (N:ℝ)^6
  target : 4*s.q.mStar * Real.sqrt (weights s)*C ≤ min s.c₁ 1*(N:ℝ)^3

theorem floor (h : EarlyInput s) (e : s.q.Exceptions s.rows)
    (a : Levels w P one last C d r) (hC : 1 ≤ C) (hp : Price s C)
    (hj : j ∉ marks w e r) :
    1/(N:ℝ)^3 ≤ |s.rows.g r.Dstar j| := by
  rw [show s.rows.g r.Dstar j = w.g j by rw [a.move,w.g_eq]; rfl]
  rw [marks,mem_union,mem_union,mem_union] at hj
  have hmem : j ∈ (s.q.ordinary ∪ e.prot) ∪ (e.deferred ∪ e.unprotected) := by
    rw [union_assoc,e.partition]
    exact mem_univ _
  rcases mem_union.mp hmem with has|hu
  · have hr := r.rows
    rw [a.lower,a.upper] at hr
    exact assigned_floor e hp.eps has (h.assigned_score e hr hC hp.target has)
      (fun hs => hj (.inl (.inr hs)))
  have hraw := (mem_union.mp hu).resolve_left (fun hd => hj (.inl (.inl (.inl hd))))
  cases hph : r.phaseOne with
  | true =>
    rw [hph,ite_eq_left rfl] at hj
    have ht := s.q.tp
    have h₀ := s.d.p_pos
    exact (one_div_le_one_div_of_le (by positivity) hp.raw).trans
      (le_of_not_gt fun hh => hj (.inr (mem_filter.mpr ⟨hraw,hh⟩)))
  | false =>
    rw [hph,ite_eq_right (by decide)] at hj
    exact (FallMoments.floor a.move hph hp.eps (fun hi => hj (.inl (.inl (.inr hi))))
      (le_of_not_gt fun hh => hj (.inr (mem_filter.mpr ⟨hraw,hh⟩)))
      (by rw [a.upper]; exact hp.last)).2

theorem proposal (h : EarlyInput s) (w : Move s.data) (P : Height.Params s.data)
    (e : s.q.Exceptions s.rows) (hc : P.cR ≤ 1/324) (one last : Bool)
    (hp : Price s C) (hC : 671088640 ≤ C) (hrows : s.q.Rows s.rows s.c₁ C d) :
    ∃ r : Proposal s.q s.rows, Levels w P one last C d r ∧ r.X = marks w e r := by
  obtain ⟨r,a⟩ := h.eq31 w P hc one last hp.eps hC hrows
  have hs : r.I s.q.mStar ⊆ marks w e r :=
    subset_union_right.trans (subset_union_left.trans subset_union_left)
  let r' : Proposal s.q s.rows := { r with
    X := marks w e r
    endpoint := hs
    floor := fun _ hj => h.floor e a (by linarith only [hC]) hp hj }
  exact ⟨r',⟨a.move,a.phase,a.restart,a.rad,a.upper,a.lower,a.factor,a.sub,a.tight,a.first,a.count,a.tangent⟩,rfl⟩

end Slicing.Paper.EarlyInput
end
end

@[expose] public section

/-! # §6. Deducing the score thresholds from the early price range -/
noncomputable section
namespace Slicing.Paper.EarlyInput
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {C : ℝ}

theorem star (h : s.q.throughPlateau = true) : s.q.mStar ≤ T N^5 := by
  have ht := s.q.tp
  rw [Groups.mStar,ite_eq_left h]
  exact (mul_le_mul_of_nonneg_right s.q.hm' (by positivity : 0 ≤ T N^4)).trans_eq (by ring)

theorem weight_upper (h : s.q.throughPlateau = true) (hp : s.d.p ≤ (N:ℝ)^2) :
    Real.sqrt (weights s) ≤ 5*(N:ℝ)*T N^4 := by
  have ht := s.q.tp
  have hp' : s.q.p ≤ (N:ℝ)^2 := s.hp.symm.trans_le hp
  have hM := zero_lt_one.trans_le s.q.hm
  have hq := s.q.pp
  have hm := zero_lt_one.trans_le s.q.star_ge
  have hh : T N^(11/2:ℝ) ≤ T N^6 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le s.q.tg (by norm_num)
  have he : s.q.earlyBound ≤ 9*T N^2*(N:ℝ)^2*T N^6 := by
    unfold Groups.earlyBound
    gcongr
    exact s.q.hm'
  have hv := mul_le_mul (mul_le_mul_of_nonneg_left hp' (by norm_num : (0:ℝ) ≤ 15))
    ((star h).trans (pow_le_pow_right₀ s.q.tg (by decide : 5 ≤ 8))) hm.le (by positivity)
  apply Real.sqrt_le_iff.mpr
  unfold weights
  exact ⟨by positivity,by linarith only [he,hv,show 0 ≤ (N:ℝ)^2*T N^8 by positivity]⟩

theorem price (h : s.q.throughPlateau = true) (hp : s.d.p ≤ (N:ℝ)^2)
    (he : s.d.ε = 1/(N:ℝ)^10) (hC : C ≤ T N) (hc : 0 < C)
    (hc₁ : 0 < s.c₁) (hc₁' : 1/s.c₁ ≤ T N) : Price s C := by
  have ht := s.q.tp
  have hT := s.q.tg
  have hn := dim s.q
  have hN := zero_lt_one.trans_le hn
  have hL : 4*T N ≤ L N := by
    have h₀ : 4 ≤ T N^2 := (by linarith only [s.q.ht] : 4 ≤ T N).trans
      (le_self_pow₀ hT (by decide))
    exact (mul_le_mul_of_nonneg_right h₀ ht.le).trans
      ((show T N^2*T N = T N^3 by ring).trans_le s.q.hcube)
  have h₁₂ : T N^12 ≤ (N:ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) hN,Real.log_pow]
    change (↑(12:ℕ):ℝ)*Real.log (T N) ≤ L N
    have h₁ : Real.log (T N) ≤ T N/3 := by
      have h₀ := Real.log_le_sub_one_of_pos (by positivity : 0 < T N/4)
      rw [Real.log_div ht.ne' (by norm_num)] at h₀
      linarith only [h₀,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),s.q.ht]
    norm_num
    linarith only [h₁,hL]
  refine ⟨he,?_,?_,?_⟩
  · have h₇ := (pow_le_pow_right₀ hT (by decide : 7 ≤ 12)).trans h₁₂
    exact (mul_le_mul h₇ (Real.sqrt_le_iff.mpr ⟨hN.le,hp⟩)
      (Real.sqrt_nonneg _) hN.le).trans
      ((show (N:ℝ)*N = (N:ℝ)^2 by ring).trans_le (pow_le_pow_right₀ hn (by decide)))
  · have hb : 8*(C*s.q.p*s.q.mStar) ≤ T N*(T N*(N:ℝ)^2*T N^5) := by
      have := s.q.pp
      have := zero_lt_one.trans_le s.q.star_ge
      have := star h
      have := s.hp.symm.trans_le hp
      gcongr
      linarith only [s.q.ht]
    have h₇ := (pow_le_pow_right₀ hT (by decide : 7 ≤ 12)).trans h₁₂
    have h₂ := mul_le_mul_of_nonneg_right h₇ (sq_nonneg (N:ℝ))
    exact hb.trans ((show T N*(T N*(N:ℝ)^2*T N^5) ≤ (N:ℝ)^3 by linarith only [h₂]).trans
      (pow_le_pow_right₀ hn (by decide)))
  have hmin : 1/T N ≤ min s.c₁ 1 :=
    le_min ((div_le_iff₀ ht).mpr ((div_le_iff₀' hc₁).mp hc₁')) ((div_le_one ht).mpr hT)
  have h₁ : 4*s.q.mStar*Real.sqrt (weights s)*C ≤ 4*T N^5*(5*(N:ℝ)*T N^4)*T N := by
    have := star h
    have := weight_upper h hp
    have := zero_lt_one.trans_le s.q.star_ge
    gcongr
  refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hmin (by positivity)))
  have h₀ : 20*T N^11 ≤ (N:ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [s.q.ht] : 20 ≤ T N)
      (by positivity : 0 ≤ T N^11)).trans ((show T N*T N^11 = T N^12 by ring).trans_le h₁₂)
  field_simp
  linarith only [h₀,le_self_pow₀ hn (by decide : 2 ≠ 0)]

end Slicing.Paper.EarlyInput
end
end

@[expose] public section

/-! # §6 (32). The increment from a fixed positive radius to 1

For 0 < t ≤ 1 the increment H(1)−H(t) is at most t⁻² times the
sum of the leverage ratios with rank-one covariance D* D*ᵀ.
This uses (3) and avoids averaging singular boundary logarithms. -/
noncomputable section
namespace Slicing.Paper.Radial
open Finset Matrix Slicing.RealMove Slicing.Frame
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {C d t : ℝ}

def H (w : Move s.data) := Hline s.d.test w.Dstar w.Dstar

theorem H_nonneg (w : Move s.data) (t : ℝ) : 0 ≤ H w t := Hline_nonneg _ _ _ _
theorem H_mono (w : Move s.data) {t t' : ℝ} (ht : |t| ≤ t') :
    H w t ≤ H w t' := Hline_mono _ _ _ ht

theorem H_eq (w : Move s.data) (t : ℝ) :
    H w t = ∑ j, Real.log (1+t^2*(w.Z j)^2) := by
  unfold H Hline
  refine sum_congr rfl fun j hj => ?_
  have he := s.d.eps_pos
  have hg : eval s.d.test w.Dstar j = w.g j := by rw [w.g_eq]; rfl
  rw [regular,hg,Move.Z,div_pow,sq_abs,Real.sq_sqrt (by
    change 0 ≤ (w.g j)^2+s.d.ε^2; positivity),mul_pow,← mul_div_assoc]
  rfl

theorem H_smul (w : Move s.data) (t r : ℝ) :
    Hline s.d.test w.Dstar (t • w.Dstar) r = H w (r*t) := by
  simp only [H,Hline,resp_smul,mul_assoc]

theorem H_inv (w : Move s.data) (u : ℝ) :
    (∑ j, Real.log (1+(w.Z j)^2/u^2)) = H w (1/u) := by
  rw [H_eq]
  exact sum_congr rfl fun _ _ => by rw [div_pow,one_pow,one_div,inv_mul_eq_div]

private theorem increment {x : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (ht' : t ≤ 1) :
    Real.log (1+x) - Real.log (1+t^2*x) ≤ 1/t^2*(x/(1+x)) := by
  have h₂ := pow_le_pow_left₀ ht.le ht' 2
  rw [← Real.log_div (by positivity) (by positivity)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one (by positivity)]
  calc
    _ ≤ x/(1+t^2*x) := div_le_div_of_nonneg_right (by linarith only [mul_nonneg (sq_nonneg t) hx]) (by positivity)
    _ ≤ x/(t^2*(1+x)) := div_le_div_of_nonneg_left hx (by positivity) (by linarith only [h₂])
    _ = _ := by field_simp

theorem V_bounds (w : Move s.data) (ha : 0 ≤ s.d.a) :
    0 ≤ w.V ∧ s.q.B ≤ w.V ∧ w.E ≤ w.V := by
  have h : s.q.B+w.E ≤ w.V := le_add_of_nonneg_right
    (div_nonneg w.star_nn (show 0 ≤ s.data.d.a from ha))
  exact ⟨(add_nonneg s.q.bn w.energy_nn).trans h,
    (le_add_of_nonneg_right w.energy_nn).trans h,(le_add_of_nonneg_left s.q.bn).trans h⟩


theorem inc_bound (h : s.q.Rows s.rows s.c₁ C d) (he : (s.d.E.card:ℝ) ≤ s.q.B)
    (ha : 0 ≤ s.d.a) (hd : 0 ≤ d) (ht : 0 < t) (ht' : t ≤ 1) :
    H w 1 - H w t ≤ 1/t^2*((1+C+6*C*d)*w.V) := by
  let S := moment (fun _ : Unit => (1:ℝ)) (fun _ => w.Dstar)
  have hs : S.PosSemidef := moment_psd (fun _ => zero_le_one) _
  have hq (j) : quad S (s.d.v j) = (s.d.v j ⬝ᵥ w.Dstar)^2 := by simp [S,moment_quad]
  have htr : s.d.p*S.trace = w.E := by
    change _ = s.d.p * ∑ i, w.Dstar i ^ 2
    simp [S,Matrix.trace,moment_diag]
  have hh := s.rho_sum_sharp w 0 h he hs
  simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero,mul_zero,add_zero,htr] at hh
  have hC := h.constants.2
  obtain ⟨_,hb,hv⟩ := V_bounds w ha
  have hρ : (∑ j, s.rho w 0 S j) ≤ (1+C+6*C*d)*w.V := by
    linarith only [hh,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+C),
      mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ C*d)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hρ (by positivity : 0 ≤ 1/t^2))
  rw [H_eq,H_eq,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [one_pow,one_mul]
  refine (increment (sq_nonneg (w.Z j)) ht ht').trans_eq ?_
  have hp := s.d.eps_pos
  have hg : 0 < (w.g j)^2+s.d.ε^2 := by positivity
  rw [MaxInput.rho,hq,dotProduct_zero,add_zero]
  congr 1
  change (|(s.d.v j ⬝ᵥ w.Dstar)| / Real.sqrt ((w.g j)^2+s.d.ε^2))^2 /
    (1+(|(s.d.v j ⬝ᵥ w.Dstar)| / Real.sqrt ((w.g j)^2+s.d.ε^2))^2) = _
  rw [div_pow,sq_abs,Real.sq_sqrt hg.le,one_add_div hg.ne',div_div_div_cancel_right₀ hg.ne']

end Slicing.Paper.Radial
end
end

@[expose] public section

/-! # §6 (32). Rank-one comparison in the large radial penalty case. -/
noncomputable section
namespace Slicing.Paper.Radial
open Finset Matrix Slicing.RealMove Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {C d γ t u : ℝ} {gap : (Fin n → ℝ) → Cov n → ℝ}

structure Compare (w : Move s.data) (γ : ℝ) (gap : (Fin n → ℝ) → Cov n → ℝ) : Prop where
  test : w.Eq23 γ gap
  gap_nn : ∀ Y S, s.data.d.allowed Y S → 0 ≤ gap Y S
  gamma : γ ≤ s.q.B
  hcp : 0 ≤ s.cp
  ha : 0 ≤ s.d.a
  small : smallCoeff s*T N ≤ 1/(2*(1+8*Real.pi))

namespace Compare
variable (h : Compare w γ gap)
include h

omit h in
theorem P_nn (w : Move s.data) : 0 ≤ s.data.P w.Dstar := by
  have hb : 0 ≤ s.data.B := s.q.bn
  unfold MoveData.P
  split <;> positivity

theorem pi_bound : s.Pi (s.x+w.Dstar) ≤ s.q.B := by
  have h₁ := (w.energy_penalties h.test).trans h.gamma
  change 1/2*s.d.a*w.E + s.data.P w.Dstar + s.Phi (s.x+w.Dstar) +
    s.Pi (s.x+w.Dstar) + gap w.Dstar 0 ≤ s.q.B at h₁
  linarith only [h₁,P_nn w,s.Phi_nn (s.x+w.Dstar),h.gap_nn _ _ w.allowed_Dstar,
    mul_nonneg h.ha w.energy_nn]


theorem rank_upper (hcap : ∀ i, t^2*(w.Dstar i)^2 ≤ s.d.Γ/s.d.p^2) :
    H w t ≤ s.q.B + t^2*w.E := by
  let S := moment (fun _ : Unit => t^2) (fun _ => w.Dstar)
  have hs : S.PosSemidef := moment_psd (fun _ => sq_nonneg t) _
  have hq (j) : quad S (s.d.v j) = t^2*(s.d.v j ⬝ᵥ w.Dstar)^2 := by simp [S,moment_quad]
  have htr : s.d.p*S.trace = t^2*w.E := by
    change _ = t^2*(s.d.p * ∑ i, w.Dstar i ^ 2)
    simp only [Matrix.trace,S,Matrix.diag_apply,moment_diag,Fintype.sum_unique,← mul_sum]
    ring
  have had : s.data.d.allowed w.Dstar S :=
    ⟨w.feasible,hs,fun i => by simp only [S,moment_diag,Fintype.sum_unique]; exact hcap i⟩
  have hsum : s.d.Fx w.Dstar S - s.d.Fx w.Dstar 0 = H w t := by
    rw [LogData.Fx,LogData.Fx,← sum_sub_distrib,H_eq]
    refine sum_congr rfl fun j _ => ?_
    have he := s.d.eps_pos
    have hg : s.d.ell j+s.d.v j ⬝ᵥ w.Dstar = w.g j := (w.g_eq j).symm
    have hz : quad (0 : Cov n) (s.d.v j) = 0 := by simp [quad]
    rw [hq,hz,hg,add_zero,← Real.log_div (by positivity) (by positivity)]
    change _ = Real.log (1+t^2*(|(s.d.v j ⬝ᵥ w.Dstar)| / Real.sqrt ((w.g j)^2+s.d.ε^2))^2)
    rw [div_pow,sq_abs,Real.sq_sqrt (by positivity),← mul_div_assoc,one_add_div (by positivity)]
    ring_nf


  have hh := h.test _ _ had
  rw [Move.Astar,MoveData.objective] at hh
  change s.d.Fx w.Dstar S - s.d.A w.Dstar -
    3/2*s.d.a*s.d.p*(∑ i, w.Dstar i^2) ≤
    s.d.Fx w.Dstar 0 - s.d.A w.Dstar - 3/2*s.d.a*s.d.p*(∑ i, w.Dstar i^2) -
    s.data.P w.Dstar - s.Phi (s.x+w.Dstar) - s.Pi (s.x+w.Dstar) + s.d.p*S.trace +
    γ - 1/2*s.d.a*s.d.p*(∑ i,w.Dstar i^2) - gap w.Dstar S at hh
  linarith only [hh,htr,hsum,h.gamma,P_nn w,s.Phi_nn (s.x+w.Dstar),
    s.Pi_nn h.ha h.hcp (s.x+w.Dstar),h.gap_nn _ _ had,
    mul_nonneg (mul_nonneg h.ha s.d.p_pos.le) (sum_nonneg (s:=univ)
      (fun i _ => sq_nonneg (w.Dstar i)))]

end Compare


def rankRadius (P : Height.Params s.data) := Real.sqrt (min 1 P.cR)/1000/T N

theorem radius_bounds (P : Height.Params s.data) :
    0 < rankRadius P ∧ rankRadius P ≤ 1/T N/1000 := by
  have ht := s.q.tp
  have hp := P.hR
  have hh := Real.sqrt_le_sqrt (min_le_left 1 P.cR)
  rw [Real.sqrt_one] at hh
  exact ⟨by unfold rankRadius; positivity,(div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    hh (by norm_num : (0:ℝ) ≤ 1000)) ht.le).trans_eq (by ring)⟩

theorem radius_cap (w : Move s.data) (P : Height.Params s.data) (hs : P.scheduled)
    (i : Fin n) : (rankRadius P)^2*(w.Dstar i)^2 ≤ s.d.Γ/s.d.p^2 := by
  have ht := s.q.tp
  have hp := s.d.p_pos
  have hc := P.hR
  have hg : 0 < s.d.Γ := P.Γ_pos
  have hr : s.d.r = P.drad*s.d.Λ/(9*s.d.p) := P.hr
  have hD : |w.Dstar i| ≤ s.d.r := w.optimum.feasible i
  have hi := pow_le_pow_left₀ (abs_nonneg _) hD 2
  rw [sq_abs,hr] at hi
  have hΓ : P.cR*P.drad^2*s.d.Λ^2 ≤ (T N)^2*s.d.Γ := by
    rcases hs with ⟨hΓ,hd⟩|⟨_,hd⟩
    · change s.d.Γ = P.cR*s.d.Λ^2 at hΓ
      change P.drad ≤ s.d.T at hd
      rw [s.hT] at hd
      rw [hΓ]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ P.drad_pos.le hd 2) hc.le) (sq_nonneg _)).trans_eq (by ring)
    · rw [hd,one_pow,mul_one,← s.hT]
      exact P.Γ_scaled
  refine (mul_le_mul_of_nonneg_left hi (sq_nonneg (rankRadius P))).trans ?_
  rw [rankRadius,div_pow,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (min_le_right 1 P.cR)
    (by positivity : 0 ≤ P.drad^2*s.d.Λ^2),hΓ,show 0 ≤ (T N)^2*s.d.Γ by positivity]


theorem radius_budget (P : Height.Params s.data) (hV : 0 ≤ w.V)
    (h : T N^2*s.q.B ≤ 10^9*w.V) :
    s.q.B ≤ 10^15*(1+1/P.cR)*w.V*(rankRadius P)^2 := by
  have ht := s.q.tp
  have hc := P.hR
  have h₀ : 1 ≤ (1+1/P.cR)*min 1 P.cR := by
    rcases min_choice 1 P.cR with h|h
    · rw [h,mul_one]; exact le_add_of_nonneg_right (by positivity)
    rw [h,add_mul,one_div,inv_mul_cancel₀ hc.ne']
    exact le_add_of_nonneg_left (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos ht 2)
  refine h.trans ?_
  rw [rankRadius,div_pow,div_pow,Real.sq_sqrt (by positivity)]
  refine (le_mul_of_one_le_right (by positivity : 0 ≤ (10:ℝ)^9*w.V) h₀).trans_eq ?_
  field_simp
  ring

theorem H_scale (w : Move s.data) (ht : 0 < t) (hu : t ≤ u) :
    t^2*H w u ≤ u^2*H w t := by
  have hu' := ht.trans_le hu
  have hq : t^2/u^2 ≤ 1 := (div_le_one (sq_pos_of_pos hu')).mpr
    (pow_le_pow_left₀ ht.le hu 2)
  rw [H_eq,H_eq,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 0 < 1+u^2*(w.Z j)^2 by positivity) (show (0:ℝ) < 1 by norm_num)
    (show 0 ≤ t^2/u^2 by positivity) (sub_nonneg.mpr hq) (show t^2/u^2+(1-t^2/u^2) = 1 by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero,mul_one,
    show t^2/u^2*(1+u^2*(w.Z j)^2)+(1-t^2/u^2) = 1+t^2*(w.Z j)^2 by field_simp; ring] at h
  rwa [div_mul_eq_mul_div,div_le_iff₀' (by positivity)] at h

end Slicing.Paper.Radial
end
end

@[expose] public section

/-! # §6 (32). Applying (29) at the radial scale and absorbing H(1). -/
noncomputable section
namespace Slicing.Paper.Radial
open Finset Matrix Slicing.RealMove Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {C d γ t u R m : ℝ} {gap : (Fin n → ℝ) → Cov n → ℝ}

def Curvature (w : Move s.data) (R : ℝ) :=
  ∀ t : ℝ, |t| ≤ R →
    s.data.P ((1+t) • w.Dstar) + s.data.P ((1-t) • w.Dstar) -
    2*s.data.P w.Dstar ≤ 10^9*w.V*t^2

namespace Compare
variable (h : Compare w γ gap)
include h

theorem shrink (hrows : s.q.Rows s.rows s.c₁ C d) (h22 : w.Eq22)
    (ha : s.d.a ≤ 1) (hR : 0 < R) (hR' : R ≤ 1/1000) (hP : Curvature w R)
    (hm : 1 ≤ m) (hm' : m ≤ L N^3) :
    H w (R/m) ≤ 4*(6*H w R + (10^9+3)*w.V*R^2 + 2*s.q.B)/m := by
  let t := R/m
  have hmp := zero_lt_one.trans_le hm
  have hV := (V_bounds w h.ha).1
  have ht : 0 < t := by unfold t; positivity
  have hmt : m*t = R := mul_div_cancel₀ _ hmp.ne'
  have scale (r : ℝ) (hr : |r| ≤ m) : |r*t| ≤ R := by
    rw [abs_mul,abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_right hr ht.le).trans_eq hmt


  have hf (r : ℝ) (hr : |r| ≤ m) : ‖w.Dstar+r • t • w.Dstar‖ ≤ s.d.r := by
    have hh := scale _ hr
    have hd : ‖w.Dstar‖ ≤ 7*s.d.r/8 := h22.2.2
    rw [smul_smul,show w.Dstar + (r*t) • w.Dstar = (1+r*t) • w.Dstar by rw [add_smul,one_smul],
      norm_smul,Real.norm_eq_abs]
    have hl : |1+r*t| ≤ 8/7 := abs_le.mpr (by
      constructor <;> linarith only [hR',(abs_le.mp hh).1,(abs_le.mp hh).2])
    exact (mul_le_mul hl hd (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  let Q := 10^9*w.V*t^2
  have hq : 0 ≤ Q := by unfold Q; positivity
  have hP' (r : ℝ) (hr : |r| ≤ m) :
      s.data.P (w.Dstar+r • t • w.Dstar) + s.data.P (w.Dstar-r • t • w.Dstar) -
        2*s.data.P w.Dstar ≤ Q*r^2 := by
    rw [smul_smul,show w.Dstar + (r*t) • w.Dstar = (1+r*t) • w.Dstar by rw [add_smul,one_smul],
      show w.Dstar - (r*t) • w.Dstar = (1-r*t) • w.Dstar by rw [sub_smul,one_smul]]
    exact (hP _ (scale _ hr)).trans_eq (by unfold Q; ring)


  have hh := actual hrows h.ha h.hcp h.small hm hm' hf hq hP'
  rw [H_smul,H_smul,one_mul,hmt] at hh
  refine hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (by norm_num : (0:ℝ) ≤ 4)) hmp.le)
  have hE : s.d.a*w.E ≤ w.V :=
    (mul_le_of_le_one_left w.energy_nn ha).trans (V_bounds w h.ha).2.2
  have hs : 3*s.d.test.ap*m^2*sqLen (t • w.Dstar) = 3*(s.d.a*w.E)*R^2 := by
    rw [← hmt,show sqLen (t • w.Dstar) = t^2*sqLen w.Dstar by simp [sqLen,mul_pow,mul_sum]]
    change 3*(s.d.a*s.d.p)*m^2*(t^2*sqLen w.Dstar) = 3*(s.d.a*(s.d.p*sqLen w.Dstar))*(m*t)^2
    ring
  rw [hs,show Q*m^2 = 10^9*w.V*R^2 by rw [← hmt]; unfold Q; ring]
  linarith only [h.pi_bound,mul_le_mul_of_nonneg_right hE (sq_nonneg R)]


def priceFactor (C d cR : ℝ) := 10^20*(1+C+C*d+1/cR)

omit h in
theorem priceFactor_ge {cR : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (hr : 0 < cR) :
    10^20 ≤ priceFactor C d cR := by
  unfold priceFactor
  linarith only [hC,mul_nonneg hC hd, one_div_pos.mpr hr]

theorem fixed_radius (hrows : s.q.Rows s.rows s.c₁ C d) (h22 : w.Eq22)
    (ha : s.d.a ≤ 1) (hP : Curvature w (1/1000))
    (he : (s.d.E.card:ℝ) ≤ s.q.B) (hd : 0 ≤ d) {cR : ℝ} (hr : 0 < cR) :
    H w (1/1000) ≤ priceFactor C d cR*w.V*(1/1000)^2 ∧
    s.q.B ≤ priceFactor C d cR*w.V*(1/1000)^2 := by
  have hL : (100:ℝ) ≤ L N^3 := s.q.ht.trans
    (((le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube).trans
      (le_self_pow₀ s.q.hl (by decide : (3:ℕ) ≠ 0)))
  have h₁ := h.shrink hrows h22 ha (by norm_num) le_rfl hP (by norm_num) hL
  have h₂ := inc_bound (w:=w) hrows he h.ha hd (by norm_num : (0:ℝ)<1/1000/100)
    (by norm_num)
  have h₃ := H_mono w (by norm_num : |(1:ℝ)/1000| ≤ 1)
  obtain ⟨hV,hb,_⟩ := V_bounds w h.ha
  have hC := hrows.constants.2
  unfold priceFactor
  constructor <;> linarith only [h₁,h₂,h₃,hV,hb,mul_nonneg hC.le hV,
    mul_nonneg (mul_nonneg hC.le hd) hV,mul_nonneg (one_div_pos.mpr hr).le hV]


theorem small_radius (P : Height.Params s.data) (hs : P.scheduled) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (hb : T N^2*s.q.B ≤ 10^9*w.V) :
    H w (rankRadius P) ≤ priceFactor C d P.cR*w.V*(rankRadius P)^2 ∧
    s.q.B ≤ priceFactor C d P.cR*w.V*(rankRadius P)^2 := by
  have hv := (V_bounds w h.ha).1
  have h₁ := h.rank_upper (radius_cap w P hs)
  have h₂ := radius_budget P hv hb
  have h₃ := mul_le_mul_of_nonneg_left (V_bounds w h.ha).2.2 (sq_nonneg (rankRadius P))
  have hh : 10^15*(1+1/P.cR) + 1 ≤ priceFactor C d P.cR := by
    unfold priceFactor
    linarith only [hC,mul_nonneg hC hd,one_div_pos.mpr P.hR]
  have h₄ := mul_le_mul_of_nonneg_right hh (mul_nonneg hv (sq_nonneg (rankRadius P)))
  constructor <;> linarith only [h₁,h₂,h₃,h₄,mul_nonneg hv (sq_nonneg (rankRadius P))]


theorem anchored (hrows : s.q.Rows s.rows s.c₁ C d) (h22 : w.Eq22)
    (ha : s.d.a ≤ 1) (hR : 0 < R) (hR' : R ≤ 1/1000) (hP : Curvature w R)
    {A : ℝ} (hA : 10^20 ≤ A) (h₁ : H w R ≤ A*w.V*R^2) (h₂ : s.q.B ≤ A*w.V*R^2) :
    FallMoments.Tail w.Z (L N^3) (40*A*w.V) := by
  intro u hu hu'
  rw [H_inv]
  have hp := zero_lt_one.trans_le hu
  have ht := one_div_pos.mpr hp
  have hv := (V_bounds w h.ha).1
  have hA' : 0 ≤ A := by linarith only [hA]
  rcases le_total R (1/u) with hr|hr
  · refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hR)
    refine (H_scale w hR hr).trans ((mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_)
    have h₃ : (1/u)^2 ≤ 1/u := by
      simpa only [sq] using mul_le_of_le_one_right ht.le (div_le_self zero_le_one hu)
    rw [show R^2*(40*A*w.V/u) = 40*(1/u)*(A*w.V*R^2) by ring]
    linarith only [mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ A*w.V*R^2),
      show 0 ≤ 1/u*(A*w.V*R^2) by positivity]


  · have hm : 1 ≤ R*u := (div_le_iff₀ hp).mp hr
    have hm' : R*u ≤ L N^3 := (mul_le_of_le_one_left hp.le
      (hR'.trans (by norm_num))).trans hu'
    have hh := h.shrink hrows h22 ha hR hR' hP hm hm'
    rw [show R/(R*u) = 1/u by field_simp] at hh
    refine hh.trans ?_
    rw [div_le_div_iff₀ (by positivity) hp]
    have h₄ := mul_le_mul_of_nonneg_right
      (show 10^9+3 ≤ A by linarith only [hA]) (mul_nonneg hv (sq_nonneg R))
    have h₅ := mul_le_mul_of_nonneg_left (show R^2 ≤ R by nlinarith only [hR,hR'])
      (mul_nonneg hA' hv)
    rw [← mul_assoc (40*A*w.V)]
    apply mul_le_mul_of_nonneg_right _ hp.le
    linarith only [h₁,h₂,h₄,h₅,show 0 ≤ A*w.V*R by positivity]

end Compare
end Slicing.Paper.Radial
end
end

@[expose] public section

/-! # §6, page 13. A symmetric difference for the radial penalty -/
noncomputable section
namespace Slicing.Paper.Radial
variable {x u p M : ℝ}

private theorem inside (hp : 2 ≤ p) (hu : 0 < u) (hx : u ≤ x)
    (hm : x + u ≤ M) :
    (x+u)^p + (x-u)^p - 2*x^p ≤ 2*p^2*M^(p-2)*u^2 := by
  let f := fun y : ℝ => p*y^(p-1)
  let g := fun y : ℝ => p*((p-1)*y^(p-1-1))
  have h₁ (z : ℝ) : HasDerivAt (fun y : ℝ => y^p) (f z) z :=
    Real.hasDerivAt_rpow_const (.inr (by linarith))
  have h₂ (z : ℝ) : HasDerivAt f (g z) z :=
    (Real.hasDerivAt_rpow_const (.inr (show 1 ≤ p-1 by linarith))).const_mul p
  have h₃ := continuous_iff_continuousAt.mpr (fun z => (h₁ z).continuousAt)
  have h₄ := continuous_iff_continuousAt.mpr (fun z => (h₂ z).continuousAt)
  obtain ⟨a,ha,hfa⟩ := exists_hasDerivAt_eq_slope _ f
    (show x-u < x by linarith) h₃.continuousOn (fun z _ => h₁ z)
  obtain ⟨b,hb,hfb⟩ := exists_hasDerivAt_eq_slope _ f
    (show x < x+u by linarith) h₃.continuousOn (fun z _ => h₁ z)
  obtain ⟨c,hc,hfc⟩ := exists_hasDerivAt_eq_slope f g (ha.2.trans hb.1)
    h₄.continuousOn (fun z _ => h₂ z)
  rw [sub_sub_cancel,eq_div_iff hu.ne'] at hfa
  rw [add_sub_cancel_left,eq_div_iff hu.ne'] at hfb
  have hab := sub_pos.mpr (ha.2.trans hb.1)
  rw [eq_div_iff hab.ne'] at hfc
  have ce := (sub_nonneg.mpr hx).trans (ha.1.trans hc.1).le
  have cm := ((hc.2.trans hb.2).le.trans hm)
  have hM := ce.trans cm
  have p₀ : 0 ≤ p := by linarith
  have hg : g c ≤ p^2*M^(p-2) := by
    unfold g
    rw [← mul_assoc,show p-1-1 = p-2 by ring]
    exact mul_le_mul (by nlinarith) (Real.rpow_le_rpow ce cm (by linarith))
      (by positivity) (sq_nonneg _)
  calc
    _ = g c * (b-a)*u := by linarith only [hfa,hfb,congrArg (fun t => t*u) hfc]
    _ ≤ p^2*M^(p-2)*(2*u)*u := mul_le_mul_of_nonneg_right
      (mul_le_mul hg (by linarith only [ha.1,hb.2]) hab.le (by positivity)) hu.le
    _ = _ := by ring

theorem rpow_factor (hx : 0 ≤ x) (hp : 2 ≤ p) :
    x^p = x^(p-2)*x^2 := by
  rw [← Real.rpow_two,← Real.rpow_add_of_nonneg hx (by linarith) (by norm_num),sub_add_cancel]

private theorem central_pos (hp : 2 ≤ p) (hu : 0 ≤ u) (hm : max x 0+u ≤ M) :
    (max (x+u) 0)^p + (max (x-u) 0)^p - 2*(max x 0)^p ≤ 2*p^2*M^(p-2)*u^2 := by
  rcases hu.eq_or_lt with h|h
  · rw [← h,add_zero,sub_zero]; ring_nf; exact le_rfl
  rcases le_total u x with h'|h'
  · have hx := hu.trans h'
    rw [max_eq_left hx] at hm
    rw [max_eq_left (add_nonneg hx hu),max_eq_left (sub_nonneg.mpr h'),max_eq_left hx]
    exact inside hp h h' hm
  have ha := le_max_right x 0
  have hm' := (add_nonneg ha hu).trans hm
  have h1 : max (x+u) 0 ≤ M := max_le
    ((add_le_add (le_max_left _ _) le_rfl).trans hm) hm'
  have h2 : max (x+u) 0 ≤ 2*u := max_le (by linarith) (by linarith)
  have h3 := le_max_right (x+u) 0
  have hd := Real.rpow_le_rpow h3 h1 (sub_nonneg.mpr hp)
  have h4 : max (x+u) 0 ^ p ≤ 2*p^2*M^(p-2)*u^2 := by
    rw [rpow_factor h3 hp]
    refine (mul_le_mul hd (pow_le_pow_left₀ h3 h2 2) (sq_nonneg _) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (show 4 ≤ 2*p^2 by nlinarith)
      (show 0 ≤ M^(p-2)*u^2 by positivity)]
  rw [max_eq_right (sub_nonpos.mpr h'),Real.zero_rpow (by linarith : p ≠ 0),add_zero]
  exact (sub_le_self _ (mul_nonneg (by norm_num) (Real.rpow_nonneg ha p))).trans h4

theorem central (hp : 2 ≤ p) (hm : max x 0+|u| ≤ M) :
    (max (x+u) 0)^p + (max (x-u) 0)^p - 2*(max x 0)^p ≤ 2*p^2*M^(p-2)*u^2 := by
  have hh := central_pos hp (abs_nonneg u) hm
  rw [sq_abs] at hh
  rcases le_total 0 u with h|h
  · rwa [abs_of_nonneg h] at hh
  · rw [abs_of_nonpos h,sub_neg_eq_add,← sub_eq_add_neg,add_comm ((max (x-u) 0)^p)] at hh
    exact hh

end Slicing.Paper.Radial
end
end

@[expose] public section

/-! # §6. The threshold separating the two radial intervals -/
noncomputable section
namespace Slicing.Paper.Radial
variable {x t : ℝ}

theorem low_base (ht : 100 ≤ t) :
    t^2*(99/100:ℝ)^(20*t-2) ≤ 64 := by
  have hp : 0 ≤ 20*t-2 := by linarith
  have hh : (99/100:ℝ)^(20*t-2) ≤ Real.exp (-(19*t/100)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 99/100)]
    apply Real.exp_le_exp.mpr
    linarith only [ht,mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 99/100)) hp]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg t)).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h := Real.pow_div_factorial_le_exp _ (by linarith : 0 ≤ 19*t/100) 2
  norm_num [Nat.factorial] at h
  linarith only [h,sq_nonneg t]

theorem high_base (ht : 100 ≤ t) (hx : 98/100 ≤ x) :
    (x+8*(1/t/1000))^(20*t-2) ≤ 6*x^(20*t) := by
  have hp : 0 < t := by linarith
  have hx' : 0 < x := by linarith
  let z := 1/(100*t)
  have hz : 0 ≤ z := by unfold z; positivity
  have he : x+8*(1/t/1000) ≤ x*(1+z) := by
    unfold z
    field_simp
    linarith
  have h₁ : (1+z)^(20*t) ≤ 3 := by
    rw [Real.rpow_def_of_pos (by positivity)]
    refine (Real.exp_le_exp.mpr (show Real.log (1+z)*(20*t) ≤ 1 from ?_)).trans
      (by linarith only [Real.exp_one_lt_d9])
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+z)
    have he' : z*(20*t) = 1/5 := by unfold z; field_simp; ring
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 20*t by positivity),he']
  have h₂ := Real.rpow_le_rpow (by positivity) he (by positivity : 0 ≤ 20*t)
  rw [Real.mul_rpow hx'.le (by positivity)] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hx'.le _))
  have h₄ : 1/2 ≤ (x+8*(1/t/1000))^2 := by
    have h₅ : 98/100 ≤ x+8*(1/t/1000) :=
      hx.trans (le_add_of_nonneg_right (by positivity))
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h₅ 2)
  rw [rpow_factor (by positivity : 0 ≤ x+8*(1/t/1000)) (by linarith : 2 ≤ 20*t)] at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄
    (Real.rpow_nonneg (by positivity : 0 ≤ x+8*(1/t/1000)) (20*t-2))]

theorem high_lower (ht : 100 ≤ t) (hx : 98/100 ≤ x) :
    1 ≤ x^(20*t)*Real.exp (t/2) := by
  have hp : 0 < x := by linarith
  have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₁
  have h₂ : x⁻¹ ≤ 41/40 := by rw [inv_eq_one_div,div_le_iff₀ hp]; linarith
  have h₃ : -(1/40) ≤ Real.log x := by linarith
  rw [Real.rpow_def_of_pos hp,← Real.exp_add,Real.one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ t by linarith)]

end Slicing.Paper.Radial
end
end

@[expose] public section

/-! # §6. Choice of the interval on which the second difference is bounded -/
noncomputable section
namespace Slicing.Paper.Radial
variable {t x a V B L : ℝ}

private theorem coefficient (ht : 100 ≤ t) (hl : t^6 ≤ L)
    (het : Real.exp t = L) (ha : a ≤ t/L) :
    t^2*Real.exp (t/2)*a ≤ 1 ∧ t^2*a ≤ 1 := by
  have htp : 0 < t := by linarith
  have hlp : 0 < L := het ▸ Real.exp_pos t
  have h1 : t^3 ≤ Real.exp (t/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul,sq (Real.exp _),← Real.exp_add,add_halves,het]
    exact hl
  have h2 : t^2*Real.exp (t/2)*(t/L) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one hlp]
    have hx := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (t/2)).le
    rw [← Real.exp_add,add_halves,het] at hx
    linarith only [hx]
  refine ⟨(mul_le_mul_of_nonneg_left ha (by positivity)).trans h2,?_⟩
  have h3 := Real.one_le_exp_iff.mpr (show 0 ≤ t/2 by positivity)
  refine (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) h3)
    (by positivity)).trans h2

theorem choose_radius (ht : 100 ≤ t) (hl : t^6 ≤ L) (het : Real.exp t = L) (ha : a ≤ t/L)
    (hb : 0 ≤ B) (hv : B ≤ V) (hx : B*(max x 0)^(20*t) ≤ a*V) :
    ∃ R M : ℝ, 1/t/1000 ≤ R ∧ R ≤ 1/1000 ∧ (R=1/1000 ∨ t^2*B ≤ V) ∧
      max x 0+8*R ≤ M ∧ B*t^2*M^(20*t-2) ≤ 64*V := by
  have ht1 : 1 ≤ t := by linarith
  have hR : 1/t/1000 ≤ 1/1000 :=
    div_le_div_of_nonneg_right (div_le_self zero_le_one ht1) (by norm_num)
  rcases le_total (max x 0) (98/100) with h|h
  · refine ⟨1/1000,99/100,hR,le_rfl,.inl rfl,by linarith,?_⟩
    linarith only [hv,mul_le_mul_of_nonneg_left (low_base ht) hb]
  have hV := hb.trans hv
  have hh := coefficient ht hl het ha
  have h₁ : t^2*B ≤ V := by
    calc
      _ ≤ t^2*B*((max x 0)^(20*t)*Real.exp (t/2)) :=
        le_mul_of_one_le_right (by positivity) (high_lower ht h)
      _ = (t^2*Real.exp (t/2))*(B*(max x 0)^(20*t)) := by ring
      _ ≤ (t^2*Real.exp (t/2))*(a*V) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ V := by rw [← mul_assoc]; exact mul_le_of_le_one_left hV hh.1
  refine ⟨1/t/1000,_,le_rfl,hR,.inr h₁,le_rfl,?_⟩
  have h₂ := mul_le_mul_of_nonneg_left (high_base ht h) (by positivity : 0 ≤ B*t^2)
  have h₃ := mul_le_mul_of_nonneg_left hx (sq_nonneg t)
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hh.2 hV,hV]

theorem scaled {y u M p : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 8)
    (hp : 2 ≤ p) (hb : 0 ≤ B) (hv : 0 ≤ V)
    (hm : max x 0+8*|u| ≤ M) (hM : B*p^2*M^(p-2) ≤ 25600*V) :
    B*(max (x+y*u) 0)^p + B*(max (x-y*u) 0)^p - 2*(B*(max x 0)^p) ≤
      10^9*V*u^2 := by
  have hu : |y*u| ≤ 8*|u| := by rw [abs_mul,abs_of_nonneg hy]; gcongr
  have h := central hp ((add_le_add le_rfl hu).trans hm)
  have h₁ := mul_le_mul_of_nonneg_left h hb
  have h₂ := mul_le_mul_of_nonneg_right hM (sq_nonneg (y*u))
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,mul_pow (8:ℝ),sq_abs] at h₃
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hv,mul_nonneg hv (sq_nonneg u)]
end Slicing.Paper.Radial
end
end

@[expose] public section

/-! # §6. A common interval for the radial part of (32) -/
noncomputable section
namespace Slicing.Paper.Move
open Radial Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} (w : Move s.data)

private def steepness (w : Move s.data) := 8*(‖w.Dstar‖/s.d.r)

private theorem slope_range : 0 ≤ w.steepness ∧ w.steepness ≤ 8 := by
  have hr := s.d.r_nn
  refine ⟨mul_nonneg (by norm_num) (div_nonneg (norm_nonneg _) hr),?_⟩
  rcases hr.eq_or_lt with he|he
  · simp [steepness,← he]
  · have hh := (div_le_one he).mpr (show ‖w.Dstar‖ ≤ s.d.r from w.feasible)
    unfold steepness
    linarith

private theorem changeP {u : ℝ} (hu : -1 ≤ u) :
    s.data.P ((1+u) • w.Dstar) =
      if s.finalRange then
        s.q.B*(max (w.steepness-6+w.steepness*u) 0)^(20*T N)
      else (4*s.q.B)*(max (w.steepness-6+w.steepness*u) 0)^(2:ℝ) := by
  have hu' : 0 ≤ 1+u := by linarith
  have he : 8*max (‖(1+u) • w.Dstar‖/s.d.r - 3/4) 0 =
      max (w.steepness-6+w.steepness*u) 0 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu',
        mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8),mul_zero]
    congr 1
    unfold steepness
    ring
  rw [MoveData.P,show s.data.finalRange = s.finalRange from rfl,
      show s.data.B = s.q.B from rfl,show s.data.d.r = s.d.r from rfl,
      show s.data.d.T = s.d.T from rfl,s.hT,← he,Real.rpow_two]
  split <;> ring

set_option maxHeartbeats 500000 in
theorem radial_curvature (_h22 : w.Eq22) (ht : 100 ≤ T N) (hL : T N^6 ≤ L N)
    (ha : 0 < s.d.a) :
    ∃ R : ℝ, 1/T N/1000 ≤ R ∧ R ≤ 1/1000 ∧ (R=1/1000 ∨ T N^2*s.q.B ≤ 10^9*w.V) ∧
      ∀ t : ℝ, |t| ≤ R →
        s.data.P ((1+t) • w.Dstar) + s.data.P ((1-t) • w.Dstar) -
          2*s.data.P w.Dstar ≤ 10^9*w.V*t^2 := by
  have h0 := w.changeP (by norm_num : (-1:ℝ) ≤ 0)
  simp only [add_zero,one_smul,mul_zero] at h0
  have hb := s.q.bn
  have he : 0 ≤ w.E := mul_nonneg s.data.d.p_pos.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hp : 0 ≤ w.Pstar := by
    rw [Pstar,h0]
    split <;> first | exact le_rfl | split <;> positivity
  have hv : s.q.B ≤ w.V := (le_add_of_nonneg_right he).trans
    (le_add_of_nonneg_right (div_nonneg hp ha.le))
  have hv₀ := hb.trans hv
  obtain ⟨hy,hy'⟩ := w.slope_range
  by_cases hf : s.finalRange = true
  · have hv' : w.Pstar ≤ s.d.a*w.V := by
      rw [mul_comm,← div_le_iff₀ ha]
      exact le_add_of_nonneg_left (add_nonneg hb he)
    rw [Pstar,show s.data.finalRange = s.finalRange from rfl,ite_eq_left hf,h0,ite_eq_left hf] at hv'
    have hlog : Real.exp (T N) = L N :=
      Real.exp_log ((zero_lt_one.trans_le s.d.L_ge).trans_eq s.hL)
    obtain ⟨R,M,hR,hR',hcase,hm,hM⟩ := choose_radius ht hL hlog
      (s.final_iff.mp hf).2 hb hv hv'
    refine ⟨R,hR,hR',hcase.imp_right (fun h => h.trans (by linarith)),?_⟩
    intro t htt
    obtain ⟨h₁,h₂⟩ := abs_le.mp htt
    rw [w.changeP (by linarith : -1 ≤ t), sub_eq_add_neg (1:ℝ) t,
      w.changeP (by linarith : -1 ≤ -t),h0,ite_eq_left hf,ite_eq_left hf,ite_eq_left hf,
      mul_neg,← sub_eq_add_neg]
    exact scaled hy hy' (by linarith) hb hv₀ (M := M)
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left htt (by norm_num))).trans hm)
      (by linarith only [hM])
  · refine ⟨1/1000, div_le_div_of_nonneg_right (div_le_self zero_le_one
      (by linarith)) (by norm_num), le_rfl, Or.inl rfl,?_⟩
    intro t htt
    obtain ⟨h₁,h₂⟩ := abs_le.mp htt
    rw [w.changeP (by linarith : -1 ≤ t), sub_eq_add_neg (1:ℝ) t,
      w.changeP (by linarith : -1 ≤ -t),h0,ite_eq_right hf,ite_eq_right hf,ite_eq_right hf,
      mul_neg,← sub_eq_add_neg]
    exact scaled hy hy' le_rfl (by positivity) hv₀ le_rfl (by
      rw [sub_self,Real.rpow_zero]
      linarith)
end Slicing.Paper.Move
end
end

@[expose] public section

/-! # §6 (32). The logarithmic tail for the maximizing displacement.

Both score penalties in (9) and the final radial power are included.
The factor d is the multiplier in the incoming frame (3). -/
noncomputable section
namespace Slicing.Paper.Radial
open Finset Matrix Slicing.RealMove Slicing.Frame
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {C d γ cR : ℝ} {gap : (Fin n → ℝ) → Cov n → ℝ}

def coeff (C d cR : ℝ) := 40*Compare.priceFactor C d cR

theorem coeff_nonneg (hC : 0 ≤ C) (hd : 0 ≤ d) (hr : 0 < cR) : 0 ≤ coeff C d cR := by
  unfold coeff Compare.priceFactor
  positivity

theorem eq32 (P : Height.Params s.data) (h : s.q.Rows s.rows s.c₁ C d)
    (hd : 0 ≤ d) (he : (s.d.E.card:ℝ) ≤ s.q.B) (h22 : w.Eq22)
    (h23 : w.Eq23 γ gap) (hgap : ∀ Y S, s.data.d.allowed Y S → 0 ≤ gap Y S)
    (hg : γ ≤ s.q.B) (hcp : 0 ≤ s.cp)
    (hsmall : smallCoeff s*T N ≤ 1/(2*(1+8*Real.pi))) (hdr : P.scheduled) :
    FallMoments.Tail w.Z (L N^3) (coeff C d P.cR*w.V) := by
  have hL := (pow_le_pow_right₀ s.q.tg (by decide : 6 ≤ 7)).trans
    (SignedFall.seventh s.q.ht s.q.hl)
  have hs : Compare w γ gap := ⟨h23,hgap,hg,hcp,P.ha.le,hsmall⟩
  have ha : s.d.a ≤ 1 := P.ha'.trans (by norm_num)
  obtain ⟨R,hR,hR',hcase,hP⟩ := w.radial_curvature h22 s.q.ht hL P.ha
  have hA := Compare.priceFactor_ge h.constants.2.le hd P.hR
  rcases hcase with rfl|hc
  · obtain ⟨h₁,h₂⟩ := hs.fixed_radius h h22 ha hP he hd P.hR
    exact hs.anchored h h22 ha (by norm_num) le_rfl hP hA h₁ h₂
  · obtain ⟨h₁,h₂⟩ := hs.small_radius P hdr h.constants.2.le hd hc
    have hρ := (radius_bounds P).2.trans hR
    exact hs.anchored h h22 ha (radius_bounds P).1 (hρ.trans hR')
      (fun t ht => hP t (ht.trans hρ)) hA h₁ h₂


/-- The other inequality of (32) is independent of the covariance cap.
The same estimate allows any sublist of the targeted rows. -/
theorem count (w : Move s.data) (h : s.q.Rows s.rows s.c₁ C d)
    (hd : 0 ≤ d) (he : (s.d.E.card:ℝ) ≤ s.q.B) (ha : 0 ≤ s.d.a)
    (targets : Finset (Fin k)) :
    ((targets.filter (w.fall targets)).card:ℝ) ≤ (1+C+4*C*d)*w.V := by
  obtain ⟨Y,hY,hf⟩ := h.eq3
  let J := s.q.ordinary \ Y
  let F := targets.filter (w.fall targets)
  have hsub : F \ J ⊆ s.d.E ∪ Y := by
    rw [s.hE,Groups.exceptional]
    intro j hj
    by_cases hj' : j ∈ Y
    · exact mem_union_right _ hj'
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,
      fun hj'' => (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨hj'',hj'⟩)⟩)
  have hbad : ((F \ J).card:ℝ) ≤ (1+C)*s.q.B := by
    calc
      _ ≤ (s.d.E.card:ℝ) + Y.card := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ _ := (add_le_add he hY).trans_eq (by ring)
  have hgood (j) (hj : j ∈ F ∩ J) :
      1 ≤ 4*(s.d.v j ⬝ᵥ w.Dstar/s.d.ell j)^2 := by
    have ht : |w.g j| < |s.d.ell j|/2 := (mem_filter.mp (mem_inter.mp hj).1).2.2
    have hpos : 0 < |s.d.ell j| := by linarith only [ht,abs_nonneg (w.g j)]
    have hscore : w.g j = s.d.ell j+s.d.v j ⬝ᵥ w.Dstar := w.g_eq j
    have hu := abs_add_le (w.g j) (-(s.d.v j ⬝ᵥ w.Dstar))
    rw [hscore,add_neg_cancel_right,abs_neg,← hscore] at hu
    have hl : 1/2 ≤ |s.d.v j ⬝ᵥ w.Dstar/s.d.ell j| := by
      rw [abs_div,le_div_iff₀ hpos]; linarith only [ht,hu]
    have hs := pow_le_pow_left₀ (by norm_num) hl 2
    rw [sq_abs] at hs
    linarith only [hs]


  have hu : (∑ j ∈ J, (s.d.v j ⬝ᵥ w.Dstar/s.d.ell j)^2) ≤ C*d*w.E := by
    change _ ≤ C*d*(s.d.p*(∑ i, w.Dstar i^2))
    rw [s.hp,← mul_assoc]
    simpa only [MaxInput.rows,div_mul_eq_mul_div,← Finset.sum_div,dotProduct] using hf w.Dstar
  have ht := sum_le_sum hgood
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at ht
  have hh := ht.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)).trans hu)
    (by norm_num : (0:ℝ) ≤ 4))
  change (F.card:ℝ) ≤ _
  rw [← card_sdiff_add_card_inter F J,Nat.cast_add]
  obtain ⟨_,hb,hv⟩ := V_bounds w ha
  have hC := h.constants.2
  linarith only [hh,hbad,mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+C by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ C*d by positivity)]

end Slicing.Paper.Radial
end
end

@[expose] public section

/-! # §6 (32). Explicit T multiplier in phase one. -/
noncomputable section
namespace Slicing.Paper.Radial
open Finset Matrix Slicing.RealMove Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {C d : ℝ}

theorem coeff_scale (hC : 0 ≤ C) {cR a : ℝ} (hr : 0 < cR) (ha : 1 ≤ a) (hd : d ≤ a) :
    coeff C d cR ≤ coeff C 1 cR*a := by
  unfold coeff Compare.priceFactor
  linarith only [mul_le_mul_of_nonneg_left hd hC,ha,mul_le_mul_of_nonneg_left ha hC,
    mul_le_mul_of_nonneg_left ha (one_div_pos.mpr hr).le]

private def earlyInput (s : MaxInput N n k ι) : MaxInput N n k ι :=
  {s with τ := 0, cp := 0, ht := le_rfl}

private theorem same_data (hl : s.late = false) : (earlyInput s).data = s.data := by
  have hf : s.finalRange = false := Bool.eq_false_iff.mpr fun h =>
    Bool.noConfusion ((s.final_iff.mp h).1.symm.trans hl)
  have hp : (earlyInput s).Phi = s.Phi := by
    ext y
    have he : s.q.now < s.q.lateStart := lt_of_not_ge fun h =>
      Bool.noConfusion ((s.late_iff.mpr h).symm.trans hl)
    rw [s.Phi_early he,(earlyInput s).Phi_early he]
  have hq : (earlyInput s).Pi = s.Pi := by
    ext y
    rw [s.Pi_before hf,(earlyInput s).Pi_before hf]
  have hd : (earlyInput s).data.d = s.data.d := by
    let f := fun x (hx : 0 ≤ x) => s.d.withPhi x s.late s.q.lateSteps hx s.hCh
    change f 0 le_rfl = f s.τ s.ht
    simp [f,LogData.withPhi,hl,LogData.phiPenalty_early]
  unfold MaxInput.data
  unfold MaxInput.data at hd
  rw [hp,hq]; congr 1


theorem early (P : Height.Params s.data) (h : s.q.Rows s.rows s.c₁ C d)
    (hd : 0 ≤ d) (he : (s.d.E.card:ℝ) ≤ s.q.B) (h22 : w.Eq22)
    (h23 : w.Eq23 s.q.B (fun _ _ => 0)) (hdr : P.scheduled) (hl : s.late = false)
    (first : Bool) (hmul : d ≤ if first then T N else 1) {G : ℝ}
    (hG : coeff C 1 P.cR ≤ G) :
    FallMoments.Tail w.Z (L N^3) (G*(if first then T N else 1)*w.V) := by
  have aux : ∀ (w' : Move (earlyInput s).data) (P' : Height.Params (earlyInput s).data),
      w'.Eq22 → w'.Eq23 s.q.B (fun _ _ => 0) → P'.scheduled →
        FallMoments.Tail w'.Z (L N^3) (coeff C d P'.cR*w'.V) := by
    intro w' P' h22' h23' hdr'
    refine eq32 (s:=earlyInput s) P' h hd he h22' h23' (fun _ _ _ => le_rfl)
      le_rfl le_rfl ?_ hdr'
    simp only [smallCoeff,angular,earlyInput,mul_zero,zero_div,zero_mul,add_zero]
    positivity
  rw [same_data hl] at aux
  intro u hu hu'
  refine (aux w P h22 h23 hdr u hu hu').trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (V_bounds w P.ha.le).1) (zero_le_one.trans hu))
  have hm : 1 ≤ if first then T N else (1:ℝ) := by split; exact s.q.tg; exact le_rfl
  exact (coeff_scale h.constants.2.le P.hR hm hmul).trans
    (mul_le_mul_of_nonneg_right hG (zero_le_one.trans hm))

end Slicing.Paper.Radial
end
end

@[expose] public section

/-! # §6. The early marks from the input face

This data contains no proposals, sets to be signed, or estimates
involving the maximizing displacement. The proposals and the stopped
blocks are produced by (31) and the column tests. -/
noncomputable section
namespace Slicing.Paper
open Finset Reserved
open Slicing.Body (signingConstant)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {P : Height.Params s.data} {b : RowWidths N} {ε G : ℝ}

structure EarlyTuning (b : RowWidths N) (ε : ℝ) where
  l₀ : ℕ
  δ : ℝ
  κ : ℝ
  K : ℝ
  hl : 0 < l₀
  hδ : 0 < δ
  hδ' : δ ≤ 1/6
  hκ : 0 < κ
  hK : 0 < K
  hcw : 12*signingConstant*(2*b.cw) ≤ 1
  rate : totalRate l₀ δ κ (2*b.cw) K (L N) ≤ ε/2
  miss : ε ≤ 1/8
  hu : b.cu ≤ 1
  cu : b.cu ≤ b.cw*b.ce*T N
  cw : b.cw ≤ T N
  ce : 1/b.ce ≤ T N
  ce' : b.ce ≤ T N

structure EarlyStep (P : Height.Params s.data) (b : RowWidths N) (ε G : ℝ) where
  start : EarlyInput s
  tune : EarlyTuning b ε
  face : Finset (Fin n)
  dense : ∀ j i, i ∈ face → s.d.v j i ≠ 0
  padded : ∀ j i, i ∉ face → s.d.v j i = 0
  slope : ∀ i ∉ face, s.d.A (Pi.single i 1) = 0
  inside : ∀ i ∈ face, |s.x i| ≤ 1/10
  unit : ∀ j, (∑ i, (s.d.v j i)^2) = 1
  nle : n ≤ N
  kle : k ≤ N
  e : s.q.Exceptions s.rows
  matchesIn : e.Matches s.d
  incoming : RowStage
  outgoing : RowStage
  one : Bool
  last : Bool
  C : ℝ
  rows : s.q.Rows s.rows s.c₁ C (if one then P.drad else 1)
  cap : e.Caps b incoming C
  stages : if one then incoming = .first ∨ incoming = .second else incoming = .earlyTwo
  phase : if one then ∃ i, s.d.a = phaseOneA N i ∧ P.drad = phaseOneD N i
    else ∃ i, earlyTwo N i ∧ s.d.a = aTwo N i ∧ P.drad = 1
  gamma : s.d.Γ = if one then P.cR*s.d.Λ^2 else P.cR*s.d.Λ^2/T N^2
  plateau : s.q.throughPlateau = true
  radius : s.d.r ≤ 2/5
  lambda : if one then price N b.D ≤ s.d.Λ else L N^200 ≤ s.d.Λ
  price : 1/L N^3 ≤ s.d.p
  price' : s.d.p ≤ (N:ℝ)^2
  eps : s.d.ε = 1/(N:ℝ)^10
  initial : s.q.now = 0 → (s.d.ed:ℝ) ≤ G*k/T N^3
  cp : 0 ≤ s.cp
  c₁ : 1/s.c₁ ≤ T N
  cR : P.cR ≤ 1/324
  alpha : 1/P.α ≤ T N
  cf : 4*400 ≤ s.d.Cf
  ch : 8*(400+2*s.d.Cf) ≤ s.d.Ch
  frame : 671088640 ≤ C
  bound : C ≤ G
  cuts : 1006632960/P.cR ≤ G
  falls : Radial.coeff C 1 P.cR ≤ G
  small : 3000*s.d.Ch*G ≤ T N

namespace EarlyStep
variable (a : EarlyStep P b ε G) (w : Move s.data)

include a in
theorem large : 671088640 ≤ G := a.frame.trans a.bound

include a in
theorem big : G ≤ T N := by
  have h₁ : 1 ≤ 3000*s.d.Ch := by linarith only [a.cf,a.ch]
  exact (le_mul_of_one_le_left (by linarith only [a.large] : 0 ≤ G) h₁).trans a.small

theorem price_bounds : EarlyInput.Price s a.C :=
  EarlyInput.price a.plateau a.price' a.eps (a.bound.trans a.big)
    a.rows.constants.2 a.rows.constants.1 a.c₁

include a in
theorem scheduled : P.scheduled := by
  have hg := a.gamma
  have hp := a.phase
  cases h : a.one
  · rw [ite_eq_right (by simp [h])] at hp hg
    obtain ⟨i,_,_,hd⟩ := hp
    right
    exact ⟨by rw [← s.hT] at hg; exact hg,hd⟩
  rw [ite_eq_left h] at hp hg
  obtain ⟨i,_,hd⟩ := hp
  exact Or.inl ⟨hg,by change P.drad ≤ s.d.T; rw [hd,s.hT]; exact (phaseOneD_bounds s.q.tg i).2⟩

abbrev multiplier := if a.one then P.drad else 1

theorem proposed : ∃ r : Proposal s.q s.rows,
    EarlyInput.Levels w P a.one a.last a.C a.multiplier r ∧ r.X = EarlyInput.marks w a.e r :=
  a.start.proposal w P a.e a.cR a.one a.last a.price_bounds a.frame a.rows

def proposal := Classical.choose (a.proposed w)

theorem levels : EarlyInput.Levels w P a.one a.last a.C a.multiplier (a.proposal w) :=
  (Classical.choose_spec (a.proposed w)).1

theorem marks : (a.proposal w).X = EarlyInput.marks w a.e (a.proposal w) :=
  (Classical.choose_spec (a.proposed w)).2

theorem box (i) (hi : i ∈ a.face) : |w.z i| ≤ 1/2 := by
  have h₁ : |w.Dstar i| ≤ s.d.r := w.optimum.feasible i
  exact (abs_add_le (s.x i) (w.Dstar i)).trans (by linarith only [a.inside i hi,h₁,a.radius])

theorem width_pos : 0 < b.Wu a.outgoing := by
  have h₁ := b.hu
  have h₂ := b.hw
  have h₃ := b.he
  have h₄ := zero_lt_one.trans_le b.hj
  have ht := s.q.tp
  have hp := price_pos (zero_lt_one.trans_le s.q.hl)
    (lt_of_lt_of_le (by norm_num) s.q.ht) b.hd
  cases a.outgoing <;> unfold RowWidths.Wu <;> first | positivity | unfold RowWidths.W₁ RowWidths.δ₁; positivity

def ordinaryColumns (a : EarlyStep P b ε G) (w : Move s.data) :=
  (a.face ∩ (a.proposal w).F₁).filter fun i =>
    b.W₁^2 < ∑ j ∈ univ \ (a.proposal w).X, (s.d.v j i / (a.proposal w).target j)^2

def plan : EarlyPlan w (a.proposal w) b where
  e := a.e
  matchesIn := a.matchesIn
  marked := by
    rw [a.marks w,EarlyInput.marks]
    exact subset_union_left.trans (subset_union_left.trans subset_union_left)
  hd := (a.levels w).move
  face := a.face
  prescribed := (a.face \ (a.proposal w).F₁) ∪ a.ordinaryColumns w
  sub := union_subset sdiff_subset ((filter_subset _ _).trans inter_subset_left)
  dense := a.dense
  padded := a.padded
  hx := a.box w
  Wu := b.Wu a.outgoing
  hw := a.width_pos
  l₀ := a.tune.l₀
  δ := a.tune.δ
  κ := a.tune.κ
  cw := 2*b.cw
  K := a.tune.K
  hl := a.tune.hl
  hδ := a.tune.hδ
  hδ' := a.tune.hδ'
  hκ := a.tune.hκ
  hK := a.tune.hK
  hcw := mul_nonneg (by norm_num) b.hw.le
  hcw' := a.tune.hcw

theorem fixed : w.J₀ ⊆ (a.plan w).prescribed := by
  intro i hi
  apply mem_union_left
  refine mem_sdiff.mpr ⟨?_,fun hj => (mem_sdiff.mp ((a.levels w).sub hj)).2 hi⟩
  by_contra hf
  have hz := a.start.off_face w P i (fun j => a.padded j i hf) (a.slope i hf)
  have hh := (w.mem_J₀ i).mp hi
  rw [hz,abs_zero] at hh
  exact hh.not_ge (div_nonneg s.data.d.r_nn (by norm_num))

end EarlyStep
end Slicing.Paper
end
end

@[expose] public section

/-! # §6. Equations (31)–(33) for the early proposal -/
noncomputable section
namespace Slicing.Paper.EarlyStep
open Finset Reserved
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {P : Height.Params s.data} {b : RowWidths N} {ε G : ℝ}
  (a : EarlyStep P b ε G) (w : Move s.data)

theorem early : a.incoming.early := by
  have h := a.stages
  unfold RowStage.early
  split at h
  · rcases h with h|h <;> rw [h] <;> decide
  rw [h]
  decide

theorem ready : (a.plan w).input.EarlyReady ε :=
  ⟨a.start.before,a.plateau,⟨a.incoming,a.C,a.early,a.cap⟩,fun j => (a.unit j).le,
   a.nle,a.kle,a.price,(by linarith only [a.large,a.big]),
   (a.levels w).upper.trans_le (a.bound.trans a.big),a.tune.ce,a.tune.cu,le_rfl,a.tune.rate⟩

theorem marked : (a.plan w).input.EarlyMarked :=
  ⟨a.marks w,a.eps,by rw [(a.levels w).lower]; exact a.c₁,a.tune.ce'⟩

theorem eq32 : FallMoments.Tail w.Z (L N^3) (G*(if a.one then T N else 1)*w.V) := by
  have hd : P.drad ≤ T N := by
    rcases a.scheduled with ⟨_,h⟩|⟨_,h⟩
    · exact h.trans_eq s.hT
    exact h.trans_le s.q.tg
  have hm : 1 ≤ a.multiplier := by unfold multiplier; split; exact P.hd; exact le_rfl
  exact Radial.early P a.rows (zero_le_one.trans hm) a.start.exceptions (a.start.eq22 w P)
    (a.start.eq23 w) a.scheduled (a.ready w).early a.one
    (by split <;> first | exact hd | exact le_rfl) a.falls

theorem raw_cap (h : a.one = true) (i : Fin n) :
    s.d.p*(∑ j ∈ a.e.unprotected, (s.d.v j i)^2) ≤ s.d.Λ^2*T N := by
  have hs := a.stages
  have hΛ := a.lambda
  rw [ite_eq_left h] at hs hΛ
  rw [s.hp]
  exact ((s.rows.rawColumns_iff _ s.q.pp.le).mp a.cap.unprotected_cap i).trans
    (EarlyInput.width hs hΛ a.tune.hu)

theorem eq33 (h : a.one = true) : ((a.plan w).input.tiny.card:ℝ) ≤ G*s.q.B/T N^4 := by
  have hh := a.start.eq33 w P a.e a.scheduled a.alpha (by linarith only [a.large,a.big])
    a.price_bounds.raw a.eps (fun j _ => a.unit j) (a.raw_cap h)
  exact hh.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [a.large]) s.q.bn) (by positivity))

theorem inputs : (a.plan w).input.EarlyInputs G := by
  have h := a.levels w
  refine ⟨h.upper.trans_le a.bound,by linarith only [a.large],?_,?_,?_,fun _ j _ => (a.unit j).ge⟩
  · intro h₂
    have hh := h.phase.symm.trans h₂
    have hh' := h.count
    rw [hh] at hh'
    exact hh'.trans (EarlyInput.cut_two P a.cuts _)
  · rw [h.phase]; exact a.eq32 w
  · exact fun h₁ => a.eq33 w (h.phase.symm.trans h₁)

theorem parameters : (a.plan w).input.EarlyParameters P ε G := by
  refine ⟨a.ready w,a.marked w,a.inputs w,a.cp,fun h =>
    ⟨a.start.initial h,a.initial h⟩,fun h => (a.start.ordinary h).2,?_,?_,
    a.cf,a.ch,a.tune.miss,a.small,a.alpha,a.tune.cw⟩
  · have hh := a.phase
    rw [(a.levels w).factor,multiplier]
    split at hh
    next he =>
      obtain ⟨i,ha,hd⟩ := hh
      exact Or.inl ⟨i,ha,hd,ite_eq_left he⟩
    next he =>
      obtain ⟨i,hi,ha,hd⟩ := hh
      exact Or.inr ⟨i,hi,ha,hd,ite_eq_right he⟩
  · intro h
    have hh := (a.levels w).phase.symm.trans h
    simpa only [hh,Bool.false_eq_true,ite_false] using a.lambda

end Slicing.Paper.EarlyStep
end
end

@[expose] public section

/-! # §§6–7. A coordinate estimate for the actual proposed rows

The scalar bound retains E and V separately, so the energy terms
can be summed with the budget recurrence. -/
noncomputable section
namespace Slicing.Paper.EarlyStep
open Finset Reserved
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {P : Height.Params s.data} {b : RowWidths N} {ε G : ℝ}
  (a : EarlyStep P b ε G) (w : Move s.data)

def markedBound (E V : ℝ) :=
  (s.d.ed:ℝ) +
    if a.one then 3*G*(s.q.B/T N^4 + T N*V/s.q.mStar)
    else 3*G*(V/s.q.mStar + (b.Wu .earlyTwo)^2*(E + T N^3*s.q.B)/s.d.Λ^2)

def perMark :=
  4*(2*s.d.p/(b.Wu a.outgoing)^2)*((a.tune.l₀:ℝ)+EarlyPlan.extra N) +
  1/(b.W₀*(a.tune.δ*RowWidths.σ N s.d.p*2^EarlyPlan.extra N))^2

def coordinateBound (E V : ℝ) :=
  5184*s.d.p*E/(P.drad*s.d.Λ)^2 + EarlyInput.cut P a.one a.last +
    a.markedBound E V*a.perMark

theorem count (o : OrderData N n k) :
    ((a.proposal w).X.card:ℝ) ≤ a.markedBound w.E w.V := by
  obtain ⟨c⟩ := (a.plan w).input.choose_signs (a.ready w) o
  have hh := c.marks P (a.ready w) (a.marked w) (a.inputs w) o
  rw [Signing.markBound,ite_eq_right (by simp [(a.ready w).early]),(a.levels w).phase] at hh
  exact hh

theorem prescribed :
    ((a.face \ (a.proposal w).F₁).card:ℝ) ≤ 5184*s.d.p*w.E/(P.drad*s.d.Λ)^2 +
      EarlyInput.cut P a.one a.last := by
  have hs : a.face \ (a.proposal w).F₁ ⊆ w.J₀ ∪ (w.F₀ \ (a.proposal w).F₁) := by
    intro i hi
    by_cases hm : i ∈ w.J₀
    · exact mem_union_left _ hm
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hm⟩,(mem_sdiff.mp hi).2⟩)
  have hh : ((a.face \ (a.proposal w).F₁).card:ℝ) ≤
      w.J₀.card + ((w.F₀ \ (a.proposal w).F₁).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  exact hh.trans (add_le_add (w.J₀_count P.hr) (a.levels w).count)

theorem perMark_nn : 0 ≤ a.perMark := by
  have hp := s.d.p_pos
  unfold perMark
  positivity

def deletedBound := a.coordinateBound w.E w.V + (a.ordinaryColumns w).card

theorem size (o : OrderData N n k) : (a.plan w).size ≤ a.deletedBound w := by
  have hu : ((a.plan w).prescribed.card:ℝ) ≤
      ((a.face \ (a.proposal w).F₁).card:ℝ) + (a.ordinaryColumns w).card := by
    exact_mod_cast card_union_le (a.face \ (a.proposal w).F₁) (a.ordinaryColumns w)
  unfold deletedBound coordinateBound
  rw [add_right_comm]
  exact add_le_add (hu.trans (add_le_add (a.prescribed w) le_rfl))
    (mul_le_mul_of_nonneg_right (a.count w o) a.perMark_nn)

theorem coordinate_mono {E V E' V' : ℝ} (he : E ≤ E') (hv : V ≤ V') :
    a.coordinateBound E V ≤ a.coordinateBound E' V' := by
  have ht := s.q.tp
  have hg : 0 ≤ G := by linarith only [a.large]
  have hp := s.d.p_pos
  have hm := zero_lt_one.trans_le s.q.star_ge
  unfold coordinateBound
  refine add_le_add (add_le_add (by gcongr) le_rfl) (mul_le_mul_of_nonneg_right ?_ a.perMark_nn)
  unfold markedBound
  split <;> gcongr

theorem coordinate_limit :
    a.coordinateBound w.E w.V ≤
      a.coordinateBound (2*s.q.B/s.d.a) (s.q.B + 2*s.q.B/s.d.a) := by
  have he := (a.start.eq22 w P).1
  refine a.coordinate_mono he ?_
  rw [Move.V,Move.Pstar,ite_eq_right (show ¬ s.data.finalRange = true by
    change ¬ s.finalRange = true
    simp [a.start.before_final]),zero_div,add_zero]
  exact add_le_add le_rfl he

end Slicing.Paper.EarlyStep
end
end

@[expose] public section

/-! # §§6–11. The early budget step

The input face determines the maximizer, the common frame, the marks,
the prescribed deletions and then the signing. The height comparison
is applied only after these choices. -/
noncomputable section
namespace Slicing.Paper.EarlyStep
open Finset Reserved
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {P : Height.Params s.data} {b : RowWidths N} {ε G R C : ℝ}
  (a : EarlyStep P b ε G) (w : Move s.data)

structure Result (o : OrderData N n k) (next : Signing.NextRates P) (C : ℝ) where
  u : Signing s w (a.proposal w)
  incoming : u.incoming = a.e
  initial : w.J₀ ⊆ u.J
  frame : a.face \ (a.proposal w).F₁ ⊆ u.J
  ordinary : a.outgoing.early → a.ordinaryColumns w ⊆ u.J
  subset : u.J ⊆ a.face
  fixed : a.outgoing.early → (u.J.card:ℝ) ≤ a.deletedBound w
  free : ∃ i ∈ a.face, i ∉ u.J
  stopped : ∀ j ∈ u.stopped, (∑ i ∈ univ \ u.J, (s.d.v j i)^2) ≤
    (u.reserve j/(a.tune.δ*RowWidths.σ N s.d.p*2^EarlyPlan.extra N))^2
  protected_cap : ∀ i ∉ u.J, (∑ j ∈ u.stopped, (s.d.v j i/u.reserve j)^2) ≤ b.W₀^2
  moving_cap : ∀ i ∉ u.J, (∑ j ∈ u.unprotected,
    (2*s.d.p)*(s.d.v j i)^2/(∑ l ∈ univ \ u.J, (s.d.v j l)^2)) ≤ (b.Wu a.outgoing)^2
  last : u.last = ∅
  signed : u.EarlySuccess b
  eq34 : u.X ≤ a.markedBound w.E w.V
  deferred : u.edNext ≤ ε*u.X
  exceptional : u.eNext ≤ 2*u.X
  I : Finset (Fin k)
  count : (I.card:ℝ) ≤ a.C*s.q.B
  f : Corrections s w (u.earlyOutgoing next o I)
  zero : ∀ t : (u.earlyOutgoing next o I).Test, t.Free u.J → f.Y t = 0
  eq16 : f.Eq16 o b.D C (1/200)
  budget : (u.earlyOutgoing next o I).betaPlus ≤ f.nextB o b.D C
  card : (u.earlyOutgoing next o I).E.card ≤ f.nextB o b.D C
  product : s.d.p*s.q.B ≤ (u.earlyOutgoing next o I).p*f.nextB o b.D C

def Exit (P : Height.Params s.data) (w : Move s.data) (R : ℝ) :=
  ∀ x : Height.Input w, x.Y = 0 → x.θ = P.θ →
    ∃ Z, x.ExitEstimate Z ∧
      Z ≤ s.earlyGamma/x.height + R*(s.q.B/s.d.L^6 + x.θ*s.q.B + s.d.a*s.q.B)

set_option maxHeartbeats 1400000 in
theorem budget (o : OrderData N n k) (next : Signing.NextRates P)
    (hsize : a.deletedBound w < a.face.card)
    (hR : 0 ≤ R) (hC : 3*R+4 ≤ C) (hx : Exit P w R) :
    Nonempty (a.Result w o next C) := by
  obtain ⟨u,h₀,hsub,hcard,hfree,he,hstop,hs,hm,hl,hgood,_,hed,he',I,hI,f,
    hz,h16,hb,hk,hprod⟩ := (a.plan w).early_budget (a.parameters w) o next
      (a.fixed w) ((a.size w o).trans_lt hsize) hR hC hx
  exact ⟨⟨u,he,(a.fixed w).trans h₀,subset_union_left.trans h₀,(fun _ => subset_union_right.trans h₀),hsub,(fun _ => hcard.trans (a.size w o)),hfree,
    hstop,hs,hm,hl,hgood,a.count w o,hed,he',I,
    by rw [← (a.levels w).upper]; exact hI,
    f,hz,h16,hb,hk,hprod⟩⟩

theorem run (o : OrderData N n k) (next : Signing.NextRates P)
    (hsize : ∀ w : Move s.data, a.deletedBound w < a.face.card)
    (hR : 0 ≤ R) (hC : 3*R+4 ≤ C) (hx : ∀ w : Move s.data, Exit P w R) :
    ∃ w : Move s.data, Nonempty (a.Result w o next C) := by
  obtain ⟨w⟩ := s.exists_move
  exact ⟨w,a.budget w o next (hsize w) hR hC (hx w)⟩

end Slicing.Paper.EarlyStep
end
end

@[expose] public section

/-! # §9. Updating the groups with the actual outgoing budget -/
noncomputable section
namespace Slicing.Paper.EarlyStep.Result
open Finset RealMove Slicing.Manuscript Signing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C d' : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}
  (z : a.Result w o next C)

def advance (hwait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart) :
    Advance (a.proposal w) where
  p := 2*s.q.p
  B := z.f.nextB o b.D C
  plateau := true
  hp := le_rfl
  hb := (Nat.cast_nonneg _).trans z.card
  product := by
    have h := z.product
    change s.d.p*s.q.B ≤ 2*s.d.p*z.f.nextB o b.D C at h
    rw [s.hp] at h
    exact h
  prior := by simp [a.plateau]
  wait := fun h => hwait ((a.levels w).phase.symm.trans h)

theorem surviving : z.u.Surviving := by
  obtain ⟨i,hf,hi⟩ := z.free
  refine ⟨z.u.survivor i hi (fun j => a.dense j i hf),?_⟩
  intro j i hi hf
  exact a.padded j i (fun hi' => hi (z.frame (mem_sdiff.mpr ⟨hi',hf⟩)))

theorem relative : ∀ j ∈ z.u.ordinary, |z.u.delta j/w.g j| ≤ 1/T N^2 := by
  have ht := s.q.tp
  have hT : 40000 ≤ T N := by linarith only [a.large,a.big]
  have hs : z.u.steep ⊆ (a.proposal w).X := by
    rw [Signing.steep,z.incoming,a.marks w,EarlyInput.marks]
    exact subset_union_right.trans subset_union_left
  intro j hj
  have hδ := z.u.early_relative b z.signed
    (by rw [(a.levels w).lower]; exact a.c₁) a.plateau a.eps hs j hj
  exact hδ.trans ((mul_le_mul_of_nonneg_left
    (EarlyTotals.small_width b hT s.q.hl a.tune.ce') (by positivity : 0 ≤ T N^8)).trans
    ((show T N^8*(1/T N^24) = 1/T N^16 by field_simp).trans_le
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ s.q.tg (by decide)))))

variable (hwait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart)
def groups := z.u.groups (z.advance hwait)

theorem reserve (hprev : s.q.Reserve s.rows) :
    (z.groups hwait).Reserve z.u.restricted :=
  z.u.groupsReserve _ z.surviving a.start.before hprev z.relative

theorem rows (hprev : s.q.Reserve s.rows) (ht : ((s.q.now+1:ℕ):ℝ) ≤ T N^2)
    (hc₁ : s.c₁ ≤ 3/4*Real.exp (-8)) (hc : 1342177280 ≤ a.C)
    (hd : levelFactor N P.drad a.one a.last 1 ≤ d') :
    (z.groups hwait).Rows z.u.restricted s.c₁ a.C d' := by
  have hr := a.levels w
  have hc' : 1342177280 ≤ (a.proposal w).C := hc.trans_eq hr.upper.symm
  have hb : s.q.B ≤ 2*(z.advance hwait).B := by
    apply le_of_mul_le_mul_left _ s.q.pp
    exact (z.advance hwait).product.trans_eq (by
      change 2*s.q.p*_ = _
      ring)
  refine ⟨a.rows.constants,z.u.groups_disjoint _,?_,?_⟩
  · intro i hi
    have htgt := z.u.groups_target (z.advance hwait) z.surviving a.start.before
      (by linarith only [hc']) i hi
    have hm := z.u.groups_matrix (z.advance hwait) z.surviving a.start.before i hi
    have hcount := z.u.groups_count (z.advance hwait) hr hc' i hi
    rw [hr.upper] at htgt hm hcount
    refine ⟨fun j hj => (htgt j hj).1,?_,fun j hj => (htgt j hj).2,hm,hcount,?_⟩
    · intro j hj
      exact (mul_le_mul_of_nonneg_right (hc₁.trans ((z.groups hwait).ratio_low hi ht))
        (htgt j hj).1.le).trans (z.reserve hwait hprev i hi j hj)
    intro _ j hj
    have ho : j ∈ z.u.ordinary := by
      rw [← z.u.groups_ordinary (z.advance hwait)]
      exact mem_biUnion.mpr ⟨i,hi,hj⟩
    exact z.u.upper_after z.surviving a.start.before ho
  have hf := z.u.groups_frame (z.advance hwait) z.surviving hr hc' hb hd
  rw [hr.upper] at hf
  exact hf

end Slicing.Paper.EarlyStep.Result
end
end

@[expose] public section

/-! # §7. Outgoing exceptions and column tests in the surviving units -/
noncomputable section
namespace Slicing.Paper.EarlyStep
open Finset RealMove Slicing.Manuscript Signing Reserved
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}

namespace Result
variable (z : a.Result w o next C)
  (hwait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart)
  (hδ : 1 ≤ a.tune.δ*L N)

include hδ in
theorem ratio : ∀ j ∈ z.u.stopped, z.u.ρ j / Real.sqrt (2*s.q.p) ≤ z.u.reserve j := by
  intro j hj
  have hp := s.d.p_pos
  have h₀ := z.u.reserve_pos _ hj
  have hd := a.tune.hδ
  have hl := zero_lt_one.trans_le s.q.hl
  have h₁ : 1 / Real.sqrt s.d.p ≤
      a.tune.δ*RowWidths.σ N s.d.p*2^EarlyPlan.extra N := by
    have hh := Marks.protected_ratio s.q.hl hp hd hδ
    rw [RowWidths.σ,← mul_div_assoc,← mul_div_assoc,mul_one,div_div]
    simpa only [Marks.tail,EarlyPlan.extra,Nat.cast_ofNat] using hh
  have h₂ := div_le_div_of_nonneg_left h₀.le (by positivity) h₁
  rw [div_div_eq_mul_div,div_one] at h₂
  have h₃ := (z.stopped j hj).trans (pow_le_pow_left₀ (div_nonneg h₀.le ((by positivity : 0 ≤ 1/Real.sqrt s.d.p).trans h₁)) h₂ 2)
  have hp' := s.q.pp
  exact (div_le_iff₀ (by positivity)).mpr ((Real.sqrt_le_iff.mpr
    ⟨by positivity,h₃⟩).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (s.hp.trans_le (le_mul_of_one_le_left hp'.le (by norm_num)))) h₀.le))

def exceptions (hδ : 1 ≤ a.tune.δ*L N) : (z.groups hwait).Exceptions z.u.restricted :=
  z.u.exceptionalRows (z.advance hwait) z.surviving.1 (z.ratio hδ)

theorem matchesNext :
    (z.exceptions hwait hδ).Matches (z.u.earlyOutgoing next o z.I) :=
  ⟨rfl,rfl,(z.u.next_price next).trans (z.u.groups_price (z.advance hwait)).symm,
    s.hL,s.hT,(z.u.groups_exceptional (z.advance hwait)).symm,rfl⟩

theorem restricted_c (i) (hi : i ∉ z.u.J) (j) :
    z.u.restricted.c j i = s.d.v j i / z.u.nextTarget j := by
  change onFace (s.d.v j) z.u.J i / (z.u.nextTarget j / z.u.ρ j) = _
  rw [onFace,ite_eq_right hi,← show z.u.ρ j = massFree (s.d.v j) z.u.J from rfl,
    div_div_div_cancel_right₀ (z.surviving.1 j).ne']

theorem off (i) (hi : i ∈ z.u.J) (j) : z.u.restricted.v j i = 0 := ite_eq_left hi

theorem protectedColumns : z.u.restricted.columns z.u.protectedRows b.W₀ := by
  intro i
  by_cases hi : i ∈ z.u.J
  · simp [RowData.c,z.off i hi,sq_nonneg]
  refine le_trans ?_ (z.protected_cap _ hi)
  have hs : z.u.protectedRows ⊆ z.u.stopped := sdiff_subset
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  exact sum_le_sum fun j hj => by rw [z.restricted_c i hi,Signing.nextTarget,ite_eq_left hj]

theorem rawColumns : z.u.restricted.rawColumns z.u.unprotected (2*s.q.p) (b.Wu a.outgoing) := by
  rw [← s.hp,z.u.restricted.rawColumns_iff _ (mul_nonneg (by norm_num) s.d.p_pos.le)]
  intro i
  by_cases hi : i ∈ z.u.J
  · simp [z.off i hi,sq_nonneg]
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (z.moving_cap i hi)
  intro j _
  change _*(onFace (s.d.v j) z.u.J i)^2 ≤ _
  rw [onFace,ite_eq_right hi,div_pow,massFree,Real.sq_sqrt
    (sum_nonneg fun _ _ => sq_nonneg _),mul_div_assoc]

theorem ordinaryCap (hfix : a.ordinaryColumns w ⊆ z.u.J) :
    z.u.restricted.columns z.u.ordinary b.W₁ := by
  intro i
  by_cases hi : i ∈ z.u.J
  · simp [RowData.c,z.off i hi,sq_nonneg]
  have hc : (∑ j ∈ univ \ (a.proposal w).X, (s.d.v j i / (a.proposal w).target j)^2) ≤
      b.W₁^2 := by
    by_cases hf : i ∈ a.face
    · have hF : i ∈ (a.proposal w).F₁ :=
        by_contra fun h => hi (z.frame (mem_sdiff.mpr ⟨hf,h⟩))
      exact le_of_not_gt fun hh => hi (hfix (mem_filter.mpr ⟨mem_inter.mpr ⟨hf,hF⟩,hh⟩))
    simp [fun j => a.padded j i hf,sq_nonneg]
  have hsub : z.u.ordinary ⊆ univ \ (a.proposal w).X :=
    fun _ hj => mem_sdiff.mpr ⟨mem_univ _,(z.u.mem_ordinary.mp hj).1⟩
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans hc)
  exact sum_le_sum fun j hj => by rw [z.restricted_c i hi,z.u.early_target a.start.before hj]

theorem caps (he : a.outgoing.early) :
    (z.exceptions hwait hδ).Caps b a.outgoing a.C := by
  refine ⟨z.protectedColumns,?_,?_,fun h => (he h).elim⟩
  · change z.u.restricted.rawColumns z.u.unprotected (z.u.groups (z.advance hwait)).p _
    rw [z.u.groups_price]
    exact z.rawColumns
  change z.u.restricted.columns (z.u.groups (z.advance hwait)).ordinary _
  rw [z.u.groups_ordinary,b.ordinaryWidth_early he]
  exact z.ordinaryCap (z.ordinary he)

end Result
end Slicing.Paper.EarlyStep
end
end

@[expose] public section

/-! # §9. The concrete next input, with the functional (63) and all lists -/
noncomputable section
namespace Slicing.Paper.EarlyStep.Result
open Finset Matrix RealMove Slicing.Manuscript Signing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C d' : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}
  (z : a.Result w o next C)
  (hwait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart)

def point (i : Fin n) := if i ∈ z.u.J then z.u.ε i else w.z i

def nextInput : MaxInput N n k (ι ⊕ ℝ) where
  d := z.u.earlyOutgoing next o z.I
  q := z.groups hwait
  x := z.point
  target := z.u.restricted.target
  τ := s.τ
  c₁ := s.c₁
  cp := s.cp
  hL := s.hL
  hT := s.hT
  hp := (z.u.next_price next).trans (z.u.groups_price (z.advance hwait)).symm
  hE := (z.u.groups_exceptional (z.advance hwait)).symm
  ht := s.ht
  hCh := s.hCh

theorem next_rows : (z.nextInput hwait).rows = z.u.restricted := rfl

theorem next_price : (z.nextInput hwait).d.p = 2*s.d.p := rfl

theorem next_budget : (z.nextInput hwait).q.B = z.f.nextB o b.D C :=
  z.u.groups_budget (z.advance hwait)

theorem next_beta : (z.nextInput hwait).data.d.betaPlus ≤ (z.nextInput hwait).q.B := by
  rw [z.next_budget hwait]
  exact z.budget

theorem next_product :
    s.q.p*s.q.B ≤ (z.nextInput hwait).q.p*(z.nextInput hwait).q.B :=
  (z.advance hwait).product.trans_eq
    (congrArg₂ (· * ·) (z.u.groups_price (z.advance hwait)).symm (z.next_budget hwait).symm)

theorem next_positive : 0 < (z.nextInput hwait).q.B := by
  have h := (mul_pos s.q.pp a.start.positive).trans_le (z.next_product hwait)
  exact pos_of_mul_pos_right h (z.nextInput hwait).q.pp.le

def survivingFace := a.face \ z.u.J

theorem survivingFace_nonempty : z.survivingFace.Nonempty := by
  obtain ⟨i,hi,hj⟩ := z.free
  exact ⟨i,mem_sdiff.mpr ⟨hi,hj⟩⟩

theorem next_normal (j) : (∑ i, ((z.nextInput hwait).d.v j i)^2) = 1 :=
  z.u.next_unit next z.surviving.1 j

theorem next_dense (j i) (hi : i ∈ z.survivingFace) : (z.nextInput hwait).d.v j i ≠ 0 :=
  z.u.next_dense next z.surviving.1 j i (mem_sdiff.mp hi).2 (a.dense j i (mem_sdiff.mp hi).1)

theorem next_padded (j i) (hi : i ∉ z.survivingFace) : (z.nextInput hwait).d.v j i = 0 := by
  change onFace (s.d.v j) z.u.J i = _
  by_cases hj : i ∈ z.u.J
  · exact ite_eq_left hj
  have hf : i ∉ a.face := fun h => hi (mem_sdiff.mpr ⟨h,hj⟩)
  rw [onFace,ite_eq_right hj,a.padded j i hf,zero_div]

theorem next_slope (i) (hi : i ∉ z.survivingFace) :
    (z.nextInput hwait).d.A (Pi.single i 1) = 0 := by
  change z.u.linear63 o z.I 0 (Pi.single i 1) = _
  by_cases hj : i ∈ z.u.J
  · exact z.u.linear63_pinned _ _ _ fun l hl =>
      Pi.single_eq_of_ne (show l ≠ i from fun h => hl (h.symm ▸ hj)) _
  have hf : i ∉ a.face := fun h => hi (mem_sdiff.mpr ⟨h,hj⟩)
  have hd := a.start.off_face w P i (fun j => a.padded j i hf) (a.slope i hf)
  rw [z.u.linear63_apply _ _ _ (fun l hl =>
    Pi.single_eq_of_ne (show l ≠ i from fun h => hj (h ▸ hl)) _),w.Az_apply]
  change s.d.A _ + 3*s.d.a*s.d.p*_ + _ = _
  simp [a.slope i hf,hd,fun j => a.padded j i hf]

theorem next_point (i) (hi : i ∈ z.survivingFace) :
    (z.nextInput hwait).x i = s.x i + w.Dstar i ∧
    |(z.nextInput hwait).x i| ≤ |s.x i| + s.d.r/8 := by
  have hj := (mem_sdiff.mp hi).2
  have hx : (z.nextInput hwait).x i = s.x i+w.Dstar i := ite_eq_right hj
  exact ⟨hx,hx.symm ▸ ((abs_add_le (s.x i) (w.Dstar i)).trans
    (add_le_add le_rfl (w.outside fun h => hj (z.initial h))))⟩

end Slicing.Paper.EarlyStep.Result
end
end

@[expose] public section

/-! # The early transition as an actual signed face of the starting family -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Manuscript Signing

namespace SignedFace.Step
variable {f : Family} {x y : SignedFace f} (r : Step x y) (t : Fin f.k → ℝ)

theorem ratio_entry (j i) (hi : i ∉ r.J) :
    (x.rows t).v j i = (y.rows t).v j i * r.ratio j := by
  by_cases hx : i ∈ x.fixed
  · rw [x.fixed_zero t _ _ hx,y.fixed_zero t _ _ (by rw [r.fixed]; exact mem_union_left _ hx),
      zero_mul]
  have hy : i ∉ y.fixed := by simp [r.fixed,hx,hi]
  have hp := y.length_pos j
  change onFace (f.a j) x.fixed i = onFace (f.a j) y.fixed i * r.ratio j
  rw [onFace,ite_eq_right hx,onFace,ite_eq_right hy,ratio]
  change f.a j i / x.length j = f.a j i / y.length j * (y.length j / x.length j)
  rw [← mul_div_assoc,div_mul_cancel₀ _ hp.ne']

theorem ratio_mass (j) : massFree ((x.rows t).v j) r.J = r.ratio j := by
  have hu : (∑ i ∈ univ \ r.J, ((y.rows t).v j i)^2) = 1 := by
    rw [sum_subset (subset_univ _) (fun i _ hi => ?_),y.unit]
    have hh : i ∈ r.J := by simpa using hi
    simp [y.fixed_zero t j i (by rw [r.fixed]; exact mem_union_right _ hh)]
  have hs := sum_congr (s₁:=univ \ r.J) (s₂:=univ \ r.J) rfl
    (fun i hi => congrArg (fun z : ℝ => z^2) (r.ratio_entry t j i (mem_sdiff.mp hi).2))
  rw [massFree,hs]
  simp_rw [mul_pow,← sum_mul,hu,one_mul,Real.sqrt_sq (r.ratio_pos j).le]

theorem normal (j) : onFace ((x.rows t).v j) r.J = (y.rows t).v j := by
  funext i
  by_cases hi : i ∈ r.J
  · rw [onFace,ite_eq_left hi,y.fixed_zero t _ _ (by rw [r.fixed]; exact mem_union_right _ hi)]
  rw [onFace,ite_eq_right hi,r.ratio_mass t,r.ratio_entry t _ _ hi,mul_div_cancel_right₀ _
    (r.ratio_pos j).ne']

end SignedFace.Step

namespace EarlyStep.Result
variable {f : Family} {ι : Type*} {s : MaxInput f.n f.n f.k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths f.n} {ε G C : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData f.n f.n f.k} {next : NextRates P}
  (z : a.Result w o next C) (x : SignedFace f)

theorem face_step (hs : a.face = univ \ x.fixed) (hx : s.x = x.x)
    (hr : s.rows = x.rows s.target)
    (hb : ∀ i ∈ a.face, |s.x i| + s.d.r/8 ≤ 1/10) :
    ∃ y : SignedFace f, y.fixed = x.fixed ∪ z.u.J ∧ y.x = z.point ∧
      z.survivingFace = univ \ y.fixed ∧
      z.u.restricted = y.rows z.u.restricted.target ∧
      ∃ h : SignedFace.Step x y, h.D = w.Dstar ∧ h.J = z.u.J := by
  have fresh : Disjoint x.fixed z.u.J := disjoint_left.mpr fun i hi hj =>
    (mem_sdiff.mp (hs ▸ z.subset hj : i ∈ univ \ x.fixed)).2 hi
  have hz (i) (hi : i ∈ x.fixed) : w.Dstar i = 0 := by
    have hf : i ∉ a.face := by simp [hs,hi]
    exact a.start.off_face w P i (fun j => a.padded j i hf) (a.slope i hf)
  have hf : z.survivingFace = univ \ (x.fixed ∪ z.u.J) := by
    ext; simp [survivingFace,hs]
  have ho (i) (hi : i ∉ z.u.J) : z.point i = x.x i + w.Dstar i := by
    rw [← hx]; exact ite_eq_right hi
  let y : SignedFace f := {
    fixed := x.fixed ∪ z.u.J
    x := z.point
    free := by
      obtain ⟨i,hi⟩ := z.survivingFace_nonempty
      rw [hf] at hi
      exact fun h => (mem_sdiff.mp hi).2 (h.symm ▸ mem_univ i)
    pinned := by
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · rw [ho i (disjoint_left.mp fresh hi),hz i hi,add_zero,x.pinned i hi]
      rw [point,ite_eq_left hi,z.u.signs i hi]
    inside := by
      intro i hi
      have h : i ∈ z.survivingFace := hf.symm ▸ mem_sdiff.mpr ⟨mem_univ _,hi⟩
      rw [ho i (mem_sdiff.mp h).2,← hx]
      exact (abs_add_le _ _).trans ((add_le_add le_rfl (w.outside
        (fun hh => (mem_sdiff.mp h).2 (z.initial hh)))).trans (hb i (mem_sdiff.mp h).1)) }
  let l : SignedFace.Step x y := ⟨w.Dstar,z.u.J,fresh,rfl,hz,ho⟩
  refine ⟨y,rfl,rfl,hf,?_,l,rfl,rfl⟩
  have hv : s.d.v = (x.rows s.target).v := congrArg RowData.v hr
  have hafter (j) : z.u.after j = l.ratio j * (y.rows z.u.restricted.target).ell j := by
    have ha := z.u.after_eq j
    rw [z.u.hd,hr] at ha
    have hh := l.after s.target j
    rw [← ha,← show l.ratio j*(y.rows (l.rescale s.target)).ell j =
      l.ratio j*(y.rows z.u.restricted.target).ell j from rfl,← hh]
    change (x.rows s.target).after w.Dstar z.u.J (s.x+w.Dstar) z.u.ε j =
      (x.rows s.target).after w.Dstar z.u.J (x.x+w.Dstar) z.point j
    rw [hx]
    unfold RowData.after RowData.delta
    congr 1
    exact sum_congr rfl fun i hi => by rw [point,ite_eq_left hi]
  have hv' : z.u.restricted.v = (y.rows z.u.restricted.target).v := by
    funext j
    change onFace (s.d.v j) z.u.J = _
    rw [hv]
    exact l.normal s.target j
  have hg : z.u.restricted.ell = (y.rows z.u.restricted.target).ell := by
    funext j
    have hh : z.u.ρ j = l.ratio j := by
      rw [Signing.ρ,hv]
      exact l.ratio_mass s.target _
    change z.u.after j/z.u.ρ j = _
    rw [hafter,hh,mul_div_cancel_left₀ _ (l.ratio_pos j).ne']
  exact congrArg₂ (fun v ell => RowData.mk v ell z.u.restricted.target) hv' hg

end EarlyStep.Result
end Slicing.Paper
end
end

@[expose] public section

/-! # §9. A uniform gap through early, recent, and old retentions

The age charge counts only the late retentions which took place before
the old-age threshold. After that the score and target receive the same
relative factor. -/
noncomputable section
namespace Slicing.Paper
open scoped Classical
open Finset RealMove Slicing.Manuscript.Assign
variable {N n k : ℕ} {ι : Type*}

namespace Groups
variable (q : Groups N k ι) {i : ι}

def clock (i : ι) := ((min q.now q.lateStart:ℕ):ℝ)/T N^2 +
    ((min q.lateSteps (min (q.G i).age (oldAge N)):ℕ):ℝ)/(oldAge N:ℝ)

def lifetimeRatio (i : ι) := (3/4:ℝ)*Real.exp
  (-(6*Gap.potential (q.w i/q.p) (q.base i)) - 2*q.clock i)

def Lifetime (x : RowData n k) : Prop :=
  ∀ i ∈ q.I, ∀ j ∈ (q.G i).rows, q.lifetimeRatio i * x.target j ≤ |x.ell j|

include q in
theorem old_lower : 2 ≤ (oldAge N:ℝ) :=
  (by linarith only [q.ht] : 2 ≤ 100*T N).trans (Nat.le_ceil _)

theorem clock_early (h : q.now ≤ q.lateStart) (i) : q.clock i = q.now/T N^2 := by
  simp [clock,min_eq_left h,lateSteps,Nat.sub_eq_zero_of_le h]

theorem lifetime_early (h : q.now ≤ q.lateStart) (i) : q.lifetimeRatio i = q.reserveRatio i := by
  rw [lifetimeRatio,reserveRatio,q.clock_early h,mul_div_assoc]

theorem lifetime_iff (h : q.now ≤ q.lateStart) (x : RowData n k) :
    q.Lifetime x ↔ q.Reserve x := by
  simp only [Lifetime,Reserve,q.lifetime_early h]

theorem lifetime_pos (i : ι) : 0 < q.lifetimeRatio i := by unfold lifetimeRatio; positivity

theorem lifetime_high (hi : i ∈ q.I) : q.lifetimeRatio i ≤ 3/4 := by
  have h₁ := (Gap.potential_range (div_pos (q.weight_pos _ hi) q.pp) (q.base_pos i)).1
  have h₂ : 0 ≤ q.clock i := by unfold clock; positivity
  exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by linarith))

theorem lifetime_low (hi : i ∈ q.I) (ht : (q.lateStart:ℝ) ≤ T N^2) :
    3/4*Real.exp (-10) ≤ q.lifetimeRatio i := by
  have h₁ := (Gap.potential_range (div_pos (q.weight_pos _ hi) q.pp) (q.base_pos i)).2
  have hp := q.tp
  have hA := (by norm_num : (0:ℝ)<2).trans_le q.old_lower
  have ha : q.clock i ≤ 2 := by
    have hh : ((min q.now q.lateStart:ℕ):ℝ) / T N^2 ≤ 1 :=
      (div_le_one (by positivity)).mpr ((Nat.cast_le.mpr (min_le_right _ _)).trans ht)
    have hk : ((min q.lateSteps (min (q.G i).age (oldAge N)):ℕ):ℝ)/(oldAge N:ℝ) ≤ 1 :=
      (div_le_one hA).mpr (Nat.cast_le.mpr ((min_le_right _ _).trans (min_le_right _ _)))
    unfold clock
    linarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h₁,ha])) (by norm_num)

end Groups

namespace Signing
variable {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (a : Advance r) {i : ι} {j : Fin k}

theorem late_clock (he : s.q.lateStart ≤ s.q.now) (i : ι) :
    s.q.clock i + (if (s.q.G i).old N then 0 else 1/(oldAge N:ℝ)) ≤
      (u.groups a).clock (.inl i) := by
  have h : (u.groups a).lateSteps = s.q.lateSteps+1 := by
    change s.q.now+1-s.q.lateStart = s.q.now-s.q.lateStart+1
    omega
  unfold Groups.clock
  rw [h,min_eq_right he,min_eq_right (show (u.groups a).lateStart ≤ (u.groups a).now from
    he.trans (Nat.le_succ _))]
  change _ ≤ (s.q.lateStart:ℝ)/T N^2 +
    ((min (s.q.lateSteps+1) (min ((s.q.G i).age+1) (oldAge N)):ℕ):ℝ)/(oldAge N:ℝ)
  rw [add_assoc]
  apply add_le_add le_rfl
  split
  · rw [add_zero]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  next hh =>
    unfold Group.old at hh
    rw [← add_div,← Nat.cast_one (R:=ℝ),← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)

theorem late_margin_step (he : s.q.lateStart ≤ s.q.now) (hi : i ∈ s.q.I) :
    (u.groups a).lifetimeRatio (.inl i) ≤
      (1-(if (s.q.G i).old N then 0 else 1/(oldAge N:ℝ)))*
      ((1-r.gamma i)*s.q.lifetimeRatio i) := by
  let f := s.q.w i/s.q.p
  let g := (u.groups a).w (.inl i)/(u.groups a).p
  let b := s.q.base i
  let d := if (s.q.G i).old N then 0 else 1/(oldAge N:ℝ)
  have hf : 0 < f := div_pos (s.q.weight_pos _ hi) s.q.pp
  have hg : 0 < g := div_pos ((u.groups a).weight_pos _ ((u.groups_left a).mpr hi))
    (u.groups a).pp
  have hb : 0 < b := s.q.base_pos i
  have h₁ : r.gamma i ≤ 3*(Gap.potential g b-Gap.potential f b) :=
    Gap.step hf hg hb (u.decrease a hi)
  have h₂ : Real.exp (-(2*r.gamma i)) ≤ 1-r.gamma i :=
    Gap.exponential (Gap.gamma_bounds hf hb).1 ((Gap.gamma_le hf hb).trans (by norm_num))
  have hh : d ≤ 1/2 := by
    unfold d
    split
    · norm_num
    exact one_div_le_one_div_of_le (by norm_num) s.q.old_lower
  have h₃ := Gap.exponential (by unfold d; split <;> positivity : 0 ≤ d) hh
  refine le_trans ?_ (mul_le_mul h₃ (mul_le_mul_of_nonneg_right h₂
    (s.q.lifetime_pos i).le) (by have := s.q.lifetime_pos i; positivity)
    (show 0 ≤ 1-d by linarith only [hh]))
  change 3/4*Real.exp (-(6*Gap.potential g b)-2*(u.groups a).clock (.inl i)) ≤
    _ * (_ * (3/4*Real.exp (-(6*Gap.potential f b)-2*s.q.clock i)))
  rw [← mul_assoc,mul_comm _ ((3:ℝ)/4*_ ),mul_assoc,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  have h₄ : s.q.clock i + d ≤ (u.groups a).clock (.inl i) := u.late_clock a he i
  linarith only [h₁,h₄]

theorem late_retained (hi : i ∈ s.q.I) (hj : j ∈ (r.retained i).rows)
    (ho : j ∈ u.ordinary) (he : s.q.lateStart ≤ s.q.now)
    (hprev : s.q.Lifetime s.rows) (hδ : j ∈ r.keep → ¬ r.keptOld j → |u.delta j/w.g j| ≤ 1/(oldAge N:ℝ)) :
    (u.groups a).lifetimeRatio (.inl i)*u.nextTarget j ≤ |u.after j| := by
  have hq := r.retained_iff hi |>.mp hj
  have h₀ := hprev i hi j hq.1
  have hγ : r.gamma i ≤ 1/16 :=
    Gap.gamma_le (div_pos (s.q.weight_pos _ hi) s.q.pp) (s.q.base_pos _)
  have hs : (1-r.gamma i)*|s.rows.ell j| ≤ |w.g j| := by
    rw [← u.score_eq]
    exact le_of_not_gt hq.2.2.1
  have hd := (mul_le_mul_of_nonneg_left h₀
    (by linarith only [hγ] : 0 ≤ 1-r.gamma i)).trans hs
  have ht : 0 < s.rows.target j := (r.rows.eq1 i hi).positive _ hq.1
  have hm := u.late_margin_step a he hi
  have hk : j ∈ r.keep := (mem_inter.mp hj).2
  by_cases hold : (s.q.G i).old N
  · have hold' : r.keptOld j := (r.old_iff hi hq.1).mpr ⟨he,hold⟩
    rw [ite_eq_left hold,sub_zero,one_mul] at hm
    have h₁ := mul_le_mul_of_nonneg_right hm ht.le
    have h₂ : (u.groups a).lifetimeRatio (.inl i)*s.target j ≤ |w.g j| := by
      change _ * s.rows.target j ≤ _
      linarith only [h₁,hd]
    have h₃ := (show (0:ℝ) ≤ 3/4 by norm_num).trans (u.success_factor ho).1
    rw [(u.old_ratio ho hk hold').1,u.factorization ho,abs_mul,abs_of_nonneg h₃,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ h₃
  have hno : ¬ r.keptOld j := fun h => hold ((r.old_iff hi hq.1).mp h).2
  rw [ite_eq_right hold] at hm
  rw [u.success_target ho,ite_eq_right (fun h => hno h.2),r.retain_target hi hj,
    ite_eq_right (fun h => hold h.2),u.score_eq]
  rcases max_choice (s.rows.target j) |w.g j| with h|h
  · rw [h]
    have h₁ := mul_le_mul_of_nonneg_right hm ht.le
    have ht' : 1 ≤ (oldAge N:ℝ) := by linarith only [s.q.old_lower]
    have h₂ := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr
      ((div_le_one (zero_lt_one.trans_le ht')).mpr ht'))
    have h₃ := mul_le_mul_of_nonneg_right (show 1-1/(oldAge N:ℝ) ≤ |1+u.delta j/w.g j| by
      linarith only [le_abs_self (1+u.delta j/w.g j),neg_le_abs (u.delta j/w.g j),hδ hk hno])
      (abs_nonneg (w.g j))
    rw [u.factorization ho,abs_mul]
    linarith only [h₁,h₂,h₃]
  rw [h]
  exact (mul_le_mul_of_nonneg_right ((u.groups a).lifetime_high ((u.groups_left a).mpr hi))
    (abs_nonneg _)).trans (u.success_gap ho)

theorem lateReserve (h : u.Surviving) (he : s.q.lateStart ≤ s.q.now)
    (hprev : s.q.Lifetime s.rows) (hδ : ∀ j ∈ u.ordinary, j ∈ r.keep → ¬ r.keptOld j → |u.delta j/w.g j| ≤ 1/(oldAge N:ℝ)) :
    (u.groups a).Lifetime u.restricted := by
  intro i hi j hj
  change _ * (u.nextTarget j/u.ρ j) ≤ |u.after j/u.ρ j|
  rw [abs_div,abs_of_pos (h.1 j),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (h.1 j).le
  cases i
  · obtain ⟨hh,ho⟩ := (u.advanced_left a).mp hj
    exact u.late_retained a ((u.groups_left a).mp hi) hh ho he hprev (hδ _ ho)
  obtain ⟨hh,ho⟩ := (u.advanced_right a).mp hj
  obtain ⟨_,ht,hg⟩ := u.new_gap ho (r.mem_new.mp hh).1
  exact (mul_le_mul_of_nonneg_right ((u.groups a).lifetime_high hi) ht.le).trans hg

theorem late_upper (h : u.Surviving) (hj : j ∈ u.ordinary)
    (hno : ¬(j ∈ r.keep ∧ r.keptOld j)) :
    |u.restricted.ell j| ≤ 2*u.restricted.target j := by
  have ht : |w.g j| ≤ u.nextTarget j := by
    rw [u.success_target hj,ite_eq_right hno,← u.score_eq,Proposal.target]
    split
    · exact le_rfl
    next hn =>
      have h₀ : j ∈ r.keep :=
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(u.mem_ordinary.mp hj).1⟩,hn⟩
      rw [ite_eq_right (fun ho => hno ⟨h₀,ho⟩)]
      exact le_max_right _ _
  have hh := u.success_factor hj
  have hs : |1+u.delta j/w.g j| ≤ 2 := abs_le.mpr ⟨by linarith only [hh],by linarith only [hh]⟩
  change |u.after j/u.ρ j| ≤ 2*(u.nextTarget j/u.ρ j)
  rw [abs_div,abs_of_pos (h.1 j),← mul_div_assoc,u.factorization hj,abs_mul,mul_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul hs ht (abs_nonneg _) (by norm_num)) (h.1 j).le

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # Early induction, from the incoming face to (1)–(3) and (16)

For the concrete outgoing input the group history is extended by the
new levels, and the rows, scores and targets are in surviving units.
At the first late preparation the ordinary column test changes, so
the last clause applies specifically to early outgoing inputs. -/
noncomputable section
namespace Slicing.Paper.EarlyStep
open scoped Classical
open Finset RealMove Signing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C d' R : ℝ}
  {a : EarlyStep P b ε G} {o : OrderData N n k} {next : NextRates P}

namespace Result
variable (z : a.Result w o next C)
  (hwait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart)

theorem lifetime (hprev : s.q.Lifetime s.rows) :
    (z.nextInput hwait).q.Lifetime (z.nextInput hwait).rows := by
  apply ((z.nextInput hwait).q.lifetime_iff
    (show s.q.now+1 ≤ s.q.lateStart from a.start.before) _).mpr
  exact z.reserve hwait ((s.q.lifetime_iff a.start.before.le _).mp hprev)

theorem eq13 (hprev : s.q.Lifetime s.rows) (ht : (s.q.lateStart:ℝ) ≤ T N^2)
    (hc₁ : s.c₁ ≤ 3/4*Real.exp (-10)) (hc : 1342177280 ≤ a.C)
    (hd : 1 ≤ d') (hr : a.one = true → a.last = false → P.drad ≤ d') :
    (z.nextInput hwait).q.Rows (z.nextInput hwait).rows s.c₁ a.C d' := by
  have h₁ : levelFactor N P.drad a.one a.last 1 ≤ d' := by
    rw [levelFactor]
    split
    next h =>
      cases hl : a.last
      · simpa [phaseOneFactor] using
          (show min P.drad ((T N)^(1/4:ℝ)) ≤ d' from (min_le_left _ _).trans (hr h hl))
      simpa [phaseOneFactor] using hd
    exact hd
  exact z.rows hwait ((s.q.lifetime_iff a.start.before.le _).mp hprev)
    ((Nat.cast_le.mpr (show s.q.now+1 ≤ s.q.lateStart from a.start.before)).trans ht)
    (hc₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num))) hc h₁

end Result

set_option maxHeartbeats 1800000 in
theorem run_next (a : EarlyStep P b ε G) (o : OrderData N n k) (next : NextRates P)
    (hsize : ∀ w : Move s.data, a.deletedBound w < a.face.card)
    (hR : 0 ≤ R) (hC : 3*R+4 ≤ C) (hx : ∀ w : Move s.data, Exit P w R)
    (hwait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart)
    (hδ : 1 ≤ a.tune.δ*L N) (hprev : s.q.Lifetime s.rows) (ht : (s.q.lateStart:ℝ) ≤ T N^2)
    (hc₁ : s.c₁ ≤ 3/4*Real.exp (-10)) (hc : 1342177280 ≤ a.C)
    (hd : 1 ≤ d') (hr : a.one = true → a.last = false → P.drad ≤ d') :
    ∃ (w : Move s.data) (z : a.Result w o next C),
      let y := z.nextInput hwait
      y.data.d.betaPlus ≤ y.q.B ∧
      0 < y.q.B ∧ s.q.p*s.q.B ≤ y.q.p*y.q.B ∧
      y.q.Lifetime y.rows ∧ y.q.Rows y.rows s.c₁ a.C d' ∧
      (∀ u : ℝ, 1 ≤ u →
        (∑ i ∈ y.q.eligible with y.q.w i ≤ u*y.q.p, y.q.w i) ≤ 108*(u*y.q.p)*y.q.levelScale ∧
        (∑ i ∈ y.q.eligible with u*y.q.p < y.q.w i, y.q.size i) ≤ 108*a.C*y.q.B*y.q.levelScale/u ∧
        (∑ i ∈ y.q.eligible, y.q.w i) ≤ 15*y.q.p*y.q.mStar ∧
        (∑ i ∈ y.q.eligible with (y.q.G i).old N, y.q.w i) ≤ y.q.p/L N^20) ∧
      (z.exceptions hwait hδ).Matches y.d ∧
      (a.outgoing.early → (z.exceptions hwait hδ).Caps b a.outgoing a.C) := by
  classical
  obtain ⟨w,⟨z⟩⟩ := a.run o next hsize hR hC hx
  have hrows := z.eq13 hwait hprev ht hc₁ hc hd hr
  exact ⟨w,z,z.next_beta hwait,z.next_positive hwait,z.next_product hwait,
    z.lifetime hwait hprev,hrows,fun _ hu => (z.nextInput hwait).q.eq2 hrows hu,
    z.matchesNext hwait hδ,z.caps hwait hδ⟩

end Slicing.Paper.EarlyStep
end
end

@[expose] public section

/-! # End of the proof. Telescoping the early ordinary columns

The same bound controls the number of columns removed in constructing
the signing and the change of the squared mass on the surviving face. -/
noncomputable section
namespace Slicing.Paper.EarlyStep
open Finset RealMove Signing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {P : Height.Params s.data} {b : RowWidths N} {ε G C : ℝ}
  {o : OrderData N n k} {next : NextRates P}

section
variable (a : EarlyStep P b ε G) (w : Move s.data)

theorem ordinary_sub : a.ordinaryColumns w ⊆ (a.proposal w).F₁ :=
  fun _ hi => (mem_inter.mp (mem_filter.mp hi).1).2

theorem ordinary_mass :
    ((a.ordinaryColumns w).card:ℝ)*b.W₁^2 ≤
      ∑ i ∈ a.ordinaryColumns w, (a.proposal w).colMass i := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hi => (mem_filter.mp hi).2.le

theorem proposal_mass :
    (∑ i ∈ (a.proposal w).F₁, (a.proposal w).colMass i) ≤
      s.q.ordinaryMass s.rows + a.C*(a.proposal w).charged := by
  rw [← (a.levels w).upper]
  exact (a.proposal w).total_mass

theorem ordinary_bound :
    ((a.ordinaryColumns w).card:ℝ)*b.W₁^2 ≤
      s.q.ordinaryMass s.rows + a.C*(a.proposal w).charged :=
  (a.ordinary_mass w).trans ((sum_le_sum_of_subset_of_nonneg
    (a.ordinary_sub w) (fun i _ _ => (a.proposal w).colMass_nn i)).trans (a.proposal_mass w))

include a in
theorem W₁_pos : 0 < b.W₁ := by
  have hp := price_pos (zero_lt_one.trans_le s.q.hl)
    (lt_of_lt_of_le (by norm_num) s.q.ht) b.hd
  have ht := s.q.tp
  have hc := b.hw
  have he := b.he
  unfold RowWidths.W₁ RowWidths.δ₁
  positivity

theorem deleted_bound :
    a.deletedBound w ≤ a.coordinateBound w.E w.V +
      (s.q.ordinaryMass s.rows + a.C*(a.proposal w).charged)/b.W₁^2 :=
  add_le_add le_rfl ((le_div_iff₀ (sq_pos_of_pos a.W₁_pos)).mpr (a.ordinary_bound w))
end

namespace Result
variable {a : EarlyStep P b ε G}
  (z : a.Result w o next C)
  (hwait : a.one = true → s.q.now+1+⌈150*T N⌉₊ ≤ s.q.lateStart)

theorem surviving_sub : z.survivingFace ⊆ (a.proposal w).F₁ := by
  intro i hi
  obtain ⟨hf,hj⟩ := mem_sdiff.mp hi
  exact by_contra fun hn => hj (z.frame (mem_sdiff.mpr ⟨hf,hn⟩))

theorem surviving_mass :
    (z.nextInput hwait).q.ordinaryMass (z.nextInput hwait).rows ≤
      ∑ i ∈ z.survivingFace, (a.proposal w).colMass i := by
  rw [Groups.ordinaryMass]
  rw [← sum_subset (subset_univ z.survivingFace) (fun i _ hi => by
    apply sum_eq_zero
    intro j _
    change ((z.nextInput hwait).d.v j i / _) ^ 2 = _
    rw [z.next_padded hwait j i hi,zero_div]; norm_num)]
  apply sum_le_sum
  intro i hi
  have ho : (z.nextInput hwait).q.ordinary = z.u.ordinary :=
    z.u.groups_ordinary (z.advance hwait)
  rw [ho,z.next_rows]
  have hsub : z.u.ordinary ⊆ univ \ (a.proposal w).X :=
    fun _ hj => mem_sdiff.mpr ⟨mem_univ _,(z.u.mem_ordinary.mp hj).1⟩
  unfold Proposal.colMass
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
  apply sum_le_sum
  intro j hj
  rw [z.restricted_c i (mem_sdiff.mp hi).2,z.u.early_target a.start.before hj]
  exact le_rfl

theorem ordinary_telescope (he : a.outgoing.early) :
    ((a.ordinaryColumns w).card:ℝ)*b.W₁^2 +
      (z.nextInput hwait).q.ordinaryMass (z.nextInput hwait).rows ≤
    s.q.ordinaryMass s.rows + a.C*(a.proposal w).charged := by
  have hd : Disjoint (a.ordinaryColumns w) z.survivingFace :=
    disjoint_left.mpr fun _ hi hf => (mem_sdiff.mp hf).2 (z.ordinary he hi)
  refine le_trans (add_le_add (a.ordinary_mass w) (z.surviving_mass hwait)) ?_
  rw [← sum_union hd]
  exact (sum_le_sum_of_subset_of_nonneg (union_subset (a.ordinary_sub w) z.surviving_sub)
    (fun i _ _ => (a.proposal w).colMass_nn i)).trans (a.proposal_mass w)

theorem fixed_telescope (he : a.outgoing.early) :
    (z.u.J.card:ℝ)*b.W₁^2 + (z.nextInput hwait).q.ordinaryMass (z.nextInput hwait).rows ≤
    a.coordinateBound w.E w.V*b.W₁^2 + s.q.ordinaryMass s.rows + a.C*(a.proposal w).charged := by
  have hf := mul_le_mul_of_nonneg_right (z.fixed he) (sq_nonneg b.W₁)
  rw [deletedBound,add_mul] at hf
  linarith only [hf,z.ordinary_telescope hwait he]

end Result
end Slicing.Paper.EarlyStep
end
end

@[expose] public section

/-! # §§7,13. Bound each moving or stopped deletion in units of λ². -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper
open Finset Signing
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {P : Height.Params s.data} {b : RowWidths N} {ε G C Λ : ℝ}
  {o : OrderData N n k} {next : NextRates P}

open Reserved Manuscript.Marks
namespace EarlyStep
variable (a : EarlyStep P b ε G)

theorem moving_floor (hfit : Real.sqrt b.J*b.cu ≤ b.cw*b.ce*T N) :
    b.Wu .first ≤ b.Wu a.outgoing := by
  have ht : 1 < T N := by linarith only [s.q.ht]
  have hl := zero_lt_one.trans_le s.q.hl
  have hp := price_pos hl ht b.hd
  have hu := b.hu
  have hj : 1 ≤ Real.sqrt b.J := by simpa using Real.sqrt_le_sqrt b.hj
  have hh : 0 ≤ b.Wu .first := by unfold RowWidths.Wu; positivity
  have h₁ : b.Wu .first ≤ b.Wu .second :=
    (le_mul_of_one_le_left hh hj).trans_eq b.restart₁
  have h₂ := (le_mul_of_one_le_left (hh.trans h₁) hj).trans (b.restart₂ hl ht hfit)
  cases a.outgoing
  · exact le_rfl
  · exact h₁
  · exact h₁.trans h₂
  exact h₁

def markFactor (b : RowWidths N) (l₀ : ℕ) := 8*((l₀:ℝ)+41)*b.J/b.cu^2 + 1

theorem factor_ge : 1 ≤ markFactor b a.tune.l₀ := by
  have hj := zero_lt_one.trans_le b.hj
  unfold markFactor
  exact le_add_of_nonneg_left (by positivity)

theorem perMark_price (hfit : Real.sqrt b.J*b.cu ≤ b.cw*b.ce*T N)
    (hW : 1 ≤ b.W₀^2*a.tune.δ^2*L N^34) :
    a.perMark*(Paper.price N b.D)^2 ≤ markFactor b a.tune.l₀*s.q.p := by
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have hp := s.d.p_pos
  have hd := a.tune.hδ
  have hc := b.hw
  have he := b.he
  have hu := b.hu
  have hj := zero_lt_one.trans_le b.hj
  have ht' : 1 < T N := by linarith only [s.q.ht]
  have hpr := price_pos hl ht' b.hd
  have hx := (Paper.price_bounds s.q.hl ht' b.hd).2
  have hw : 0 < b.W₀ := by unfold RowWidths.W₀ RowWidths.δ₀; positivity
  have hf : 0 < b.Wu .first := by unfold RowWidths.Wu; positivity
  have hr : a.tune.δ*L N^17 / Real.sqrt s.d.p ≤
      a.tune.δ*RowWidths.σ N s.d.p*2^EarlyPlan.extra N := by
    rw [RowWidths.σ,← mul_div_assoc,← mul_div_assoc,mul_one,div_div]
    simpa only [tail,EarlyPlan.extra,Nat.cast_ofNat] using early_ratio hl hp hd
  have hn : (a.tune.l₀:ℝ)+EarlyPlan.extra N ≤ ((a.tune.l₀:ℝ)+41)*T N := by
    have he' : (EarlyPlan.extra N:ℝ) ≤ 41*T N := by
      simpa only [tail,EarlyPlan.extra,T,Nat.cast_ofNat,show (2:ℝ)*20+1=41 by norm_num]
        using tail_le (L:=L N) s.q.tg 20
    linarith only [he',le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) a.tune.l₀) s.q.tg]
  rw [perMark,markFactor,add_mul,add_mul,one_mul,← s.hp]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_pos hf) (pow_le_pow_left₀ hf.le (a.moving_floor hfit) 2))
        (by norm_num : (0:ℝ) ≤ 4)) hn (by positivity) (by positivity)) (sq_nonneg _)).trans_eq ?_
    rw [RowWidths.Wu,div_pow,mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hj.le]
    field_simp; norm_num
  exact (mul_le_mul_of_nonneg_right ((reserve_le hl hp hd hw hr).trans (div_le_self hp.le hW))
    (sq_nonneg _)).trans (mul_le_of_le_one_right hp.le (pow_le_one₀ hpr.le hx))

end EarlyStep
end Slicing.Paper
end
end
