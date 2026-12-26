module

public import Slicing.LevelsBoot

@[expose] public section

/-! # Phase two through activation of the final penalty
For a combined radial and score penalty it suffices to have the
symmetric variation estimate (7) on the still-free coordinates.
The strip bootstrap absorbs this term before lifting to a covariance. -/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.Frame Slicing.Strip
variable {n k : ℕ} {x : Allowance n k} {P : (Fin n → ℝ) → ℝ}
    {m B δ A : ℝ} {v : Fin n → ℝ}

def SymmetricPenalty (w : Optimum x P) (δ : ℝ) : Prop :=
  ∀ u : Fin n → ℝ, (∀ i, (u i)^2 ≤ cutCap w.large x.test.cap i) →
    P (w.D+u) + P (w.D-u) - 2*P w.D ≤
      2*δ*∑ j, Real.log (1 + (response x.test u j)^2 / regular x.test w.D j)

theorem Optimum.shift_feasible (w : Optimum x P)
    (hcap : x.test.cap ≤ (x.test.rad/2)^2)
    (hv : ∀ i, (v i)^2 ≤ cutCap w.large x.test.cap i) :
    ∀ i, |(w.D + v) i| ≤ x.test.rad := by
  intro i
  rw [Pi.add_apply]
  by_cases hi : i ∈ w.large
  · have he : (v i)^2 ≤ 0 := by simpa [cutCap,hi] using hv i
    rw [sq_eq_zero_iff.mp (he.antisymm (sq_nonneg _)),add_zero]
    exact w.feasible _
  have hu : |w.D i| ≤ x.test.rad/8 := le_of_not_gt
    (fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩))
  have h' : (v i)^2 ≤ x.test.cap := by simpa [cutCap,hi] using hv i
  have hv' := abs_le_of_sq_le_sq (h'.trans hcap)
    (div_nonneg x.test.rad_nn (by norm_num))
  exact (abs_add_le _ _).trans (by linarith only [hu,hv',x.test.rad_nn])

theorem shift_scaled (w : Optimum x P)
    (hv : ∀ i, m^2 * (v i)^2 ≤ cutCap w.large x.test.cap i)
    {s : ℝ} (hs : |s| ≤ m) (i : Fin n) :
    ((s • v) i)^2 ≤ cutCap w.large x.test.cap i := by
  rw [Pi.smul_apply,smul_eq_mul,mul_pow,← sq_abs s]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hs 2) (sq_nonneg _)).trans (hv i)

theorem shift_upper (w : Optimum x P)
    (ha : 0 ≤ x.test.ap) (hp : 6*x.test.ap ≤ x.test.p)
    (hn : 0 ≤ P w.D) (hδ : w.delta ≤ B)
    (hcap : x.test.cap ≤ (x.test.rad/2)^2)
    (hv : ∀ i, m^2 * (v i)^2 ≤ cutCap w.large x.test.cap i)
    (r s y : ℝ) (hs : |s*r| ≤ m) (hy : |y*r| ≤ m) :
    plane x.test w.D (r • v) s y ≤ B + 5/4*x.test.p*m^2*sqLen v := by
  have he (i) : y^2 * ((r • v) i)^2 ≤ x.test.cap := by
    have h' := shift_scaled w hv hy i
    rw [Pi.smul_apply,smul_eq_mul,mul_pow,mul_pow,mul_assoc] at h'
    rw [Pi.smul_apply,smul_eq_mul,mul_pow]
    apply h'.trans
    unfold cutCap
    split
    · exact x.test.cap_nn
    exact le_rfl
  have hm : ∀ i, |(w.D+s • (r • v)) i| ≤ x.test.rad := by
    rw [smul_smul]
    exact w.shift_feasible hcap (shift_scaled w hv hs)
  apply (w.line_upper _ hm he ha hn).trans
  apply add_le_add hδ
  have hpp : 0 ≤ x.test.p := by linarith only [ha,hp]
  have hsq : (y*r)^2 ≤ m^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hlen : sqLen (r • v) = r^2*sqLen v := by simp [sqLen,mul_pow,mul_sum]
  rw [hlen,← mul_assoc, mul_assoc (_+_) (y^2), ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith only [hp]) hsq (sq_nonneg _) (by positivity)) (sqLen_nonneg _)

theorem Optimum.late_line (w : Optimum x P)
    (ha : 0 ≤ x.test.ap) (hp : 6*x.test.ap ≤ x.test.p)
    (hn : 0 ≤ P w.D) (hb : 0 ≤ B) (hδ : w.delta ≤ B)
    (hcap : x.test.cap ≤ (x.test.rad/2)^2)
    (hsym : SymmetricPenalty w δ) (hd : 0 ≤ δ) (hsmall : δ*waveFactor m ≤ 1/2)
    (hm : 1 ≤ m) (hv : ∀ i, m^2*(v i)^2 ≤ cutCap w.large x.test.cap i) :
    (∑ j, Real.log (1 + (response x.test v j)^2 / regular x.test w.D j)) ≤
      8*B/m + 10*m*x.test.p*sqLen v := by
  have hpp : 0 ≤ x.test.p := by linarith only [ha,hp]
  have hlen := sqLen_nonneg v
  have hm₀ := zero_lt_one.trans_le hm
  have he : 8*B/m + 10*m*x.test.p*sqLen v =
      8*(B + 5/4*x.test.p*m^2*sqLen v)/m := by field_simp; ring
  rw [he]
  have hsum : Hline x.test w.D v 1 =
      ∑ j, Real.log (1 + (response x.test v j)^2 / regular x.test w.D j) := by
    simp only [Hline,one_mul]
  rw [← hsum]
  apply Hline_boot ha hm (by positivity) hd hsmall _
    (fun r s y _ => shift_upper w ha hp hn hδ hcap hv r s y)
  intro t ht
  have hp₁ := w.line_zero (t • v) (s := 1)
    (by rw [one_smul]; exact w.shift_feasible hcap (shift_scaled w hv ht))
  have hp₂ := w.line_zero ((-t) • v) (s := 1)
    (by rw [one_smul]; exact w.shift_feasible hcap (shift_scaled w hv (by simpa using ht)))
  have hg := hsym _ (shift_scaled w hv ht)
  rw [Hline_smul] at hg
  rw [one_smul] at hp₁ hp₂
  rw [neg_smul,← sub_eq_add_neg] at hp₂
  rw [neg_smul]
  linarith only [hp₁,hp₂,hg]

theorem Optimum.late_covariance (w : Optimum x P)
    (ha : 0 ≤ x.test.ap) (hp : 6*x.test.ap ≤ x.test.p)
    (hn : 0 ≤ P w.D) (hb : 0 ≤ B) (hδ : w.delta ≤ B)
    (hcap : x.test.cap ≤ (x.test.rad/2)^2)
    (hsym : SymmetricPenalty w δ) (hd : 0 ≤ δ) (hsmall : δ*waveFactor m ≤ 1/2)
    (hm : 1 ≤ m) {S : Cov n}
    (hs : Frame.feasible (fun i => cutCap w.large x.test.cap i / m^2) S) :
    logGain x.test.normal (regular x.test w.D) S ≤
      167772160*(2*B)/m + 4*m*x.test.p*S.trace := by
  have hpp : 0 ≤ x.test.p := by linarith only [ha,hp]
  have hd' (i) : cutCap w.large x.test.cap i ≤ x.test.cap := by
    unfold cutCap
    split
    · exact x.test.cap_nn
    exact le_rfl
  have hg : x.gap w.D 0 ≤ 8*B := by
    rw [w.split_delta] at hδ
    linarith only [hδ,hn,hb,mul_nonneg ha (sqLen_nonneg w.D)]
  rw [show 167772160*(2*B) = 41943040*(8*B) by ring]
  apply w.gain_at_height hm hpp hg hd' hs
  intro hr v hv
  have hr' := zero_lt_one.trans_le hr
  have hl := waveFactor_mono hr' (div_le_self (zero_le_one.trans hm) (by norm_num))
  apply w.late_line ha hp hn hb hδ hcap hsym hd
    ((mul_le_mul_of_nonneg_left hl hd).trans hsmall) hr
  intro i
  rw [mul_comm]
  exact (le_div_iff₀ (sq_pos_of_pos hr')).mp (hv i)

theorem Optimum.late_levels (w : Optimum x P) {L M Γ : ℝ}
    (ha : 0 ≤ x.test.ap) (hp : 6*x.test.ap ≤ x.test.p)
    (hn : 0 ≤ P w.D) (hb : 0 ≤ B) (hδ : w.delta ≤ B)
    (hcap : x.test.cap ≤ (x.test.rad/2)^2)
    (hsym : SymmetricPenalty w δ) (hd : 0 ≤ δ) (hsmall : δ*waveFactor M ≤ 1/2)
    (hp' : 0 < x.test.p) (hΓ : 0 < Γ) (he : x.test.cap = Γ/x.test.p^2)
    (hM : 2 ≤ M) (ht : 1 ≤ Real.log L) (hm : M ≤ L^2) :
    AtLevels x.test w.D w.large (dyadicLevels M) (fun _ => 1) (2*B)
      (167772160*x.test.p*(2*B)/Γ * (6*Real.log L)) := by
  have hM' : 1 ≤ M := by linarith only [hM]
  apply phase_two_levels (by positivity) hp' hΓ he _ hM' ht hm
  intro h hh S hs
  have hₘ : (1:ℝ) ≤ max 2 h := le_max_of_le_left (by norm_num)
  have hₘ' : max 2 h ≤ M := max_le hM (dyadic_bounds hM' hh).2
  have ha' := waveFactor_mono (zero_lt_one.trans_le hₘ) hₘ'
  exact w.late_covariance ha hp hn hb hδ hcap hsym hd
    ((mul_le_mul_of_nonneg_left ha' hd).trans hsmall) hₘ hs

/-- The O(1/T) scale of (7) suffices for all heights up to L². -/
theorem wave_small {L M : ℝ} (ht : 1 ≤ Real.log L)
    (hM : 0 < M) (hm : M ≤ L^2) (hd : 0 ≤ δ)
    (hs : δ * Real.log L ≤ 1 / (2*(1+6*Real.pi))) :
    δ*waveFactor M ≤ 1/2 := by
  have hl := Real.log_le_log hM hm
  rw [Real.log_pow] at hl
  push_cast at hl
  have h : 2*Real.log M + 2 ≤ 6*Real.log L := by linarith only [hl,ht]
  have he : waveFactor M ≤ Real.log L * (1+6*Real.pi) := by
    unfold waveFactor
    linarith only [ht,mul_le_mul_of_nonneg_right h Real.pi_pos.le]
  have hh := (le_div_iff₀ (by positivity : 0 < 2*(1+6*Real.pi))).mp hs
  exact (mul_le_mul_of_nonneg_left he hd).trans (by linarith only [hh])

end Slicing.RealMove
