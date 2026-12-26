module

public import Slicing.LevelsWave

@[expose] public section

/-! # Symmetric logarithmic comparison in §6, without random shifts
Use the harmonic envelope on the strip at the scale that maximizes
H(y)/y. The factor log m multiplies only the symmetric penalty term. -/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.StopLog Slicing.Strip
variable {n k : ℕ} {x : LogTest n k} {D v : Fin n → ℝ} {m δ A : ℝ}

def Hline (x : LogTest n k) (D v : Fin n → ℝ) (r : ℝ) :=
  ∑ j, Real.log (1 + (r * response x v j)^2 / regular x D j)

theorem Hline_nonneg (x : LogTest n k) (D v : Fin n → ℝ) (r : ℝ) :
    0 ≤ Hline x D v r :=
  sum_nonneg fun _ _ => Real.log_nonneg
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (reg_pos _ _ _).le))

theorem Hline_continuous (x : LogTest n k) (D v : Fin n → ℝ) :
    Continuous (Hline x D v) := by
  apply continuous_finsetSum
  intro j _
  apply Continuous.log (by fun_prop)
  intro r
  have h := reg_pos x D j
  positivity

theorem Hline_mono (x : LogTest n k) (D v : Fin n → ℝ) {u r : ℝ} (h : |u| ≤ r) :
    Hline x D v u ≤ Hline x D v r := by
  apply sum_le_sum
  intro j _
  have hg := reg_pos x D j
  apply Real.log_le_log (by positivity)
  rw [mul_pow, mul_pow r]
  have hs := pow_le_pow_left₀ (abs_nonneg u) h 2
  rw [sq_abs] at hs
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) hg.le)

theorem Hline_smul (x : LogTest n k) (D v : Fin n → ℝ) (r : ℝ) :
    (∑ j, Real.log (1 + (response x (r • v) j)^2 / regular x D j)) =
      Hline x D v r := by
  simp only [Hline,response,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm (x.normal _ _) r]

theorem Hline_max (x : LogTest n k) (D v : Fin n → ℝ) (hm : 1 ≤ m) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ m ∧ Hline x D v 1 ≤ Hline x D v r / r ∧
      ∀ s : ℝ, |s| ≤ m/r → Hline x D v (s*r) ≤ Hline x D v r * max 1 |s| := by
  have hc : ContinuousOn (fun r => Hline x D v r / r) (Set.Icc 1 m) :=
    (Hline_continuous x D v).continuousOn.div continuousOn_id
      (fun _ hr => (zero_lt_one.trans_le hr.1).ne')
  obtain ⟨r,⟨hr,hr'⟩,h⟩ := isCompact_Icc.exists_isMaxOn ⟨1,le_rfl,hm⟩ hc
  have hr₀ := zero_lt_one.trans_le hr
  have h1 := h (show (1:ℝ) ∈ Set.Icc 1 m from ⟨le_rfl,hm⟩)
  change Hline x D v 1 / 1 ≤ Hline x D v r / r at h1
  simp only [div_one] at h1
  refine ⟨r,hr,hr',h1,fun s hs => ?_⟩
  have hsr := (le_div_iff₀ hr₀).mp hs
  have he : |s*r| = |s| * r := by rw [abs_mul,abs_of_pos hr₀]
  have hn := Hline_nonneg x D v r
  rcases le_total (|s| *r) 1 with hl | hl
  · exact (Hline_mono _ _ _ (he.trans_le hl)).trans
      ((h1.trans (div_le_self hn hr)).trans (le_mul_of_one_le_right hn (le_max_left _ _)))
  have hpos := zero_lt_one.trans_le hl
  have hsr' := (div_le_iff₀ hpos).mp (h (show |s| *r ∈ Set.Icc 1 m from ⟨hl,hsr⟩))
  rw [show Hline x D v r / r * (|s| *r) = Hline x D v r * |s| by field_simp] at hsr'
  exact (Hline_mono _ _ _ he.le).trans
    (hsr'.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hn))

theorem plane_cont (x : LogTest n k) (D v : Fin n → ℝ) :
    Continuous (fun p : Space 1 × ℝ => plane x D v (p.1 0) p.2) := by
  unfold plane
  refine Continuous.sub (Continuous.sub (Continuous.sub ?_ continuous_const)
    (by fun_prop)) (by fun_prop)
  apply continuous_finsetSum
  intro j _
  apply Continuous.log (by fun_prop)
  intro z
  have h := x.eps_pos
  positivity

theorem plane_trace (x : LogTest n k) (D v : Fin n → ℝ) (z : Space 1) (y : ℝ) :
    ∃ L, Trace line z y (fun z t => plane x D v (z 0) t) L ∧ 0 ≤ L :=
  f_trace (eval x D) (response x v) x.eps_pos (oriented x D v)
    (3/2*x.ap*sqLen v) z y

theorem pair_lower (x : LogTest n k) (D v : Fin n → ℝ) (r : ℝ) (ha : 0 ≤ x.ap) :
    2*Hline x D v r ≤ plane x D (r • v) 0 1 + plane x D ((-r) • v) 0 1 := by
  rw [plane_one,plane_one,Hline_smul,Hline_smul]
  have hn : Hline x D v (-r) = Hline x D v r := by simp [Hline]
  rw [hn,two_mul]
  exact add_le_add (le_add_of_nonneg_right (mul_nonneg (by positivity) (sqLen_nonneg _)))
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (sqLen_nonneg _)))

/-- A deterministic form of the comparison (29). The symmetric shift
bound is required only along one direction. The outer estimate can
come from a rank-one covariance test at all smaller heights. -/
theorem Hline_boot (ha : 0 ≤ x.ap) (hm : 1 ≤ m) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hsmall : δ * waveFactor m ≤ 1/2)
    (hbottom : ∀ t : ℝ, |t| ≤ m → plane x D (t • v) 1 0 +
      plane x D ((-t) • v) 1 0 ≤ 2*δ*Hline x D v t)
    (hbox : ∀ r s y : ℝ, 0 ≤ y → |s*r| ≤ m → |y*r| ≤ m →
      plane x D (r • v) s y ≤ A) :
    Hline x D v 1 ≤ 8*A/m := by
  obtain ⟨r,hr,hr',h1,hg⟩ := Hline_max x D v hm
  have hr₀ := zero_lt_one.trans_le hr
  have hm₀ := zero_lt_one.trans_le hm
  have hm' := (one_le_div hr₀).mpr hr'
  have hn := Hline_nonneg x D v r
  let F (s y : ℝ) := plane x D (r • v) s y + plane x D ((-r) • v) s y
  have hmul (s : ℝ) (hs : |s| ≤ m/r) : |s*r| ≤ m := by
    rw [abs_mul,abs_of_pos hr₀]
    exact (le_div_iff₀ hr₀).mp hs
  have h : F 0 1 ≤ 2*δ*Hline x D v r * waveFactor (m/r) + 4*(2*A)/(m/r) := by
    apply estimate_wave F hm' (by positivity) (by positivity)
      ((plane_cont _ _ _).add (plane_cont _ _ _))
    · intro z y _ _ _
      obtain ⟨L,hL,hL'⟩ := plane_trace x D (r • v) z y
      obtain ⟨M,hM,hM'⟩ := plane_trace x D ((-r) • v) z y
      exact ⟨_,hL.add hM,add_nonneg hL' hM'⟩
    · intro s hs
      have he (p : ℝ) : plane x D (p • v) s 0 = plane x D ((s*p) • v) 1 0 := by
        have hresp (t) (j) : response x (t • v) j = t*response x v j := by
          simp only [response,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm (x.normal _ _) t]
        have hor (t) : oriented x D (t • v) = t*oriented x D v := by
          simp only [oriented,Pi.smul_apply,smul_eq_mul,mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        have hlen (t) : sqLen (t • v) = t^2*sqLen v := by
          simp [sqLen,mul_pow,mul_sum]
        simp only [plane,hresp,hor,hlen,mul_assoc,one_mul,one_pow,zero_pow
          (by decide : 2 ≠ 0),zero_mul,add_zero,sub_zero]
        ring
      unfold F
      rw [he,he,mul_neg,mul_assoc (2*δ)]
      exact (hbottom (s*r) (hmul s hs)).trans (mul_le_mul_of_nonneg_left
        (hg s hs) (by positivity))
    · intro s y hs hy hy'
      have hy'' := hmul y (by rwa [abs_of_nonneg hy])
      rw [two_mul]
      exact add_le_add (hbox r s y hy (hmul s hs) hy'')
        (hbox (-r) s y hy (by simpa using hmul s hs) (by simpa using hy''))
  have hstep := (pair_lower x D v r ha).trans h
  have hfac := (mul_le_mul_of_nonneg_left
    (waveFactor_mono (zero_lt_one.trans_le hm') (div_le_self hm₀.le hr)) hδ).trans hsmall
  have he : 4*(2*A)/(m/r) = 8*A/m*r := by rw [div_div_eq_mul_div]; ring
  rw [he] at hstep
  exact h1.trans ((div_le_iff₀ hr₀).mpr (by
    linarith only [hstep,mul_le_mul_of_nonneg_right hfac hn]))

end Slicing.RealMove
