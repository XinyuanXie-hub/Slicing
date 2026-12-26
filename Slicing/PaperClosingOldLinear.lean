module

public import Slicing.PaperReservedAcross
public import Slicing.PaperFollowCredit

@[expose] public section

/-! # §9. The late matrix bound on old and recent groups -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset RealMove Slicing.Manuscript
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (a : Advance r) {j : Fin k}

def OldError := ∀ j ∈ u.ordinary, j ∈ r.keep → r.keptOld j →
  |u.delta j/w.g j| ≤ (growth N s.q.Cd-1)/4

def RecentError := ∀ j ∈ u.ordinary, j ∈ r.keep → ¬ r.keptOld j →
  |u.delta j/w.g j| ≤ 1/(oldAge N:ℝ)

private theorem gain {b g : ℝ} (hg : 1 ≤ g) (hg' : g ≤ 10/9)
    (hb : |b| ≤ (g-1)/4) : 1 ≤ g*(1+b)^2 := by
  linarith only [mul_nonneg (by linarith only [hg] : 0 ≤ g) (sq_nonneg b),
    mul_nonneg (show 0 ≤ g-1 by linarith only [hg]) (show 0 ≤ 2-g by linarith only [hg']),
    mul_nonneg (show 0 ≤ g by linarith only [hg]) (show 0 ≤ 4*b+g-1 by linarith only [(abs_le.mp hb).1])]

theorem late_frame (h : u.Surviving) {A G : ℝ} {S : Finset (Fin k)}
    (ha : 0 ≤ A) (hg : 0 ≤ G) (hS : s.rows.frameOn r.F₁ S r.target A)
    (hm : ∀ j ∈ S, j ∈ u.ordinary → ∃ b, u.nextTarget j = r.target j * b ∧ 1 ≤ G*b^2) :
    u.restricted.frame (S ∩ u.ordinary) u.restricted.target (A*G) := by
  intro z
  have hh (j) (hj : j ∈ S ∩ u.ordinary) :
      (∑ i, u.restricted.v j i / u.restricted.target j * z i)^2 ≤
      G*(∑ i, s.rows.v j i / r.target j * u.part z i)^2 := by
    obtain ⟨b,hb,hb'⟩ := hm j (mem_inter.mp hj).1 (mem_inter.mp hj).2
    have hp : 0 < b^2 := by
      by_contra! hn
      linarith only [hb',mul_nonpos_of_nonneg_of_nonpos hg hn]
    rw [show u.restricted.target j = u.nextTarget j/u.ρ j from rfl,u.part_sum h,hb]
    simp_rw [← div_div,div_mul_eq_mul_div,← sum_div]
    rw [div_pow,div_le_iff₀ hp,mul_right_comm]
    exact le_mul_of_one_le_left (sq_nonneg _) hb'
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg inter_subset_left
    (fun _ _ _ => sq_nonneg _)).trans ((hS _ (u.part_off z)).trans
    (mul_le_mul_of_nonneg_left (u.part_sq z) ha))) hg).trans_eq (by ring)

theorem late_matrix (h : u.Surviving) (he : s.q.lateStart ≤ s.q.now)
    (hd : u.OldError) (i) (hi : i ∈ (u.groups a).I) :
    u.restricted.frame ((u.groups a).G i).rows u.restricted.target
      (r.C*(u.groups a).w i) := by
  have hnn := (mul_pos r.rows.constants.2 ((u.groups a).weight_pos _ hi)).le
  cases i with
  | inl i =>
    have hi' := (u.groups_left a).mp hi
    let G := if (s.q.G i).old N then growth N s.q.Cd else 1
    have hw : (u.groups a).w (.inl i) = s.q.w i*G := by
      change ((s.q.G i).retain r.keep).weight N (s.q.now+1-s.q.lateStart) s.q.Cd = _
      rw [show s.q.now+1-s.q.lateStart = s.q.lateSteps+1 by unfold Groups.lateSteps; omega,
        Group.retain_weight]
      rfl
    have hg : 1 ≤ G := by unfold G; split; exact s.q.grow; exact le_rfl
    rw [hw,← mul_assoc]
    refine u.late_frame h (mul_nonneg r.rows.constants.2.le (s.q.weight_pos i hi').le)
      (zero_le_one.trans hg) (r.retain_matrix hi') ?_
    intro j hj ho
    have hk : j ∈ r.keep := (mem_inter.mp hj).2
    have ht := r.old_iff hi' (r.mem_retained.mp hj).1
    rw [u.success_target ho]
    by_cases hh : (s.q.G i).old N
    · have ho' := ht.mpr ⟨he,hh⟩
      rw [ite_eq_left ⟨hk,ho'⟩,r.retain_target hi' hj,ite_eq_left ⟨he,hh⟩]
      refine ⟨_,rfl,?_⟩
      rw [show G = growth N s.q.Cd from ite_eq_left hh]
      exact gain s.q.grow s.q.grow_le (hd j ho hk ho')
    rw [ite_eq_right (fun h => hh (ht.mp h.2).2)]
    exact ⟨1,(mul_one _).symm,by simpa using hg⟩
  | inr t =>
    rw [← mul_one (r.C*_)]
    refine u.late_frame h hnn zero_le_one (r.proposed_new_matrix ((u.groups_right a).mp hi)) ?_
    intro j hj ho
    rw [u.success_target ho,ite_eq_right (fun h => (mem_sdiff.mp h.1).2 (r.mem_new.mp hj).1)]
    exact ⟨1,(mul_one _).symm,by norm_num⟩

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §6 (30). Radial comparison on all directions supported on F₀ -/
noncomputable section
namespace Slicing.Paper.Radial.Compare
open Finset Matrix Slicing.RealMove Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {C d γ t : ℝ} {gap : (Fin n → ℝ) → Cov n → ℝ}

theorem free (w : Move s.data) (P : Height.Params s.data)
    {v : Fin n → ℝ} (hv : ∀ i ∈ w.J₀, v i = 0)
    (hm : ∀ i, |v i| ≤ s.d.r/2) :
    ‖w.Dstar+v‖ ≤ s.d.r ∧ s.data.P (w.Dstar+v) ≤ s.data.P w.Dstar := by
  have hr : 0 < s.d.r := P.early_radius
  have hw : ‖w.Dstar‖ ≤ s.d.r := w.feasible
  have hn (i) : |(w.Dstar + v) i| ≤ max ‖w.Dstar‖ (3*s.d.r/4) := by
    by_cases h : i ∈ w.J₀
    · rw [Pi.add_apply, hv i h, add_zero]
      exact le_max_of_le_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w.Dstar i)
    have hi : |w.Dstar i| ≤ s.d.r/8 := le_of_not_gt fun hh =>
      h (mem_filter.mpr ⟨mem_univ _, hh⟩)
    exact le_max_of_le_right ((abs_add_le _ _).trans (by linarith only [hi,hm i,hr]))
  have ht : ‖w.Dstar + v‖ ≤ max ‖w.Dstar‖ (3*s.d.r/4) :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))).mpr fun i =>
      by simpa only [Real.norm_eq_abs] using hn i
  refine ⟨ht.trans (max_le hw (by linarith)),?_⟩
  have haux (c u : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u) :
      radial s.q.B s.d.r c u (w.Dstar+v) ≤ radial s.q.B s.d.r c u w.Dstar := by
    apply mul_le_mul_of_nonneg_left _ s.q.bn
    apply Real.rpow_le_rpow (mul_nonneg hc (le_max_right _ _)) _ hu
    apply mul_le_mul_of_nonneg_left _ hc
    refine max_le ?_ (le_max_right _ _)
    rcases le_max_iff.mp ht with hd | hd
    · exact le_max_of_le_left (sub_le_sub (div_le_div_of_nonneg_right hd hr.le) le_rfl)
    · exact le_max_of_le_right (sub_nonpos.mpr ((div_le_iff₀ hr).mpr (by linarith)))
  cases hf : s.data.finalRange
  · rw [s.data.P_before hf]
    exact haux _ _ (by norm_num) (by norm_num)
  rw [s.data.P_final hf]
  exact haux _ _ (by norm_num) (mul_nonneg (by norm_num) P.T_pos.le)

variable (h : Compare w γ gap)
include h

theorem upper {S : Cov n} (hs : S.PosSemidef)
    (hcap : ∀ i, S i i ≤ s.d.test.cap) :
    logGain s.d.test.normal (regular s.d.test w.Dstar) S ≤ s.q.B+s.d.p*S.trace := by
  have had : s.data.d.allowed w.Dstar S := ⟨w.feasible,hs,hcap⟩
  have hsum : s.d.Fx w.Dstar S - s.d.Fx w.Dstar 0 =
      logGain s.d.test.normal (regular s.d.test w.Dstar) S := by
    rw [LogData.Fx,LogData.Fx,← sum_sub_distrib,logGain]
    refine sum_congr rfl fun j _ => ?_
    have he := s.d.eps_pos
    have hz : quad (0 : Cov n) (s.d.v j) = 0 := by simp [quad]
    have hh := quad_nn hs (s.d.v j)
    rw [hz,add_zero,← Real.log_div (by positivity) (by positivity)]
    change _ = Real.log (1+quad S (s.d.v j) /
      ((s.d.ell j + s.d.v j ⬝ᵥ w.Dstar)^2+s.d.ε^2))
    rw [one_add_div (by positivity),add_right_comm _ (quad S (s.d.v j))]
  have hh := h.test _ _ had
  rw [Move.Astar,MoveData.objective] at hh
  change s.d.Fx w.Dstar S - s.d.A w.Dstar -
    3/2*s.d.a*s.d.p*(∑ i, w.Dstar i^2) ≤
    s.d.Fx w.Dstar 0 - s.d.A w.Dstar - 3/2*s.d.a*s.d.p*(∑ i, w.Dstar i^2) -
    s.data.P w.Dstar - s.Phi (s.x+w.Dstar) - s.Pi (s.x+w.Dstar) + s.d.p*S.trace +
    γ - 1/2*s.d.a*s.d.p*(∑ i,w.Dstar i^2) - gap w.Dstar S at hh
  linarith only [hh,hsum,h.gamma,P_nn w,s.Phi_nn (s.x+w.Dstar),
    s.Pi_nn h.ha h.hcp (s.x+w.Dstar),h.gap_nn _ _ had,
    mul_nonneg (mul_nonneg h.ha s.d.p_pos.le) (sum_nonneg (s:=univ)
      (fun i _ => sq_nonneg (w.Dstar i)))]

theorem rank (v : Fin n → ℝ) (hcap : ∀ i, t^2*(v i)^2 ≤ s.d.test.cap) :
    Hline s.d.test w.Dstar v t ≤ s.q.B+s.d.p*(t^2*sqLen v) := by
  let S := moment (fun _ : Unit => t^2) (fun _ => v)
  have hs : S.PosSemidef := moment_psd (fun _ => sq_nonneg t) _
  have hq (j) : quad S (s.d.v j) = t^2*(s.d.v j ⬝ᵥ v)^2 := by simp [S,moment_quad]
  have htr : S.trace = t^2*sqLen v := by
    simp only [Matrix.trace,S,Matrix.diag_apply,moment_diag,Fintype.sum_unique,← mul_sum,sqLen]
  have hw := h.upper hs (fun i => by simp only [S,moment_diag,Fintype.sum_unique]; exact hcap i)
  rw [htr] at hw
  refine le_trans (le_of_eq ?_) hw
  unfold Hline logGain
  exact sum_congr rfl fun j _ => by
    change Real.log (1+(t*(s.d.v j ⬝ᵥ v))^2 / _) =
      Real.log (1+quad S (s.d.v j) / _)
    rw [mul_pow,hq]

theorem strip (P : Height.Params s.data) (hrows : s.q.Rows s.rows s.c₁ C d)
    (hc : P.cR ≤ 1/324) (v : Fin n → ℝ)
    (ht : 1 ≤ t) (ht' : t ≤ L N^3)
    (hv : ∀ i, t^2*(v i)^2 ≤ cutCap w.J₀ s.d.test.cap i) :
    Hline s.d.test w.Dstar v 1 ≤ 32*s.q.B/t + 10*t*(4*s.d.p)*sqLen v := by
  have htp := zero_lt_one.trans_le ht
  have hd (i) : cutCap w.J₀ s.d.test.cap i ≤ s.d.test.cap := by
    unfold cutCap
    split
    · exact s.d.test.cap_nn
    exact le_rfl
  have h₁ (x : ℝ) (hx : |x| ≤ t) :
      ‖w.Dstar+x • v‖ ≤ s.d.r ∧ s.data.P (w.Dstar+x • v) ≤ s.data.P w.Dstar := by
    have hs (i) : ((x • v) i)^2 ≤ cutCap w.J₀ s.d.test.cap i := by
      rw [Pi.smul_apply,smul_eq_mul,mul_pow,← sq_abs x]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2)
        (sq_nonneg _)).trans (hv i)
    refine free w P (fun i hi => ?_) fun i => ?_
    · exact sq_eq_zero_iff.mp ((show ((x • v) i)^2 ≤ 0 by simpa [cutCap,hi] using hs i).antisymm
        (sq_nonneg _))
    exact abs_le_of_sq_le_sq ((hs i).trans ((hd i).trans (P.cap_upper hc)))
      (half_pos (show 0 < s.d.r from P.early_radius)).le
  have hP (x : ℝ) (hx : |x| ≤ t) :
      s.data.P (w.Dstar+x • v) + s.data.P (w.Dstar-x • v) - 2*s.data.P w.Dstar ≤ 0*x^2 := by
    have hn := (h₁ (-x) (by rwa [abs_neg])).2
    rw [neg_smul,← sub_eq_add_neg] at hn
    linarith only [hn,(h₁ x hx).2]
  have hm := h.rank v (fun i => (hv i).trans (hd i))
  have hh := actual hrows h.ha h.hcp h.small ht ht' (fun x hx => (h₁ x hx).1) le_rfl hP
  apply hh.trans
  rw [div_le_iff₀ htp,add_mul (32*s.q.B/t),div_mul_cancel₀ _ htp.ne']
  have he : s.d.test.ap ≤ s.d.p := P.early_ap.2
  have hp := s.d.p_pos
  have hvn := sqLen_nonneg v
  have hu := mul_le_mul_of_nonneg_right he (mul_nonneg (sq_nonneg t) hvn)
  linarith only [hm,h.pi_bound,hu,mul_nonneg hp.le (mul_nonneg (sq_nonneg t) hvn)]

end Slicing.Paper.Radial.Compare
end
end

@[expose] public section

/-! # §6 (30). Rank-one selection and height rescaling for the late step -/
noncomputable section
namespace Slicing.Paper.Radial.Compare
open Finset Matrix Slicing.RealMove Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {C d γ m : ℝ} {gap : (Fin n → ℝ) → Cov n → ℝ}
variable (h : Compare w γ gap)
include h

theorem eq30 (P : Height.Params s.data) (hrows : s.q.Rows s.rows s.c₁ C d)
    (hc : P.cR ≤ 1/324) (hm : 1 ≤ m) (hm' : m ≤ L N^3)
    (S : Cov n) (hs : feasible (fun i => cutCap w.J₀ s.d.test.cap i / m^2) S) :
    logGain s.d.test.normal (regular s.d.test w.Dstar) S ≤
      167772160*(32*s.q.B)/m + 4*m*s.d.test.p*S.trace := by
  have hp := s.d.p_pos
  have hb := s.q.bn
  have hm₀ := zero_lt_one.trans_le hm
  have ht : 0 < m/1310720 := by positivity
  by_cases ht₁ : 1 ≤ m/1310720
  · have ht₂ : m/1310720 ≤ L N^3 := (div_le_self hm₀.le (by norm_num)).trans hm'
    refine (gain_of_scalar_strip _ _ (reg_pos _ _) hs (B := 32*s.q.B)
      ht.le (by positivity : 0 ≤ 4*s.d.p) ?_).trans_eq ?_
    · intro v hv
      have hcap (i) : (m/1310720)^2*(v i)^2 ≤ cutCap w.J₀ s.d.test.cap i := by
        have hi : 0 ≤ cutCap w.J₀ s.d.test.cap i / m^2 :=
          le_trans hs.1.diag_nonneg (hs.2 i)
        rw [mul_comm]
        apply (le_div_iff₀ (sq_pos_of_pos ht)).mp
        rw [show cutCap w.J₀ s.d.test.cap i / (m/1310720)^2 =
          (1310720:ℝ)^2*(cutCap w.J₀ s.d.test.cap i/m^2) by ring]
        exact (hv i).trans (mul_le_mul_of_nonneg_right (by norm_num) hi)
      simpa only [Hline,one_mul,response] using h.strip P hrows hc v ht₁ ht₂ hcap
    change _ = 167772160*(32*s.q.B)/m + 4*m*s.d.p*S.trace
    ring
  have hcap (i) : S i i ≤ s.d.test.cap := by
    have h₁ := (le_div_iff₀ (sq_pos_of_pos hm₀)).mp (hs.2 i)
    have hd : cutCap w.J₀ s.d.test.cap i ≤ s.d.test.cap := by
      unfold cutCap
      split
      · exact s.d.test.cap_nn
      exact le_rfl
    exact (le_mul_of_one_le_right hs.1.diag_nonneg
      (one_le_pow₀ hm (n := 2))).trans (h₁.trans hd)
  refine (h.upper hs.1 hcap).trans (add_le_add ?_ ?_)
  · rw [le_div_iff₀ hm₀]
    linarith only [mul_le_mul_of_nonneg_left
      (show m ≤ 1310720 by linarith only [ht₁]) hb,hb]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hp.le (by linarith only [hm] : 1 ≤ 4*m)) hs.1.trace_nonneg

theorem covariance (P : Height.Params s.data) (hrows : s.q.Rows s.rows s.c₁ C d)
    (hc : P.cR ≤ 1/324) :
    CovarianceAt s.d.test w.Dstar w.J₀ (dyadicLevels s.q.mStar) (32*s.q.B) := by
  intro t ht
  have he : 2 ≤ L N := by
    linarith only [s.q.ht,s.q.hcube,
      le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)]
  exact h.eq30 P hrows hc (le_max_of_le_left (by norm_num)) (max_le
    (he.trans (le_self_pow₀ s.q.hl (by decide)))
    (((dyadic_bounds s.q.star_ge ht).2.trans s.q.star_le).trans
      (pow_le_pow_right₀ s.q.hl (by decide))))

end Slicing.Paper.Radial.Compare
end
end

@[expose] public section

/-! # §6 (31). Simultaneous levels of the late restriction -/
noncomputable section
namespace Slicing.Paper.LateMarks
open Finset Slicing.Frame Slicing.RealMove
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {C d γ G : ℝ} {gap : (Fin n → ℝ) → Cov n → ℝ}

structure Levels (w : Move s.data) (P : Height.Params s.data)
    (C d G : ℝ) (r : Proposal s.q s.rows) : Prop where
  move : r.Dstar = w.Dstar
  phase : r.phaseOne = false
  restart : r.lastStep = false
  rad : r.dRad = P.drad
  upper : r.C = C
  lower : r.c₁ = s.c₁
  factor : r.multiplier = d
  sub : r.F₁ ⊆ w.F₀
  tight : ∀ t ∈ dyadicLevels s.q.mStar, ((r.I t).card:ℝ) ≤ 21474836480*s.q.B/t
  first : ∀ z : Fin n → ℝ, (∀ i ∉ r.F₁, z i = 0) →
      (∑ j ∈ univ \ r.I 1, (∑ i, s.rows.v j i*z i)^2 /
        ((s.rows.g w.Dstar j)^2+(1/(N:ℝ)^10)^2)) ≤ 36*s.q.p*∑ i, (z i)^2
  count : ((w.F₀ \ r.F₁).card:ℝ) ≤ G*s.d.p*T N^3*s.q.B/s.d.Λ^2

theorem atLevels (h : Radial.Compare w γ gap) (P : Height.Params s.data)
    (hrows : s.q.Rows s.rows s.c₁ C d) (hc : P.cR ≤ 1/324)
    (hg : 1006632960/P.cR ≤ G/32) :
    AtLevels s.d.test w.Dstar w.J₀ (dyadicLevels s.q.mStar)
      (fun _ => 1) (32*s.q.B) (G*s.d.p*T N^3*s.q.B/s.d.Λ^2) := by
  apply (phase_two_levels (mul_nonneg (by norm_num) s.q.bn) s.d.p_pos P.Γ_pos rfl
    (h.covariance P hrows hc) s.q.star_ge s.q.tg s.q.star_le).mono
  have hh := mul_le_mul_of_nonneg_left (EarlyInput.cut_two P hg false)
    (show (0:ℝ) ≤ 32 by norm_num)
  rw [EarlyInput.cut,ite_eq_right (by decide)] at hh
  change 167772160*s.d.p*(32*s.q.B)/s.d.Γ * (6*T N) ≤ _
  convert hh using 1 <;> ring

set_option maxHeartbeats 1000000 in
theorem eq31 (h : Radial.Compare w γ gap) (P : Height.Params s.data)
    (hrows : s.q.Rows s.rows s.c₁ C d) (hc : P.cR ≤ 1/324)
    (hg : 1006632960/P.cR ≤ G/32) (he : s.d.ε = 1/(N:ℝ)^10)
    (hC : 21474836480 ≤ C) :
    ∃ r : Proposal s.q s.rows, Levels w P C d G r := by
  obtain ⟨J,_,hcJ,hs⟩ := atLevels h P hrows hc hg
  let I (t : ℝ) := if ht : t ∈ dyadicLevels s.q.mStar then (hs t ht).choose else ∅
  let F := w.F₀ \ J
  have htight (t) (ht : t ∈ dyadicLevels s.q.mStar) :
      ((I t).card:ℝ) ≤ 21474836480*s.q.B/t := by
    rw [show I t = (hs t ht).choose by simp [I,ht]]
    exact (hs t ht).choose_spec.1.trans_eq (by ring)
  have hcount (t) (ht : t ∈ dyadicLevels s.q.mStar) :
      ((I t).card:ℝ) ≤ C*s.q.B/t :=
    (htight t ht).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC s.q.bn) (zero_le_one.trans (dyadic_bounds s.q.star_ge ht).1))
  have hframe (t) (ht : t ∈ dyadicLevels s.q.mStar) (z : Fin n → ℝ)
      (hz : ∀ i ∉ F, z i = 0) :
      (∑ j ∈ univ \ I t, (∑ i, s.rows.v j i*z i)^2 /
        ((s.rows.g w.Dstar j)^2+(1/(N:ℝ)^10)^2)) ≤
      36*s.q.p*t*∑ i, (z i)^2 := by
    have hz' (i : Fin n) (hi : i ∈ w.J₀ ∪ J) : z i = 0 := by
      apply hz
      intro hi'
      obtain ⟨hf,hj⟩ := mem_sdiff.mp hi'
      exact (mem_sdiff.mp hf).2 ((mem_union.mp hi).resolve_right hj)
    rw [show I t = (hs t ht).choose by simp [I,ht],← he,← s.hp]
    refine ((hs t ht).choose_spec.2 z hz').trans_eq ?_
    change 36*1*t*s.d.p*sqLen z = 36*s.d.p*t*sqLen z
    ring
  let r : Proposal s.q s.rows :=
    ⟨w.Dstar,false,P.drad,false,F,univ,I,C,s.c₁,d,hrows,hcount,subset_univ _,
      fun j hj => (hj (mem_univ _)).elim,fun t ht z hz => by
        refine (hframe t ht z hz).trans ?_
        simp only [levelFactor,Bool.false_eq_true,ite_false,mul_one]
        have hp := s.q.pp
        have ht' := zero_le_one.trans (dyadic_bounds s.q.star_ge ht).1
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (show 36 ≤ C by linarith only [hC]) hp.le) ht') (sum_nonneg fun _ _ => sq_nonneg _)⟩
  refine ⟨r,rfl,rfl,rfl,rfl,rfl,rfl,rfl,sdiff_subset,htight,?_,?_⟩
  · intro z hz
    exact (hframe 1 (unit_mem _) z hz).trans_eq (by rw [mul_one])
  have hsub : w.F₀ \ F ⊆ J := by
    intro i hi
    exact by_contra fun hj => (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,hj⟩)
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans hcJ

end Slicing.Paper.LateMarks
end
end

@[expose] public section

/-! # §9. The late target lower bound and first level -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset RealMove Slicing.Manuscript
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (a : Advance r) {j : Fin k}

open Slicing.Manuscript.Assign
variable {P : Height.Params s.data} {C d G : ℝ}

theorem late_target (h : u.Surviving) (he : s.q.lateStart ≤ s.q.now) (hd : u.OldError)
    (hc : 1 ≤ r.C) (i) (hi : i ∈ (u.groups a).I) (j)
    (hj : j ∈ ((u.groups a).G i).rows) :
    0 < u.restricted.target j ∧
      1 / Real.sqrt ((u.groups a).w i) ≤ r.C*u.restricted.target j := by
  have ho : j ∈ u.ordinary := (u.groups_ordinary a) ▸
    (show j ∈ (u.groups a).ordinary from mem_biUnion.mpr ⟨i,hi,hj⟩)
  have ht : 0 < u.restricted.target j := by
    change 0 < u.nextTarget j/u.ρ j
    obtain ⟨b,hb,hb',_⟩ := u.target_multiple ho
    rw [hb]
    exact div_pos (mul_pos (r.target_pos (u.mem_ordinary.mp ho).1)
      (by linarith only [hb'])) (h.1 j)
  refine ⟨ht,?_⟩
  have hw := (u.groups a).weight_pos i hi
  have hu : (∑ l, (u.restricted.v j l)^2) = 1 := onFace_unit (h.1 j)
  have hrow : (∑ l, u.restricted.v j l / u.restricted.target j * u.restricted.v j l) =
      1/u.restricted.target j := by
    simp_rw [div_mul_eq_mul_div,← sq,← sum_div,hu]
  have hh := (single_le_sum (f:=fun p =>
      (∑ l, u.restricted.v p l/u.restricted.target p * u.restricted.v j l)^2)
      (fun _ _ => sq_nonneg _) hj).trans (u.late_matrix a h he hd i hi (u.restricted.v j))
  rw [hu,hrow,mul_one,div_pow,one_pow,div_le_iff₀ (sq_pos_of_pos ht)] at hh
  have hc' := r.rows.constants.2
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,one_pow,Real.sq_sqrt hw.le,mul_pow,div_le_iff₀ hw]
  exact hh.trans (by
    rw [mul_right_comm, mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by decide : 2 ≠ 0))
      (mul_nonneg (sq_nonneg _) hw.le)).trans_eq (by ring))

theorem late_count (l : LateMarks.Levels w P C d G r) (hc : 42949672960 ≤ r.C)
    (i) (hi : i ∈ (u.groups a).I) :
    1 < ((u.groups a).G i).birth.h →
    (((u.groups a).G i).rows.card:ℝ) ≤
      r.C*((u.groups a).G i).birth.B/((u.groups a).G i).birth.h := by
  intro hh
  cases i with
  | inl i =>
    have hs : ((u.groups a).G (.inl i)).rows ⊆ (s.q.G i).rows :=
      fun _ hj => (r.mem_retained.mp ((u.advanced_left a).mp hj).1).1
    exact (Nat.cast_le.mpr (card_le_card hs)).trans
      ((r.rows.eq1 _ ((u.groups_left a).mp hi)).count hh)
  | inr t =>
    change 1 < t at hh
    have ht := (u.groups_right a).mp hi
    obtain ⟨v,hv,hvt,htv⟩ := Manuscript.FirstLevels.predecessor s.q.star_ge ht hh.ne'
    have hp := zero_lt_one.trans_le (dyadic_bounds s.q.star_ge hv).1
    have hs : ((u.groups a).G (.inr t)).rows ⊆ r.I v :=
      fun _ hj => (r.mem_new.mp ((u.advanced_right a).mp hj).1).2.2.2 v hv hvt
    exact (previous_list (hp.trans hvt) hp htv s.q.bn (by norm_num) hs (l.tight v hv)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hc] : 2*21474836480 ≤ r.C) s.q.bn) (hp.trans hvt).le)

theorem late_first (hs : u.Surviving) (l : LateMarks.Levels w P C d G r)
    (hc : 42949672960 ≤ r.C) (hb : s.q.B ≤ 2*a.B) :
    ∃ Y₀ : Finset (Fin k), (Y₀.card:ℝ) ≤ r.C*(u.groups a).B ∧
      u.restricted.frame ((u.groups a).ordinary \ Y₀) u.restricted.ell
        (r.C*1*(u.groups a).p) := by
  rw [u.groups_ordinary,u.groups_budget,u.groups_price,mul_one]
  refine ⟨r.I 1,?_,?_⟩
  · have h₀ := l.tight 1 (unit_mem _)
    linarith only [h₀,hb,mul_le_mul_of_nonneg_right hc a.hb]
  intro z
  have h₀ := sum_le_sum (s:=u.ordinary \ r.I 1)
    (fun _ hj => u.score_row hs (mem_sdiff.mp hj).1 z)
  rw [← mul_sum] at h₀
  have ht := l.first (u.part z) (u.part_off z)
  have hh := (sum_le_sum_of_subset_of_nonneg
    (show u.ordinary \ r.I 1 ⊆ univ \ r.I 1 from sdiff_subset_sdiff (subset_univ _) Subset.rfl)
      (fun _ _ _ => by positivity)).trans ht
  have h₂ := mul_le_mul (by linarith only [hc] : 4*36 ≤ r.C)
    ((le_mul_of_one_le_left s.q.pp.le (by norm_num : (1:ℝ) ≤ 2)).trans a.hp)
    s.q.pp.le r.rows.constants.2.le
  refine h₀.trans ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul h₂ (u.part_sq z) (sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg r.rows.constants.2.le a.pp.le)

theorem late_rows (hs : u.Surviving) (l : LateMarks.Levels w P C d G r)
    (hc : 42949672960 ≤ C) (hb : s.q.B ≤ 2*a.B)
    (hl : s.q.lateStart ≤ s.q.now) (hprev : s.q.Lifetime s.rows)
    (hold : u.OldError) (hrec : u.RecentError)
    (ht : (s.q.lateStart:ℝ) ≤ T N^2) (hc₁ : s.c₁ ≤ 3/4*Real.exp (-10)) :
    (u.groups a).Lifetime u.restricted ∧
      (u.groups a).Rows u.restricted s.c₁ C 1 := by
  have life := u.lateReserve a hs hl hprev hrec
  have hC : 42949672960 ≤ r.C := hc.trans_eq l.upper.symm
  have hh := u.late_first a hs l hC hb
  rw [l.upper] at hh
  refine ⟨life,⟨by rw [←l.lower,←l.upper]; exact r.rows.constants,
    u.groups_disjoint a,?_,hh⟩⟩
  intro i hi
  have htgt := u.late_target a hs hl hold (by linarith only [hC]) i hi
  have hm := u.late_matrix a hs hl hold i hi
  have hcount := u.late_count a l hC i hi
  rw [l.upper] at htgt hm hcount
  refine ⟨fun j hj => (htgt j hj).1,?_,fun j hj => (htgt j hj).2,hm,hcount,?_⟩
  · intro j hj
    exact (mul_le_mul_of_nonneg_right (hc₁.trans ((u.groups a).lifetime_low hi ht))
      (htgt j hj).1.le).trans (life i hi j hj)
  intro hn j hj
  have ho : j ∈ u.ordinary := by
    rw [← u.groups_ordinary a]
    exact mem_biUnion.mpr ⟨i,hi,hj⟩
  apply u.late_upper hs ho
  intro hk
  cases i with
  | inl i =>
    have he := (r.old_iff ((u.groups_left a).mp hi)
      (r.mem_retained.mp ((u.advanced_left a).mp hj).1).1).mp hk.2
    exact hn (Nat.le_succ_of_le he.2)
  | inr t =>
    exact (mem_sdiff.mp hk.1).2 (r.mem_new.mp ((u.advanced_right a).mp hj).1).1

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §7. Simultaneous marks and ordinary proposals -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Slicing.Manuscript.MatrixDrop OrderData ColumnTest
open Function.Embedding (refl)
section
variable {N n k t : ℕ} {o : OrderData N n k} {D C : ℝ}
  (d : Dyadic o) (hD : 1 < D) (F₁ : Finset (Fin n)) (final : Bool) (old : Finset (Fin k))

theorem count_survivors_marks {M : ℝ} {K : Finset (Fin n)} (e : Fin t ↪ Fin F₁.card)
    (hk : K ⊆ F₁) (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (h : o.Prepared C) (hc : C ≤ L N) (ha : 1/L N ≤ o.a)
    (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N) (hT : T N^300 ≤ L N)
    (hpl : final = true → o.plateau = false)
    (hcnt : let f := d.beforeFace hD F₁
            let u := eta N D/L N^2
            let p := d.more hD F₁ final old
            ((F₁ \ K).card:ℝ) ≤ M + 4*((f.potential u - (f.face e).potential u) +
              (p.pot (refl _) - p.pot e))) :
    ((F₁ \ K).card:ℝ) ≤ M + 4*(L N * listSq o F₁ K old +
      L N/eta N D^2 * listSq o F₁ K (o.recent \ o.C) + singleBound o D C final K) := by
  have hx := d.count_real (X:=(((F₁ \ K).card:ℝ)-M)/4) hD F₁ final old e hk he h hc ha ha' hm hT hpl
    (by dsimp only at hcnt ⊢;linarith only [hcnt])
  linarith only [hx]
end

variable {N n k m : ℕ} {C D M : ℝ}
  {o : ℕ → OrderData N n k} {F K : ℕ → Finset (Fin n)}
  {final : ℕ → Bool} {old : ℕ → Finset (Fin k)}

theorem optional_count_marks {marks : ℕ → ℝ} (hp : ∀ i < m, (o i).Prepared C) (hm : ∀ i < m, (o i).M ≤ T N)
    (hk : ∀ i < m, K i ⊆ F i)
    (hret : ∀ i, i+1 < m → Retains (o i) (K i) (o (i+1)) (F (i+1)) (lowSet (o (i+1))))
    (he : 0 ≤ M) (h0 : 0 < m → (∑ j ∈ lowSet (o 0), (o 0).w j) ≤ M)
    (hc : ∀ i < m, (((F i) \ K i).card:ℝ) ≤ marks i + 4*(L N * listSq (o i) (F i) (K i) (old i) +
      L N/eta N D^2 * listSq (o i) (F i) (K i) ((o i).recent \ (o i).C) +
        singleBound (o i) D C (final i) (K i))) :
    (∑ i ∈ range m, (((F i) \ K i).card:ℝ)) ≤ (∑ i ∈ range m, marks i) + 4*(
      L N * (∑ i ∈ range m, listSq (o i) (F i) (K i) (old i)) +
      optionalBound (range m) o final (202*max 1 C) D M K) := by
  have hx := optional_real (X:=fun i => ((((F i) \ K i).card:ℝ)-marks i)/4)
    (old:=old) (final:=final) (D:=D) hp hm hk hret he h0
    (fun i hi => by linarith only [hc i hi])
  rw [← sum_div,sum_sub_distrib] at hx
  linarith only [hx]

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §9.1. Retaining the exact stopped rows in the signed choice -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix Slicing.Manuscript Slicing.Manuscript.MatrixDrop
open LateSign LiftEnergy Reserved
open scoped Classical
variable {N n k t b : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  (h : d.Tests z.hd K final w S) (v : h.test.pair.Split w.V)
  {r : Proposal s.q s.rows} (a : Reservation w r I z)
  (old : Finset (Fin k)) {C μ : ℝ} {q : Reserved.System w o I C μ b}

theorem prepare_exact (q : Reserved.System w o I C μ b) (hc : a.Conditions)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card)
    (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace z.hd F₁).face e).tests (eta N z.D/L N^2) i +
      (d.more z.hd F₁ final old).score e i ≤ 1)
    (hi : I ⊆ K) (hC : h.test.pair.C ≤ C) :
    ∃ u : Reserved.Data q r, Stored h v a old u ∧ u.H = a.H ∧ u.d = a.level := by
  obtain ⟨U,E,hu,he,hue,hU,hE⟩ := hc.lists h.late
  have hm := size_bound o hc.nle hc.kle
  have hp := o.lp
  have hL : 2 ≤ L N := by linarith only [o.ht,Slicing.Paper.LiftEnergy.T_le_L o]
  have hn : Real.log ((n:ℝ)+1) ≤ 2*L N := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    by_cases h₀ : n = 0
    · rw [h₀,Nat.cast_zero,zero_add]
      exact Real.one_le_exp_iff.mpr (by positivity)
    have H : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₀
    linarith only [hm,H,Nat.cast_nonneg (α:=ℝ) k]
  have hP := s.d.p_pos
  let p := (d.paddedChain z.hd K).fixed z.D (falling w r)
  have hg := h.realizes F₁ e old hk hall
  let u : Reserved.Data q r := {
    hd := a.hd
    incoming := a.incoming
    matchesIn := a.matchesIn
    marked := a.marked
    H := a.H
    sub := a.sub
    d := a.level
    l₀ := a.l₀
    δ := a.δ
    σ := RowWidths.σ N s.d.p
    κ := a.κ
    cw := a.cw
    K := a.K
    a := h.test.a
    D := z.D
    G₀ := v.G₀ h.test.vertical
    G₁ := v.G₁ h.test.vertical
    U := U
    E := E
    Z := d.four z.hd K final old
    rows := _
    B := d.allRows z.hd K final old p
    columns := h.enlarged_columns v hg hC
    hL := hL
    hn := hn
    hx := a.hx
    hl := a.hl
    hδ := a.hδ
    hδ' := a.hδ'
    hκ := a.hκ
    hs := by unfold RowWidths.σ; positivity
    hσ := hc.σ_bound
    hK := a.hK
    hcw := a.hcw
    hcw' := a.hcw'
    positive := a.positive
    blocks := a.blocks
    hm := hm
    hU := hu
    hZ := fun r i hI => d.four_cap z.hd K final F₁ e old hk hall r i (hi hI)
    hE := he
    hEU := hue
    hB := fun i hI => d.all_cap z.hd K final F₁ e old p hk hall i (hi hI) }
  exact ⟨u,⟨rfl,rfl,rfl,rfl,rfl,fun j => ⟨j,rfl⟩, hU,hE,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

end Slicing.Paper.Correction.Dyadic.Tests

namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix Slicing.Manuscript.MatrixDrop
open LateSign LiftEnergy Reserved
open Slicing.Body (signingConstant)
open scoped Classical
variable {N n k t : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S X₀ : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ} {P : Height.Params s.data}
  {q₀ : Groups N k κ} {x₀ : RowData n k}

variable {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
    {c : input.Choice}


open Lift
open scoped Pointwise

set_option maxHeartbeats 1600000 in
theorem Bounds.sign_exact (U : Semis d z K w r) (hb : Bounds h v a P X₀ old C A ε H)
    (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (pl : Bool)
    (ho : o = prev.order hph s.d.a P.ha pl) (hd : q₀.RecentDoubling)
    (haT : o.a ≤ 1/T N) (heC : prev.C ≤ C) (hC : C*T N ≤ L N)
    (hp : o.p = s.d.p) (hpl : pl = true → s.d.a = 1/T N)
    (hr : s.q.Rows s.rows s.c₁ C μ) (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*((4:ℝ)+16)) ≤ L N)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card)
    (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace z.hd F₁).face e).tests (eta N z.D/L N^2) i +
      (d.more z.hd F₁ final old).score e i ≤ 1)
    (hi : I ⊆ K) :
    ∃ q : Sys d z K I w r C μ, ∃ u : Reserved.Data (LateSign.system q) r,
      ∃ c : u.Choice, Stored h v a old u ∧ Signed P A ε H c ∧ SignedRaw U c ∧
        u.H = a.H ∧ u.d = a.level := by
  obtain ⟨ht,q,hroom,hlift,hstack,hori,hcomp,hpack⟩ := h.setup_for_seminorms (I:=I) r v U
    hb.conditions.nle hb.conditions.kle prev hph hl₀ P.ha pl ho hd haT heC hC hb.rows.agree
    hr F₁ e old he hall
  obtain ⟨u,g,hH,hlevel⟩ := h.prepare_exact v a old (d.slots.system q h.test.vertical ht)
    hb.conditions F₁ e he hall hi hb.comparison
  have hf := g.aligned hb.rows hb.X hb.marks hori hb.cap hb.terminal
  obtain ⟨pack⟩ := g.packed hb.rows (hpack u hf.falls)
  obtain ⟨c,hα,hβ,hold⟩ := d.slots.choose_raw_row d.rawSlots d.slots_disjoint q h.test.vertical ht
    hcomp u U hroom
  have hrdy : (c.parts (LateSign.terminal (d.paddedChain z.hd K) z.D *ᵥ c.ξ)).Ready
      o z A P.θ (tolerance N) ε H := by
    intro Y J δ B hJ
    exact g.ready hb (h.realizes F₁ e old he hall) pack hori c B hJ
  have gb := g.base
  have htest : includesTest u.base := gb.tests
  have hre : falling w r ⊆ o.recent := hb.rows.sub.trans (filter_subset _ _)
  have htst (i) : ((d.paddedChain z.hd K).freeze z.D).test i ≤ 1 :=
    (le_add_of_nonneg_right (normSq_nn _)).trans (h.joint_test F₁ e old he hall i)
  have hu (Y : Fin n → ℝ) : LiftEnergy.rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2) := by
    have haL : 1/L N ≤ s.d.a := h.min.trans_eq h.price
    rw [ho]
    refine (prev.order_out hph hl₀ _ P.ha pl haL hpl Y).trans ?_
    let m := prev.order hph s.d.a P.ha pl
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left heC (by norm_num)) m.ap.le) m.pp.le)
      (pow_nonneg m.tp.le _)) (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨q,u.base,c.base hcomp,gb,⟨hstack,?_,hre,hb.rows.agree,hlarge,?_,?_,?_,?_⟩,
    ⟨hlift,hα,hβ,hold⟩,hH,hlevel⟩
  · exact for_all_choices (c.base hcomp) htest P h.late h.cp h.price hp hre hu
      hstack htst hΛ hlarge
  · intro Y J δ B hJ
    exact c.base_ready hcomp hrdy B hJ
  · exact OrdinaryLists.tails d z.hd (padded K) (extend o.c) gb.ordinaryLists
      (d.padded_A z.hd K) hb.rows.agree hb.terminal
  · exact fixed_shift (c.base hcomp) z.hd htest h.late (d.padded_A z.hd K)
      hb.rows.agree hb.shift
  · exact d.num_lists z.hd K final old _ gb.Z hb.rows.agree hp hb.conditions.unit

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §7. Late stopped marks and the additional eighty dyadic blocks -/
noncomputable section
namespace Slicing.Paper.Reserved
open Finset Slicing.Manuscript
open Slicing.Body (signingConstant)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} {b : RowWidths N}

structure LatePlan (w : Move s.data) (r : Proposal s.q s.rows) (b : RowWidths N) where
  e : s.q.Exceptions s.rows
  matchesIn : e.Matches s.d
  marked : e.deferred ⊆ r.X
  hd : r.Dstar = w.Dstar
  face : Finset (Fin n)
  prescribed : Finset (Fin n)
  sub : prescribed ⊆ face
  dense : ∀ j i, i ∈ face → s.d.v j i ≠ 0
  padded : ∀ j i, i ∉ face → s.d.v j i = 0
  hx : ∀ i ∈ face, |w.z i| ≤ 1/2
  Wu : ℝ
  hw : 0 < Wu
  l₀ : ℕ
  δ : ℝ
  κ : ℝ
  cw : ℝ
  K : ℝ
  hl : 0 < l₀
  hδ : 0 < δ
  hδ' : δ ≤ 1/6
  hκ : 0 < κ
  hK : 0 < K
  hcw : 0 ≤ cw
  hcw' : 12*signingConstant*cw ≤ 1

namespace LatePlan
variable (p : LatePlan w r b)

def extra (N : ℕ) := ⌈80*Real.logb 2 (L N)⌉₊
def threshold := p.δ*RowWidths.σ N s.d.p

abbrev Prepared := Marks.Prepared (fun j => s.d.v (index r.X j))
  p.prescribed p.l₀ (extra N) (2*s.d.p) p.Wu (b.W₀/L N^40) p.threshold

def size := (p.prescribed.card:ℝ) + r.X.card *
    (4*(2*s.d.p/p.Wu^2)*((p.l₀:ℝ)+extra N) + 1/((b.W₀/L N^40)*(p.threshold*2^extra N))^2)

theorem prepare : ∃ z : p.Prepared, z.J ⊆ p.face := by
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have hp := s.d.p_pos
  have hw := b.hw
  have he := b.he
  have hd := p.hδ
  exact Marks.prepare_face _ _ _ (fun j => p.dense _) (fun j => p.padded _) p.sub
    p.hl (by positivity) p.hw (by unfold RowWidths.W₀ RowWidths.δ₀; positivity)
    (by unfold threshold RowWidths.σ; positivity)

variable (z : p.Prepared)
def stopped := z.H.image (index r.X)

def level (j : Fin k) :=
  if hj : j ∈ r.X then z.b (r.X.equivFin ⟨j,hj⟩) else 0

theorem level_index (j : Fin r.X.card) : p.level z (index r.X j) = z.b j := by
  simp [level,index]

theorem stopped_sub : p.stopped z ⊆ r.X := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact index_mem _ _

def reservation (hz : z.J ⊆ p.face) : Reservation w r z.J b where
  incoming := p.e
  matchesIn := p.matchesIn
  marked := p.marked
  hd := p.hd
  H := p.stopped z
  sub := p.stopped_sub z
  level := p.level z
  l₀ := p.l₀
  δ := p.δ
  κ := p.κ
  cw := p.cw
  K := p.K
  hx := fun i hi => p.hx _ (hz hi)
  hl := p.hl
  hδ := p.hδ
  hδ' := p.hδ'
  hκ := p.hκ
  hK := p.hK
  hcw := p.hcw
  hcw' := p.hcw'
  positive := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [p.level_index z]
    exact z.positive i hi
  blocks := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [p.level_index z]
    exact z.blocks i hi

theorem small (j : Fin k) (hj : j ∈ p.stopped z) :
    (∑ i ∈ univ \ z.J, (s.d.v j i)^2) ≤ (p.level z j/(p.threshold*2^extra N))^2 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  rw [p.level_index z]
  exact z.small i hi

private theorem injIndex (X : Finset (Fin k)) : Function.Injective (index X) :=
  fun _ _ h => X.equivFin.symm.injective (Subtype.ext h)

theorem unscaled_cap (i : Fin n) (hi : i ∉ z.J) :
    (∑ j ∈ p.stopped z, (s.d.v j i/p.level z j)^2) ≤ (b.W₀/L N^40)^2 := by
  rw [stopped,sum_image (injIndex r.X).injOn]
  simp_rw [p.level_index z]
  exact z.stopped i hi

theorem rest : r.X \ p.stopped z = (univ \ z.H).image (index r.X) := by
  ext j
  constructor
  · intro hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    let m := r.X.equivFin ⟨j,hj⟩
    have hm : index r.X m = j := by simp [index,m]
    exact mem_image.mpr ⟨m,mem_sdiff.mpr ⟨mem_univ _,fun he =>
      hn (mem_image.mpr ⟨m,he,hm⟩)⟩,hm⟩
  intro hj
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
  refine mem_sdiff.mpr ⟨index_mem _ _,fun he => ?_⟩
  obtain ⟨l,hl,h⟩ := mem_image.mp he
  exact (mem_sdiff.mp hm).2 ((injIndex _ h) ▸ hl)

theorem moving_cap (i : Fin n) (hi : i ∉ z.J) :
    (∑ j ∈ r.X \ p.stopped z,
      (2*s.d.p)*(s.d.v j i)^2/(∑ l ∈ univ \ z.J, (s.d.v j l)^2)) ≤ p.Wu^2 := by
  rw [p.rest z,sum_image (injIndex r.X).injOn]
  exact z.moving i hi

theorem survivor (hsize : p.size < p.face.card) :
    ∃ i ∈ p.face, i ∉ z.J := by
  by_contra! h
  exact (z.count.trans_lt hsize).not_ge (Nat.cast_le.mpr (card_le_card h))

theorem stopped_cap (i : Fin n) (hi : i ∉ z.J) :
    (∑ j ∈ p.stopped z, (s.d.v j i/(p.level z j/L N^40))^2) ≤ b.W₀^2 := by
  have hl := zero_lt_one.trans_le s.q.hl
  simp_rw [div_div_eq_mul_div, mul_div_right_comm,mul_pow]
  rw [←sum_mul]
  exact (mul_le_mul_of_nonneg_right (p.unscaled_cap z i hi) (sq_nonneg _)).trans_eq
    (by rw [←mul_pow,div_mul_cancel₀ _ (by positivity)])

def chosen : p.Prepared := Classical.choose p.prepare

theorem sub_face : p.chosen.J ⊆ p.face := Classical.choose_spec p.prepare

def input : Reservation w r p.chosen.J b := p.reservation p.chosen p.sub_face

end LatePlan
end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §§7–11. A late step with the actual marked columns, joint signing and (19) -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix LateSign LiftEnergy Reserved
open Slicing.Body (signingConstant)
open scoped Classical

variable {N n k t i : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S X₀ : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows}
  {old : Finset (Fin k)} {C μ A ε H : ℝ} {P : Height.Params s.data}
  {q₀ : Groups N k κ} {x₀ : RowData n k}
  {Λ₀ A₁ R K₀ C₀ : ℝ}

structure Planned (p : LatePlan w r z) (u : Signing s w r) : Prop where
  incoming : u.incoming = p.e
  frame : p.prescribed ⊆ u.J
  subset : u.J ⊆ p.face
  fixed : (u.J.card:ℝ) ≤ p.size
  free : ∃ i ∈ p.face, i ∉ u.J
  stopped : ∀ j ∈ u.stopped, (∑ i ∈ univ \ u.J, (s.d.v j i)^2) ≤
    (u.reserve j*L N^40/(p.threshold*2^LatePlan.extra N))^2
  protected_cap : ∀ i ∉ u.J, (∑ j ∈ u.stopped, (s.d.v j i/u.reserve j)^2) ≤ z.W₀^2
  moving_cap : ∀ i ∉ u.J, (∑ j ∈ u.unprotected,
    (2*s.d.p)*(s.d.v j i)^2/(∑ l ∈ univ \ u.J, (s.d.v j l)^2)) ≤ p.Wu^2

theorem planned (p : LatePlan w r z) (hsize : p.size < p.face.card)
    {q : Sys d z K p.chosen.J w r C μ} {u : Reserved.Data (LateSign.system q) r}
    (c : u.Choice) (g : Stored h v p.input old u)
    (hh : u.H = p.input.H) (hl : u.d = p.input.level) : Planned p c.signing := by
  have hl' : 0 < L N := zero_lt_one.trans_le s.q.hl
  have hs : c.signing.stopped = p.stopped p.chosen := hh
  have he : c.signing.reserve = fun j => p.level p.chosen j/L N^40 :=
    congrArg (fun f : Fin k → ℝ => fun j => f j/L N^40) hl
  refine ⟨g.incoming,p.chosen.prescribed,p.sub_face,p.chosen.count,p.survivor p.chosen hsize,
    ?_,?_,?_⟩
  · rw [hs,he]
    intro j hj
    rw [div_mul_cancel₀ _ (by positivity)]
    exact p.small p.chosen j hj
  · rw [hs,he]
    exact p.stopped_cap p.chosen
  · rw [Signing.unprotected,hs]
    exact p.moving_cap p.chosen

set_option maxHeartbeats 1600000 in
theorem Bounds.plan_step (p : LatePlan w r z) (hb : Bounds h v p.input P X₀ old C A ε H)
    (b : PaymentReady o p.input X₀ A) (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (pl : Bool)
    (ho : o = prev.order hph s.d.a P.ha pl) (hd : q₀.RecentDoubling)
    (haT : o.a ≤ 1/T N) (heC : prev.C ≤ C) (hC : C*T N ≤ L N)
    (hp : o.p = s.d.p) (hpl : pl = true → s.d.a = 1/T N)
    (hr : s.q.Rows s.rows s.c₁ C μ) (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*((4:ℝ)+16)) ≤ L N)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card)
    (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace z.hd F₁).face e).tests (eta N z.D/L N^2) i +
      (d.more z.hd F₁ final old).score e i ≤ 1)
    (hface : p.face = K) (hsize : p.size < p.face.card)
    (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hfix : w.J₀ ⊆ p.prescribed)
    (h22 : w.Eq22)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    (hB : s.HasBudget) (hC₀ : 0 ≤ C₀)
    (hlog : ∀ (U : Semis d z K w r), Controls d z K w r U →
      ∀ (q : Sys d z K p.chosen.J w r C μ) (u : Reserved.Data (LateSign.system q) r)
      (c : u.Choice), Stored h v p.input old u → Signed P A ε H c → SignedRaw U c →
      Planned p c.signing → ∀ (i₀ : Fin n) (h₀ : i₀ ∉ p.chosen.J) (hs : ∀ j, s.d.v j i₀ ≠ 0),
      Reduced c phase (hfix.trans p.chosen.prescribed) i₀ h₀ hs A A₁ R C₀) :
    ∃ U : Semis d z K w r, Controls d z K w r U ∧
    ∃ q : Sys d z K p.chosen.J w r C μ, ∃ u : Reserved.Data (LateSign.system q) r,
      ∃ c : u.Choice, Stored h v p.input old u ∧ Signed P A ε H c ∧ SignedRaw U c ∧
      Planned p c.signing ∧ Advanced c phase C₀ := by
  obtain ⟨U,hctrl⟩ := controls_exist d z K w r
  obtain ⟨i₀,hi₀,h₀⟩ := p.survivor p.chosen hsize
  have hs := fun j => p.dense j i₀ hi₀
  have hi : p.chosen.J ⊆ K := p.sub_face.trans_eq hface
  obtain ⟨q,u,c,g,hc,hU,hh,hl⟩ := hb.sign_exact U prev hph hl₀ pl ho hd haT heC hC hp hpl hr hΛ
    hlarge F₁ e he hall hi
  have hP := planned p hsize c g hh hl
  refine ⟨U,hctrl,q,u,c,g,hc,hU,hP,hc.advance hb.conditions.eps hb.conditions.unit phase
    (hfix.trans p.chosen.prescribed) i₀ h₀ hs
    h22 hnum hB hC₀ ?_⟩
  have hu (Y : Fin n → ℝ) : LiftEnergy.rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2) := by
    have haL : 1/L N ≤ s.d.a := h.min.trans_eq h.price
    rw [ho]
    refine (prev.order_out hph hl₀ _ P.ha pl haL hpl Y).trans ?_
    let m := prev.order hph s.d.a P.ha pl
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left heC (by norm_num)) m.ap.le) m.pp.le)
      (pow_nonneg m.tp.le _)) (sum_nonneg fun _ _ => sq_nonneg _)
  have hplateau : o.plateau = true → o.a = 1/T N := by
    rw [ho]
    exact hpl
  exact b.reduce hb g hc hp hu hplateau phase (hfix.trans p.chosen.prescribed) i₀ h₀ hs
    (hlog U hctrl q u c g hc hU hP i₀ h₀ hs)

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §8. The low-weight falls in (42) from (1), (11) -/
noncomputable section
namespace Slicing.Paper.LateMarks
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  (o : OrderData N n k) (w : Move s.data) (r : Proposal s.q s.rows)

theorem low_count (hl : s.late = true) (hr : s.q.HighRule)
    (hd : s.q.p = 2*s.q.pAt (s.q.now-1)) (hM : o.M = s.q.M) :
    ((lowFalls o w).card:ℝ) ≤ (16*r.C/r.c₁^2)*(o.fend*w.E) := by
  let I := s.q.I.filter fun i => s.q.w i < o.fend*s.q.p
  have hw : ∑ i ∈ I, s.q.w i ≤ 4*o.fend*s.q.p :=
    s.q.eq11 (s.late_iff.mp hl) hr hd (by rw [← hM]; exact o.fend_lower)
      (o.fend_le.trans ((div_le_iff₀ o.lp).mpr (by simpa using s.q.hl)))
  have hp := s.q.pp
  have hc := r.rows.constants.1
  have hsub : lowFalls o w ⊆ I.biUnion (fun i => (s.q.G i).rows) := by
    intro j hj
    obtain ⟨ho,_,hf⟩ := mem_filter.mp hj
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp ho
    rw [s.q.rowRatio_eq r.rows hi hj] at hf
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,(div_lt_iff₀ hp).mp hf⟩,hj⟩
  have hdis : (↑I : Set ι).PairwiseDisjoint (fun i => (s.q.G i).rows) :=
    fun i hi j hj hn => r.rows.disjoint i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hn
  have hrow (j) (hj : j ∈ lowFalls o w) : (r.c₁/2)^2 ≤ (s.rows.c j ⬝ᵥ w.Dstar)^2 := by
    obtain ⟨ho,hf,_⟩ := mem_filter.mp hj
    have hf : |w.g j| < |s.d.ell j|/2 := hf.2
    have he : w.g j = s.d.ell j + s.d.v j ⬝ᵥ w.Dstar := w.g_eq j
    have ht : 0 < s.target j := (r.rows.ordinary_target ho).1
    have hg : r.c₁*s.target j ≤ |s.d.ell j| := (r.rows.ordinary_target ho).2
    have h := abs_add_le (w.g j) (-(s.d.v j ⬝ᵥ w.Dstar))
    rw [he,add_neg_cancel_right,abs_neg,← he] at h
    have hdiv : s.rows.c j ⬝ᵥ w.Dstar = (s.d.v j ⬝ᵥ w.Dstar) / s.target j := by
      simp only [dotProduct,RowData.c,MaxInput.rows,div_mul_eq_mul_div,← sum_div]
    rw [hdiv,← sq_abs (_ / s.target j),abs_div,abs_of_pos ht]
    apply pow_le_pow_left₀ (by positivity)
    rw [le_div_iff₀ ht]
    linarith only [hf,h,hg]
  have hs := (sum_le_sum hrow).trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
  rw [sum_const,nsmul_eq_mul,sum_biUnion hdis] at hs
  have hm := hs.trans (sum_le_sum (fun i hi => (r.rows.eq1 i (mem_filter.mp hi).1).matrix w.Dstar))
  change _ ≤ ∑ i ∈ I, r.C*s.q.w i * ∑ l, (w.Dstar l)^2 at hm
  rw [← sum_mul,← mul_sum] at hm
  have hy := hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw r.rows.constants.2.le) (sum_nonneg fun _ _ => sq_nonneg _))
  change _ ≤ (16*r.C/r.c₁^2)*(o.fend*(s.d.p * ∑ i, (w.Dstar i)^2))
  rw [s.hp,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hc)]
  linarith only [hy]

end Slicing.Paper.LateMarks
end
end

@[expose] public section

/-! # §8. Counting norm losses at the two deletions in (42) -/
noncomputable section
namespace Slicing.Paper.LateMarks
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {o : OrderData N n k} {w : Move s.data} {e : s.q.Exceptions s.rows}
  {r : Proposal s.q s.rows} {A G : ℝ} {z : RowWidths N}

theorem removed {F : Finset (Fin n)} (P : Height.Params s.data) (hG : 5184 ≤ G)
    (hJ : ((w.F₀ \ F).card:ℝ) ≤ G*s.d.p*T N^3*s.q.B/s.d.Λ^2) :
    ((univ \ F).card:ℝ) ≤ G*s.d.p*(w.E+T N^3*s.q.B)/s.d.Λ^2 := by
  have hs : univ \ F ⊆ w.J₀ ∪ (w.F₀ \ F) := by
    intro i hi
    by_cases h : i ∈ w.J₀
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,(mem_sdiff.mp hi).2⟩)
  have hx : ((univ \ F).card:ℝ) ≤ w.J₀.card + ((w.F₀ \ F).card:ℝ) :=
    by exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have h₀ : (w.J₀.card:ℝ) ≤ 5184*s.d.p*w.E/(P.drad*s.d.Λ)^2 := w.J₀_count P.hr
  have hl : 0 < s.d.Λ := P.hΛ
  have hp := s.d.p_pos
  have he := w.energy_nn
  have hg : 0 < G := by linarith
  have h₁ := h₀.trans (div_le_div₀ (by positivity : 0 ≤ G*s.d.p*w.E)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG hp.le) he)
    (sq_pos_of_pos hl)
    (pow_le_pow_left₀ hl.le (le_mul_of_one_le_left hl.le P.hd) 2))
  exact (hx.trans (add_le_add h₁ hJ)).trans_eq (by ring)

/-- In the late range the two column arguments can use the same estimate. -/
theorem energy_scale (w : Move s.data) (ha : 1/L N ≤ s.d.a) (hΛ : L N^4 ≤ s.d.Λ) :
    (w.E+T N^3*s.q.B)*L N/s.d.Λ^2 ≤ 2*(s.d.a*w.V/(s.q.M*T N)) := by
  have hl := zero_lt_one.trans_le s.q.hl
  have ht := s.q.tp
  have hm := zero_lt_one.trans_le s.q.hm
  have hp := (by positivity : 0 < 1/L N).trans_le ha
  have hΛp := (by positivity : 0 < L N^4).trans_le hΛ
  obtain ⟨hv,hb,he⟩ := Radial.V_bounds w hp.le
  have hu : w.E+T N^3*s.q.B ≤ 2*(T N^3*w.V) := by
    linarith only [he,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ T N^3),
      le_mul_of_one_le_left hv (one_le_pow₀ (n:=3) s.q.tg)]
  have hx : T N^3*L N*(s.q.M*T N) ≤ s.d.a*s.d.Λ^2 := by
    have htl : T N ≤ L N :=
      (le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube
    calc
      _ ≤ L N^3*L N*(L N*L N) := by
        gcongr
        exact s.q.hm'.trans htl
      _ = L N^6 := by ring
      _ ≤ L N^7 := pow_le_pow_right₀ s.q.hl (by decide)
      _ = (1/L N)*(L N^4)^2 := by field_simp
      _ ≤ _ := by gcongr
  rw [← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos hΛp) (mul_pos hm ht)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hl.le)
    (mul_pos hm ht).le).trans (by linarith only [mul_le_mul_of_nonneg_right hx hv])

private theorem loss_count {F : Finset (Fin n)} {S : Finset (Fin k)} {C : ℝ}
    (hunit : ∀ j, 1 ≤ ∑ i, (s.d.v j i)^2)
    (hcol : ∀ i, s.d.p*(∑ j ∈ S, (s.d.v j i)^2) ≤ L N*C^2)
    (hlost : ∀ j ∈ S, (∑ i ∈ F, (s.d.v j i)^2) ≤ 1/2)
    (hF : ((univ \ F).card:ℝ) ≤ G*s.d.p*(w.E+T N^3*s.q.B)/s.d.Λ^2)
    (hg : 0 ≤ G) (ha : 1/L N ≤ s.d.a) (hΛ : L N^4 ≤ s.d.Λ) :
    (S.card:ℝ) ≤ 4*G*C^2*(s.d.a*w.V/(s.q.M*T N)) := by
  have hp := s.d.p_pos
  have hl := zero_lt_one.trans_le s.q.hl
  have hs := sum_le_sum (s:=univ \ F) (fun i _ => hcol i)
  rw [← mul_sum,sum_comm,sum_const,nsmul_eq_mul] at hs
  have hj (j) (hj : j ∈ S) : 1/2 ≤ ∑ i ∈ univ \ F, (s.d.v j i)^2 := by
    have he := sum_sdiff (f:=fun i => (s.d.v j i)^2) (subset_univ F)
    linarith only [hunit j,he,hlost j hj]
  have hm := (mul_le_mul_of_nonneg_left (sum_le_sum hj) hp.le).trans
    (hs.trans (mul_le_mul_of_nonneg_right hF (by positivity)))
  rw [sum_const,nsmul_eq_mul] at hm
  apply le_of_mul_le_mul_left _ hp
  have hh := mul_le_mul_of_nonneg_left (energy_scale w ha hΛ)
    (by positivity : 0 ≤ G*s.d.p*C^2)
  convert mul_le_mul_of_nonneg_left (hm.trans (le_trans (le_of_eq (by ring)) hh)) (show (0:ℝ) ≤ 2 by norm_num) using 1 <;> ring

theorem lost_count (P : Height.Params s.data) (hG : 5184 ≤ G)
    (hJ : ((w.F₀ \ r.F₁).card:ℝ) ≤ G*s.d.p*T N^3*s.q.B/s.d.Λ^2)
    (ha : 1/L N ≤ s.d.a) (hΛ : L N^4 ≤ s.d.Λ)
    (hcap : e.Caps z .lateTwo A) (hunit : ∀ j, 1 ≤ ∑ i, (s.d.v j i)^2) :
    ((lost e r).card:ℝ) ≤ 4*G*z.cu^2*(s.d.a*w.V/(s.q.M*T N)) := by
  refine loss_count hunit ?_ ?_ (removed P hG hJ) (by linarith) ha hΛ
  · intro i
    have h := (s.rows.rawColumns_iff _ s.q.pp.le).mp hcap.unprotected_cap i
    have hs : lost e r ⊆ e.unprotected := filter_subset _ _
    rw [s.hp]
    refine ((mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => sq_nonneg _)) s.q.pp.le).trans h).trans ?_
    have ht : 1 < T N := by linarith only [s.q.ht]
    have hl := zero_lt_one.trans_le s.q.hl
    have hp := price_pos hl ht z.hd
    have hp' := (price_bounds s.q.hl ht z.hd).2
    have hcu : z.cu*price N z.D ≤ z.cu := mul_le_of_le_one_right z.hu.le hp'
    rw [RowWidths.Wu,mul_pow,Real.sq_sqrt s.q.tp.le,mul_comm]
    exact mul_le_mul ((le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube)
      (pow_le_pow_left₀ (mul_pos z.hu hp).le hcu 2) (sq_nonneg _) hl.le
  · exact fun j hj => (mem_filter.mp hj).2.le.trans (by norm_num)

theorem dense_count (o : OrderData N n k) (w : Move s.data) (r : Proposal s.q s.rows)
    (P : Height.Params s.data) (hG : 5184 ≤ G)
    (ha : 1/L N ≤ s.d.a) (hΛ : L N^4 ≤ s.d.Λ)
    (hcap : e.Caps z .lateTwo A) (hunit : ∀ j, 1 ≤ ∑ i, (s.d.v j i)^2) :
    ((denseLost o w).card:ℝ) ≤ 4*G*A^2*(s.d.a*w.V/(s.q.M*T N)) := by
  have ht : 1 < T N := by linarith only [s.q.ht]
  have hp := s.d.p_pos
  have hb := s.q.bn
  have hg : 0 ≤ G := by linarith
  have hF : ((w.F₀ \ w.F₀).card:ℝ) ≤ G*s.d.p*T N^3*s.q.B/s.d.Λ^2 := by
    simp
    positivity
  refine loss_count hunit ?_ (fun j hj => (mem_filter.mp hj).2.2.le)
    (removed P hG hF) hg ha hΛ
  intro i
  have hl := zero_lt_one.trans_le s.q.hl
  have hs : denseLost o w ⊆ s.q.ordinary :=
    fun _ hj => (mem_inter.mp (mem_filter.mp hj).1).1
  have hm (j) (hj : j ∈ denseLost o w) :
      s.d.p*(s.d.v j i)^2 ≤ L N*(s.rows.c j i)^2 := by
    have hr := (mem_filter.mp hj).2.1
    have hh : 0 < s.target j := (r.rows.ordinary_target (hs hj)).1
    exact (show s.d.p*(s.d.v j i)^2 = s.d.p*(s.target j)^2*(s.rows.c j i)^2 by
      change _ = _*((s.d.v j i)/(s.target j))^2
      field_simp).trans_le (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
  have hη : eta N z.D ≤ 1 :=
    div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le
      (Real.one_le_sqrt.mpr ht.le) (slack_gt_one ht z.hd).le)
  have hη' := pow_le_pow_left₀ (eta_pos ht z.hd).le hη 2
  have hw := hcap.ordinary_cap i
  simp only [RowWidths.ordinaryWidth,ite_true,mul_pow] at hw
  have h₁ := (sum_le_sum_of_subset_of_nonneg hs
    (fun j _ _ => sq_nonneg (s.rows.c j i))).trans hw
  rw [mul_sum]
  refine (sum_le_sum hm).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h₁.trans (mul_le_of_le_one_right (sq_nonneg _)
    (hη'.trans_eq (one_pow _)))) hl.le

end Slicing.Paper.LateMarks
end
end

@[expose] public section

/-! # §8. The complete count (42) before the two projection tests -/
noncomputable section
namespace Slicing.Paper.LateMarks
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {o : OrderData N n k} {w : Move s.data} {e : s.q.Exceptions s.rows}
    {r : Proposal s.q s.rows} {A G C₃₂ : ℝ} {z : RowWidths N}

theorem steep_count (e : s.q.Exceptions s.rows)
    (ht : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V)) :
    ((steep w e).card:ℝ) ≤ 2*(C₃₂*w.V)/s.q.mStar := by
  have h₀ := zero_lt_one.trans_le s.q.star_ge
  have hm := s.q.star_le.trans (pow_le_pow_right₀ s.q.hl (by decide : 2 ≤ 3))
  have hh := ht.restrict (steep w e) s.q.star_ge hm
  have hlog (j) (hj : j ∈ steep w e) :
      1/2 ≤ Real.log (1+(w.Z j)^2/s.q.mStar^2) := by
    have hz := pow_le_pow_left₀ h₀.le (mem_filter.mp hj).2.2 2
    have hp := (one_le_div (sq_pos_of_pos h₀)).mpr hz
    have he := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ 1+(w.Z j)^2/s.q.mStar^2 by linarith)
    linarith only [he,Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb := (sum_le_sum hlog).trans hh
  rw [sum_const,nsmul_eq_mul] at hb
  rw [mul_div_assoc]
  linarith only [hb]

theorem star (ha : 1/L N ≤ s.d.a) (hp : s.q.throughPlateau = true → s.d.a = 1/T N) :
    1/s.q.mStar ≤ s.d.a/(s.q.M*T N) := by
  have hm := zero_lt_one.trans_le s.q.hm
  have ht := s.q.tp
  unfold Groups.mStar
  split
  next hc =>
    rw [hp hc]
    field_simp
    exact one_le_pow₀ s.q.tg
  exact (show 1/(s.q.M*L N*T N) = (1/L N)/(s.q.M*T N) by ring).trans_le
    (div_le_div_of_nonneg_right ha (by positivity))

def K (r : Proposal s.q s.rows) (z : RowWidths N) (A G C₃₂ : ℝ) :=
  r.C + 2*C₃₂ + 4*G*z.cu^2 + 16*r.C/r.c₁^2 + 4*G*A^2

theorem eq42 (o : OrderData N n k) (e : s.q.Exceptions s.rows)
    (P : Height.Params s.data) (hl : s.late = true) (hr : s.q.HighRule)
    (hd : s.q.p = 2*s.q.pAt (s.q.now-1))
    (hM : o.M = s.q.M) (ho : o.a = s.d.a) (hpl : o.plateau = s.q.throughPlateau)
    (ha : 1/L N ≤ s.d.a) (hp : s.q.throughPlateau = true → s.d.a = 1/T N)
    (hΛ : L N^4 ≤ s.d.Λ) (hcap : e.Caps z .lateTwo A)
    (hunit : ∀ j, 1 ≤ ∑ i, (s.d.v j i)^2) (hG : 5184 ≤ G)
    (hJ : ((w.F₀ \ r.F₁).card:ℝ) ≤ G*s.d.p*T N^3*s.q.B/s.d.Λ^2)
    (hc : 0 ≤ C₃₂) (ht : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V)) :
    (((initial o w e r) \ e.deferred).card:ℝ) ≤
      K r z A G C₃₂ * (s.d.a*w.V/(s.q.M*T N)) := by
  have h₀ := zero_lt_one.trans_le s.q.star_ge
  have h₁ := star ha hp
  have h₂ := o.fend_le_accel (ha.trans_eq ho.symm) (by rw [ho,hpl]; exact hp)
    (hM.trans_le s.q.hm')
  rw [ho,hM] at h₂
  have hC := r.rows.constants.2
  obtain ⟨hv,hb,he⟩ := Radial.V_bounds w P.ha.le
  have ht₀ : ((r.I s.q.mStar).card:ℝ) ≤ r.C*(s.d.a*w.V/(s.q.M*T N)) := by
    refine (r.count _ (RealMove.endpoint_mem _)).trans ?_
    rw [div_eq_mul_one_div]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hb hC.le) h₁
      (by positivity) (by positivity)).trans_eq (by ring)
  have ht₁ : ((steep w e).card:ℝ) ≤ 2*C₃₂*(s.d.a*w.V/(s.q.M*T N)) := by
    refine (steep_count e ht).trans ?_
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by ring)
  have ht₂ := lost_count P hG hJ ha hΛ hcap hunit
  have ht₃ : ((lowFalls o w).card:ℝ) ≤ (16*r.C/r.c₁^2)*(s.d.a*w.V/(s.q.M*T N)) := by
    refine (low_count o w r hl hr hd hM).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hm := zero_lt_one.trans_le s.q.hm
    have ht := s.q.tp
    have hap : 0 < s.d.a := P.ha
    exact (mul_le_mul h₂ he w.energy_nn (by positivity)).trans_eq (by ring)
  have ht₄ := dense_count o w r P hG ha hΛ hcap hunit
  have hc₀ (X Y : Finset (Fin k)) : ((X ∪ Y).card:ℝ) ≤ (X.card:ℝ) + Y.card :=
    by exact_mod_cast card_union_le X Y
  have hs : initial o w e r \ e.deferred ⊆
      r.I s.q.mStar ∪ steep w e ∪ lost e r ∪ lowFalls o w ∪ denseLost o w := by
    intro j hj
    exact (mem_union.mp (mem_sdiff.mp hj).1).resolve_left (mem_sdiff.mp hj).2
  unfold K
  simp only [add_mul]
  exact (Nat.cast_le.mpr (card_le_card hs)).trans ((hc₀ _ _).trans (add_le_add
    ((hc₀ _ _).trans (add_le_add ((hc₀ _ _).trans (add_le_add
      ((hc₀ _ _).trans (add_le_add ht₀ ht₁)) ht₂)) ht₃)) ht₄))

end Slicing.Paper.LateMarks
end
end

@[expose] public section

/-! # §§6–9. Forming the late input from (22), (23), the schedule and the level lists -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Matrix Finset LateSign LiftEnergy Reserved
open Slicing.Body (signingConstant)
open Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k i : ℕ} {ι κ : Type*} {o : OrderData N n k} {z : RowWidths N}
  {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H Λ₀ : ℝ} {P : Height.Params s.data}
  {s₀ : MaxInput N n k κ} {prev : Proposal s₀.q s₀.rows}

/-- Numerical bounds are independent of the choice of signs. -/
structure Stage (h : d.Tests z.hd K final w S) (v : h.test.pair.Split w.V)
    (a : Reservation w r I z) (P : Height.Params s.data) (Λ₀ : ℝ) (i : ℕ)
    (C μ A ε H : ℝ) where
  falls : S = LateMarks.falls o w a.incoming r
  marks : r.X = v.marks (LateMarks.initial o w a.incoming r)
  schedule : Signing.PhaseTwoAt P Λ₀ i
  start : L N^220 ≤ Λ₀
  horizon : i ≤ horizonTwo N
  drad : P.drad = 1
  less : s.q.p*s.q.B ≤ (N:ℝ)^2
  budget : s.HasBudget
  running : 1 ≤ s.q.B
  phase : r.phaseOne = false
  eps : s.d.ε = 1/(N:ℝ)^10
  unit : ∀ j, (∑ i, (s.d.v j i)^2) = 1
  nle : n ≤ N
  kle : k ≤ N
  level : s.q.HighRule
  double : s.q.p = 2*s.q.pAt (s.q.now-1)
  hM : o.M = s.q.M
  plateau : o.plateau = s.q.throughPlateau
  amount : s.q.throughPlateau = true → s.d.a = 1/T N
  h22 : w.Eq22
  compare : ∃ γ gap, w.Eq23 γ gap ∧ (∀ Y S, s.data.d.allowed Y S → 0 ≤ gap Y S) ∧ γ ≤ s.q.B
  smallCoeff : Radial.smallCoeff s*T N ≤ 1/(2*(1+8*Real.pi))
  rows : s.q.Rows s.rows s.c₁ C μ
  mu : 0 ≤ μ
  cover : ∀ j ∉ r.F₁, j ∈ I
  W : ℝ
  G : ℝ
  M : ℝ
  F : ℝ
  w_nn : 0 ≤ W
  w_le : W ≤ Real.sqrt (T N)
  cap : a.incoming.Caps z .lateTwo W
  G_le : 5184 ≤ G
  hJ : ((w.F₀ \ r.F₁).card:ℝ) ≤ G*s.d.p*T N^3*s.q.B/s.d.Λ^2
  count : LateMarks.K r z W G (Radial.coeff r.C μ P.cR) ≤ H
  hT : 40000 ≤ T N
  hC : C ≤ T N
  hr : r.C ≤ T N
  width : 4/r.c₁ ≤ T N
  sign : 4*signingConstant ≤ T N
  shift : 320*signingConstant ≤ s.c₁*Real.sqrt (T N)
  res : 8*(2*(4*signingConstant+a.K)+4) ≤ r.c₁*Real.sqrt (T N)
  large : 65*A ≤ T N
  scale : 2*(s.τ+64*s.cp+32) ≤ T N
  widths : (16*s.q.M*z.ce*z.cw)^2 + 128*r.C*s.q.M*z.cu^2 ≤ a.cw^2
  moment : FallMoments.coefficient (Radial.coeff r.C μ P.cR) r.c₁ ≤ M
  reserve : 9*reserveCoeff (2*((a.l₀:ℝ)+1/a.κ^2)) C a.K M s.q.M ≤ A
  alpha : P.α⁻¹ ≤ A
  chain : 1 + 96*(comparisonConstant h.test.C)^2 ≤ F
  scales : (4*signingConstant)^2*M*s.q.M ≤ F
  main : chainCoeff F ≤ A
  small : ε ≤ 1
  rate : totalRate a.l₀ a.δ a.κ a.cw a.K (L N) ≤ ε/2
  loss : (65*A)/T N^(varsigma N z.D) ≤ ε/2
  extra : 32*h.test.pair.C^2+4*h.test.pair.C ≤ H*(65*A)
  comparison : h.test.pair.C ≤ C
  rowsSmall : s.q.Rows s.rows s.c₁ r.C μ

namespace Stage
variable (t : Stage h v a P Λ₀ i C μ A ε H)
include t

theorem marked : LateMarks.initial o w a.incoming r ⊆ r.X := by
  rw [t.marks]
  exact subset_union_left

theorem tail :
    FallMoments.Tail w.Z (L N^3) (Radial.coeff r.C μ P.cR*w.V) := by
  obtain ⟨γ,gap,h23,hgap,hg⟩ := t.compare
  have he : (s.d.E.card:ℝ) ≤ s.q.B := by rw [s.hE]; exact MaxInput.exception_bound t.budget
  have hd : P.scheduled := by
    rcases P.hΓ with hh|hh
    · exact Or.inl ⟨hh,by rw [t.drad]; linarith only [P.ht]⟩
    exact Or.inr ⟨hh,t.drad⟩
  exact Radial.eq32 P t.rowsSmall t.mu he t.h22 h23 hgap hg h.cp t.smallCoeff hd

theorem price : 8*(r.C*s.q.p*s.q.mStar) ≤ (N:ℝ)^6 :=
  s.q.reserve_price r.rows.constants.2.le t.hr t.less t.running

theorem conditions : a.Conditions := by
  have htL : T N ≤ L N := (le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube
  have hp : 1/L N^3 ≤ s.d.p := by
    rw [t.schedule.price,priceTwo]
    exact (div_le_self zero_le_one (one_le_pow₀ s.q.hl)).trans
      (((one_le_pow₀ s.q.hl).trans t.start).trans
        (le_mul_of_one_le_left t.schedule.init.le (one_le_pow₀ (by norm_num))))
  exact ⟨t.phase,t.eps,⟨_,t.cap⟩,(LateMarks.steep_sub _ _ _ _).trans t.marked,
    LateMarks.norm o w a.incoming r t.marked,fun j => (t.unit j).le,
    t.hr.trans htL,t.widths,hp,⟨C,μ,t.rows,
    s.q.reserve_gaussian t.hT t.rows.constants.2.le t.hC⟩,t.nle,t.kle⟩

theorem premarks :
    (((LateMarks.initial o w a.incoming r \ a.incoming.deferred).card:ℝ)) ≤
    H*(s.d.a*w.V/(s.q.M*T N)) + s.dFail w o z.D 0 := by
  have hΛ := scheduled_lambda t.schedule t.start t.horizon t.drad
  have hA := LateMarks.eq42 o a.incoming P h.late t.level t.double t.hM h.price
    t.plateau (h.min.trans_eq h.price) t.amount
    ((pow_le_pow_right₀ s.q.hl (by decide : 4 ≤ 200)).trans hΛ)
    t.cap (fun j => (t.unit j).ge) t.G_le t.hJ
    (Radial.coeff_nonneg t.rowsSmall.constants.2.le t.mu P.hR) t.tail
  rw [MaxInput.dFail,h.late,ite_eq_left rfl,zero_mul,zero_mul,add_zero]
  exact hA.trans (mul_le_mul_of_nonneg_right t.count
    (div_nonneg (mul_nonneg P.ha.le (Radial.V_bounds w P.ha.le).1)
      (mul_nonneg (zero_le_one.trans s.q.hm) s.q.tp.le)))

def bounds (f : FaceRows o K old w r) :
    Bounds h v a P (LateMarks.initial o w a.incoming r) old C A ε H where
  X := t.falls
  marks := t.marks
  conditions := t.conditions
  rows := f
  M := t.M
  F := t.F
  G := 0
  C₃₂ := Radial.coeff r.C μ P.cR
  first := LateMarks.first _ _ _ _
  steep := LateMarks.steep_sub _ _ _ _
  survival := LateMarks.survival _ _ _ _ h.late t.conditions.capBound t.price t.width t.eps
  tail := t.tail
  premarks := t.premarks
  price := t.price
  drad := t.drad
  terminal := (form_size s.q.ht s.q.hl t.sign).1
  shift := (shift_size s.q.ht s.q.hl z t.shift).2
  cap := (cap_size s.q.ht s.q.hl z a.hK.le t.res).1
  tail_nn := Radial.coeff_nonneg t.rowsSmall.constants.2.le t.mu P.hR
  moment := t.moment
  reserve := t.reserve
  alpha := t.alpha
  width := t.width
  chain := t.chain
  scales := t.scales
  main := t.main
  small := t.small
  count := by
    refine le_trans ?_ t.count
    have ht := Radial.coeff_nonneg t.rowsSmall.constants.2.le t.mu P.hR
    have hg := t.G_le
    have hg' : 0 ≤ t.G := by linarith only [hg]
    have hr := r.rows.constants.2
    unfold LateMarks.K
    repeat apply le_add_of_le_of_nonneg
    all_goals first | exact le_rfl | positivity
  rate := t.rate
  loss := t.loss
  extra := by simpa only [zero_add] using t.extra
  comparison := t.comparison

theorem payment (hp : prev.phaseOne = false) (pl : Bool)
    (ho : o = prev.order hp s.d.a P.ha pl)
    (hn : s.q.now = s₀.q.now+1) (hb : KeepsBirth prev s) :
    PaymentReady o a (LateMarks.initial o w a.incoming r) A :=
  PaymentReady.of_history t.schedule t.start t.horizon t.drad hp pl ho hn hb t.w_nn
    t.w_le t.cap (LateMarks.dense_norm o w a.incoming r Subset.rfl)
    t.cover t.shift t.res t.large t.scale

end Stage
end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §§7–11. A phase-two step from the preceding halted preparation -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation.Across
open Finset Tests LateSign LiftEnergy Reserved
open scoped Classical
variable {N n k i : ℕ} {ι κ : Type*} {p : Preparation N n k ι} {p' : Preparation N n k κ}
  {z : RowWidths N} {V : p.Stop z.hd} (x : Across V p')
  {w : Move p'.s.data} {plan : LatePlan w p'.r z}
  {P : Height.Params p'.s.data} {S : Finset (Fin k)}
  {h : V.d.Tests z.hd V.K p.final w S} {v : h.test.pair.Split w.V}
  {C μ A ε H Λ₀ A₁ R K₀ C₀ : ℝ}

include x
set_option maxHeartbeats 2300000 in
theorem late_step (t : Stage h v plan.input P Λ₀ i C μ A ε H)
    (hCd : p'.s.q.Cd = p.s.q.Cd) (hd : p.s.q.RecentDoubling) (he : p.r.C ≤ C)
    (hface : plan.face = V.K) (hsize : plan.size < plan.face.card)
    (hfix : w.J₀ ⊆ plan.prescribed)
    (hnum : Signing.Coefficients p'.s z ε H (65*A) A₁
      (energyCoeff C p'.s.c₁ p'.r.c₁) R K₀ C₀)
    (hC₀ : 0 ≤ C₀)
    (hlog : ∀ (U : Semis V.d z V.K w p'.r), Controls V.d z V.K w p'.r U →
      ∀ (q : Sys V.d z V.K plan.chosen.J w p'.r C μ)
        (u : Reserved.Data (LateSign.system q) p'.r) (c : u.Choice),
      Stored h v plan.input p.old u → Signed P A ε H c → SignedRaw U c →
      Planned plan c.signing →
      ∀ (i₀ : Fin n) (h₀ : i₀ ∉ plan.chosen.J) (hs : ∀ j, p'.s.d.v j i₀ ≠ 0),
        Reduced c t.schedule (hfix.trans plan.chosen.prescribed) i₀ h₀ hs A A₁ R C₀) :
    ∃ U : Semis V.d z V.K w p'.r, Controls V.d z V.K w p'.r U ∧
    ∃ q : Sys V.d z V.K plan.chosen.J w p'.r C μ,
    ∃ u : Reserved.Data (LateSign.system q) p'.r, ∃ c : u.Choice,
      Stored h v plan.input p.old u ∧ Signed P A ε H c ∧ SignedRaw U c ∧
      Planned plan c.signing ∧ Advanced c t.schedule C₀ := by
  have ho := order_eq (p:=p) (p':=p') h.price P
  have hrows := x.faceRows hCd t.marked
  have b := t.payment p.phase p.plateau ho x.next x.birth
  have hΛ := scheduled_lambda t.schedule t.start t.horizon t.drad
  have hp : p.o.p = p'.s.d.p := x.price.symm.trans p'.s.hp.symm
  have hpl : p.plateau = true → p'.s.d.a = 1/T N := fun hl =>
    t.amount (t.plateau.symm.trans hl)
  have hC : C*T N ≤ L N :=
    (mul_le_mul_of_nonneg_right t.hC p.s.q.tp.le).trans
      (by rw [←sq]; exact (pow_le_pow_right₀ p.s.q.tg (by decide : 2 ≤ 3)).trans p.s.q.hcube)
  exact (t.bounds hrows).plan_step plan b p.r p.phase p.late p.plateau ho hd p.upper he hC
    hp hpl t.rows hΛ (form_size p.s.q.ht p.s.q.hl t.sign).2 p.r.F₁ V.e V.face V.tests
    hface hsize t.schedule hfix t.h22 hnum t.budget hC₀ hlog

end Slicing.Paper.Correction.Dyadic.Preparation.Across
end
end

@[expose] public section

/-! # §§7–9. Deletion count for the actual stopped marks and both insertion chains -/
noncomputable section
namespace Slicing.Paper
open Matrix Finset LateSign LiftEnergy Reserved
open Slicing.Manuscript.Marks (tail tail_le reserve_le late_ratio)
open scoped Classical
variable {N n k i : ℕ} {ι : Type*} {o : OrderData N n k} {z : RowWidths N}
  {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {r : Proposal s.q s.rows} {P : Height.Params s.data}

namespace Reserved.LatePlan
variable (p : LatePlan w r z)

theorem extra_eq (N : ℕ) : extra N = tail (L N) 80 := by
  norm_num [extra,tail]

theorem decay :
    p.δ * L N^17 / Real.sqrt s.d.p ≤ p.threshold / L N^40 * 2^extra N := by
  rw [extra_eq,threshold,RowWidths.σ,show p.δ*(1/L N^3/Real.sqrt s.d.p) =
    p.δ/(L N^3*Real.sqrt s.d.p) by ring]
  exact late_ratio s.q.hl s.d.p_pos p.hδ

def perMark :=
  8*s.d.p*((p.l₀:ℝ)+161*T N)/p.Wu^2 + s.d.p/(z.W₀^2*p.δ^2*L N^34)

theorem perMark_nn : 0 ≤ p.perMark := by
  have hp := s.d.p_pos
  have ht := s.q.tp
  unfold perMark
  positivity

theorem size_le :
    p.size ≤ p.prescribed.card + (r.X.card:ℝ)*p.perMark := by
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have hw := z.hw
  have he := z.he
  have hW : 0 < z.W₀ := by unfold RowWidths.W₀ RowWidths.δ₀; positivity
  have hn : (extra N:ℝ) ≤ 161*T N := by
    rw [extra_eq]
    simpa only [T,Nat.cast_ofNat,show (2:ℝ)*80+1=161 by norm_num] using
      tail_le (L:=L N) s.q.tg 80
  have hp := s.d.p_pos
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _))
  · exact (mul_le_mul_of_nonneg_left (add_le_add_right hn (p.l₀:ℝ)) (by positivity :
      0 ≤ 4*(2*s.d.p/p.Wu^2))).trans_eq (by ring)
  · rw [show z.W₀/L N^40*(p.threshold*2^extra N) =
        z.W₀*(p.threshold/L N^40*2^extra N) by ring]
    exact reserve_le hl hp p.hδ hW p.decay

end Reserved.LatePlan

namespace Correction.Dyadic.Tests
variable {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {a : Reservation w r I z} {C μ A ε H Λ₀ : ℝ}

theorem Planned.ratio {p : LatePlan w r z} {u : Signing s w r} (f : Planned p u)
    (j : Fin k) (hj : j ∈ u.stopped) :
    (∑ i ∈ univ \ u.J, (s.d.v j i/u.reserve j)^2) ≤ s.d.p/(p.δ^2*L N^34) := by
  have hl := zero_lt_one.trans_le s.q.hl
  have hr := u.reserve_pos j hj
  simp_rw [div_pow]
  rw [←sum_div]
  refine (div_le_div_of_nonneg_right (f.stopped j hj) (sq_nonneg _)).trans ?_
  rw [show (u.reserve j*L N^40/(p.threshold*2^LatePlan.extra N))^2/(u.reserve j)^2 =
      1/(1*(p.threshold/L N^40*2^LatePlan.extra N))^2 by
      rw [div_pow,mul_pow,div_right_comm, mul_div_cancel_left₀ _ (by positivity)]
      ring_nf; simp; ring]
  simpa only [one_pow,one_mul] using reserve_le hl s.d.p_pos p.hδ (by norm_num : (0:ℝ) < 1)
    p.decay

namespace Stage
variable (t : Stage h v a P Λ₀ i C μ A ε H)

def markedBound (_t : Stage h v a P Λ₀ i C μ A ε H) :=
  (s.d.ed:ℝ) + H*(s.d.a*w.V/(s.q.M*T N) + s.dFail w o z.D (65*A))

theorem mark_count : (r.X.card:ℝ) ≤ t.markedBound := by
  have he : (r.X.card:ℝ) = (s.d.ed:ℝ) + (r.X \ a.incoming.deferred).card := by
    rw [a.matchesIn.deferred,Groups.Exceptions.ed,add_comm]
    exact_mod_cast (card_sdiff_add_card_eq_card a.marked).symm
  have hp : 0 ≤ h.test.pair.a^2*h.test.pair.s :=
    mul_nonneg (sq_nonneg _) (zero_le_one.trans h.test.pair.hs)
  have heq : s.W w o/(T N^3*T N^(varsigma N z.D)) = h.test.pair.a^2*h.test.pair.s := by
    change _ = h.test.a^2 * T N^(varsigma N z.D)
    have ht := s.q.tp
    have hs := Real.rpow_pos_of_pos ht (varsigma N z.D)
    rw [h.test_size]
    change _ = s.W w o/(T N^3*(T N^(varsigma N z.D))^2)*_
    field_simp
  have hu (Z : ℝ) : s.dFail w o z.D Z = Z*(h.test.pair.a^2*h.test.pair.s) := by
    rw [s.failure_scale w o _ _ h.late,mul_div_assoc,heq]
  have h₁ := t.premarks
  rw [hu,zero_mul,add_zero] at h₁
  rw [he,markedBound,t.marks,mul_add,hu]
  refine add_le_add le_rfl ((v.mark_count _ _).trans (add_le_add h₁ ?_))
  rw [mul_assoc,←mul_assoc H]
  exact mul_le_mul_of_nonneg_right t.extra hp

variable {p : LatePlan w r z} (b : Stage h v p.input P Λ₀ i C μ A ε H)

def coordinateBound (b : Stage h v p.input P Λ₀ i C μ A ε H) :=
  5184*s.d.p*w.E/s.d.Λ^2 + b.G*s.d.p*T N^3*s.q.B/s.d.Λ^2 + b.markedBound*p.perMark

theorem size (hp : p.prescribed ⊆ univ \ r.F₁) :
    p.size ≤ b.coordinateBound := by
  have h₀ := w.J₀_count P.hr
  rw [b.drad,one_mul] at h₀
  have hs : p.prescribed ⊆ w.J₀ ∪ (w.F₀ \ r.F₁) := by
    intro i hi
    by_cases h : i ∈ w.J₀
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,(mem_sdiff.mp
      (hp hi)).2⟩)
  have hh : (p.prescribed.card:ℝ) ≤ w.J₀.card + ((w.F₀ \ r.F₁).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  exact p.size_le.trans (add_le_add (hh.trans (add_le_add h₀ b.hJ))
    (mul_le_mul_of_nonneg_right b.mark_count p.perMark_nn))

end Stage
end Correction.Dyadic.Tests
end Slicing.Paper
end
end

@[expose] public section

/-! # §7. The moving-block estimate on a face with zero padded coordinates

A zero term leaves the block unchanged. A block can end only if its
starting mass is positive. This allows arbitrary column vectors. -/
noncomputable section
namespace Slicing.Manuscript.Marks.Track
open Finset
variable {n : ℕ} {a : Fin n → ℝ} {F : Finset (Fin n)}
  {M l₀ t : ℕ} {p Wu W₀ κ : ℝ}

private def advancePos (u : Track a F M) {i : Fin n} (hi : i ∈ F) (ha : 0 < mass a (u.B u.d))
    (hm : u.d < M) (h : mass a (F.erase i) ≤ mass a (u.B u.d)/4) :
    Track a (F.erase i) M where
  d := u.d + 1
  B := Function.update u.B (u.d+1) (F.erase i)
  length := hm
  rem := by simp
  nest := by
    intro j hj
    by_cases h' : j = u.d
    · subst j
      simpa using (erase_subset i F).trans u.rem
    · simp only [Function.update_of_ne (show j+1 ≠ u.d+1 from by omega),
        Function.update_of_ne (show j ≠ u.d+1 from by omega)]
      exact u.nest j (by omega)
  prev := by
    intro j hj
    rw [Function.update_of_ne (show j ≠ u.d+1 from by omega)]
    by_cases h' : j = u.d
    · subst j; exact ha
    · exact u.prev j (by omega)
  ratio := by
    intro j hj
    by_cases h' : j = u.d
    · subst j; simpa using h
    · simp only [Function.update_of_ne (show j+1 ≠ u.d+1 from by omega),
        Function.update_of_ne (show j ≠ u.d+1 from by omega)]
      exact u.ratio j (by omega)
  current := by
    intro _
    rw [Function.update_self]
    linarith only [mass_nn a (F.erase i)]

private theorem normalizedStep {A R S c : ℝ}
    (hA : 0 < A) (hR : 0 < R) (h : S+c=R) (hc : 0 ≤ c)
    (hp : 0 < p) (hu : 0 < Wu) (h4 : A ≤ 4*R) :
    (p*c/R)/Wu^2 + 4*(p/Wu^2)*(S/A) ≤ 4*(p/Wu^2)*(R/A) := by
  have he := mul_le_mul_of_nonneg_left h4 hc
  have hh : S = R - c := by linarith only [h]
  rw [hh]
  field_simp
  linarith only [he]

theorem padded_step (u : Track a F (l₀+t)) (h : Parameters l₀ p Wu W₀ κ)
    {i : Fin n} (hi : i ∈ F) :
    ∃ v : Track a (F.erase i) (l₀+t),
      u.fee p Wu W₀ κ i + v.remaining p Wu W₀ κ ≤ u.remaining p Wu W₀ κ := by
  by_cases hm : u.d = l₀+t
  · let v := u.keep (i:=i) (by intro h; omega)
    refine ⟨v,?_⟩
    have he : v.d = l₀+t := hm
    have hv : v.target l₀ κ = u.target l₀ κ := rfl
    rw [fee,ite_eq_left hm,remaining,ite_eq_left he,remaining,ite_eq_left hm,hv,div_pow,
        div_div,mul_pow,mul_comm (u.target l₀ κ ^ 2),← add_div,add_comm,mass_erase a hi]
  have hd : u.d < l₀+t := lt_of_le_of_ne u.length hm
  rcases (mass_nn a F).eq_or_lt with hz|hF
  · have hs := mass_nn a (F.erase i)
    have hc := mass_erase a hi
    have he : mass a (F.erase i) = mass a F := by linarith only [hs,hc,hz,sq_nonneg (a i)]
    let v := u.keep (i:=i) (by intro _; rw [he]; exact u.current hd)
    refine ⟨v,?_⟩
    rw [fee,ite_eq_right hm,remaining,remaining,show v.d = u.d from rfl,
      show v.B = u.B from rfl,ite_eq_right hm,ite_eq_right hm,he,← hz,div_zero,
      zero_div,zero_add]
  have hb := hF.trans_le (mass_mono a u.rem)
  have ht := normalizedStep hb hF (mass_erase a hi) (sq_nonneg _) h.hp h.hu (u.current hd)
  rw [fee,ite_eq_right hm,remaining,ite_eq_right hm]
  by_cases stop : mass a (F.erase i) ≤ mass a (u.B u.d)/4
  · let v := u.advancePos hi hb hd stop
    refine ⟨v,?_⟩
    have he : l₀+t-v.d = l₀+t-u.d-1 := by
      change l₀+t-(u.d+1) = _
      omega
    have hv := v.remaining_le h
    rw [he] at hv
    have hs := mass_nn a (F.erase i)
    have hp := h.hp
    have hn : 0 ≤ 4 * (p/Wu^2) * (mass a (F.erase i)/mass a (u.B u.d)) := by positivity
    linarith only [hv,hn,ht]
  · let v := u.keep (i:=i) (by intro _; linarith only [not_le.mp stop])
    refine ⟨v,?_⟩
    have he : v.d ≠ l₀+t := hm
    rw [remaining,ite_eq_right he,show v.d = u.d from rfl,show v.B = u.B from rfl]
    linarith only [ht]

end Slicing.Manuscript.Marks.Track
end
end

@[expose] public section

/-! # §7. Joint deletion for moving marks, stopped marks and all ordinary tests -/
noncomputable section
namespace Slicing.Paper.Correction.ColumnTest
open Finset Slicing.Manuscript.Marks
open scoped Classical
variable {n k m b : ℕ} {l₀ t : ℕ} {p W W₀ κ : ℝ}
  {a : Fin k → Fin n → ℝ} {F : Finset (Fin n)}

private theorem erase_image (e : Fin (m+1) ↪ Fin n) (i : Fin (m+1)) :
    (univ.map e).erase (e i) = univ.map (i.succAboveEmb.trans e) := by
  symm
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨u,_,rfl⟩ := mem_map.mp hj
    exact mem_erase.mpr ⟨fun h => Fin.succAbove_ne i u (e.injective h),
      mem_map.mpr ⟨_,mem_univ _,rfl⟩⟩
  · have hi : e i ∈ univ.map e := mem_map.mpr ⟨i,mem_univ _,rfl⟩
    simp [card_erase_of_mem hi]

theorem joint (q : ColumnTest b) (inc : Fin b ↪ Fin n)
    (h : Parameters l₀ p W W₀ κ) (e : Fin m ↪ Fin b)
    (he : F = univ.map (e.trans inc)) (u : Tracks a F (l₀+t)) :
    ∃ (G : Finset (Fin n)) (l : ℕ) (e' : Fin l ↪ Fin b) (v : Tracks a G (l₀+t)),
      G ⊆ F ∧ G = univ.map (e'.trans inc) ∧
      (∀ i, q.score e' i ≤ 1/4) ∧ (∀ i ∈ G, passes v p W W₀ κ i) ∧
      ((F \ G).card:ℝ) ≤ (∑ j, (u j).remaining p W W₀ κ) + 4*(q.pot e-q.pot e') := by
  induction m generalizing F with
  | zero =>
    have hh : F = ∅ := by simpa using he
    refine ⟨F,0,e,u,Subset.refl _,he,fun i => Fin.elim0 i,?_,?_⟩
    · intro i hi; exact absurd (hh ▸ hi) (notMem_empty _)
    simpa using sum_nonneg (s:=univ) (fun j _ => (u j).remaining_nonneg h)
  | succ m ih =>
    by_cases hd : ∀ i, q.score e i ≤ 1/4 ∧ passes u p W W₀ κ (inc (e i))
    · refine ⟨F,m+1,e,u,Subset.refl _,he,fun i => (hd i).1,?_,?_⟩
      · intro j hj
        obtain ⟨i,_,rfl⟩ := mem_map.mp (he ▸ hj)
        exact (hd i).2
      simpa using sum_nonneg (s:=univ) (fun j _ => (u j).remaining_nonneg h)
    obtain ⟨i,hi⟩ := not_forall.mp hd
    have hmem : inc (e i) ∈ F := he ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
    choose w hw using (fun j => (u j).padded_step h hmem)
    have he' : F.erase (inc (e i)) = univ.map ((i.succAboveEmb.trans e).trans inc) := by
      rw [he]; exact erase_image (e.trans inc) i
    obtain ⟨G,l,f,v,hs,hg,hq,hv,hcnt⟩ := ih (i.succAboveEmb.trans e) he' w
    refine ⟨G,l,f,v,hs.trans (erase_subset _ _),hg,hq,hv,?_⟩
    have hstep := sum_le_sum (s:=univ) (fun j _ => hw j)
    rw [sum_add_distrib] at hstep
    have heq : ((F.erase (inc (e i)) \ G).card:ℝ) + 1 = ((F \ G).card:ℝ) := by
      rw [show F.erase (inc (e i)) \ G = (F \ G).erase (inc (e i)) by ext; simp; tauto]
      exact_mod_cast card_erase_add_one
        (mem_sdiff.mpr ⟨hmem,fun h => notMem_erase _ _ (hs h)⟩)
    have hdrop := q.drop e i
    by_cases hb : q.score e i ≤ 1/4
    · have bad := fails u h (show ¬ passes u p W W₀ κ (inc (e i)) from fun h => hi ⟨hb,h⟩)
      linarith only [heq,hcnt,hstep,hdrop,q.nn e i,bad]
    have hnn := sum_nonneg (s:=univ) fun j _ => (u j).fee_nonneg h (inc (e i))
    linarith only [heq,hcnt,hstep,hdrop,hnn,hb]

end Slicing.Paper.Correction.ColumnTest
end
end

@[expose] public section

/-! # §7. Recording halving blocks on the common surviving face -/
noncomputable section
namespace Slicing.Paper.Correction.ColumnTest
open Finset Slicing.Manuscript.Marks
open scoped Classical
variable {n k m : ℕ} {l₀ t : ℕ} {p W W₀ κ : ℝ}
  {a : Fin k → Fin n → ℝ} {F K A : Finset (Fin n)}

private theorem prescribe (a : Fin k → Fin n → ℝ) (h : Parameters l₀ p W W₀ κ)
    (J : Finset (Fin n)) :
    ∃ u : Tracks a (univ \ J) (l₀+t), ∀ j, (u j).remaining p W W₀ κ ≤
      (Track.start (a j) univ (l₀+t)).remaining p W W₀ κ := by
  induction J using Finset.induction_on with
  | empty =>
    rw [sdiff_empty]
    exact ⟨fun j => Track.start _ _ _,fun _ => le_rfl⟩
  | @insert i J hi ih =>
    obtain ⟨u,hu⟩ := ih
    have hh : i ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,hi⟩
    choose w hw using fun j => (u j).padded_step h hh
    rw [show univ \ insert i J = (univ \ J).erase i by ext; simp]
    exact ⟨w,fun j => (le_add_of_nonneg_left ((u j).fee_nonneg h i)).trans
      ((hw j).trans (hu j))⟩

theorem prepare_joint (F : Finset (Fin n)) (q : ColumnTest F.card)
    (a : Fin k → Fin n → ℝ) (h : Parameters l₀ p W W₀ κ) (t : ℕ) :
    ∃ (K : Finset (Fin n)) (l : ℕ) (e : Fin l ↪ Fin F.card) (v : Tracks a K (l₀+t)),
      K ⊆ F ∧ K = univ.map (e.trans (F.orderEmbOfFin rfl).toEmbedding) ∧
      (∀ i, q.score e i ≤ 1/4) ∧ (∀ i ∈ K, passes v p W W₀ κ i) ∧
      ((F \ K).card:ℝ) ≤ k * (4*(p/W^2)*((l₀:ℝ)+t) + reserve t W₀ κ) +
        4*(q.pot (Function.Embedding.refl _) - q.pot e) := by
  have hs := prescribe (t:=t) a h (univ \ F)
  rw [show univ \ (univ \ F) = F by ext; simp] at hs
  obtain ⟨u,hu⟩ := hs
  let inc := (F.orderEmbOfFin rfl).toEmbedding
  have he : F = univ.map inc := by
    symm
    apply eq_of_subset_of_card_le _ (by simp)
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact F.orderEmbOfFin_mem rfl j
  obtain ⟨K,l,e,v,hK,he',hq,hv,hcnt⟩ := q.joint inc h (Function.Embedding.refl _) he u
  refine ⟨K,l,e,v,hK,he',hq,hv,hcnt.trans (add_le_add_left ?_ _)⟩
  have hh := sum_le_sum (s:=univ) (fun j _ => (hu j).trans
    ((Track.start (a j) univ (l₀+t)).remaining_le h))
  simpa only [Track.start,Nat.sub_zero,Nat.cast_add,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] using hh

private theorem active_blocks {x : Fin n → ℝ} {b : ℝ}
    (h : Blocks x (univ \ K) l₀ κ b) (hz : ∀ i ∉ A, x i = 0) :
    Blocks x (A \ K) l₀ κ b := by
  obtain ⟨S,s,hS,hd,hp,hb,hdec,hlo,hhi⟩ := h
  have he (t) : (∑ i ∈ S t ∩ A, (x i)^2) = ∑ i ∈ S t, (x i)^2 := by
    apply sum_subset inter_subset_left
    intro i hi hh
    simp [hz i (fun hm => hh (mem_inter.mpr ⟨hi,hm⟩))]
  refine ⟨fun t => S t ∩ A,s,?_,?_,hp,hb,hdec,fun i hi => by rw [he]; exact hlo i hi,
    fun i hi => by rw [he]; exact hhi i hi⟩
  · intro i hi j hj
    exact mem_sdiff.mpr ⟨(mem_inter.mp hj).2,(mem_sdiff.mp (hS i hi (mem_inter.mp hj).1)).2⟩
  exact fun i hi j hj hn => (hd i hi j hj hn).mono inter_subset_left inter_subset_left

theorem prepare_active (h : Parameters l₀ p W W₀ κ) (v : Tracks a K (l₀+t))
    (hv : ∀ i ∈ K, passes v p W W₀ κ i) (hz : ∀ j i, i ∉ A → a j i = 0) :
    ∃ u : Prepared a (A \ K) l₀ t p W W₀ κ, u.J = A \ K := by
  have hstop j (hj : j ∈ stoppedSet v) : (v j).d = l₀+t := (mem_filter.mp hj).2
  have hm j : (∑ i ∈ univ \ (A \ K), (a j i)^2) = Slicing.Manuscript.Marks.mass (a j) K := by
    symm
    apply sum_subset
    · exact fun i hi => mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp h).2 hi⟩
    intro i hi hk
    simp [hz j i (fun ha => (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨ha,hk⟩))]
  refine ⟨{
    J := A \ K
    H := stoppedSet v
    b := fun j => (v j).target l₀ κ
    prescribed := Subset.refl _
    count := le_add_of_nonneg_right (by have := h.hp; positivity)
    positive := fun j hj => (v j).target_pos h.hl h.hκ (by rw [hstop j hj]; omega)
    blocks := fun j hj => active_blocks ((v j).blocks (by rw [hstop j hj]; omega) _) (hz j)
    small := fun j hj => (hm j).trans_le ((v j).small h.hl h.hκ (hstop j hj).ge)
    moving := ?_
    stopped := ?_ },rfl⟩
  · intro i hi
    by_cases ha : i ∈ A
    · have hk : i ∈ K := by_contra fun hn => hi (mem_sdiff.mpr ⟨ha,hn⟩)
      apply (div_le_one (sq_pos_of_pos h.hu)).mp
      rw [sum_div]
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (hv i hk).1
      intro j hj
      have he : (v j).d ≠ l₀+t := fun hh => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
      rw [Track.fee,ite_eq_right he,hm]
    simpa [fun j => hz j i ha] using sq_nonneg W
  · intro i hi
    by_cases ha : i ∈ A
    · have hk : i ∈ K := by_contra fun hn => hi (mem_sdiff.mpr ⟨ha,hn⟩)
      apply (div_le_one (sq_pos_of_pos h.h₀)).mp
      rw [sum_div]
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (hv i hk).2
      intro j hj
      rw [Track.fee,ite_eq_left (hstop j hj)]
    simpa [fun j => hz j i ha] using sq_nonneg W₀

end Slicing.Paper.Correction.ColumnTest
end
end

@[expose] public section

/-! # §7. The deletion history for a simultaneous preparation and equation (40)

The marked terms are kept separate. The threshold on the squared
ordinary tests is one quarter, leaving room for the old target change.
-/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation
open Finset OrderData
open scoped Classical
section
variable {N n k : ℕ} {ι κ : Type*} {D : ℝ} (p : Preparation N n k ι)
structure WithMarks (hD : 1 < D) where
  d : Dyadic p.o
  K : Finset (Fin n)
  t : ℕ
  e : Fin t ↪ Fin p.r.F₁.card
  sub : K ⊆ p.r.F₁
  face : K = univ.map (e.trans (p.r.F₁.orderEmbOfFin rfl).toEmbedding)
  matrix : (d.paddedChain hD K).A = p.o.restrict K
  strict : ∀ i, ((d.beforeFace hD p.r.F₁).face e).tests (eta N D/L N^2) i +
      (d.more hD p.r.F₁ p.final p.old).score e i ≤ 1/4
  mark : ℝ
  decrease : let f := d.beforeFace hD p.r.F₁
             let u := eta N D/L N^2
             let q := d.more hD p.r.F₁ p.final p.old
             ((p.r.F₁ \ K).card:ℝ) ≤ mark + 4*((f.potential u - (f.face e).potential u) +
               (q.pot (Function.Embedding.refl _) - q.pot e))

variable {p} {hD : 1 < D} (v : p.WithMarks hD)

theorem WithMarks.tests (i : Fin v.t) :
    ((v.d.beforeFace hD p.r.F₁).face v.e).tests (eta N D/L N^2) i +
      (v.d.more hD p.r.F₁ p.final p.old).score v.e i ≤ 1 :=
  (v.strict i).trans (by norm_num)

theorem WithMarks.single (hc : p.r.C ≤ L N) (hT : T N^300 ≤ L N) :
    ((p.r.F₁ \ v.K).card:ℝ) ≤ v.mark + 4*(L N * listSq p.o p.r.F₁ v.K p.old +
      L N/eta N D^2 * listSq p.o p.r.F₁ v.K (p.o.recent \ p.o.C) +
      singleBound p.o D p.r.C p.final v.K) :=
  v.d.count_survivors_marks hD p.r.F₁ p.final p.old v.e v.sub v.face p.prepared
    hc p.lower p.upper p.s.q.hm' hT p.later v.decrease

/-- A step to the next input. Group indices are allowed to change. -/
structure JointAcross (p' : Preparation N n k κ) where
  w : Move p.s.data
  u : Signing p.s w p.r
  ρ : Fin k → ℝ
  pos : ∀ j, 0 < ρ j
  next : p'.s.q.now = p.s.q.now+1
  late : p'.s.q.lateStart = p.s.q.lateStart
  price : p'.s.q.p = 2*p.s.q.p
  birth : KeepsBirth p.r p'.s
  rows : p'.s.q.ordinary ⊆ u.ordinary
  coeff : ∀ j i, p'.s.d.v j i = if i ∈ v.K then p.s.d.v j i / ρ j else 0
  target : ∀ j ∈ p'.s.q.ordinary, p'.s.target j = u.nextTarget j / ρ j

variable {v} {p' : Preparation N n k κ} (x : JointAcross v p')

include x
theorem JointAcross.agree : p.o.Agrees v.K p'.s := by
  intro j hj ho
  obtain ⟨b,he,_,he'⟩ := x.u.successful_multiple v.sub (x.rows ho) (x.pos j)
    (x.coeff j) (x.target j ho)
  rw [he,he' hj,one_smul]
  rfl

theorem JointAcross.retain : Retains p.o v.K p'.o p'.r.F₁ (lowSet p'.o) :=
  retains_proposal p'.r p'.phase p'.pos p'.plateau x.agree x.price.symm
    (recent_metadata p.phase p.pos p.plateau x.next x.birth)

theorem JointAcross.enter :
    remaining p'.o p'.r.F₁ + (∑ j ∈ entry p'.r, onSq p'.o p'.r.F₁ j) ≤
      remaining p.o v.K + 2*max 1 p.r.C*(p.o.p*p.o.Q) :=
  entry_bound p'.r p'.phase p'.pos p'.plateau p.prepared
    (by rw [x.late,x.next]; exact p.late) x.agree x.price.symm
    (recent_metadata p.phase p.pos p.plateau x.next x.birth)

end
variable {N n k m : ℕ} {I : ℕ → Type*} {κ : Type*} {C D : ℝ} {hD : 1 < D}
  (p : ∀ i, Preparation N n k (I i)) (v : ∀ i, (p i).WithMarks hD)
  (edges : ∀ i, i+1 < m → JointAcross (v i) (p (i+1)))
  (hC : ∀ i < m, (p i).r.C = C)

include edges hC

/-- The count on any prefix of late preparations, including a last
preparation that need not yet have an outgoing signing. -/
theorem eq40_joint (hc : C ≤ L N) (hT : T N^300 ≤ L N)
    (first : (p 0).s.q.lateStart = (p 0).s.q.now+1)
    (births : ℕ → Finset (Fin k))
    (hb : ∀ i ∈ (p 0).s.q.I, (p 0).s.q.phaseOne i = false → (p 0).s.q.h i = 1 →
      ((p 0).s.q.G i).rows ⊆ births ((p 0).s.q.G i).birth.step) :
    let Mearly1 := ∑ t ∈ range (p 0).s.q.now, 2*(p 0).s.q.pAt t * ((births t).card:ℝ)
    (∑ i ∈ range m, (((p i).r.F₁ \ (v i).K).card:ℝ)) ≤
      (∑ i ∈ range m, (v i).mark) + 4*(L N * (∑ i ∈ range m, listSq (p i).o (p i).r.F₁ (v i).K (p i).old) +
      optionalBound (range m) (fun i => (p i).o) (fun i => (p i).final) (202*max 1 C)
        D Mearly1 (fun i => (v i).K)) := by
  intro Mearly1
  have he : 0 ≤ Mearly1 := by
    apply sum_nonneg
    intro t ht
    have := (p 0).s.q.price_pos t (mem_range.mp ht).le
    positivity
  refine optional_count_marks (F:=fun i => (p i).r.F₁) (old:=fun i => (p i).old)
    (fun i hi => (hC i hi) ▸ (p i).prepared) (fun i _ => (p i).s.q.hm')
    (fun i _ => (v i).sub) (fun i hi => (edges i hi).retain) he (fun _ => ?_) ?_
  · exact early_one (p 0).r (p 0).phase (p 0).pos (p 0).plateau first births hb
  · intro i hi
    rw [← hC i hi]
    exact (v i).single ((hC i hi).trans_le hc) hT

/-- The old-age mass immediately following (40). The collection indexed by
B includes the failed assignments from both phases before this prefix. -/
theorem old_mass_joint (first : (p 0).s.q.lateStart = (p 0).s.q.now+1)
    (B : Finset κ) (W : κ → ℝ) (R : κ → Finset (Fin k))
    (hw : ∀ t ∈ B, 0 ≤ W t)
    (hb : ∀ l ∈ (p 0).r.labels, ∃ t ∈ B, ((p 0).r.proposedGroup l).rows ⊆ R t ∧
      ((p 0).r.proposedGroup l).birth.weight N = W t) :
    (∑ i ∈ range m, ∑ j ∈ entry (p i).r, onSq (p i).o (p i).r.F₁ j) ≤
      2*max 1 C * ((∑ t ∈ B, W t * ((R t).card:ℝ)) +
         ∑ i ∈ range m, (p i).o.p*(p i).o.Q) := by
  refine entry_prefix (o:=fun i => (p i).o) (F:=fun i => (p i).r.F₁)
    (K:=fun i => (v i).K) (E:=fun i => entry (p i).r) (fun i _ => (v i).sub)
    (sum_nonneg (fun t ht => mul_nonneg (hw t ht) (Nat.cast_nonneg _))) ?_ ?_
  · intro hm
    rw [← hC 0 hm]
    exact first_entry (p 0).r (p 0).phase (p 0).pos (p 0).plateau first B W R hw hb
  intro i hi
  rw [← hC i (Nat.lt_of_succ_lt hi)]
  exact (edges i hi).enter

end Slicing.Paper.Correction.Dyadic.Preparation
namespace Slicing.Paper.Correction.Dyadic.Preparation.JointAcross
open Finset Tests LiftEnergy Reserved
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {p : Preparation N n k ι} {p' : Preparation N n k κ}
  {D : ℝ} {hD : 1 < D} {v : p.WithMarks hD} (x : JointAcross v p')
  {w : Move p'.s.data} {e : p'.s.q.Exceptions p'.s.rows}

include x
theorem ratio (hCd : p'.s.q.Cd = p.s.q.Cd) {j : Fin k} (hj : j ∈ p'.s.q.ordinary) :
    p'.s.q.rowRatio j = p.o.f j := by
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  obtain ⟨l,hl,hj',hb⟩ := x.birth i hi j hj
  have h₁ := p'.s.q.born i hi
  rw [hb,x.next] at h₁
  have h₂ := (p.r.proposed p.phase).born l hl
  change (p.r.proposedGroup l).birth.step + 1 + (p.r.proposedGroup l).age = p.s.q.now+1 at h₂
  have he : (p'.s.q.G i).age = (p.r.proposedGroup l).age := by omega
  rw [p'.s.q.rowRatio_eq p'.r.rows hi hj,x.price]
  change _ = p.r.proposedWeight (p.r.labelOf j) / (2*p.s.q.p)
  rw [p.r.label_eq hl hj',Groups.w,Proposal.proposedWeight,Group.weight,Group.weight,
      Group.updates,Group.updates,Groups.lateSteps,x.next,x.late,hCd,hb,he]

omit x in
theorem order_eq (ha : p.a = p'.s.d.a) (P : Height.Params p'.s.data) :
    p.o = p.r.order p.phase p'.s.d.a P.ha p.plateau := by
  unfold o
  congr

theorem faceRows (hCd : p'.s.q.Cd = p.s.q.Cd)
    (hm : LateMarks.initial p.o w e p'.r ⊆ p'.r.X) :
    FaceRows p.o v.K p.old w p'.r := by
  refine ⟨x.agree,?_,?_⟩
  · intro j hj hn
    have ho := (mem_sdiff.mp hj).1
    obtain ⟨b,hb,hb',_⟩ := x.u.successful_multiple v.sub (x.rows ho)
      (x.pos j) (x.coeff j) (x.target j ho)
    exact ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(x.u.mem_ordinary.mp
      (x.rows ho)).1⟩,hn⟩,b,hb,hb'⟩
  · intro j hj
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    obtain ⟨ho,hx⟩ := mem_sdiff.mp hj
    have hc : p.o.fend ≤ p.o.f j := le_of_not_gt (fun hp => hx
      (LateMarks.low p.o w e p'.r hm j ho hf (by rw [x.ratio hCd ho]; exact hp)))
    exact mem_filter.mpr ⟨p.r.recent_of_cutoff p.phase p.late p.pos p.plateau
      (x.u.mem_ordinary.mp (x.rows ho)).1 hc,hc⟩

end Slicing.Paper.Correction.Dyadic.Preparation.JointAcross
end
end

@[expose] public section

/-! # §7. A common choice of all the coordinates, before signing -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation
open Finset Reserved Slicing.Manuscript.Marks
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {D : ℝ} (p : Preparation N n k ι)
  {l₀ : ℕ} {price W W₀ κ : ℝ} {A : Finset (Fin n)}

theorem with_marks (hD : 1 < D) (a : Fin m → Fin n → ℝ)
    (h : Parameters l₀ price W W₀ κ) (t : ℕ)
    (hz : ∀ j i, i ∉ A → a j i = 0) :
    ∃ v : p.WithMarks hD, ∃ u : Prepared a (A \ v.K) l₀ t price W W₀ κ,
      u.J = A \ v.K ∧
      v.mark = m * (4*(price/W^2)*((l₀:ℝ)+t) + reserve t W₀ κ) := by
  obtain ⟨d⟩ := exists_order p.o p.lower
  let f := d.beforeFace hD p.r.F₁
  let u := eta N D/L N^2
  let g := d.more hD p.r.F₁ p.final p.old
  let q := (f.column u).join g
  obtain ⟨K,l,e,v,hs,he,hq,hv,hcnt⟩ := ColumnTest.prepare_joint p.r.F₁ q a h t
  obtain ⟨w,hw⟩ := ColumnTest.prepare_active h v hv hz
  refine ⟨⟨d,K,l,e,hs,he,d.padded_A hD K,hq,_,?_⟩,w,hw,rfl⟩
  change _ ≤ _ + 4*((f.potential u-(f.face e).potential u) +
    (g.pot (Function.Embedding.refl _)-g.pot e))
  rw [← add_sub_add_comm]
  exact hcnt

variable {z : RowWidths N} {w : Move p.s.data}

def combined (b : LatePlan w p.r z) (v : p.WithMarks z.hd) : LatePlan w p.r z :=
  { b with prescribed := b.face \ v.K
           sub := sdiff_subset }

structure JointPlan (b : LatePlan w p.r z) where
  v : p.WithMarks z.hd
  marks : (p.combined b v).Prepared
  active : marks.J = b.face \ v.K
  count : v.mark ≤ (p.r.X.card:ℝ)*b.perMark

theorem joint_plan (b : LatePlan w p.r z) : Nonempty (p.JointPlan b) := by
  have ht := p.s.q.tp
  have hl := zero_lt_one.trans_le p.s.q.hl
  have hp := p.s.d.p_pos
  have hw := z.hw
  have he := z.he
  have hd := b.hδ
  have h : Parameters b.l₀ (2*p.s.d.p) b.Wu (z.W₀/L N^40) b.threshold :=
    ⟨b.hl,by positivity,b.hw,by unfold RowWidths.W₀ RowWidths.δ₀; positivity,
      by unfold LatePlan.threshold RowWidths.σ; positivity⟩
  obtain ⟨v,y,hy,hm⟩ := p.with_marks z.hd (fun j => p.s.d.v (index p.r.X j)) h
    (LatePlan.extra N) (fun j => b.padded _)
  refine ⟨v,y,hy,?_⟩
  have hu := b.size_le
  rw [LatePlan.size] at hu
  rw [hm]
  exact (le_of_add_le_add_left hu)

namespace JointPlan
variable {p} {b : LatePlan w p.r z} (g : p.JointPlan b)

theorem subset : g.marks.J ⊆ b.face := g.active ▸ sdiff_subset

theorem cover (h : ∀ i ∉ p.r.F₁, i ∈ b.face) :
    ∀ i ∉ p.r.F₁, i ∈ g.marks.J := by
  rw [g.active]
  exact fun i hi => mem_sdiff.mpr ⟨h i hi,fun hh => hi (g.v.sub hh)⟩

theorem fixed (h : ∀ i ∉ p.r.F₁, i ∈ b.face) (hf : p.r.F₁ ⊆ w.F₀) :
    w.J₀ ⊆ g.marks.J :=
  fun i hi => g.cover h i (fun h' => (mem_sdiff.mp (hf h')).2 hi)

theorem deleted :
    (g.marks.J.card:ℝ) ≤ (b.face \ p.r.F₁).card + ((p.r.F₁ \ g.v.K).card:ℝ) := by
  rw [g.active]
  have hs : b.face \ g.v.K ⊆ (b.face \ p.r.F₁) ∪ (p.r.F₁ \ g.v.K) := by
    intro i hi
    by_cases hf : i ∈ p.r.F₁
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hf,(mem_sdiff.mp hi).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,hf⟩)
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

def input := (p.combined b g.v).reservation g.marks g.subset

end JointPlan
end Slicing.Paper.Correction.Dyadic.Preparation
end
end

@[expose] public section

/-! # §§1 and 7. Reading ordinary and old column bounds after the signed restriction -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation
open Finset OrderData Reserved Signing RealMove Slicing.Manuscript
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {p : Preparation N n k ι}
  {D : ℝ} {hD : 1 < D} (v : p.WithMarks hD) {i : Fin n} {j : Fin k}

theorem WithMarks.old_square (hi : i ∈ v.K) :
    (∑ j, (rawList p.o v.K p.old (oldWidth N) j i)^2) ≤ 1/4 := by
  obtain ⟨l,_,rfl⟩ := mem_map.mp (v.face ▸ hi)
  have h := v.d.extra_cap hD v.K p.final p.r.F₁ v.e p.old v.face l
  simp only [extraRows,Fin.sum_univ_add,Fin.append_left,Fin.append_right] at h
  have hn := (v.d.beforeFace hD p.r.F₁).column (eta N D/L N^2) |>.nn v.e l
  exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans
    ((le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans
      (h.trans ((le_add_of_nonneg_left hn).trans (v.strict l))))

theorem WithMarks.recent_square (hi : i ∈ v.K) :
    (∑ j, (v.d.recentList hD v.K j i)^2) ≤ 1 :=
  v.d.four_cap hD v.K p.final p.r.F₁ v.e p.old v.face v.tests 0 i hi

theorem WithMarks.recent_eq (hj : j ∈ p.o.recent) :
    p.o.restrict v.K j = Real.sqrt (p.o.uSq D j) • v.d.recentList hD v.K j := by
  rw [recentList]
  split
  next hc =>
    have hp := Real.sqrt_pos.mpr (LiftEnergy.scale_pos p.o hD j)
    funext i
    rw [Pi.smul_apply,smul_eq_mul,(v.d.paddedChain hD v.K).scaled D _ hc,
      v.d.padded_A hD v.K,mul_div_cancel₀ _ hp.ne']
  next hc =>
    have hn : j ∉ p.o.B := fun h => hc (p.o.Bplus_subset_C p.s.q.hm' (p.o.B_subset_Bplus h))
    have hw := width_pos p.o.lp (by linarith only [p.o.ht]) hD
    rw [p.o.uSq_outside D hn,Real.sqrt_sq hw.le,rawList,ite_eq_left (mem_sdiff.mpr ⟨hj,hc⟩),
      smul_inv_smul₀ hw.ne']

theorem WithMarks.old_eq (hj : j ∈ p.old) :
    p.o.restrict v.K j = oldWidth N • rawList p.o v.K p.old (oldWidth N) j := by
  rw [rawList,ite_eq_left hj,smul_inv_smul₀ (oldWidth_pos p.o.lp).ne']

theorem old_le_eta (p : Preparation N n k ι) (hD : 1 < D) : oldWidth N ≤ eta N D := by
  have ht : 1 < T N := by linarith only [p.s.q.ht]
  have hs := slack_gt_one ht hD
  have hu : slack N D ≤ T N := (min_le_right _ _).trans
    (Real.rpow_le_self_of_one_le ht.le (by norm_num))
  have hp := p.s.q.tp
  refine one_div_le_one_div_of_le (by positivity : 0 < Real.sqrt (T N)*slack N D) ?_
  refine (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)).trans ?_
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt hp.le,←pow_succ']
  exact p.s.q.hcube

variable {w : Move p.s.data} {u : Signing p.s w p.r}

structure Cut (u : Signing p.s w p.r) : Prop where
  alive : u.Surviving
  coord : ∀ j i, u.restricted.v j i = if i ∈ v.K then p.s.d.v j i / u.ρ j else 0

theorem cut {A : Finset (Fin n)} (h : u.J = A \ v.K)
    (hfree : ∃ i ∈ A, i ∉ u.J)
    (hd : ∀ j i, i ∈ A → p.s.d.v j i ≠ 0)
    (hz : ∀ j i, i ∉ A → p.s.d.v j i = 0) : Cut v u := by
  obtain ⟨i,hi,hj⟩ := hfree
  have zero (j i) (hi : i ∉ u.J) (hk : i ∉ v.K) : p.s.d.v j i = 0 :=
    hz j i (fun ha => hi (h ▸ mem_sdiff.mpr ⟨ha,hk⟩))
  refine ⟨⟨u.survivor i hj (fun j => hd j i hi),fun j i hi hf =>
    zero j i hi (fun h => hf (v.sub h))⟩,?_⟩
  intro j i
  change onFace (p.s.d.v j) u.J i = _
  by_cases hk : i ∈ v.K
  · have hi : i ∉ u.J := by simp [h,hk]
    rw [onFace,ite_eq_right hi,ite_eq_left hk]
    rfl
  rw [ite_eq_right hk,onFace]
  split
  · rfl
  next hi => rw [zero j i hi hk,zero_div]

namespace Cut
variable {v} (c : Cut v u)

include c in
theorem column (hj : j ∈ u.ordinary) :
    ∃ b : ℝ, u.restricted.c j = b • p.o.restrict v.K j ∧
      |b| ≤ 2 ∧ (j ∈ p.o.recent → b = 1) := by
  obtain ⟨b,hb,hb',hn⟩ := u.target_multiple hj
  have hp : 0 < b := by linarith only [hb']
  refine ⟨b⁻¹,?_,?_,fun h => by rw [hn h,inv_one]⟩
  · funext i
    change u.restricted.v j i / (u.nextTarget j / u.ρ j) =
      b⁻¹ * (if i ∈ v.K then p.r.preparedRow j i else 0)
    rw [c.coord]
    by_cases hi : i ∈ v.K
    · rw [ite_eq_left hi,ite_eq_left hi,hb,div_div_div_cancel_right₀ (c.alive.1 j).ne',
        Proposal.preparedRow,ite_eq_left (v.sub hi)]
      change p.s.d.v j i / (p.r.target j * b) = b⁻¹ * (p.s.d.v j i / p.r.target j)
      ring
    rw [ite_eq_right hi,ite_eq_right hi,zero_div,mul_zero]
  · rw [abs_of_pos (inv_pos.mpr hp),inv_le_iff_one_le_mul₀ hp]
    linarith only [hb']

theorem subset_old (a : Advance p.r) : (u.groups a).oldRows ⊆ p.old := by
  intro j hj
  have ho : j ∈ u.ordinary := u.groups_ordinary a ▸ ((u.groups a).oldRows_subset hj)
  obtain ⟨l,hl,hj⟩ := mem_biUnion.mp hj
  have hi := (mem_filter.mp hl).1
  have hage := (mem_filter.mp hl).2
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(u.mem_ordinary.mp ho).1⟩,fun hh =>
    (mem_filter.mp hh).2 ?_⟩
  cases l with
  | inl l =>
    have hr := ((u.advanced_left a).mp hj).1
    rw [p.r.label_eq (p.r.left_label.mpr ⟨(u.groups_left a).mp hi,j,hr⟩) hr]
    exact hage
  | inr l =>
    have hr := ((u.advanced_right a).mp hj).1
    rw [p.r.label_eq (p.r.right_label.mpr ⟨(u.groups_right a).mp hi,j,hr⟩) hr]
    exact hage

include c
theorem off (hi : i ∉ v.K) (j : Fin k) : u.restricted.c j i = 0 := by
  rw [RowData.c,c.coord,ite_eq_right hi,zero_div]

theorem old_cap {S : Finset (Fin k)} (h : S ⊆ u.ordinary) (hs : S ⊆ p.old) :
    u.restricted.columns S (oldWidth N) := by
  intro i
  by_cases hi : i ∈ v.K
  · have hn : (∑ j ∈ S, (rawList p.o v.K p.old (oldWidth N) j i)^2) ≤ 1/4 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
        (v.old_square hi)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hn (by positivity :
      0 ≤ 4*(oldWidth N)^2)).trans_eq (by ring))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨b,hb,hb',_⟩ := c.column (h hj)
    rw [hb,v.old_eq (hs hj),Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_pow,mul_pow,←mul_assoc]
    have hq : b^2 ≤ 4 := by nlinarith only [sq_abs b,pow_le_pow_left₀ (abs_nonneg _) hb' 2]
    gcongr
  simp [c.off hi,sq_nonneg]

theorem recent_cap : u.restricted.columns (u.ordinary ∩ p.o.recent) (eta N D) := by
  intro i
  by_cases hi : i ∈ v.K
  · have hn : (∑ j ∈ u.ordinary ∩ p.o.recent, (v.d.recentList hD v.K j i)^2) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
        (v.recent_square hi)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hn (sq_nonneg (eta N D))).trans_eq (mul_one _))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨ho,hr⟩ := mem_inter.mp hj
    obtain ⟨b,hb,_,he⟩ := c.column ho
    rw [hb,he hr,one_smul,v.recent_eq hr,Pi.smul_apply,smul_eq_mul,mul_pow,
      Real.sq_sqrt (LiftEnergy.scale_pos p.o hD j).le]
    exact mul_le_mul_of_nonneg_right (LateSign.uSq_eta (o:=p.o) p.upper D j) (sq_nonneg _)
  simp [c.off hi,sq_nonneg]

theorem ordinary_cap : u.restricted.columns u.ordinary (2*eta N D) := by
  intro i
  have ho : u.ordinary \ p.o.recent ⊆ p.old :=
    fun j hj => mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,
      (u.mem_ordinary.mp (mem_sdiff.mp hj).1).1⟩,(mem_sdiff.mp hj).2⟩
  rw [←sum_inter_add_sum_sdiff u.ordinary p.o.recent]
  refine (add_le_add (c.recent_cap i) (c.old_cap sdiff_subset ho i)).trans ?_
  have hh := pow_le_pow_left₀ (oldWidth_pos p.o.lp).le (old_le_eta p hD) 2
  nlinarith only [hh,sq_nonneg (eta N D)]

end Cut
end Slicing.Paper.Correction.Dyadic.Preparation
end
end

@[expose] public section

/-! # §§7 and 9. The transition including the birth labels of all successful rows -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation.Cut
open Finset Signing
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {p : Preparation N n k ι}
  {D : ℝ} {hD : 1 < D} {v : p.WithMarks hD}
  {w : Move p.s.data} {u : Signing p.s w p.r} (c : Cut v u)
  {a : Advance p.r} {s' : MaxInput N n k (ι ⊕ ℝ)}

theorem birth (hq : s'.q = u.groups a) : KeepsBirth p.r s' := by
  unfold KeepsBirth
  rw [hq]
  intro i hi j hj
  cases i with
  | inl i =>
    have hr := ((u.advanced_left a).mp hj).1
    exact ⟨.inl i,p.r.left_label.mpr ⟨(u.groups_left a).mp hi,j,hr⟩,hr,rfl⟩
  | inr t =>
    have hr := ((u.advanced_right a).mp hj).1
    exact ⟨.inr t,p.r.right_label.mpr ⟨(u.groups_right a).mp hi,j,hr⟩,hr,rfl⟩

def across (p' : Preparation N n k (ι ⊕ ℝ)) (hp : a.p = 2*p.s.q.p)
    (hq : p'.s.q = u.groups a) (hr : p'.s.rows = u.restricted) :
    JointAcross v p' where
  w := w
  u := u
  ρ := u.ρ
  pos := c.alive.1
  next := by rw [hq]; rfl
  late := by rw [hq]; rfl
  price := by rw [hq,u.groups_price,hp]
  birth := birth hq
  rows := by rw [hq,u.groups_ordinary]
  coeff := by
    intro j i
    change p'.s.rows.v j i = _
    rw [hr]
    exact c.coord j i
  target := by
    intro j _
    change p'.s.rows.target j = _
    rw [hr]
    rfl

end Slicing.Paper.Correction.Dyadic.Preparation.Cut
end
end

@[expose] public section

/-! # §9. Suppress empty groups after restriction, retaining the price history -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {N n k : ℕ} {ι : Type*}

namespace Groups
variable (q : Groups N k ι) {y : RowData n k} {C d c : ℝ}

def live : Groups N k ι :=
  { q with
    I := q.I.filter (fun i => (q.G i).rows.Nonempty)
    born := fun i hi => q.born i (mem_filter.mp hi).1
    prices := fun i hi => q.prices i (mem_filter.mp hi).1
    budgets := fun i hi => q.budgets i (mem_filter.mp hi).1
    unique := fun i hi j hj => q.unique i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    plateau := fun i hi => q.plateau i (mem_filter.mp hi).1
    levels := fun i hi => q.levels i (mem_filter.mp hi).1 }

theorem live_label {i} : i ∈ q.live.I ↔ i ∈ q.I ∧ (q.G i).rows.Nonempty := mem_filter

theorem live_ordinary : q.live.ordinary = q.ordinary := by
  ext j
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨i,hi,hj⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i,(q.live_label.mp hi).1,hj⟩
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨i,q.live_label.mpr ⟨hi,j,hj⟩,hj⟩

theorem live_exc : q.live.exceptional = q.exceptional := by rw [exceptional,live_ordinary]; rfl

theorem live_old : q.live.oldRows = q.oldRows := by
  ext j
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨i,hi,hj⟩ := mem_biUnion.mp h
    obtain ⟨ht,ho⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨(q.live_label.mp ht).1,ho⟩,hj⟩
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp h
  obtain ⟨ht,ho⟩ := mem_filter.mp hi
  exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨q.live_label.mpr ⟨ht,j,hj⟩,ho⟩,hj⟩

variable {q}

theorem Rows.live (h : q.Rows y c C d) : q.live.Rows y c C d := by
  refine ⟨h.constants,fun i hi j hj => h.disjoint i (q.live_label.mp hi).1 j
    (q.live_label.mp hj).1,fun i hi => h.eq1 i (q.live_label.mp hi).1,?_⟩
  rw [q.live_ordinary]
  exact h.eq3

theorem Lifetime.live (h : q.Lifetime y) : q.live.Lifetime y :=
  fun i hi => h i (q.live_label.mp hi).1

def Exceptions.live (e : q.Exceptions y) : q.live.Exceptions y :=
  ⟨e.prot,e.deferred,e.unprotected,e.cover.trans q.live_exc.symm,e.disjoint,
   e.disjoint_du,e.protect,e.omitted⟩

theorem Exceptions.Matches.live {e : q.Exceptions y} {d₀ : LogData n k} (h : e.Matches d₀) :
    e.live.Matches d₀ :=
  ⟨h.v,h.ell,h.p,h.L_eq,h.T_eq,h.exceptional.trans q.live_exc.symm,h.deferred⟩

theorem Exceptions.Caps.live {e : q.Exceptions y} {b : RowWidths N} {j : RowStage}
    (h : e.Caps b j C) : e.live.Caps b j C := by
  refine ⟨h.protected_cap,h.unprotected_cap,?_,?_⟩
  · rw [q.live_ordinary]; exact h.ordinary_cap
  rw [q.live_old]; exact h.old_cap

end Groups

namespace Signing
variable {s : MaxInput N n k ι} {w : Move s.data} {r : Proposal s.q s.rows}
  (u : Signing s w r) (a : Advance r)

theorem live_high (h : r.phaseOne = false) : (u.groups a).live.HighRule := by
  rintro (i|t) hi hp hh
  · obtain ⟨hi,j,hj⟩ := (u.groups a).live_label.mp hi
    have hr := ((u.advanced_left a).mp hj).1
    rw [r.phase_two_high ((u.groups_left a).mp hi) h hp hh] at hr
    exact (notMem_empty _ hr).elim
  exact rfl

theorem live_price (hp : a.p = 2*s.q.p) :
    (u.groups a).live.p = 2*(u.groups a).live.pAt ((u.groups a).live.now-1) := by
  change (u.groups a).p = 2*a.prices s.q.now
  rw [u.groups_price,hp,Advance.prices,ite_eq_left le_rfl]; rfl

theorem live_recent (hp : a.p = 2*s.q.p) (hd : s.q.RecentDoubling) :
    (u.groups a).live.RecentDoubling := by
  intro i hi hn
  change i < s.q.now+1 at hi
  change s.q.now+1 ≤ i + oldAge N at hn
  change a.prices (i+1) = 2*a.prices i
  rw [Advance.prices,Advance.prices,ite_eq_left (show i ≤ s.q.now by omega)]
  split
  next h => exact hd _ h (by omega)
  next h =>
    rw [show i = s.q.now by omega]
    exact hp

end Signing

def MaxInput.live (s : MaxInput N n k ι) : MaxInput N n k ι :=
  {s with q := s.q.live, hE := s.hE.trans s.q.live_exc.symm}

end Slicing.Paper
end
end

@[expose] public section

/-! # §9. Recover the two distinct tolerances for retained rows -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix LateSign LiftEnergy Reserved Lift Outgoing
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n k : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ}
  {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
  {c : input.Choice} (g : Stored h v a old input)
  {P : Height.Params s.data} {d' : LogData n k}
  {hs : c.signing.Scales P d'} {t : d'.Test} {ht : t.Free c.signing.J}
  (x : Signing.Chosen hs t ht)

def rowWidth (o : OrderData N n k) (z : RowWidths N) (j : Fin k) :=
  if j ∈ o.recent then Real.sqrt (o.uSq z.D j) else 2*oldWidth N

include g in
theorem Stored.sizes (ha : o.Agrees K s) {j : Fin k} (ho : j ∈ s.q.ordinary)
    (hr : j ∉ o.recent → j ∈ old ∧ ∃ a : ℝ, s.rows.c j = a • o.restrict K j ∧ |a| ≤ 2) :
    ∃ i l x, s.rows.c j = (x:ℝ) • input.B i ∧ s.rows.c j = x • input.Z l j ∧
      |x| ≤ rowWidth o z j := by
  let p := (d.paddedChain z.hd K).fixed z.D (falling w r)
  rw [g.Z]
  by_cases hj : j ∈ o.recent
  · obtain ⟨i,h₀⟩ := d.all_recent z.hd K final old p j
    obtain ⟨a,ha'⟩ := g.B i
    have he := d.recent_eq z.hd K ha q.hm hj ho
    refine ⟨a,0,_,he.trans (congrArg _ (h₀.trans ha')),he,?_⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (ite_eq_left hj).symm.le
  obtain ⟨hj',x,hx,hx'⟩ := hr hj
  obtain ⟨i,h₀⟩ := d.all_old z.hd K final old p j
  obtain ⟨a,ha'⟩ := g.B i
  have hw := oldWidth_pos o.lp
  have he : s.rows.c j = (x*oldWidth N) • rawList o K old (oldWidth N) j := by
    rw [rawList,ite_eq_left hj',← smul_smul,smul_inv_smul₀ hw.ne',hx]
  refine ⟨a,1,_,he.trans (congrArg _ (h₀.trans ha')),he,?_⟩
  rw [abs_mul,abs_of_pos hw]
  exact (mul_le_mul_of_nonneg_right hx' hw.le).trans_eq (ite_eq_right hj).symm

include g in
theorem Stored.sign_width (c : input.Choice) (ha : FaceRows o K old w r)
    {j : Fin k} (hn : j ∈ s.nonfalls w) (hj : j ∈ c.signing.ordinary) :
    |c.signing.delta j / w.g j| ≤ (2/s.c₁) * (rowWidth o z j*(4*signingConstant+a.K) + tolerance N) := by
  have ho := (mem_filter.mp hn).1
  obtain ⟨hx,he,_⟩ := c.signing.mem_ordinary.mp hj
  obtain ⟨i,l,x,hx',hy,hb⟩ := g.sizes ha.agree ho (ha.older j (mem_sdiff.mpr ⟨ho,hx⟩))
  have hsg := signingConstant_pos
  have hp := q.hr.constants.1
  have ht : 0 < s.target j := (q.hr.ordinary_target ho).1
  have hz := c.normalized_le (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,he⟩) l
  rw [g.threshold] at hz
  have hg : s.rows.c j = (6*tolerance N) • input.U j := by
    rw [g.U j ho]; exact gaussian_row s j
  have hu : |s.rows.c j ⬝ᵥ c.G| ≤ tolerance N := by
    have htol := tolerance_pos o.lp
    rw [hg,smul_dotProduct,smul_eq_mul,abs_mul,
      abs_of_pos (show 0 < 6*tolerance N by positivity)]
    exact (mul_le_mul_of_nonneg_left (c.gaussian j) (by positivity)).trans_eq (by ring)
  have hf : |s.rows.c j ⬝ᵥ c.ξ + s.rows.c j ⬝ᵥ c.ζ| ≤
      rowWidth o z j*(4*signingConstant+a.K) := by
    refine (abs_add_le _ _).trans ?_
    conv_lhs => lhs; rw [hx']
    conv_lhs => rhs; rw [hy]
    rw [smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,←mul_add]
    exact mul_le_mul hb (add_le_add (c.auxiliary i) hz) (by positivity) ((abs_nonneg _).trans hb)
  have heq : c.signing.delta j / w.g j =
      (s.inUnits w j)⁻¹ * (s.rows.c j ⬝ᵥ c.ξ + s.rows.c j ⬝ᵥ c.ζ + s.rows.c j ⬝ᵥ c.G) := by
    have hd : c.signing.delta j = s.d.v j ⬝ᵥ c.ξ + s.d.v j ⬝ᵥ c.ζ + s.d.v j ⬝ᵥ c.G := c.delta j
    have units (x : Fin n → ℝ) : s.d.v j ⬝ᵥ x / s.target j = s.rows.c j ⬝ᵥ x := by
      simp only [RowData.c,MaxInput.rows,dotProduct,div_mul_eq_mul_div,← sum_div]
    rw [hd,←units,←units,←units,←add_div,←add_div,←div_eq_inv_mul,MaxInput.inUnits,
      div_div_div_cancel_right₀ ht.ne']
  rw [heq,abs_mul]
  exact mul_le_mul (unit_inv q.hr hn) ((abs_add_le _ _).trans (add_le_add hf hu))
    (abs_nonneg _) (by positivity)

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §9. Retained rows are nonfalls and each recent retained row has f ≤ 1 -/
noncomputable section
namespace Slicing.Paper
open Finset RealMove Slicing.Manuscript.Assign
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} {o : OrderData N n k} {j : Fin k}

theorem Signing.keep_nonfall (u : Signing s w r) (hk : j ∈ r.keep) :
    j ∈ s.nonfalls w := by
  rw [← r.keep_cover] at hk
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hk
  obtain ⟨hm,_,h₁,_⟩ := (r.retained_iff hi).mp hj
  have ho : j ∈ s.q.ordinary := mem_biUnion.mpr ⟨i,hi,hm⟩
  have h₂ : r.gamma i ≤ 1/16 :=
    Gap.gamma_le (div_pos (s.q.weight_pos _ hi) s.q.pp) (s.q.base_pos _)
  have hh : (1-r.gamma i)*|s.d.ell j| ≤ |w.g j| := by
    rw [← u.score_eq]
    exact le_of_not_gt h₁
  refine mem_filter.mpr ⟨ho,fun h => ?_⟩
  have hl : |w.g j| < |s.d.ell j|/2 := h.2
  linarith only [hl,hh,mul_le_mul_of_nonneg_right h₂ (abs_nonneg (s.d.ell j)),abs_nonneg (s.d.ell j)]

theorem Proposal.retained_ratio (hph : r.phaseOne = false) (hl : s.q.lateStart ≤ s.q.now)
    (hk : j ∈ r.keep) (hn : ¬r.keptOld j) : s.q.rowRatio j ≤ 1 := by
  rw [← r.keep_cover] at hk
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hk
  obtain ⟨hm,_,_,hf⟩ := (r.retained_iff hi).mp hj
  have h₁ : s.q.phaseOne i = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hn ((r.old_iff hi hm).mpr ⟨hl,(s.q.first_old i hi h hl).1⟩)
  have h₂ : s.q.h i ≤ 1 := le_of_not_gt (fun hh => hf ⟨hph,h₁,hh⟩)
  rw [s.q.rowRatio_eq r.rows hi hm]
  exact (div_le_one s.q.pp).mpr ((s.q.phase_two_cap i hi h₁).trans
    (mul_le_of_le_one_right s.q.pp.le h₂))

namespace Correction.Dyadic.Tests
open OrderData
variable {C D : ℝ}

theorem retained_width (hc : o.Prepared C) (ha : o.a ≤ 1/T N)
    (hC : C ≤ T N) (hT : T N^3 ≤ L N)
    (hj : j ∈ o.recent) (hf : o.f j ≤ 1) :
    Real.sqrt (o.uSq D j) ≤ Real.sqrt (eta N D^2*(1/T N)) := by
  have ht := o.tp
  have hl := o.lp
  have hb : 1/L N ≤ 1/T N := one_div_le_one_div_of_le ht (T_le_L o)
  have hw : ω N (o.d j) ≤ 1/T N := by
    refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_pow,one_pow,div_le_div_iff₀ hl (sq_pos_of_pos ht),one_mul]
    have hd := (hc.row j hj).trans ((mul_le_of_le_one_right hc.pos.le hf).trans hC)
    exact (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans
      (by rw [←pow_succ']; exact hT)
  apply Real.sqrt_le_sqrt
  rw [uSq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  split
  next hh =>
    refine max_le hb ((min_le_left _ _).trans ?_)
    rw [q,ite_eq_left (mem_filter.mp (mem_filter.mp hh).1).2,ite_eq_right (disjoint_left.mp o.heavy_middle_disjoint hh)]
    exact max_le ((mul_le_of_le_one_right o.ap.le hf).trans ha) (max_le hw (by positivity))
  split
  · exact ha
  split
  · exact max_le hb hw
  exact hb

end Correction.Dyadic.Tests
end Slicing.Paper
end
end

@[expose] public section

/-! # §9. Separate the old and recent retentions before evaluating the signing -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix LateSign LiftEnergy Reserved Lift Outgoing
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n k : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ}
  {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
  {c : input.Choice} (g : Stored h v a old input)
  {P : Height.Params s.data} {d' : LogData n k}
  {hs : c.signing.Scales P d'} {t : d'.Test} {ht : t.Free c.signing.J}
  (x : Signing.Chosen hs t ht)


/-- Only scalar comparisons, independent of the signs and the tests. -/
structure Margin (s : MaxInput N n k ι) (z : RowWidths N) (k₀ : ℝ) : Prop where
  old : 2/s.c₁*(2*oldWidth N*(4*signingConstant+k₀)+tolerance N) ≤
    (growth N s.q.Cd-1)/4
  recent : 2/s.c₁*(Real.sqrt (eta N z.D^2*(1/T N))*(4*signingConstant+k₀) +
    tolerance N) ≤ 1/(oldAge N:ℝ)

include g in
theorem Stored.retention (c : input.Choice) (ha : FaceRows o K old w r)
    (hph : r.phaseOne = false) (hl : s.q.lateStart ≤ s.q.now)
    (ages : ∀ j ∈ s.q.ordinary, j ∈ o.recent ↔ j ∉ s.q.oldRows)
    (hf : ∀ j ∈ s.q.ordinary, s.q.rowRatio j = o.f j)
    {M : ℝ} (hp : o.Prepared M) (hm : M ≤ T N) (hc : Margin s z a.K) :
    c.signing.OldError ∧ c.signing.RecentError := by
  have h₀ (j : Fin k) (hj : j ∈ c.signing.ordinary) (hk : j ∈ r.keep) :=
    g.sign_width c ha (c.signing.keep_nonfall hk) hj
  constructor
  · intro j hj hk ho
    have hd := h₀ j hj hk
    have hm : j ∈ s.q.oldRows := by
      obtain ⟨_,i,hi,hi',ha⟩ := ho
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,ha⟩,hi'⟩
    have hn : j ∉ o.recent :=
      fun h => (ages j (s.q.oldRows_subset hm)).mp h hm
    rw [rowWidth,ite_eq_right hn] at hd
    exact hd.trans hc.old
  intro j hj hk hn
  have hd := h₀ j hj hk
  have ho := (mem_filter.mp (c.signing.keep_nonfall hk)).1
  have hh : j ∈ o.recent := by
    apply (ages _ ho).mpr
    intro h
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp h
    exact hn ⟨hl,i,(mem_filter.mp hi).1,hj,(mem_filter.mp hi).2⟩
  have hF : o.f j ≤ 1 := (hf j ho).symm.trans_le (Proposal.retained_ratio hph hl hk hn)
  have h₁ := retained_width (D:=z.D) hp q.ha hm s.q.hcube hh hF
  rw [rowWidth,ite_eq_left hh] at hd
  have hc₁ := q.hr.constants.1
  have hs := signingConstant_pos
  have hk' := a.hK
  exact hd.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 4*signingConstant+a.K))
      le_rfl) (by positivity : 0 ≤ 2/s.c₁)).trans hc.recent)

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §15. Linear and quadratic errors in the update of an old target -/
noncomputable section
namespace Slicing.Paper.OldBound
open Finset Matrix Outgoing
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {j : Fin k} {I : Finset (Fin n)} {C μ : ℝ}

def mass (s : MaxInput N n k ι) :=
  ∑ j ∈ s.q.oldRows, ∑ i, (s.rows.c j i)^2

def retained (r : Proposal s.q s.rows) (I : Finset (Fin n)) :=
  ∑ j ∈ oldKept r, oldAfter s I j

theorem after_nn : 0 ≤ oldAfter s I j := sum_nonneg fun _ _ => sq_nonneg _

theorem sub : oldKept r ⊆ s.q.oldRows := by
  intro j hj
  obtain ⟨_,_,l,hl,hm,ho⟩ := mem_filter.mp hj
  exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨hl,ho⟩,hm⟩

theorem after_bound (hr : s.q.Rows s.rows s.c₁ C μ) (hj : j ∈ oldKept r) :
    oldAfter s I j ≤ C*s.q.p/L N^20 := by
  have hl := (mem_filter.mp hj).2.1
  let x := s.rows.c j
  let d := ∑ i, (x i)^2
  have hd : d = x ⬝ᵥ x := by simp only [d,dotProduct,sq]
  have hf : d^2 ≤ C*s.q.p/L N^20 * d := by
    conv_lhs => rw [hd]
    exact (single_le_sum (s:=s.q.oldRows) (f:=fun l => (s.rows.c l ⬝ᵥ x)^2)
      (fun _ _ => sq_nonneg _) (sub hj)).trans (hr.old_frame hl x)
  have hu : oldAfter s I j ≤ d := sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sq_nonneg _)
  refine hu.trans ?_
  by_cases h : 0 < d
  · rw [sq] at hf
    exact le_of_mul_le_mul_right hf h
  have := hr.constants.2
  have := s.q.pp
  exact (le_of_not_gt h).trans (by positivity)

theorem young {x d P l : ℝ} (hd : 0 ≤ d) (hp : d ≤ P) (hl : 0 < l) :
    2*d*|x| ≤ d/l + P*l*x^2 := by
  field_simp
  linarith only [mul_nonneg hd (sq_nonneg (1-l*|x|)),mul_le_mul_of_nonneg_right hp
    (sq_nonneg (l*|x|)),congrArg (fun a => d*l^2*a) (sq_abs x),
    congrArg (fun a => P*l^2*a) (sq_abs x)]

theorem width_sq (hl : 0 < L N) : (oldWidth N)^2 = 1/L N := by
  rw [oldWidth,div_pow,one_pow,Real.sq_sqrt hl.le]

theorem old_column (u : Signing s w r) (hr : s.q.Rows s.rows s.c₁ C μ)
    (hc : s.rows.columns s.q.oldRows (oldWidth N)) (I : Finset (Fin n)) (i : Fin n) :
    |oldScalar w r I i| ≤ 2/s.c₁ * (retained r I/L N + C*s.q.p/L N^20) := by
  let P := C*s.q.p/L N^20
  have hl := zero_lt_one.trans_le s.q.hl
  have hp : 0 ≤ P := by have := hr.constants.2; have := s.q.pp; unfold P; positivity
  have hc₁ := hr.constants.1
  have h (j) (hj : j ∈ oldKept r) :
      |oldAfter s I j * ((s.inUnits w j)⁻¹ * s.rows.c j i)| ≤
      2/s.c₁ * (oldAfter s I j/L N + P*L N*(s.rows.c j i)^2) := by
    rw [abs_mul,abs_mul,abs_of_nonneg after_nn,mul_left_comm]
    have hy := young (x:=s.rows.c j i) (after_nn (I:=I)) (after_bound hr hj) hl
    have hb := mul_nonneg (after_nn (s:=s) (I:=I) (j:=j)) (abs_nonneg (s.rows.c j i))
    exact mul_le_mul (unit_inv hr (u.keep_nonfall (mem_filter.mp hj).1))
      (by unfold P; linarith only [hy,hb]) (mul_nonneg after_nn (abs_nonneg _)) (by positivity)
  have hi : ∑ j ∈ oldKept r, (s.rows.c j i)^2 ≤ 1/L N :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
      ((hc i).trans_eq (width_sq hl))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [← mul_sum,sum_add_distrib,← sum_div,← mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ P*L N)).trans_eq
      (by field_simp : P*L N*(1/L N) = P))) (by positivity)

theorem scalar_dot (w : Move s.data) (r : Proposal s.q s.rows) (I : Finset (Fin n)) (x : Fin n → ℝ) :
    oldScalar w r I ⬝ᵥ x = ∑ j ∈ oldKept r, oldAfter s I j *
      ((s.inUnits w j)⁻¹ * (s.rows.c j ⬝ᵥ x)) := by
  simp only [dotProduct,oldScalar,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem inverse_square (x : ℝ) (h : |x| ≤ 1/4) : 1/(1+x)^2 ≤ 1-2*x + 8*x^2 := by
  have hl := (abs_le.mp h).1
  have hp : 0 < 1+x := by linarith only [hl]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 5+14*x+8*x^2 by
    linarith only [hl,sq_nonneg x])]

end Slicing.Paper.OldBound
end
end
