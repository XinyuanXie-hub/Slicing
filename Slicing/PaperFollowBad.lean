module

public import Slicing.PaperRunFirst

@[expose] public section

/-! # §11 (71). Summing the two ranges into a common coefficient -/
noncomputable section
namespace Slicing.Paper
open Correction.Dyadic

set_option maxHeartbeats 1200000 in
theorem pi_absorb {L a E B G H Y W Z R Q U V C c₁ c : ℝ}
    (hl : 1 ≤ L) (ha : 1/L ≤ a) (hB : 0 ≤ B) (hE : B ≤ E)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (hc : 0 < c) (hAge : 0 ≤ ageConst)
    (hw : W ≤ 32*a*E + 16*(1/c)*Y)
    (hz : Z ≤ 64*(C/c₁^2)*a*E)
    (hr : R ≤ L*E) (hq : Q ≤ L^12*E)
    (hu : U ≤ 32*a*E + 16*(1/c)*Y)
    (hv : V ≤ 32*ageConst*(C/c₁^2)*a*E) :
    16*(Real.exp 3 * (10^11*(W + Z + R/L^16 + Q*1/L^80) + 100000000*G +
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
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Real.exp_pos 3).le,
    hsn,mul_nonneg (Real.exp_pos 3).le hsn]

end Slicing.Paper
end
end

@[expose] public section

/-! # §11 (71). The lower exit for the active score penalty -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix MeasureTheory Slicing.Frame Clip Motion Motion.Bump Motion.Run
open scoped Classical
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} {U : Rows n t} {i : Fin k}
    {p : Params s.data} {K C R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : Driver P} {I : Finset (Fin k)}

namespace Blocks
variable (b : x.Blocks S U) (q : Run s.d U x.origin w.F₀ x.height 0)
    {ξ : q.α → Fin t → ℝ} {J : q.α → q.α}


set_option maxHeartbeats 2000000 in
theorem eq71 (h : x.Optimal S) (c : x.LateClip p K q.j)
    (hg : Generated d q) (hj : (q.j:ℝ) ≤ 3*T N)
    (ht : Tracks s.d U x.origin w.F₀ x.height q.μ q.a 0 q.j ξ J)
    (e : s.ExitReady p C K) (r : s.PiReady p C) :
    (∫ ω in {ω | q.a.y ω = 0}, s.Pi (s.x + b.output q ξ ω) ∂q.μ) ≤
      1/10000*(s.d.a*(w.E+s.B' (x.D+x.Y) S) + x.derivative S + q.gain +
        (∫ ω, q.a.N ω ∂q.μ)) := by
  have hE : 0 ≤ w.E := mul_nonneg s.d.p_pos.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hB := s.q.bn.trans h.B'_ge
  have hd := h.derivative_nn
  have ha : 0 < s.d.a := x.ha
  have hG : 0 ≤ q.gain := integral_nonneg fun ω =>
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (q.counts ω)).trans (q.five ω)
  have hN : 0 ≤ ∫ ω, q.a.N ω ∂q.μ := integral_nonneg q.counts
  by_cases hf : s.finalRange = true
  · let A := piRows (L N) (T N) s.q.ordinary s.q.rowRatio true
    let I := A.filter (fun i => s.q.rowRatio i < T N^50/L N)
    let H := A.filter (fun i => ¬s.q.rowRatio i < T N^50/L N)
    have hi : I ⊆ A := filter_subset _ _
    have hh : H ⊆ A := filter_subset _ _
    have hlo (i) (h : i ∈ I) : s.q.rowRatio i < T N^50/L N := (mem_filter.mp h).2
    have hhi (i) (h : i ∈ H) : T N^50/L N ≤ s.q.rowRatio i := le_of_not_gt (mem_filter.mp h).2
    have h₁ := b.pi_lower_integral q h c hg hj ht hf hi r.floor hlo
    have h₂ := b.pi_upper_integral q h c hg ht hf hh r.floor hhi
    rw [s.hL,show 4*(s.d.a/T N)*(∑ i ∈ I, x.piTarget S i) =
      4*((s.d.a/T N)*(∑ i ∈ I, x.piTarget S i)) from mul_assoc _ _ _] at h₁
    rw [s.hL] at h₂
    obtain ⟨o,J₀,pf⟩ := r.frame
    obtain ⟨hr,hq⟩ := pi_remainders h e c.card hf hi
    have ha' := c.a
    rw [s.hL] at ha'
    have h₃ := pi_absorb s.q.hl ha' hB (le_add_of_nonneg_left hE)
      hG hN hd pf.prep.pos.le x.hc pi_age_nn
      (pi_targets h e.base.rows hf hi) (pi_frame_low h pf c.a hi hlo)
      hr hq (pi_targets h e.base.rows hf hh) (pi_frame_upper h pf hh hhi)
    have hm := r.small
    rw [← c.c] at hm
    rw [b.pi_split q ht hf]
    refine (mul_le_mul_of_nonneg_left ((add_le_add h₁ h₂).trans h₃) r.cp).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  have hz (ω) : s.Pi (s.x + b.output q ξ ω) = 0 := by
    rw [s.Pi_move,piPenalty,piRows,ite_eq_right hf,sum_empty]
  simp only [hz,integral_zero]
  positivity

end Blocks
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §11. Verifying the common hypotheses of the exit argument at the late stage -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

open Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
variable {p : Preparation N n k κ} {z : RowWidths N} {V : p.WithMarks z.hd}
  {P : Height.Params s.data} {i : ℕ} {Λ₀ A H ε : ℝ}
  {face : Finset (Fin n)}

namespace StageState
variable (b : StageState s V P e face i Λ₀ C C' 1 A H ε)

include b

theorem size_log : 10^8 ≤ s.d.L := by
  rw [s.hL]
  exact (show (10:ℝ)^8 ≤ 40000^3 by norm_num).trans
    ((pow_le_pow_left₀ (by norm_num) b.par.hT 3).trans s.q.hcube)

theorem size_T : s.d.T^20 ≤ s.d.L := by
  rw [s.hT,s.hL]
  exact (pow_le_pow_right₀ s.q.tg (by decide : (20:ℕ) ≤ 120)).trans b.law.constants.scale

theorem exit_width : C ≤ T N := (width C C').trans b.par.hC

theorem exit_frame : 1+4*C ≤ s.d.L := by
  rw [s.hL]
  have hT := s.q.ht
  refine le_trans ?_ ((pow_le_pow_right₀ s.q.tg (by decide : (2:ℕ) ≤ 3)).trans s.q.hcube)
  nlinarith only [s.q.ht,b.exit_width]

theorem exit_size : C ≤ s.d.L*s.c₁ := by
  rw [s.hL]
  have ht := s.q.tp
  have hc := b.law.rows.constants.1
  have hw : 1 ≤ T N*s.c₁ := (by norm_num : (1:ℝ) ≤ 4).trans
    ((div_le_iff₀ hc).mp b.law.width)
  calc
    _ ≤ T N := b.exit_width
    _ ≤ T N*(T N*s.c₁) := le_mul_of_one_le_right ht.le hw
    _ = T N^2*s.c₁ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ s.q.tg
      (by decide : (2:ℕ) ≤ 3)).trans s.q.hcube) hc.le

theorem exit_column : s.AuxColumn := by
  have he := eta_pos (show 1 < T N by linarith only [s.q.ht]) z.hd
  have hT := s.q.tp
  have hT' := Real.sqrt_pos.mpr hT
  have hm : b.par.W*eta N z.D ≤ 1 :=
    (mul_le_mul b.par.w_le (Tests.widths s.q.ht s.q.hl z).1 he.le hT'.le).trans_eq
      (by field_simp)
  apply MaxInput.auxColumn b.law.rows
    (pow_le_one₀ (mul_nonneg b.par.w_nn he.le) hm) b.cap.ordinary_cap
  have hc := b.law.rows.constants.1
  have hw := (div_le_iff₀ hc).mp b.law.width
  have h₂ := pow_le_pow_left₀ (by norm_num) hw 2
  rw [mul_pow] at h₂
  rw [s.hL]
  exact ((show (2:ℝ) ≤ 4^2 by norm_num).trans h₂).trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ s.q.tg (by decide : (2:ℕ) ≤ 3)).trans s.q.hcube) (sq_nonneg _))

theorem eps_bound : s.d.p*s.d.ε^2*s.d.L^8 ≤ 1 := by
  have hl : L N ≤ (N:ℝ) := Real.log_le_self (by positivity)
  have hn := s.q.hl.trans hl
  have hN := zero_lt_one.trans_le hn
  have hp : s.d.p ≤ (N:ℝ)^2 := by
    rw [s.hp]
    exact (le_mul_of_one_le_right s.q.pp.le b.law.budget).trans b.law.less
  rw [b.baseline.ε,s.hL,← pow_mul,inv_pow,mul_right_comm,← div_eq_mul_inv,
    div_le_iff₀ (by positivity),one_mul]
  refine (mul_le_mul hp (pow_le_pow_left₀ (zero_le_one.trans s.q.hl) hl 8)
    (by positivity) (sq_nonneg _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hn (by norm_num)

theorem gamma_lower : s.d.L^200 ≤ s.d.Γ := by
  rw [s.hL,b.schedule.gamma]
  have hl := zero_lt_one.trans_le s.q.hl
  have h := lambdaTwo_lower hl s.q.ht b.start b.horizon
  refine le_trans ?_ (gammaTwo_base s.q.hl s.q.ht b.schedule.threshold _ _)
  rw [le_div_iff₀ (by positivity),← pow_add]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)
  rw [← pow_mul]
  exact pow_le_pow_right₀ s.q.hl (by norm_num)

theorem scale {K : ℝ} (hK : 100 ≤ K) (hsmall : 10^8*(Real.log K+1)*Real.sqrt P.cR ≤ 1) :
    P.Scale K s.d.L := by
  have h : s.d.r = P.drad*s.d.Λ/(9*s.d.p) := P.hr
  rw [b.drad,one_mul,b.schedule.radius,b.schedule.price,radiusTwo] at h
  have hp : 0 < priceTwo Λ₀ i := b.schedule.price ▸ s.d.p_pos
  have he := (div_left_inj' (by positivity : (9:ℝ)*priceTwo Λ₀ i ≠ 0)).mp h
  refine ⟨hK,hsmall,Or.inr ⟨rfl,?_,?_⟩⟩
  · change s.d.T = Real.log s.d.L
    rw [s.hT,s.hL]
    rfl
  change s.d.Γ = P.cR*s.d.Λ^2/s.d.T^2
  rw [b.schedule.gamma,← he,s.hT]
  rfl

theorem exitReady {K : ℝ} (hb : s.q.UnitBirths) (hK : 100 ≤ K)
    (hsmall : 10^8*(Real.log K+1)*Real.sqrt P.cR ≤ 1) : s.ExitReady P C K :=
  ⟨b.baseline,b.budget,zero_lt_one.trans_le b.law.budget,b.epsCoeff,b.exit_frame,
    b.scale hK hsmall,b.drad,b.gamma_lower,b.law.lambda,b.unit,b.size_log,b.size_T,
    b.eps_bound,hb,b.law.late,b.exit_column,b.exit_size⟩

end StageState

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §11. The common frame and score floor for the second penalty -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

open Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
variable {p : Preparation N n k κ} {z : RowWidths N} {V : p.WithMarks z.hd}
  {P : Height.Params s.data} {i : ℕ} {Λ₀ A H ε : ℝ}
  {face : Finset (Fin n)}

namespace StageState.Bundle
variable {b : StageState s V P e face i Λ₀ C C' 1 A H ε}
  (y : b.Bundle w) {A₁ R K₀ C₀ : ℝ}

include b in
theorem penalty_frame : PenaltyFrame s p.o V.K C :=
  ⟨b.law.prev ▸ p.prepared,b.law.agree,b.law.price.trans s.hp.symm,b.law.ratio,
    b.law.cover,s.late_iff.mp b.law.late,⟨1,b.law.rows⟩,p.s.q.hm',P.ha⟩

include y
theorem exit_floor (j : Fin k) (hj : j ∈ s.q.ordinary) :
    s.d.ε ≤ s.c₁*s.target j/(L N)^40 := by
  have h₁ := EarlyInput.dim s.q
  have hN := zero_lt_one.trans_le h₁
  have hL := zero_lt_one.trans_le s.q.hl
  have hT : T N ≤ L N := (le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube
  have hh : L N^41 ≤ (N:ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) hN,Real.log_pow,Nat.cast_ofNat]
    change 41*T N ≤ L N
    exact (mul_le_mul_of_nonneg_right ((show 41 ≤ T N by linarith only [s.q.ht]).trans
      (le_self_pow₀ s.q.tg (by decide : (2:ℕ) ≠ 0))) s.q.tp.le).trans
      (by rw [← pow_succ]; exact s.q.hcube)
  have h₂ : L N^41 ≤ (N:ℝ)^6 := hh.trans (le_self_pow₀ h₁ (by decide))
  have h₃ : 1 ≤ s.c₁*L N := by
    have h := (div_le_iff₀' b.law.rows.constants.1).mp (b.law.width.trans hT)
    linarith only [h]
  have h₄ : s.d.ε*L N^40 ≤ s.c₁*(1/(N:ℝ)^4) := by
    rw [y.st.eps]
    field_simp
    apply le_of_mul_le_mul_left _ hL
    linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (N:ℝ)^6)]
  exact (le_div_iff₀ (by positivity)).mpr (h₄.trans (mul_le_mul_of_nonneg_left
    (FallMoments.target_lower (r:=y.r) b.law.late (y.st.hr.trans hT) y.st.price hj)
      b.law.rows.constants.1.le))

theorem piReady (h : s.cp * piExitConst C s.c₁ P.c ≤ 1/10000) :
    s.PiReady P C :=
  ⟨⟨p.o,V.K,penalty_frame (b:=b)⟩,y.exit_floor,b.baseline.hcp,h⟩

end StageState.Bundle

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §11. Applying a uniform pair of exit estimates to the actual outgoing test -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

open Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
variable {p : Preparation N n k κ} {z : RowWidths N} {V : p.WithMarks z.hd}
  {P : Height.Params s.data} {i : ℕ} {Λ₀ A H ε : ℝ}
  {face : Finset (Fin n)}

namespace StageState.Bundle
variable {b : StageState s V P e face i Λ₀ C C' 1 A H ε}
  (y : b.Bundle w) {A₁ R K₀ C₀ : ℝ}

open Motion.Driver (phiCoeff)
variable {K C₂ : ℝ}

theorem from_exit_data
    (hb : s.q.UnitBirths) (hK : 100 ≤ K)
    (hsmall : 10^8*(Real.log K+1)*Real.sqrt P.cR ≤ 1)
    (hpi : s.cp*piExitConst C s.c₁ P.c ≤ 1/10000)
    (hphi : phiCoeff C 3 ≤ C₂) (htau : phiCoeff C 3*s.τ*s.d.T ≤ 1/10000)
    (hd : ∀ {q : Sys V.d z V.K y.g.marks.J w y.r (signingWidth C C') 1}
      {u : Reserved.Data (LateSign.system q) y.r} {c : u.Choice}
      {d : LogData n k} {hs : c.signing.Scales P d} {t : d.Test} {hf : t.Free c.signing.J}
      (x : Signing.Chosen hs t hf),
      s.ExitReady P C K → s.PiReady P C → Nonempty (Fin n) →
      phiCoeff C 3 ≤ C₂ → phiCoeff C 3*s.τ*s.d.T ≤ 1/10000 →
      ∃ EN EG low gap, ExitData x C₂ EN EG low gap) : y.exits C₂ := by
  intro q u c _ _ _ _ _ i₀ h₀ h hs' t ht x _
  exact hd x (b.exitReady hb hK hsmall) (y.piReady hpi) ⟨i₀⟩ hphi htau

end StageState.Bundle

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §11. Both lower penalties on the same process as (27), for every outgoing test -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Real Slicing.RealMove Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {o : OrderData N n k} {r : Proposal s.q s.rows} {e : s.q.Exceptions s.rows}
    {D C C₃₂ C' μ : ℝ}

open Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
variable {p : Preparation N n k κ} {z : RowWidths N} {V : p.WithMarks z.hd}
  {P : Height.Params s.data} {i : ℕ} {Λ₀ A H ε : ℝ}
  {face : Finset (Fin n)}

namespace StageState.Bundle
variable {b : StageState s V P e face i Λ₀ C C' 1 A H ε}
  (y : b.Bundle w) {A₁ R K₀ C₀ : ℝ}

open Motion.Driver (phiCoeff)
variable {K C₂ : ℝ}

theorem all_exits
    (hb : s.q.UnitBirths) (hK : 100 ≤ K)
    (hsmall : 10^8*(Real.log K+1)*Real.sqrt P.cR ≤ 1)
    (hpi : s.cp*piExitConst C s.c₁ P.c ≤ 1/10000)
    (hphi : phiCoeff C 3 ≤ C₂) (htau : phiCoeff C 3*s.τ*s.d.T ≤ 1/10000) :
    y.exits C₂ := by
  apply y.from_exit_data hb hK hsmall hpi hphi htau
  intro q u c d hs t hf x er pr nz h₂ hτ
  refine exit_of_pi x er nz h₂ hτ ?_
  intro Ω m M prob a U v
  exact v.b.eq71 v.q x.optimal v.c v.generated v.steps v.tracks er pr

end StageState.Bundle
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§9–11. The two exit inequalities throughout the induction -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
namespace LateNode
open Finset
open Motion.Driver (phiCoeff)
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ K : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}

structure ExitBounds (a : LateNode f z Λ₀ C C' A H ε c₁) (K C₂ : ℝ) : Prop where
  large : 100 ≤ K
  radius : 10^8*(Real.log K+1)*Real.sqrt a.P.cR ≤ 1
  pi : a.s.cp*piExitConst C a.s.c₁ a.P.c ≤ 1/10000
  phi : phiCoeff C 3 ≤ C₂
  tau : phiCoeff C 3*a.s.τ*a.s.d.T ≤ 1/10000

theorem Prefix.exitBounds (t : Prefix a C₀ b) (h : a.ExitBounds K C₂) :
    b.ExitBounds K C₂ := by
  induction t with
  | start => exact h
  | @step b t w y q hp hb ih =>
    exact ⟨ih.large,ih.radius,ih.pi,ih.phi,ih.tau⟩

theorem ExitBounds.exits (h : a.ExitBounds K C₂) : a.Exits C₀ C₂ := by
  intro b t w y
  have r := t.exitBounds h
  exact y.all_exits b.birth r.large r.radius r.pi r.phi r.tau

theorem finish_of_bounds (rates : a.Rates A₁ R K₀ C₀ C₁ C₂)
    (global : a.Bounds C₀ B) (he : a.ExitBounds K C₂)
    (hw : |z.ordinaryWidth .lateTwo 2| ≤ c₁/100)
    (hB : B*f.k/Paper.price f.n f.D < f.n) : f.TargetFace B c₁ :=
  finish rates global he.exits hw hB

end LateNode

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §14. Equation (78) on any subfamily of late outputs -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ K F : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

namespace Prefix
variable (t : Prefix a C₀ b)
  (u : ∀ i, (t.throughStep y q i).q.nextInput.d.Test)

theorem eq78 (hc : 1 ≤ C₀) (h : MarkRates f.n z.D A H ε K)
    (v : t.Valid) (hw : b.Witness y q)
    (hf : 0 ≤ F) (he : t.Endpoints y q F)
    (S : Finset (Fin (t.length+1))) (hS : ∀ i ∈ S, (t.throughStep y q i).node.s.active) :
    (∑ i ∈ S, (t.throughStep y q i).node.s.q.p * (t.throughStep y q i).q.f.V (u i)) ≤
      F*((∑ i ∈ S, (t.throughStep y q i).node.s.q.p * (u i).gap) +
        windowFactor K C₀ * T f.n * t.through y q) := by
  refine (sum_le_sum (s:=S) fun i hi => he i (hS i hi) (u i)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hf
  simp_rw [add_assoc]
  rw [sum_add_distrib]
  refine add_le_add le_rfl ?_
  change (∑ i ∈ S, (window (t.throughStep y q) i + (t.throughStep y q i).effort)) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
    add_nonneg (window_nn _ i) (t.throughStep y q i).effort_nn)).trans ?_
  rw [sum_add_distrib,t.effort_sum]
  exact (add_le_add (window_bound _ b.s.q.tp) le_rfl).trans (t.overlap_bound y q hc h v hw)

theorem zero_gap_bound (hc : 1 ≤ C₀) (h : MarkRates f.n z.D A H ε K)
    (v : t.Valid) (hw : b.Witness y q)
    (hf : 0 ≤ F) (he : t.Endpoints y q F)
    (S : Finset (Fin (t.length+1))) (hS : ∀ i ∈ S, (t.throughStep y q i).node.s.active)
    (hz : ∀ i ∈ S, (u i).gap = 0) :
    (∑ i ∈ S, (t.throughStep y q i).node.s.q.p * (t.throughStep y q i).q.f.V (u i)) ≤
      F*windowFactor K C₀ * T f.n * t.through y q := by
  have heq : (∑ i ∈ S, (t.throughStep y q i).node.s.q.p * (u i).gap) = 0 :=
    sum_eq_zero fun i hi => by rw [hz i hi,mul_zero]
  simpa only [heq,zero_add,mul_assoc] using t.eq78 y q u hc h v hw hf he S hS

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §14. Adjacency of the indexed steps, support and prices -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset OrderData Preparation
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ} {C₀ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}

namespace StepIndex
variable {i : StepIndex f z Λ₀ C C' A H ε c₁ C₀} (h : i.next b)
include h

theorem price : b.s.q.p = 2*i.node.s.q.p := by
  obtain ⟨hp,hb,rfl⟩ := h
  exact i.q.price

theorem face : b.face = i.node.face \ i.q.u.J := by
  obtain ⟨hp,hb,rfl⟩ := h
  rfl

theorem faces : b.face ⊆ i.node.face := by
  rw [face h]
  exact sdiff_subset

theorem free : b.face ⊆ i.w.F₀ := by
  rw [face h]
  exact sdiff_subset_sdiff (subset_univ _) i.q.fixed

theorem time : b.s.q.now = i.node.s.q.now+1 ∧ b.s.q.lateStart = i.node.s.q.lateStart := by
  obtain ⟨hp,hb,rfl⟩ := h
  exact ⟨rfl,rfl⟩

end StepIndex

namespace Prefix
variable (t : Prefix a C₀ b)
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

theorem now : b.s.q.now = a.s.q.now + t.length := by
  induction t with
  | start => rfl
  | @step v u w y q hp hb ih =>
    exact congrArg Nat.succ ih

include t in
theorem late_start : b.s.q.lateStart = a.s.q.lateStart := by
  induction t with
  | start => rfl
  | @step v u w y q hp hb ih => exact ih

theorem first_node : (t.throughStep y q 0).node = a := by
  induction t with
  | start => exact congrArg StepIndex.node (through_last (start : Prefix a C₀ a) y q)
  | @step v u w' y' q' hp hb ih =>
    let k : Fin (u.step y' q' hp hb).length := ⟨0,Nat.zero_lt_succ _⟩
    change ((u.step y' q' hp hb).throughStep y q k.castSucc).node = a
    rw [through_castSucc,atStep_step]
    exact ih y' q'

theorem through_time (i : Fin (t.length+1)) :
    (t.throughStep y q i).node.s.q.now = a.s.q.now + i.val ∧
    (t.throughStep y q i).node.s.q.lateStart = a.s.q.lateStart := by
  induction i using Fin.induction with
  | zero =>
    rw [first_node]
    exact ⟨rfl,rfl⟩
  | succ j ih =>
    obtain ⟨h₁,h₂⟩ := StepIndex.time (t.through_consecutive y q j)
    exact ⟨h₁.trans (congrArg Nat.succ ih.1),h₂.trans ih.2⟩

theorem active_index (i : Fin (t.length+1)) (h : (t.throughStep y q i).node.s.active)
    (ha : a.s.q.now = a.s.q.lateStart) : oldAge f.n ≤ i.val := by
  obtain ⟨h₁,h₂⟩ := t.through_time y q i
  have hh := h.2
  rw [Groups.lateSteps,h₁,h₂,ha,Nat.add_sub_cancel_left] at hh
  exact hh

theorem through_price (i : Fin (t.length+1)) :
    (t.throughStep y q i).node.s.q.p = 2^i.val*a.s.q.p := by
  induction i using Fin.induction with
  | zero => rw [first_node,Fin.val_zero,pow_zero,one_mul]
  | succ j ih =>
    rw [StepIndex.price (t.through_consecutive y q j),ih,Fin.val_succ,Fin.val_castSucc,pow_succ]
    ring

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §14. Backward induction on an indexed prefix -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ K F : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

open Follow
variable {m : ℕ} (j : StepIndex f z Λ₀ C C' A H ε c₁ C₀)
  (s : Fin m → StepIndex f z Λ₀ C C' A H ε c₁ C₀)

def multiplier (n : ℕ) := 1 + 1/T n

def factor (K : ℝ) := 2^61 * (1 + K*Real.exp 5)

namespace StepIndex
def passes (K : ℝ) :=
  ∀ (v : Profile f.n f.k) (ℓ : ℕ), v.Ready j.q.nextInput.d j.q.face →
  ∀ (t : j.q.nextInput.d.Test) (F : ℝ), K ≤ F →
    v.Ready j.node.s.d j.node.face ∧
    ∃ w : j.node.s.d.Test,
      j.node.s.q.p*v.potential ℓ (j.q.nextInput.d.p/2) t +
      F*(j.node.s.q.p/2*w.gap) ≤
      F*(j.source + multiplier f.n*(j.node.s.q.p*t.gap)) +
      j.node.s.q.p/2*v.potential (ℓ+1) (j.node.s.d.p/2) w

def starts (K : ℝ) :=
  j.node.s.active → ∀ (t : j.q.nextInput.d.Test) (F : ℝ), K ≤ F →
    ∃ (v : Profile f.n f.k) (w : j.node.s.d.Test), v.Ready j.node.s.d j.node.face ∧
      j.node.s.q.p*j.q.f.V t + 2^61*(F*(j.node.s.q.p/2*w.gap)) ≤
      j.effort + 2^61*(F*(j.source + multiplier f.n*(j.node.s.q.p*t.gap)) +
        j.node.s.q.p/2*v.potential 1 (j.node.s.d.p/2) w)

theorem incoming {j : StepIndex f z Λ₀ C C' A H ε c₁ C₀} {n : LateNode f z Λ₀ C C' A H ε c₁}
    (hn : j.next n) (h : j.passes K) (v : Profile f.n f.k) (ℓ : ℕ)
    (ha : v.Ready n.s.d n.face) (t : n.s.d.Test) (hF : K ≤ F) :
    v.Ready j.node.s.d j.node.face ∧
    ∃ w : j.node.s.d.Test,
      n.s.q.p/2*v.potential ℓ (n.s.d.p/2) t + F*(j.node.s.q.p/2*w.gap) ≤
      F*(j.source + multiplier f.n*(n.s.q.p/2*t.gap)) +
      j.node.s.q.p/2*v.potential (ℓ+1) (j.node.s.d.p/2) w := by
  rw [price hn,mul_div_cancel_left₀ _ (by norm_num)]
  obtain ⟨hp,hb,rfl⟩ := hn
  exact h v ℓ ha t F hF

end StepIndex

namespace Prefix

theorem multiplier_one (h : 0 < T f.n) : 1 ≤ multiplier f.n :=
  le_add_of_nonneg_right (by positivity)

theorem multiple_bound (h : 0 < T f.n) (u : ℕ) (hu : (u:ℝ) ≤ 5*T f.n) :
    multiplier f.n^u ≤ Real.exp 5 := by
  have ht := multiplier_one h
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,Real.log_pow]
  have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ht)
  have ha : Real.log (multiplier f.n) ≤ 1/T f.n := by simpa [multiplier] using hl
  refine (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans ?_
  rwa [← mul_div_assoc,mul_one,div_le_iff₀ h]

theorem earlier {i : Fin m} {ℓ : ℕ} (hi : ℓ+1 ≤ i.val)
    (ha : ∀ k : Fin (m-1),
      (s ⟨k,by omega⟩).next (s ⟨k.val+1,by omega⟩).node) :
    (s (prior i (ℓ+1))).next (s (prior i ℓ)).node := by
  let k : Fin (m-1) := ⟨i.val-(ℓ+1),by omega⟩
  have he : prior i ℓ = (⟨k.val+1,by dsimp [k];omega⟩ : Fin m) := by
    apply Fin.ext
    simp only [prior,k]
    omega
  rw [he]
  exact ha k

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §14. Summing the gap recurrence with one shared path -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ K F : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)
open Follow
variable {m : ℕ} (s : Fin m → StepIndex f z Λ₀ C C' A H ε c₁ C₀)
namespace Prefix

def adjacent := ∀ k : Fin (m-1), (s ⟨k,by omega⟩).next (s ⟨k.val+1,by omega⟩).node

def acc (i : Fin m) (ℓ : ℕ) := interval (fun j => (s j).source) ℓ i

theorem acc_step (i : Fin m) (ℓ : ℕ) (hi : ℓ ≤ i.val) :
    acc s i (ℓ+1) = acc s i ℓ + (s (prior i ℓ)).source := by
  rw [acc,acc,interval,interval,sum_range_succ,ite_eq_left hi]

theorem acc_le {r ℓ : ℕ} (i : Fin m) (hr : ℓ ≤ r) : acc s i ℓ ≤ acc s i r := by
  refine sum_le_sum_of_subset_of_nonneg (range_mono hr) fun j _ _ => ?_
  split
  · exact StepIndex.source_nn _
  exact le_rfl

theorem acc_one (i : Fin m) : acc s i 1 = (s i).source := by
  rw [acc_step _ i _ (Nat.zero_le _),show prior i 0 = i by ext;simp [prior]]
  simp [acc,interval]

private theorem telescope {P P' G G' a X Y F M : ℝ} (hf : 0 ≤ F) (hm : 1 ≤ M)
    (ha : 0 ≤ X) (h₁ : P + F*G' ≤ F*(a+M*G)+P')
    (h₂ : P' ≤ F*(G'+Y)) (h₃ : X = a+Y) :
    P ≤ F*M*(G+X) := by
  have hu := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ha hm) hf
  rw [h₃] at hu ⊢
  linarith only [hu,h₁,h₂]

set_option maxHeartbeats 1200000 in
theorem through_window (hs : adjacent s) (hk : 0 ≤ K) (hp : ∀ i, (s i).passes K)
    (v : Profile f.n f.k) (i : Fin m) (hi : ⌊5*T f.n⌋₊ ≤ i.val)
    (r ℓ : ℕ) (hℓ : ℓ+1+r = ⌊5*T f.n⌋₊)
    (a : v.Ready (s (prior i ℓ)).node.s.d (s (prior i ℓ)).node.face)
    (t : (s (prior i ℓ)).node.s.d.Test) :
    let n := (s (prior i ℓ)).node
    n.s.q.p/2*v.potential (ℓ+1) (n.s.d.p/2) t ≤
      K*multiplier f.n^r*(n.s.q.p/2*t.gap + (window s i - acc s i (ℓ+1))) := by
  induction r generalizing ℓ with
  | zero =>
    intro n
    have hx (j) (hj : j ∈ v.S) : span (v.ν j) ≤ ℓ+1 := by
      have hz := a.length_bound (by rw [n.s.hT];exact n.s.q.ht)
        (by rw [n.s.hT,n.s.hL];rfl) hj
      rw [n.s.hT] at hz
      rw [show ℓ+1 = ⌊5*T f.n⌋₊ by omega]
      exact Nat.le_floor hz
    rw [v.expired _ _ _ hx,mul_zero]
    have ht := n.s.q.pp
    have hn : 0 ≤ window s i - acc s i (ℓ+1) :=
      sub_nonneg.mpr (acc_le _ _ (by omega : ℓ+1 ≤ ⌊5*T f.n⌋₊))
    have := t.gap_nn
    positivity
  | succ r ih =>
    intro n
    have hm := multiplier_one n.s.q.tp
    have hF : K ≤ K*multiplier f.n^r := le_mul_of_one_le_right hk (one_le_pow₀ hm)
    obtain ⟨ha,w,hw⟩ := StepIndex.incoming (earlier s (by omega : ℓ+1 ≤ i.val) hs)
      (hp _) v (ℓ+1) a t hF
    have hn : 0 ≤ window s i - acc s i (ℓ+1) :=
      sub_nonneg.mpr (acc_le _ _ (by omega : ℓ+1 ≤ ⌊5*T f.n⌋₊))
    have h₂ := ih (ℓ+1) (by omega) ha w
    dsimp only at h₂
    rw [pow_succ,← mul_assoc]
    refine telescope (hk.trans hF) hm hn hw h₂ ?_
    rw [acc_step s i (ℓ+1) (by omega)]
    ring

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §14. Endpoint sum with the gap occurring once -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ K F : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)
open Follow
variable {m : ℕ} (s : Fin m → StepIndex f z Λ₀ C C' A H ε c₁ C₀)
namespace Prefix

private theorem endpoint_scalar {V G S E W D P M : ℝ}
    (he : 0 ≤ E) (hw : 0 ≤ W) (hg : 0 ≤ G) (hf : 0 ≤ F) (hk : 0 ≤ K)
    (hm : 1 ≤ M) (hr : F*M ≤ K*Real.exp 5)
    (h : V + 2^61*(F*D) ≤ E + 2^61*(F*(S+M*G) + P))
    (h' : P ≤ F*(D+(W-S))) :
    V ≤ factor K*(G+W+E) := by
  have h₁ := mul_le_mul_of_nonneg_right hr (add_nonneg hg hw)
  have h₂ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw hm) hf
  have h₃ := mul_nonneg (mul_nonneg hk (Real.exp_pos 5).le) he
  unfold factor
  linarith only [h,h',h₁,h₂,h₃,he,hg,hw]

theorem endpoint_of_passes (hs : adjacent s) (hk : 0 ≤ K)
    (hp : ∀ i, (s i).passes K) (i : Fin m) (he : (s i).starts K)
    (ha : (s i).node.s.active → oldAge f.n ≤ i.val) :
    (s i).endpoint (factor K) (window s i) := by
  intro hx t
  have ht := (s i).node.s.q.tp
  have hm := multiplier_one ht
  have hi : ⌊5*T f.n⌋₊ ≤ i.val := by
    refine le_trans ?_ (ha hx)
    exact (Nat.floor_le_ceil _).trans (Nat.ceil_mono (by linarith only [ht] :
      5*T f.n ≤ 100*T f.n))
  let r := ⌊5*T f.n⌋₊ - 1
  have hb : 1 ≤ ⌊5*T f.n⌋₊ := Nat.le_floor (by push_cast;linarith only [(s i).node.s.q.ht])
  have hr : 0 + 1 + r = ⌊5*T f.n⌋₊ := by unfold r;omega
  have hF : K ≤ K*multiplier f.n^r := le_mul_of_one_le_right hk (one_le_pow₀ hm)
  obtain ⟨v,w,hv,h⟩ := he hx t _ hF
  have heq : prior i 0 = i := by ext;simp [prior]
  have h' := through_window s hs hk hp v i hi r 0 hr
  rw [heq] at h'
  specialize h' hv w
  dsimp only [zero_add] at h'
  rw [acc_one] at h'
  have hb' := mul_le_mul_of_nonneg_left (multiple_bound ht _ (show ((r+1:ℕ):ℝ) ≤ 5*T f.n by
    rw [show r+1 = ⌊5*T f.n⌋₊ by omega]
    exact Nat.floor_le (by positivity))) hk
  rw [pow_succ,←mul_assoc] at hb'
  exact endpoint_scalar (s i).effort_nn (window_nn s i)
    (mul_nonneg (s i).node.s.q.pp.le t.gap_nn) (hk.trans hF) hk hm hb' h h'

variable (t : Prefix a C₀ b)
theorem endpoints_of_passes (hk : 0 ≤ K) (ha : a.s.q.now = a.s.q.lateStart)
    (hp : ∀ i, (t.throughStep y q i).passes K)
    (he : ∀ i, (t.throughStep y q i).starts K) :
    t.Endpoints y q (factor K) := by
  intro i
  refine endpoint_of_passes _ ?_ hk hp i (he i) (fun h => t.active_index y q i h ha)
  intro j
  let k : Fin t.length := ⟨j.val,by omega⟩
  exact t.through_consecutive y q k

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §14. Reduction on the actual chosen signing to local inequality (73) -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ K F : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)
open Follow Signing Motion
namespace StepIndex
variable (j : StepIndex f z Λ₀ C C' A H ε c₁ C₀) {M : ℝ}

def limit (t : j.q.nextInput.d.Test) :=
  j.q.f.Cs j.node.p.o z.D C₀ + j.absent + multiplier f.n*t.gap

def Local (K C₂ M : ℝ) : Prop :=
  ∃ g : j.q.u.Scales j.node.P j.q.nextInput.d, ∃ l : Signing.Selection g,
    j.q.f = l.corrections ∧
    ∀ (t : j.q.nextInput.d.Test) (h : t.Free j.q.u.J) {b : Profile f.n f.k} {ℓ : ℕ}
      (r : (l t h).Visit b ℓ), r.InputForm →
      ∀ F : ℝ, M ≤ F → r.Funded K C₂ F (j.limit t)

structure ProbeReady (j : StepIndex f z Λ₀ C C' A H ε c₁ C₀) (K C₂ : ℝ) : Prop where
  e : j.node.s.ExitReady j.node.P C K
  pi : j.node.s.PiReady j.node.P C
  phi : Driver.phiCoeff C 8 ≤ C₂
  tau : Driver.phiCoeff C 8*j.node.s.τ*j.node.s.d.T ≤ 1/10000

include j in
theorem nz : Nonempty (Fin f.n) := by
  obtain ⟨i,_⟩ := j.q.planned.free
  exact ⟨i⟩

theorem project (g : j.q.u.Scales j.node.P j.q.nextInput.d) (t : j.q.nextInput.d.Test) :
    (t.projectTo j.q.u.J).gap ≤ t.gap := by
  have hs := t.gap_split j.q.u.J g.toNormalized.off (j.q.u.linear63_trim j.node.p.o ∅ j.q.Yb)
  have hu := mul_nonneg (mul_pos g.a_pos j.q.nextInput.d.p_pos).le
    (sum_nonneg (s:=j.q.u.J) fun i _ => sq_nonneg (t.D i))
  have hv := mul_nonneg j.q.nextInput.d.p_pos.le
    (sum_nonneg (s:=j.q.u.J) fun i _ => t.ok.2.1.diag_nonneg (i:=i))
  linarith only [hs,hu,hv]

theorem choose (hM : 0 ≤ M) (e : j.ProbeReady K C₂)
    (g : j.q.u.Scales j.node.P j.q.nextInput.d) (l : Signing.Selection g)
    (t : j.q.nextInput.d.Test)
    {v : Profile f.n f.k} {ℓ : ℕ}
    (r : (l.extend t).Visit v ℓ)
    (hF : M ≤ F)
    (hb : r.Funded K C₂ F (j.limit (t.projectTo j.q.u.J))) :
    ∃ w : j.node.s.d.Test, j.node.s.q.p*r.amount + F*(j.node.s.q.p/2*w.gap) ≤
      F*(j.source + multiplier f.n*(j.node.s.q.p*t.gap)) +
      j.node.s.q.p/2*v.potential (ℓ+1) (j.node.s.d.p/2) w := by
  have hF' := hM.trans hF
  obtain ⟨v,h⟩ := r.from_fund e.e j.nz e.pi e.phi e.tau hF' hb
  have hp := j.node.s.q.pp
  have hm := zero_le_one.trans (Prefix.multiplier_one j.node.s.q.tp)
  refine ⟨v,?_⟩
  unfold limit at h
  unfold source
  linarith! only [mul_le_mul_of_nonneg_left h hp.le,
    mul_le_mul_of_nonneg_left (j.project g t) (mul_nonneg hF' (mul_nonneg hm hp.le))]

theorem passes_of_local (hM : 0 ≤ M) (e : j.ProbeReady K C₂)
    (hl : j.Local K C₂ M) : j.passes M := by
  obtain ⟨g,l,_,h⟩ := hl
  intro v ℓ hr t F hF
  have hs : j.q.face ⊆ j.w.F₀ := sdiff_subset_sdiff (subset_univ _) j.q.fixed
  have hd : Disjoint j.q.face j.q.u.J :=
    disjoint_left.mpr (fun i hi => (mem_sdiff.mp hi).2)
  have ha := g.before_ready hr hs hd
  let r := (l.extend t).ordinaryVisit ha ℓ
  have h₁ := j.choose hM e g l t r hF (h _ _ r (.inr ⟨rfl,rfl⟩) _ hF)
  have hv := (l.extend t).normalized_visit ha ℓ
    (fun i hi k hk => hr.support i hi k (disjoint_right.mp hd hk))
  change r.amount = _ at hv
  rw [hv,g.toNormalized.project_potential] at h₁
  refine ⟨{ha with support := ?_},h₁⟩
  intro i hi k hk
  exact hr.support i hi k (fun h => hk (mem_sdiff.mp h).1)

theorem starts_of_local (hM : 0 ≤ M) (e : j.ProbeReady K C₂)
    (hl : j.Local K C₂ M) : j.starts M := by
  obtain ⟨g,l,hg,h⟩ := hl
  intro _ t F hF
  let x := l.extend t
  let r := x.beginVisit e.e
  have h₁ := j.choose hM e g l t r hF (h _ _ r (.inl ⟨rfl,rfl,rfl⟩) _ hF)
  obtain ⟨w,hw⟩ := h₁
  have hr : x.first.Ready j.node.s.d j.node.face := by
    refine {x.first_ready e.e with support := ?_}
    intro i _ k hk
    change Manuscript.onFace (j.node.s.d.v i) j.w.J₀ k = 0
    simp [Manuscript.onFace,j.node.b.padded i k hk]
  refine ⟨x.first,w,hr,?_⟩
  have hv : j.q.f.V t = x.V := by rw [hg]; exact l.projected_value t
  have hs : x.V ≤ j.w.stepTerms + 2^61*r.amount := x.start_bound e.e j.node.b.law.cp.le
  rw [hv,effort]
  linarith only [mul_le_mul_of_nonneg_left hs j.node.s.q.pp.le,hw]

end StepIndex
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §14. The reduction of (78) to local savings at the actual visited tests -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ K F : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)
open Motion
variable {M : ℝ}

structure ProbeBounds (a : LateNode f z Λ₀ C C' A H ε c₁) (K C₂ : ℝ) : Prop where
  large : 100 ≤ K
  radius : 10^8*(Real.log K+1)*Real.sqrt a.P.cR ≤ 1
  pi : a.s.cp*piExitConst C a.s.c₁ a.P.c ≤ 1/10000
  phi : Driver.phiCoeff C 8 ≤ C₂
  tau : Driver.phiCoeff C 8*a.s.τ*a.s.d.T ≤ 1/10000

namespace Prefix
variable (t : Prefix a C₀ b)

include t in
theorem probeBounds (h : a.ProbeBounds K C₂) : b.ProbeBounds K C₂ := by
  induction t with
  | start => exact h
  | step _ _ _ _ _ ih => exact ⟨ih.large,ih.radius,ih.pi,ih.phi,ih.tau⟩

theorem each (P : StepIndex f z Λ₀ C C' A H ε c₁ C₀ → Prop)
    (h : ∀ {b : LateNode f z Λ₀ C C' A H ε c₁}, ∀ t : Prefix a C₀ b, t.Valid →
      ∀ {w : Move b.s.data}, ∀ (y : b.b.Bundle w) (q : b.Result y C₀), b.Witness y q →
        P ⟨b,w,y,q⟩) (ht : t.Valid) (hq : b.Witness y q) (i : Fin (t.length+1)) :
    P (t.throughStep y q i) := by
  induction ht with
  | start =>
    have hi : i = Fin.last (start (a:=a) (C₀:=C₀)).length := Fin.eq_zero i
    rw [hi,through_last]
    exact h .start .start y q hq
  | @step v u w' y' q' hp hb hv hw ih =>
    cases i using Fin.lastCases with
    | last =>
      rw [through_last]
      exact h _ (.step hv hw) y q hq
    | cast i =>
      rw [through_castSucc,atStep_step]
      exact ih y' q' hw i

theorem endpoints_of_local (hm : 0 ≤ M) (ha : a.s.q.now = a.s.q.lateStart)
    (h : a.ProbeBounds K C₂)
    (hl : ∀ {b : LateNode f z Λ₀ C C' A H ε c₁}, ∀ t : Prefix a C₀ b, t.Valid →
      ∀ {w : Move b.s.data}, ∀ (y : b.b.Bundle w) (q : b.Result y C₀), b.Witness y q →
        (StepIndex.mk b w y q).Local K C₂ M)
    (ht : t.Valid) (hq : b.Witness y q) : t.Endpoints y q (factor M) := by
  have he (i) : (t.throughStep y q i).ProbeReady K C₂ := by
    refine t.each y q (fun j => j.ProbeReady K C₂) ?_ ht hq i
    intro b v _ w y q _
    have r := v.probeBounds h
    exact ⟨b.b.exitReady b.birth r.large r.radius,y.piReady r.pi,r.phi,r.tau⟩
  have hu := t.each y q (fun j => j.Local K C₂ M) hl ht hq
  exact t.endpoints_of_passes y q hm ha
    (fun i => (t.throughStep y q i).passes_of_local hm (he i) (hu i))
    (fun i => (t.throughStep y q i).starts_of_local hm (he i) (hu i))

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §14. The sign displacement above the negligible width -/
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


open Slicing.Manuscript Slicing.Manuscript.MatrixDrop

def narrow (o : OrderData N n k) (D : ℝ) (j : Fin k) :=
  if j ∈ o.recent then Real.sqrt (o.uSq D j) else 2*oldWidth N

include g in
theorem Stored.narrow_normalized (ha : o.Agrees K s) {j : Fin k} (ho : j ∈ s.q.ordinary)
    (hr : j ∉ o.recent → j ∈ old ∧ ∃ a : ℝ, s.rows.c j = a • o.restrict K j ∧ |a| ≤ 2) :
    ∃ i l x, s.rows.c j = (x:ℝ) • input.B i ∧ s.rows.c j = x • input.Z l j ∧
      |x| ≤ narrow o z.D j := by
  let p := (d.paddedChain z.hd K).fixed z.D (falling w r)
  rw [g.Z,narrow]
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
  rw [ite_eq_right hj]
  exact mul_le_mul_of_nonneg_right hx' hw.le


include g in
theorem Stored.narrow_shift (c : input.Choice) (ha : FaceRows o K old w r)
    {j : Fin k} (hn : j ∈ s.nonfalls w) (hj : j ∈ c.signing.ordinary) :
    |c.signing.delta j / w.g j| ≤ (2/s.c₁) * (narrow o z.D j*(4*signingConstant+a.K)+tolerance N) := by
  have ho := (mem_filter.mp hn).1
  obtain ⟨hx,he,_⟩ := c.signing.mem_ordinary.mp hj
  obtain ⟨i,l,x,hx',hy,hb⟩ := g.narrow_normalized ha.agree ho (ha.older j (mem_sdiff.mpr ⟨ho,hx⟩))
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
      narrow o z.D j*(4*signingConstant+a.K) := by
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


def shiftRate (c K : ℝ) := (2/c)*(4*signingConstant+K)
def residue (o : OrderData N n k) (D c K : ℝ) (j : Fin k) :=
  shiftRate c K * Real.sqrt (eta N D^2 * (if j ∈ o.recent then o.q j else 0))

theorem residue_total (o : OrderData N n k) (D c K : ℝ) :
    (∑ j, (residue o D c K j)^2) = (shiftRate c K)^2*(eta N D^2*o.Q) := by
  have hh (j : Fin k) : 0 ≤ (if j ∈ o.recent then o.q j else 0) := by
    split
    · exact (o.q_pos ‹_›).le
    exact le_rfl
  simp_rw [residue,mul_pow,Real.sq_sqrt (mul_nonneg (sq_nonneg _) (hh _))]
  rw [←mul_sum,←mul_sum,←sum_filter,filter_mem_eq_inter,univ_inter]
  rfl

theorem narrow_le (o : OrderData N n k) (z : RowWidths N) (j : Fin k) :
    narrow o z.D j ≤ 2*oldWidth N +
      Real.sqrt (eta N z.D^2*(if j ∈ o.recent then o.q j else 0)) := by
  have hw := oldWidth_pos o.lp
  have hs := slack_gt_one (T_strict o) z.hd
  have he : eta N z.D ≤ 1 := by
    unfold eta
    exact (div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le
      (Real.one_le_sqrt.mpr o.tg) hs.le)).trans le_rfl
  rw [narrow]
  split
  next hj =>
    have hl := scale_le o z.D j
    rcases le_total (1/L N) (o.q j) with hq|hq
    · rw [max_eq_right hq] at hl
      exact (Real.sqrt_le_sqrt hl).trans (le_add_of_nonneg_left (by positivity))
    rw [max_eq_left hq] at hl
    have hp := eta_pos (T_strict o) z.hd
    have ht := (pow_le_pow_left₀ hp.le he 2).trans_eq (one_pow _)
    have hℓ := o.lp
    have hs := (Real.sqrt_le_sqrt (hl.trans
      (mul_le_of_le_one_left (by positivity) ht)))
    rw [Real.sqrt_div zero_le_one,Real.sqrt_one] at hs
    exact hs.trans ((by unfold oldWidth; linarith only [hw,show 0 < 1/Real.sqrt (L N) by positivity] : 1/Real.sqrt (L N) ≤ 2*oldWidth N).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §14. Negligible part of the change in a nonfall -/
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



private theorem negligible {c R T L N W H : ℝ} (ht : 100 ≤ T) (_hc : 0 < c)
    (hr : 0 ≤ R) (hc' : 1/c ≤ T) (hr' : R ≤ T)
    (hl : T^20 ≤ L) (hn : L ≤ N) (hw : W = 1/Real.sqrt L)
    (hh : 0 ≤ H) (hh' : H ≤ 1/L) :
    2/c*(2*W*R+H)+1/N^14 ≤ 1/10^12/T := by
  have ht' : 1 ≤ T := by linarith only [ht]
  have hp := zero_lt_one.trans_le ht'
  have hl' : 1 ≤ L := (one_le_pow₀ ht').trans hl
  have hl₀ := zero_lt_one.trans_le hl'
  have hn₀ := hl₀.trans_le hn
  have ht₁ : T^10 ≤ L := (pow_le_pow_right₀ ht' (by decide : 10 ≤ 20)).trans hl
  have hw' : W ≤ 1/T^10 := by
    rw [hw]
    apply one_div_le_one_div_of_le (by positivity)
    rw [Real.le_sqrt (by positivity) hl₀.le,←pow_mul]
    exact hl
  have h₁ : 1/N^14 ≤ 1/T^10 :=
    one_div_le_one_div_of_le (by positivity)
      ((ht₁.trans hn).trans (le_self_pow₀ (hl'.trans hn) (by norm_num)))
  have h₂ : 2/c*(2*W*R+H) ≤ 2*T*(2*(1/T^10)*T+1/T^10) := by
    have hw₀ : 0 < W := by rw [hw]; positivity
    refine mul_le_mul (by simp only [div_eq_mul_inv] at hc' ⊢; linarith only [hc']) (add_le_add ?_ ?_) (by positivity) (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hw' (by norm_num)) hr' hr (by positivity)
    exact hh'.trans (one_div_le_one_div_of_le (by positivity) ht₁)
  refine (add_le_add h₂ h₁).trans ?_
  have ht₃ := pow_le_pow_left₀ (by norm_num) ht 7
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ht₃ (sq_nonneg T),
    le_self_pow₀ ht' (by norm_num : (2:ℕ) ≠ 0),ht]

include g in
theorem Stored.residue_bound (c : input.Choice) (ha : FaceRows o K old w r)
    (hl : T N^20 ≤ L N) (hc : 1/s.c₁ ≤ T N) (hk : 4*signingConstant+a.K ≤ T N)
    {j : Fin k} (hn : j ∈ s.nonfalls w) (hj : j ∈ c.signing.ordinary) :
    |c.signing.delta j / w.g j| + 1/(N:ℝ)^14 ≤
      1/10^12/T N + residue o z.D s.c₁ a.K j := by
  have hp := q.hr.constants.1
  have ht := o.lp
  have ht' : tolerance N ≤ 1/L N := by
    rw [tolerance,one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le o.hl (by norm_num)
  have hr := add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) signingConstant_pos.le) a.hK.le
  have hs := negligible s.q.ht hp hr hc hk hl
    (Real.log_le_self (by positivity : 0 ≤ (N:ℝ))) (show oldWidth N = 1/Real.sqrt (L N) from rfl)
    (tolerance_pos ht).le ht'
  have h₁ := g.narrow_shift c ha hn hj
  have h₂ := mul_le_mul_of_nonneg_left (narrow_le o z j)
    (mul_nonneg (by positivity : 0 ≤ 2/s.c₁) hr)
  rw [residue,shiftRate]
  linarith only [hs,h₁,h₂]

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §14. Charging the stopping terms to (58) and the weighted failures -/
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


open Signing.Chosen

def baseRate (C c e K : ℝ) :=
  let B := energyCoeff C c e
  (2+68*B) + (4/c^2)*(8*B+4*B^2) + 20*C/c^2 + (shiftRate c K)^2

theorem baseRate_pos {C c e K : ℝ} (hC : 0 < C) : 0 < baseRate C c e K := by
  unfold baseRate energyCoeff
  positivity

variable {F : ℝ}

theorem weighted_lower (hl : s.late = true) (hcp : 0 ≤ s.cp)
    (ha : o.a = s.d.a) (hF : 1 ≤ F) :
    eta N z.D^2*o.Q ≤ T N^(-2-varsigma N z.D)*s.W w o ∧
    T N^(-2-varsigma N z.D)*s.W w o ≤ T N*s.dFail w o z.D F := by
  have hT := o.tp
  have hσ := (varsigma_bounds (T_strict o) z.hd).1
  have hQ : 0 ≤ o.Q := sum_nonneg fun _ hj => (o.q_pos hj).le
  have hw : T N*o.Q ≤ s.W w o := by
    have hu := s.W_lower w o hl hcp ha (le_refl (0:ℝ))
    have hv := s.V_nonneg_lift w (ha ▸ o.ap.le)
    linarith only [hu,mul_nonneg (mul_nonneg (sq_nonneg (T N)) o.ap.le) hv]
  have hW := (mul_nonneg hT.le hQ).trans hw
  rw [s.weighted_failure w o _ _ hl]
  refine ⟨?_,le_mul_of_one_le_left (by positivity) hF⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ T N^(-2-varsigma N z.D)))
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hQ
  rw [Stage.eta_sq (T_strict o) z,←rpow_varsigma (T_strict o) z.hd,
    ←Real.rpow_mul_natCast hT.le]
  rw [one_div,←Real.rpow_neg_one]
  have hx : T N*T N^(varsigma N z.D*↑(2:ℕ)) = T N^(1+varsigma N z.D*↑(2:ℕ)) := by
    rw [Real.rpow_add hT,Real.rpow_one]
  rw [hx,←Real.rpow_mul hT.le]
  have hy : T N^(-2-varsigma N z.D)*T N = T N^(-2-varsigma N z.D+1) := by
    rw [Real.rpow_add hT,Real.rpow_one]
  rw [hy]
  exact Real.rpow_le_rpow_of_exponent_le o.tg (by push_cast;linarith only [hσ])

set_option maxHeartbeats 2000000 in
theorem base_bound (ha : o.Agrees K s) (hcov : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    (hl : s.late = true) (hcp : 0 ≤ s.cp)
    (ha' : o.a = s.d.a) (hp : o.p = s.d.p)
    (hpl : o.plateau = true → o.a = 1/T N)
    (hy : c.matched z.D 4 K t x.Y) (hF : 1 ≤ F) (R : ℝ) :
    s.d.a*s.B' (x.input.D+x.input.Y) x.U +
      (∑ j ∈ s.nonfalls w, (c.signing.fallRatio x.Y j)^2) +
      x.outsideSq o + (∑ j, (residue o z.D s.c₁ R j)^2) ≤
        baseRate C s.c₁ r.c₁ R*x.base o z.D F := by
  have hT := o.tp
  have hB : 0 ≤ energyCoeff C s.c₁ r.c₁ := by unfold energyCoeff; positivity
  have hn := mul_nonneg (mul_pos (show 0 < s.d.a from P.ha) s.d.p_pos).le t.nn
  have hw := Signing.W_nn P.ha hcp w o
  have hx : 0 ≤ c.signing.X := Nat.cast_nonneg _
  have hσ := (varsigma_bounds (T_strict o) z.hd).1
  have hC := q.hp.pos
  have h₁ := weighted_lower (z:=z) (w:=w) hl hcp ha' hF
  have hfail := (show 0 ≤ T N^(-2-varsigma N z.D)*s.W w o by positivity).trans h₁.2
  have hn₁ : s.d.a*s.d.p*t.N + T N*c.signing.X +
      T N^(-2-varsigma N z.D)*s.W w o + s.d.a*s.q.B + s.d.a*s.d.p*x.U.trace ≤
      x.base o z.D F := by
    unfold base
    linarith only [h₁.2,w.terms_nn P.ha.le hcp,
      mul_nonneg hT.le (Nat.cast_nonneg s.d.E.card : (0:ℝ) ≤ _)]
  have hn₂ : 0 ≤ s.d.a*s.q.B := mul_nonneg (show 0 < s.d.a from P.ha).le s.q.bn
  have hn₃ := mul_nonneg (mul_pos (show 0 < s.d.a from P.ha) s.d.p_pos).le x.optimal.psd.trace_nonneg
  have hcost : T N*c.signing.X + T N^(-2-varsigma N z.D)*s.W w o + s.d.a*s.d.p*t.N ≤
      x.base o z.D F := by linarith only [hn₁,hn₂,hn₃]
  have ht₁ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le o.tg
    (show -2-2*varsigma N z.D ≤ -2-varsigma N z.D by linarith only [hσ])) hw
  have ht₂ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le o.tg
    (show -2-2*varsigma N z.D ≤ 1 by linarith only [hσ])) hx
  have hu (y : ℝ) (hy : y ≤ 0) :
      T N^(-2-2*varsigma N z.D)*(s.W w o+c.signing.X) + T N^y*(s.d.a*s.d.p*t.N) ≤
      x.base o z.D F := by
    have he := Real.rpow_le_rpow_of_exponent_le o.tg hy
    rw [Real.rpow_zero] at he
    linarith only [ht₁,ht₂,hcost,mul_le_mul_of_nonneg_right he hn]
  have hmove : move58 x z.D ≤ 4*energyCoeff C s.c₁ r.c₁*x.base o z.D F :=
    mul_le_mul_of_nonneg_left (hu _ (by linarith only [hσ])) (by positivity)
  have hrs : rows58 x z.D ≤ 4/s.c₁^2*(8*energyCoeff C s.c₁ r.c₁+
      4*(energyCoeff C s.c₁ r.c₁)^2)*x.base o z.D F := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hu _ (by linarith only [hσ])) (by positivity)) (by positivity)
  have hn₄ : 0 ≤ T N^(-2-varsigma N z.D)*s.W w o := by positivity
  rw [baseRate,add_mul,add_mul,add_mul,residue_total]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · have h₀ := x.B'_bound (Y:=move58 x z.D) hy.2.2.1
    linarith! only [h₀,hn₁,hn₂,hn₃,hmove,hn₄,mul_nonneg hT.le hx]
  · refine le_trans ?_ ((lowFull_bound x hy).trans hrs)
    have hh := uncovered (w:=w) q.hr ha hcov ∅ x.Y
    rw [sdiff_empty,sdiff_empty] at hh
    refine hh.trans ?_
    rw [lowFull,squareRows]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold rows
    rw [← add_assoc,add_comm (∑ j ∈ o.C, _),sum_sdiff (show o.C ⊆ o.recent from filter_subset _ _)]
  · have hh := x.outsideSq_bound q.hr q.hp ha hcov hl hp q.hm (o.fend_le_accel q.ha' hpl q.hm)
    rw [ha',hp] at hh
    exact hh.trans ((div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le o.hm o.tg)).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hcost,hn₄,mul_nonneg hT.le hx]) (by positivity)))
  · exact mul_le_mul_of_nonneg_left (h₁.1.trans
      (by linarith only [hcost,hn,mul_nonneg hT.le hx])) (sq_nonneg _)

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §14. Loss at a failure of the first logarithmic ratio test -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix Outgoing Slicing.Frame
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf)


variable {o : OrderData N n k} {Yb : Fin n → ℝ} {j : Fin k} {Δ : ℝ}

theorem kept_lower (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ i, (∑ j, s.d.v i j^2) ≤ 1)
    (hfixed : ∀ j ∈ u.linearRows o ∅, |u.fixedShift o Yb j/w.g j| ≤ 1/4)
    (hj : j ∈ x.retained o) (hn : j ∉ u.passingFalls) :
    -(14*u.diff63 x.Y j) ≤ u.term63 o ∅ Yb t j + u.keptErr o ∅ Yb t x.Y (x.numerator j) j := by
  have hd : 0 ≤ u.diff63 x.Y j := by unfold diff63; positivity
  have hN : 0 ≤ x.numerator j := le_max_right _ _
  rw [term63,keptErr,ite_eq_right hn]
  by_cases hl : j ∈ u.linearRows o ∅
  · rw [ite_eq_left hl,ite_eq_left hl,linErr]
    have hy := x.retained_small hj
    have hr := (abs_le.mp (u.replace63 (x.retained_sub _ hj)
      ((hfixed _ hl).trans (by norm_num)) (hy.trans (by norm_num : (1:ℝ)/4 ≤ 1/2))
      (s.d.v j ⬝ᵥ t.D))).1
    have hs := (abs_le.mp (u.late_slope t x.Y (x.retained_sub _ hj) (h.pos j)
      (hunit j) he hy)).1
    have hm := mul_nonneg hd (le_min zero_le_one (u.testSize63_nn t j))
    split
    · rw [test64] at hs ⊢
      dsimp only at hs ⊢
      linarith only [hr,hs,hd,hN]
    next h' =>
      have h₁ := mul_le_mul_of_nonneg_left (le_of_not_gt h') hd
      rw [test64] at hs h₁ ⊢
      dsimp only at hs h₁ ⊢
      linarith only [hr,hs,hd,h₁,hm]
  rw [ite_eq_right hl,ite_eq_right hl,zero_add]
  split
  · unfold heavyErr
    split <;> linarith only [hd,hN]
  have hs : 0 ≤ u.square64 t x.Y j := by unfold square64; positivity
  have h₁ : |(u.delta j/w.g j-u.fallRatio x.Y j)*F64 (u.test64 t j)| ≤ 6*u.diff63 x.Y j := by
    rw [abs_mul,mul_comm (6:ℝ)]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (abs_F64 _) (abs_nonneg _) hd
  split <;> linarith only [hs,hN,hd,(abs_le.mp h₁).1]

private theorem log_loss {z y : ℝ} (hz : 0 < z) (hy : 0 < y)
    (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 1) (hfail : ¬ y ≤ (1+Δ)*z) :
    Real.log (z/y) ≤ -(Δ/2) := by
  have h₀ : z/y ≤ 1-Δ/2 := by
    rw [div_le_iff₀ hy]
    linarith only [mul_le_mul_of_nonneg_left (not_le.mp hfail).le
      (by linarith only [hΔ'] : 0 ≤ 1-Δ/2),
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hΔ hΔ') hz.le]
  exact (Real.log_le_sub_one_of_pos (div_pos hz hy)).trans (by linarith only [h₀])

theorem log_slack (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ i, (∑ j, s.d.v i j^2) ≤ 1)
    (hfixed : ∀ j ∈ u.linearRows o ∅, |u.fixedShift o Yb j/w.g j| ≤ 1/4)
    (hj : j ∈ x.retained o) (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 1)
    (hfail : ¬ u.Zin t x.Y x.input.U j ≤ (1+Δ)*u.Zout t j) :
    Δ/2 ≤ x.slack o Yb j + if j ∈ u.passingFalls then 0 else 20*u.diff63 x.Y j := by
  have hx : u.prescribedU t x.Y P.θ = x.input.U := u.prescribedU_eq t x.input rfl rfl
  have hz : 0 < u.Zin t x.Y x.input.U j := by
    rw [←hx]
    exact u.prescribedZ_pos t x.Y P.theta_pos.le j
  have hnum := log_loss (u.Zout_pos t (h.pos j)) hz hΔ hΔ' hfail
  rw [slack,rowSlack]
  split
  next hfall =>
    have hnl : j ∉ u.linearRows o ∅ := fun h' =>
      (mem_filter.mp (u.mem_linearRows o ∅ h').2).2 (mem_filter.mp (mem_inter.mp hfall).1).2
    rw [term63,ite_eq_right hnl,keptErr,ite_eq_left hfall,psiOut,psiHat,fallDen]
    rw [Real.log_div (u.Zout_pos t (h.pos j)).ne' hz.ne'] at hnum
    linarith only [hnum,show 0 ≤ x.numerator j from le_max_right _ _]
  next hn =>
    rw [←hx] at hnum
    have h₀ := u.late_large_row t x.Y (x.retained_sub _ hj) (h.pos j) (hunit j) he
      P.theta_pos (x.retained_small hj) hnum
    rw [hx] at h₀
    linarith only [h₀,x.kept_lower he hunit hfixed hj hn]

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §14. The third stopping test in (72) by the free-frame inequality -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Follow
open Manuscript (massFree)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r₀ : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r₀} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {b : Profile n k} {ℓ : ℕ}
namespace Chosen.Visit
open MeasureTheory Motion Clip Height.Input
variable {x : Chosen h t hf} (r : x.Visit b ℓ)
  {m : ℕ} {U : Rows n m}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K C₂ : ℝ} {a : Driver μ} (p : x.ProbeExit a U K C₂ r.list)
open Correction.Dyadic.Tests



private theorem tiny {L p Γ B u : ℝ} (hL : 100 ≤ L) (hp : 0 < p)
    (hb : 0 ≤ B) (hΓ : L^200 ≤ Γ)
    (hu : u * (Γ / (2*p)^2) ≤ 3*L^2*B) :
    3*(2*L^6/p^2*u) ≤ B/L := by
  have h₁ : 1 ≤ L := by linarith only [hL]
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ : 0 < Γ := (by positivity : 0 < L^200).trans_le hΓ
  calc
    _ = 24*L^6/Γ * (u*(Γ/(2*p)^2)) := by field_simp; ring
    _ ≤ 24*L^6/Γ * (3*L^2*B) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 72*L^9*B/(Γ*L) := by field_simp; ring
    _ ≤ Γ*B/(Γ*L) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hb
      calc
        _ ≤ L*L^9 := mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
        _ = L^10 := by ring
        _ ≤ Γ := (pow_le_pow_right₀ h₁ (by norm_num : 10 ≤ 200)).trans hΓ
    _ = _ := by field_simp



def failedFrame :=
  r.live.filter (fun i => x.input.l2 x.U i < (s.d.v i ⬝ᵥ b.dir i)^2/(100*s.d.p))

include p in
theorem frame_cost :
    (r.failedFrame.card:ℝ) ≤ s.d.a*s.B' (x.input.D+x.input.Y) x.U := by
  obtain ⟨C,hr,hC⟩ := p.c.rows
  obtain ⟨ψ,hψ,ht,hf⟩ := x.optimal.free_frame
  have ht' := tiny p.c.sc.scale_ge s.d.p_pos (s.q.bn.trans x.optimal.B'_ge) p.c.gamma
    (ht.trans (x.optimal.rho_late hr p.c.card p.c.eq22 p.c.a hC))
  have hsub : r.failedFrame ⊆ b.S := (filter_subset _ _).trans (filter_subset _ _)
  have hi (i : Fin k) (hi : i ∈ r.failedFrame) :
      s.d.p ≤ ∑ j, ψ j*(b.dir i j)^2 := by
    have hlow := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 100) s.d.p_pos)).mp
      (mem_filter.mp hi).2
    have h₁ := hf (b.dir i) (r.ready.support i (hsub hi))
    rw [r.ready.unit i (hsub hi),mul_one] at h₁
    have h₂ := (single_le_sum (f:=fun j => (s.d.v j ⬝ᵥ b.dir i)^2/x.input.l2 x.U j)
      (fun j _ => div_nonneg (sq_nonneg _) (x.optimal.l2_pos j).le) (mem_univ i)).trans h₁
    have h₃ : 100*s.d.p < (s.d.v i ⬝ᵥ b.dir i)^2/x.input.l2 x.U i :=
      (lt_div_iff₀ (x.optimal.l2_pos i)).mpr (by rwa [mul_comm])
    linarith only [h₂,h₃,s.d.p_pos]
  have ht₁ := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul,sum_comm] at ht₁
  have ht₂ := sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hsub
      (f:=fun i => (b.dir i j)^2) (fun _ _ _ => sq_nonneg _)).trans (r.ready.column j)) (hψ j)
  simp only [← mul_sum,← sum_mul] at ht₂ ht₁
  have hp := s.d.p_pos
  have hcard : (r.failedFrame.card:ℝ) ≤ 3*(2*s.d.L^6/s.d.p^2*∑ i, ψ i) := by
    have haux := ht₁.trans ht₂
    field_simp at haux ⊢
    linarith only [haux, mul_nonneg (Nat.cast_nonneg r.failedFrame.card) (sq_nonneg s.d.p)]
  refine (hcard.trans ht').trans ?_
  simpa only [div_mul_eq_mul_div,one_mul] using!
    mul_le_mul_of_nonneg_right h.lower (s.q.bn.trans x.optimal.B'_ge)

end Chosen.Visit
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §14. The second stopping test in (72) by the tangent remainder -/
noncomputable section
namespace Slicing.Paper.Follow
open Real Slicing.Frame
variable {T ν Δ q : ℝ} {ℓ : ℕ}

theorem delta_sq (hT : 0 < T) (hℓ : ℓ < span ν) :
    height ν ℓ ≤ 10^16*(delta T ν ℓ)^2 := by
  have hh := height_pos ν ℓ
  have hb : height ν ℓ ≤ ((height ν ℓ)^(1/4:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hh.le]
    exact Real.self_le_rpow_of_le_one hh.le ((height_half hℓ).trans (by norm_num)) (by norm_num)
  have h₁ : (height ν ℓ)^(1/4:ℝ) ≤ 10^8*delta T ν ℓ := by
    unfold delta
    linarith only [show 0 ≤ 1/10^8/T by positivity]
  exact hb.trans ((pow_le_pow_left₀ (by positivity) h₁ 2).trans_eq (by ring))

theorem tangent_sqrt (hq : 0 < q) : (Real.sqrt q-1)^2 ≤ f₀ q := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq)
  rw [Real.log_sqrt hq.le] at h
  rw [f₀]
  linarith only [h,Real.sq_sqrt hq.le]

theorem ratio_small (hq : 0 < q) (hd : 0 ≤ Δ) (hd' : Δ ≤ 1/100)
    (hs : (Real.sqrt q-1)^2 < (Δ/10)^2) : |q⁻¹-1| ≤ Δ := by
  have h₀ := abs_lt.mp ((sq_lt_sq₀ (abs_nonneg (Real.sqrt q-1)) (by positivity : 0 ≤ Δ/10)).mp
    (by simpa only [sq_abs] using hs))
  have hm : 1/2 ≤ q := by
    have hp : 9/10 ≤ Real.sqrt q := by linarith only [h₀.1,hd']
    linarith only [pow_le_pow_left₀ (by norm_num) hp 2,Real.sq_sqrt hq.le]
  have hb := mul_le_mul_of_nonneg_left hm hd
  have h₁ := mul_le_mul_of_nonneg_right h₀.1.le (by positivity : 0 ≤ Real.sqrt q + 1)
  have h₂ := mul_le_mul_of_nonneg_right h₀.2.le (by positivity : 0 ≤ Real.sqrt q + 1)
  have h₃ := mul_le_mul_of_nonneg_left (show Real.sqrt q ≤ 2 by linarith only [h₀.2,hd']) hd
  rw [inv_eq_one_div,div_sub_one hq.ne',abs_div,abs_of_pos hq,div_le_iff₀ hq]
  exact abs_le.mpr (by constructor <;>
    linarith only [h₁,h₂,h₃,Real.sq_sqrt hq.le,hb,hd])

theorem tangent_charge (ht : 100 ≤ T) (hℓ : ℓ < span ν) (hq : 0 < q)
    (hs : ¬ |q⁻¹-1| ≤ delta T ν ℓ) :
    height ν ℓ ≤ 10^18 * min (f₀ q) (1/10) := by
  obtain ⟨hd,hd'⟩ := delta_bounds ht hℓ
  have hfail := le_of_not_gt (mt (ratio_small hq hd hd') hs)
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10^18)]
  exact le_min (by linarith only [delta_sq (by linarith only [ht] : 0 < T) hℓ,
    hfail,tangent_sqrt hq]) (by linarith only [height_half hℓ])

end Slicing.Paper.Follow

namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Follow
open Manuscript (massFree)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r₀ : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r₀} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {b : Profile n k} {ℓ : ℕ}
namespace Chosen.Visit
open MeasureTheory Motion Clip Height.Input
variable {x : Chosen h t hf} (r : x.Visit b ℓ)
  {m : ℕ} {U : Rows n m}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K C₂ : ℝ} {a : Driver μ} (p : x.ProbeExit a U K C₂ r.list)
open Correction.Dyadic.Tests



def failedTangent := r.live.filter fun i =>
  ¬ |x.input.l2 x.U i / u.Zin t x.Y x.input.U i - 1| ≤ Follow.delta s.d.T (b.ν i) ℓ

theorem tangent_cost :
    (∑ i ∈ r.failedTangent, b.h ℓ i) ≤ 10^18*x.tangentRemainder := by
  unfold tangentRemainder
  rw [mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ r.failedTangent) (fun i _ _ => mul_nonneg (by positivity)
    (le_min (f₀_nonneg (x.optimal.ratio_positive i)) (by norm_num))))
  intro i hi
  obtain ⟨hl,hs⟩ := mem_filter.mp hi
  apply tangent_charge (q:=x.input.quotient x.U i) x.input.ht (r.live_length hl) (x.optimal.ratio_positive i)
  rwa [x.quotient_eq,inv_div]

end Chosen.Visit
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §14. Exhausting the stopping possibilities on retained rows -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Follow
open Manuscript (massFree)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r₀ : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r₀} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {b : Profile n k} {ℓ : ℕ}
namespace Chosen.Visit
open MeasureTheory Motion Clip Height.Input
variable {x : Chosen h t hf} (r : x.Visit b ℓ)
  {m : ℕ} {U : Rows n m}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K C₂ : ℝ} {a : Driver μ} (p : x.ProbeExit a U K C₂ r.list)
open Correction.Dyadic.Tests


variable {i : Fin k}

private theorem eps_scale {θ L T N A ε g : ℝ}
    (hl : 100 ≤ L) (ht : 0 < T) (htl : T ≤ L) (hL : L ≤ N)
    (hp : 0 < θ) (hg : g ≠ 0) (ha : A ≤ L)
    (hθ : θ⁻¹ ≤ A*L*T^2) (he : (ε/g)^2 ≤ 1/N^14) :
    ε^2*L^8 ≤ θ/8*g^2 := by
  have hℓ : 1 ≤ L := by linarith only [hl]
  have hℓ' := zero_lt_one.trans_le hℓ
  have hn := hℓ'.trans_le hL
  have hu : θ⁻¹ ≤ L^4 := calc
    θ⁻¹ ≤ A*L*T^2 := hθ
    _ ≤ L*L*T^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hℓ'.le)
      (sq_nonneg _)
    _ ≤ L*L*L^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htl 2) (by positivity)
    _ = L^4 := by ring
  have hv : 8*L^8*θ⁻¹ ≤ N^14 := calc
    _ ≤ L*L^8*L^4 := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hl]) (by positivity))
      hu (by positivity) (by positivity)
    _ = L^13 := by ring
    _ ≤ L^14 := pow_le_pow_right₀ hℓ (by decide)
    _ ≤ N^14 := pow_le_pow_left₀ hℓ'.le hL 14
  have hh : ε^2/g^2 * (8*L^8*θ⁻¹) ≤ 1 := by
    rw [←div_pow]
    exact (mul_le_mul he hv (by positivity) (by positivity)).trans_eq
      (one_div_mul_cancel (by positivity))
  have hgg := sq_pos_of_ne_zero hg
  field_simp at hh ⊢
  linarith only [(div_le_iff₀ hgg).mp hh]

variable {o : OrderData N n k} {F D δ : ℝ} {parts : u.FallParts}

def failedLog (o : OrderData N n k) := (r.live ∩ x.retained o).filter fun i =>
  ¬ u.Zin t x.Y x.input.U i ≤ (1+Follow.delta s.d.T (b.ν i) ℓ)*u.Zout t i

theorem good_of_pass (hf : u.FallBounds parts o D F P.θ δ x.Y)
    (hF : F ≤ L N) (he : s.d.ε = 1/(N:ℝ)^10)
    (hform : r.InputForm) (hi : i ∈ r.live) (hk : i ∈ x.retained o)
    (hn : i ∉ r.failedLog o) (hj : i ∉ r.failedTangent) (hm : i ∉ r.failedFrame) :
    r.Good i := by
  obtain ⟨hd,hd'⟩ := delta_bounds x.input.ht (r.live_length hi)
  have hx : u.prescribedU t x.Y P.θ = x.input.U := u.prescribedU_eq t x.input rfl rfl
  have h₀ : u.Zin t x.Y x.input.U i ≤ (1+Follow.delta s.d.T (b.ν i) ℓ)*u.Zout t i :=
    of_not_not (fun hh => hn (mem_filter.mpr ⟨mem_inter.mpr ⟨hi,hk⟩,hh⟩))
  have h₁ : |x.input.l2 x.U i / u.Zin t x.Y x.input.U i - 1| ≤ Follow.delta s.d.T (b.ν i) ℓ :=
    of_not_not (fun hh => hj (mem_filter.mpr ⟨hi,hh⟩))
  have hp : 0 < u.Zin t x.Y x.input.U i := by
    rw [←hx]
    exact u.prescribedZ_pos t x.Y P.theta_pos.le i
  refine ⟨?_,le_of_not_gt (fun h => hm (mem_filter.mpr ⟨hi,h⟩)),?_⟩
  · rcases hform with ⟨_,hz,hv⟩|⟨hz,hv⟩
    · rw [hz,hv]
      exact le_mul_of_one_le_left (H_nn (x.optimal.l2_pos i).le _)
        (by linarith! only [hd])
    rw [hz,hv]
    refine H_ratio hd (hd'.trans (by norm_num)) (u.Zout_pos t (h.pos i)).le hp h₀ h₁ ?_
    have hs := (le_add_of_nonneg_right
      (mul_nonneg P.theta_pos.le (sq_nonneg (s.d.v i ⬝ᵥ t.D)))).trans
      (u.reserve_D t x.Y P.theta_pos.le i)
    rw [hx] at hs
    rw [Zin,l2,offset,Height.Input.μ]
    change quad t.S (s.d.v i) + ((w.g i + s.d.v i ⬝ᵥ (t.D + x.Y))^2 + _ + _) ≤ _
    linarith! only [hs]
  have hl : 100 ≤ L N := s.hL ▸ Scales.large_L (s:=s)
  have hθ : P.θ ≤ 1 := by
    have ha : s.d.a ≤ 1/100 := P.ha'
    linarith! only [ha,h.theta]
  have hg := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp (x.retained_sub _ hk)).1)
  have hs := eps_scale hl s.q.tp (Real.log_le_self (by positivity)) (Real.log_le_self (by positivity))
    P.theta_pos hg hF hf.invθ (u.eps_ratio63 (x.retained_sub _ hk) he)
  have h₂ := u.Zin_lower t x.Y P.theta_pos hθ i
  rw [hx] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp h₁).1 hp.le
  rw [sub_mul,div_mul_cancel₀ _ hp.ne'] at h₃
  rw [s.hL]
  linarith! only [hs,h₂,h₃,mul_le_mul_of_nonneg_right hd' hp.le,hp,
    mul_nonneg P.theta_pos.le (sq_nonneg s.d.ε),
    mul_nonneg P.theta_pos.le (quad_nn t.ok.2.1 (s.d.v i))]

end Chosen.Visit
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §14. The first stopping test in (72), summed over its failures -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Follow
open Manuscript (massFree)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r₀ : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r₀} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {b : Profile n k} {ℓ : ℕ}
namespace Chosen.Visit
open MeasureTheory Motion Clip Height.Input
variable {x : Chosen h t hf} (r : x.Visit b ℓ)
  {m : ℕ} {U : Rows n m}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K C₂ : ℝ} {a : Driver μ} (p : x.ProbeExit a U K C₂ r.list)
open Correction.Dyadic.Tests



private theorem log_scalar {Δ h z e y : ℝ} (hd : 0 ≤ Δ) (hd' : Δ ≤ 1)
    (hh : h ≤ 10^16*Δ^2) (hz : 0 ≤ z) (hs : Δ/2 ≤ z+20*(Δ/1000+e+|y|)) :
    h ≤ 10^21*(z+e^2+y^2) := by
  have h₁ := mul_le_mul_of_nonneg_left hs hd
  have h₂ := mul_le_mul_of_nonneg_right hd' hz
  have h₃ := sq_nonneg (Δ-100*|y|)
  have h₄ := sq_nonneg (Δ-100*e)
  have h₅ := sq_abs y
  linarith only [hh,h₁,h₂,h₃,h₄,h₅,hz,sq_nonneg Δ,sq_nonneg e,sq_nonneg y]

variable {o : OrderData N n k} {Yb : Fin n → ℝ} {e : Fin k → ℝ}

theorem log_cost (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ i, (∑ j, s.d.v i j^2) ≤ 1)
    (hfixed : ∀ j ∈ u.linearRows o ∅, |u.fixedShift o Yb j/w.g j| ≤ 1/4)
    (hr : ∀ j ∈ s.nonfalls w, j ∈ u.ordinary →
      |u.delta j / w.g j| + 1/(N:ℝ)^14 ≤ 1/10^12/T N + e j) :
    (∑ i ∈ r.failedLog o, b.h ℓ i) ≤ 10^21*(x.rowSurplus o Yb +
      (∑ j, e j^2) + ∑ j ∈ s.nonfalls w, (u.fallRatio x.Y j)^2) := by
  have hp (j : Fin k) (hj : j ∈ r.failedLog o) : j ∈ x.retained o :=
    (mem_inter.mp (mem_filter.mp hj).1).2
  have h₀ (j : Fin k) (hj : j ∈ r.failedLog o) :
      b.h ℓ j ≤ 10^21*(x.slack o Yb j + e j^2 +
        if j ∈ s.nonfalls w then (u.fallRatio x.Y j)^2 else 0) := by
    have hl := r.live_length (mem_inter.mp (mem_filter.mp hj).1).1
    obtain ⟨hd,hd'⟩ := delta_bounds x.input.ht hl
    have hb := delta_sq s.T_pos hl
    have hs := x.log_slack he hunit hfixed (hp _ hj) hd (hd'.trans (by norm_num)) (mem_filter.mp hj).2
    have hz := x.slack_nn he hunit hfixed (hp _ hj)
    by_cases hf : j ∈ u.passingFalls
    · rw [ite_eq_left hf] at hs
      have hv : 0 ≤ (if j ∈ s.nonfalls w then (u.fallRatio x.Y j)^2 else 0) := by split <;> positivity
      unfold Profile.h
      linarith! only [hb,hs,hv,sq_nonneg (e j),hz,
        mul_le_mul_of_nonneg_left hd' hd]
    have hn : j ∈ s.nonfalls w := by
      obtain ⟨ho,ho'⟩ := mem_inter.mp (mem_filter.mp (hp _ hj)).1
      exact mem_filter.mpr ⟨ho',fun h' => hf (mem_inter.mpr ⟨mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨ho',(u.mem_ordinary.mp ho).1⟩,h'⟩,ho⟩)⟩
    rw [ite_eq_left hn]
    refine log_scalar hd (hd'.trans (by norm_num)) hb hz ?_
    rw [ite_eq_right hf,diff63] at hs
    have hlow : 1/10^12/T N ≤ Follow.delta s.d.T (b.ν j) ℓ/1000 := by
      have hh := height_pos (b.ν j) ℓ
      rw [Follow.delta,s.hT]
      have ht := s.q.tp
      field_simp
      linarith only [show 0 ≤ (height (b.ν j) ℓ)^(1/4:ℝ)*T N by positivity]
    linarith! only [hs,hlow,hr j hn (x.retained_sub _ (hp _ hj)),
      abs_sub (u.delta j/w.g j) (u.fallRatio x.Y j)]
  have hl := sum_le_sum h₀
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←sum_filter] at hl
  apply hl.trans
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num)
  · exact sum_le_sum_of_subset_of_nonneg (fun i hi => hp i hi) (fun _ hi _ =>
      x.slack_nn he hunit hfixed hi)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2) (fun _ _ _ => sq_nonneg _)

end Chosen.Visit
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §14. Temporary omissions and all stopping tests combined -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Follow
open Manuscript (massFree)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r₀ : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r₀} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {b : Profile n k} {ℓ : ℕ}
namespace Chosen.Visit
open MeasureTheory Motion Clip Height.Input
variable {x : Chosen h t hf} (r : x.Visit b ℓ)
  {m : ℕ} {U : Rows n m}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K C₂ : ℝ} {a : Driver μ} (p : x.ProbeExit a U K C₂ r.list)
open Correction.Dyadic.Tests


variable {o : OrderData N n k} {Yb : Fin n → ℝ} {e : Fin k → ℝ}
    {parts : u.FallParts} {F D δ : ℝ}

private theorem miss (hf : u.FallBounds parts o D F P.θ δ x.Y) :
    ((univ \ x.retained o).card:ℝ) ≤
      u.exceptions.card + (s.d.E.card:ℝ) +
        16*(∑ j ∈ s.nonfalls w, (u.fallRatio x.Y j)^2) + 16*x.outsideSq o := by
  let S := (s.nonfalls w \ o.Bplus).filter (fun i => 1/4 < |(u.test64 t i).1|)
  have hs : univ \ x.retained o ⊆ u.exceptions ∪ s.d.E ∪ x.secondOmissions ∪ S := by
    intro j hj
    have hh := (mem_sdiff.mp hj).2
    by_cases he : j ∈ u.exceptions
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ he))
    have h₁ : j ∈ u.ordinary := mem_sdiff.mpr ⟨mem_univ _,he⟩
    by_cases ho : j ∈ s.q.ordinary
    · have hn : j ∈ s.nonfalls w := mem_filter.mpr ⟨ho,fun hfall =>
        hh (x.falls_retained hf (mem_inter.mpr ⟨mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨ho,(u.mem_ordinary.mp h₁).1⟩,hfall⟩,h₁⟩))⟩
      rcases le_or_gt |u.fallRatio x.Y j| (1/4) with hy|hy
      · have hu : ¬ (j ∈ o.Bplus ∨ |(u.test64 t j).1| ≤ 1/4) := fun hbad =>
          hh (mem_filter.mpr ⟨mem_inter.mpr ⟨h₁,ho⟩,hy,Or.inr hbad⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn,(not_or.mp hu).1⟩,
          not_le.mp (not_or.mp hu).2⟩)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨h₁,hn⟩,hy⟩))
    have he' : j ∈ s.d.E := by rw [s.hE]; exact mem_sdiff.mpr ⟨mem_univ _,ho⟩
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ he'))
  have hcard : ((univ \ x.retained o).card:ℝ) ≤
      u.exceptions.card + (s.d.E.card:ℝ) + x.secondOmissions.card + S.card := by
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add (card_union_le _ _) le_rfl)) le_rfl))
  have hv (U : Finset (Fin k)) (f : Fin k → ℝ)
      (hg : ∀ j ∈ U, 1/4 < |f j|) {V : Finset (Fin k)} (hv : U ⊆ V) :
      (U.card:ℝ) ≤ 16*∑ j ∈ V, (f j)^2 := by
    have hu := sum_le_sum (s:=U) (f:=fun _ => (1:ℝ)) (g:=fun i => 16*(f i)^2) fun i hi => by
      have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) (hg i hi).le 2
      rw [sq_abs] at h₂
      linarith only [h₂]
    rw [sum_const,nsmul_eq_mul,mul_one,←mul_sum] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hv
      (fun _ _ _ => sq_nonneg _)) (by norm_num))
  exact hcard.trans (add_le_add (add_le_add le_rfl (hv x.secondOmissions _
    (fun j hj => (mem_filter.mp hj).2)
    ((filter_subset _ _).trans inter_subset_right))) (hv S (fun i => (u.test64 t i).1)
    (fun i hi => (mem_filter.mp hi).2)
    (filter_subset _ _)))

include p in
theorem stop_cost (hf : u.FallBounds parts o D F P.θ δ x.Y)
    (hF : F ≤ L N) (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ i, (∑ j, s.d.v i j^2) ≤ 1)
    (hfixed : ∀ j ∈ u.linearRows o ∅, |u.fixedShift o Yb j/w.g j| ≤ 1/4)
    (hr : ∀ j ∈ s.nonfalls w, j ∈ u.ordinary →
      |u.delta j / w.g j| + 1/(N:ℝ)^14 ≤ 1/10^12/T N + e j)
    (hform : r.InputForm) :
    (∑ i ∈ r.stop, b.h ℓ i) ≤
      u.exceptions.card + (s.d.E.card:ℝ) +
        16*(∑ j ∈ s.nonfalls w, (u.fallRatio x.Y j)^2) + 16*x.outsideSq o +
      10^21*(x.rowSurplus o Yb + (∑ j, e j^2) +
        ∑ j ∈ s.nonfalls w, (u.fallRatio x.Y j)^2) +
      10^18*x.tangentRemainder + s.d.a*s.B' (x.input.D+x.input.Y) x.U := by
  have hs : r.stop ⊆ (r.live \ x.retained o) ∪ r.failedLog o ∪ r.failedTangent ∪ r.failedFrame := by
    intro i hi
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hi
    by_contra hh
    simp only [mem_union,mem_sdiff,hl,true_and,not_or,not_not] at hh
    exact hn (mem_filter.mpr ⟨hl,r.good_of_pass hf hF he hform hl hh.1.1.1 hh.1.1.2 hh.1.2 hh.2⟩)
  have hu (U V : Finset (Fin k)) :
      (∑ i ∈ U ∪ V, b.h ℓ i) ≤ (∑ i ∈ U, b.h ℓ i) + ∑ i ∈ V, b.h ℓ i := by
    rw [←sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => (height_pos _ _).le)
  have hc (U : Finset (Fin k)) (hU : U ⊆ r.live) : (∑ i ∈ U, b.h ℓ i) ≤ U.card := by
    have hh := sum_le_sum (s:=U) (f:=b.h ℓ) (g:=fun _ => (1:ℝ)) (fun i hi =>
      (height_half (r.live_length (hU hi))).trans (by norm_num))
    simpa using hh
  have hm := (hc (r.live \ x.retained o) sdiff_subset).trans ((Nat.cast_le.mpr
    (card_le_card (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)))).trans (miss hf))
  have hfr := (hc _ (filter_subset _ _)).trans (r.frame_cost p)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (height_pos _ _).le)).trans ?_
  refine (hu _ _).trans (add_le_add ((hu _ _).trans (add_le_add ((hu _ _).trans
    (add_le_add hm (r.log_cost he hunit hfixed hr))) r.tangent_cost)) hfr)

end Chosen.Visit
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §14. A single fixed multiplier for all the local savings -/
noncomputable section
namespace Slicing.Paper.Follow
open Motion

def price (R : ℝ) := 200*(10^23*(1+R)+8*2100/startFactor)

theorem price_nn {R : ℝ} (hr : 0 ≤ R) : 0 ≤ price R := by
  have := startFactor_pos
  unfold price
  positivity

theorem probe_cost {T L a B G J : ℝ} (ht : 0 < T) (hl : 1 ≤ L) (hl' : T ≤ L)
    (ha : 1/L ≤ a) (hb : 0 ≤ B) (hj : 0 ≤ J) (hg : 5*J ≤ G) :
    2*T^6*((B+J)/L^190)+200*(6*J+B/L^100) ≤ 1000*(a*B+G) := by
  have hp := zero_lt_one.trans_le hl
  have hx : T^6/L^190 ≤ 1/L := by
    rw [div_le_div_iff₀ (by positivity) hp,one_mul]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hl' 6) hp.le).trans ?_
    rw [←pow_succ]
    exact pow_le_pow_right₀ hl (by decide)
  have h₀ := div_le_div_of_nonneg_left hb hp (le_self_pow₀ hl (by decide : (100:ℕ) ≠ 0))
  have h₁ := mul_le_mul_of_nonneg_right hx (add_nonneg hb hj)
  have h₂ := mul_le_mul_of_nonneg_right ha hb
  have h₃ := div_le_self hj hl
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul,add_div] at h₁
  rw [div_mul_eq_mul_div,one_mul] at h₂
  rw [mul_assoc (2:ℝ),← mul_div_assoc]
  linarith only [h₀,h₁,h₂,h₃,hg,hj,div_nonneg hb hp.le]

set_option maxHeartbeats 1500000 in
theorem consume {R B S J X O E H D C P G M Q U F : ℝ}
    (hr : 0 < R) (hb : 0 ≤ B) (hs : 0 ≤ S)
    (hx : 0 ≤ X) (ho : 0 ≤ O) (he : 0 ≤ E) (hh : 0 ≤ H)
    (hd : 0 ≤ D) (hg : 0 ≤ G)
    (ht : B + X + O + E ≤ R*M)
    (hcost : C ≤ 1000*(B+G))
    (hpay : startFactor/(8*2100)*P ≤ G)
    (hstop : J ≤ D + 16*X + 16*O + 10^21*(S+E+X) + 10^18*H + B)
    (hcredit : U + (M+G+H+S)/200 ≤ Q)
    (hf : price R ≤ F) :
    J+P+C+F*U ≤ F*(Q+D) := by
  have ha := startFactor_pos
  have hm : 0 ≤ M := nonneg_of_mul_nonneg_right (le_trans (by positivity) ht) hr
  have hp : P ≤ (8*2100/startFactor)*G := by
    field_simp at hpay ⊢
    linarith only [hpay]
  have hf' := (price_nn hr.le).trans hf
  have hv := mul_le_mul_of_nonneg_right hf (show 0 ≤ (M+G+H+S)/200+D by positivity)
  have hc := mul_le_mul_of_nonneg_left hcredit hf'
  unfold price at hv
  linarith only [hv,hc,ht,hcost,hp,hstop,hs,hg,he,hx,ho,hb,hh,hd,hm,
    mul_nonneg hr.le hg,mul_nonneg hr.le hh,mul_nonneg hr.le hs,mul_nonneg hr.le hd,
    mul_nonneg (by positivity : 0 ≤ 8*2100/startFactor) hm,
    mul_nonneg (by positivity : 0 ≤ 8*2100/startFactor) hh,
    mul_nonneg (by positivity : 0 ≤ 8*2100/startFactor) hs,
    mul_nonneg (by positivity : 0 ≤ 8*2100/startFactor) hd]

end Slicing.Paper.Follow

namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Follow
open Manuscript (massFree)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r₀ : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r₀} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {b : Profile n k} {ℓ : ℕ}
namespace Chosen.Visit
open MeasureTheory Motion Clip Height.Input
variable {x : Chosen h t hf} (r : x.Visit b ℓ)
  {m : ℕ} {U : Rows n m}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K C₂ : ℝ} {a : Driver μ} (p : x.ProbeExit a U K C₂ r.list)
open Correction.Dyadic.Tests


variable {o : OrderData N n k} {Yb : Fin n → ℝ} {e : Fin k → ℝ}
    {parts : u.FallParts} {F D δ R M Q : ℝ}

theorem funded_exit (hf : u.FallBounds parts o D F P.θ δ x.Y)
    (hF : F ≤ L N) (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ i, (∑ j, s.d.v i j^2) ≤ 1)
    (hfixed : ∀ j ∈ u.linearRows o ∅, |u.fixedShift o Yb j/w.g j| ≤ 1/4)
    (hr : ∀ j ∈ s.nonfalls w, j ∈ u.ordinary →
      |u.delta j / w.g j| + 1/(N:ℝ)^14 ≤ 1/10^12/T N + e j)
    (hform : r.InputForm)
    (hb : s.d.a*s.B' (x.input.D+x.input.Y) x.U +
      (∑ j ∈ s.nonfalls w, (u.fallRatio x.Y j)^2) +
      x.outsideSq o + (∑ j, (e j)^2) ≤ R*x.base o D F)
    (hc : p.upperCost + x.credits o D F Yb p.q.gain/200 ≤ Q)
    (hr' : 0 < R) (hm : Follow.price R ≤ M) :
    r.fixedCost + p.costs + M*p.upperCost ≤ M*(Q + (u.exceptions.card + (s.d.E.card:ℝ))) := by
  have hg : 5*p.jump ≤ p.q.gain := (Blocks.count_gain p.q).2
  have ht : s.d.T ≤ s.d.L := by
    rw [s.hT,s.hL]
    exact Real.log_le_self (zero_le_one.trans s.q.hl)
  have hb' : 0 ≤ s.B' (x.input.D+x.input.Y) x.U := s.q.bn.trans x.optimal.B'_ge
  have hpay : startFactor/(8*2100)*(∑ i ∈ r.paying, b.h ℓ i) ≤ p.q.gain := p.pay
  exact Follow.consume hr' (mul_nonneg P.ha.le hb')
    (sum_nonneg fun _ hi => x.slack_nn he hunit hfixed hi)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) x.tangentRemainder_nn (by positivity)
    ((mul_nonneg (by norm_num : (0:ℝ) ≤ 5) p.jump_nonneg).trans hg)
    hb (probe_cost s.T_pos s.d.L_ge ht h.lower hb' p.jump_nonneg hg) hpay
    (r.stop_cost p hf hF he hunit hfixed hr hform) hc hm

end Chosen.Visit
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §§11, 14. Funding the chosen supported test before the upper exit -/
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

  {P : Height.Params s.data}
open Slicing.Frame (f₀)
open Reserved.Data.Choice (weight53)
open MeasureTheory Motion Height.Input
variable {X₀ : Finset (Fin k)} {A₁ R K₀ C₀ C₁ C₂ Λ₀ : ℝ} {i : ℕ}
  {phase : Signing.PhaseTwoAt P Λ₀ i}
  {l : c.signing.Scales P (c.signing.nextData phase.rates)}
  (f : Signing.Selection (l.withLinear o ∅ c.Yb))
  {t : (c.outgoing phase).Test} {ht : t.Free c.signing.J}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {J : ℝ} {dr : Driver ν} {U' : Clip.Rows n (n+1+1+1)}
  {b : Follow.Profile n k} {ℓ : ℕ}
include g in
set_option maxHeartbeats 3000000 in
theorem SignedRaw.funded {U : Semis d z K w r} (hu : SignedRaw U c)
    (hU : Controls d z K w r U) (hsg : Signed P A ε H c)
    (hb : Bounds h v a P X₀ old C A ε H) (p : PaymentReady o a X₀ A)
    (hp : o.p = s.d.p)
    (hout : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2))
    (hpl : o.plateau = true → o.a = 1/T N)

    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1)
    (h22 : w.Eq22)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    {H₀ : ℝ} (pf : Uniform c 200 a.K phase A A₁ R H₀ C₀ C₁ C₂)
    (hy : c.matched z.D 4 K t (f t ht).Y)
    (r₀ : (f t ht).Visit b ℓ)
    (hl : T N^20 ≤ L N) (hc : 1/s.c₁ ≤ T N) (hk : 4*signingConstant+a.K ≤ T N)
    (hr : r₀.InputForm) (M : ℝ)
    (hm : Follow.price (baseRate C s.c₁ r.c₁ a.K) ≤ M) :
    r₀.Funded J C₂ M ((1+1/T N)*t.gap + f.corrections.Cs o z.D C₀ +
      (c.signing.exceptions.card + (s.d.E.card:ℝ))) := by
  intro Ω _ ν _ dr U' ex
  obtain ⟨hi,_,_⟩ := before_counts d z.hd (padded K) (extend o.c) c hsg.stack hsg.before
    hsg.recent (d.padded_A z.hd K) hsg.agree hsg.size le_rfl rfl hsg.ready
  obtain ⟨hfall,_⟩ := selected d z.hd (padded K) (extend o.c) c hsg.stack hy hsg.recent
    (d.padded_A z.hd K) hsg.agree hsg.size le_rfl hsg.tails hi
  have hbase := base_bound (f t ht) hsg.agree p.cover h.late hnum.cp h.price hp hpl hy
    hfall.hA a.K
  have hcost := hu.credits (l:=l) g f hU hsg hb p hp hout hpl he hunit h22 hnum pf hy r₀ ex
  exact r₀.funded_exit ex hfall p.large he hunit hsg.shift
    (fun _ => g.residue_bound c hb.rows hl hc hk) hr hbase hcost (baseRate_pos q.hp.pos) hm


def LocalAt (phase : Signing.PhaseTwoAt P Λ₀ i) (u : Signing s w r) (Yb : Fin n → ℝ)
    (χ : Corrections s w (u.withLinear63 o ∅ Yb (u.nextData phase.rates))) (D C₀ J C₂ M : ℝ) :=
  let d := u.withLinear63 o ∅ Yb (u.nextData phase.rates)
  ∃ h : u.Scales P d, ∃ l : Signing.Selection h,
    χ = l.corrections ∧
    ∀ (t : d.Test) (h : t.Free u.J) {b : Follow.Profile n k} {ℓ : ℕ}
      (r : (l t h).Visit b ℓ), r.InputForm →
      ∀ F : ℝ, M ≤ F → r.Funded J C₂ F (χ.Cs o D C₀ +
        (u.exceptions.card + (s.d.E.card:ℝ)) + (1+1/T N)*t.gap)

include g in
set_option maxHeartbeats 3000000 in
theorem SignedRaw.localAt {U : Semis d z K w r} (hu : SignedRaw U c)
    (hU : Controls d z K w r U) (hsg : Signed P A ε H c)
    (hb : Bounds h v a P X₀ old C A ε H) (p : PaymentReady o a X₀ A)
    (hp : o.p = s.d.p)
    (hout : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2))
    (hpl : o.plateau = true → o.a = 1/T N)

    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1)
    (h22 : w.Eq22)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    {H₀ : ℝ} (pf : Uniform c 200 a.K phase A A₁ R H₀ C₀ C₁ C₂)

    (hl : T N^20 ≤ L N) (hc : 1/s.c₁ ≤ T N) (hk : 4*signingConstant+a.K ≤ T N)
    {u : Signing s w r} {Yb : Fin n → ℝ}
    {χ : Corrections s w (u.withLinear63 o ∅ Yb (u.nextData phase.rates))}
    {ρ : Corrections s w (c.outgoing phase)} (hρ : Matched c phase ρ)
    (hu' : u = c.signing) (hy' : Yb = c.Yb) (heq : HEq χ ρ) :
    LocalAt phase u Yb χ z.D C₀ J C₂ (Follow.price (baseRate C s.c₁ r.c₁ a.K)) := by
  subst u Yb
  obtain ⟨l,f,rfl,hy⟩ := hρ
  have hχ : χ = f.corrections := eq_of_heq heq
  subst χ
  refine ⟨l.withLinear o ∅ c.Yb,f,rfl,?_⟩
  intro t ht b ℓ r₀ hr M hm
  rw [add_comm (_ + _) ((1+1/T N)*t.gap),←add_assoc]
  exact hu.funded (l:=l) g f hU hsg hb p hp hout hpl he hunit h22 hnum pf (hy t ht)
    r₀ hl hc hk hr M hm

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §15. Input energy and covariance at any zero-gap outgoing test -/
noncomputable section
namespace Slicing.Paper.Corrections
open Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {d : LogData n k}

def TestMass (χ : Corrections s w d) (o : OrderData N n k) (D C₀ R : ℝ) :=
  ∀ t : d.Test, t.gap = 0 → s.d.a*s.B' (t.D + χ.Y t) (χ.U t) ≤ R*(200*χ.Cs o D C₀)

end Slicing.Paper.Corrections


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

  {P : Height.Params s.data}
open Slicing.Frame (f₀)
open Reserved.Data.Choice (weight53)
open MeasureTheory Motion Height.Input
variable {X₀ : Finset (Fin k)} {A₁ R K₀ C₀ C₁ C₂ Λ₀ : ℝ} {i : ℕ}
  {phase : Signing.PhaseTwoAt P Λ₀ i}
  {l : c.signing.Scales P (c.signing.nextData phase.rates)}
  (f : Signing.Selection (l.withLinear o ∅ c.Yb))
  {t : (c.outgoing phase).Test} {ht : t.Free c.signing.J}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {J : ℝ} {dr : Driver ν} {U' : Clip.Rows n (n+1+1+1)}
  {b : Follow.Profile n k} {ℓ : ℕ}
include g in
set_option maxHeartbeats 3000000 in
theorem SignedRaw.test_mass {U : Semis d z K w r} (hu : SignedRaw U c)
    (hU : Controls d z K w r U) (hsg : Signed P A ε H c)
    (hb : Bounds h v a P X₀ old C A ε H) (p : PaymentReady o a X₀ A)
    (hp : o.p = s.d.p)
    (hout : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2))
    (hpl : o.plateau = true → o.a = 1/T N)

    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1)
    (h22 : w.Eq22)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    {H₀ : ℝ} (pf : Uniform c 200 a.K phase A A₁ R H₀ C₀ C₁ C₂)

    (hy : ∀ (t : (c.outgoing phase).Test) (ht : t.Free c.signing.J),
      c.matched z.D 4 K t (f t ht).Y)
    {C' : ℝ} (e : s.ExitReady P C' J) (rp : s.PiReady P C')
    (hp' : Driver.phiCoeff C' 8 ≤ C₂) (hτ : Driver.phiCoeff C' 8*s.τ*s.d.T ≤ 1/10000)
    (nz : Nonempty (Fin n)) :
    f.corrections.TestMass o z.D C₀ (baseRate C s.c₁ r.c₁ a.K) := by
  intro v hv
  obtain ⟨hg,_⟩ := v.zero_project c.signing.J l.toNormalized.off
    (c.signing.linear63_trim o ∅ c.Yb) l.a_pos hv
  let t := v.projectTo c.signing.J
  have ht := v.projected_free c.signing.J
  let x := f t ht
  let r₀ := x.beginVisit e
  obtain ⟨Ω,mo,ν,pr,⟨dr⟩⟩ := exists_driver
  obtain ⟨U',⟨ex⟩⟩ := x.probe_exit dr e nz rp r₀.list r₀.prescribed r₀.card hp' hτ
  specialize hy t ht
  obtain ⟨hi,_,_⟩ := before_counts d z.hd (padded K) (extend o.c) c hsg.stack hsg.before
    hsg.recent (d.padded_A z.hd K) hsg.agree hsg.size le_rfl rfl hsg.ready
  obtain ⟨hfall,_⟩ := selected d z.hd (padded K) (extend o.c) c hsg.stack hy hsg.recent
    (d.padded_A z.hd K) hsg.agree hsg.size le_rfl hsg.tails hi
  have hbase := base_bound (f t ht) hsg.agree p.cover h.late hnum.cp h.price hp hpl hy
    hfall.hA a.K
  have hcost := hu.credits (l:=l) g f hU hsg hb p hp hout hpl he hunit h22 hnum pf hy r₀ ex

  rw [show LogData.Test.gap (d:=c.outgoing phase) t = 0 from hg,mul_zero,zero_add] at hcost
  have h₀ : 0 ≤ x.rowSurplus o c.Yb :=
    sum_nonneg (fun _ hj => x.slack_nn he hunit hsg.shift hj)
  have h₁ : 0 ≤ ex.q.gain := ((mul_nonneg (by norm_num : (0:ℝ) ≤ 5)
    ex.jump_nonneg).trans (Blocks.count_gain ex.q).2)
  have h₂ : 0 ≤ ex.upperCost := ex.gap
  have h₃ : x.base o z.D (65*A) ≤ 200*f.corrections.Cs o z.D C₀ := by
    unfold Signing.Chosen.credits at hcost
    linarith! only [hcost,h₀,h₁,h₂,x.tangentRemainder_nn]
  have h₄ : s.d.a*s.B' (x.input.D+x.input.Y) x.U ≤ baseRate C s.c₁ r.c₁ a.K*x.base o z.D (65*A) :=
    (le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
      (le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)))).trans hbase
  have heq : v.D+f.corrections.Y v = x.input.D+x.input.Y := by
    rw [Signing.Selection.corrections]
    dsimp only
    rw [add_sub_cancel]
    rfl
  rw [heq]
  exact h₄.trans (mul_le_mul_of_nonneg_left h₃ (baseRate_pos q.hp.pos).le)


include g in
set_option maxHeartbeats 3000000 in
theorem SignedRaw.both {U : Semis d z K w r} (hu : SignedRaw U c)
    (hU : Controls d z K w r U) (hsg : Signed P A ε H c)
    (hb : Bounds h v a P X₀ old C A ε H) (p : PaymentReady o a X₀ A)
    (hp : o.p = s.d.p)
    (hout : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2))
    (hpl : o.plateau = true → o.a = 1/T N)

    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1)
    (h22 : w.Eq22)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    {H₀ : ℝ} (pf : Uniform c 200 a.K phase A A₁ R H₀ C₀ C₁ C₂)

    {u : Signing s w r} {Yb : Fin n → ℝ}
    {χ : Corrections s w (u.withLinear63 o ∅ Yb (u.nextData phase.rates))}
    {ρ : Corrections s w (c.outgoing phase)} (hρ : Matched c phase ρ)
    (hu' : u = c.signing) (hy' : Yb = c.Yb) (heq : HEq χ ρ) :
    (T N^20 ≤ L N → 1/s.c₁ ≤ T N → 4*signingConstant+a.K ≤ T N →
      LocalAt phase u Yb χ z.D C₀ J C₂ (Follow.price (baseRate C s.c₁ r.c₁ a.K))) ∧
    (∀ C' : ℝ, s.ExitReady P C' J → s.PiReady P C' →
      Driver.phiCoeff C' 8 ≤ C₂ → Driver.phiCoeff C' 8*s.τ*s.d.T ≤ 1/10000 →
      Nonempty (Fin n) → χ.TestMass o z.D C₀ (baseRate C s.c₁ r.c₁ a.K)) := by
  constructor
  · intro hl hc hk
    exact hu.localAt (χ:=χ) (u:=u) (Yb:=Yb) g hU hsg hb p hp hout hpl he hunit h22 hnum
      pf hl hc hk hρ hu' hy' heq
  subst u Yb
  obtain ⟨l,f,rfl,hy⟩ := hρ
  have hχ : χ = f.corrections := eq_of_heq heq
  subst χ
  intro C'
  exact hu.test_mass (l:=l) g f hU hsg hb p hp hout hpl he hunit h22 hnum pf hy (C':=C')

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §14. Applying (73) on a concrete edge of the late induction -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
open Tests.Stage (fixedBand fixedMass)
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ K F : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

set_option maxHeartbeats 3600000 in
theorem edge_data (rates : b.Rates A₁ R K₀ C₀ C₁ C₂)
    (hq : b.Witness y q) :
    (T f.n^20 ≤ L f.n → 1/c₁ ≤ T f.n → 4*signingConstant+b.b.par.K ≤ T f.n →
      (StepIndex.mk b w y q).Local K C₂
        (Follow.price (baseRate (signingWidth C C') c₁ c₁ b.b.par.K))) ∧
    (b.ProbeBounds K C₂ → q.f.TestMass b.p.o z.D C₀
      (baseRate (signingWidth C C') c₁ c₁ b.b.par.K)) := by
  obtain ⟨U,hU,q₀,data,c,g,hsg,hu,ρ,hρ,he,hy,heq⟩ := hq
  obtain ⟨x⟩ := b.across (b.b.nextPrep y.l) rfl
  have hp := rates.fixed
  have hnum := rates.coeff
  have hm : b.s.MassHistory (fixedBand C b.s.c₁) b.i := by rw [b.gap]; exact b.mass
  have history := y.st.history y.l hm hp.large b.life b.time hp.gap hp.activation
  have prices := y.st.prices y.l (b.b.law.price.trans b.s.hp.symm) hnum.Fnn
    (H:=fixedMass C b.s.c₁ b.s.q.M) hp.split hp.rows hp.base hp.small hp.discount
    (by have hh := b.p.prepared; rw [b.b.law.prev] at hh; exact hh) hp.level hp.width hp.threshold
  obtain ⟨i₀,hi,h₀⟩ := q.planned.free
  have hv := fun j => b.b.dense j i₀ hi
  have ho : c.signing.OldError := he ▸ q.old
  have hr : c.signing.RecentError := he ▸ q.recent
  have pf := y.st.uniform prices history y.l hnum g hsg ho hr i₀ (q.active ▸ h₀) hv
  have hw := b.b.law.prev.trans_le (StageState.width C C')
  have hord := JointAcross.order_eq (p:=b.p) (p':=b.b.nextPrep y.l) y.t.price b.P
  have hrows := x.faceRows b.coeff y.st.marked
  have pay := y.st.payment b.p.phase b.p.plateau hord x.next x.birth
  have hprice : b.p.o.p = b.s.d.p := x.price.symm.trans b.s.hp.symm
  have hout (Y : Fin f.n → ℝ) :
      LiftEnergy.rows b.p.o.c (b.p.o.recent \ b.p.o.C) Y ≤
      3*signingWidth C C'*b.p.o.a*b.p.o.p/T f.n^5 * (∑ i, Y i^2) := by
    have haL : 1/L f.n ≤ b.s.d.a := y.t.min.trans_eq y.t.price
    have hpl : b.p.plateau = true → b.s.d.a = 1/T f.n := fun hl =>
      y.st.amount (y.st.plateau.symm.trans hl)
    rw [hord]
    refine (b.p.r.order_out b.p.phase b.p.late _ b.P.ha b.p.plateau haL hpl Y).trans ?_
    let m := b.p.r.order b.p.phase b.s.d.a b.P.ha b.p.plateau
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (by norm_num)) m.ap.le) m.pp.le)
      (pow_nonneg m.tp.le _)) (sum_nonneg fun _ _ => sq_nonneg _)
  have hpl : b.p.o.plateau = true → b.p.o.a = 1/T f.n := by
    rw [hord]
    exact fun hl => y.st.amount (y.st.plateau.symm.trans hl)
  have hnum' : Signing.Coefficients b.s z ε H (65*A) A₁
      (energyCoeff (signingWidth C C') b.s.c₁ y.r.c₁) R K₀ C₀ := by
    rw [y.l.lower]; exact hnum
  have he' := hu.both (J:=K) (χ:=q.f) (u:=q.u) (Yb:=q.Yb) g hU hsg (y.st.bounds hrows)
    pay hprice hout hpl y.st.eps (fun j => (y.st.unit j).le) y.st.h22 hnum' pf hρ he hy heq
  rw [show (b.b.nextPrep y.l).r.c₁ = c₁ from y.l.lower.trans b.gap,
      show (b.b.nextPrep y.l).s.c₁ = c₁ from b.gap] at he'
  refine ⟨he'.1,fun h => ?_⟩
  exact he'.2 C (b.b.exitReady b.birth h.large h.radius)
    (y.piReady h.pi) h.phi h.tau (StepIndex.mk b w y q).nz

theorem edge (rates : b.Rates A₁ R K₀ C₀ C₁ C₂)
    (hl : T f.n^20 ≤ L f.n) (hc : 1/c₁ ≤ T f.n) (hk : 4*signingConstant+b.b.par.K ≤ T f.n)
    (hq : b.Witness y q) :
    (StepIndex.mk b w y q).Local K C₂
      (Follow.price (baseRate (signingWidth C C') c₁ c₁ b.b.par.K)) := by
  exact (edge_data (K:=K) y q rates hq).1 hl hc hk

end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §14. Endpoint bounds for the actual selected signings -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
open Tests.Stage (fixedBand fixedMass)
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ K F : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

def endpointFactor (C C' c₁ K : ℝ) :=
  factor (Follow.price (baseRate (signingWidth C C') c₁ c₁ K))

theorem endpointFactor_nn (hC : 0 < C) : 0 ≤ endpointFactor C C' c₁ K := by
  have hpos := (baseRate_pos (c:=c₁) (e:=c₁) (K:=K)
    (hC.trans_le (StageState.width C C'))).le
  have hx := Follow.price_nn hpos
  unfold endpointFactor factor
  positivity

namespace Prefix
variable (t : Prefix a C₀ b)

include t in
theorem follow_K : b.b.par.K = a.b.par.K := by
  induction t with
  | start => rfl
  | step _ _ _ _ _ ih => exact ih

theorem endpoints (ha : a.s.q.now = a.s.q.lateStart)
    (h : a.ProbeBounds K C₂)
    (rates : a.Rates A₁ R K₀ C₀ C₁ C₂)
    (hc : 1/c₁ ≤ T f.n) (hk : 4*signingConstant+a.b.par.K ≤ T f.n)
    (ht : t.Valid) (hq : b.Witness y q) :
    t.Endpoints y q (endpointFactor C C' c₁ a.b.par.K) := by
  have hpos : 0 < signingWidth C C' := (lt_of_lt_of_le (by norm_num) a.large).trans_le
    (StageState.width C C')
  refine t.endpoints_of_local y q (Follow.price_nn (baseRate_pos hpos).le) ha h ?_ ht hq
  intro b v _ w y q hq
  have e := b.b.exitReady b.birth h.large (v.probeBounds h).radius
  have hl := e.logs
  rw [b.s.hT,b.s.hL] at hl
  rw [←v.follow_K]
  exact edge y q (v.rates rates) hl hc (by rw [v.follow_K]; exact hk) hq

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode

namespace Slicing.Paper.Correction.Dyadic.Fixed.Model
open Slicing.Body (signingConstant signingConstant_pos)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {P : Height.Params s.data} {C c₁ cR c α Cf Ch ε D : ℝ}
    {m : Model C c₁ cR c α Cf Ch ε}

theorem Valid.follow (h : m.Valid D s P) :
    1/c₁ ≤ T N ∧ 4*signingConstant+m.v.K ≤ T N := by
  have h₀ : StageState.slackLimit C m.C' c₁ m.M 1 m.A m.C₀ m.v.K m.v.l₀ m.v.κ ≤ T N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h.size))
  have h₁ : 202*(4*signingConstant+m.v.K+1)/c₁ ≤ T N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans h₀)
  have h₂ := (div_le_iff₀ m.eligible.pos).mp h₁
  have h₃ : c₁ ≤ 1 := by
    linarith only [m.eligible.gap,Real.exp_le_one_iff.mpr (by norm_num : (-10:ℝ) ≤ 0)]
  have hv := m.v.hK
  exact ⟨(div_le_iff₀ m.eligible.pos).mpr
    (by linarith only [h₂,hv,signingConstant_pos]),by
    linarith only [h₂,mul_le_of_le_one_right s.q.tp.le h₃,hv,signingConstant_pos]⟩

end Slicing.Paper.Correction.Dyadic.Fixed.Model
end
end

@[expose] public section

/-! # §15. Counting large score changes by (3) -/
noncomputable section
namespace Slicing.Paper.Corrections
open Finset Matrix Slicing.Frame
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {d : LogData n k} {C : ℝ} (χ : Corrections s w d) (t : d.Test)

def bad (χ : Corrections s w d) (t : d.Test) :=
  s.d.frozenI.filter fun j => |s.d.ell j|/2 ≤ |w.g j| ∧
    16*((w.g j)^2+s.d.ε^2) < χ.sqScore t j

theorem good {j : Fin k} (hf : j ∈ s.d.frozenI) (hg : |s.d.ell j|/2 ≤ |w.g j|)
    (hj : j ∉ χ.bad t) : χ.sqScore t j ≤ 16*((w.g j)^2+s.d.ε^2) :=
  le_of_not_gt fun h => hj (mem_filter.mpr ⟨hf,hg,h⟩)

theorem bad_card (hr : s.q.Rows s.rows s.c₁ C 1) :
    ((χ.bad t).card:ℝ) ≤ C*s.B' (t.D + χ.Y t) (χ.U t) := by
  obtain ⟨Y,hY,hf⟩ := hr.eq3
  let H := t.D + χ.Y t
  let U := χ.U t
  let V := s.q.ordinary \ Y
  have hs : χ.bad t \ Y ⊆ V := by
    intro j hj
    obtain ⟨hb,hy⟩ := mem_sdiff.mp hj
    have hx := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hb).1).1).2
    rw [s.hE] at hx
    exact mem_sdiff.mpr ⟨of_not_not (fun hn => hx (mem_sdiff.mpr ⟨mem_univ _,hn⟩)),hy⟩
  have hi (j : Fin k) (hj : j ∈ χ.bad t \ Y) :
      1 ≤ quad U (s.d.v j)/s.d.ell j^2 + (s.d.v j ⬝ᵥ H / s.d.ell j)^2 := by
    obtain ⟨a,ha,hj'⟩ := mem_biUnion.mp (mem_sdiff.mp (hs hj)).1
    have hl : 0 < |s.d.ell j| := (mul_pos hr.constants.1
      ((hr.eq1 a ha).positive j hj')).trans_le ((hr.eq1 a ha).gap _ hj')
    obtain ⟨hg,hz⟩ := (mem_filter.mp (mem_sdiff.mp hj).1).2
    have hp := pow_le_pow_left₀ (by positivity) hg 2
    rw [div_pow,sq_abs,sq_abs] at hp
    rw [div_pow,←add_div,le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hl))]
    change 16*((w.g j)^2+s.d.ε^2) < (w.g j + s.d.v j ⬝ᵥ H)^2+s.d.ε^2+quad U (s.d.v j) at hz
    linarith only [hp,hz,quad_nn (show U.PosSemidef from χ.psd t) (s.d.v j),
      sq_nonneg (w.g j - s.d.v j ⬝ᵥ H),sq_nonneg (w.g j),sq_nonneg s.d.ε]
  have hj := (sum_le_sum hi).trans (sum_le_sum_of_subset_of_nonneg hs fun j _ _ =>
    add_nonneg (div_nonneg (quad_nn (χ.psd t) _) (sq_nonneg _)) (sq_nonneg _))
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib] at hj
  have hd : (∑ j ∈ V, (s.d.v j ⬝ᵥ H / s.d.ell j)^2) ≤ C*1*s.q.p * ∑ i, H i^2 := by
    simpa only [MaxInput.rows,div_mul_eq_mul_div,← Finset.sum_div,dotProduct] using hf H
  have hu : (∑ j ∈ V, quad U (s.d.v j)/s.d.ell j^2) ≤ C*1*s.q.p*U.trace :=
    hf.quad_bound (χ.psd t)
  have hc : ((χ.bad t).card:ℝ) ≤ (χ.bad t \ Y).card + (Y.card:ℝ) := by
    exact_mod_cast card_le_card_sdiff_add_card (s:=χ.bad t) (t:=Y)
  refine hc.trans ((add_le_add (hj.trans (add_le_add hu hd)) hY).trans_eq ?_)
  rw [MaxInput.B',s.hp]
  unfold H U
  ring

end Slicing.Paper.Corrections
end
end

@[expose] public section

/-! # §15. Zero-gap comparison two steps before a preparation

The trace and displacement can be estimated directly in the units of the
incoming frame. The retained surplus pays for the resulting exceptional
count from this step's correction term alone. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset Tests Reserved LateSign LiftEnergy Preparation
open Slicing.Body (signingConstant)
open Tests.Stage (fixedBand fixedMass)
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ B : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ K F : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

def badFactor (C C' c₁ K : ℝ) :=
  200*C*baseRate (signingWidth C C') c₁ c₁ K

theorem badFactor_pos (hc : 0 < C) : 0 < badFactor C C' c₁ K :=
  mul_pos (mul_pos (by norm_num) hc) (baseRate_pos (hc.trans_le (StageState.width C C')))

namespace StepIndex
variable (j : StepIndex f z Λ₀ C C' A H ε c₁ C₀) (u : j.q.nextInput.d.Test)

def bad := j.q.f.bad u

theorem good_bound {k : Fin f.k} (hf : k ∈ j.node.s.d.frozenI)
    (hg : |j.node.s.d.ell k|/2 ≤ |j.w.g k|) (hk : k ∉ j.bad u) :
    j.q.f.sqScore u k ≤ 16*((j.w.g k)^2+j.node.s.d.ε^2) :=
  j.q.f.good u hf hg hk

set_option maxHeartbeats 1200000 in
theorem bad_bound (rates : j.node.Rates A₁ R K₀ C₀ C₁ C₂)
    (h : j.node.ProbeBounds K C₂) (hv : j.valid) (hu : u.gap = 0) :
    j.node.s.q.p*(j.node.s.d.a*(j.bad u).card) ≤
      badFactor C C' c₁ j.node.b.par.K * (j.node.s.q.p*j.q.f.Cs j.node.p.o z.D C₀) := by
  have ha : 0 < j.node.s.d.a := j.node.P.ha
  have hc := j.node.b.law.rows.constants.2
  have ht := (edge_data j.y j.q rates hv).2 h u hu
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (j.q.f.bad_card u j.node.b.law.rows) ha.le) j.node.s.q.pp.le).trans ?_
  rw [badFactor]
  linarith! only [mul_le_mul_of_nonneg_left ht (mul_pos j.node.s.q.pp hc).le]

end StepIndex
end Slicing.Paper.Correction.Dyadic.LateNode
end
end
