module

public import Slicing.PaperFollowBad

@[expose] public section

/-! # §§13, 15. Scalar potentials for the recent and low lists -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {N n k : ℕ}

def lowDebit (r f : ℝ) := if 1/r ≤ f ∧ f ≤ 1 then 1/f else 0
def lowCredit (r f : ℝ) := if f ≤ 1 then 2*max 0 (r-1/f) else 0

theorem low_law {r : ℝ} (hr : 0 < r) (hl : 0 < L N) :
    UsageLaw N (lowDebit r) (lowCredit r) (2*r) 0 := by
  refine ⟨?_,?_,?_,?_,?_,by positivity,le_rfl⟩
  · intro f hf
    unfold lowDebit
    split <;> positivity
  · intro f _
    unfold lowCredit
    split <;> positivity
  · intro f hf he
    rw [lowDebit,lowCredit,ite_eq_left he]
    split
    next h =>
      have hw : 1/f ≤ r := (one_div_le hr hf).mp h.1
      rw [max_eq_right (sub_nonneg.mpr hw)]
      linarith only [one_div_pos.mpr hf]
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left
      (max_le hr.le (sub_le_self r (one_div_pos.mpr hf).le)) (by norm_num)
  · intro f hf
    simp [lowDebit,lowCredit,not_le.mpr hf]
  intro f hf h
  have hpos := (one_div_pos.mpr (pow_pos hl 80)).trans_le hf
  have he : f ≤ 1 := by linarith only [h,hpos]
  rw [lowDebit,lowCredit,lowCredit,ite_eq_left he,ite_eq_left h]
  split
  next ht =>
    have hw : 1/f ≤ r := (one_div_le hr hpos).mp ht.1
    rw [max_eq_right (sub_nonneg.mpr hw)]
    have hq := le_max_right (0:ℝ) (r-1/(2*f))
    rw [show 1/(2*f) = 1/f/2 by ring] at hq ⊢
    linarith only [hq]
  rw [zero_add]
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left
    (one_div_le_one_div_of_le hpos (by linarith only [hpos] : f ≤ 2*f)) _)) (by norm_num)

def recentCredit (t f : ℝ) := if f ≤ 1 then max 0 (2*Real.log f+160*t) else 0

theorem recent_law (hl : 0 < L N) (ht : 1 ≤ T N) :
    UsageLaw N (fun _ => 1) (recentCredit (T N)) (161*T N) 1 := by
  have ht' := zero_lt_one.trans_le ht
  refine ⟨fun _ _ => zero_le_one,?_,?_,?_,?_,by positivity,zero_le_one⟩
  · intro f _
    unfold recentCredit
    split <;> positivity
  · intro f hf h
    rw [recentCredit,ite_eq_left h]
    have hw : max 0 (2*Real.log f+160*T N) ≤ 160*T N :=
      max_le (by positivity) (by linarith only [Real.log_nonpos hf.le h])
    linarith only [hw,ht]
  · intro f hf
    simp [recentCredit,not_le.mpr hf]
  intro f hf h
  have hpos := (one_div_pos.mpr (pow_pos hl 80)).trans_le hf
  have he : f ≤ 1 := by linarith only [h,hpos]
  have hw := Real.log_le_log (one_div_pos.mpr (pow_pos hl 80)) hf
  rw [one_div,Real.log_inv,Real.log_pow] at hw
  push_cast at hw
  change -(80*T N) ≤ Real.log f at hw
  rw [recentCredit,ite_eq_left he,max_eq_right (by linarith only [hw] :
    0 ≤ 2*Real.log f+160*T N),recentCredit,ite_eq_left h]
  refine le_trans ?_ (le_max_right _ _)
  rw [Real.log_mul (by norm_num) hpos.ne']
  linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]

namespace OrderData
variable (o : OrderData N n k)

theorem low_usage : o.p*o.Alow.card ≤ o.usage (lowDebit (o.M*L N*T N)) := by
  have hs : o.Alow ⊆ o.recent := fun _ hj => (o.mem_Alow.mp hj).1
  have hh := low_law (mul_pos (mul_pos o.mp o.lp) o.tp) o.lp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun j hj _ =>
    mul_nonneg (o.wp j hj).le (hh.spend _ (o.f_pos hj))))
  rw [mul_comm,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro j hj
  obtain ⟨hr,h₁,h₂⟩ := o.mem_Alow.mp hj
  have hs := o.wp j hr
  have hp := o.pp
  rw [lowDebit,ite_eq_left ⟨o.fend_lower.trans h₁,h₂.le.trans (div_le_self zero_le_one o.hl)⟩,f]
  field_simp
  exact le_rfl

end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # §13. The first sum in (76) and the below-B count after (77) -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

namespace Prefix
variable (t : Prefix a C₀ b)

def massBudget := firstBill a + lateFactor C c₁ a.s.q.M C₀*t.pending y

theorem massBudget_nn (hc : 1 ≤ C₀) :
    0 ≤ t.massBudget y := by
  have ht := zero_le_one.trans hc
  have h₁ := a.unitFactor_nn
  have h₂ := t.pending_nn y
  have h₃ : 0 ≤ firstBill a := mul_nonneg a.p.o.ap.le a.p.o.proposedMass_nn
  unfold massBudget lateFactor productFactor
  positivity

theorem recent_eq76 (hc : 1 ≤ C₀) :
    t.total (b.proposal y) (fun u => u.p.o.a*u.p.o.proposedMass) ≤
      162*T f.n*t.massBudget y := by
  have h := t.weighted_usage y (recent_law a.p.o.lp a.p.o.tg) hc
  rw [show Packet.bill (f:=f) (z:=z) (C:=C) (fun _ => 1) =
      (fun u => u.p.o.a*u.p.o.proposedMass) by
    funext u; rw [Packet.bill,OrderData.usage_one]] at h
  exact h.trans_eq (by unfold massBudget; ring)

theorem total_mono_M {g l : Packet f z C → ℝ}
    (h : ∀ u : Packet f z C, u.p.o.M = a.s.q.M → g u ≤ l u) :
    t.total (b.proposal y) g ≤ t.total (b.proposal y) l := by
  induction t with
  | start =>
    rw [total_eq,total_eq,sum_start,sum_start,zero_add,zero_add]
    exact add_le_add (h a.previous a.b.hM) (h _ rfl)
  | @step b t w₀ y' q hp hb ih =>
    rw [total_step,total_step]
    exact add_le_add (ih y') (h _ t.same_M)

theorem low_eq77 (hc : 1 ≤ C₀) :
    t.total (b.proposal y) Packet.lowRows ≤
      L f.n*T f.n*(2*a.s.q.M*t.massBudget y) := by
  have h₀ := mul_pos (mul_pos a.p.o.mp a.p.o.lp) a.p.o.tp
  rw [a.b.hM] at h₀
  have hu := t.weighted_usage y (low_law h₀ a.p.o.lp) hc
  refine le_trans ?_ (hu.trans_eq (by unfold massBudget;ring))
  refine t.total_mono_M y ?_
  intro u he
  unfold Packet.lowRows Packet.bill
  rw [←he,mul_left_comm]
  exact mul_le_mul_of_nonneg_left u.p.o.low_usage u.p.o.ap.le

def budgetFactor (D C c₁ M C₀ : ℝ) := D + lateFactor C c₁ M C₀

theorem massBudget_le {D : ℝ} (hd : 0 ≤ D)
    (he : a.p.s.q.firstMass+a.p.r.charged ≤ T f.n*(D*(a.s.q.p*a.s.q.B))) :
    t.massBudget y ≤ budgetFactor D C c₁ a.s.q.M C₀*t.pending y := by
  have hp : a.s.q.p*a.s.q.B ≤ t.pending y := by
    refine le_trans ?_ (t.Z_le_pending y)
    exact (le_add_of_nonneg_right (mul_nonneg (Real.rpow_pos_of_pos a.p.o.tp _).le
      t.rows_nn)).trans (le_add_of_nonneg_right t.error_nn)
  have hu : firstBill a ≤ D*(a.s.q.p*a.s.q.B) := by
    have h := (a.p.r.proposed_mass_bound a.p.phase a.p.late a.p.pos a.p.plateau).trans he
    refine (mul_le_mul a.p.upper h a.p.o.proposedMass_nn
      (one_div_pos.mpr a.p.o.tp).le).trans_eq ?_
    rw [one_div,inv_mul_cancel_left₀ a.p.o.tp.ne']
  rw [massBudget,budgetFactor,add_mul]
  exact add_le_add (hu.trans (mul_le_mul_of_nonneg_left hp hd)) le_rfl

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Paying the clipped row length by the product of square roots in (6) -/
noncomputable section
namespace Slicing.Paper.OrderData
open Finset
open scoped Classical
variable {N n k : ℕ} {d x τ c : ℝ} {o : OrderData N n k}

theorem omega_nn (h : 0 ≤ d) : 0 ≤ ω N d := by
  unfold ω
  positivity

theorem omega_roots (hl : 1 ≤ L N) (hd : 0 ≤ d) (hx : d ≤ x) :
    ω N d ≤ 2*(Real.sqrt (x/(L N+x))*Real.sqrt (L N*x/(1+L N*x))) := by
  have hp := zero_lt_one.trans_le hl
  have hn := hd.trans hx
  have he := omega_nn (N:=N) hd
  have h₁ := pow_le_pow_left₀ he ((min_le_left _ _).trans hx) 2
  have h₂ := pow_le_pow_left₀ he ((min_le_right _ _).trans (min_le_left _ _)) 2
  rw [Real.sq_sqrt (div_nonneg hd hp.le)] at h₂
  have h₂' := (le_div_iff₀ hp).mp (h₂.trans (div_le_div_of_nonneg_right hx hp.le))
  have h₃ := pow_le_pow_left₀ he ((min_le_right _ _).trans (min_le_right _ _)) 2
  have ha := mul_le_mul_of_nonneg_right h₁ hp.le
  have hb := mul_le_mul_of_nonneg_right h₂' (mul_nonneg hp.le hn)
  have hc' := (mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right
    (sq_nonneg (ω N d)) hl).trans h₂') hn).trans
    ((sq x).symm.trans_le (le_mul_of_one_le_left (sq_nonneg _) hl))
  have hd' := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ L N*x^2 by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    div_mul_div_comm,←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [ha,hb,hc',hd']

theorem omega_phi (hl : 1 ≤ L N) (hd : 0 ≤ d) (hx : d ≤ x) (ht : 0 < τ)
    (h : 1/L N^(9/4:ℝ) ≤ d) :
    ω N d ≤ 2/τ*ϕ (L N) τ x := by
  have hp := zero_lt_one.trans_le hl
  have hu := (div_le_iff₀' (Real.rpow_pos_of_pos hp _)).mp (h.trans hx)
  rw [ϕ,χ_one hu,mul_one]
  exact (omega_roots hl hd hx).trans_eq (by field_simp)

theorem omega_low (hl : 1 ≤ L N) (hc : 1 ≤ c) (hd : 0 ≤ d) (hu : d ≤ c/L N) :
    d ≤ c * ω N d := by
  have hp := zero_lt_one.trans_le hl
  have hc' := zero_lt_one.trans_le hc
  rw [ω,mul_min_of_nonneg _ _ hc'.le,mul_min_of_nonneg _ _ hc'.le,mul_one]
  refine le_min (le_mul_of_one_le_left hd hc)
    (le_min ?_ (hu.trans (div_le_self hc'.le hl)))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),sq d,←mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right hu hd).trans (by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hc (by decide : (2:ℕ) ≠ 0)) hd) hp.le)

theorem cutoff_rate (ht : 1 ≤ T N) (hl : 1 ≤ L N)
    (hs : T N^120 ≤ L N) :
    1/L N^(9/4:ℝ) ≤ 1/L N * (1/(L N*T N^6)) := by
  have hp := zero_lt_one.trans_le hl
  have ht' := zero_lt_one.trans_le ht
  rw [one_div_mul_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hh : T N^6 ≤ L N^(1/4:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hs (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul ht'.le] at h
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le ht (by norm_num :
      ((6:ℕ):ℝ) ≤ ((120:ℕ):ℝ)*(1/4:ℝ))).trans h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hp.le) hp.le).trans_eq ?_
  rw [←mul_assoc,←sq,show (9:ℝ)/4 = 2+1/4 by norm_num,Real.rpow_add hp,Real.rpow_two]

theorem cutoff_row (ha : 1/L N ≤ o.a) (hs : T N^120 ≤ L N) {j} (hj : j ∈ o.C) :
    1/L N^(9/4:ℝ) ≤ o.a*o.f j := by
  have hh : 1/(L N*T N^6) ≤ o.fStar := by
    rw [fStar]
    split
    · exact one_div_le_one_div_of_le o.lp (le_mul_of_one_le_right o.lp.le (one_le_pow₀ o.tg))
    exact le_rfl
  refine (cutoff_rate o.tg o.hl hs).trans ?_
  have ht := o.tp
  have hl := o.lp
  exact mul_le_mul ha (hh.trans (mem_filter.mp hj).2) (by positivity) o.ap.le

end Slicing.Paper.OrderData
end
end

@[expose] public section

/-! # §15. Prepared targets control the penalty argument even on unsuccessful proposals -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) {j : Fin f.k}

theorem proposal_score (j : Fin f.k) : y.r.g j = w.g j := by
  rw [Proposal.g,y.l.move,w.g_eq]; rfl

theorem eps_le_score (hx : j ∉ y.r.X) : b.s.d.ε ≤ |w.g j| := by
  have hN : 1 ≤ (f.n:ℝ) := b.s.q.hl.trans (Real.log_le_self (by positivity))
  have hn := zero_lt_one.trans_le hN
  rw [y.st.eps,← proposal_score y]
  exact (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hN (by decide : 3 ≤ 10))).trans (y.r.floor j hx)

theorem score_ordinary (hx : j ∉ y.r.X) (ho : j ∈ b.s.q.ordinary) :
    |b.s.d.ell j| ≤ 4*b.s.q.mStar*|w.g j| := by
  by_cases hf : |w.g j| < |b.s.d.ell j|/2
  · have ht : j ∈ b.s.q.ordinary ∪ b.e.prot := mem_union_left _ ho
    have hz : w.Z j < b.s.q.mStar :=
      lt_of_not_ge fun h => hx (y.hm (LateMarks.steep_sub b.p.o w b.e y.r
        (mem_filter.mpr ⟨ht,⟨ht,hf⟩,h⟩)))
    have hscore : w.g j = b.s.d.ell j + b.s.d.v j ⬝ᵥ w.Dstar := w.g_eq j
    have hu := abs_add_le (w.g j) (-(b.s.d.v j ⬝ᵥ w.Dstar))
    rw [hscore,add_neg_cancel_right,abs_neg,← hscore] at hu
    have hep := b.s.d.eps_pos
    have hroot : Real.sqrt ((w.g j)^2+b.s.d.ε^2) ≤ 2*|w.g j| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,sq_abs]
      have hh' := pow_le_pow_left₀ hep.le (eps_le_score y hx) 2
      rw [sq_abs] at hh'
      linarith only [hh',sq_nonneg (w.g j)]
    change |b.s.d.v j ⬝ᵥ w.Dstar| / Real.sqrt ((w.g j)^2+b.s.d.ε^2) < b.s.q.mStar at hz
    have hZ := ((div_lt_iff₀ (by positivity)).mp hz).le.trans
      (mul_le_mul_of_nonneg_left hroot (zero_le_one.trans b.s.q.star_ge))
    linarith only [hf,hu,hZ]
  linarith only [not_lt.mp hf,abs_nonneg (w.g j),
    le_mul_of_one_le_left (abs_nonneg (w.g j)) b.s.q.star_ge]

theorem recent_target (hj : j ∈ y.r.recentRows) : |w.g j| ≤ y.r.target j := by
  have hx := (mem_filter.mp hj).1
  rw [←proposal_score y,Proposal.target]
  split
  · exact le_rfl
  next h =>
    rw [ite_eq_right (fun hk => Signing.kept_old_not_recent (mem_sdiff.mpr ⟨hx,h⟩) hk hj)]
    exact le_max_right _ _

def argOmega (w : Move b.s.data) (j : Fin f.k) :=
  1/(b.s.d.p*((w.g j)^2+b.s.d.ε^2))

theorem proposal_argument (hj : j ∈ y.r.recentRows) :
    (b.proposal y).p.o.d j ≤ argOmega (b:=b) w j := by
  have hx := (mem_sdiff.mp (mem_filter.mp hj).1).2
  have he := b.s.d.eps_pos
  have hp := b.s.d.p_pos
  have hε := eps_le_score y hx
  have hh := recent_target y hj
  have ht := (he.trans_le hε).trans_le hh
  have hs : ∑ i, (y.r.preparedRow j i)^2 ≤ 1/y.r.target j^2 := by
    have hl : ∑ i, (y.r.preparedRow j i)^2 ≤ ∑ i, (b.s.d.v j i / y.r.target j)^2 := by
      apply sum_le_sum
      intro i _
      unfold Proposal.preparedRow
      split
      · exact le_rfl
      rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact sq_nonneg _
    refine hl.trans_eq ?_
    simp only [div_pow,← sum_div,b.b.unit j]
  change (∑ i, (y.r.preparedRow j i)^2)/(2*b.s.q.p) ≤ _
  rw [← b.s.hp,argOmega]
  refine (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 2*b.s.d.p)).trans ?_
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h₁ := pow_le_pow_left₀ he.le (hε.trans hh) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at h₂
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hp.le]

theorem frozen_large (hj : j ∈ y.r.recentRows) (ho : j ∉ b.s.d.E)
    (h : 1/L f.n^(9/4:ℝ) ≤ (b.proposal y).p.o.d j) :
    j ∈ b.s.d.frozenI := by
  have hu : j ∈ b.s.q.ordinary := by
    by_contra hn
    apply ho
    rw [b.s.hE]
    exact mem_sdiff.mpr ⟨mem_univ _,hn⟩
  have hx := (mem_sdiff.mp (mem_filter.mp hj).1).2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (score_ordinary y hx hu) 2
  rw [mul_pow,mul_pow,sq_abs,sq_abs] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ b.s.d.p_pos.le
  have h₄ := h.trans (proposal_argument y hj)
  have hl := b.p.o.lp
  have he := b.s.d.eps_pos
  have hp := b.s.d.p_pos
  rw [argOmega,one_div_le_one_div (by positivity) (by positivity)] at h₄
  have hM : 32*b.s.q.mStar^2*L f.n^(9/4:ℝ) ≤ L f.n^5 := by
    rw [← b.s.hL]
    exact y.st.phi_width
  refine (b.s.d.mem_frozenI _).mpr ⟨ho,?_⟩
  rw [b.s.hL]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (sq_nonneg b.s.q.mStar)
  linarith only [h₃,h₅,hM,mul_nonneg (sq_nonneg b.s.q.mStar)
    (mul_nonneg hp.le (sq_nonneg b.s.d.ε)),mul_nonneg hp.le (sq_nonneg (b.s.d.ell j))]

end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. The postplateau omega terms in Q and Dlow -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode.Packet
open Finset OrderData
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {C : ℝ} (u : Packet f z C)

def omegaRows := if u.p.plateau = true then 0 else
  u.p.o.p*((∑ j ∈ u.p.o.B, OrderData.ω f.n (u.p.o.d j))+u.p.o.Dlow)

theorem omega_nn : 0 ≤ u.omegaRows := by
  rw [omegaRows]
  split
  · exact le_rfl
  exact mul_nonneg u.p.o.pp.le (add_nonneg (sum_nonneg fun j _ =>
    OrderData.omega_nn (u.p.o.d_nn j)) u.p.o.Dlow_nn)

theorem omega_cover (hC : 1 ≤ C) (hp : u.p.plateau ≠ true) :
    u.omegaRows ≤ C*u.p.o.p*(∑ j ∈ u.p.o.C, ω f.n (u.p.o.d j)) := by
  have h₁ := u.p.prepared
  rw [u.width] at h₁
  have hb := u.p.o.B_subset_Bplus.trans (u.p.o.Bplus_subset_C u.p.s.q.hm')
  rw [omegaRows,ite_eq_right hp,mul_right_comm C,mul_comm _ u.p.o.p]
  refine mul_le_mul_of_nonneg_left ?_ u.p.o.pp.le
  conv_rhs => rhs; rw [← sum_sdiff hb,add_comm]
  rw [mul_add]
  refine add_le_add (le_mul_of_one_le_left
    (sum_nonneg fun j _ => OrderData.omega_nn (u.p.o.d_nn j)) hC) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hj
  have ho := (mem_filter.mp hr).1
  have hf : u.p.o.f j ≤ 1/L f.n := (lt_of_not_ge fun h => hn (mem_filter.mpr ⟨ho,h⟩)).le
  exact omega_low u.p.o.hl hC (u.p.o.d_nn j)
    ((h₁.row j ho).trans ((mul_le_mul_of_nonneg_left hf h₁.pos.le).trans_eq
      (by rw [mul_one_div])))

theorem omega_first :
    u.omegaRows ≤ C*u.p.o.proposedMass := by
  have h₁ := u.p.prepared
  rw [u.width] at h₁
  have hb := u.p.o.B_subset_Bplus.trans (u.p.o.Bplus_subset_C u.p.s.q.hm')
  rw [omegaRows]
  split
  · exact mul_nonneg h₁.pos.le u.p.o.proposedMass_nn
  rw [proposedMass,mul_left_comm,mul_sum (a:=C)]
  refine mul_le_mul_of_nonneg_left ?_ u.p.o.pp.le
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show u.p.o.C ⊆ u.p.o.recent from filter_subset _ _)
    (fun j hj _ => mul_nonneg h₁.pos.le (u.p.o.f_pos hj).le))
  rw [← sum_sdiff hb,add_comm]
  exact add_le_add (sum_le_sum fun j hj => h₁.row j (mem_filter.mp (mem_sdiff.mp hj).1).1)
    (sum_le_sum fun j hj => (min_le_left _ _).trans (h₁.row j (mem_filter.mp hj).1))

end Slicing.Paper.Correction.Dyadic.LateNode.Packet
end
end

@[expose] public section

/-! # §15. Local postplateau charges, including the last unfinished signing -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset OrderData
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w)

theorem after_plateau_active (h : (b.proposal y).p.plateau ≠ true) : b.s.active := by
  apply b.s.active_time.mpr
  by_contra hn
  apply h
  change decide (b.i+1 ≤ plateauEnd f.n) = true
  apply decide_eq_true
  have ht := b.s.q.tp
  have h₁ : (⌈150*T f.n⌉₊:ℝ) ≤ 150*T f.n+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h₂ : (⌈100*T f.n⌉₊:ℝ) ≤ 100*T f.n+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hh : ⌈150*T f.n⌉₊+⌈100*T f.n⌉₊ ≤ ⌈350*T f.n⌉₊ := by
    have : (⌈150*T f.n⌉₊:ℝ)+(⌈100*T f.n⌉₊:ℝ) ≤ ⌈350*T f.n⌉₊ := by
      linarith only [h₁,h₂,Nat.le_ceil (350*T f.n),b.s.q.ht]
    exact_mod_cast this
  have := b.mass.time
  unfold plateauEnd
  unfold MaxInput.transition oldAge at hn
  omega

def perPhi (b : LateNode f z Λ₀ C C' A H ε c₁) (w : Move b.s.data) (j : Fin f.k) :=
  ϕ (L f.n) b.s.τ (argOmega (b:=b) w j)

theorem perPhi_nn (b : LateNode f z Λ₀ C C' A H ε c₁) (w : Move b.s.data) (j : Fin f.k) :
    0 ≤ b.perPhi w j := by
  have hp := b.s.d.p_pos
  exact (ϕ_bounds b.p.o.lp b.s.ht (by unfold argOmega; positivity)).1

theorem row_omega (ht : 0 < b.s.τ) (j) (hj : j ∈ (b.proposal y).p.o.C) :
    ω f.n ((b.proposal y).p.o.d j) ≤
      (b.proposal y).p.o.a*(b.proposal y).p.o.f j +
        (if j ∈ b.s.d.E then 1 else 0) +
        2/b.s.τ*(if j ∈ b.s.d.frozenI then b.perPhi w j else 0) := by
  let o := (b.proposal y).p.o
  have ho := (mem_filter.mp hj).1
  have ha := mul_nonneg o.ap.le (o.f_pos ho).le
  have h₁ : 0 ≤ (if j ∈ b.s.d.E then (1:ℝ) else 0) := by split <;> norm_num
  have h₂ : 0 ≤ 2/b.s.τ*(if j ∈ b.s.d.frozenI then b.perPhi w j else 0) := by
    split
    · have := b.perPhi_nn w j
      positivity
    · simp
  by_cases hh : 1/L f.n^(9/4:ℝ) ≤ o.d j
  · by_cases he : j ∈ b.s.d.E
    · rw [ite_eq_left he]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans
        ((le_add_of_nonneg_left ha).trans (le_add_of_nonneg_right h₂))
    rw [ite_eq_left (frozen_large y ho he hh)]
    exact (omega_phi o.hl (o.d_nn j) (proposal_argument y ho) ht hh).trans
      (le_add_of_nonneg_left (add_nonneg ha h₁))
  have hf := cutoff_row (b.proposal y).p.lower b.b.law.constants.scale hj
  exact (min_le_left _ _).trans (((le_of_not_ge hh).trans hf).trans
    ((le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂)))

theorem sum_omega (ht : 0 < b.s.τ) (h : (b.proposal y).p.plateau ≠ true) :
    (∑ j ∈ (b.proposal y).p.o.C, ω f.n ((b.proposal y).p.o.d j)) ≤
      (b.proposal y).p.o.a*(∑ j ∈ (b.proposal y).p.o.recent, (b.proposal y).p.o.f j) +
        b.s.d.E.card + 2/b.s.τ*b.s.Phi w.z := by
  have ha := after_plateau_active y h
  have heq : b.s.Phi w.z = ∑ j ∈ b.s.d.frozenI, b.perPhi w j := by
    rw [show w.z = b.s.x+w.Dstar from rfl,b.s.Phi_active ha.1 ha.2,b.s.hL]
    have hg (j) : b.s.rows.g w.Dstar j = w.g j := (w.g_eq j).symm
    simp only [perPhi,argOmega,hg]
  refine (sum_le_sum (row_omega y ht)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,←sum_filter,←sum_filter,
    sum_const,nsmul_eq_mul,mul_one,heq]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (show (b.proposal y).p.o.C ⊆ (b.proposal y).p.o.recent from filter_subset _ _)
      (fun _ hj _ => ((b.proposal y).p.o.f_pos hj).le)) (b.proposal y).p.o.ap.le
  · exact Nat.cast_le.mpr (card_le_card fun j hj => (mem_filter.mp hj).2)
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (fun j hj => (mem_filter.mp hj).2) (fun _ _ _ => b.perPhi_nn w _)) (by positivity)

end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Transfer the clipped lengths to the recent mass and terms of (75)–(76) -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset OrderData
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R cτ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w)

theorem phi_step (b : LateNode f z Λ₀ C C' A H ε c₁) (w : Move b.s.data) :
    b.s.Phi w.z ≤ w.stepTerms := by
  rw [Move.stepTerms]
  exact ((le_add_of_nonneg_left (mul_nonneg b.P.ha.le w.energy_nn)).trans
    (le_add_of_nonneg_right (b.s.Pi_nn b.P.ha.le b.b.law.cp.le _))).trans
      (le_add_of_nonneg_right w.star_nn)

def exCost (b : LateNode f z Λ₀ C C' A H ε c₁) := b.s.q.p*b.s.d.E.card

theorem exCost_nn (b : LateNode f z Λ₀ C C' A H ε c₁) : 0 ≤ b.exCost :=
  mul_nonneg b.s.q.pp.le (Nat.cast_nonneg _)

theorem exCost_marks (h : MarkRates f.n z.D A H ε K) : b.exCost ≤ b.marked y := by
  apply mul_le_mul_of_nonneg_left _ b.s.q.pp.le
  exact le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (b.fail_local w h).1)

def Packet.recentCost (u : Packet f z C) := u.p.o.a*u.p.o.proposedMass

theorem Packet.recentCost_nn (u : Packet f z C) : 0 ≤ u.recentCost :=
  mul_nonneg u.p.o.ap.le u.p.o.proposedMass_nn

theorem omega_move (ht : 0 < cτ) (hτ : 1 ≤ b.s.τ*(cτ*T f.n)) :
    (b.proposal y).omegaRows ≤ C*(b.proposal y).recentCost +
      2*C*b.exCost + 4*C*(cτ*T f.n)*(b.s.q.p*w.stepTerms) := by
  have hC : 1 ≤ C := by linarith only [b.large]
  have hg := zero_lt_one.trans_le hC
  have hp := b.s.q.pp
  have hT := b.p.o.tp
  have he := b.exCost_nn
  have hf := b.phi_step w
  have hu := b.s.Phi_nn w.z
  have hv := hu.trans hf
  have hr := (b.proposal y).recentCost_nn
  by_cases h : (b.proposal y).p.plateau = true
  · rw [Packet.omegaRows,ite_eq_left h]
    positivity
  have hτ' : 0 < b.s.τ := pos_of_mul_pos_left (zero_lt_one.trans_le hτ) (by positivity)
  have hφ : 2/b.s.τ*b.s.Phi w.z ≤ 2*(cτ*T f.n)*w.stepTerms := by
    have hh := (div_le_iff₀' hτ').mpr (show 2 ≤ b.s.τ*(2*(cτ*T f.n)) by
      linarith only [hτ])
    exact mul_le_mul hh hf hu (by positivity)
  refine ((b.proposal y).omega_cover hC h).trans ?_
  have hu' := (sum_omega y hτ' h).trans (add_le_add le_rfl hφ)
  refine (mul_le_mul_of_nonneg_left hu'
    (mul_nonneg hg.le (b.proposal y).p.o.pp.le)).trans_eq ?_
  rw [Packet.recentCost,proposedMass,exCost,
    show (b.proposal y).p.o.p = 2*b.s.q.p from rfl]
  ring

namespace Prefix
variable (t : Prefix a C₀ b)

theorem omega_balance (h : MarkRates f.n z.D A H ε K)
    (ht : 0 < cτ) (hτ : 1 ≤ a.s.τ*(cτ*T f.n)) :
    t.total (b.proposal y) Packet.omegaRows ≤ C*a.p.o.proposedMass +
      C*t.total (b.proposal y) Packet.recentCost +
      2*C*(t.marks+b.exCost) + 4*C*(cτ*T f.n)*(t.movement+b.s.q.p*w.stepTerms) := by
  have hC : 0 ≤ C := by linarith only [a.large]
  induction t with
  | start =>
    rw [total_eq,total_eq,marks,movement,sum_start,sum_start,sum_start,sum_start]
    have hs : a.previous.omegaRows ≤ C*a.p.o.proposedMass := a.previous.omega_first
    linarith only [hs,omega_move y ht hτ,mul_nonneg hC a.previous.recentCost_nn]
  | @step b t w₀ y₀ q hp hb ih =>
    rw [total_step,total_step,show (t.step y₀ q hp hb).marks = t.marks + b.marked y₀ from rfl,
      show (t.step y₀ q hp hb).movement = t.movement + b.s.q.p*w₀.stepTerms from rfl]
    have he : (b.child y₀ q hp hb).s.τ = a.s.τ := t.same_tau
    have ha := omega_move y ht (by rw [he]; exact hτ)
    linarith only [ih y₀,ha,mul_le_mul_of_nonneg_left (exCost_marks y₀ h) hC]

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Sum the postplateau contributions to Q and Dlow on arbitrary valid prefixes -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode.Prefix
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R D M cτ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (t : Prefix a C₀ b)

def omegaFactor (D C c₁ M C₀ K cτ : ℝ) :=
  C*D + 162*C*budgetFactor D C c₁ M C₀ +
    104000*C*K^2*productFactor C₀ + 412*C*cτ*productFactor C₀

theorem omegaFactor_nn (hd : 0 ≤ D) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hc : 1 ≤ C₀) (ht : 0 < cτ) : 0 ≤ omegaFactor D C c₁ M C₀ K cτ := by
  have := zero_le_one.trans hC
  have := zero_le_one.trans hM
  have := zero_le_one.trans hc
  unfold omegaFactor budgetFactor lateFactor unitFactor productFactor
  positivity

theorem omega_sum (h : ClosingRates a C₀ K F G) (v : t.Valid)
    {D cτ : ℝ} (hd : 0 ≤ D)
    (he : a.p.s.q.firstMass+a.p.r.charged ≤ T f.n*(D*(a.s.q.p*a.s.q.B)))
    (ht : 0 < cτ) (hτ : 1 ≤ a.s.τ*(cτ*T f.n)) :
    t.total (b.proposal y) Packet.omegaRows ≤
      T f.n*(omegaFactor D C c₁ a.s.q.M C₀ K cτ*t.pending y) := by
  have hC : 0 < C := by linarith only [a.large]
  have hT := a.p.o.tp
  have hz := t.pending_nn y
  have h₀ : 0 ≤ productFactor C₀ := by
    have := zero_le_one.trans h.base
    unfold productFactor
    positivity
  have hp := (t.product_input h.base).trans (mul_le_mul_of_nonneg_left (t.Z_le_pending y) h₀)
  have ha : a.s.q.p*a.s.q.B ≤ t.pending y := by
    refine le_trans ?_ (t.Z_le_pending y)
    exact (le_add_of_nonneg_right (mul_nonneg (Real.rpow_pos_of_pos a.p.o.tp _).le
      t.rows_nn)).trans (le_add_of_nonneg_right t.error_nn)
  have h₁ := (a.p.r.proposed_mass_bound a.p.phase a.p.late a.p.pos a.p.plateau).trans
    (he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hd) hT.le))
  have h₁' : a.p.o.proposedMass ≤ T f.n*(D*t.pending y) := h₁
  have h₂ : t.total (b.proposal y) Packet.recentCost ≤
      162*T f.n*(budgetFactor D C c₁ a.s.q.M C₀*t.pending y) :=
    (t.recent_eq76 y h.base).trans (mul_le_mul_of_nonneg_left (t.massBudget_le y hd he)
      (by positivity))
  have hec : b.exCost ≤ b.s.q.p*b.potential := by
    rw [exCost,potential]
    refine mul_le_mul_of_nonneg_left ?_ b.s.q.pp.le
    linarith only [Nat.cast_nonneg (α:=ℝ) b.s.d.ed,Nat.cast_nonneg (α:=ℝ) b.s.d.E.card]
  have h₃ := ((add_le_add le_rfl hec).trans (t.marks_bound h.marks v h.base)).trans
    (mul_le_mul_of_nonneg_left (hp.trans (le_mul_of_one_le_left (mul_nonneg h₀ hz) a.p.o.tg))
      (by positivity))
  have h₄ : t.movement+b.s.q.p*w.stepTerms ≤ 103*(productFactor C₀*t.pending y) := by
    linarith only [t.movement_bound,hp,
      mul_le_mul_of_nonneg_left (proposed_step_terms b w) b.s.q.pp.le]
  refine (t.omega_balance y h.marks ht hτ).trans ?_
  unfold omegaFactor
  linarith only [mul_le_mul_of_nonneg_left h₁' hC.le,mul_le_mul_of_nonneg_left h₂ hC.le,
    mul_le_mul_of_nonneg_left h₃ hC.le,
    mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ C*(cτ*T f.n))]

end Slicing.Paper.Correction.Dyadic.LateNode.Prefix
end
end

@[expose] public section

/-! # §15. Higher-level assignments are new and are paid once -/
noncomputable section
namespace Slicing.Paper
open Finset RealMove
open scoped Classical
variable {N n k : ℕ} {ι : Type*}

def OrderData.above (o : OrderData N n k) := o.recent.filter fun j => 1 < o.f j

namespace Proposal
variable {q : Groups N k ι} {x : RowData n k} (r : Proposal q x)
  (hph : r.phaseOne = false) {a : ℝ} (ha : 0 < a) (pl : Bool)

theorem above_count (hl : q.lateStart ≤ q.now+1) :
    (((r.order hph a ha pl).above).card:ℝ) ≤ 17*r.bandK*q.B := by
  let I := (dyadicLevels q.mStar).erase 1
  have hs : (r.order hph a ha pl).above ⊆ I.biUnion r.newRows := by
    intro j hj
    obtain ⟨hr,hf⟩ := mem_filter.mp hj
    have hh : j ∈ r.reassign := by
      by_contra hn
      obtain ⟨i,hi,_,_,_,h⟩ := r.kept_ratio hph ha pl hl hr hn
      linarith only [h,hf]
    rw [← r.new_cover] at hh
    obtain ⟨t,ht,hh⟩ := mem_biUnion.mp hh
    rw [(r.fresh_ratio hph ha pl hh).2] at hf
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨hf.ne',ht⟩,hh⟩
  have hsum : ∑ t ∈ I, 1/t ≤ 17 := by
    refine le_trans ?_ (dyadic_eighths q.star_ge)
    have hn (t) (ht : t ∈ dyadicLevels q.mStar) (_ : t ∉ I) : 0 ≤ 1/t^(1/8:ℝ) :=
      (one_div_pos.mpr (Real.rpow_pos_of_pos
        (zero_lt_one.trans_le (dyadic_bounds q.star_ge ht).1) _)).le
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) hn)
    apply sum_le_sum
    intro t ht
    have he := (dyadic_bounds q.star_ge (mem_erase.mp ht).2).1
    exact one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le he) _)
      (Real.rpow_le_self_of_one_le he (by norm_num))
  have hc : (((r.order hph a ha pl).above).card:ℝ) ≤ ∑ t ∈ I, ((r.newRows t).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  refine (hc.trans (sum_le_sum (fun t ht => r.charge_higher t ht))).trans ?_
  simp_rw [div_eq_mul_one_div (r.bandK*q.B)]
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum
    (mul_nonneg r.bandK_pos.le q.bn)).trans_eq (by ring)

end Proposal
namespace Correction.Dyadic.LateNode
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w)

namespace Packet
variable (u : Packet f z C)
def high := u.p.o.p*u.p.o.above.card
def highWeighted := u.p.o.a*u.high

theorem high_nn : 0 ≤ u.high := mul_nonneg u.p.o.pp.le (Nat.cast_nonneg _)

theorem high_first : u.high ≤ u.p.o.proposedMass := by
  refine mul_le_mul_of_nonneg_left ?_ u.p.o.pp.le
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show u.p.o.above ⊆ u.p.o.recent from
    filter_subset _ _) (fun _ hj _ => (u.p.o.f_pos hj).le))
  simpa only [sum_const,nsmul_eq_mul,mul_one] using (sum_le_sum (s:=u.p.o.above)
    fun _ hj => (mem_filter.mp hj).2.le)
end Packet

def highFactor (C c : ℝ) := 34*max (2*C) (256*C/c^2)

theorem highFactor_nn (b : LateNode f z Λ₀ C C' A H ε c₁) : 0 ≤ highFactor C c₁ := by
  have hc : 0 ≤ C := by linarith only [b.large]
  unfold highFactor
  positivity

theorem high_price : (b.proposal y).high ≤ highFactor C c₁*(b.s.q.p*b.s.q.B) := by
  let p := b.b.nextPrep y.l
  have hm := p.r.above_count p.phase p.pos p.plateau p.late
  have hu := mul_le_mul_of_nonneg_left hm p.o.pp.le
  refine hu.trans_eq ?_
  change 2*b.s.q.p*(17*y.r.bandK*b.s.q.B) = _
  rw [Proposal.bandK,y.l.upper,y.l.lower,b.gap,highFactor]
  ring

theorem high_weighted :
    (b.proposal y).highWeighted ≤ highFactor C c₁ * b.basic w := by
  have ha : (b.proposal y).p.o.a ≤ b.s.d.a := by
    rw [b.b.schedule.amount]
    exact (aTwo_adjacent b.p.o.lp b.p.o.ht b.i).2
  refine (mul_le_mul ha (high_price y) (b.proposal y).high_nn b.P.ha.le).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ b.highFactor_nn
  rw [basic,mul_left_comm b.s.d.a]
  exact mul_le_mul_of_nonneg_left
    (((mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left w.energy_nn).trans (b.V_lower w))
      b.P.ha.le).trans (le_add_of_nonneg_right (b.s.Pi_nn b.P.ha.le b.b.law.cp.le w.z))).trans
        (le_add_of_nonneg_right b.qterm_nn)) b.s.q.pp.le

namespace Prefix
variable (t : Prefix a C₀ b)
theorem high_telescope :
    t.total (b.proposal y) Packet.highWeighted ≤
      firstBill a + highFactor C c₁*(t.basics + b.basic w) := by
  induction t with
  | start =>
    rw [total_eq,basics,sum_start,sum_start,zero_add,zero_add]
    exact add_le_add (mul_le_mul_of_nonneg_left a.previous.high_first a.p.o.ap.le)
      (high_weighted y)
  | @step b t w₀ y' q hp hb ih =>
    rw [total_step,show (t.step y' q hp hb).basics = t.basics + b.basic w₀ from rfl]
    linarith only [ih y',high_weighted y]

theorem total_high_weighted (hc : 1 ≤ C₀) :
    t.total (b.proposal y) Packet.highWeighted ≤ t.massBudget y := by
  refine (t.high_telescope y).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (t.basics_open y hc) a.highFactor_nn).trans ?_
  rw [lateFactor,mul_assoc]
  have hu : highFactor C c₁ ≤ unitFactor C c₁ a.s.q.M := by
    have hs : 0 ≤ max (2*C) (256*C/c₁^2) := by
      have hh : 0 ≤ C := by linarith only [a.large]
      positivity
    rw [highFactor,unitFactor]
    linarith only [le_mul_of_one_le_right hs a.s.q.hm,hs]
  have hb := zero_le_one.trans hc
  have hn := t.pending_nn y
  exact mul_le_mul_of_nonneg_right hu (by unfold productFactor; positivity)

theorem high_telescope_unweighted :
    t.total (b.proposal y) Packet.high ≤
      a.p.o.proposedMass + (t.length+1:ℝ)*(highFactor C c₁*(b.s.q.p*b.s.q.B)) := by
  induction t with
  | start =>
    rw [total_eq,sum_start,zero_add,length,Nat.cast_zero,zero_add,one_mul]
    exact add_le_add a.previous.high_first (high_price y)
  | @step b t w₀ y' q hp hb ih =>
    rw [total_step,length,Nat.cast_succ]
    have hh := mul_le_mul_of_nonneg_left
      (show b.s.q.p*b.s.q.B ≤ (b.child y' q hp hb).s.q.p*(b.child y' q hp hb).s.q.B from
        q.next_product) (mul_nonneg (by positivity : 0 ≤ (t.length:ℝ)+1) a.highFactor_nn)
    linarith only [ih y',hh,high_price y]

theorem high_total (hc : 1 ≤ C₀) :
    t.total (b.proposal y) Packet.high ≤
      L f.n*(firstBill a + 5*highFactor C c₁*productFactor C₀*t.pending y) := by
  have ht : a.p.o.proposedMass ≤ L f.n*firstBill a := by
    have h := (div_le_iff₀' a.p.o.lp).mp a.p.lower
    rw [firstBill,←mul_assoc]
    exact le_mul_of_one_le_left a.p.o.proposedMass_nn h
  have hp := b.s.q.pp
  have hb := b.s.q.bn
  have hn := a.highFactor_nn
  have hw : 0 ≤ productFactor C₀ := by
    have := zero_le_one.trans hc
    unfold productFactor
    positivity
  have hu := (t.product_input hc).trans (mul_le_mul_of_nonneg_left (t.Z_le_pending y) hw)
  have hu' := mul_le_mul_of_nonneg_left hu hn
  refine (t.high_telescope_unweighted y).trans ?_
  refine (add_le_add ht (mul_le_mul t.length_le hu' (by positivity)
    (by have := a.p.o.lp; positivity))).trans_eq ?_
  ring

end Prefix
end Correction.Dyadic.LateNode
end Slicing.Paper
end
end

@[expose] public section

/-! # §15. Equations (13) and (79) on the plateau -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {N n k : ℕ}
namespace OrderData
variable (o : OrderData N n k) {C : ℝ}

theorem sum_high (c : ℝ) :
    (∑ j ∈ o.recent, if j ∈ o.above then c else 0) = o.above.card*c := by
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
    (show o.above ⊆ o.recent from filter_subset _ _),sum_const,nsmul_eq_mul]

theorem sum_root (c u : ℝ) :
    o.p*(∑ j ∈ o.recent, c*o.f j*rootDebit u (o.f j)) = c*o.usage (rootDebit u) := by
  rw [mul_sum,usage,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [←mul_assoc o.p,mul_left_comm o.p c,show o.p*o.f j=o.w j from mul_div_cancel₀ _ o.pp.ne']
  ring

theorem plateau_Q (h : o.Prepared C) (ha : o.a = 1/T N) :
    o.p*o.Q ≤ o.a*o.proposedMass + o.p*o.above.card +
      Real.sqrt C*o.usage (rootDebit (1/L N)) := by
  have hx : o.bStar = 1 := by
    rw [bStar,ha,ite_eq_left]
    exact one_div_lt_one_div_of_lt o.tp (by
      simpa only [pow_one] using pow_lt_pow_right₀
        (by linarith only [o.ht] : 1 < T N) (by decide : (1:ℕ) < 4))
  have hq (j) (hj : j ∈ o.recent) : o.q j ≤
      o.a*o.f j + (if j ∈ o.above then 1 else 0) +
        Real.sqrt C*o.f j*rootDebit (1/L N) (o.f j) := by
    have hn : j ∉ o.middle := by
      intro hh
      obtain ⟨_,_,hd,he⟩ := mem_filter.mp hh
      rw [hx,one_mul] at he
      exact he.not_ge hd
    have hf := o.f_pos hj
    have ha' := o.ap
    have hd : 0 ≤ rootDebit (1/L N) (o.f j) := by unfold rootDebit;split <;> positivity
    have ht : 0 ≤ if j ∈ o.above then (1:ℝ) else 0 := by split <;> norm_num
    have he : 0 ≤ Real.sqrt C*o.f j*rootDebit (1/L N) (o.f j) := by positivity
    rw [q,ite_eq_right hn]
    refine max_le ((le_add_of_nonneg_right ht).trans (le_add_of_nonneg_right he))
      (max_le ?_ (by positivity))
    split
    next hl =>
      by_cases hb : j ∈ o.above
      · rw [ite_eq_left hb]
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans
          ((le_add_of_nonneg_left (mul_nonneg ha'.le hf.le)).trans (le_add_of_nonneg_right he))
      have hf' : o.f j ≤ 1 := le_of_not_gt fun h => hb (mem_filter.mpr ⟨hj,h⟩)
      have hr := o.root_row h hj hf' (one_div_pos.mpr o.lp) hl
      rw [mul_one_div] at hr
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (le_add_of_nonneg_of_le (by positivity) hr)
    positivity
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hq) o.pp.le).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add,o.sum_root,o.sum_high,
    ←mul_sum,proposedMass]
  ring

theorem plateau_J0 (h : o.Prepared C) (ha : o.a = 1/T N)
    (hl : 1/L N ≤ o.a) (hd : ∀ j ∈ o.recent, o.d j ≤ L N^4) :
    o.p*o.J0 ≤ 6*T N*(o.a*(o.p*o.above.card)) +
      (2*Real.sqrt C)*o.usage (rootDebit (1/T N)) := by
  let W j := (if j ∈ o.above then 6*T N*o.a else 0) +
    2*Real.sqrt C*o.f j*rootDebit (1/T N) (o.f j)
  have hn (j) (hj : j ∈ o.recent) : 0 ≤ 2*Real.sqrt C*o.f j*rootDebit (1/T N) (o.f j) := by
    have := o.f_pos hj
    unfold rootDebit
    split <;> positivity
  have hw (j) (hj : j ∈ o.recent) : 0 ≤ W j := by
    have := o.tp
    have := o.ap
    exact add_nonneg (by split <;> positivity) (hn j hj)
  have hb : (o.B.filter fun j => o.a ≤ o.f j) ⊆ o.recent :=
    (filter_subset _ _).trans (filter_subset _ _)
  have hj (j) (hj : j ∈ o.B.filter fun j => o.a ≤ o.f j) :
      o.a*Real.log (1+o.d j/o.a) ≤ W j := by
    unfold W
    by_cases hh : j ∈ o.above
    · rw [ite_eq_left hh]
      exact le_add_of_le_of_nonneg (o.cost_log_row hl (hd _ (hb hj))) (hn j (hb hj))
    rw [ite_eq_right hh,zero_add,←ha]
    exact o.J0_root h (hb hj)
      (le_of_not_gt fun hu => hh (mem_filter.mpr ⟨hb hj,hu⟩)) (mem_filter.mp hj).2
  rw [J0,mul_sum]
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum hj).trans
    (sum_le_sum_of_subset_of_nonneg hb (fun j hh _ => hw j hh))) o.pp.le).trans_eq ?_
  unfold W
  rw [sum_add_distrib,mul_add,o.sum_root,o.sum_high]
  ring
end OrderData

namespace Correction.Dyadic.LateNode.Packet
variable {f : Family} {z : RowWidths f.n} {C : ℝ} (u : Packet f z C)

def plateauRows := if u.p.o.a = 1/T f.n ∧ u.p.plateau = true then
    u.jointRows+u.logRows else 0

theorem plateau_estimate (hc : C ≤ T f.n) :
    u.plateauRows ≤ u.p.o.a*u.p.o.proposedMass + 7*T f.n*u.highWeighted +
      Real.sqrt C*T f.n*bill (rootDebit (1/L f.n)) u +
      2*Real.sqrt C*T f.n*bill (rootDebit (1/T f.n)) u := by
  let o := u.p.o
  have ht := o.tp
  have hl := o.lp
  have ha := o.ap
  have hm := o.proposedMass_nn
  have hh := u.high_nn
  have hr (x : ℝ) (hx : 0 < x) : 0 ≤ o.usage (rootDebit x) :=
    o.usage_nn (root_law hx hl).spend
  have he := hr _ (one_div_pos.mpr hl)
  have hf := hr _ (one_div_pos.mpr ht)
  rw [plateauRows]
  unfold highWeighted bill
  split
  next h =>
    have hp : o.Prepared C := u.width ▸ u.p.prepared
    have hn := (le_self_pow₀ o.tg (by decide : (3:ℕ) ≠ 0)).trans o.log_cube
    have hd (j) (hj : j ∈ o.recent) := o.row_bound hp (hc.trans hn) u.p.s.q.hm'
      (fun _ hx => u.p.r.order_cap u.p.phase u.p.late u.p.a u.p.pos u.p.plateau hx) hj
    have hq := o.plateau_Q hp h.1
    have hj := o.plateau_J0 hp h.1 u.p.lower hd
    change o.p*(o.Q+o.Dlow) + o.p*o.J0 ≤ o.a*o.proposedMass +
      7*T f.n*(o.a*(o.p*o.above.card)) + Real.sqrt C*T f.n*(o.a*o.usage _) +
      2*Real.sqrt C*T f.n*(o.a*o.usage _)
    rw [(o.plateau_low h.2).2,add_zero]
    refine (add_le_add hq hj).trans_eq ?_
    rw [show o.a = 1/T f.n from h.1]
    field_simp
    ring
  change 0 ≤ o.a*o.proposedMass + 7*T f.n*(o.a*u.high) +
    Real.sqrt C*T f.n*(o.a*o.usage (rootDebit (1/L f.n))) +
    2*Real.sqrt C*T f.n*(o.a*o.usage (rootDebit (1/T f.n)))
  positivity

end Correction.Dyadic.LateNode.Packet
end Slicing.Paper
end
end

@[expose] public section

/-! # §15. Summed plateau estimates and all steps with a ≥ T⁻⁴ -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical

namespace OrderData
variable {N n k : ℕ} {C : ℝ} (o : OrderData N n k)

theorem heavy_initial (h : o.Prepared C) (hc : C ≤ T N) (ha : 1/T N^4 ≤ o.a) :
    o.p*o.H ≤ T N^14*(o.a*o.proposedMass) := by
  have ht := o.tp
  have hp := o.pp
  have h₁ := o.ap
  have hr : o.heavy ⊆ o.recent := fun j hj => (mem_filter.mp (mem_filter.mp hj).1).1
  have he (j) (hj : j ∈ o.heavy) : max 1 (o.a/o.q j) ≤ T N^10*o.f j := by
    have hf := o.f_pos (hr hj)
    have hh : 1 ≤ T N^5*o.f j := by
      rcases (mem_filter.mp hj).2 with hh|hh
      · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ o.tg) hh
      have h₂ : 1 ≤ o.bStar := by unfold bStar;split;exact le_rfl;exact o.tg
      have hd := (ha.trans ((le_mul_of_one_le_left o.ap.le h₂).trans hh)).trans
        ((h.row j (hr hj)).trans (mul_le_mul_of_nonneg_right hc hf.le))
      rw [div_le_iff₀ (by positivity)] at hd
      linarith only [hd]
    have hq : o.a/o.q j ≤ T N^5 := by
      rw [div_le_iff₀ (o.q_pos (hr hj))]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (o.af_le_q _) (by positivity))
      linarith only [le_mul_of_one_le_right o.ap.le hh]
    refine (max_le (one_le_pow₀ o.tg) hq).trans ?_
    linarith only [le_mul_of_one_le_right (pow_nonneg ht.le 5) hh]
  have hu : o.H ≤ T N^10*(∑ j ∈ o.recent, o.f j) := by
    rw [mul_sum]
    exact (sum_le_sum he).trans (sum_le_sum_of_subset_of_nonneg hr (fun _ hj _ =>
      mul_nonneg (by positivity) (o.f_pos hj).le))
  have hm : T N^10 ≤ T N^14*o.a := by
    rw [div_le_iff₀' (by positivity)] at ha
    linarith only [le_mul_of_one_le_right (pow_nonneg ht.le 10) ha]
  refine (mul_le_mul_of_nonneg_left hu hp.le).trans ?_
  rw [mul_left_comm,←proposedMass,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hm o.proposedMass_nn

end OrderData

namespace Correction.Dyadic.LateNode
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w)
namespace Packet
variable (u : Packet f z C)

def initialHeavy := if 1/T f.n^4 ≤ u.p.o.a then u.heavyRows else 0

theorem initialHeavy_le (hc : C ≤ T f.n) :
    u.initialHeavy ≤ T f.n^14*(u.p.o.a*u.p.o.proposedMass) := by
  rw [initialHeavy]
  split
  next h =>
    have hu : u.p.o.Prepared C := Eq.mp (congrArg u.p.o.Prepared u.width) u.p.prepared
    exact u.p.o.heavy_initial hu hc h
  have := u.p.o.ap
  have := u.p.o.proposedMass_nn
  positivity
end Packet

namespace Prefix
variable (t : Prefix a C₀ b)

theorem initialHeavy_sum (hc : 1 ≤ C₀) (hs : T f.n^15 ≤ L f.n) :
    t.total (b.proposal y) Packet.initialHeavy ≤
      162*L f.n*t.massBudget y := by
  have hC : C ≤ T f.n := (StageState.width C C').trans b.b.par.hC
  refine (t.total_mono _ (fun u => u.initialHeavy_le hC)).trans ?_
  rw [total_mul]
  refine (mul_le_mul_of_nonneg_left (t.recent_eq76 y hc) (pow_nonneg b.p.o.tp.le 14)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hs (t.massBudget_nn y hc)]

theorem root_sum (hc : 1 ≤ C₀) (u : ℝ) (hu : 0 < u) :
    t.total (b.proposal y) (Packet.bill (rootDebit u)) ≤ 4*t.massBudget y := by
  simpa only [zero_mul,add_zero,massBudget] using
    t.weighted_usage y (root_law hu a.p.o.lp) hc

theorem plateau_sum (hc : 1 ≤ C₀) :
    t.total (b.proposal y) Packet.plateauRows ≤
      (169+12*Real.sqrt C)*T f.n*t.massBudget y := by
  have hC : C ≤ T f.n := (StageState.width C C').trans b.b.par.hC
  have ht := b.p.o.tp
  have hl := b.p.o.lp
  refine (t.total_mono _ (fun u => u.plateau_estimate hC)).trans ?_
  rw [total_add,total_add,total_add,total_mul,total_mul,total_mul]
  refine (add_le_add (add_le_add (add_le_add (t.recent_eq76 y hc)
    (mul_le_mul_of_nonneg_left (t.total_high_weighted y hc) (by positivity)))
    (mul_le_mul_of_nonneg_left (t.root_sum y hc _ (one_div_pos.mpr hl)) (by positivity)))
    (mul_le_mul_of_nonneg_left (t.root_sum y hc _ (one_div_pos.mpr ht))
      (by positivity))).trans_eq ?_
  ring

end Prefix
end Correction.Dyadic.LateNode
end Slicing.Paper
end
end

@[expose] public section

/-! # §15. The first determinant, along equal values of pF -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical

namespace OrderData
variable {N n k : ℕ} (o : OrderData N n k)

def firstLog (i : ℕ) (S : Finset (Fin n)) :=
  listLog (o.firstRows i) (fun j => atPrice (o.c j) o.firstPrice) S

def firstValue (S : Finset (Fin n)) :=
  ∑ i ∈ o.scales, o.p*F i*o.firstLog i S

theorem firstValue_nn (S : Finset (Fin n)) : 0 ≤ o.firstValue S :=
  sum_nonneg fun i _ => mul_nonneg (mul_pos o.pp (F_pos i)).le (listLog_nn _ _ _)

theorem firstDrop_eq (S : Finset (Fin n)) :
    o.Pstar S = o.firstValue univ-o.firstValue S := by
  rw [firstValue,firstValue,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => mul_sub _ _ _

theorem firstValue_bound (hd : ∀ j ∈ o.recent, o.d j ≤ L N^4) :
    o.firstValue univ ≤ 76*T N*o.proposedMass := by
  simpa only [firstDrop_eq,firstValue,firstLog,listLog_empty,mul_zero,sum_const_zero,sub_zero] using
    o.Pstar_diagonal ∅ hd

def shiftCost (S : Finset (Fin n)) : ℕ → ℝ
  | 0 => 0
  | i+1 => o.p*F i*o.firstLog i S

theorem shiftCost_sum (S : Finset (Fin n)) :
    (∑ i ∈ o.scales, o.shiftCost S i) ≤ o.firstValue S := by
  unfold firstValue scales
  rw [sum_range_succ',sum_range_succ,shiftCost,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (mul_pos o.pp (F_pos _)).le (listLog_nn _ _ _))

end OrderData

namespace Correction.Dyadic.LateNode
open OrderData Slicing.Manuscript.MatrixDrop
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ : ℝ}
  {b : LateNode f z Λ₀ C C' A H ε c₁} {w : Move b.s.data} (y : b.b.Bundle w)

theorem Packet.d_bound (u : Packet f z C) (hc : C ≤ T f.n) :
    ∀ j ∈ u.p.o.recent, u.p.o.d j ≤ L f.n^4 := by
  have hp : u.p.o.Prepared C := Eq.mp (congrArg u.p.o.Prepared u.width) u.p.prepared
  have hn := (le_self_pow₀ u.p.o.tg (by decide : (3:ℕ) ≠ 0)).trans u.p.o.log_cube
  exact fun _ hj => u.p.o.row_bound hp (hc.trans hn) u.p.s.q.hm'
    (fun _ hx => u.p.r.order_cap u.p.phase u.p.late u.p.a u.p.pos u.p.plateau hx) hj

set_option maxHeartbeats 1500000 in
theorem first_shift (h : b.p.plateau = (b.proposal y).p.plateau) (i : ℕ) :
    let o := (b.proposal y).p.o
    o.p*F i*o.firstLog i univ ≤ b.p.o.shiftCost b.V.K i +
      o.p*F i*((o.firstRows i ∩ y.r.reassign).card*(19*T f.n)) := by
  intro o
  let D j := atPrice (o.c j) o.firstPrice
  have hc : C ≤ T f.n := (StageState.width C C').trans b.b.par.hC
  have hw : (∑ j ∈ o.firstRows i ∩ y.r.reassign, Real.log (1+normSq (D j))) ≤
      (o.firstRows i ∩ y.r.reassign).card*(19*T f.n) := by
    have hh (j) (hj : j ∈ o.firstRows i ∩ y.r.reassign) :
        Real.log (1+normSq (D j)) ≤ 19*T f.n :=
      o.row_log_bound le_rfl ((b.proposal y).d_bound hc j
        (mem_filter.mp (o.mem_firstRows.mp (mem_inter.mp hj).1).1).1)
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hh
  have hp := (mul_pos o.pp (F_pos i)).le
  cases i with
  | zero =>
    rw [shiftCost,zero_add]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hw) hp
    have he : o.firstRows 0 ∩ y.r.reassign = o.firstRows 0 := by
      refine inter_eq_left.mpr (fun j hj => by_contra fun hn => ?_)
      obtain ⟨h₁,h₂⟩ := o.mem_firstRows.mp hj
      have hf := (continuity y (mem_filter.mp h₁).1 hn).2.2.1
      change 2*o.f j ≤ 1 at hf
      norm_num [F] at h₂
      linarith
    rw [he]
    rw [firstLog,listLog_univ]
    simpa only [zero_add,zeroJ] using featureGram_insert Matrix.PosSemidef.zero (o.firstRows 0) D
  | succ i =>
    let D₀ j := atPrice (b.p.o.c j) b.p.o.firstPrice
    have ht : b.p.o.firstPrice ≤ o.firstPrice := by
      rw [firstPrice,firstPrice,b.b.law.price]
      exact div_le_div_of_nonneg_right (by change b.s.q.p ≤ 2*b.s.q.p;linarith [b.s.q.pp])
        (pow_nonneg o.lp.le _)
    have hu : o.firstLog (i+1) univ ≤ b.p.o.firstLog i b.V.K +
        ∑ j ∈ o.firstRows (i+1) ∩ y.r.reassign, Real.log (1+normSq (D j)) := by
      refine listLog_contract (b.p.o.firstRows i) (o.firstRows (i+1)) D₀ D b.V.K y.r.F₁ y.r.reassign ?_
      intro j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      obtain ⟨h₁,h₂⟩ := o.mem_firstRows.mp hj
      obtain ⟨hr,he,_,t,h₃,h₄⟩ := continuity y (mem_filter.mp h₁).1 hn
      refine ⟨b.p.o.mem_firstRows.mpr ⟨mem_filter.mpr ⟨hr,?_⟩,?_⟩,
        atPrice_contract b.p.o.firstPrice_pos ht h₃ h₄⟩
      · rw [same_fend y h,he]
        exact (mem_filter.mp h₁).2.trans (by linarith only [o.f_pos (mem_filter.mp h₁).1])
      rw [he]
      rw [F_succ] at h₂
      change F i/2 < 2*o.f j
      linarith only [h₂]
    refine (mul_le_mul_of_nonneg_left (hu.trans (add_le_add le_rfl hw)) hp).trans_eq ?_
    rw [mul_add,shiftCost,F_succ,show o.p = 2*b.p.o.p by rw [b.b.law.price];rfl]
    ring

end Correction.Dyadic.LateNode
end Slicing.Paper
end
end

@[expose] public section

/-! # §15. Equation (80), first determinant summation -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)
open RealMove
theorem fresh_count :
    let o := (b.proposal y).p.o
    o.p*(o.recent ∩ y.r.reassign).card ≤ y.r.Mone+(b.proposal y).high := by
  intro o
  have hs : o.recent ∩ y.r.reassign ⊆ y.r.newRows 1 ∪ o.above := by
    intro j hj
    obtain ⟨hr,hj⟩ := mem_inter.mp hj
    obtain ⟨t,ht,_⟩ := y.r.first_level hj
    rcases eq_or_lt_of_le (dyadic_bounds b.s.q.star_ge (y.r.mem_new.mp ht).2.2.1).1 with he|he
    · exact mem_union_left _ (he.symm ▸ ht)
    exact mem_union_right _ (mem_filter.mpr ⟨hr,
      he.trans_eq (y.r.fresh_ratio y.l.phase (b.proposal y).p.pos (b.proposal y).p.plateau ht).2.symm⟩)
  have hh : ((o.recent ∩ y.r.reassign).card:ℝ) ≤
      (y.r.newRows 1).card+(o.above.card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  exact (mul_le_mul_of_nonneg_left hh o.pp.le).trans_eq (mul_add _ _ _)

theorem fresh_unweighted :
    y.r.Mone ≤ L f.n*unitFactor C c₁ b.s.q.M*b.basic w := by
  have hh : 1 ≤ L f.n*b.s.d.a := by
    rw [←b.b.law.rate]
    exact (div_le_iff₀' b.p.o.lp).mp b.p.lower
  have hm : 0 ≤ y.r.Mone := by unfold Proposal.Mone; have := b.s.q.pp; positivity
  linarith only [le_mul_of_one_le_left hm hh,
    mul_le_mul_of_nonneg_left (birth_bound y).1 b.p.o.lp.le]

theorem first_same (h : b.p.plateau = (b.proposal y).p.plateau) :
    (b.proposal y).p.o.firstValue univ ≤ b.p.o.firstValue b.V.K +
      38*T f.n*(L f.n*unitFactor C c₁ b.s.q.M*b.basic w + (b.proposal y).high) := by
  let o := (b.proposal y).p.o
  have ht := o.tp
  have hx (i) (_ : i ∈ o.scales) :
      o.p*OrderData.F i*o.firstLog i univ ≤ b.p.o.shiftCost b.V.K i +
        OrderData.F i*(19*T f.n*(L f.n*unitFactor C c₁ b.s.q.M*b.basic w + (b.proposal y).high)) := by
    have hh : o.firstRows i ∩ y.r.reassign ⊆ o.recent ∩ y.r.reassign :=
      inter_subset_inter ((filter_subset _ _).trans (filter_subset _ _)) Subset.rfl
    have hu := (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hh))
      o.pp.le).trans ((fresh_count y).trans (add_le_add (fresh_unweighted y) le_rfl))
    have := OrderData.F_pos i
    refine (first_shift y h i).trans (add_le_add le_rfl ?_)
    change o.p*_*(↑(o.firstRows i ∩ y.r.reassign).card*_) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ OrderData.F i*(19*T f.n))]
  refine (sum_le_sum hx).trans ?_
  rw [sum_add_distrib,←sum_mul]
  have hs := b.p.o.shiftCost_sum b.V.K
  rw [same_scales y h] at hs
  refine add_le_add hs ?_
  have := b.unitFactor_nn
  have := b.basic_nn w
  have := (b.proposal y).high_nn
  have := o.lp
  exact (mul_le_mul_of_nonneg_right (OrderData.F_sum o.scales zero_le_one
    (fun i _ => OrderData.F_le_one i)) (by positivity)).trans_eq (by ring)


def Packet.currentMass (u : Packet f z C) := u.p.o.a*u.p.o.proposedMass

theorem Packet.currentMass_nn (u : Packet f z C) :
    0 ≤ u.currentMass := mul_nonneg u.p.o.ap.le u.p.o.proposedMass_nn

theorem first_next :
    (b.proposal y).p.o.firstValue univ ≤ b.p.o.firstValue b.V.K +
      38*T f.n*(L f.n*unitFactor C c₁ b.s.q.M*b.basic w + (b.proposal y).high) +
        80*T f.n^2*(b.proposal y).currentMass := by
  have ht := b.p.o.tp
  by_cases h : b.p.plateau = (b.proposal y).p.plateau
  · exact (first_same y h).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (Packet.currentMass_nn _)))
  have h₁ : b.p.plateau = true := Bool.eq_true_of_not_eq_false
    (fun hh => h (hh.trans (phase_continues y hh).symm))
  have h₂ := b.b.amount (b.b.plateau.symm.trans h₁)
  have h₃ : 19/20*b.s.d.a ≤ (b.proposal y).p.o.a := by
    rw [b.b.schedule.amount]
    exact (aTwo_adjacent b.p.o.lp b.p.o.ht b.i).1
  rw [h₂] at h₃
  have h₄ : 76*T f.n ≤ 80*T f.n^2*(b.proposal y).p.o.a := by
    field_simp at h₃
    linarith only [mul_le_mul_of_nonneg_left h₃ ht.le]
  have := b.unitFactor_nn
  have := b.basic_nn w
  have := (b.proposal y).high_nn
  have := b.p.o.lp
  have := b.p.o.firstValue_nn b.V.K
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [Packet.currentMass,←mul_assoc]
  exact ((b.proposal y).p.o.firstValue_bound ((b.proposal y).d_bound
    ((StageState.width C C').trans b.b.par.hC))).trans
    (mul_le_mul_of_nonneg_right h₄ (b.proposal y).p.o.proposedMass_nn)

namespace Prefix
variable (t : Prefix a C₀ b)

theorem first_telescope :
    t.total (b.proposal y) Packet.firstDrop + (b.proposal y).p.o.firstValue (b.proposal y).v.K ≤
      a.p.o.firstValue univ + 38*T f.n*(L f.n*unitFactor C c₁ a.s.q.M*(t.basics+b.basic w)
        + t.total (b.proposal y) Packet.high) +
        80*T f.n^2*t.total (b.proposal y) Packet.currentMass := by
  induction t with
  | start =>
    rw [total_eq,total_eq,total_eq,basics,sum_start,sum_start,sum_start,sum_start]
    simp only [zero_add,Packet.firstDrop,OrderData.firstDrop_eq]
    have he : a.previous.p.o = a.p.o := rfl
    have hk : a.previous.v.K = a.V.K := rfl
    rw [he,hk]
    have := a.p.o.tp
    linarith only [first_next y,mul_nonneg (by positivity : 0 ≤ 38*T f.n) a.previous.high_nn,
      mul_nonneg (by positivity : 0 ≤ 80*T f.n^2) a.previous.currentMass_nn]
  | @step b t w₀ y' q hp hb ih =>
    have hu := first_next y
    rw [(t.step y' q hp hb).same_M] at hu
    rw [total_step,total_step,total_step,Packet.firstDrop,OrderData.firstDrop_eq]
    rw [show (t.step y' q hp hb).basics = t.basics + b.basic w₀ from rfl]
    rw [show (b.child y' q hp hb).p.o = (b.proposal y').p.o from rfl,
      show (b.child y' q hp hb).V.K = (b.proposal y').v.K from rfl] at hu
    linarith only [ih y',hu]

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Cost of new rows and the first determinant -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)
namespace Prefix
variable (t : Prefix a C₀ b) {D M : ℝ}

def arrivalFactor (D C c₁ M C₀ : ℝ) :=
  budgetFactor D C c₁ M C₀ + 5*highFactor C c₁*productFactor C₀

def firstFactor (D C c₁ M C₀ : ℝ) :=
  13036*budgetFactor D C c₁ M C₀ + 38*arrivalFactor D C c₁ M C₀

theorem budgetFactor_nn (hd : 0 ≤ D) (hC : 1 ≤ C) (hM : 1 ≤ M) (hc : 1 ≤ C₀) :
    0 ≤ budgetFactor D C c₁ M C₀ := by
  have := zero_le_one.trans hC
  have := zero_le_one.trans hM
  have := zero_le_one.trans hc
  unfold budgetFactor lateFactor unitFactor productFactor
  positivity

theorem arrivalFactor_nn (hd : 0 ≤ D) (hC : 1 ≤ C) (hM : 1 ≤ M) (hc : 1 ≤ C₀) :
    0 ≤ arrivalFactor D C c₁ M C₀ := by
  have := zero_le_one.trans hC
  have := zero_le_one.trans hc
  have := budgetFactor_nn (c₁:=c₁) hd hC hM hc
  unfold arrivalFactor highFactor productFactor
  positivity

theorem firstFactor_nn (hd : 0 ≤ D) (hC : 1 ≤ C) (hM : 1 ≤ M) (hc : 1 ≤ C₀) :
    0 ≤ firstFactor D C c₁ M C₀ := by
  have := budgetFactor_nn (c₁:=c₁) hd hC hM hc
  have := arrivalFactor_nn (c₁:=c₁) hd hC hM hc
  unfold firstFactor
  positivity

theorem lateFactor_nn (hc : 1 ≤ C₀) (a : LateNode f z Λ₀ C C' A H ε c₁) :
    0 ≤ lateFactor C c₁ a.s.q.M C₀ := by
  have := zero_le_one.trans hc
  have := a.unitFactor_nn
  unfold lateFactor productFactor
  positivity

theorem firstBill_le (hc : 1 ≤ C₀) : firstBill a ≤ t.massBudget y :=
  le_add_of_nonneg_right (mul_nonneg (lateFactor_nn hc a) (t.pending_nn y))

theorem firstMass_le (hc : 1 ≤ C₀) :
    a.p.o.proposedMass ≤ L f.n*t.massBudget y := by
  have hh := (div_le_iff₀' a.p.o.lp).mp a.p.lower
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (t.firstBill_le y hc) a.p.o.lp.le)
  rw [firstBill,←mul_assoc]
  exact le_mul_of_one_le_left a.p.o.proposedMass_nn hh

theorem arrival_bound (hc : 1 ≤ C₀) (hd : 0 ≤ D)
    (he : a.p.s.q.firstMass+a.p.r.charged ≤ T f.n*(D*(a.s.q.p*a.s.q.B))) :
    L f.n*unitFactor C c₁ a.s.q.M*(t.basics+b.basic w) +
      t.total (b.proposal y) Packet.high ≤
      L f.n*(arrivalFactor D C c₁ a.s.q.M C₀*t.pending y) := by
  have hl := a.p.o.lp
  have hu := mul_le_mul_of_nonneg_left (t.basics_open y hc)
    (mul_nonneg hl.le a.unitFactor_nn)
  have hw := mul_le_mul_of_nonneg_left (t.massBudget_le y hd he) hl.le
  unfold arrivalFactor
  rw [massBudget,lateFactor] at hw
  linarith only [hu,hw,t.high_total y hc]

theorem first_sum (hc : 1 ≤ C₀) (hd : 0 ≤ D)
    (he : a.p.s.q.firstMass+a.p.r.charged ≤ T f.n*(D*(a.s.q.p*a.s.q.B))) :
    t.total (b.proposal y) Packet.firstDrop ≤
      L f.n*T f.n*(firstFactor D C c₁ a.s.q.M C₀*t.pending y) := by
  have ht := a.p.o.tp
  have hl := a.p.o.lp
  have hl' := a.p.o.log_cube
  have hd' := a.p.o.firstValue_bound
    (a.previous.d_bound ((StageState.width C C').trans a.b.par.hC))
  have hm := t.massBudget_le y hd he
  have h₁ := mul_le_mul_of_nonneg_left (t.firstMass_le y hc)
    (by positivity : 0 ≤ 76*T f.n)
  have h₂ := mul_le_mul_of_nonneg_left (t.arrival_bound y hc hd he)
    (by positivity : 0 ≤ 38*T f.n)
  have h₃ := mul_le_mul_of_nonneg_left (t.recent_eq76 y hc)
    (by positivity : 0 ≤ 80*T f.n^2)
  have h₄ := mul_le_mul_of_nonneg_right
    (le_trans hl' (le_mul_of_one_le_right hl.le a.p.o.tg)) (t.massBudget_nn y hc)
  have h₅ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ L f.n*T f.n)
  have hu := t.first_telescope y
  unfold firstFactor
  unfold Packet.currentMass at hu
  linarith only [hu,hd',h₁,h₂,h₃,h₄,h₅,(b.proposal y).p.o.firstValue_nn (b.proposal y).v.K]

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Simultaneous charge for the three postplateau estimates -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
namespace OrderData
variable {N n k : ℕ} (o : OrderData N n k)

def largeRows := o.B.filter fun j => 1/L N ≤ o.d j

def burden (j : Fin k) := min (T N*o.a) (o.d j)
def burdenSum := ∑ j ∈ o.largeRows, o.burden j

theorem burden_nn (j : Fin k) : 0 ≤ o.burden j :=
  le_min (mul_pos o.tp o.ap).le (o.d_nn j)

theorem burdenSum_nn : 0 ≤ o.burdenSum := sum_nonneg fun j _ => o.burden_nn j

theorem Q_burden (hl : 1/L N ≤ o.a) :
    o.Q ≤ o.a*(∑ j ∈ o.recent, o.f j) + (∑ j ∈ o.B, ω N (o.d j)) + o.burdenSum := by
  have hs (j) (hj : j ∈ o.recent) : o.q j ≤ o.a*o.f j +
      (if j ∈ o.B then ω N (o.d j) else 0) +
      (if j ∈ o.largeRows then o.burden j else 0) := by
    have h₁ := mul_nonneg o.ap.le (o.f_pos hj).le
    have h₂ : 0 ≤ if j ∈ o.B then ω N (o.d j) else 0 :=
      by split; exact omega_nn (o.d_nn j); exact le_rfl
    have h₃ : 0 ≤ if j ∈ o.largeRows then o.burden j else 0 :=
      by split; exact o.burden_nn j; exact le_rfl
    rw [q]
    refine max_le (by linarith only [h₂,h₃]) (max_le ?_ ?_)
    · simp only [show j ∈ o.B ↔ 1/L N ≤ o.f j by simp [B,hj] ] at h₂ ⊢
      linarith only [h₁,h₃]
    split
    next hm =>
      obtain ⟨hb,_,hd,hu⟩ := mem_filter.mp hm
      have hx : o.bStar ≤ T N := by unfold bStar;split;exact o.tg;exact le_rfl
      rw [ite_eq_left (show j ∈ o.largeRows from mem_filter.mpr ⟨hb,hl.trans hd⟩),
        burden,min_eq_right (hu.le.trans (mul_le_mul_of_nonneg_right hx o.ap.le))]
      linarith only [h₁,h₂]
    exact add_nonneg (add_nonneg h₁ h₂) h₃
  refine (sum_le_sum hs).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,←sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr (show o.B ⊆ o.recent from filter_subset _ _),
    inter_eq_right.mpr (show o.largeRows ⊆ o.recent from
      (filter_subset _ _).trans (filter_subset _ _)),burdenSum]

theorem log_le_d (j : Fin k) :
    o.a*Real.log (1+o.d j/o.a) ≤ o.d j := by
  have := o.ap
  have := o.d_nn j
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) o.ap.le).trans_eq ?_
  field_simp
  ring

theorem log_burden (hl : 1/L N ≤ o.a) (hd : ∀ j ∈ o.recent, o.d j ≤ L N^4) :
    o.J0 ≤ (∑ j ∈ o.B, ω N (o.d j)) + 6*o.burdenSum := by
  have h (j) (hj : j ∈ o.B) : o.a*Real.log (1+o.d j/o.a) ≤
      ω N (o.d j) + (if j ∈ o.largeRows then 6*o.burden j else 0) := by
    by_cases hm : 1/L N ≤ o.d j
    · rw [ite_eq_left (show j ∈ o.largeRows from mem_filter.mpr ⟨hj,hm⟩)]
      refine le_add_of_nonneg_of_le (omega_nn (o.d_nn j)) ?_
      rw [burden,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 6)]
      exact le_min ((o.cost_log_row hl (hd _ (mem_filter.mp hj).1)).trans_eq (by ring))
        ((o.log_le_d j).trans (by linarith only [o.d_nn j]))
    rw [ite_eq_right (show j ∉ o.largeRows from fun hh => hm (mem_filter.mp hh).2),add_zero]
    exact (o.log_le_d j).trans ((omega_low o.hl le_rfl (o.d_nn j) (not_le.mp hm).le).trans_eq
      (one_mul _))
  rw [J0,mul_sum]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun j _ _ => mul_nonneg o.ap.le (Real.log_nonneg
      (le_add_of_nonneg_right (div_nonneg (o.d_nn j) o.ap.le))))) ?_
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
    (show o.largeRows ⊆ o.B from filter_subset _ _),←mul_sum,burdenSum]

end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # §15. The price of discarding exceptions and falls at two consecutive steps -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset OrderData
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  (b : LateNode f z Λ₀ C C' A H ε c₁) (w : Move b.s.data)

def discarded := univ \ b.s.nonfalls w

theorem fall_quarter {j} (hj : w.fall b.s.q.ordinary j) :
    (1:ℝ)/4 ≤ (∑ i, b.s.rows.v j i / b.s.rows.ell j * w.Dstar i)^2 := by
  have hf : |w.g j| < |b.s.d.ell j|/2 := hj.2
  have he : w.g j = b.s.d.ell j + b.s.d.v j ⬝ᵥ w.Dstar := w.g_eq j
  have h := abs_add_le (w.g j) (-(b.s.d.v j ⬝ᵥ w.Dstar))
  rw [he,add_neg_cancel_right,abs_neg,← he] at h
  have hpos : 0 < |b.s.d.ell j| := by linarith only [hf,abs_nonneg (w.g j)]
  simp only [MaxInput.rows,div_mul_eq_mul_div,← sum_div]
  change (1:ℝ)/4 ≤ ((b.s.d.v j ⬝ᵥ w.Dstar) / b.s.d.ell j)^2
  rw [← sq_abs,abs_div]
  refine le_trans (by norm_num : (1:ℝ)/4 ≤ (1/2)^2) (pow_le_pow_left₀ (by norm_num) ?_ 2)
  exact (le_div_iff₀ hpos).mpr (by linarith only [hf,h])

theorem discard_count : ((b.discarded w).card:ℝ) ≤ (b.s.d.E.card:ℝ) + 4*C*w.V := by
  let S := b.s.q.ordinary.filter (w.fall b.s.q.ordinary)
  have hs : b.discarded w ⊆ b.s.d.E ∪ S := by
    intro j hj
    by_cases h : j ∈ b.s.q.ordinary
    · exact mem_union_right _ (mem_filter.mpr ⟨h,by_contra fun hn =>
        (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨h,hn⟩)⟩)
    rw [b.s.hE]
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have hc : ((b.discarded w).card:ℝ) ≤ b.s.d.E.card + (S.card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  obtain ⟨Y,hY,hf⟩ := b.b.law.rows.eq3
  have hU : S \ Y ⊆ b.s.q.ordinary \ Y :=
    sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have hsum := (sum_le_sum (s:=S \ Y)
    fun _ hj => fall_quarter b w (mem_filter.mp (mem_sdiff.mp hj).1).2).trans
    ((sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sq_nonneg _)).trans (hf w.Dstar))
  rw [sum_const,nsmul_eq_mul,mul_one,mul_assoc C,← b.s.hp] at hsum
  change _ ≤ C*w.E at hsum
  have h : (S.card:ℝ) ≤ ((S \ Y).card:ℝ) + Y.card := by
    exact_mod_cast (card_le_card (show S ⊆ (S \ Y) ∪ Y by
      intro j hj
      exact mem_union.mpr (or_iff_not_imp_right.mpr fun h => mem_sdiff.mpr ⟨hj,h⟩))).trans
      (card_union_le _ _)
  have hC := b.b.law.rows.constants.2.le
  linarith only [h,hc,hY,hsum,mul_le_mul_of_nonneg_left (b.V_lower w) hC,
    mul_nonneg hC b.s.q.bn]

variable {b w} (y : b.b.Bundle w)

theorem discard_cost (h : MarkRates f.n z.D A H ε K) :
    b.s.q.p*b.s.d.a*(b.discarded w).card ≤ 4*C*(b.marked y+b.basic w) := by
  have hp := b.s.q.pp
  have ha : 0 < b.s.d.a := b.P.ha
  have ha' : b.s.d.a ≤ 1 := b.b.law.rate.symm.trans_le
    (b.p.upper.trans (div_le_self zero_le_one b.s.q.tg))
  have he := mul_le_mul_of_nonneg_left (b.discard_count w)
    (mul_nonneg hp.le ha.le)
  have h₁ := (mul_le_of_le_one_left b.exCost_nn ha').trans (exCost_marks y h)
  have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ 4*C by linarith only [b.large])
    (b.exCost_nn.trans (exCost_marks y h))
  have h₃ : b.s.q.p*(b.s.d.a*w.V) ≤ b.basic w :=
    mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (b.s.Pi_nn ha.le b.b.law.cp.le _)).trans
        (le_add_of_nonneg_right b.qterm_nn)) hp.le
  rw [exCost] at h₁
  linarith only [he,h₁,h₂,mul_le_mul_of_nonneg_left h₃ b.b.law.rows.constants.2.le]

theorem amount_after : (b.proposal y).p.o.a ≤ b.s.d.a := by
  rw [b.b.schedule.amount]
  exact (aTwo_adjacent b.p.o.lp b.p.o.ht b.i).2

namespace StepIndex
variable (j : StepIndex f z Λ₀ C C' A H ε c₁ C₀)

def omitted (w : Move b.s.data) := j.node.discarded j.w ∪ b.discarded w

theorem amount (hn : j.next b) : b.s.d.a ≤ j.node.s.d.a := by
  obtain ⟨hp,hb,rfl⟩ := hn
  exact amount_after j.y

theorem omitted_count (y : b.b.Bundle w) (hn : j.next b) (h : MarkRates f.n z.D A H ε K) :
    (b.proposal y).p.o.p*(T f.n*(b.proposal y).p.o.a)*(j.omitted (b:=b) w).card ≤
      20*C*T f.n*(j.node.marked j.y+j.node.basic j.w+b.marked y+b.basic w) := by
  let p := (b.proposal y).p.o
  have hp : p.p = 2*b.s.q.p := rfl
  have hp' : p.p = 4*j.node.s.q.p := by rw [hp,StepIndex.price hn];ring
  have h₁ : p.p*p.a ≤ 4*(j.node.s.q.p*j.node.s.d.a) := by
    rw [hp',mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((amount_after y).trans (j.amount hn)) j.node.s.q.pp.le) (by norm_num)
  have h₂ : p.p*p.a ≤ 2*(b.s.q.p*b.s.d.a) := by
    rw [hp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (amount_after y) b.s.q.pp.le) (by norm_num)
  have h₃ : ((j.omitted (b:=b) w).card:ℝ) ≤
      (j.node.discarded j.w).card + ((b.discarded w).card:ℝ) := by
    exact_mod_cast card_union_le (j.node.discarded j.w) (b.discarded w)
  have hc₁ := discard_cost j.y h
  have hc₂ := discard_cost y h
  have he₁ := (mul_nonneg (mul_nonneg j.node.s.q.pp.le j.node.P.ha.le)
    (Nat.cast_nonneg _)).trans hc₁
  have he₂ := (mul_nonneg (mul_nonneg b.s.q.pp.le b.P.ha.le)
    (Nat.cast_nonneg _)).trans hc₂
  rw [show p.p*(T f.n*p.a) = T f.n*(p.p*p.a) by ring,
    mul_assoc,mul_comm _ (T f.n),mul_assoc (T f.n) (20*C)]
  apply mul_le_mul_of_nonneg_left _ p.tp.le
  linarith only [mul_le_mul_of_nonneg_left h₃ (mul_nonneg p.pp.le p.ap.le),
    mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (j.node.discarded j.w).card : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (b.discarded w).card : (0:ℝ) ≤ _),
    hc₁,hc₂,he₁,he₂]

end StepIndex
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Comparison with the step two price doublings before a large proposal -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode.StepIndex
open Finset Slicing.Manuscript
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {K F G R : ℝ}
  {b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (j : StepIndex f z Λ₀ C C' A H ε c₁ C₀)
  {i : Fin f.k}

theorem success_score (hn : j.next b) (ho : i ∈ b.s.q.ordinary) :
    i ∉ j.y.r.X ∧ 3/4*|j.w.g i| ≤ |b.s.d.ell i| := by
  obtain ⟨hp,hb,rfl⟩ := hn
  have hi : i ∈ j.q.u.ordinary := by
    change i ∈ (j.q.u.groups j.q.advance).live.ordinary at ho
    rw [Groups.live_ordinary,j.q.u.groups_ordinary] at ho
    exact ho
  refine ⟨(j.q.u.mem_ordinary.mp hi).1,(j.q.u.success_gap hi).trans ?_⟩
  have hρ := j.q.cut.alive.1 i
  have hl : j.q.u.ρ i ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)).trans (j.node.b.unit i).le
  change _ ≤ |j.q.u.after i / j.q.u.ρ i|
  rw [abs_div,abs_of_pos hρ]
  exact le_div_self (abs_nonneg _) hρ hl

theorem omitted_gap (hn : j.next b) (hi : i ∉ j.omitted (b:=b) w) :
    |j.node.s.d.ell i|/2 ≤ |j.w.g i| ∧
    j.node.s.q.p*((j.w.g i)^2+j.node.s.d.ε^2) ≤
      128*(b.s.d.p*((w.g i)^2+b.s.d.ε^2)) := by
  have ha : i ∈ j.node.s.nonfalls j.w := by
    by_contra h
    exact hi (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,h⟩))
  have hb : i ∈ b.s.nonfalls w := by
    by_contra h
    exact hi (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,h⟩))
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  refine ⟨le_of_not_gt fun h => ha' ⟨ha,h⟩,?_⟩
  have hw : |b.s.d.ell i|/2 ≤ |w.g i| := le_of_not_gt fun h => hb' ⟨hb,h⟩
  obtain ⟨hx,he⟩ := j.success_score hn hb
  have hε := pow_le_pow_left₀ j.node.s.d.eps_pos.le (eps_le_score j.y hx) 2
  have h₁ : |j.w.g i| ≤ 4*|w.g i| := by linarith only [hw,he,abs_nonneg (w.g i)]
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [mul_pow,sq_abs,sq_abs] at h₂
  rw [sq_abs] at hε
  rw [b.s.hp,StepIndex.price hn]
  have h : (j.w.g i)^2+j.node.s.d.ε^2 ≤ 256*((w.g i)^2+b.s.d.ε^2) := by
    linarith only [hε,h₂,sq_nonneg (w.g i),sq_nonneg b.s.d.ε]
  linarith only [mul_le_mul_of_nonneg_left h j.node.s.q.pp.le]

theorem frozen_pair (hg : |j.node.s.d.ell i|/2 ≤ |j.w.g i|) (ho : i ∈ j.node.s.q.ordinary)
    (hl : 1/L f.n ≤ 128/(j.node.s.q.p*((j.w.g i)^2+j.node.s.d.ε^2))) :
    i ∈ j.node.s.d.frozenI := by
  have hp := j.node.s.q.pp
  have he := j.node.s.d.eps_pos
  rw [div_le_div_iff₀ j.node.p.o.lp (by positivity),one_mul] at hl
  refine (j.node.s.d.mem_frozenI _).mpr ⟨?_,?_⟩
  · rw [j.node.s.hE]
    exact fun h => (mem_sdiff.mp h).2 ho
  rw [j.node.s.hp,j.node.s.hL]
  have h₁ := pow_le_pow_left₀ (by positivity) hg 2
  rw [sq_abs,div_pow,sq_abs] at h₁
  have h₂ : (512:ℝ) ≤ L f.n^4 :=
    le_trans (by norm_num : (512:ℝ) ≤ 100^4)
      (pow_le_pow_left₀ (by norm_num) (j.node.p.o.ht.trans (T_le_L j.node.p.o)) _)
  rw [pow_succ]
  linarith only [hl,mul_le_mul_of_nonneg_left h₁ hp.le,
    mul_nonneg hp.le (sq_nonneg j.node.s.d.ε),mul_le_mul_of_nonneg_right h₂ j.node.p.o.lp.le]

theorem pair (y : b.b.Bundle w) (hn : j.next b) (h : MarkRates f.n z.D A H ε K) :
    ∃ S : Finset (Fin f.k),
      (b.proposal y).p.o.p*(T f.n*(b.proposal y).p.o.a)*S.card ≤
        20*C*T f.n*(j.node.marked j.y+j.node.basic j.w+b.marked y+b.basic w) ∧
      ∀ k ∈ (b.proposal y).p.o.largeRows, k ∉ S → k ∈ j.node.s.d.frozenI ∧
        |j.node.s.d.ell k|/2 ≤ |j.w.g k| ∧
        (b.proposal y).p.o.d k ≤ 128/(j.node.s.q.p*((j.w.g k)^2+j.node.s.d.ε^2)) := by
  refine ⟨_,j.omitted_count y hn h,fun k hk hi => ?_⟩
  obtain ⟨hb,hl⟩ := mem_filter.mp hk
  have hr := (mem_filter.mp hb).1
  obtain ⟨hg,ha⟩ := j.omitted_gap hn hi
  have ho : k ∈ j.node.s.q.ordinary := by
    by_contra hh
    exact hi (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,fun h => hh (mem_filter.mp h).1⟩))
  have hp := b.s.d.p_pos
  have he := b.s.d.eps_pos
  have hp' := j.node.s.q.pp
  have he' := j.node.s.d.eps_pos
  have hd := (proposal_argument y hr).trans (show argOmega (b:=b) w k ≤
      128/(j.node.s.q.p*((j.w.g k)^2+j.node.s.d.ε^2)) by
    rw [argOmega,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact ha)
  exact ⟨j.frozen_pair hg ho (hl.trans hd),hg,hd⟩

end Slicing.Paper.Correction.Dyadic.LateNode.StepIndex
end
end

@[expose] public section

/-! # §15. Payment for large rows at the zero-gap test -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {A₁ R K₀ C₁ C₂ K F G R' K' : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

private theorem threshold {L d ν : ℝ} (hl : 2048 ≤ L) (hd : 1/L ≤ d)
    (hn : d ≤ 2048*ν) : L^(-5/2:ℝ) ≤ ν := by
  have hl' : 0 < L := by linarith
  have hm : 2048*L ≤ L^(5/2:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hl hl'.le).trans ?_
    rw [←sq,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hl]) (by norm_num)
  rw [show (-5/2:ℝ) = -(5/2:ℝ) by ring,Real.rpow_neg hl'.le,←one_div]
  refine (one_div_le_one_div_of_le (by positivity) hm).trans ?_
  rw [div_mul_eq_div_div_swap]
  linarith only [hd,hn]

namespace StepIndex
variable (j : StepIndex f z Λ₀ C C' A H ε c₁ C₀) (u : j.q.nextInput.d.Test)

def testRows := j.node.s.d.frozenI.filter fun k => (L f.n)^(-5/2:ℝ) ≤ j.q.f.nu u k

theorem good_cost (o : OrderData f.n f.n f.k) (ha : o.a ≤ 1/T f.n)
    {k : Fin f.k} (hk : k ∈ o.largeRows) (hn : k ∉ j.bad u)
    (hf : k ∈ j.node.s.d.frozenI) (hg : |j.node.s.d.ell k|/2 ≤ |j.w.g k|)
    (hd : o.d k ≤ 128/(j.node.s.q.p*(j.w.g k^2+j.node.s.d.ε^2))) :
    k ∈ j.testRows u ∧ o.burden k ≤ 2048*min 1 (j.q.f.nu u k) := by
  have hp := j.node.s.q.pp
  have hε := j.node.s.d.eps_pos
  have h₁ := j.good_bound u hf hg hn
  have h₂ := j.q.f.sqScore_pos u k
  have h₃ : o.d k ≤ 2048*j.q.f.nu u k := by
    change o.d k ≤ 2048*(j.node.s.d.p*j.q.f.sqScore u k)⁻¹
    rw [j.node.s.hp,←div_eq_mul_inv]
    refine hd.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₁ hp.le]
  have hl : 2048 ≤ L f.n :=
    le_trans (by norm_num : (2048:ℝ) ≤ 100^3)
      ((pow_le_pow_left₀ (by norm_num) o.ht _).trans o.log_cube)
  refine ⟨mem_filter.mpr ⟨hf,threshold hl (mem_filter.mp hk).2 h₃⟩,?_⟩
  rw [OrderData.burden,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2048)]
  exact le_min ((min_le_left _ _).trans ((le_div_iff₀' o.tp |>.mp ha).trans
    (by norm_num))) ((min_le_right _ _).trans h₃)

theorem burden_split (o : OrderData f.n f.n f.k) (ha : o.a ≤ 1/T f.n)
    (S : Finset (Fin f.k)) (hS : ∀ k ∈ o.largeRows, k ∉ S →
      k ∈ j.node.s.d.frozenI ∧ |j.node.s.d.ell k|/2 ≤ |j.w.g k| ∧
      o.d k ≤ 128/(j.node.s.q.p*(j.w.g k^2+j.node.s.d.ε^2))) :
    o.burdenSum ≤ T f.n*o.a*(S.card+(j.bad u).card:ℝ) + 2048*j.q.f.V u := by
  let B := S ∪ j.bad u
  let I := o.largeRows
  have hn := mul_pos o.tp o.ap
  rw [OrderData.burdenSum,←sum_sdiff (show I ∩ B ⊆ o.largeRows from inter_subset_left),add_comm]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum fun _ _ => min_le_left _ _).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast
      (card_le_card inter_subset_right).trans (card_union_le S (j.bad u))) hn.le
  have hh (k) (hk : k ∈ I \ (I ∩ B)) :
      k ∈ j.testRows u ∧ o.burden k ≤ 2048*min 1 (j.q.f.nu u k) := by
    obtain ⟨hk,ht⟩ := mem_sdiff.mp hk
    have hb : k ∉ B := fun h => ht (mem_inter.mpr ⟨hk,h⟩)
    obtain ⟨hf,hg,hd⟩ := hS k hk (fun h => hb (mem_union_left _ h))
    exact j.good_cost u o ha hk (fun h => hb (mem_union_right _ h)) hf hg hd
  refine (sum_le_sum fun k hk => (hh k hk).2).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun k hk => (hh k hk).1)
    fun k _ _ => le_min zero_le_one (j.q.f.nu_pos u k).le) (by norm_num)

end StepIndex
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Weighted contribution after the plateau -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode.Packet
variable {f : Family} {z : RowWidths f.n} {C : ℝ} (u : Packet f z C)

def postRows := if u.p.plateau = true then 0 else u.p.o.p*u.p.o.burdenSum

theorem postRows_nn : 0 ≤ u.postRows := by
  unfold postRows
  split
  · exact le_rfl
  exact mul_nonneg u.p.o.pp.le u.p.o.burdenSum_nn

end Slicing.Paper.Correction.Dyadic.LateNode.Packet
end
end

@[expose] public section

/-! # §15. Sum zero-gap tests only where the outgoing error is active -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {A₁ R K₀ C₁ C₂ K F G R' K' : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

namespace StepIndex
variable (j : StepIndex f z Λ₀ C C' A H ε c₁ C₀)

def freeTest : j.q.nextInput.d.Test := Classical.choose j.q.nextInput.d.zero_test

theorem free_gap : j.freeTest.gap = 0 := Classical.choose_spec j.q.nextInput.d.zero_test

def payment := if j.node.s.active then j.node.s.q.p*j.q.f.V j.freeTest else 0

theorem payment_nn : 0 ≤ j.payment := by
  unfold payment
  split
  · exact mul_nonneg j.node.s.q.pp.le (j.q.f.V_nn j.freeTest)
  exact le_rfl

theorem pair_time (hn : j.next b) : b.i = j.node.i+1 := by
  obtain ⟨_,_,rfl⟩ := hn
  rfl

theorem prices (hn : j.next b) : (b.proposal y).p.o.p = 4*j.node.s.q.p := by
  have hp : b.s.q.p = 2*j.node.s.q.p := by
    obtain ⟨_,_,rfl⟩ := hn
    exact j.q.price
  change 2*b.s.q.p = _
  rw [hp];ring

theorem rates_le (hn : j.next b) : (b.proposal y).p.o.a ≤ j.node.s.d.a := by
  change aTwo f.n (b.i+1) ≤ _
  have h₁ := (aTwo_adjacent b.p.o.lp b.p.o.ht b.i).2
  rw [j.node.b.schedule.amount]
  refine h₁.trans ?_
  rw [j.pair_time hn]
  exact (aTwo_adjacent b.p.o.lp b.p.o.ht _).2

theorem prior_active (hn : j.next b) (hp : (b.proposal y).p.plateau ≠ true) :
    j.node.s.active := by
  apply j.node.s.active_time.mpr
  by_contra hf
  apply hp
  change decide (b.i+1 ≤ plateauEnd f.n) = true
  apply decide_eq_true
  have ht := j.node.s.q.tp
  have h₁ : (⌈150*T f.n⌉₊:ℝ) ≤ 150*T f.n+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h₂ : (⌈100*T f.n⌉₊:ℝ) ≤ 100*T f.n+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hh : ⌈150*T f.n⌉₊+⌈100*T f.n⌉₊+1 ≤ ⌈350*T f.n⌉₊ := by
    have : (⌈150*T f.n⌉₊:ℝ)+(⌈100*T f.n⌉₊:ℝ)+1 ≤ ⌈350*T f.n⌉₊ := by
      linarith only [h₁,h₂,Nat.le_ceil (350*T f.n),j.node.s.q.ht]
    exact_mod_cast this
  have := j.node.mass.time
  rw [j.pair_time hn]
  unfold plateauEnd
  unfold MaxInput.transition oldAge at hf
  omega

end StepIndex

namespace Prefix
variable (t : Prefix a C₀ b)

def payments := t.sum (fun b {w} y q => (StepIndex.mk b w y q).payment)

theorem payments_bound (h : ClosingRates a C₀ K F G) (hf : Follows a C₀ F) (v : t.Valid) :
    t.payments ≤ F*windowFactor K C₀ * T f.n * t.Z := by
  cases v with
  | start =>
    have := h.follow
    have := windowFactor_nn K h.base
    have := a.s.q.tp
    have := (start (a:=a) (C₀:=C₀)).Z_nn
    rw [payments,sum_start]
    positivity
  | @step b t w y q hp hb v hw =>
    let j := t.throughStep y q
    let S := univ.filter fun i => (j i).node.s.active
    have hu := t.zero_gap_bound y q (fun i => (j i).freeTest) h.base h.marks v hw h.follow
      (hf t v y q hw) S (fun i hi => (mem_filter.mp hi).2) (fun i _ => (j i).free_gap)
    rw [payments,←sum_steps,atStep_step,Z_step]
    change (∑ i, (j i).payment) ≤ _
    simpa only [StepIndex.payment,S,sum_filter,j] using hu
end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Two consecutive steps preceding a large proposal -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {A₁ R K₀ C₁ C₂ K F G R' K' : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

theorem marked_nn (h : MarkRates f.n z.D A H ε K) :
    0 ≤ b.marked y := mul_nonneg b.s.q.pp.le (add_nonneg
      (add_nonneg (Nat.cast_nonneg _) (b.fail_local w h).1) (Nat.cast_nonneg _))

namespace StepIndex
variable (j : StepIndex f z Λ₀ C C' A H ε c₁ C₀)

set_option maxHeartbeats 800000 in
theorem large_step (hn : j.next b) (h : MarkRates f.n z.D A H ε K)
    (rates : j.node.Rates A₁ R K₀ C₀ C₁ C₂) (hp : j.node.ProbeBounds K' C₂)
    (v : j.valid) :
    (b.proposal y).postRows ≤
      20*C*T f.n*(j.node.marked j.y+j.node.basic j.w+b.marked y+b.basic w) +
      4*T f.n*badFactor C C' c₁ j.node.b.par.K *
        (j.node.s.q.p*j.q.f.Cs j.node.p.o z.D C₀) + 8192*j.payment := by
  have ht := b.p.o.tp
  have hC : 0 < C := by linarith only [b.large]
  rw [Packet.postRows]
  split
  · have := j.payment_nn
    have := marked_nn j.y h
    have := marked_nn y h
    have := b.basic_nn w
    have := j.node.basic_nn j.w
    have := j.node.s.q.pp
    have := j.comparison_nn
    have := badFactor_pos (C':=C') (c₁:=c₁) (K:=j.node.b.par.K) hC
    positivity
  next hh =>
    rw [payment,ite_eq_left (j.prior_active y hn hh)]
    obtain ⟨S,h₁,h₂⟩ := j.pair y hn h
    have hu := j.burden_split j.freeTest _ (b.proposal y).p.upper S h₂
    refine (mul_le_mul_of_nonneg_left hu (b.proposal y).p.o.pp.le).trans ?_
    have hb := j.bad_bound j.freeTest rates hp v j.free_gap
    have ha := mul_le_mul_of_nonneg_left (j.rates_le y hn)
      (by have := j.node.s.q.pp; positivity :
        0 ≤ j.node.s.q.p*T f.n*(j.bad j.freeTest).card)
    rw [j.prices y hn] at h₁ ⊢
    linarith only [h₁,ha,mul_le_mul_of_nonneg_left hb ht.le]
end StepIndex

theorem prev_plateau (b : LateNode f z Λ₀ C C' A H ε c₁)
    (h : b.p.plateau = true) : b.p.o.a = 1/T f.n :=
  b.b.law.rate.trans (b.b.amount (b.b.plateau.symm.trans h))

theorem proposal_plateau (h : (b.proposal y).p.plateau = true) :
    (b.proposal y).p.o.a = 1/T f.n := by
  have hu := b.b.schedule.late.mp b.b.law.late
  unfold lateTwo at hu
  exact aTwo_plateau b.p.o.lp b.p.o.ht (i:=b.i+1) (by omega) (of_decide_eq_true h)

theorem first_plateau (ha : b.i = plateauStart f.n+⌈150*T f.n⌉₊) :
    b.p.plateau = true ∧ (b.proposal y).p.plateau = true := by
  have ht := b.p.o.tp
  have h₁ : (⌈150*T f.n⌉₊:ℝ) ≤ 150*T f.n+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hh : ⌈150*T f.n⌉₊+1 ≤ ⌈350*T f.n⌉₊ := by
    have : (⌈150*T f.n⌉₊:ℝ)+1 ≤ ⌈350*T f.n⌉₊ := by
      linarith only [h₁,Nat.le_ceil (350*T f.n),b.s.q.ht]
    exact_mod_cast this
  have hu : b.i+1 ≤ plateauEnd f.n := by unfold plateauEnd;omega
  exact ⟨b.b.plateau.trans (b.plateau.trans (decide_eq_true (by omega))),decide_eq_true hu⟩

namespace Prefix
variable (t : Prefix a C₀ b)

set_option maxHeartbeats 800000 in
theorem post_balance (h : MarkRates f.n z.D A H ε K) (hp : a.ProbeBounds K' C₂)
    (rates : a.Rates A₁ R K₀ C₀ C₁ C₂) (v : t.Valid)
    (ha : a.i = plateauStart f.n+⌈150*T f.n⌉₊) :
    t.total (b.proposal y) Packet.postRows ≤
      20*C*T f.n*(2*(t.marks+t.basics)+b.marked y+b.basic w) +
      4*T f.n*badFactor C C' c₁ a.b.par.K*t.comparison + 8192*t.payments := by
  induction v with
  | start =>
    obtain ⟨h₀,h₁⟩ := first_plateau y ha
    rw [total_eq,sum_start,zero_add,Packet.postRows,Packet.postRows,
      ite_eq_left h₁,ite_eq_left (show a.previous.p.plateau = true from h₀)]
    simp only [marks,basics,comparison,payments,sum_start,zero_add,mul_zero,add_zero]
    have := marked_nn y h
    have := a.basic_nn w
    have := a.p.o.tp
    have : 0 < C := by linarith only [a.large]
    positivity
  | @step b t w₀ y₀ q h₁ h₂ v u ih =>
    let j := StepIndex.mk b w₀ y₀ q
    have hu := j.large_step y ⟨h₁,h₂,rfl⟩ h (t.rates rates) (t.probeBounds hp) u
    change ((b.child y₀ q h₁ h₂).proposal y).postRows ≤
      20*C*T f.n*(b.marked y₀+b.basic w₀+(b.child y₀ q h₁ h₂).marked y+(b.child y₀ q h₁ h₂).basic w) +
      4*T f.n*badFactor C C' c₁ b.b.par.K*(b.s.q.p*q.f.Cs b.p.o z.D C₀) +
      8192*j.payment at hu
    rw [t.follow_K] at hu
    rw [total_step,show (t.step y₀ q h₁ h₂).marks = t.marks+b.marked y₀ from rfl,
      show (t.step y₀ q h₁ h₂).basics = t.basics+b.basic w₀ from rfl,
      show (t.step y₀ q h₁ h₂).comparison = t.comparison+b.s.q.p*q.f.Cs b.p.o z.D C₀ from rfl,
      show (t.step y₀ q h₁ h₂).payments = t.payments+j.payment from rfl]
    linarith only [ih y₀,hu]

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Postplateau estimates on an arbitrary valid prefix -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {A₁ R K₀ C₁ C₂ K F G R' K' : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)
open Slicing.Manuscript.BudgetRun

theorem marked_open (h : MarkRates f.n z.D A H ε K) :
    b.marked y ≤ b.s.q.p*b.potential + 512*K^2*b.basic w := by
  have hs : 1 ≤ T f.n^(varsigma f.n z.D) :=
    (show 1 ≤ 128*K^2 by linarith only [one_le_pow₀ (n:=2) h.pos]).trans h.power
  have hd := (b.fail_local w h).1
  have hw := telescope_marks (ε:=0) (e':=0) (ed':=0) (late_mark y h) h.pos b.s.q.tg hs
    b.P.ha.le b.s.q.bn w.energy_nn (b.s.Pi_nn b.P.ha.le b.b.law.cp.le _)
    (b.V_lower w) b.qterm_nn (Nat.cast_nonneg _) (b.fail_local w h).1
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num) h.power (by positivity) (by simpa)
  rw [marked,basic,potential]
  linarith only [mul_le_mul_of_nonneg_left hw b.s.q.pp.le]

namespace Prefix
variable (t : Prefix a C₀ b)

def pairCost (C₀ K : ℝ) := (110000*K^2+210)*productFactor C₀ + (512*K^2+2)

def postFactor (C C' c₁ C₀ K F J : ℝ) :=
  20*C*pairCost C₀ K + 4*badFactor C C' c₁ J*productFactor C₀ + 8192*F*windowFactor K C₀

theorem postFactor_nn {J : ℝ} (hC : 1 ≤ C) (hc : 1 ≤ C₀) (hF : 0 ≤ F) :
    0 ≤ postFactor C C' c₁ C₀ K F J := by
  have hx := zero_lt_one.trans_le hC
  have := zero_le_one.trans hc
  have := badFactor_pos (C':=C') (c₁:=c₁) (K:=J) hx
  have := windowFactor_nn K hc
  unfold postFactor pairCost productFactor
  positivity

theorem pairCost_le (h : MarkRates f.n z.D A H ε K) (hc : 1 ≤ C₀) (v : t.Valid) :
    2*(t.marks+t.basics)+b.marked y+b.basic w ≤ pairCost C₀ K*t.pending y := by
  have h₁ : 0 ≤ productFactor C₀ := by
    have := zero_le_one.trans hc
    unfold productFactor
    positivity
  have hp := (t.product_input hc).trans (mul_le_mul_of_nonneg_left (t.Z_le_pending y) h₁)
  have hu := mul_le_mul_of_nonneg_left hp (sq_nonneg K)
  have h₂ := mul_le_mul_of_nonneg_left (t.basic_open y) (sq_nonneg K)
  have h₃ := mul_nonneg b.s.q.pp.le b.potential_nonneg
  have h₄ := mul_nonneg (sq_nonneg K) (mul_nonneg h₁ (t.pending_nn y))
  unfold pairCost
  linarith only [t.marks_bound h v hc,marked_open y h,t.basics_bound hc,t.basic_open y,
    hp,hu,h₂,h₃,h₄,t.pending_nn y,mul_nonneg h₁ (t.pending_nn y)]

theorem post_sum (h : ClosingRates a C₀ K F G) (hf : Follows a C₀ F)
    (hp : a.ProbeBounds K' C₂) (rates : a.Rates A₁ R K₀ C₀ C₁ C₂)
    (v : t.Valid) (ha : a.i = plateauStart f.n+⌈150*T f.n⌉₊) :
    t.total (b.proposal y) Packet.postRows ≤
      T f.n*(postFactor C C' c₁ C₀ K F a.b.par.K*t.pending y) := by
  have hC : 0 < C := by linarith only [a.large]
  have ht := a.p.o.tp
  have h₀ : 0 ≤ productFactor C₀ := by
    have := zero_le_one.trans h.base
    unfold productFactor
    positivity
  have h₁ := (t.product_input h.base).trans (mul_le_mul_of_nonneg_left (t.Z_le_pending y) h₀)
  have h₂ : t.comparison ≤ productFactor C₀*t.pending y := by
    have hr := MaxInput.residual_nn (s:=a.s) (Or.inr a.b.budget)
    linarith only [hr,b.s.residual_le,t.residual,h₁,mul_nonneg b.s.q.pp.le b.s.q.bn]
  have h₃ := mul_le_mul_of_nonneg_left (t.pairCost_le y h.marks h.base v)
    (by positivity : 0 ≤ 20*C*T f.n)
  have := badFactor_pos (C':=C') (c₁:=c₁) (K:=a.b.par.K) hC
  have h₄ := mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ 4*T f.n*badFactor C C' c₁ a.b.par.K)
  have := h.follow
  have := windowFactor_nn K h.base
  have h₅ := (t.payments_bound h hf v).trans
    (mul_le_mul_of_nonneg_left (t.Z_le_pending y) (by positivity))
  unfold postFactor
  linarith only [t.post_balance y h.marks hp rates v ha,h₃,h₄,h₅]

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Equation (80), cost of heavy rows -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical

namespace OrderData
variable {N n k : ℕ} (o : OrderData N n k)

def cappedRows := o.recent.filter fun j => 1 ≤ o.f j

theorem cap_count :
    o.p*o.cappedRows.card ≤ o.proposedMass := by
  refine mul_le_mul_of_nonneg_left ?_ o.pp.le
  have h := (sum_le_sum (s:=o.cappedRows) fun _ hj => (mem_filter.mp hj).2).trans
    (sum_le_sum_of_subset_of_nonneg (show o.cappedRows ⊆ o.recent from filter_subset _ _)
      (fun _ hj _ => (o.f_pos hj).le))
  simpa only [sum_const,nsmul_eq_mul,mul_one] using h

include o in
theorem omega_floor {d : ℝ} (h : 1/L N ≤ d) : 1/L N ≤ ω N d := by
  refine le_min h (le_min (Real.le_sqrt_of_sq_le ?_) (div_le_self zero_le_one o.hl))
  rw [sq,mul_one_div]
  exact div_le_div_of_nonneg_right h o.lp.le

theorem heavy_late (ha : 1/L N ≤ o.a) (hx : o.a < 1/T N^4) :
    o.H ≤ o.cappedRows.card + L N/T N*o.burdenSum := by
  have hT := o.tp
  have hL := o.lp
  have hA := o.ap
  have hl := (div_le_iff₀' hL).mp ha
  have hh (j) (hj : j ∈ o.heavy) : max 1 (o.a/o.q j) ≤
      (if j ∈ o.cappedRows then 1 else 0) +
      (if j ∈ o.largeRows then L N/T N*o.burden j else 0) := by
    obtain ⟨hb,hf⟩ := mem_filter.mp hj
    have hr := (mem_filter.mp hb).1
    have hq := o.q_pos hr
    rcases hf with hf|hf
    · rw [ite_eq_left (show j ∈ o.cappedRows from mem_filter.mpr ⟨hr,hf⟩)]
      refine le_add_of_le_of_nonneg (max_le le_rfl ((div_le_one hq).mpr
        ((le_mul_of_one_le_right hA.le hf).trans (o.af_le_q _)))) ?_
      split
      · exact mul_nonneg (by positivity) (o.burden_nn _)
      exact le_rfl
    rw [bStar,ite_eq_right (not_lt.mpr hx.le)] at hf
    have hd := ha.trans ((le_mul_of_one_le_left hA.le o.tg).trans hf)
    have hq' := (o.omega_floor hd).trans (o.ω_le_q hb)
    rw [ite_eq_left (show j ∈ o.largeRows from mem_filter.mpr ⟨hb,hd⟩),
      burden,min_eq_left hf,show L N/T N*(T N*o.a) = L N*o.a by field_simp]
    refine le_add_of_nonneg_of_le (by split <;> norm_num) (max_le hl ?_)
    exact (div_le_div_of_nonneg_left hA.le (one_div_pos.mpr hL) hq').trans_eq (by rw [one_div,div_inv_eq_mul,mul_comm])
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,nsmul_eq_mul,mul_one,←mul_sum]
  exact add_le_add (Nat.cast_le.mpr (card_le_card fun _ hj => (mem_filter.mp hj).2))
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (fun _ hj => (mem_filter.mp hj).2) (fun _ _ _ => o.burden_nn _)) (by positivity))

end OrderData

namespace Correction.Dyadic.LateNode
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w)

namespace Packet
variable (u : Packet f z C)

def capped := u.p.o.p*u.p.o.cappedRows.card

theorem heavy_le (h : u.p.plateau = true → u.p.o.a = 1/T f.n) :
    u.heavyRows ≤ u.initialHeavy + u.capped + L f.n/T f.n*u.postRows := by
  have ht := u.p.o.tp
  have hl := u.p.o.lp
  rw [initialHeavy]
  split
  · exact (le_add_of_nonneg_right (show 0 ≤ u.capped from
      mul_nonneg u.p.o.pp.le (Nat.cast_nonneg _))).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) u.postRows_nn))
  next hx =>
    have hn : u.p.plateau ≠ true := fun he => hx ((one_div_le_one_div_of_le ht
      (le_self_pow₀ u.p.o.tg (by decide : (4:ℕ) ≠ 0))).trans_eq (h he).symm)
    rw [postRows,ite_eq_right hn,zero_add,capped,heavyRows,mul_left_comm (L f.n/T f.n),←mul_add]
    exact mul_le_mul_of_nonneg_left (u.p.o.heavy_late u.p.lower (lt_of_not_ge hx)) u.p.o.pp.le

end Packet

theorem cap_next :
    (b.proposal y).capped ≤
      L f.n*unitFactor C c₁ b.s.q.M*b.basic w + (b.proposal y).high := by
  let o := (b.proposal y).p.o
  have hs : o.cappedRows ⊆ o.recent ∩ y.r.reassign := by
    intro j hj
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    refine mem_inter.mpr ⟨hj,?_⟩
    by_contra hn
    have hx : 2*o.f j ≤ 1 := (continuity y hj hn).2.2.1
    linarith only [hf,hx]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) o.pp.le).trans
    ((fresh_count y).trans (add_le_add (fresh_unweighted y) le_rfl))

namespace Prefix
variable (t : Prefix a C₀ b) {D M B : ℝ}

theorem cap_telescope :
    t.total (b.proposal y) Packet.capped ≤ a.p.o.proposedMass +
      (L f.n*unitFactor C c₁ a.s.q.M*(t.basics+b.basic w)+t.total (b.proposal y) Packet.high) := by
  induction t with
  | start =>
    rw [total_eq,total_eq,basics,sum_start,sum_start,sum_start,zero_add,zero_add,zero_add]
    have hh : a.previous.capped ≤ a.p.o.proposedMass := a.p.o.cap_count
    linarith only [hh,cap_next y,a.previous.high_nn]
  | @step b t w₀ y₀ q hp hb ih =>
    have hu := cap_next y
    rw [(t.step y₀ q hp hb).same_M] at hu
    rw [total_step,total_step,show (t.step y₀ q hp hb).basics = t.basics+b.basic w₀ from rfl]
    linarith only [ih y₀,hu]

theorem heavy_balance :
    t.total (b.proposal y) Packet.heavyRows ≤
      t.total (b.proposal y) Packet.initialHeavy + t.total (b.proposal y) Packet.capped +
        L f.n/T f.n*t.total (b.proposal y) Packet.postRows := by
  induction t with
  | start =>
    simp only [total_eq,sum_start,zero_add]
    have hu : a.previous.heavyRows ≤ a.previous.initialHeavy + a.previous.capped +
        L f.n/T f.n*a.previous.postRows := a.previous.heavy_le (prev_plateau a)
    linarith only [hu,(a.proposal y).heavy_le (proposal_plateau y)]
  | @step b t w₀ y₀ q hp hb ih =>
    rw [total_step,total_step,total_step,total_step]
    linarith only [ih y₀,Packet.heavy_le _ (proposal_plateau y)]

def heavyFactor (D C c₁ M C₀ B : ℝ) :=
  163*budgetFactor D C c₁ M C₀ + arrivalFactor D C c₁ M C₀ + B

theorem heavyFactor_nn (hd : 0 ≤ D) (hC : 1 ≤ C) (hM : 1 ≤ M) (hc : 1 ≤ C₀) (hb : 0 ≤ B) :
    0 ≤ heavyFactor D C c₁ M C₀ B := by
  have := budgetFactor_nn (c₁:=c₁) hd hC hM hc
  have := arrivalFactor_nn (c₁:=c₁) hd hC hM hc
  unfold heavyFactor
  positivity

theorem heavy_sum (hc : 1 ≤ C₀) (hs : T f.n^15 ≤ L f.n)
    (hd : 0 ≤ D) (he : a.p.s.q.firstMass+a.p.r.charged ≤ T f.n*(D*(a.s.q.p*a.s.q.B)))
    (hu : t.total (b.proposal y) Packet.postRows ≤ T f.n*(B*t.pending y)) :
    t.total (b.proposal y) Packet.heavyRows ≤
      L f.n*(heavyFactor D C c₁ a.s.q.M C₀ B*t.pending y) := by
  have ht := a.p.o.tp
  have hl := a.p.o.lp
  have h₁ := mul_le_mul_of_nonneg_left (t.massBudget_le y hd he) hl.le
  have h₂ := mul_le_mul_of_nonneg_left hu (show 0 ≤ L f.n/T f.n by positivity)
  rw [←mul_assoc _ (T f.n),div_mul_cancel₀ _ ht.ne'] at h₂
  unfold heavyFactor
  linarith only [t.heavy_balance y,t.initialHeavy_sum y hc hs,t.cap_telescope y,t.firstMass_le y hc,
    t.arrival_bound y hc hd he,h₁,h₂]
end Prefix
end Correction.Dyadic.LateNode
end Slicing.Paper
end
end

@[expose] public section

/-! # §15. Summing Q, the low list and the logarithmic costs (79) -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {A₁ R K₀ C₁ C₂ K F G R' K' : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)

namespace Packet
variable (u : Packet f z C)

theorem joint_nn : 0 ≤ u.jointRows :=
  mul_nonneg u.p.o.pp.le (add_nonneg u.p.o.Q_nn u.p.o.Dlow_nn)

theorem log_nn : 0 ≤ u.logRows := mul_nonneg u.p.o.pp.le u.p.o.J0_nn

theorem joint_log (hc : C ≤ T f.n) (h : u.p.plateau = true → u.p.o.a = 1/T f.n) :
    u.jointRows+u.logRows ≤
      u.plateauRows + u.currentMass + 2*u.omegaRows + 7*u.postRows := by
  by_cases hh : u.p.plateau = true
  · rw [plateauRows,ite_eq_left ⟨h hh,hh⟩]
    linarith only [u.currentMass_nn,u.omega_nn,u.postRows_nn]
  rw [plateauRows,ite_eq_right (fun e => hh e.2),zero_add,omegaRows,ite_eq_right hh,
    postRows,ite_eq_right hh,jointRows,logRows,currentMass,OrderData.proposedMass]
  have hq := mul_le_mul_of_nonneg_left (u.p.o.Q_burden u.p.lower) u.p.o.pp.le
  have hj := mul_le_mul_of_nonneg_left (u.p.o.log_burden u.p.lower (u.d_bound hc)) u.p.o.pp.le
  linarith only [hq,hj,mul_nonneg u.p.o.pp.le u.p.o.Dlow_nn]
end Packet

namespace Prefix
variable (t : Prefix a C₀ b) {D M B cτ : ℝ}

theorem joint_balance :
    t.total (b.proposal y) Packet.jointRows + t.total (b.proposal y) Packet.logRows ≤
      t.total (b.proposal y) Packet.plateauRows + t.total (b.proposal y) Packet.currentMass +
        2*t.total (b.proposal y) Packet.omegaRows + 7*t.total (b.proposal y) Packet.postRows := by
  have hc : C ≤ T f.n := (StageState.width C C').trans a.b.par.hC
  induction t with
  | start =>
    simp only [total_eq,sum_start,zero_add]
    linarith only [a.previous.joint_log hc (prev_plateau a),
      (a.proposal y).joint_log hc (proposal_plateau y)]
  | @step b t w₀ y₀ q hp hb ih =>
    rw [total_step,total_step,total_step,total_step,total_step,total_step]
    linarith only [ih y₀,Packet.joint_log _ hc (proposal_plateau y)]

def jointFactor (D C c₁ M C₀ K cτ B : ℝ) :=
  (331+12*Real.sqrt C)*budgetFactor D C c₁ M C₀ +
    2*omegaFactor D C c₁ M C₀ K cτ + 7*B

theorem jointFactor_nn (hd : 0 ≤ D) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hc : 1 ≤ C₀) (ht : 0 < cτ) (hb : 0 ≤ B) :
    0 ≤ jointFactor D C c₁ M C₀ K cτ B := by
  have := budgetFactor_nn (c₁:=c₁) hd hC hM hc
  have := omegaFactor_nn (c₁:=c₁) (K:=K) hd hC hM hc ht
  unfold jointFactor
  positivity

theorem joint_sum (h : ClosingRates a C₀ K F G) (v : t.Valid)
    (hd : 0 ≤ D) (he : a.p.s.q.firstMass+a.p.r.charged ≤ T f.n*(D*(a.s.q.p*a.s.q.B)))
    (ht : 0 < cτ) (hτ : 1 ≤ a.s.τ*(cτ*T f.n))
    (hu : t.total (b.proposal y) Packet.postRows ≤ T f.n*(B*t.pending y)) :
    t.total (b.proposal y) Packet.jointRows + t.total (b.proposal y) Packet.logRows ≤
      T f.n*(jointFactor D C c₁ a.s.q.M C₀ K cτ B*t.pending y) := by
  have hT := a.p.o.tp
  have h₁ : t.total (b.proposal y) Packet.currentMass ≤ 162*T f.n*t.massBudget y :=
    t.recent_eq76 y h.base
  have h₂ := mul_le_mul_of_nonneg_left (t.massBudget_le y hd he)
    (by positivity : 0 ≤ (331+12*Real.sqrt C)*T f.n)
  unfold jointFactor
  linarith only [t.joint_balance y,t.plateau_sum y h.base,h₁,h₂,
    t.omega_sum y h v hd he ht hτ,hu]

theorem early_sum (hd : 0 ≤ D)
    (he : a.p.s.q.firstMass+a.p.r.charged ≤ T f.n*(D*(a.s.q.p*a.s.q.B))) :
    a.p.s.q.firstMass ≤ T f.n*(D*t.pending y) := by
  have h₁ : 0 ≤ a.p.r.charged := by
    rw [a.p.r.charged_two a.p.phase]
    have := a.p.s.q.pp
    refine add_nonneg (by positivity) (sum_nonneg fun j hj => ?_)
    have := zero_lt_one.trans_le (RealMove.dyadic_bounds a.p.s.q.star_ge (mem_erase.mp hj).2).1
    positivity
  have ha : a.s.q.p*a.s.q.B ≤ t.pending y := by
    refine le_trans ?_ (t.Z_le_pending y)
    exact (le_add_of_nonneg_right (mul_nonneg (Real.rpow_pos_of_pos a.p.o.tp _).le
      t.rows_nn)).trans (le_add_of_nonneg_right t.error_nn)
  exact (le_add_of_nonneg_right h₁).trans (he.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hd) a.p.o.tp.le))

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # §15. Combined weighted estimates on all valid late prefixes -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {A₁ R K₀ C₁ C₂ K F G R' K' : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (q : b.Result y C₀)
namespace Prefix
variable {D M J cτ : ℝ}

/-- The coefficient R includes the multiplier on the first-stage joint cost in (81). -/
def chargeFactor (D C C' c₁ M C₀ K cτ F R J : ℝ) :=
  let B := postFactor C C' c₁ C₀ K F J
  let W := jointFactor D C c₁ M C₀ K cτ B
  D + W + 2*M*budgetFactor D C c₁ M C₀ + heavyFactor D C c₁ M C₀ B +
    firstFactor D C c₁ M C₀ + R*(1+W)

theorem chargeFactor_nn (hd : 0 ≤ D) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hc : 1 ≤ C₀) (ht : 0 < cτ) (hF : 0 ≤ F) (hR : 0 ≤ R) :
    0 ≤ chargeFactor D C C' c₁ M C₀ K cτ F R J := by
  have hb := postFactor_nn (C':=C') (c₁:=c₁) (K:=K) (J:=J) hC hc hF
  have := jointFactor_nn (c₁:=c₁) (K:=K) hd hC hM hc ht hb
  have := budgetFactor_nn (c₁:=c₁) hd hC hM hc
  have := heavyFactor_nn (c₁:=c₁) hd hC hM hc hb
  have := firstFactor_nn (c₁:=c₁) hd hC hM hc
  have := zero_le_one.trans hM
  unfold chargeFactor
  dsimp
  positivity

private theorem component_bounds {U V W : ℝ} (hd : 0 ≤ D) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hw : 0 ≤ W) (hJ : 0 ≤ J) (hR : 0 ≤ R)
    (hG : D + W + U + V + J + R*(1+W) ≤ G) :
    D ≤ G ∧ W ≤ G ∧ U ≤ G ∧ V ≤ G ∧ J ≤ G ∧ R*(1+W) ≤ G := by
  have := mul_nonneg hR (add_nonneg zero_le_one hw)
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 800000 in
theorem weighted_charges (h : ClosingRates a C₀ K F G) (hf : Follows a C₀ F)
    (hp : a.ProbeBounds K' C₂) (hr : a.Rates A₁ R' K₀ C₀ C₁ C₂)
    (hs : T f.n^300 ≤ L f.n) (ha : a.i = plateauStart f.n+⌈150*T f.n⌉₊)
    (hd : 0 ≤ D)
    (he : a.p.s.q.firstMass+a.p.r.charged ≤ T f.n*(D*(a.s.q.p*a.s.q.B)))
    (ht : 0 < cτ) (hτ : 1 ≤ a.s.τ*(cτ*T f.n))
    (hR : 0 ≤ R)
    (hj : ∀ {b}, ∀ t : Prefix a C₀ b, t.Valid → ∀ {w : Move b.s.data} (y : b.b.Bundle w),
      t.total (b.proposal y) Packet.secondDrop ≤
        T f.n*(R*t.pending y)+R*t.total (b.proposal y) Packet.jointRows)
    (hG : chargeFactor D C C' c₁ a.s.q.M C₀ K cτ F R a.b.par.K ≤ G) :
    WeightedCharges a C₀ G := by
  have hC : 1 ≤ C := by linarith only [a.large]
  have hM := a.s.q.hm
  have hm := zero_le_one.trans hM
  have hb := postFactor_nn (C':=C') (c₁:=c₁) (K:=K) (J:=a.b.par.K) hC h.base h.follow
  have hU := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hm)
    (budgetFactor_nn (c₁:=c₁) hd hC hM h.base)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := component_bounds hd hU
    (heavyFactor_nn (c₁:=c₁) hd hC hM h.base hb)
    (jointFactor_nn (c₁:=c₁) (K:=K) hd hC hM h.base ht hb)
    (firstFactor_nn (c₁:=c₁) hd hC hM h.base) hR hG
  intro b t v w y
  have hT := a.p.o.tp
  have hL := a.p.o.lp
  have hz := t.pending_nn y
  have hu := t.post_sum y h hf hp hr v ha
  have hq := t.joint_sum y h v hd he ht hτ hu
  have hq' := hq.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hz) hT.le)
  have hpos : 0 ≤ t.total (b.proposal y) Packet.jointRows :=
    sum_nonneg fun _ _ => Packet.joint_nn _
  have hl : 0 ≤ t.total (b.proposal y) Packet.logRows :=
    sum_nonneg fun _ _ => Packet.log_nn _
  refine ⟨(t.early_sum y hd he).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hz) hT.le),
    (le_add_of_nonneg_right hl).trans hq',(le_add_of_nonneg_left hpos).trans hq',?_,?_,?_,?_⟩
  · refine (t.low_eq77 y h.base).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hx := mul_le_mul_of_nonneg_right h₃ hz
    refine le_trans ?_ hx
    rw [mul_assoc (2*a.s.q.M)]
    exact mul_le_mul_of_nonneg_left (t.massBudget_le y hd he) (by positivity)
  · have hs' := (pow_le_pow_right₀ a.p.o.tg (by decide : (15:ℕ) ≤ 300)).trans hs
    exact (t.heavy_sum y h.base hs' hd he hu).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₄ hz) hL.le)
  · exact (t.first_sum y h.base hd he).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₅ hz) (by positivity))
  refine (hj t v y).trans (le_add_of_le_of_nonneg ?_ hpos)
  have hw := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hl).trans hq) hR
  linarith only [hw,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₆ hz) hT.le]

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end
