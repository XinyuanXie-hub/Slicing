module

public import Slicing.PaperRunFinishLarge
public import Slicing.PaperClosingCharges

@[expose] public section

/-! # §§13–15. Choosing the marking constant and the score coefficient together -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Correction.Dyadic Correction.Dyadic.Fixed

private theorem rescale {A B x : ℝ} (h : A ≤ B) (hb : 0 ≤ B) (hx : 0 < x) (hu : x ≤ 1) :
    A*x ≤ B := (mul_le_mul_of_nonneg_right h hx.le).trans (mul_le_of_le_one_right hb hu)

theorem choose_rates :
    ∃ (C c₁ cR c α Cf Ch ε : ℝ) (m : Model C c₁ cR c α Cf Ch ε) (r : m.SeedData) (K : ℝ),
      1 ≤ m.C₀ ∧ 1 ≤ K ∧ ∀ {f : Family} {J : ℝ} (h : Large r f J),
        128*K^2 ≤ slack f.n f.D →
        ∀ {a : LateNode f h.widths (f.lastPrice h.widths.J) C m.C' m.A m.H ε c₁}
          {D₀ D₁ A : ℝ}, Entry m a D₀ D₁ A →
          (let F := LateNode.endpointFactor C m.C' c₁ m.v.K
           LateNode.MarkRates f.n h.widths.D m.A m.H ε K ∧
             m.C₀*a.s.τ*F ≤ 1/T f.n ∧
             m.C₀*a.s.τ*F*LateNode.Prefix.windowFactor K m.C₀*T f.n ≤ 1/4) := by
  obtain ⟨C,c₁,cR,c,α,Cf,Ch,ε,m,⟨r⟩⟩ := parameters
  let K := max 1 (max m.H (65*m.A))
  let F := LateNode.endpointFactor C m.C' c₁ m.v.K
  let W := LateNode.Prefix.windowFactor K m.C₀
  obtain ⟨x,hx,hu,h₁,h₂,-⟩ := choose_small (m.C₀*F*m.cτ) (4*m.C₀*F*W*m.cτ) 0
  have hs := mul_le_of_le_one_right m.tpos.le hu
  let v : Model C c₁ cR c α Cf Ch ε := { m with
    cτ := m.cτ*x
    tpos := mul_pos m.tpos hx
    tone := hs.trans m.tone
    tau := hs.trans m.tau
    scale := (mul_assoc _ _ _).symm.le.trans (rescale m.scale (by norm_num) hx hu)
    phi := (mul_assoc _ _ _).symm.le.trans (rescale m.phi (by norm_num) hx hu) }
  let d : v.SeedData := ⟨r.K,r.G,r.hK,r.hK',r.clip,r.hc,r.hc',r.hα,r.hα',r.bound,r.cuts,r.falls⟩
  have hc : 1 ≤ m.C₀ := (by norm_num : (1:ℝ) ≤ 11).trans ((le_max_left _ _).trans m.total)
  have ha : 0 ≤ m.A := zero_le_one.trans ((le_max_left _ _).trans m.sum)
  refine ⟨C,c₁,cR,c,α,Cf,Ch,ε,v,d,K,hc,le_max_left _ _,?_⟩
  intro f J h hK a D₀ D₁ A e
  refine ⟨⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),ha,m.eligible.miss,?_⟩,?_,?_⟩
  · exact hK.trans_eq (rpow_varsigma (by linarith only [f.logs]) h.big).symm
  · rw [e.valid.τ]
    change m.C₀*(m.cτ*x/T f.n)*F ≤ 1/T f.n
    rw [←mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [h₁]) a.s.q.tp.le
  · rw [e.valid.τ]
    change m.C₀*(m.cτ*x/T f.n)*F*W*T f.n ≤ 1/4
    have ht := a.s.q.tp
    rw [←mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_cancel₀ _ ht.ne']
    linarith only [h₂]

end Slicing.Paper.Run
end
end

@[expose] public section

/-! # §15. Applying the weighted estimates at the first late input -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run.Entry
open Correction.Dyadic Correction.Dyadic.Fixed Correction.Dyadic.LateNode
open Correction.Dyadic.LateNode.Prefix
variable {f : Family} {b : RowWidths f.n}
    {C c₁ cR c α Cf Ch ε A D₀ D₁ K G R : ℝ} {m : Model C c₁ cR c α Cf Ch ε}
    {a : LateNode f b (f.lastPrice b.J) C m.C' m.A m.H ε c₁} (e : Entry m a D₀ D₁ A)
include e

theorem charges (r : m.SeedData)
    (closing : ClosingRates a m.C₀ K (endpointFactor C m.C' c₁ m.v.K) G)
    (hR : 0 ≤ R)
    (hj : ∀ {u}, ∀ t : Prefix a m.C₀ u, t.Valid → ∀ {w : Move u.s.data} (y : u.b.Bundle w),
      t.total (u.proposal y) Packet.secondDrop ≤
        T f.n*(R*t.pending y)+R*t.total (u.proposal y) Packet.jointRows)
    (hscale : T f.n^300 ≤ L f.n)
    (hG : chargeFactor (Run.firstWeight C c₁ m.M) C m.C' c₁ m.M m.C₀ K (1/m.cτ)
      (endpointFactor C m.C' c₁ m.v.K) R m.v.K ≤ G) :
    WeightedCharges a m.C₀ G := by
  have hd : 0 ≤ Run.firstWeight C c₁ m.M := by
    have : 0 < C := by linarith only [a.large]
    unfold Run.firstWeight Run.massK
    positivity
  have ht := one_div_pos.mpr m.tpos
  have hτ : 1 ≤ a.s.τ*(1/m.cτ*T f.n) := by
    rw [e.valid.τ,Paper.tau]
    have := m.tpos
    have := a.s.q.tp
    field_simp
    exact le_rfl
  intro u t v w y
  refine weighted_charges closing (e.follows r.hK r.clip) (e.probe r.hK r.clip)
    e.rates hscale e.index hd e.full ht hτ hR hj ?_ t v y
  rw [e.valid.mass,e.K]
  exact hG

end Slicing.Paper.Run.Entry
end
end

@[expose] public section

/-! # (81). A row crossing a dyadic age boundary.
The first term decreases at a boundary. The second accumulates the
clipped length within the current block of ages. -/
noncomputable section
namespace Slicing.Paper
open Finset Real
open scoped Classical
variable {N n k : ℕ}

variable {f h g x z z' : ℝ}

theorem age_spec (hf : 0 < f) (hu : f ≤ 1) :
    piH f ≤ ageX f ∧ ageX f < 2*piH f := by
  rcases lt_or_eq_of_le hu with h|rfl
  · exact piH_spec hf h
  norm_num [piH,ageX,Real.logb]

theorem age_jump (hf : 0 < f) (hu : 2*f ≤ 1) :
    piH (2*f) = piH f ∨ piH f = 2*piH (2*f) := by
  have hl := ageX_ge (by positivity) hu
  have hx := ageX_step hf
  let m (y : ℝ) := ⌊logb 2 (ageX y)⌋₊
  have ham : m (2*f) ≤ m f := Nat.floor_mono
    (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith))
  have hbm : m f ≤ m (2*f)+1 := by
    have hs : logb 2 (ageX f) ≤ logb 2 (ageX (2*f)) + 1 := by
      have hp : 0 < ageX (2*f) := by linarith
      refine (Real.logb_le_logb_of_le (by norm_num) (by linarith : 0 < ageX f)
        (by linarith : ageX f ≤ 2 * ageX (2*f))).trans_eq ?_
      rw [Real.logb_mul (by norm_num) hp.ne',show logb 2 2 = 1 from div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne',add_comm]
    unfold m
    refine (Nat.floor_mono hs).trans_eq ?_
    rw [logb,Nat.floor_add_one (div_nonneg (log_nonneg hl) (log_pos (by norm_num : (1:ℝ)<2)).le)]
  change (2:ℝ)^(m (2*f)) = 2^(m f) ∨ (2:ℝ)^(m f) = 2*2^(m (2*f))
  rcases show m f = m (2*f) ∨ m f = m (2*f)+1 by omega with h|h
  · exact Or.inl (by rw [h])
  exact Or.inr (by rw [h,pow_succ'])

theorem main_four (ht : 0 < T N) (hh : 0 < h) :
    ageMain N h ^ 4 = T N ^ 3 * h := by
  rw [ageMain,mul_pow,←Real.rpow_mul_natCast ht.le,←Real.rpow_mul_natCast hh.le]
  norm_num

theorem main_jump (ht : 0 < T N) (hg : 0 < g) :
    10 * ageMain N g ≤ 9 * ageMain N (2*g) := by
  have h : 0 < ageMain N (2*g) := by unfold ageMain;positivity
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [mul_pow,mul_pow,main_four ht hg,main_four ht (by positivity)]
  linarith only [mul_pos (pow_pos ht 3) hg]

def ageSaved (N : ℕ) (x h z : ℝ) :=
  10*(4*T N-ageMain N h) + 4*(x-h)*z

theorem saved_nn (ht : 0 < T N) (hg : 0 < g) (hx : g ≤ x) (hu : x ≤ 3*T N)
    (hz : 0 ≤ z) : 0 ≤ ageSaved N x g z := by
  have hh : ageMain N g ≤ 4*T N := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    rw [main_four ht hg,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (hx.trans hu) (pow_nonneg ht.le 3),
      pow_nonneg ht.le 4]
  exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hh))
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) hz)

theorem saved_step (ht : 0 < T N) (hg : 0 < g) (hx : g ≤ x)
    (_hx' : x < 2*g) (hh : h ≤ x+1) (hz : 0 ≤ z) (hd : z ≤ z')
    (ha : g = h ∨ h = 2*g) :
    (if g = h then 0 else ageMain N h+h*z) + ageSaved N (x+1) h z ≤
      ageSaved N x g z' + 8*z := by
  have hs := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hx)
  rcases ha with rfl|rfl
  · rw [ite_eq_left rfl,ageSaved,ageSaved]
    linarith only [hs,hz]
  rw [ite_eq_right (by linarith only [hg] : g ≠ 2*g),ageSaved,ageSaved]
  linarith only [hs,hz,mul_nonneg hg.le hz,main_jump ht hg,mul_le_mul_of_nonneg_right hh hz,
    mul_le_mul_of_nonneg_right _hx'.le hz]

end Slicing.Paper
end
end

@[expose] public section

/-! # (81). Telescoping the contribution from the final descending part
of the schedule, up to the first step where the rate reaches its floor. -/
noncomputable section
namespace Slicing.Paper
open Finset Real
open scoped Classical
variable {N n k : ℕ}

variable {a b x : ℝ}

def ageRamp (N : ℕ) (a x : ℝ) :=
  if 1/L N < a then min (T N^3/L N) ((100+x)*a) else 0

theorem ramp_nn (hl : 0 < L N) (ht : 0 < T N) (ha : 0 < a) (hx : 0 < x) :
    0 ≤ ageRamp N a x := by unfold ageRamp;split <;> positivity

theorem ramp_cap (ht : 100 ≤ T N) (hl : 0 < L N) (ha : 1/T N ≤ a)
    (hx : 1 ≤ x) (hL : T N^300 ≤ L N) :
    T N^3/L N ≤ (100+x)*a := by
  have ht' : 0 < T N := by linarith
  refine le_trans ?_ (le_mul_of_one_le_left ((one_div_pos.mpr ht').le.trans ha)
    (by linarith only [hx] : 1 ≤ 100+x))
  refine le_trans ?_ ha
  rw [div_le_div_iff₀ hl ht',one_mul,←pow_succ]
  exact (pow_le_pow_right₀ (by linarith : 1 ≤ T N) (by decide : 4 ≤ 300)).trans hL

theorem ramp_step (ht : 100 ≤ T N) (hl : 0 < L N) (hL : T N^300 ≤ L N)
    (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hdesc : 1/T N ≤ a ∨ b = max (1/L N) (19/20*a))
    (hx : 1 ≤ x) (hx' : x+1 ≤ 3*T N) :
    (if b ≤ T N/L N ∧ 1/L N < b then b*(x+1) else 0) +
      100*ageRamp N b (x+1) ≤ 100*ageRamp N a x := by
  have ht' : 0 < T N := by linarith
  by_cases h : 1/L N < b
  · rw [ageRamp,ageRamp,ite_eq_left h,ite_eq_left (h.trans_le hba)]
    have hc : (if b ≤ T N/L N ∧ 1/L N < b then b*(x+1) else 0) +
        100*min (T N^3/L N) ((100+(x+1))*b) ≤ 100*(T N^3/L N) := by
      split
      next hh =>
        have hh' : 100+(x+1) ≤ 4*T N := by linarith only [hx',ht]
        have hq := mul_le_mul hh' hh.1 hb.le (by positivity)
        have hq' : (4*T N)*(T N/L N) ≤ T N^3/L N / 2 := by
          field_simp
          linarith only [ht]
        linarith only [hq.trans hq',hb,min_le_right (T N^3/L N) ((100+(x+1))*b),
          div_pos (pow_pos ht' 3) hl]
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    rw [mul_min_of_nonneg (T N^3/L N) ((100+x)*a) (by norm_num : (0:ℝ) ≤ 100)]
    refine le_min hc ?_
    rcases hdesc with hh|hh
    · exact hc.trans (mul_le_mul_of_nonneg_left (ramp_cap ht hl hh hx hL) (by norm_num))
    have hn : b = 19/20*a := by
      rcases max_choice (1/L N) (19/20*a) with h₁|h₁
      · exact (h.ne (hh.trans h₁).symm).elim
      exact hh.trans h₁
    have hm := min_le_right (T N^3/L N) ((100+(x+1))*b)
    rw [hn] at hm ⊢
    split <;> linarith only [hm,ha,mul_le_mul_of_nonneg_right hx ha.le]
  rw [ageRamp,ite_eq_right h,ite_eq_right (fun he => h he.2),mul_zero,zero_add]
  exact mul_nonneg (by norm_num) (ramp_nn hl ht' ha (by linarith))

end Slicing.Paper
end
end

@[expose] public section

/-! # (81). The clipped length is paid by the row quantity in (13). -/
noncomputable section
namespace Slicing.Paper
open Finset Real
open scoped Classical
variable {N n k : ℕ}

namespace OrderData
variable {o u : OrderData N n k} {j : Fin k}

theorem clip_q (o : OrderData N n k) (ha : 1/L N ≤ o.a) (hl : T N^300 ≤ L N)
    (hj : j ∈ o.recent) (hu : o.upperRange j) (hf : o.f j ≤ 1) :
    o.f j*(1/L N)*ageClip N (o.f j) (o.d j) ≤ o.q j := by
  have hp := o.f_pos hj
  have hn := o.d_nn j
  have hm := o.lp
  have ht := o.tp
  have hb : j ∈ o.B := mem_filter.mpr ⟨hj,
    (div_le_div_of_nonneg_right (one_le_pow₀ o.tg) hm.le).trans hu⟩
  have hc : 0 ≤ ageClip N (o.f j) (o.d j) := by unfold ageClip;positivity
  have hd : ageClip N (o.f j) (o.d j)^2 ≤ L N*o.d j/o.f j := by
    exact (pow_le_pow_left₀ hc (min_le_left _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
  by_cases he : ageClip N (o.f j) (o.d j) ≤ 1
  · exact (mul_le_of_le_one_right (by positivity) he).trans
      ((mul_le_mul_of_nonneg_left ha hp.le).trans ((mul_comm _ _).trans_le (o.af_le_q _)))
  refine le_trans ?_ (o.ω_le_q hb)
  refine le_min ?_ (le_min ?_ ?_)
  · have hz := le_self_pow₀ (not_le.mp he).le (by decide : (2:ℕ) ≠ 0)
    have := (le_div_iff₀ hp).mp (hz.trans hd)
    field_simp
    linarith only [this]
  · rw [Real.le_sqrt (by positivity) (by positivity),mul_pow]
    refine (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans ?_
    field_simp
    exact mul_le_of_le_one_left hn hf
  have hh : ageClip N (o.f j) (o.d j) ≤ L N :=
    (min_le_right _ _).trans ((pow_le_pow_right₀ o.tg (by decide : 6 ≤ 300)).trans hl)
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (by
    rw [mul_assoc,one_div,inv_mul_cancel₀ hm.ne',mul_one];exact hf)

theorem row_clip {S : Finset (Fin n)}
    (hj : j ∈ u.recent) (hf : o.f j = 2*u.f j) (h : u.p = 2*o.p)
    {t : ℝ} (ht : t^2 ≤ 1)
    (hc : ∀ i, u.c j i = t*(if i ∈ S then o.c j i else 0)) :
    u.w j = o.w j ∧ ageClip N (u.f j) (u.d j) ≤ ageClip N (o.f j) (o.d j) := by
  have hw : o.w j = u.w j := by
    rw [f,f,h] at hf
    have := o.pp
    field_simp at hf
    linarith only [hf]
  refine ⟨hw.symm,min_le_min (Real.sqrt_le_sqrt ?_) le_rfl⟩
  have hh : ∑ i, u.c j i^2 ≤ ∑ i, o.c j i^2 := by
    refine sum_le_sum fun i _ => ?_
    rw [hc,mul_pow]
    split
    · exact mul_le_of_le_one_left (sq_nonneg _) ht
    simp [sq_nonneg]
  have hp := u.wp j hj
  have ht := u.pp
  have ho := o.pp
  rw [d,d,f,f,hw]
  field_simp
  exact mul_le_mul_of_nonneg_left hh u.lp.le

end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # (81). A single scalar telescoping inequality for the upper range. -/
noncomputable section
namespace Slicing.Paper
open Finset Real
open scoped Classical
variable {N n k : ℕ}

variable {a b f d d' : ℝ}

def rowCredit (N : ℕ) (a f d : ℝ) :=
  T N * (100 * ageRamp N a (ageX f)) +
  (1/L N)*ageSaved N (ageX f) (piH f) (ageClip N f d)

theorem rowCredit_nn (hl : 0 < L N) (ht : 100 ≤ T N) (ha : 0 < a)
    (hf : 0 < f) (hf' : f ≤ 1) (hu : T N^50/L N ≤ f) (_hd : 0 ≤ d) :
    0 ≤ rowCredit N a f d := by
  have ht' : 0 < T N := by linarith
  have hh := age_spec hf hf'
  have hg := zero_lt_one.trans_le (piH_ge f)
  have hx := hg.trans_le hh.1
  exact add_nonneg (mul_nonneg ht'.le (mul_nonneg (by norm_num) (ramp_nn hl ht' ha hx)))
    (mul_nonneg (by positivity) (saved_nn ht' hg hh.1 (ageX_bound ht hl hu)
      (by unfold ageClip;positivity)))

theorem rowCredit_birth (hl : 0 < L N) (ht : 100 ≤ T N) (ha : 1/L N ≤ a) (d : ℝ) :
    rowCredit N a 1 d ≤ 11000*T N*a := by
  have ht' : 0 < T N := by linarith
  have ha' := (one_div_pos.mpr hl).trans_le ha
  have hx : ageX 1 = 1 := by norm_num [ageX,logb]
  have hh : piH 1 = 1 := by norm_num [piH,logb]
  have hr : ageRamp N a 1 ≤ (100+1)*a := by
    unfold ageRamp
    split
    · exact min_le_right _ _
    positivity
  have hm : 0 ≤ ageMain N 1 := by unfold ageMain;positivity
  rw [rowCredit,ageSaved,hx,hh]
  linarith only [mul_le_mul_of_nonneg_left hr ht'.le,
    mul_le_mul_of_nonneg_left ha ht'.le,mul_nonneg (one_div_pos.mpr hl).le hm,
    mul_pos ht' ha']

theorem rowCredit_step (ht : 100 ≤ T N) (hl : 0 < L N) (hL : T N^300 ≤ L N)
    (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (hb' : 1/L N ≤ b)
    (hdesc : 1/T N ≤ a ∨ b = max (1/L N) (19/20*a))
    (hf : 0 < f) (hf' : 2*f ≤ 1) (hu : T N^50/L N ≤ f) (_hd : 0 ≤ d)
    (hclip : ageClip N f d ≤ ageClip N (2*f) d')
    (v : ℝ) (hv : v ≠ 0 → v = agePay N f d ∧ b ≤ T N/L N ∧
      (b = 1/L N → piH (2*f) ≠ piH f)) :
    b*v + rowCredit N b f d ≤ rowCredit N a (2*f) d' +
      8*(1/L N)*ageClip N f d := by
  have ht' : 0 < T N := by linarith
  have he := ageX_step hf
  have hx := ageX_ge (by positivity) hf'
  have hh := age_spec (by positivity) hf'
  have hh' := (age_spec hf (by linarith)).1
  have hm := ageX_bound ht hl hu
  rw [he] at hh' hm
  have hz : 0 ≤ ageClip N f d := by unfold ageClip;positivity
  have hs := saved_step ht' (zero_lt_one.trans_le (piH_ge (2*f))) hh.1 hh.2
    hh' hz hclip (age_jump hf hf')
  rw [←he] at hs
  have hr := ramp_step ht hl hL ha hb hba hdesc hx hm
  rw [←he] at hr
  have hs' := mul_le_mul_of_nonneg_left hs (one_div_pos.mpr hl).le
  have hr' := mul_le_mul_of_nonneg_left hr ht'.le
  let I := if b ≤ T N/L N ∧ 1/L N < b then b*ageX f else 0
  let J := if piH (2*f) = piH f then 0 else ageMain N (piH f) + piH f*ageClip N f d
  have hI : 0 ≤ I := by have := ageX_ge hf (by linarith);unfold I;split <;> linarith [mul_pos hb (by linarith : 0 < ageX f)]
  have hJ : 0 ≤ J := by
    have := zero_lt_one.trans_le (piH_ge f)
    unfold J ageMain
    split <;> positivity
  have hc : b*v ≤ T N*I + (1/L N)*J := by
    by_cases h : v = 0
    · rw [h,mul_zero];positivity
    obtain ⟨rfl,hu,hj⟩ := hv h
    rcases eq_or_lt_of_le hb' with h|h
    · unfold J
      rw [ite_eq_right (hj h.symm),←h]
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
        (min_le_right _ _) (one_div_pos.mpr hl).le)
    unfold I
    rw [ite_eq_left ⟨hu,h⟩]
    exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le).trans_eq
      (by ring)) (by positivity)
  unfold I J at hc
  unfold rowCredit
  linarith only [hs',hr',hc]

end Slicing.Paper
end
end

@[expose] public section

/-! # §15. Two geometric sums for the lower range in (81) -/
noncomputable section
namespace Slicing.Paper
open scoped Classical
variable {N : ℕ}

namespace StageLower
variable {s t : ℝ}

def rise (t s : ℝ) := s^(1/204:ℝ)/t^(1/4:ℝ)
def decay (s : ℝ) := s^(-(1/4):ℝ)

def balance (t s : ℝ) :=
  1000*min 2 (rise t s) + 1000*(1-min 1 (decay s))

theorem rise_max (ht : 0 < t) (hs : 0 ≤ s) (h : s ≤ t^51) : rise t s ≤ 1 := by
  rw [rise,div_le_one (by positivity)]
  refine (Real.rpow_le_rpow hs h (by norm_num : (0:ℝ) ≤ 1/204)).trans_eq ?_
  rw [←Real.rpow_natCast_mul ht.le]
  norm_num

theorem decay_max (hs : 1 ≤ s) : decay s ≤ 1 := by
  rw [decay,Real.rpow_neg (zero_le_one.trans hs)]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hs (by norm_num))

theorem balance_range (ht : 0 < t) (hs : 0 < s) : 0 ≤ balance t s ∧ balance t s ≤ 3000 := by
  have hx : 0 ≤ rise t s := by unfold rise; positivity
  have hy : 0 ≤ decay s := by unfold decay; positivity
  rw [balance]
  have h₁ := le_min (by norm_num : (0:ℝ) ≤ 2) hx
  have h₂ := le_min zero_le_one hy
  constructor <;> linarith only [h₁,h₂,min_le_left 2 (rise t s),min_le_left 1 (decay s)]

theorem balance_mono (ht : 0 < t) (hs : 0 < s) : balance t s ≤ balance t (2*s) := by
  have hh : s ≤ 2*s := by linarith only [hs]
  have hr : rise t s ≤ rise t (2*s) :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow hs.le hh (by norm_num)) (by positivity)
  have hd : decay (2*s) ≤ decay s := Real.rpow_le_rpow_of_nonpos hs hh (by norm_num)
  unfold balance
  linarith only [min_le_min_left 2 hr,min_le_min_left 1 hd]

theorem balance_step (ht : 0 < t) (hs : 1 ≤ s) (h : s ≤ t^51) :
    (rise t s + decay s) + balance t s ≤ balance t (2*s) := by
  have hp := zero_lt_one.trans_le hs
  have hr := rise_max ht hp.le h
  have hd := decay_max hs
  have h₀ : 1001/1000 ≤ (2:ℝ)^(1/204:ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [Real.log_two_gt_d9, Real.add_one_le_exp (Real.log 2*(1/204))]
  have h₁ : (1001/1000)*rise t s ≤ min 2 (rise t (2*s)) := by
    refine le_min (by linarith only [hr]) ?_
    rw [rise,rise,Real.mul_rpow (by norm_num) hp.le,←mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₀ (by positivity)) (by positivity)
  have h₂ : (2:ℝ)^(-(1/4):ℝ) ≤ 999/1000 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_le_comm₀ (by positivity) (by norm_num),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [Real.log_two_gt_d9,Real.add_one_le_exp (Real.log 2*(1/4))]
  have h₃ : min 1 (decay (2*s)) ≤ (999/1000)*decay s := by
    refine (min_le_right _ _).trans ?_
    rw [decay,Real.mul_rpow (by norm_num) hp.le,decay]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  rw [balance,balance,min_eq_right (hr.trans (by norm_num)),min_eq_right hd]
  linarith only [h₁,h₃]

end StageLower
open StageLower

def lowerDebit (N : ℕ) (f : ℝ) :=
  let s := L N*T N*f
  if f ≤ 1 ∧ 1 ≤ s ∧ s ≤ T N^51 then T N*(rise (T N) s + decay s) else 0

def lowerCredit (N : ℕ) (f : ℝ) :=
  if f ≤ 1 then T N*balance (T N) (L N*T N*f) else 0

theorem lower_law (ht : 100 ≤ T N) (hl : 1 ≤ L N) :
    UsageLaw N (lowerDebit N) (lowerCredit N) (4000*T N) 0 := by
  have hp : 0 < T N := by linarith only [ht]
  have hℓ := zero_lt_one.trans_le hl
  refine ⟨?_,?_,?_,?_,?_,by positivity,le_rfl⟩
  · intro f hf
    dsimp [lowerDebit,decay,rise]
    split <;> positivity
  · intro f hf
    rw [lowerCredit]
    split
    · exact mul_nonneg hp.le (balance_range hp (by positivity)).1
    exact le_rfl
  · intro f hf hh
    rw [lowerCredit,ite_eq_left hh]
    have hb := (balance_range hp (by positivity : 0 < L N*T N*f)).2
    dsimp only [lowerDebit]
    split
    next h =>
      rw [←mul_add,mul_comm (4000:ℝ)]
      exact mul_le_mul_of_nonneg_left (by
        linarith only [rise_max hp (by positivity) h.2.2,decay_max h.2.1,hb]) hp.le
    linarith only [mul_le_mul_of_nonneg_left hb hp.le,hp]
  · intro f hf
    simp [lowerDebit,lowerCredit,not_le.mpr hf]
  intro f hf h
  have hpos := (one_div_pos.mpr (pow_pos hℓ 80)).trans_le hf
  have he : f ≤ 1 := by linarith only [h,hpos]
  rw [lowerCredit,lowerCredit,ite_eq_left he,ite_eq_left h,mul_left_comm (L N*T N) 2]
  dsimp only [lowerDebit]
  split
  next hu =>
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (balance_step hp hu.2.1 hu.2.2) hp.le
  rw [zero_add]
  exact mul_le_mul_of_nonneg_left (balance_mono hp (by positivity)) hp.le

end Slicing.Paper
end
end

@[expose] public section

/-! # §15. The combined charge in (81) -/
noncomputable section
namespace Slicing.Paper.OrderData
open Finset
open scoped Classical
variable {N n k : ℕ} (u : OrderData N n k)

def joint (j : Fin k) :=
  u.q j + if j ∈ u.C \ u.B then u.d j else 0

theorem q_le_joint (j : Fin k) : u.q j ≤ u.joint j := by
  refine le_add_of_nonneg_right ?_
  split
  · exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) u.pp.le
  exact le_rfl

theorem joint_nn {j : Fin k} (hj : j ∈ u.recent) : 0 ≤ u.joint j :=
  (u.q_pos hj).le.trans (u.q_le_joint j)

end Slicing.Paper.OrderData
end
end

@[expose] public section

/-! # (81). Scalar estimates below the range T⁵⁰/L -/
noncomputable section
namespace Slicing.Paper.StageLower
open Real
variable {t l d f s x : ℝ}

def cost (l t d f : ℝ) := Real.log (1+l*t^300*d/f)

theorem small_log (ht : 100 ≤ t) (hl : 0 < l) (hd : 0 ≤ d) (hf : 0 < f)
    (hs : d ≤ f*t^12/l) : cost l t d f ≤ 1252*t^(1/4:ℝ) := by
  have h₁ : 2 ≤ t := by linarith only [ht]
  have hp : 0 < t := lt_of_lt_of_le (by norm_num) h₁
  have h₂ : l*t^300*d/f ≤ t^312 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs
      (by positivity : 0 ≤ l*t^300)) hf.le).trans_eq ?_
    field_simp
  have h₃ : 1+l*t^300*d/f ≤ t^313 := by
    rw [show t^313 = t*t^312 by ring]
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ t^312),
      one_le_pow₀ (show 1 ≤ t by linarith only [ht]) (n:=312)]
  have hh := Real.log_le_log (by positivity) h₃
  rw [Real.log_pow] at hh
  have hy := Real.log_le_sub_one_of_pos (by positivity : 0 < t^(1/4:ℝ))
  rw [Real.log_rpow hp] at hy
  unfold cost
  push_cast at hh
  linarith only [hh,hy]

theorem coarse_log (ht : 100 ≤ t) (hl : 0 < l) (he : Real.log l = t)
    (hscale : t^300 ≤ l) (hd : 0 ≤ d) (hd' : d ≤ l^4)
    (hf : 1/(l*t) ≤ f) : cost l t d f ≤ 9*t := by
  have ht₀ : 1 ≤ t := by linarith only [ht]
  have hp := zero_lt_one.trans_le ht₀
  have ht' := (le_self_pow₀ ht₀ (by decide : (300:ℕ) ≠ 0)).trans hscale
  have hf' := lt_of_lt_of_le (by positivity) hf
  have h₁ : l*t^300*d/f ≤ l^8 := calc
    _ ≤ l*l*l^4/(1/(l*t)) :=
      div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hscale hl.le) hd' hd (by positivity))
        (by positivity) hf
    _ = l^7*t := by field_simp
    _ ≤ l^7*l := mul_le_mul_of_nonneg_left ht' (by positivity)
    _ = l^8 := by ring
  have h₂ : 1+l*t^300*d/f ≤ l^9 := by
    rw [show l^9 = l*l^8 by ring]
    linarith only [h₁,mul_le_mul_of_nonneg_right (show 2 ≤ l by linarith only [ht',ht])
      (by positivity : 0 ≤ l^8),one_le_pow₀ (ht₀.trans ht') (n:=8)]
  have hh := Real.log_le_log (by positivity) h₂
  rw [Real.log_pow,he] at hh
  simpa [cost] using hh

theorem shift_log (hx : 0 ≤ x) {b : ℝ} (hb : 0 ≤ b) :
    Real.log (1+x/Real.exp (-b)) ≤ Real.log (1+x)+b := by
  have h₁ := Real.one_le_exp_iff.mpr hb
  rw [Real.exp_neg,div_inv_eq_mul]
  refine (Real.log_le_log (by positivity) (show 1+x*Real.exp b ≤ (1+x)*Real.exp b
    by linarith only [h₁])).trans_eq ?_
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp]

theorem small_charge (ht : 1 ≤ t) (hs : 1 ≤ s) (hx : x ≤ 1252*t^(1/4:ℝ)) :
    s^(1/204:ℝ)*(x + 4*t/Real.sqrt s) ≤ 10000*(t*(rise t s+decay s)) := by
  have hp := zero_lt_one.trans_le ht
  have hq := zero_lt_one.trans_le hs
  have h₀ : s^(1/204:ℝ)/Real.sqrt s ≤ decay s := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_sub hq,decay]
    exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have h₁ : t^(1/4:ℝ) ≤ t/t^(1/4:ℝ) := by
    rw [le_div_iff₀ (by positivity),←Real.rpow_add hp]
    exact Real.rpow_le_self_of_one_le ht (by norm_num)
  have h₂ : s^(1/204:ℝ)*x ≤ 1252*(t*rise t s) := by
    refine (mul_le_mul_of_nonneg_left
      (hx.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))) (by positivity)).trans_eq ?_
    unfold rise
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₀ hp.le
  rw [←mul_div_assoc] at h₃
  rw [mul_add,←mul_div_assoc]
  have h₄ : 0 ≤ rise t s := by unfold rise;positivity
  have h₅ : 0 ≤ decay s := by unfold decay;positivity
  rw [show s^(1/204:ℝ)*(4*t)/Real.sqrt s = 4*(t*s^(1/204:ℝ)/Real.sqrt s) by ring]
  linarith only [h₂,h₃,mul_nonneg hp.le h₄,mul_nonneg hp.le h₅]

theorem coarse_charge (ht : 1 ≤ t) (hs : 1 ≤ s) (hs' : s ≤ t^51) (hx : x ≤ 9*t) :
    s^(1/204:ℝ)*(x + 4*t/Real.sqrt s) ≤ 13*t^2 := by
  have hp := zero_lt_one.trans_le ht
  have hq := zero_lt_one.trans_le hs
  have hh := rise_max hp hq.le hs'
  rw [rise,div_le_one (by positivity)] at hh
  have h₁ := hh.trans (Real.rpow_le_self_of_one_le ht (by norm_num))
  have h₂ := div_le_self (show 0 ≤ 4*t by positivity) (Real.one_le_sqrt.mpr hs)
  refine (mul_le_mul_of_nonneg_left (show x+4*t/Real.sqrt s ≤ 13*t
    by linarith only [h₂,hx]) (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 13*t)).trans_eq (by ring)

end Slicing.Paper.StageLower
end
end

@[expose] public section

/-! # (81). A large d/f is already paid for by the combined charge -/
noncomputable section
namespace Slicing.Paper.OrderData
open Finset
open scoped Classical
variable {N n k : ℕ} (u : OrderData N n k) {j : Fin k}

theorem lower_joint (hj : j ∈ u.recent) (hf : 1/(L N*T N) ≤ u.f j)
    (hf' : u.f j ≤ 1) (ha : u.a ≤ T N/L N) (hp : u.plateau = false)
    (hd : u.f j*T N^12/L N ≤ u.d j) :
    u.a*u.f j*T N^2 ≤ u.joint j := by
  have ht := u.tp
  have hl := u.lp
  have h₀ := u.f_pos hj
  have h₁ : u.a*u.f j*T N^2 ≤ u.f j*T N^3/L N := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha h₀.le)
      (sq_nonneg (T N))).trans_eq ?_
    ring
  have h₂ : u.f j*T N^3/L N ≤ u.d j :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u.tg (by decide : 3 ≤ 12)) h₀.le) hl.le).trans hd
  by_cases hb : j ∈ u.B
  · refine h₁.trans (le_trans ?_ ((u.ω_le_q hb).trans (u.q_le_joint j)))
    refine le_min h₂ (le_min (Real.le_sqrt_of_sq_le ?_) ((div_le_one hl).mpr ?_))
    · refine le_trans ?_ (div_le_div_of_nonneg_right hd hl.le)
      rw [div_pow,mul_pow,←pow_mul]
      refine (div_le_div_of_nonneg_right (mul_le_mul
        (show (u.f j)^2 ≤ u.f j by rw [sq]; exact mul_le_of_le_one_right h₀.le hf')
        (pow_le_pow_right₀ u.tg (by decide : 3*2 ≤ 12)) (by positivity) h₀.le)
        (sq_nonneg (L N))).trans_eq ?_
      ring
    exact (mul_le_of_le_one_left (by positivity) hf').trans u.log_cube
  have hc : j ∈ u.C := by
    refine mem_filter.mpr ⟨hj,?_⟩
    rw [fStar,ite_eq_right (by simp [hp])]
    exact (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (le_self_pow₀ u.tg (by decide : (6:ℕ) ≠ 0)) hl.le)).trans hf
  rw [joint,ite_eq_left (mem_sdiff.mpr ⟨hc,hb⟩)]
  exact (h₁.trans h₂).trans (le_add_of_nonneg_left (u.q_pos hj).le)

end Slicing.Paper.OrderData
end
end

@[expose] public section

/-! # §15. Summing all lower-range extra copies in (81) -/
noncomputable section
namespace Slicing.Paper.OrderData
open Finset Slicing.Manuscript.MatrixDrop StageLower
open scoped Classical
variable {N n k : ℕ} (o u : OrderData N n k) (e e' : Bool) (fresh : Finset (Fin k))
  {j : Fin k} {t : ℕ}

theorem lower_log (hn : ¬u.upperRange j) (hj : j ∈ u.extraRows e') (t : ℕ) :
    Real.log (1+normSq (u.feat (t,true,j))) ≤
      cost (L N) (T N) (u.d j) (u.f j) + 4*T N/Real.sqrt (u.sPrime j) := by
  have hw := u.wp j (u.mem_extraRows.mp hj).2.1
  have hp := u.pp
  have ht := u.tp
  have hl := u.lp
  have hf := u.f_pos (u.mem_extraRows.mp hj).2.1
  have hd := u.d_nn j
  rw [feat]
  change Real.log (1+normSq (atPrice (u.c j)
    (if u.upperRange j then u.upperPrice j t else u.lowerPrice j))) ≤ _
  rw [ite_eq_right hn,normSq_price _ (u.lowerPrice_pos hj)]
  have hh : (∑ i, u.c j i^2)/u.lowerPrice j =
      (L N*T N^300*u.d j/u.f j)/Real.exp (-(4*T N/Real.sqrt (u.sPrime j))) := by
    rw [lowerPrice,d,f,neg_mul,neg_div]
    field_simp
  rw [hh]
  exact StageLower.shift_log (by positivity) (by positivity)

theorem lower_entry (hn : ¬u.upperRange j) (h : o.inserted u e e' fresh true j t) :
    o.incoming u e e' fresh true j ≤ u.f j * ((u.sPrime j)^(1/204:ℝ) *
      (cost (L N) (T N) (u.d j) (u.f j) + 4*T N/Real.sqrt (u.sPrime j))) := by
  have hx : u.extraAt e' j t := (u.mem_stageRows.mp h.1).2.2.2
  have hh := hx.2.1
  have hr : F t ≤ u.Rf j*u.f j := by
    have hq := (le_div_iff₀ (F_pos t)).mp hx.2.2.2.1
    rwa [one_mul] at hq
  rw [incoming,sum_eq_single_of_mem t hx.1]
  · refine (mul_le_mul_of_nonneg_right hr (o.inLog_nn u e e' fresh true j t)).trans ?_
    have hp := (u.f_pos (u.mem_extraRows.mp hh).2.1).le
    have hs := (u.Rf_ge hh)
    rw [inLog,ite_eq_left h]
    refine (mul_le_mul_of_nonneg_left (u.lower_log e' hn hh t)
      (mul_nonneg (zero_le_one.trans hs) hp)).trans_eq ?_
    rw [Rf,piR,ite_eq_right (show ¬ T N^50/L N ≤ u.f j from hn),sPrime]
    ring
  intro t' _ hn'
  have h' : ¬o.inserted u e e' fresh true j t' := fun h₁ =>
    hn' (u.lower_unique hn (u.mem_stageRows.mp h₁.1).2.2.2 hx)
  rw [inLog,ite_eq_right h',mul_zero]

theorem lower_incoming (hj : j ∈ u.recent) (hd : u.d j ≤ L N^4)
    (hn : ¬u.upperRange j) (hf : e' = true → u.a ≤ T N/L N ∧ u.plateau = false)
    (ht : T N^300 ≤ L N) :
    u.a*o.incoming u e e' fresh true j ≤
      10000*(u.a*u.f j*lowerDebit N (u.f j) + u.joint j) := by
  have hp := u.f_pos hj
  have ha := u.ap
  have hjt := u.joint_nn hj
  have hb := (lower_law u.ht u.hl).spend _ hp
  by_cases hm : ∃ t, o.inserted u e e' fresh true j t
  · obtain ⟨t,h⟩ := hm
    have hx : u.extraAt e' j t := (u.mem_stageRows.mp h.1).2.2.2
    have hh := hx.2.1
    obtain ⟨he,_,h₀,h₁⟩ := u.mem_extraRows.mp hh
    have hs := u.sPrime_ge hh
    have h₂ : u.sPrime j ≤ T N^51 := by
      change ¬T N^50/L N ≤ u.f j at hn
      have hp' := u.lp
      unfold sPrime
      refine (mul_le_mul_of_nonneg_left (not_le.mp hn).le
        (mul_pos u.lp u.tp).le).trans_eq ?_
      field_simp
    refine (mul_le_mul_of_nonneg_left (o.lower_entry u e e' fresh hn h) ha.le).trans ?_
    rw [←mul_assoc]
    rcases le_total (u.d j) (u.f j*T N^12/L N) with hsmall|hbig
    · have h₃ := small_charge u.tg hs
        (small_log u.ht u.lp (u.d_nn j) hp hsmall)
      have h₄ : lowerDebit N (u.f j) = T N*(rise (T N) (u.sPrime j)+decay (u.sPrime j)) :=
        ite_eq_left ⟨h₁.le,hs,h₂⟩
      rw [h₄]
      linarith only [mul_le_mul_of_nonneg_left h₃ (mul_pos ha hp).le,hjt]
    have h₃ := coarse_charge u.tg hs h₂
      (coarse_log u.ht u.lp rfl ht (u.d_nn j) hd h₀)
    have h₄ := u.lower_joint hj h₀ h₁.le (hf he).1 (hf he).2 hbig
    linarith only [mul_le_mul_of_nonneg_left h₃ (mul_pos ha hp).le,h₄,hjt,
      mul_nonneg (mul_pos ha hp).le hb]
  have hz : o.incoming u e e' fresh true j = 0 := by
    apply sum_eq_zero
    intro i _
    rw [inLog,ite_eq_right (fun h => hm ⟨i,h⟩),mul_zero]
  rw [hz,mul_zero]
  positivity

end Slicing.Paper.OrderData
end
end

@[expose] public section

/-! # (81). The five sums used to count insertions. -/
noncomputable section
namespace Slicing.Paper
open Finset Real
open scoped Classical
variable {N n k : ℕ}

namespace OrderData
variable (u : OrderData N n k) (j : Fin k)
def pick := if 1/2 ≤ u.f j then (1:ℝ) else 0
def finalRow := if j ∈ u.Bplus then u.fend else 0
def fee := T N*u.a*(u.pick j + u.finalRow j + u.f j*rootDebit (ageUnit N) (u.f j)) +
  u.a*u.f j*lowerDebit N (u.f j) + u.joint j

theorem pick_nn : 0 ≤ u.pick j := by unfold pick;split <;> norm_num
theorem finalRow_nn : 0 ≤ u.finalRow j := by unfold finalRow;split;exact u.fend_pos.le;exact le_rfl
include u in
theorem ageUnit_pos : 0 < ageUnit N := by have := u.tp;unfold ageUnit;positivity

theorem fee_nn (hj : j ∈ u.recent) : 0 ≤ u.fee j := by
  have := u.pick_nn j
  have := u.finalRow_nn j
  have := u.tp
  have := u.ap
  have hp := u.f_pos hj
  have := u.joint_nn hj
  have := (root_law u.ageUnit_pos u.lp).spend _ hp
  have := (lower_law u.ht u.hl).spend _ hp
  unfold fee
  positivity

end OrderData
namespace Correction.Dyadic.LateNode.Packet
variable {f : Family} {z : RowWidths f.n} {C : ℝ}
def stageFee (u : Packet f z C) := u.p.o.p * ∑ j ∈ u.p.o.recent, u.p.o.fee j
theorem stageFee_nn (u : Packet f z C) : 0 ≤ u.stageFee :=
  mul_nonneg u.p.o.pp.le (sum_nonneg fun j hj => u.p.o.fee_nn j hj)
end Correction.Dyadic.LateNode.Packet
end Slicing.Paper
end
end

@[expose] public section

/-! # (81). Telescoping after shifting each intermediate threshold. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Manuscript.MatrixDrop
open scoped Classical
variable {N n k : ℕ}

namespace OrderData
variable {o u : OrderData N n k} {r t : ℕ} {j : Fin k} {e e' : Bool}


def stock (o : OrderData N n k) (e : Bool) (S : Finset (Fin n)) :=
  ∑ r ∈ o.intermediate, o.p*o.a*F r*o.stageLog e r S

theorem stock_nn (o : OrderData N n k) (e : Bool) (S : Finset (Fin n)) :
    0 ≤ o.stock e S := sum_nonneg fun r _ =>
  mul_nonneg (mul_pos (mul_pos o.pp o.ap) (F_pos r)).le (listLog_nn _ _ _)

theorem stock_eq (o : OrderData N n k) (e : Bool) (S : Finset (Fin n)) :
    (∑ r ∈ o.intermediate, o.p*o.a*F r*deltaJ (o.Csr e r) S) =
      o.stock e univ - o.stock e S := by
  simp only [stock,deltaJ,mul_sub,sum_sub_distrib]
  rfl

theorem stock_scales (o : OrderData N n k) (e : Bool) (S : Finset (Fin n)) :
    o.stock e S = ∑ r ∈ o.scales, o.p*o.a*F r*o.stageLog e r S := by
  apply sum_subset (fun r hr => (o.mem_intermediate.mp hr).2)
  intro r hr hn
  have he : r = 0 := Nat.eq_zero_of_not_pos fun h => hn (o.mem_intermediate.mpr ⟨h,hr⟩)
  rw [he,stageLog,stageRows_initial,listLog_gram,featureGram,sum_empty,zeroJ,mul_zero]

variable (e e' : Bool) {S K : Finset (Fin n)} {fresh : Finset (Fin k)}
  (h : o.Adjacent u S K fresh)
include h

theorem stock_prev (he : o.lastScale = u.lastScale) :
    (∑ r ∈ u.intermediate, u.p*u.a*F r*o.stageLog e (r-1) S) ≤ o.stock e S := by
  rw [stock_scales]
  have sub : u.intermediate.image (fun r => r-1) ⊆ o.scales := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans
      ((mem_Icc.mp hr).2.trans_eq he.symm)))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ =>
    mul_nonneg (mul_pos (mul_pos o.pp o.ap) (F_pos r)).le (listLog_nn _ _ _)))
  rw [sum_image]
  · refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ?_ (listLog_nn _ _ _)
    have hh : F r = F (r-1)/2 := by
      rw [←F_succ,Nat.sub_add_cancel (mem_Icc.mp hr).1]
    rw [h.price,hh]
    linarith only [mul_le_mul_of_nonneg_left h.rate
      (mul_pos o.pp (F_pos (r-1))).le]
  intro r hr t ht hrt
  have := (mem_Icc.mp hr).1
  have := (mem_Icc.mp ht).1
  dsimp at hrt
  omega

theorem stock_step :
    u.stock e' univ ≤ o.stock e S + 2*(u.p*u.a)*
      ∑ j ∈ u.recent, (o.incoming u e e' fresh false j + o.incoming u e e' fresh true j) := by
  let P := if o.lastScale = u.lastScale then S else ∅
  have ha : o.Adjacent u P K fresh := by
    unfold P
    split
    · exact h
    next hn =>
      exact ⟨h.scale,h.price,h.rate,fun j _ hj =>
        (hj ((h.scale.resolve_left hn).symm ▸ mem_univ j)).elim⟩
  have hb : (∑ r ∈ u.intermediate, u.p*u.a*F r*o.stageLog e (r-1) P) ≤ o.stock e S := by
    unfold P
    split
    · exact stock_prev e h ‹_›
    simpa [stageLog,listLog_empty] using o.stock_nn e S
  have hu := mul_le_mul_of_nonneg_left (arrivals_le o u e e' fresh) (mul_pos u.pp u.ap).le
  refine le_trans ?_ (add_le_add hb (hu.trans_eq (by ring)))
  rw [mul_sum,←sum_add_distrib,stock]
  apply sum_le_sum
  intro r hr
  rw [←mul_assoc,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos (mul_pos u.pp u.ap) (F_pos r)).le
  cases r with
  | zero => exact (Nat.lt_irrefl _ (u.mem_intermediate.mp hr).1).elim
  | succ r => exact shift_log e e' ha hr

end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # (81). Separate the final insertion from the last intermediate list. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Manuscript.MatrixDrop
open scoped Classical
variable {N n k : ℕ}

namespace OrderData
variable {o u : OrderData N n k} {r t : ℕ} {j : Fin k} {e e' : Bool}

variable (o : OrderData N n k) (e : Bool) (S : Finset (Fin n))
theorem log_central (hd : o.d j ≤ L N^4) (t : ℕ) :
    Real.log (1+normSq (o.feat (t,false,j))) ≤ 19*T N := by
  have hc : o.firstPrice ≤ o.centralPrice :=
    div_le_div_of_nonneg_left o.pp.le (pow_pos o.lp _) (pow_le_pow_right₀ o.hl (by decide))
  exact o.row_log_bound hc hd

theorem last_mem : o.lastScale ∈ o.intermediate := by
  have hr : 1 ∈ o.scales := o.mem_scales.mpr (o.fend_le.trans (by
    rw [F,pow_one]
    exact one_div_le_one_div_of_le (by norm_num) (by
      have hu := (le_self_pow₀ o.tg (by decide : (3:ℕ) ≠ 0)).trans o.log_cube
      linarith only [hu,o.ht])))
  exact mem_Icc.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hr),le_rfl⟩

theorem terminal_increment (hd : ∀ j ∈ o.recent, o.d j ≤ L N^4) :
    deltaJ (o.Csr e o.terminalStage) S ≤
      deltaJ (o.Csr e o.lastScale) S + o.Bplus.card*(19*T N) := by
  let I := o.stageRows e o.lastScale
  let U := o.stageRows e o.terminalStage
  have hs : I ⊆ U := o.stageRows_mono e (Nat.le_succ _)
  have hg (D : StageCopy k → Fin n → ℝ) :
      featureGram U D = featureGram I D + featureGram (U \ I) D := by
    rw [featureGram,featureGram,featureGram,add_comm,sum_sdiff hs]
  have he : listLog I o.feat S ≤ listLog U o.feat S := by
    rw [listLog_gram,listLog_gram,hg]
    exact Manuscript.MatrixDrop.mono (featureGram_psd _ _) (featureGram_psd _ _)
  have ha : listLog U o.feat univ ≤ listLog I o.feat univ + o.Bplus.card*(19*T N) := by
    rw [listLog_univ,listLog_univ,hg]
    refine (featureGram_insert (featureGram_psd _ _) _ _).trans (add_le_add le_rfl ?_)
    unfold U I
    rw [o.stageRows_terminal,sum_image]
    · simpa using sum_le_sum (s:=o.Bplus) (fun j hj =>
        o.log_central (hd j (mem_filter.mp hj).1) o.terminalStage)
    intro x _ y _ h
    simpa using h
  exact (sub_le_sub ha he).trans_eq (by
    change listLog I o.feat univ + _ - listLog I o.feat S =
      listLog I o.feat univ - listLog I o.feat S + _
    ring)

def endWeight := o.p*o.a*o.fend*o.Bplus.card

theorem stock_drop (hd : ∀ j ∈ o.recent, o.d j ≤ L N^4) :
    o.Jstar e S + 2*o.stock e S ≤ 2*o.stock e univ + 38*T N*o.endWeight := by
  have h₁ := mul_le_mul_of_nonneg_left (o.terminal_increment e S hd)
    (mul_pos (mul_pos o.pp o.ap) (F_pos o.lastScale)).le
  have h₂ := single_le_sum (f:=fun r => o.p*o.a*F r*deltaJ (o.Csr e r) S)
    (fun r _ => mul_nonneg (mul_pos (mul_pos o.pp o.ap) (F_pos r)).le (deltaJ_nonneg _ _))
    o.last_mem
  have h₃ := mul_le_mul_of_nonneg_right o.last_interval.1.le
    (mul_nonneg (mul_pos (mul_pos o.pp o.ap) o.tp).le (Nat.cast_nonneg o.Bplus.card))
  rw [stock_eq] at h₂
  rw [Jstar_split,stock_eq,endWeight]
  linarith only [h₁,h₂,h₃]

theorem stock_start (hd : ∀ j ∈ o.recent, o.d j ≤ L N^4) :
    o.Jstar false S + 2*o.stock false S ≤ 456*T N*o.a*o.proposedMass := by
  have hn : o.stock false S ≤ o.Jstar false ∅ := by
    rw [Jstar_split,stock_eq,show o.stock false ∅ = 0 by simp [stock,stageLog,listLog_empty],
      sub_zero]
    refine le_add_of_le_of_nonneg (sum_le_sum (fun r _ =>
      mul_le_mul_of_nonneg_left (columnLogDet_mono _ (subset_univ _))
        (mul_pos (mul_pos o.pp o.ap) (F_pos r)).le)) ?_
    exact mul_nonneg (mul_pos (mul_pos o.pp o.ap) (F_pos _)).le (deltaJ_nonneg _ _)
  linarith only [o.Jstar_diagonal S hd,hn,o.Jstar_diagonal ∅ hd]

end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # (81). Balances attached to a current row and its predecessor. -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {N n k : ℕ}

namespace OrderData
variable (o u : OrderData N n k) (e e' : Bool) (fresh : Finset (Fin k)) (j : Fin k)


def credit := if u.f j ≤ 1 ∧ u.upperRange j then
  rowCredit N u.a (u.f j) (u.d j) else 0
def hold := if u.f j ≤ 1 ∧ u.plateau = true then T N*u.a else 0
def fund := u.credit j + u.hold j
def ageEntry := if e' = true ∧ u.f j < 1 ∧ u.upperRange j then
  (if j ∉ fresh ∧ o.stay u e e' j then 0 else agePay N (u.f j) (u.d j)) else 0
def centralEntry := if j ∈ fresh ∧ u.f j < 1/2 then u.f j else 0

theorem credit_nn (hj : j ∈ u.recent) : 0 ≤ u.credit j := by
  unfold credit
  split
  next h => exact rowCredit_nn u.lp u.ht u.ap (u.f_pos hj) h.1 h.2 (u.d_nn _)
  exact le_rfl

theorem hold_nn : 0 ≤ u.hold j := by
  unfold hold
  split
  · exact (mul_pos u.tp u.ap).le
  exact le_rfl

theorem fund_nn (hj : j ∈ u.recent) : 0 ≤ u.fund j :=
  add_nonneg (u.credit_nn j hj) (u.hold_nn _)

theorem credit_initial (hj : j ∈ u.recent) (ha : 1/T N ≤ u.a)
    (hl : T N^300 ≤ L N) : u.fund j ≤ 11001*T N*u.a := by
  have ht := u.tp
  have hp := u.lp
  have hb := u.ap
  have hm : u.hold j ≤ T N*u.a := by unfold hold;split;exact le_rfl;positivity
  unfold fund credit
  split
  next h =>
    have hf := u.f_pos hj
    have hx := ageX_bound u.ht hp (show T N^50/L N ≤ u.f j from h.2)
    have hh := age_spec hf h.1
    have hg := zero_lt_one.trans_le (piH_ge (u.f j))
    have hz : 0 ≤ ageClip N (u.f j) (u.d j) := by unfold ageClip;positivity
    have hq : ageSaved N (ageX (u.f j)) (piH (u.f j)) (ageClip N (u.f j) (u.d j)) ≤
        52*T N^7 := by
      have h₁ := mul_le_mul (show ageX (u.f j)-piH (u.f j) ≤ 3*T N by linarith only [hx,hg])
        (show ageClip N (u.f j) (u.d j) ≤ T N^6 from min_le_right _ _) hz (by positivity)
      have hn : 0 ≤ ageMain N (piH (u.f j)) := by unfold ageMain;positivity
      unfold ageSaved
      linarith only [h₁,hn,le_self_pow₀ u.tg (by decide : (7:ℕ) ≠ 0)]
    have h₁ := mul_le_mul_of_nonneg_left hq (one_div_pos.mpr hp).le
    have h₂ : ageRamp N u.a (ageX (u.f j)) ≤ 4*T N^3/L N := by
      unfold ageRamp
      split
      · refine (min_le_left _ _).trans (div_le_div_of_nonneg_right ?_ hp.le)
        linarith only [pow_pos ht 3]
      positivity
    have h₃ := mul_le_mul_of_nonneg_left h₂ ht.le
    have h₄ : 1 ≤ T N*u.a := (div_le_iff₀' ht).mp ha
    have h₅ := (pow_le_pow_right₀ u.tg (by decide : 7 ≤ 300)).trans hl
    have h₆ := (pow_le_pow_right₀ u.tg (by decide : 4 ≤ 300)).trans hl
    have h₇ : 1/L N*(52*T N^7) ≤ 52 := by field_simp;linarith only [h₅]
    have h₈ : T N*(4*T N^3/L N) ≤ 4 := by field_simp;linarith only [h₆]
    unfold rowCredit
    linarith only [hm,h₄,h₁.trans h₇,h₃.trans h₈]
  linarith only [hm,mul_pos ht hb]

theorem ageEntry_nn (hj : j ∈ u.recent) : 0 ≤ o.ageEntry u e e' fresh j := by
  unfold ageEntry
  split
  next h =>
    have hx := zero_lt_one.trans_le (ageX_ge (u.f_pos hj) h.2.1.le)
    have hh := zero_lt_one.trans_le (piH_ge (u.f j))
    have := u.tp
    unfold agePay ageMain ageClip
    split <;> positivity
  exact le_rfl
theorem centralEntry_nn (hj : j ∈ u.recent) : 0 ≤ u.centralEntry fresh j := by
  unfold centralEntry
  split;exact (u.f_pos hj).le;exact le_rfl

end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # (81). Local information retained under the change of preparation. -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {N n k : ℕ}

namespace OrderData
variable (o u : OrderData N n k) (e e' : Bool) (fresh : Finset (Fin k)) (j : Fin k)


structure StageLink (o u : OrderData N n k) (e e' : Bool) (fresh : Finset (Fin k)) : Prop where
  rate : u.a ≤ o.a
  descent : 1/T N ≤ o.a ∨ u.a = max (1/L N) (19/20*o.a)
  floor : 1/L N ≤ u.a
  scale : T N^300 ≤ L N
  final : e' = true → u.a ≤ T N/L N ∧ u.plateau = false
  prior : u.a = 1/L N → e = true
  past : e = true → o.plateau = false
  phase : u.plateau = true → o.plateau = true
  small : ∀ j ∈ u.recent, u.f j < 1 →
    j ∈ o.recent ∧ o.f j = 2*u.f j ∧ 2*u.f j ≤ 1 ∧ u.w j = o.w j ∧
    ageClip N (u.f j) (u.d j) ≤ ageClip N (o.f j) (o.d j) ∧
    (j ∈ fresh → o.plateau = true ∧ u.plateau = false)

namespace StageLink
variable {o u e e' fresh j} (h : o.StageLink u e e' fresh) (hj : j ∈ u.recent)
include h hj

theorem pay_step (hf : u.f j < 1) :
    u.a*u.f j*o.ageEntry u e e' fresh j + u.f j*u.credit j ≤
      u.f j*o.credit j + 8*u.q j := by
  obtain ⟨ho,he,hb,_,hc,hr⟩ := h.small j hj hf
  have hp := u.f_pos hj
  by_cases hu : u.upperRange j
  · have hh : o.upperRange j := hu.trans (by linarith only [he,hp])
    have hh' : o.f j ≤ 1 := he.trans_le hb
    have hv (hn : o.ageEntry u e e' fresh j ≠ 0) :
        o.ageEntry u e e' fresh j = agePay N (u.f j) (u.d j) ∧ u.a ≤ T N/L N ∧
        (u.a = 1/L N → piH (2*u.f j) ≠ piH (u.f j)) := by
      unfold ageEntry at hn ⊢
      split
      next ht =>
        split
        next ht₁ => rw [ite_eq_left ht,ite_eq_left ht₁] at hn;exact (hn rfl).elim
        next hs =>
          refine ⟨rfl,(h.final ht.1).1,?_⟩
          intro h₁ h₂
          have h₃ := h.prior h₁
          have h₄ : j ∉ fresh := fun hj =>
            Bool.false_ne_true ((h.past h₃).symm.trans (hr hj).1)
          refine hs ⟨h₄,h₃,ht.1,?_,hu,by rw [he,h₂]⟩
          refine lt_of_le_of_ne hh' (fun hy => ?_)
          rw [←he,hy] at h₂
          have hg := (age_spec hp hf.le).2
          have ha := ageX_step hp
          rw [←he,hy] at ha
          rw [←h₂] at hg
          norm_num [piH,ageX,Real.logb] at ha hg
          linarith
      next hne => simp [hne] at hn
    rw [he] at hc
    have hs := rowCredit_step u.ht u.lp h.scale o.ap u.ap h.rate h.floor
      h.descent hp hb hu (u.d_nn j) hc _ hv
    rw [credit,credit,ite_eq_left ⟨hf.le,hu⟩,ite_eq_left ⟨hh',hh⟩,he]
    linarith only [mul_le_mul_of_nonneg_left hs hp.le, u.clip_q h.floor h.scale hj hu hf.le]
  rw [ageEntry,ite_eq_right (fun h => hu h.2.2),credit,ite_eq_right (fun h => hu h.2)]
  simp only [mul_zero,add_zero]
  exact add_nonneg (mul_nonneg hp.le (o.credit_nn j ho)) (mul_nonneg (by norm_num) (u.q_pos hj).le)

theorem hold_step (hf : u.f j < 1) :
    T N*u.a*u.centralEntry fresh j + u.f j*u.hold j ≤ u.f j*o.hold j := by
  obtain ⟨_,he,hb,_,_,hr⟩ := h.small j hj hf
  have hp := (u.f_pos hj).le
  have hq := mul_le_mul_of_nonneg_left h.rate (mul_nonneg u.tp.le hp)
  have ho := mul_nonneg hp (o.hold_nn j)
  unfold centralEntry
  split
  next hn =>
    obtain ⟨h₁,h₂⟩ := hr hn.1
    rw [hold,hold,ite_eq_right (fun h => Bool.false_ne_true (h₂.symm.trans h.2)),ite_eq_left ⟨he.trans_le hb,h₁⟩]
    linarith only [hq]
  rw [mul_zero,zero_add]
  by_cases hu : u.plateau = true
  · rw [hold,hold,ite_eq_left ⟨hf.le,hu⟩,ite_eq_left ⟨he.trans_le hb,h.phase hu⟩]
    linarith only [hq]
  rw [hold,ite_eq_right (fun ht => hu ht.2),mul_zero];exact ho

end StageLink
end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # (81). Central entries, and the transfer of each assignment balance. -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {N n k : ℕ}

namespace OrderData
variable (o u : OrderData N n k) (e e' : Bool) (fresh : Finset (Fin k)) (j : Fin k)

theorem central_incoming (hj : j ∈ u.recent) (hd : u.d j ≤ L N^4) :
    o.incoming u e e' fresh false j ≤ 38*T N*(u.pick j + u.centralEntry fresh j) := by
  let I := u.intermediate.filter (o.inserted u e e' fresh false j)
  have hh : ∀ t ∈ I, F t ≤ u.pick j + u.centralEntry fresh j := by
    intro t ht
    obtain ⟨hi,hm,hn⟩ := mem_filter.mp ht
    by_cases hf : 1/2 ≤ u.f j
    · rw [pick,ite_eq_left hf]
      exact le_add_of_le_of_nonneg (F_le_one t) (u.centralEntry_nn fresh j hj)
    have ha : u.centralAt j t := (u.mem_stageRows.mp hm).2.2.2
    have hne : t ≠ u.terminalStage := by
      have := (mem_Icc.mp hi).2
      unfold terminalStage;omega
    have he := (ha.resolve_right fun h => hne h.1).2
    have ht' : ¬ t ≤ 1 := fun h => hf (le_trans
      (show (1:ℝ)/2 ≤ F t from (pow_one _).symm.trans_le (F_anti h)) he)
    have hr : j ∈ fresh := (hn.resolve_left ht').resolve_right (fun h => Bool.false_ne_true h.1)
    rw [centralEntry,ite_eq_left ⟨hr,not_le.mp hf⟩]
    exact le_add_of_nonneg_of_le (u.pick_nn _) he
  have he := F_sum I (add_nonneg (u.pick_nn j) (u.centralEntry_nn fresh j hj)) hh
  have hq : o.incoming u e e' fresh false j =
      ∑ t ∈ I, F t*Real.log (1+Manuscript.MatrixDrop.normSq (u.feat (t,false,j))) := by
    simp only [I,incoming,sum_filter,inLog,mul_ite,mul_zero]
  rw [hq]
  refine (sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (u.log_central hd t)
    (F_pos t).le)).trans ?_
  rw [←sum_mul]
  exact (mul_le_mul_of_nonneg_right he (by have := u.tp;positivity)).trans_eq (by ring)

def predecessor := if u.f j < 1 then u.f j * o.fund j else 0

theorem StageLink.transfer {o u : OrderData N n k} {e e' fresh}
    (h : o.StageLink u e e' fresh) (hj : j ∈ u.recent) :
    T N*u.a*u.centralEntry fresh j + u.a*u.f j*o.ageEntry u e e' fresh j +
      u.f j*u.fund j ≤ o.predecessor u j + 8*u.q j + 11001*(T N*u.a*u.pick j) := by
  have ht := u.tp
  have ha := u.ap
  have hp := u.pick_nn j
  have hq := u.q_pos hj
  unfold predecessor
  split
  next hf =>
    rw [fund,fund]
    linarith only [h.pay_step hj hf,h.hold_step hj hf,
      mul_nonneg (mul_pos ht ha).le hp]
  next hf =>
    have h₁ : 1/2 ≤ u.f j := by linarith only [hf]
    rw [centralEntry,ite_eq_right (fun h => h.2.not_ge h₁),pick,ite_eq_left h₁,ageEntry,
      ite_eq_right (fun h => hf h.2.1)]
    rcases eq_or_lt_of_le (le_of_not_gt hf) with hu|hu
    · have hc : u.credit j ≤ 11000*T N*u.a := by
        rw [credit,←hu]
        split
        · exact rowCredit_birth u.lp u.ht h.floor _
        positivity
      have hh : u.hold j ≤ T N*u.a := by unfold hold;split;exact le_rfl;positivity
      rw [fund,←hu]
      linarith only [hc,hh,hq]
    rw [fund,credit,ite_eq_right (fun h => hu.not_ge h.1),hold,ite_eq_right (fun h => hu.not_ge h.1)]
    linarith only [hq,mul_pos ht ha]

end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # (81). Total contribution of a row at a preparation. -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {N n k : ℕ}

namespace OrderData
variable (o u : OrderData N n k) (e e' : Bool) (fresh : Finset (Fin k)) (j : Fin k)

namespace StageLink
variable {o u e e' fresh j} (h : o.StageLink u e e' fresh) (hj : j ∈ u.recent)
  (hd : u.d j ≤ L N^4)
include h hj hd

theorem extras :
    u.a * o.incoming u e e' fresh true j ≤
      10000 * (u.joint j + u.a * u.f j * (T N * rootDebit (ageUnit N) (u.f j) +
        lowerDebit N (u.f j) + o.ageEntry u e e' fresh j)) := by
  have hp := u.f_pos hj
  have ht := u.tp
  have ha := u.ap
  have he := o.ageEntry_nn u e e' fresh j hj
  have hr := (root_law u.ageUnit_pos u.lp).spend _ hp
  have hl := (lower_law u.ht u.hl).spend _ hp
  by_cases hu : u.upperRange j
  · by_cases hh : e' = true ∧ u.f j < 1
    · refine (o.upper_incoming u e e' fresh hj hd hu (h.final hh.1).1 h.scale hh.2).trans ?_
      rw [ageEntry,ite_eq_left (show e' = true ∧ u.f j < 1 ∧ u.upperRange j from ⟨hh.1,hh.2,hu⟩)]
      exact mul_le_mul_of_nonneg_left (add_le_add (u.q_le_joint j)
        (mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_right hl) le_rfl)
          (by positivity))) (by norm_num)
    have hz : o.incoming u e e' fresh true j = 0 := by
      apply sum_eq_zero
      intro t _
      have hn : ¬o.inserted u e e' fresh true j t := by
        intro hm
        have hx : u.extraAt e' j t := (u.mem_stageRows.mp hm.1).2.2.2
        have hq := u.mem_extraRows.mp hx.2.1
        exact hh ⟨hq.1,hq.2.2.2⟩
      rw [inLog,ite_eq_right hn,mul_zero]
    have := u.joint_nn hj
    rw [hz,mul_zero];positivity
  refine (o.lower_incoming u e e' fresh hj hd hu h.final h.scale).trans ?_
  rw [add_comm (u.a*u.f j*lowerDebit N (u.f j))]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (mul_nonneg ht.le hr)).trans (le_add_of_nonneg_right he))
      (by positivity))) (by norm_num)

set_option maxHeartbeats 600000 in
theorem row :
    4*u.a*(o.incoming u e e' fresh false j + o.incoming u e e' fresh true j) +
      38*T N*u.a*u.finalRow j + 40000*(u.f j*u.fund j) ≤
    40000*o.predecessor u j + 10^9*u.fee j := by
  have ha := u.ap
  have hp := u.f_pos hj
  have ht := u.tp
  have h₁ := mul_le_mul_of_nonneg_left (o.central_incoming u e e' fresh j hj hd) ha.le
  have h₂ := h.extras hj hd
  have h₃ := h.transfer j hj
  have h₄ := mul_nonneg (mul_pos ht ha).le (u.centralEntry_nn fresh j hj)
  have h₅ := mul_nonneg (mul_pos ht ha).le (u.pick_nn j)
  have h₆ := mul_nonneg (mul_pos ht ha).le (u.finalRow_nn j)
  have h₇ := mul_nonneg (mul_pos (mul_pos ht ha) hp).le
    ((root_law u.ageUnit_pos u.lp).spend _ hp)
  have h₈ := mul_nonneg (mul_pos ha hp).le ((lower_law u.ht u.hl).spend _ hp)
  rw [fee]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,u.q_le_joint j,u.joint_nn hj]

end StageLink
end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # (81). The two sets of hypotheses for adjacent preparations. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset RealMove
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w)


def newList := if b.p.plateau = (b.proposal y).p.plateau then y.r.reassign else univ

theorem stage_adjacent :
    b.p.o.Adjacent (b.proposal y).p.o b.V.K y.r.F₁ (newList y) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold newList
    split
    next h => exact Or.inl (by rw [OrderData.lastScale,OrderData.lastScale,same_fend y h])
    exact Or.inr rfl
  · rw [b.b.law.price];rfl
  · rw [b.b.law.rate,b.b.schedule.amount]
    exact (aTwo_adjacent b.p.o.lp b.p.o.ht b.i).2
  intro j hj hn
  apply continuity y hj
  unfold newList at hn
  split at hn
  · exact hn
  exact (hn (mem_univ j)).elim

theorem stage_link (hs : T f.n^300 ≤ L f.n) :
    b.p.o.StageLink (b.proposal y).p.o b.p.final (b.proposal y).p.final (newList y) := by
  let p := (b.proposal y).p
  have hp := b.p.o.lp
  have ht := b.p.o.ht
  have ha : b.p.o.a = aTwo f.n b.i := b.b.law.rate.trans b.b.schedule.amount
  have hb : p.o.a = aTwo f.n (b.i+1) := rfl
  have h := stage_adjacent y
  refine ⟨h.rate,?_,p.lower,hs,fun h => ⟨finalTwo_le (of_decide_eq_true h),p.later h⟩,
    ?_,b.p.later,?_,?_⟩
  · rcases le_total b.i (plateauEnd f.n) with hi|hi
    · exact Or.inl (ha.symm ▸ aTwo_through hp ht hi)
    exact Or.inr (by rw [ha];exact aTwo_last_update hp hi)
  · intro hh
    rw [b.b.law.final,b.s.final_iff]
    refine ⟨b.b.law.late,?_⟩
    have hw := (aTwo_adjacent hp ht b.i).1
    rw [←hb,←ha,show p.o.a = 1/L f.n from hh,b.b.law.rate] at hw
    field_simp at hw ⊢
    linarith only [hw,ht]
  · intro h₁
    exact Bool.eq_true_of_not_eq_false fun h₂ =>
      Bool.false_ne_true ((phase_continues y h₂).symm.trans h₁)
  intro j hj hlt
  have hn : j ∉ y.r.reassign := by
    intro hr
    obtain ⟨t,ht,_⟩ := y.r.first_level hr
    have hx : p.o.f j = t := (y.r.fresh_ratio y.l.phase p.pos p.plateau ht).2
    exact hlt.not_ge ((dyadic_bounds b.s.q.star_ge
      (y.r.mem_new.mp ht).2.2.1).1.trans_eq hx.symm)
  obtain ⟨hr,hf,hg,s,ht,hc⟩ := continuity y hj hn
  obtain ⟨hw,hd⟩ := OrderData.row_clip hj hf h.price ht hc
  refine ⟨hr,hf,hg,hw,hd,?_⟩
  intro hm
  unfold newList at hm
  split at hm
  · exact (hn hm).elim
  next he =>
    have h₁ : b.p.plateau = true := Bool.eq_true_of_not_eq_false
      (fun hh => he (hh.trans (phase_continues y hh).symm))
    exact ⟨h₁,Bool.eq_false_of_not_eq_true fun hh => he (h₁.trans hh.symm)⟩

end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # (81). Summation over the actual row sets, including failed proposals. -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {N n k : ℕ}

namespace OrderData
variable (o u : OrderData N n k) (e e' : Bool) (fresh : Finset (Fin k)) (j : Fin k)


def funds := ∑ j ∈ u.recent, u.w j * u.fund j

theorem funds_nn : 0 ≤ u.funds :=
  sum_nonneg fun j hj => mul_nonneg (u.wp j hj).le (u.fund_nn j hj)

theorem funds_eq : u.p*(∑ j ∈ u.recent, u.f j * u.fund j) = u.funds := by
  rw [funds,mul_sum]
  exact sum_congr rfl fun j _ => by rw [←mul_assoc,f,mul_div_cancel₀ _ u.pp.ne']

theorem funds_initial (ha : 1/T N ≤ u.a) (hl : T N^300 ≤ L N) :
    u.funds ≤ 11001*T N*u.a*u.proposedMass := by
  rw [←u.funds_eq,proposedMass,mul_left_comm (11001*T N*u.a)]
  apply mul_le_mul_of_nonneg_left _ u.pp.le
  rw [mul_sum]
  exact sum_le_sum fun j hj => (mul_le_mul_of_nonneg_left (u.credit_initial j hj ha hl)
    (u.f_pos hj).le).trans_eq (mul_comm _ _)

theorem finalRow_sum :
    (∑ j ∈ u.recent, u.finalRow j) = u.Bplus.card * u.fend := by
  simp only [finalRow,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
    (show u.Bplus ⊆ u.recent from filter_subset _ _),sum_const,nsmul_eq_mul]

namespace StageLink
variable {o u e e' fresh} (h : o.StageLink u e e' fresh)
include h

theorem prev_sum : u.p*(∑ j ∈ u.recent, o.predecessor u j) ≤ o.funds := by
  let I := u.recent.filter fun j => u.f j < 1
  have hs : I ⊆ o.recent := fun j hj =>
    (h.small j (mem_filter.mp hj).1 (mem_filter.mp hj).2).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun j hj _ =>
    mul_nonneg (o.wp j hj).le (o.fund_nn j hj))
  simp only [predecessor,←sum_filter,mul_sum]
  apply sum_le_sum
  intro j hj
  have hw := (h.small j (mem_filter.mp hj).1 (mem_filter.mp hj).2).2.2.2.1
  rw [←mul_assoc,f,mul_div_cancel₀ _ u.pp.ne',hw]

theorem rows (hd : ∀ j ∈ u.recent, u.d j ≤ L N^4) :
    4*(u.p*u.a)*(∑ j ∈ u.recent, (o.incoming u e e' fresh false j +
      o.incoming u e e' fresh true j)) + 38*T N*u.endWeight + 40000*u.funds ≤
      40000*o.funds + 10^9*(u.p * ∑ j ∈ u.recent, u.fee j) := by
  have hh := sum_le_sum (s:=u.recent) fun j hj => h.row hj (hd j hj)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
    ←mul_sum,←mul_sum,←mul_sum,u.finalRow_sum] at hh
  have hq := mul_le_mul_of_nonneg_left hh u.pp.le
  rw [endWeight,←u.funds_eq]
  linarith only [h.prev_sum,hq]

theorem drop {K S : Finset (Fin n)} (g : o.Adjacent u S K fresh)
    (S' : Finset (Fin n)) (hd : ∀ j ∈ u.recent, u.d j ≤ L N^4) :
    u.Jstar e' S' + (2*u.stock e' S' + 40000*u.funds) ≤
      (2*o.stock e S + 40000*o.funds) + 10^9*(u.p * ∑ j ∈ u.recent, u.fee j) := by
  linarith only [stock_step e e' g,h.rows hd,u.stock_drop e' S' hd]
end StageLink
end OrderData
end Slicing.Paper
end
end

@[expose] public section

/-! # §15. Summing the five row costs in (81) -/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {N n k : ℕ}

private theorem root_covers {x f : ℝ} (hx : 0 < x) (h : x ≤ f) (hf : f ≤ 1) :
    x ≤ f*rootDebit x f := by
  have hp := hx.trans_le h
  rw [rootDebit,ite_eq_left ⟨h,hf⟩,←div_le_iff₀' hp]
  exact Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) ((div_le_one hp).mpr h)
    (by decide))

namespace OrderData
variable (o : OrderData N n k)

theorem pick_final {j : Fin k} (hj : j ∈ o.recent) :
    o.pick j + o.finalRow j ≤
      (if j ∈ o.above then 2 else 0) + 2*(o.f j*rootDebit (1/2) (o.f j)) +
      o.f j*rootDebit (1/L N) (o.f j) + o.f j*rootDebit (1/(o.M*L N*T N)) (o.f j) := by
  have hf := o.f_pos hj
  have hl := o.lp
  have ht := o.tp
  have hm := o.mp
  have nn {r : ℝ} (hr : 0 < r) : 0 ≤ o.f j*rootDebit r (o.f j) :=
    mul_nonneg hf.le ((root_law hr hl).spend _ hf)
  have h₁ := nn (by norm_num : (0:ℝ) < 1/2)
  have h₂ := nn (one_div_pos.mpr hl)
  have h₃ := nn (by positivity : 0 < 1/(o.M*L N*T N))
  rcases le_or_gt (o.f j) 1 with hu|hu
  · have hp : o.pick j ≤ 2*(o.f j*rootDebit (1/2) (o.f j)) := by
      rw [pick]
      split
      next h => linarith only [root_covers (by norm_num : (0:ℝ) < 1/2) h hu]
      exact mul_nonneg (by norm_num) h₁
    have hb : o.finalRow j ≤ o.f j*rootDebit (1/L N) (o.f j) +
        o.f j*rootDebit (1/(o.M*L N*T N)) (o.f j) := by
      rw [finalRow]
      split
      next h =>
        have hh := root_covers o.fend_pos (mem_filter.mp h).2 hu
        rw [fend] at hh ⊢
        by_cases hp : o.plateau = true
        · rw [ite_eq_left hp] at hh ⊢; exact le_add_of_le_of_nonneg hh h₃
        rw [ite_eq_right hp] at hh ⊢
        exact le_add_of_nonneg_of_le h₂ hh
      exact add_nonneg h₂ h₃
    rw [ite_eq_right (show j ∉ o.above from fun h => hu.not_gt (mem_filter.mp h).2)]
    linarith only [hp,hb]
  rw [ite_eq_left (show j ∈ o.above from mem_filter.mpr ⟨hj,hu⟩)]
  have hp : o.pick j ≤ 1 := by unfold pick;split <;> norm_num
  have hb : o.finalRow j ≤ 1 := by
    rw [finalRow]
    split
    · exact o.fend_le.trans (div_le_self zero_le_one o.hl)
    exact zero_le_one
  linarith only [hp,hb,h₁,h₂,h₃]

theorem sum_joint : (∑ j ∈ o.recent, o.joint j) = o.Q+o.Dlow := by
  simp only [joint,sum_add_distrib]
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
    (show o.C \ o.B ⊆ o.recent from sdiff_subset.trans (filter_subset _ _))]
  rfl

theorem sum_debit (g : ℝ → ℝ) :
    o.p*(∑ j ∈ o.recent, o.f j*g (o.f j)) = o.usage g := by
  rw [mul_sum,usage]
  exact sum_congr rfl fun j _ => by rw [←mul_assoc,f,mul_div_cancel₀ _ o.pp.ne']

theorem stage_fee :
    o.p*(∑ j ∈ o.recent, o.fee j) ≤
      T N*(2*(o.a*(o.p*o.above.card))+2*(o.a*o.usage (rootDebit (1/2)))+
        o.a*o.usage (rootDebit (1/L N)) + o.a*o.usage (rootDebit (1/(o.M*L N*T N))) +
        o.a*o.usage (rootDebit (ageUnit N))) + o.a*o.usage (lowerDebit N) +
        o.p*(o.Q+o.Dlow) := by
  have h₁ := mul_le_mul_of_nonneg_left (sum_le_sum (fun _ hj => o.pick_final hj)) o.pp.le
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,o.sum_high,←mul_sum,
    mul_add,mul_add,mul_add,mul_add,mul_left_comm o.p 2,o.sum_debit,o.sum_debit,o.sum_debit] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_pos o.tp o.ap).le
  simp only [fee,mul_assoc o.a (o.f _),sum_add_distrib,←mul_sum,o.sum_joint]
  rw [mul_add,mul_add,mul_left_comm o.p (T N*o.a),mul_left_comm o.p o.a,
    o.sum_debit,mul_add o.p,mul_add o.p,o.sum_debit]
  linarith only [h₂]

end OrderData
end Slicing.Paper

namespace Slicing.Paper.Correction.Dyadic.LateNode.Prefix
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w) (t : Prefix a C₀ b)

theorem total_stageFee (hc : 1 ≤ C₀) :
    t.total (b.proposal y) Packet.stageFee ≤
      5000*T f.n*t.massBudget y + t.total (b.proposal y) Packet.jointRows := by
  let m := a.s.q.M
  have hm : 0 < m := zero_lt_one.trans_le a.s.q.hm
  have hl := a.p.o.lp
  have ht := a.p.o.tp
  have hh : t.total (b.proposal y) Packet.stageFee ≤
      t.total (b.proposal y) (fun u =>
        T f.n*(2*u.highWeighted + 2*Packet.bill (rootDebit (1/2)) u +
          Packet.bill (rootDebit (1/L f.n)) u +
          Packet.bill (rootDebit (1/(m*L f.n*T f.n))) u +
          Packet.bill (rootDebit (ageUnit f.n)) u) + Packet.bill (lowerDebit f.n) u +
          u.jointRows) := by
    apply t.total_mono_M y
    intro u h
    change u.p.o.M = m at h
    rw [←h]
    exact u.p.o.stage_fee
  rw [total_add,total_add,total_mul,total_add,total_add,total_add,total_add,total_mul,total_mul] at hh
  have hw := t.weighted_usage y (lower_law a.p.o.ht a.p.o.hl) hc
  simp only [zero_mul,add_zero] at hw
  change _ ≤ 4000*T f.n*t.massBudget y at hw
  refine hh.trans (add_le_add ?_ le_rfl)
  have he := add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (t.total_high_weighted y hc) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (t.root_sum y hc (1/2) (by norm_num)) (by norm_num : (0:ℝ) ≤ 2)))
    (t.root_sum y hc (1/L f.n) (by positivity)))
    (t.root_sum y hc (1/(m*L f.n*T f.n)) (by positivity)))
    (t.root_sum y hc _ a.p.o.ageUnit_pos)
  linarith only [mul_le_mul_of_nonneg_left he ht.le,hw,mul_nonneg ht.le (t.massBudget_nn y hc)]

end Slicing.Paper.Correction.Dyadic.LateNode.Prefix
end
end

@[expose] public section

/-! # (81). The second determinant on an arbitrary prefix. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset RealMove
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ C₀ : ℝ}
  {a b : LateNode f z Λ₀ C C' A H ε c₁}
  {w : Move b.s.data} (y : b.b.Bundle w)

namespace Packet
variable (u : Packet f z C)
def savings := 2*u.p.o.stock u.p.final u.v.K + 40000*u.p.o.funds
theorem savings_nn : 0 ≤ u.savings :=
  add_nonneg (mul_nonneg (by norm_num) (u.p.o.stock_nn _ _))
    (mul_nonneg (by norm_num) u.p.o.funds_nn)
end Packet

theorem second_next (hs : T f.n^300 ≤ L f.n) :
    (b.proposal y).secondDrop + (b.proposal y).savings ≤
      b.previous.savings + 10^9*(b.proposal y).stageFee :=
  (stage_link y hs).drop (stage_adjacent y) (b.proposal y).v.K
    ((b.proposal y).d_bound ((StageState.width C C').trans b.b.par.hC))

theorem second_start (hs : T f.n^300 ≤ L f.n)
    (ha : b.p.plateau = true) :
    b.previous.secondDrop + b.previous.savings ≤ 10^9*T f.n*Prefix.firstBill b := by
  have hn : b.p.final = false := Bool.eq_false_of_not_eq_true fun h =>
    Bool.false_ne_true ((b.p.later h).symm.trans ha)
  have he := b.prev_plateau ha
  have h₁ := b.p.o.stock_start b.V.K (b.previous.d_bound
    ((StageState.width C C').trans b.b.par.hC))
  have h₂ := b.p.o.funds_initial he.ge hs
  change b.p.o.Jstar b.p.final b.V.K +
    (2*b.p.o.stock b.p.final b.V.K + 40000*b.p.o.funds) ≤ _
  rw [hn,Prefix.firstBill]
  linarith only [h₁,h₂,mul_nonneg (mul_pos b.p.o.tp b.p.o.ap).le b.p.o.proposedMass_nn]

namespace Prefix
variable (t : Prefix a C₀ b)

theorem second_telescope (hs : T f.n^300 ≤ L f.n)
    (ha : a.i = plateauStart f.n+⌈150*T f.n⌉₊) :
    t.total (b.proposal y) Packet.secondDrop + (b.proposal y).savings ≤
      10^9*T f.n*firstBill a + 10^9*t.total (b.proposal y) Packet.stageFee := by
  induction t with
  | start =>
    rw [total_eq,total_eq,sum_start,sum_start,zero_add,zero_add]
    have hu := second_start hs (first_plateau y ha).1
    linarith only [hu,second_next y hs,a.previous.stageFee_nn]
  | @step b t w₀ y' q hp hb ih =>
    rw [total_step,total_step]
    have hu := second_next y hs
    rw [show (b.child y' q hp hb).previous = b.proposal y' from rfl] at hu
    linarith only [ih y',hu]

def secondFactor (D C c₁ M C₀ : ℝ) :=
  10^13*(1+budgetFactor D C c₁ M C₀)

theorem secondFactor_ge {D M : ℝ} (hd : 0 ≤ D) (hC : 1 ≤ C) (hm : 1 ≤ M)
    (hc : 1 ≤ C₀) : 10^9 ≤ secondFactor D C c₁ M C₀ := by
  rw [secondFactor]
  linarith only [budgetFactor_nn (c₁:=c₁) hd hC hm hc]

theorem eq81 (hs : T f.n^300 ≤ L f.n)
    (ha : a.i = plateauStart f.n+⌈150*T f.n⌉₊) (hc : 1 ≤ C₀) {D : ℝ} (hd : 0 ≤ D)
    (he : a.p.s.q.firstMass+a.p.r.charged ≤ T f.n*(D*(a.s.q.p*a.s.q.B))) :
    let R := secondFactor D C c₁ a.s.q.M C₀
    t.total (b.proposal y) Packet.secondDrop ≤
      T f.n*(R*t.pending y) + R*t.total (b.proposal y) Packet.jointRows := by
  have hC : 1 ≤ C := by linarith only [a.large]
  have h₁ : firstBill a ≤ t.massBudget y :=
    le_add_of_nonneg_right (mul_nonneg (lateFactor_nn hc a) (t.pending_nn y))
  have h₂ := t.massBudget_le y hd he
  have h₃ := t.massBudget_nn y hc
  have h₄ : 0 ≤ t.total (b.proposal y) Packet.jointRows := sum_nonneg fun _ _ => Packet.joint_nn _
  have hr := mul_le_mul_of_nonneg_right (secondFactor_ge (c₁:=c₁) hd hC a.s.q.hm hc) h₄
  have ht := a.p.o.tp.le
  dsimp only [secondFactor] at hr ⊢
  linarith only [hr,t.second_telescope y hs ha,(b.proposal y).savings_nn,
    t.total_stageFee y hc,mul_le_mul_of_nonneg_left h₁ ht,mul_le_mul_of_nonneg_left h₂ ht,
    mul_nonneg ht h₃,mul_nonneg ht (t.pending_nn y)]

end Prefix
end Slicing.Paper.Correction.Dyadic.LateNode
end
end

@[expose] public section

/-! # Completion of the geometric induction.
All constants are chosen before passing to a sufficiently large member
of the countersequence. In particular the coefficient in (81) and the
one bounding all the weighted sums are independent of the dimension. -/
noncomputable section
set_option autoImplicit false
namespace Slicing.Paper.Run
open Correction.Dyadic Correction.Dyadic.Fixed
open Correction.Dyadic.LateNode Correction.Dyadic.LateNode.Prefix

theorem construction : Construction := by
  obtain ⟨C,c₁,cR,c,α,Cf,Ch,ε,m,r,K,hc,_,hrates⟩ := choose_rates
  let F := endpointFactor C m.C' c₁ m.v.K
  let D := firstWeight C c₁ m.M
  let R := secondFactor D C c₁ m.M m.C₀
  let G := chargeFactor D C m.C' c₁ m.M m.C₀ K (1/m.cτ) F R m.v.K
  apply construction_of_rates (J:=10000) (K:=K) (G:=G) r le_rfl
  intro f h hs a e
  have hC : 1 ≤ C := by linarith only [a.large]
  have hM : 1 ≤ m.M := e.valid.mass ▸ a.s.q.hm
  have hd : 0 ≤ D := by
    have := zero_lt_one.trans_le hC
    unfold D firstWeight massK
    positivity
  have hf : 0 ≤ F := endpointFactor_nn (zero_lt_one.trans_le hC)
  have hR : 0 ≤ R := (by norm_num : (0:ℝ) ≤ 10^9).trans (secondFactor_ge hd hC hM hc)
  have hG : 0 ≤ G := chargeFactor_nn hd hC hM hc (one_div_pos.mpr m.tpos) hf hR
  obtain ⟨hmarks,hsmall,habsorb⟩ := hrates h ((le_max_left _ _).trans hs) e
  have hcut := ((le_max_right _ _).trans hs).trans_eq
    (rpow_varsigma (by linarith only [f.logs]) h.big).symm
  have hh : ClosingRates a m.C₀ K F G :=
    ⟨hc,hmarks,hf,hsmall,habsorb,hcut,hG⟩
  refine ⟨e.charges r hh hR ?_ h.bigL le_rfl,hh⟩
  intro b t _ w y
  have hh := t.eq81 y h.bigL e.index hc hd e.full
  rw [e.valid.mass] at hh
  exact hh

end Slicing.Paper.Run
end
end
