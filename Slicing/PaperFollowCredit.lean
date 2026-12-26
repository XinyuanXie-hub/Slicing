module

public import Slicing.PaperOutgoingSignedSum
public import Slicing.PaperProbeClippedSum

@[expose] public section

/-! §10. All heavy rows match at every test, including the small tests. -/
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

set_option maxHeartbeats 1200000 in
theorem Signed.heavy_residual (hsg : Signed P A ε H c)
    {Y : Fin n → ℝ} (hy : c.matched z.D 4 K t Y)
    {j : Fin k} (hh : j ∈ o.heavy) (hn : j ∈ s.nonfalls w) :
    |c.signing.fallResidual c.ζ Y j| ≤ 3*tolerance N := by
  let E := LateSign.terminal (d.paddedChain z.hd K) z.D
  have hj : j ∈ o.Bplus ∩ s.nonfalls w :=
    mem_inter.mpr ⟨o.B_subset_Bplus (mem_filter.mp hh).1,hn⟩
  have units (x : Fin n → ℝ) : s.d.v j ⬝ᵥ x / s.target j = s.rows.c j ⬝ᵥ x := by
    simp only [RowData.c,MaxInput.rows,dotProduct,div_mul_eq_mul_div,← sum_div]
  have he : |s.d.v j ⬝ᵥ (E *ᵥ c.ξ) / s.target j| ≤ tolerance N := by
    obtain ⟨i,a,hrow,hb⟩ := hsg.tails.last j hj
    rw [units,dotProduct_mulVec,show s.rows.c j ᵥ* E = _ from hrow,
      smul_dotProduct,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (c.auxiliary i) (abs_nonneg a)).trans hb
  have hg : |s.d.v j ⬝ᵥ c.G / s.target j| ≤ tolerance N := by
    obtain ⟨a,hrow,hb⟩ := hsg.tails.shift j hj
    rw [units,hrow,smul_dotProduct,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (c.gaussian j) (abs_nonneg a)).trans (by linarith only [hb])
  have hm : |(c.parts (E *ᵥ c.ξ)).mismatch Y j / s.target j| ≤ tolerance N := by
    obtain ⟨y,y',hy',rfl⟩ := hy.1
    have hA : (d.paddedChain z.hd K).A j = s.rows.c j := by
      rw [d.padded_A,hsg.agree j (mem_filter.mp (mem_inter.mp hj).1).1 (mem_filter.mp hn).1]
    have hδ := dyadic_count d z.hd (padded K) (extend o.c) q (budget_of_coord o hsg.size)
    rw [card_range] at hδ
    exact (choice_match c hsg.stack.scalar hy' ((d.paddedChain z.hd K).price_height
      z.D d.group z.hd q.hm (d.group_height z.D)) j hA (Or.inl (mem_union_left _ hh))).trans hδ
  have hr : c.signing.fallResidual c.ζ Y j =
      s.d.v j ⬝ᵥ (E *ᵥ c.ξ) / s.target j + s.d.v j ⬝ᵥ c.G / s.target j -
        (c.parts (E *ᵥ c.ξ)).mismatch Y j / s.target j := by
    have hd : c.signing.delta j = s.d.v j ⬝ᵥ c.ξ + s.d.v j ⬝ᵥ c.ζ + s.d.v j ⬝ᵥ c.G := c.delta j
    rw [Signing.fallResidual,hd,Signing.FallParts.mismatch]
    simp only [Reserved.Data.Choice.parts]
    ring
  rw [hr]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add he hg)) hm).trans_eq (by ring))

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! §10. Summing the absolute errors on retained heavy nonfalls. -/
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

def heavySet (o : OrderData N n k) := x.retained o ∩ (o.heavy ∩ s.nonfalls w)

theorem Signed.heavy_diff (hsg : Signed P A ε H c)
    (hy : c.matched z.D 4 K t x.Y) {j : Fin k} (hj : j ∈ heavySet x o) :
    c.signing.diff63 x.Y j ≤
      (2/s.c₁)*(3*tolerance N + (eta N z.D)^2*o.q j + (input.Z 0 j ⬝ᵥ c.ζ)^2)
      + 1/(N:ℝ)^14 := by
  obtain ⟨hh,hn⟩ := mem_inter.mp (mem_inter.mp hj).2
  have ho := (mem_filter.mp hn).1
  have ht : 0 < s.target j := (q.hr.ordinary_target ho).1
  have he := hsg.num.recent j (mem_filter.mp (mem_filter.mp hh).1).1 ho
  rw [one_mul] at he
  have hζ : |s.d.v j ⬝ᵥ c.ζ / s.target j| ≤
      (eta N z.D)^2 * o.q j + (input.Z 0 j ⬝ᵥ c.ζ)^2 := by
    have he' : s.d.v j ⬝ᵥ c.ζ / s.target j = s.rows.c j ⬝ᵥ c.ζ := by
      simp only [RowData.c,MaxInput.rows,dotProduct,div_mul_eq_mul_div,← sum_div]
    have eq := Real.sq_sqrt (scale_pos o z.hd j).le
    have hl := scale_le o z.D j
    rw [max_eq_right (o.heavy_q_floor q.ha' hh)] at hl
    rw [he',he,smul_dotProduct,smul_eq_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hw := sq_nonneg (Real.sqrt (o.uSq z.D j)-|input.Z 0 j ⬝ᵥ c.ζ|)
    rw [sub_sq,eq,sq_abs] at hw
    linarith only [hw,hl,sq_nonneg (input.Z 0 j ⬝ᵥ c.ζ),scale_pos o z.hd j]
  have hid : c.signing.delta j/w.g j - c.signing.fallRatio x.Y j =
      (s.inUnits w j)⁻¹ * (c.signing.fallResidual c.ζ x.Y j + s.d.v j ⬝ᵥ c.ζ/s.target j) := by
    rw [Signing.fallRatio,Signing.fallResidual,MaxInput.inUnits,← add_div,← div_eq_inv_mul,
      div_div_div_cancel_right₀ ht.ne',← sub_div]
    ring
  rw [Signing.diff63,hid,abs_mul]
  refine add_le_add (mul_le_mul (unit_inv q.hr hn) ((abs_add_le _ _).trans ?_)
    (abs_nonneg _) (div_nonneg (by norm_num) q.hr.constants.1.le)) le_rfl
  rw [add_assoc]
  exact add_le_add (hsg.heavy_residual hy hh hn) hζ

theorem heavy_card (ha : 1/L N ≤ o.a) {S : Finset (Fin k)} (hS : S ⊆ o.heavy) :
    (S.card:ℝ) ≤ L N*o.Q := by
  have hl := o.lp
  have hc : S ⊆ o.recent := fun j hj => (mem_filter.mp (mem_filter.mp (hS hj)).1).1
  rw [OrderData.Q,mul_sum,← mul_one (S.card:ℝ),← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hc
    (fun i hi _ => mul_nonneg hl.le (o.q_pos hi).le))
  refine sum_le_sum fun j hj => ?_
  rw [mul_comm]
  exact (div_le_iff₀ hl).mp (o.heavy_q_floor ha (hS hj))

theorem heavy_member {j : Fin k} (hj : j ∈ heavySet x o) :
    j ∈ o.B ∧ j ∈ s.nonfalls w :=
  ⟨(mem_filter.mp (mem_inter.mp (mem_inter.mp hj).2).1).1,(mem_inter.mp (mem_inter.mp hj).2).2⟩

def heavyFactor (c : input.Choice) (D : ℝ) :=
  1013*((2/s.c₁)*(L N*o.Q*(3*tolerance N)+(eta N D)^2*o.Q+
    415000*input.reserveFactor*c.signing.X) + k*(1/(N:ℝ)^14))

def heavyPayment (D : ℝ) (b : ℕ) :=
  heavyFactor c D + c.signing.rowCoeff b * ((2/s.c₁)^2 * rows (o.restrict K) o.C x.Y)

set_option maxHeartbeats 1200000 in
theorem Signed.heavy_sum (hsg : Signed P A ε H c)
    (hy : c.matched z.D 4 K t x.Y) (hl : s.late = true) (hc : 0 ≤ s.cp) (b : ℕ) :
    (∑ j ∈ heavySet x o, (c.signing.keptErr o ∅ c.Yb t x.Y 0 j +
      c.signing.rowCoeff b*(c.signing.fallRatio x.Y j)^2)) ≤ heavyPayment x z.D b := by
  let V := heavySet x o
  have hh : V ⊆ o.heavy := inter_subset_right.trans inter_subset_left
  have hn : V ⊆ s.nonfalls w := inter_subset_right.trans inter_subset_right
  have hb : V ⊆ o.B := hh.trans (filter_subset _ _)
  have hr : V ⊆ o.recent := hb.trans (filter_subset _ _)
  have hC := hb.trans (o.B_subset_Bplus.trans (o.Bplus_subset_C q.hm))
  have ha := q.hr.constants.1
  have ht := tolerance_pos o.lp
  have h₁ := heavy_card q.ha' hh
  have h₂ : (∑ j ∈ V, o.q j) ≤ o.Q :=
    sum_le_sum_of_subset_of_nonneg hr (fun j hj _ => (o.q_pos hj).le)
  have h₃ : (∑ j ∈ V, (input.Z 0 j ⬝ᵥ c.ζ)^2) ≤
      415000*input.reserveFactor*c.signing.X :=
    (sum_le_sum fun _ _ => le_add_of_nonneg_right (sq_nonneg _)).trans (c.pairMoment_sum V)
  have h₄ : (V.card:ℝ) ≤ k := by exact_mod_cast (card_le_univ V).trans_eq (Fintype.card_fin _)
  rw [sum_add_distrib,← mul_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    (c.signing.fallRatio_total x.Y q.hr hsg.agree hC hn) (c.signing.rowCoeff_nn b hc))
  have hu (j) (hj : j ∈ V) :
      c.signing.keptErr o ∅ c.Yb t x.Y 0 j ≤ 1013*c.signing.diff63 x.Y j := by
    have hf : j ∉ c.signing.passingFalls := fun hf =>
      (mem_filter.mp (hn hj)).2 (mem_filter.mp (mem_inter.mp hf).1).2
    have hx : j ∉ c.signing.linearRows o ∅ := by
      rw [Signing.linearRows,hl]
      exact fun h => (mem_sdiff.mp h).2 (hb hj)
    simp only [Signing.keptErr,ite_eq_right hf,ite_eq_right hx,ite_eq_left (hh hj),Signing.heavyErr]
    split
    · have he : 0 ≤ c.signing.diff63 x.Y j := by unfold Signing.diff63; positivity
      linarith only [he]
    exact le_rfl
  refine (sum_le_sum hu).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (sum_le_sum fun j hj => hsg.heavy_diff x hy (show j ∈ V from hj)).trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [mul_left_comm (3:ℝ) (V.card:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 3*tolerance N by positivity))
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))) h₃) (by positivity))
    (mul_le_mul_of_nonneg_right h₄ (show 0 ≤ 1/(N:ℝ)^14 by positivity))

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! §10. Partition of all retained ordinary nonfalls. -/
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

abbrev linearSet (o : OrderData N n k) := x.retained o ∩ c.signing.linearRows o ∅

theorem remaining_partition (hl : s.late = true) :
    x.retained o \ c.signing.passingFalls = linearSet x o ∪ (heavySet x o ∪ x.signedSet o) := by
  apply Finset.ext
  intro j
  have hp (hj : j ∈ x.retained o) :
      j ∉ c.signing.passingFalls ↔ j ∈ s.nonfalls w := by
    obtain ⟨hs,ho⟩ := mem_inter.mp (mem_filter.mp hj).1
    constructor
    · intro h'
      refine mem_filter.mpr ⟨ho,fun hf => ?_⟩
      exact h' (mem_inter.mpr ⟨mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨ho,(c.signing.mem_ordinary.mp hs).1⟩,hf⟩,hs⟩)
    intro hn h'
    exact (mem_filter.mp hn).2 (mem_filter.mp (mem_inter.mp h').1).2
  by_cases hj : j ∈ x.retained o
  · have hh : j ∈ o.heavy → j ∈ o.B := fun h' => (mem_filter.mp h').1
    simp only [linearSet,heavySet,Signing.Chosen.signedSet,rows64,c.signing.linearRows_late o ∅ hl,
      mem_sdiff,mem_inter,mem_union,hj,hp hj,x.retained_sub o hj]
    tauto
  simp [hj,linearSet,heavySet,Signing.Chosen.signedSet]

def linearExcess (o : OrderData N n k) (b : ℕ) :=
  ∑ j ∈ linearSet x o, (c.signing.linErr t x.Y 0 j +
    8*|((s.d.v j ⬝ᵥ x.Y)-c.signing.fixedShift o c.Yb j)/w.g j| *
      |(c.signing.test64 t j).1| + c.signing.rowCoeff b*(c.signing.fallRatio x.Y j)^2)

set_option maxHeartbeats 1400000 in
include g in
theorem SignedRaw.remaining {U : Semis d z K w r} (hu : SignedRaw U c)
    (hU : Controls d z K w r U) (hsg : Signed P A ε H c)
    (hc : (2/s.c₁)*(4*signingConstant)*eta N z.D ≤ 1)
    (hy : c.matched z.D 4 K t x.Y) (b : ℕ) :
    x.remainingRows o c.Yb b ≤
      linearExcess x o b + (heavyPayment x z.D b + signedPayment x z.D b) := by
  have hl := h.late
  have h₁ : Disjoint (linearSet x o) (heavySet x o ∪ x.signedSet o) := by
    refine disjoint_left.mpr fun j hj hj' => ?_
    have hj := (mem_inter.mp hj).2
    rw [c.signing.linearRows_late o ∅ hl] at hj
    refine (mem_sdiff.mp hj).2 ?_
    rcases mem_union.mp hj' with hj'|hj'
    · exact (heavy_member x hj').1
    exact (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hj').2).1).1
  have h₂ : Disjoint (heavySet x o) (x.signedSet o) :=
    disjoint_left.mpr fun _ hj hj' =>
      (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hj').2).1).2 (mem_inter.mp (mem_inter.mp hj).2).1
  rw [Signing.Chosen.remainingRows,remaining_partition x hl,sum_union h₁,sum_union h₂]
  refine add_le_add ?_ (add_le_add (hsg.heavy_sum x hy hl h.cp b) (hu.total g x hU hsg hc hy b))
  refine le_of_eq (sum_congr rfl fun j hj => ?_)
  have hlin := (mem_inter.mp hj).2
  have hn := (c.signing.mem_linearRows o ∅ hlin).2
  have hf : j ∉ c.signing.passingFalls := fun hf =>
    (mem_filter.mp hn).2 (mem_filter.mp (mem_inter.mp hf).1).2
  rw [Signing.keptErr,ite_eq_right hf,ite_eq_left hlin]

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! §10. Bounds on all linear rows outside B, including old rows. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Finset Matrix LiftEnergy Slicing.Frame Signing.Chosen
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data}
  {C μ : ℝ} {K : Finset (Fin n)} {r : Proposal s.q s.rows}
  {d : LogData n k} (u : Signing s w r) (t : d.Test)

def lowFrame (s : MaxInput N n k ι) (o : OrderData N n k) (C : ℝ) :=
  4/s.c₁^2 * (4*C*o.p*(1/L N) + C*s.q.p/L N^20)

theorem low_frame (hr : s.q.Rows s.rows s.c₁ C μ) (hp : o.Prepared C)
    (ha : o.Agrees K s) (hcov : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    (hl : s.late = true) (Y : Fin n → ℝ) :
    (∑ j ∈ s.nonfalls w \ o.B, (normals w j ⬝ᵥ Y)^2) ≤
      lowFrame s o C * ∑ i, Y i^2 := by
  have h₁ := light_restrict hp (o.fend_lower.trans o.fend_le)
    (div_le_self zero_le_one o.hl) K Y
  have h₂ := hr.old_frame (s.late_iff.mp hl) Y
  have he : o.recent \ o.B = o.recent.filter (fun j => o.f j < 1/L N) := by
    ext j
    simp only [mem_sdiff,OrderData.B,mem_filter,←not_le]
    tauto
  rw [←he] at h₁
  simp only [normal_dot]
  refine (uncovered hr ha hcov o.B Y).trans ?_
  rw [lowFrame,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)

theorem low_sum {I : Finset (Fin k)} (hI : I ⊆ s.nonfalls w \ o.B)
    (hr : s.q.Rows s.rows s.c₁ C μ) (hp : o.Prepared C)
    (ha : o.Agrees K s) (hcov : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows) (hl : s.late = true) :
    (∑ j ∈ I, u.testSize63 t j) ≤ lowFrame s o C * t.N := by
  refine (sum_le_sum_of_subset_of_nonneg hI (fun j _ _ => u.testSize63_nn t j)).trans ?_
  have hv (j : Fin k) :
      u.testSize63 t j = (normals w j ⬝ᵥ t.D)^2 + quad t.S (normals w j) := by
    rw [← u.test64_norm,← normal_test u t j]
    simp only [Real.sq_sqrt (quad_nn t.ok.2.1 _)]
  have hf := low_frame (w:=w) hr hp ha hcov hl
  simp only [hv,sum_add_distrib,LogData.Test.N,mul_add]
  refine add_le_add (hf t.D) ?_
  obtain ⟨U,hU⟩ := factor t.ok.2.1
  simp only [← hU,gram_quad,gram_trace]
  rw [sum_comm,show (∑ i, ∑ j, U i j ^2) = (∑ j, ∑ i, U i j ^2) from sum_comm,mul_sum]
  exact sum_le_sum fun j _ => hf (fun i => U i j)

theorem low_mixed {I : Finset (Fin k)} {v : Fin k → ℝ} {B H : ℝ}
    (hv : (∑ j ∈ I, v j ^2) ≤ B) (hh : (∑ j ∈ I, u.testSize63 t j) ≤ H) :
    (∑ j ∈ I, |v j| * Real.sqrt (u.testSize63 t j)) ≤ Real.sqrt (B*H) := by
  have hn : 0 ≤ B := (sum_nonneg fun _ _ => sq_nonneg _).trans hv
  have he : (∑ j ∈ I, Real.sqrt (u.testSize63 t j)^2) ≤ H := by
    simpa only [Real.sq_sqrt (u.testSize63_nn t _)] using hh
  have he' : (∑ j ∈ I, |v j|^2) ≤ B := by simpa only [sq_abs] using hv
  exact Real.le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq I _ _).trans (mul_le_mul he' he
    (sum_nonneg fun _ _ => sq_nonneg _) hn))

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! §10. A single inequality covers both Taylor regimes on the linear rows. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Finset Matrix
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {d : LogData n k} (u : Signing s w r) (t : d.Test)
  {a b c v T : ℝ}

private theorem low_aux (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ a+|v|)
    (hc : |c| ≤ Real.sqrt T) (hT : 0 ≤ T) :
    (if 1/4 < |c| then 6*b + 0 + 52*b*|c| else 1000*b*min 1 T) + 8*|v| *|c| ≤
      1000*a*T + 1010*(|v| *Real.sqrt T) := by
  have hx := Real.sq_sqrt hT
  have hs := Real.sqrt_nonneg T
  have h₁ := mul_le_mul_of_nonneg_left hc (abs_nonneg v)
  split
  next hh =>
    have h₂ := mul_le_mul_of_nonneg_left hc hb
    have h₃ := mul_le_mul_of_nonneg_left hh.le hb
    have h₄ : Real.sqrt T ≤ 4*T := by
      linarith only [hx,mul_le_mul_of_nonneg_left (hh.le.trans hc) hs]
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right h hs,
      mul_le_mul_of_nonneg_left h₄ ha,mul_nonneg ha hT,mul_nonneg (abs_nonneg v) hs]
  have h₂ : min 1 T ≤ Real.sqrt T := by
    rcases le_total 1 T with h|h
    · exact (min_le_left _ _).trans (Real.le_sqrt_of_sq_le (by simpa using h))
    exact (min_le_right _ _).trans (Real.le_sqrt_of_sq_le (by simpa [sq] using mul_le_of_le_one_right hT h))
  have h₃ := mul_le_mul_of_nonneg_right h (le_min zero_le_one hT)
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (abs_nonneg v),
    mul_le_mul_of_nonneg_left (min_le_right 1 T) ha,mul_nonneg (abs_nonneg v) hs]

def vary (u : Signing s w r) (o : OrderData N n k) (Yb Y : Fin n → ℝ) (j : Fin k) :=
  ((s.d.v j ⬝ᵥ Y) - u.fixedShift o Yb j)/w.g j

theorem low_taylor {j : Fin k} {o : OrderData N n k} {Yb Y : Fin n → ℝ} {δ δ' : ℝ}
    (hδ : |u.delta j / w.g j| ≤ δ)
    (hfix : |u.fixedShift o Yb j/w.g j| ≤ δ') :
    u.linErr t Y 0 j + 8*|vary u o Yb Y j| *|(u.test64 t j).1| ≤
      1000*(δ+δ'+1/(N:ℝ)^14)*u.testSize63 t j +
      1010*(|vary u o Yb Y j| *Real.sqrt (u.testSize63 t j)) := by
  have ha := (abs_nonneg _).trans hδ
  have hb := (abs_nonneg _).trans hfix
  have he : u.diff63 Y j ≤ δ+δ'+1/(N:ℝ)^14+|vary u o Yb Y j| := by
    have h₀ : u.fallRatio Y j = u.fixedShift o Yb j/w.g j + vary u o Yb Y j := by
      rw [Signing.fallRatio,vary,sub_div]; ring
    rw [Signing.diff63,h₀,← sub_sub]
    linarith only [add_le_add ((abs_sub _ _).trans (add_le_add hδ hfix))
      (le_refl |vary u o Yb Y j|),abs_sub (u.delta j / w.g j-u.fixedShift o Yb j/w.g j)
        (vary u o Yb Y j)]
  have ht := u.testSize63_nn t j
  have hc : |(u.test64 t j).1| ≤ Real.sqrt (u.testSize63 t j) := by
    rw [←u.test64_norm,←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  exact low_aux (by positivity) (by unfold Signing.diff63; positivity) he hc ht

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! §10. Variable corrections and the linear Taylor rows. -/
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

theorem linear_subset (hl : s.late = true) : linearSet x o ⊆ s.nonfalls w \ o.B := by
  intro j hj
  have hh := (mem_inter.mp hj).2
  rw [c.signing.linearRows_late o ∅ hl] at hh
  exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hh).1).2,(mem_sdiff.mp hh).2⟩

def squareRows (K : Finset (Fin n)) (o : OrderData N n k) (Y Z : Fin n → ℝ) :=
  rows (o.restrict K) o.C Z +
    (rows (o.restrict K) (o.recent \ o.C) Y + rows s.rows.c s.q.oldRows Y)

open Signing.Chosen
theorem variation (ha : o.Agrees K s)
    (hcov : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows) (hl : s.late = true) :
    (∑ j ∈ linearSet x o, vary c.signing o c.Yb x.Y j ^ 2) ≤
      4/s.c₁^2 * squareRows (s:=s) K o x.Y (x.Y-c.Yb) := by
  let V := linearSet x o
  let f (j) := vary c.signing o c.Yb x.Y j^2
  have hn : V ⊆ s.nonfalls w := (linear_subset x hl).trans sdiff_subset
  have hs : (∑ j ∈ V ∩ o.C, f j) ≤ 4/s.c₁^2 * rows (o.restrict K) o.C (x.Y-c.Yb) := by
    unfold rows
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show V ∩ o.C ⊆ o.C from inter_subset_right)
      (fun _ _ _ => by positivity))
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hV,hC⟩ := mem_inter.mp hj
    rw [ha j (mem_filter.mp hC).1 (mem_filter.mp (hn hV)).1]
    simpa only [f,vary,Signing.fixedShift,hl,true_and,ite_eq_left hC,dotProduct_sub] using
      units_estimate q.hr (hn hV) (x.Y-c.Yb)
  have he : (∑ j ∈ V \ o.C, f j) ≤ 4/s.c₁^2 *
      (rows (o.restrict K) (o.recent \ o.C) x.Y + rows s.rows.c s.q.oldRows x.Y) := by
    refine le_trans ?_ (uncovered (w:=w) q.hr ha hcov o.C x.Y)
    have hv : V \ o.C ⊆ s.nonfalls w \ o.C := sdiff_subset_sdiff hn (Subset.refl _)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => sq_nonneg _))
    refine sum_le_sum fun j hj => ?_
    simp only [f,vary,Signing.fixedShift,hl,true_and,ite_eq_right (mem_sdiff.mp hj).2,sub_zero,le_refl]
  rw [squareRows,mul_add]
  exact le_trans (sum_inter_add_sum_sdiff V o.C f).symm.le (add_le_add hs he)

theorem fullVariation (ha : o.Agrees K s)
    (hcov : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows) (hl : s.late = true) :
    (∑ j ∈ linearSet x o, (c.signing.fallRatio x.Y j)^2) ≤
      4/s.c₁^2 * squareRows (s:=s) K o x.Y x.Y := by
  have hn : linearSet x o ⊆ s.nonfalls w := (linear_subset x hl).trans sdiff_subset
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (show linearSet x o ⊆ s.nonfalls w \ ∅ by simpa using hn) (fun _ _ _ => sq_nonneg _)) ?_
  apply le_trans (uncovered q.hr ha hcov ∅ x.Y)
  have he : o.C ⊆ o.recent := filter_subset _ _
  rw [squareRows,sdiff_empty]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold rows
  rw [← add_assoc,add_comm (∑ j ∈ o.C, _),sum_sdiff he]

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! §10. Uniform bounds for the two terms fixed before the test. -/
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

include g in
theorem Stored.sign_shift (c : input.Choice) (ha : FaceRows o K old w r)
    {j : Fin k} (hn : j ∈ s.nonfalls w) (hj : j ∈ c.signing.ordinary) :
    |c.signing.delta j / w.g j| ≤ (2/s.c₁) * capTotal N z.D a.K := by
  have ho := (mem_filter.mp hn).1
  obtain ⟨hx,he,_⟩ := c.signing.mem_ordinary.mp hj
  obtain ⟨i,l,x,hx',hy,hb⟩ := g.normalized ha.agree ho (ha.older j (mem_sdiff.mpr ⟨ho,hx⟩))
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
      max (eta N z.D) (2*oldWidth N)*(4*signingConstant+a.K) := by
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

include g in
theorem Stored.fixed_abs (c : input.Choice) (ha : o.Agrees K s)
    {j : Fin k} (hn : j ∈ s.nonfalls w) :
    |c.signing.fixedShift o c.Yb j/w.g j| ≤ (2/s.c₁) * (20*signingConstant*eta N z.D) := by
  have hp := q.hr.constants.1
  have hs := signingConstant_pos
  have he := eta_pos (T_strict o) z.hd
  rw [Signing.fixedShift]
  split
  next hC =>
    let b := d.paddedChain z.hd K
    have hpoint : ∀ j, (((b.freeze z.D).D *ᵥ c.Yb) j)^2 ≤ 400*signingConstant^2 := by
      rw [← fixedPair_sum c]
      exact ((first_sign c g.tests).fixed_pair (second_sign c g.tests)).1
    have hbound := fixed_pointwise o (b.freeze z.D) z.hd (b.scaled z.D)
      (fun j _ => hpoint j) j hC.2
    have ho := (mem_filter.mp hn).1
    rw [show b.A = o.restrict K from d.padded_A z.hd K,ha j (mem_filter.mp hC.2).1 ho] at hbound
    rw [← normal_dot,normal_row q.hr ho,smul_dotProduct,smul_eq_mul,abs_mul]
    refine mul_le_mul (unit_inv q.hr hn) ?_ (abs_nonneg _) (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact hbound.trans ((mul_le_mul_of_nonneg_left (uSq_eta q.ha z.D j)
      (by positivity)).trans_eq (by ring))
  rw [zero_div,abs_zero]
  positivity

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! §10. Summing the Taylor bounds below B. -/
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

def lowVariation :=
  4/s.c₁^2 * squareRows (s:=s) K o x.Y (x.Y-c.Yb)

def lowFull :=
  4/s.c₁^2 * squareRows (s:=s) K o x.Y x.Y

def lowDelta (s : MaxInput N n k ι) (D R : ℝ) :=
  (2/s.c₁)*capTotal N D R + (2/s.c₁)*(20*signingConstant*eta N D) + 1/(N:ℝ)^14

def lowPayment (D R : ℝ) (b : ℕ) :=
  1000*lowDelta s D R*(lowFrame s o C*t.N) +
    1010*Real.sqrt (lowVariation x * (lowFrame s o C*t.N)) +
    c.signing.rowCoeff b*lowFull x

include g in
set_option maxHeartbeats 1100000 in
theorem Stored.low_sum (ha : FaceRows o K old w r)
    (hcov : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows) (b : ℕ) :
    linearExcess x o b ≤ lowPayment x z.D a.K b := by
  have hs := linear_subset x (o:=o) h.late
  have hf := Outgoing.low_sum c.signing t hs q.hr q.hp ha.agree hcov h.late
  have hv := variation x ha.agree hcov h.late
  have hh := fullVariation x ha.agree hcov h.late
  have hm := low_mixed c.signing t hv hf
  have he := eta_pos (T_strict o) z.hd
  have hp := q.hr.constants.1
  have hk := a.hK
  have ht := tolerance_pos o.lp
  have hsg := signingConstant_pos
  have hδ : 0 ≤ 1000*lowDelta s z.D a.K := by unfold lowDelta capTotal; positivity
  rw [linearExcess,sum_add_distrib,← mul_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hh (c.signing.rowCoeff_nn b h.cp))
  have hrow (j : Fin k) (hj : j ∈ linearSet x o) := low_taylor c.signing t
    (g.sign_shift c ha (mem_sdiff.mp (hs hj)).1 (x.retained_sub o (mem_inter.mp hj).1))
    (g.fixed_abs c ha.agree (mem_sdiff.mp (hs hj)).1) (Y:=x.Y)
  refine (sum_le_sum hrow).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hf hδ) (mul_le_mul_of_nonneg_left hm (by norm_num))

include g in
theorem SignedRaw.ordinary_sum {U : Semis d z K w r} (hu : SignedRaw U c)
    (hU : Controls d z K w r U) (hsg : Signed P A ε H c)
    (hc : (2/s.c₁)*(4*signingConstant)*eta N z.D ≤ 1)
    (ha : FaceRows o K old w r) (hcov : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    (hy : c.matched z.D 4 K t x.Y) (b : ℕ) :
    x.remainingRows o c.Yb b ≤
      lowPayment x z.D a.K b + (heavyPayment x z.D b + signedPayment x z.D b) :=
  (hu.remaining g x hU hsg hc hy b).trans (add_le_add (g.low_sum x ha hcov b) le_rfl)

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! §10. Eliminating the chosen correction via (58). -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix LateSign OrderData LiftEnergy Reserved Lift Outgoing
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

def move58 (_x : Signing.Chosen hs t ht) (D : ℝ) :=
  4*energyCoeff C s.c₁ r.c₁ *
    (T N^(-2-2*varsigma N D)*(s.W w o+c.signing.X) +
      T N^(-2*varsigma N D)*(s.d.a*s.d.p*t.N))

def rows58 (_x : Signing.Chosen hs t ht) (D : ℝ) :=
  let B := energyCoeff C s.c₁ r.c₁
  4/s.c₁^2 * ((8*B+4*B^2)*(T N^(-2-2*varsigma N D)*(s.W w o+c.signing.X) +
    T N^(-1-2*varsigma N D)*(s.d.a*s.d.p*t.N)))

def variation58 (x : Signing.Chosen hs t ht) (D : ℝ) :=
  4/s.c₁^2 * (1008*liftCoeff C s.c₁*(eta N D^2*(s.d.a*s.d.p*t.N)+o.Q/L N^14) +
    (2*(3*C))*move58 x D/T N^5)

theorem lowFull_bound (hy : c.matched z.D 4 K t x.Y) : lowFull x ≤ rows58 x z.D := by
  rw [lowFull,squareRows,add_comm (rows (o.restrict K) (o.recent \ o.C) x.Y),←add_assoc]
  exact mul_le_mul_of_nonneg_left hy.2.2.2 (by positivity)

theorem recent_bound (hy : c.matched z.D 4 K t x.Y) :
    (2/s.c₁)^2 * rows (o.restrict K) o.C x.Y ≤ rows58 x z.D := by
  refine le_trans ?_ (lowFull_bound x hy)
  rw [lowFull,squareRows,div_pow,show (2:ℝ)^2 = 4 by norm_num]
  apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_right _) (by positivity)
  unfold rows
  positivity

theorem lowVariation_bound (hy : c.matched z.D 4 K t x.Y)
    (hl : s.late = true) (ha : o.a = s.d.a) (hp : o.p = s.d.p)
    (hu : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2)) :
    lowVariation x ≤ variation58 x z.D := by
  have hC := q.hp.pos
  have hV := variable_small d z.hd (padded K) (extend o.c) c hy (d.padded_A z.hd K)
  have hL := q.hr.old_frame (s.late_iff.mp hl) x.Y
  rw [←s.hp,←hp] at hL
  have h₁ : rows s.rows.c s.q.oldRows x.Y ≤ 3*C*o.p/L N^20 * (∑ i, (x.Y i)^2) :=
    hL.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hC]) o.pp.le) (by positivity))
      (sum_nonneg fun _ _ => sq_nonneg _))
  have h₂ := old_out o q.ha' (by positivity : 0 ≤ 3*C) h₁
    (o.out_restrict K (by positivity) hu x.Y)
  rw [ha,hp] at hV h₂
  rw [lowVariation,squareRows,add_comm (rows (o.restrict K) (o.recent \ o.C) x.Y)]
  exact mul_le_mul_of_nonneg_left (add_le_add hV (h₂.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy.2.2.1 (by positivity)) (by have := o.tp; positivity))))
      (by positivity)

def low58 (D R : ℝ) (b : ℕ) :=
  1000*lowDelta s D R*(lowFrame s o C*t.N) +
    1010*Real.sqrt (variation58 x D * (lowFrame s o C*t.N)) +
    c.signing.rowCoeff b*rows58 x D

def heavy58 (D : ℝ) (b : ℕ) :=
  heavyFactor c D + c.signing.rowCoeff b * rows58 x D

def signed58 (D : ℝ) (b : ℕ) :=
  jointRate s * eta N D * Real.sqrt (o.Q * (o.a*o.p*t.N)) +
    12*(c.signing.eNext + x.secondBound o C D) + 6*rows58 x D +
    massCoeff s o D * massSum s o C t.N +
    secondCoeff s o D * (415000*input.reserveFactor*c.signing.X) +
    16*(2/s.c₁)*(eta N D^2 * (o.Q + frameFactor C s*o.p*t.N/L N)) +
    (102448+c.signing.rowCoeff b)*rows58 x D + k*(32*(1/(N:ℝ)^14))

theorem low58_bound (hy : c.matched z.D 4 K t x.Y)
    (hl : s.late = true) (hc : 0 ≤ s.cp) (ha : o.a = s.d.a) (hp : o.p = s.d.p)
    (hu : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2))
    (R : ℝ) (b : ℕ) : lowPayment x z.D R b ≤ low58 x z.D R b := by
  have hC := q.hp.pos
  have hn := t.nn
  have hq := o.pp
  have hL := o.lp
  have hs : 0 < s.q.p := s.hp ▸ s.d.p_pos
  have hNN : 0 ≤ lowFrame s o C*t.N := by unfold lowFrame; positivity
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (lowVariation_bound x hy hl ha hp hu) hNN)) (by norm_num)))
      (mul_le_mul_of_nonneg_left (lowFull_bound x hy) (c.signing.rowCoeff_nn b hc))

theorem heavy58_bound (hy : c.matched z.D 4 K t x.Y)
    (hc : 0 ≤ s.cp) (b : ℕ) : heavyPayment x z.D b ≤ heavy58 x z.D b :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (recent_bound x hy) (c.signing.rowCoeff_nn b hc))

theorem signed58_bound (hy : c.matched z.D 4 K t x.Y)
    (hc : 0 ≤ s.cp) (b : ℕ) (h₂ : (x.secondOmissions.card:ℝ) ≤ x.secondBound o C z.D) :
    signedPayment x z.D b ≤ signed58 x z.D b := by
  have hr := recent_bound x hy
  have hu := c.signing.rowCoeff_nn b hc
  unfold signedPayment signed58
  dsimp only
  linarith only [h₂,hr,mul_le_mul_of_nonneg_left hr hu]

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! §10. All retained rows and all chosen corrections. -/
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

def allRows58 (b : ℕ) (D R A : ℝ) :=
  2*(480*s.q.B*s.d.T/s.d.L^10 + 3/2*move58 x D +
    (s.Phi w.z+s.Pi w.z)/b) + 10*T N*c.signing.eNext +
  (13+11*(4+c.signing.rowCoeff b))*A*
    (T N^(1-varsigma N D)*c.signing.X + T N^(-2-varsigma N D)*s.W w o) +
  k*(1/(N:ℝ)^14) + (low58 x D R b + (heavy58 x D b + signed58 x D b)) +
    x.omissions o C D

variable {X₀ : Finset (Fin k)}

theorem PaymentReady.small_sign (p : PaymentReady o a X₀ A) (hc : 0 < s.c₁) :
    (2/s.c₁)*(4*signingConstant)*eta N z.D ≤ 1 := by
  rw [show 2/s.c₁*(4*signingConstant)*eta N z.D = (8*signingConstant*eta N z.D)/s.c₁ by ring,
    div_le_iff₀ hc,one_mul]
  apply le_of_sq_le_sq _ hc.le
  linarith only [p.size,sq_nonneg (signingConstant*eta N z.D),sq_nonneg s.c₁]

include g in
set_option maxHeartbeats 1200000 in
theorem SignedRaw.rows_bound {U : Semis d z K w r} (hu : SignedRaw U c)
    (hU : Controls d z K w r U) (hsg : Signed P A ε H c)
    (hb : Bounds h v a P X₀ old C A ε H) (p : PaymentReady o a X₀ A)
    (hp : o.p = s.d.p)
    (hout : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2))
    (hy : c.matched z.D 4 K t x.Y) (b : ℕ) :
    x.strippedBound o c.Yb b C z.D (65*A) ≤ allRows58 x b z.D a.K (65*A) := by
  have hc := p.small_sign q.hr.constants.1
  have h₂ := g.second_limit hsg x hy p.cover h.late h.price hp p.size hout
  have hm := hu.ordinary_sum g x hU hsg hc hb.rows p.cover hy b
  have hr := hm.trans (add_le_add (low58_bound x hy h.late h.cp h.price hp hout a.K b)
    (add_le_add (heavy58_bound x hy h.cp b) (signed58_bound x hy h.cp b h₂)))
  have h₁ : s.d.a*s.d.p*(∑ i,(x.Y i)^2) ≤ move58 x z.D := hy.2.2.1
  have hk : (c.signing.passingFalls.card:ℝ) ≤ k := by
    exact_mod_cast ((card_le_univ c.signing.passingFalls).trans_eq (Fintype.card_fin _))
  rw [Signing.Chosen.strippedBound,allRows58]
  refine add_le_add (add_le_add (add_le_add ?_
    (mul_le_mul_of_nonneg_right hk (by positivity))) hr) le_rfl
  linarith only [h₁]

open Slicing.Frame (f₀)
open Reserved.Data.Choice (weight53)

include g in
set_option maxHeartbeats 1600000 in
theorem SignedRaw.all_rows {U : Semis d z K w r} (hu : SignedRaw U c)
    (hU : Controls d z K w r U) (hsg : Signed P A ε H c)
    (hb : Bounds h v a P X₀ old C A ε H) (p : PaymentReady o a X₀ A)
    (hp : o.p = s.d.p)
    (hout : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2))
    (hpl : o.plateau = true → o.a = 1/T N)
    (hy : c.matched z.D 4 K t x.Y)
    (hf : c.signing.FallBounds (c.parts (LateSign.terminal (d.paddedChain z.hd K) z.D *ᵥ c.ξ))
      o z.D (65*A) P.θ (tolerance N) x.Y)
    (hr : ∀ j ∈ o.Bplus ∩ s.nonfalls w, 1/4 < |(c.signing.test64 t j).1| →
      |c.signing.fallResidual c.ζ x.Y j| ≤ 3*tolerance N) (b : ℕ) :
    x.budgetBound o c.Yb b z.D (65*A) + x.tangentRemainder ≤
      allRows58 x b z.D a.K (65*A) + x.payment o z.D (65*A) (weight53 input 1) +
        ∑ j, f₀ (x.input.quotient x.U j) :=
  (p.payment hb g hsg hp hout hpl x hy hf hr b).trans
    (add_le_add (add_le_add (hu.rows_bound g x hU hsg hb p hp hout hy b) le_rfl) le_rfl)

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! §10. Applying the simultaneous row comparison to the late step. -/
noncomputable section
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


variable {Λ₀ A₁ R K₀ C₀ : ℝ} {i : ℕ}


open Slicing.Frame (f₀)
open Reserved.Data.Choice (weight53 weight53_nn)

def ScalarBudget (c : input.Choice) (threshold : ℝ) (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hs : ∀ j, s.d.v j i₀ ≠ 0)
    (A A₁ R C₀ : ℝ) : Prop :=
  let hs' := c.signing.next_scales phase.rates hfix (c.signing.survivor i₀ h₀ hs)
  ∀ (t : (c.outgoing phase).Test) (ht : t.Free c.signing.J)
      (x : Signing.Chosen (hs'.withLinear o ∅ c.Yb) t ht),
    c.matched z.D 4 K t x.Y →
    ∃ (Z : ℝ) (b : ℕ), 1 ≤ b ∧ x.input.ExitEstimate
      (Z - ∑ j, f₀ (x.input.quotient x.U j)) ∧
      Z + allRows58 x b z.D threshold (65*A) + x.payment o z.D (65*A) (weight53 input 1) +
        (c.outgoing phase).Φ - x.tangentRemainder ≤
        s.gamma/2 + A₁*T N*(s.d.E.card+c.signing.X+s.dFail w o z.D (65*A)) +
        R*(T N^(-2-varsigma N z.D)*s.W w o) +
        ((C₀-1)*s.d.a+s.iota)*s.q.B + x.activeError C₀ + w.stepTerms/400 +
        99/100*(s.Phi w.z+s.Pi w.z) + w.Pstar/5 + s.d.a*s.d.p*t.N/20


set_option maxHeartbeats 1600000 in
theorem SignedRaw.scalar_budget {U : Semis d z K w r} (hu : SignedRaw U c)
    (hU : Controls d z K w r U) (g : Stored h v a old input) (hsg : Signed P A ε H c)
    (hb : Bounds h v a P X₀ old C A ε H) (p : PaymentReady o a X₀ A)
    (hp : o.p = s.d.p)
    (hout : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2))
    (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hs : ∀ j, s.d.v j i₀ ≠ 0)
    (hsc : ScalarBudget c a.K phase hfix i₀ h₀ hs A A₁ R C₀) :
    Reduced c phase hfix i₀ h₀ hs A A₁ R C₀ := by
  intro t ht x hy _ _
  obtain ⟨Z,b,hb',hz,hr⟩ := hsc t ht x hy
  refine ⟨Z,b,hb',hz,?_⟩
  linarith only [hr,hu.rows_bound g x hU hsg hb p hp hout hy b]

set_option maxHeartbeats 1600000 in
theorem Bounds.scalar_step (hb : Bounds h v a P X₀ old C A ε H)
    (b : PaymentReady o a X₀ A) (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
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
    (hi : I ⊆ K)
    (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hs : ∀ j, s.d.v j i₀ ≠ 0)
    (h22 : w.Eq22)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    (hB : s.HasBudget) (hC₀ : 0 ≤ C₀)
    (hlog : ∀ (q : Sys d z K I w r C μ) (u : Reserved.Data (LateSign.system q) r)
      (c : u.Choice), Stored h v a old u → Signed P A ε H c →
      ScalarBudget c a.K phase hfix i₀ h₀ hs A A₁ R C₀) :
    ∃ q : Sys d z K I w r C μ, ∃ u : Reserved.Data (LateSign.system q) r,
      ∃ c : u.Choice, Stored h v a old u ∧ Signed P A ε H c ∧ Advanced c phase C₀ := by
  obtain ⟨U,hU⟩ := controls_exist d z K w r
  have hred : ∀ (q : Sys d z K I w r C μ) (u : Reserved.Data (LateSign.system q) r)
      (c : u.Choice), Stored h v a old u → Signed P A ε H c → SignedRaw U c →
      Reduced c phase hfix i₀ h₀ hs A A₁ R C₀ := by
    intro q u c g hc hus
    have hu (Y : Fin n → ℝ) : LiftEnergy.rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2) := by
      have haL : 1/L N ≤ s.d.a := h.min.trans_eq h.price
      rw [ho]
      refine (prev.order_out hph hl₀ _ P.ha pl haL hpl Y).trans ?_
      let m := prev.order hph s.d.a P.ha pl
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left heC (by norm_num)) m.ap.le) m.pp.le)
        (pow_nonneg m.tp.le _)) (sum_nonneg fun _ _ => sq_nonneg _)
    exact hus.scalar_budget hU g hc hb b hp hu phase hfix i₀ h₀ hs (hlog q u c g hc)
  obtain ⟨q,u,c,g,hc,_,hadv⟩ := hb.raw_step U b prev hph hl₀ pl ho hd haT heC hC hp hpl hr
    hΛ hlarge F₁ e he hall hi phase hfix i₀ h₀ hs h22 hnum hB hC₀ hred
  exact ⟨q,u,c,g,hc,hadv⟩

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. One affine upper bound for all outgoing tests -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix OrderData LateSign LiftEnergy Reserved Lift Outgoing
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

def scalarMove (c : input.Choice) (D m : ℝ) :=
  4*energyCoeff C s.c₁ r.c₁ *
    (T N^(-2-2*varsigma N D)*(s.W w o+c.signing.X) +
      T N^(-2*varsigma N D)*(s.d.a*s.d.p*m))

def scalarRows (c : input.Choice) (D m : ℝ) :=
  let B := energyCoeff C s.c₁ r.c₁
  4/s.c₁^2 * ((8*B+4*B^2)*(T N^(-2-2*varsigma N D)*(s.W w o+c.signing.X) +
    T N^(-1-2*varsigma N D)*(s.d.a*s.d.p*m)))

def scalarShift (c : input.Choice) (D m : ℝ) :=
  1008*liftCoeff C s.c₁*(eta N D^2*(s.d.a*s.d.p*m)+o.Q/L N^14) +
    (2*(3*C))*scalarMove c D m/T N^5

def rootBound (a b c : ℝ) := 250*a^2*b/c

def scalarLow (c : input.Choice) (D R : ℝ) (b : ℕ) (m : ℝ) :=
  1000*lowDelta s D R*(lowFrame s o C*m) +
    rootBound 1010 (4/s.c₁^2*scalarShift c D m * lowFrame s o C) (s.d.a*s.d.p) +
    c.signing.rowCoeff b*scalarRows c D m

def scalarSigned (c : input.Choice) (D : ℝ) (b : ℕ) (m : ℝ) :=
  rootBound (jointRate s * eta N D) (o.Q * (o.a*o.p)) (s.d.a*s.d.p) +
    12*(c.signing.eNext + scalarShift c D m/(s.c₁/16)^2) + 6*scalarRows c D m +
    rootBound (massCoeff s o D) (o.Q * (10*T N*frameFactor C s*o.p/o.a)) (s.d.a*s.d.p) +
    secondCoeff s o D * (415000*input.reserveFactor*c.signing.X) +
    16*(2/s.c₁)*(eta N D^2 * (o.Q + frameFactor C s*o.p*m/L N)) +
    (102448+c.signing.rowCoeff b)*scalarRows c D m + k*(32*(1/(N:ℝ)^14))

def scalarOmitted (c : input.Choice) (D m : ℝ) :=
  2*r.C*s.q.p*s.q.mStar*m/s.d.L^5 + 12*T N*s.d.E.card +
    12*T N*(scalarShift c D m/(s.c₁/16)^2) + 4000*Signing.Chosen.outsideWidth r o C/s.c₁^2*(s.d.a*s.d.p*m)/o.M

def rowLine (c : input.Choice) (b : ℕ) (D R A m : ℝ) :=
  2*(480*s.q.B*s.d.T/s.d.L^10 + 3/2*scalarMove c D m +
    (s.Phi w.z+s.Pi w.z)/b) + 10*T N*c.signing.eNext +
  (13+11*(4+c.signing.rowCoeff b))*A*
    (T N^(1-varsigma N D)*c.signing.X + T N^(-2-varsigma N D)*s.W w o) +
  k*(1/(N:ℝ)^14) + (scalarLow c D R b m +
    (heavyFactor c D + c.signing.rowCoeff b * scalarRows c D m + scalarSigned c D b m)) +
    scalarOmitted c D m + scalarMove c D m/100 + 3*(s.d.a*s.d.p*m)/1000

private def Aff (f : ℝ → ℝ) : Prop := ∀ m, f m = f 0 + (f 1-f 0)*m

private theorem Aff.const (v : ℝ) : Aff (fun _ => v) := fun _ => by ring
private theorem Aff.id : Aff (fun m => m) := fun _ => by ring
private theorem Aff.add {f g : ℝ → ℝ} (hf : Aff f) (hg : Aff g) :
    Aff (fun m => f m+g m) := fun m => by dsimp only; rw [hf m,hg m]; ring
private theorem Aff.div {f : ℝ → ℝ} {v : ℝ} (hf : Aff f) :
    Aff (fun m => f m/v) := fun m => by dsimp only; rw [hf m]; ring
private theorem Aff.left {f : ℝ → ℝ} {v : ℝ} (hf : Aff f) :
    Aff (fun m => v*f m) := fun m => by dsimp only; rw [hf m]; ring
private theorem Aff.right {f : ℝ → ℝ} {v : ℝ} (hf : Aff f) :
    Aff (fun m => f m*v) := fun m => by dsimp only; rw [hf m]; ring

set_option maxHeartbeats 1600000 in
theorem rowLine_affine (c : input.Choice) (b : ℕ) (D R A m : ℝ) :
    rowLine c b D R A m =
      rowLine c b D R A 0 + (rowLine c b D R A 1-rowLine c b D R A 0)*m := by
  suffices hh : Aff (rowLine c b D R A) from hh m
  have hm : Aff (scalarMove c D) := by
    unfold scalarMove
    exact Aff.left (Aff.add (Aff.const _) (Aff.left (Aff.left Aff.id)))
  have hr : Aff (scalarRows c D) := by
    unfold scalarRows
    exact Aff.left (Aff.left (Aff.add (Aff.const _) (Aff.left (Aff.left Aff.id))))
  have hv : Aff (scalarShift c D) := by
    unfold scalarShift
    exact Aff.add (Aff.left (Aff.add (Aff.left (Aff.left Aff.id)) (Aff.const _)))
      (Aff.div (Aff.left hm))
  unfold rowLine scalarLow scalarSigned scalarOmitted rootBound
  repeat' first | exact hm | exact hr | exact hv | apply Aff.const | exact Aff.id |
    apply Aff.add | apply Aff.div | apply Aff.left | apply Aff.right

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. All square roots are bounded with the same fixed fraction of apN -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix OrderData LateSign LiftEnergy Reserved Lift Outgoing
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

private theorem root_bound (a : ℝ) {b p m : ℝ}
    (hb : 0 ≤ b) (hp : 0 < p) (hm : 0 ≤ m) :
    a * Real.sqrt (b*m) ≤ rootBound a b p + p*m/1000 := by
  rw [Real.sqrt_mul hb,rootBound]
  have hh := sq_nonneg (500*a*Real.sqrt b-p*Real.sqrt m)
  simp only [sub_sq,mul_pow,Real.sq_sqrt hb,Real.sq_sqrt hm] at hh
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [hh]

private theorem root_low (D : ℝ) (hcp : 0 ≤ s.cp) :
    1010*Real.sqrt (variation58 x D * (lowFrame s o C*t.N)) ≤
    rootBound 1010 (4/s.c₁^2*scalarShift c D t.N * lowFrame s o C) (s.d.a*s.d.p) +
      s.d.a*s.d.p*t.N/1000 := by
  have hC := q.hp.pos
  have hL := o.lp
  have hT := o.tp
  have ho := o.pp
  have hq : 0 ≤ o.Q := sum_nonneg fun _ hj => (o.q_pos hj).le
  have hp := s.d.p_pos
  have hr := s.q.pp
  have hN := t.nn
  have ha : 0 < s.d.a := x.input.ha
  have hw := Signing.W_nn ha hcp w o
  have hx : 0 ≤ c.signing.X := Nat.cast_nonneg _
  have hv : 0 ≤ variation58 x D := by
    have h := liftCoeff_nn (c₁:=s.c₁) hC.le
    unfold variation58 move58 energyCoeff
    positivity
  have hf : 0 ≤ lowFrame s o C := by unfold lowFrame; positivity
  rw [←mul_assoc]
  exact root_bound _ (mul_nonneg hv hf) (mul_pos ha hp) hN

include x in
private theorem root_signed (D : ℝ) :
    jointRate s * eta N D * Real.sqrt (o.Q * (o.a*o.p*t.N)) ≤
    rootBound (jointRate s * eta N D) (o.Q * (o.a*o.p)) (s.d.a*s.d.p) +
      s.d.a*s.d.p*t.N/1000 := by
  have hq : 0 ≤ o.Q := sum_nonneg fun _ hj => (o.q_pos hj).le
  rw [←mul_assoc o.Q]
  exact root_bound _ (mul_nonneg hq (mul_pos o.ap o.pp).le)
    (mul_pos x.input.ha s.d.p_pos) t.nn

include x in
private theorem root_mass (D : ℝ) :
    massCoeff s o D * massSum s o C t.N ≤
    rootBound (massCoeff s o D) (o.Q * (10*T N*frameFactor C s*o.p/o.a)) (s.d.a*s.d.p) +
      s.d.a*s.d.p*t.N/1000 := by
  have hq : 0 ≤ o.Q := sum_nonneg fun _ hj => (o.q_pos hj).le
  have hC := q.hp.pos
  have ht := o.tp
  have ho := o.pp
  have ha := o.ap
  have hh : 0 ≤ o.Q * (10*T N*frameFactor C s*o.p/o.a) := by unfold frameFactor; positivity
  rw [massSum,←div_mul_eq_mul_div,←mul_assoc o.Q]
  exact root_bound _ hh (mul_pos x.input.ha s.d.p_pos) t.nn

set_option maxHeartbeats 2200000 in
theorem allRows_line (b : ℕ) (D R A : ℝ) (hcp : 0 ≤ s.cp) :
    allRows58 x b D R A + move58 x D/100 ≤ rowLine c b D R A t.N := by
  have h₁ := root_low x D hcp
  have h₂ := root_signed x D
  have h₃ := root_mass x D
  have hm : move58 x D = scalarMove c D t.N := rfl
  have hr : rows58 x D = scalarRows c D t.N := rfl
  have hs : x.secondBound o C D = scalarShift c D t.N/(s.c₁/16)^2 := rfl
  rw [allRows58,low58,heavy58,signed58,rowLine,scalarLow,scalarSigned,
    scalarOmitted,Signing.Chosen.omissions,hm,hr,hs]
  linarith only [h₁,h₂,h₃]

theorem allRows_uniform (b : ℕ) (D R A : ℝ) (hcp : 0 ≤ s.cp)
    (h : rowLine c b D R A 1 - rowLine c b D R A 0 ≤ s.d.a*s.d.p/25) :
    allRows58 x b D R A + move58 x D/100 ≤
      rowLine c b D R A 0 + s.d.a*s.d.p*t.N/25 := by
  refine (allRows_line x b D R A hcp).trans ?_
  rw [rowLine_affine c b D R A t.N,← div_mul_eq_mul_div]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h t.nn)

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. Uniform coefficients and the signed budget from the two exit inequalities -/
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

open Slicing.Frame (f₀)
open Reserved.Data.Choice (weight53 weight53_nn)
open Signing.Chosen (PayRates coeffX coeffW)
variable {A₁ R K₀ C₀ C₁ C₂ Λ₀ : ℝ} {i : ℕ} {b : ℕ}

structure Uniform (c : input.Choice) (b : ℕ) (K₀ : ℝ) (phase : Signing.PhaseTwoAt P Λ₀ i)
    (A A₁ R H C₀ C₁ C₂ : ℝ) : Prop where
  valid : 1 ≤ b
  nonneg : 0 ≤ μ
  cp : 0 ≤ s.cp
  card : (s.d.E.card:ℝ) ≤ s.q.B
  gamma : s.gamma ≤ s.q.B
  large : 100 ≤ s.d.L
  inactive : ¬s.active → s.frozenMass ≤ H*T N*s.q.B
  split : C₁+C₂ ≤ C₀
  rates : PayRates r C μ z.D H (65*A) (weight53 input 1) C₁
  slope : rowLine c b z.D K₀ (65*A) 1 - rowLine c b z.D K₀ (65*A) 0 ≤ s.d.a*s.d.p/25
  constant : rowLine c b z.D K₀ (65*A) 0 + (c.outgoing phase).Φ +
      coeffX r z.D (65*A) (weight53 input 1)*T N*c.signing.X +
      coeffW r (65*A)*(T N^(-2-varsigma N z.D)*s.W w o) ≤
      A₁*T N*(s.d.E.card+c.signing.X+s.dFail w o z.D (65*A)) +
      R*(T N^(-2-varsigma N z.D)*s.W w o) +
      ((C₀-8)*s.d.a+s.iota)*s.q.B + 99/100*(s.Phi w.z+s.Pi w.z)

def ExitData (x : Signing.Chosen hs t ht) (C₂ EN EG low gap : ℝ) : Prop :=
  0 ≤ EN ∧ 5*EN ≤ EG ∧ 0 ≤ gap ∧
  x.input.ExitEstimate
    (x.input.exitZ x.U s.gamma EN EG low gap - ∑ j, f₀ (x.input.quotient x.U j)) ∧
  low ≤ x.activeError C₂ +
    1/10000*((w.E+s.B' (x.input.D+x.input.Y) x.U)/s.d.L + EG + EN) +
    1/10000*(s.d.a*(w.E+s.B' (x.input.D+x.input.Y) x.U) +
      x.input.derivative x.U + EG + EN)

variable {phase : Signing.PhaseTwoAt P Λ₀ i}

set_option maxHeartbeats 1500000 in
theorem Uniform.absorb (p : Uniform c b K₀ phase A A₁ R H C₀ C₁ C₂)
    (hy : c.matched z.D 4 K t x.Y)
    {EN EG low gap : ℝ} (e : ExitData x C₂ EN EG low gap) :
    x.input.exitZ x.U s.gamma EN EG low gap + allRows58 x b z.D K₀ (65*A) +
        x.payment o z.D (65*A) (weight53 input 1) +
        (c.outgoing phase).Φ - x.tangentRemainder + x.margin EG gap ≤
        s.gamma/2 + A₁*T N*(s.d.E.card+c.signing.X+s.dFail w o z.D (65*A)) +
        R*(T N^(-2-varsigma N z.D)*s.W w o) +
        ((C₀-1)*s.d.a+s.iota)*s.q.B + x.activeError C₀ + w.stepTerms/400 +
        99/100*(s.Phi w.z+s.Pi w.z) + w.Pstar/5 + s.d.a*s.d.p*t.N/20 := by
  have hY : s.d.a*s.d.p*(∑ i, (x.Y i)^2) ≤ move58 x z.D := hy.2.2.1
  obtain ⟨hn,hG,_,_,hlo⟩ := e
  have ha : 0 < s.d.a := x.input.ha
  have h₁ := x.pay_absorb (gap:=gap) q.hr p.nonneg p.cp p.card (weight53_nn _ _) p.inactive
    p.rates p.split o hY p.gamma p.large hn hG hlo
  have h₂ := allRows_uniform x b z.D K₀ (65*A) p.cp p.slope
  linarith only [h₁,h₂,p.constant,w.terms_nn ha.le p.cp,w.star_nn,
    mul_nonneg (mul_pos ha s.d.p_pos).le t.nn]

set_option maxHeartbeats 1600000 in
theorem Uniform.budget (p : Uniform c b K₀ phase A A₁ R H C₀ C₁ C₂)
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hv : ∀ j, s.d.v j i₀ ≠ 0)
    (he : let hs' := c.signing.next_scales phase.rates hfix (c.signing.survivor i₀ h₀ hv)
          ∀ (t : (c.outgoing phase).Test) (ht : t.Free c.signing.J)
            (x : Signing.Chosen (hs'.withLinear o ∅ c.Yb) t ht),
          c.matched z.D 4 K t x.Y → ∃ EN EG low gap, ExitData x C₂ EN EG low gap) :
    ScalarBudget c K₀ phase hfix i₀ h₀ hv A A₁ R C₀ := by
  intro t ht x hy
  obtain ⟨EN,EG,low,gap,e⟩ := he t ht x hy
  have ha := p.absorb x hy e
  have hm := x.margin_nn ((mul_nonneg (by norm_num : (0:ℝ) ≤ 5) e.1).trans e.2.1) e.2.2.1
  exact ⟨_,b,p.valid,e.2.2.2.1,(le_add_of_nonneg_right hm).trans ha⟩

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §14. Retain the actual optimizer for every test, including positive gaps -/
noncomputable section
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


variable {Λ₀ A₁ R K₀ C₀ : ℝ} {i : ℕ}


def Matched (c : input.Choice) (phase : Signing.PhaseTwoAt P Λ₀ i)
    (f : Corrections s w (c.outgoing phase)) : Prop :=
  ∃ h : c.signing.Scales P (c.signing.nextData phase.rates),
    ∃ g : Signing.Selection (h.withLinear o ∅ c.Yb),
      f = g.corrections ∧
      ∀ (t : (c.outgoing phase).Test) (ht : t.Free c.signing.J),
        c.matched z.D 4 K t (g t ht).Y

set_option maxHeartbeats 2000000 in
theorem Signed.choose_corrections (hc : Signed P A ε H c)
    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1)
    (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hs : ∀ j, s.d.v j i₀ ≠ 0)
    (h22 : w.Eq22)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    (hB : s.HasBudget) (hC₀ : 0 ≤ C₀)
    (hlog : Budget c phase hfix i₀ h₀ hs A A₁ R C₀) :
    ∃ f : Corrections s w (c.outgoing phase), Matched c phase f ∧
      f.Eq16 o z.D C₀ (1/200) ∧
      (c.outgoing phase).betaPlus ≤ f.nextB o z.D C₀ ∧
      (c.outgoing phase).E.card ≤ f.nextB o z.D C₀ ∧
      s.d.p*s.q.B ≤ (c.outgoing phase).p*f.nextB o z.D C₀ := by
  obtain ⟨hi,hm,_⟩ := before_counts d z.hd (padded K) (extend o.c) c hc.stack hc.before
    hc.recent (d.padded_A z.hd K) hc.agree hc.size le_rfl rfl hc.ready
  have hx : c.signing.LateConstants o z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀ :=
    ⟨hm,hnum.late,hnum.now,hnum.cp,hnum.D,hnum.Fnn,hnum.Ann,hnum.Bnn,hnum.direct,
      hnum.cf,hnum.ch,hnum.miss,hnum.marks,hnum.rows,hnum.small,hnum.lift⟩
  let h := c.signing.next_scales phase.rates hfix (c.signing.survivor i₀ h₀ hs)
  have aux (t : (c.outgoing phase).Test) (ht : t.Free c.signing.J)
      (x : Signing.Chosen (h.withLinear o ∅ c.Yb) t ht)
      (hy : c.matched z.D 4 K t x.Y) : x.lateErrors o c.Yb z.D (65*A) A₁ R C₀ := by
    obtain ⟨hfall,hr⟩ := selected d z.hd (padded K) (extend o.c) c hc.stack hy hc.recent
      (d.padded_A z.hd K) hc.agree hc.size le_rfl hc.tails hi
    obtain ⟨Z,a,ha',hZ,hlog'⟩ := hlog t ht x hy hfall hr
    exact x.lateErrors_of_budget ha' hnum.cp he h22 hfall hZ hlog'
  obtain ⟨f,hmatch,h16⟩ := c.late_eq16 hc.before h he hunit h22 hc.shift hx aux
  have ha : 0 ≤ s.d.a := P.ha.le
  have hbudget := h16.output (by norm_num) ha hnum.cp hB
  refine ⟨f.corrections,⟨h,f,rfl,hmatch⟩,h16,hbudget,((c.outgoing phase).exception_count hbudget).2,?_⟩
  change s.d.p*s.q.B ≤ 2*s.d.p*f.corrections.nextB o z.D C₀
  rw [s.hp]
  exact f.corrections.product o z.D C₀ hC₀ ha

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. Add the two lower-exit integrals for the same clipped vector -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf) {U : Rows n m}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K C C₂ : ℝ} {a : Driver μ}

namespace AdaptiveExit

variable {x} (p : x.AdaptiveExit a U K C₂)

def PiEstimate : Prop :=
  (∫ ω in {ω | p.q.a.y ω = 0}, s.Pi (s.x+p.b.output p.q p.ξ ω) ∂p.q.μ) ≤
    1/10000*(s.d.a*(w.E+s.B' (x.input.D+x.input.Y) x.U) + x.input.derivative x.U +
      p.q.gain + (∫ ω, p.q.a.N ω ∂p.q.μ))

theorem low (hpi : p.PiEstimate) :
    lowerScores s p.q.a p.q.μ (p.b.output p.q p.ξ) ≤ x.activeError C₂ +
      1/10000*((w.E+s.B' (x.input.D+x.input.Y) x.U)/s.d.L + p.q.gain +
        (∫ ω, p.q.a.N ω ∂p.q.μ)) +
      1/10000*(s.d.a*(w.E+s.B' (x.input.D+x.input.Y) x.U) + x.input.derivative x.U +
        p.q.gain + (∫ ω, p.q.a.N ω ∂p.q.μ)) := by
  have hm : Measurable (p.b.output p.q p.ξ) := p.b.atPoint_meas p.q.trip p.tracks.meas
  have hz : ∀ ω, ‖p.b.output p.q p.ξ ω‖ ≤ s.d.r :=
    p.b.box p.q.trip p.c.eq22 p.c.Y p.c.sc.scale_ge
  have hp := box_integrable (μ:=p.q.μ) hm hz (fun y => s.Phi (s.x+y))
    (s.continuous_Phi.comp (continuous_const.add continuous_id))
  have hi := box_integrable (μ:=p.q.μ) hm hz (fun y => s.Pi (s.x+y))
    (s.continuous_Pi.comp (continuous_const.add continuous_id))
  unfold lowerScores
  rw [integral_add hp.integrableOn hi.integrableOn]
  exact add_le_add p.lower hpi

end AdaptiveExit
end Slicing.Paper.Signing.Chosen

namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset MeasureTheory Motion Height.Input Reserved LateSign LiftEnergy
open scoped Classical
variable {N n k : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {d : Dyadic o} {K I : Finset (Fin n)}
  {r : Proposal s.q s.rows} {C μ C₂ : ℝ}
  {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
  {c : input.Choice}
  {P : Height.Params s.data} {d' : LogData n k}
  {hs : c.signing.Scales P d'} {t : d'.Test} {ht : t.Free c.signing.J}
  (x : Signing.Chosen hs t ht)

theorem exit_of_pi {C' K' : ℝ} (e : s.ExitReady P C' K') (nz : Nonempty (Fin n))
    (h₂ : Driver.phiCoeff C' 3 ≤ C₂) (hτ : Driver.phiCoeff C' 3*s.τ*s.d.T ≤ 1/10000)
    (hpi : ∀ {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} [IsProbabilityMeasure M]
      {a : Driver M} {U : Clip.Rows n (n+1+1+1)} (p : x.AdaptiveExit a U K' C₂), p.PiEstimate) :
    ∃ EN EG low gap, ExitData x C₂ EN EG low gap := by
  obtain ⟨Ω,mo,M,prob,⟨a⟩⟩ := exists_driver
  obtain ⟨U,⟨p⟩⟩ := x.adaptive_exit a e nz h₂ hτ
  obtain ⟨hn,hg⟩ := Blocks.count_gain p.q
  exact ⟨_,_,_,_,hn,hg,p.gap,p.upper,p.low (hpi p)⟩

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §14. Dyadic lengths and prescribed heights along a single backward trajectory -/
noncomputable section
namespace Slicing.Paper.Follow
open Finset Real
open scoped Classical
variable {L T ν p d : ℝ}

def bin (ν : ℝ) := ⌊Real.logb 2 (1/min 1 ν)⌋₊
def size (ν : ℝ) : ℝ := 2^bin ν
def span (ν : ℝ) := bin ν + 60
def height (ν : ℝ) (ℓ : ℕ) := (2:ℝ)^ℓ/2^span ν

theorem size_pos (ν : ℝ) : 0 < size ν := by unfold size; positivity

theorem powers (hν : 0 < ν) :
    1/(2*size ν) < min 1 ν ∧ min 1 ν ≤ 1/size ν := by
  have hx := lt_min zero_lt_one hν
  have h := Motion.Bump.width_power (u:=1/min 1 ν) ((one_le_div hx).mpr (min_le_left _ _))
  have hs := size_pos ν
  refine ⟨?_,?_⟩
  · rw [div_lt_iff₀' (by positivity)]
    exact (div_lt_iff₀ hx).mp h.2
  rw [le_div_iff₀' hs]
  exact (le_div_iff₀ hx).mp h.1

theorem length_bound (hp : 0 < p) (hd : 0 < d) (hν : ν = (p*d)⁻¹) :
    d ≤ 2*size ν/p := by
  have hv : 0 < ν := by rw [hν]; positivity
  have hs := size_pos ν
  have hh := (powers hv).1.trans_le (min_le_right _ _)
  have h' : 1/(2*size ν) < 1/(p*d) := hh.trans_eq (by rw [hν,one_div])
  exact (le_div_iff₀' hp).mpr ((one_div_lt_one_div (by positivity) (by positivity)).mp h').le

theorem span_pow : (2:ℝ)^span ν = 2^60*size ν := by
  rw [span,pow_add,mul_comm,size]

theorem height_eq {ℓ : ℕ} (hℓ : ℓ ≤ span ν) :
    height ν ℓ = 1/(2:ℝ)^(span ν - ℓ) := by
  rw [height,pow_sub₀ _ (by norm_num) hℓ]
  field_simp

theorem height_half {ℓ : ℕ} (hℓ : ℓ < span ν) : height ν ℓ ≤ 1/2 := by
  rw [height_eq hℓ.le]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_self_pow₀ (by norm_num) (by omega))

theorem height_pay {p' : ℝ} {ℓ : ℕ} (hp : p = 2^ℓ*p') :
    p/size ν = 2^60*p'*height ν ℓ := by
  have hs := size_pos ν
  rw [hp,height,span_pow]
  field_simp

theorem span_bound (hl : 1 ≤ L) (ht : 100 ≤ T) (hT : T = log L)
    (hν : L^(-5/2:ℝ) ≤ ν) :
    (2:ℝ)^span ν ≤ L^3 ∧ (span ν:ℝ) ≤ 5*T := by
  have hl₀ := zero_lt_one.trans_le hl
  have hu := le_min (Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num)) hν
  have hv := (Real.rpow_pos_of_pos hl₀ _).trans_le hu
  have hv' := hv.trans_le (min_le_right _ _)
  have hs := size_pos ν
  have hb : size ν ≤ L^(5/2:ℝ) := by
    have h₁ := hu.trans (powers hv').2
    rw [show (-5/2:ℝ) = -(5/2:ℝ) by ring,Real.rpow_neg hl₀.le,← one_div] at h₁
    exact (one_div_le_one_div (by positivity) hs).mp h₁
  rw [← log_le_log_iff hs (Real.rpow_pos_of_pos hl₀ _),Real.log_rpow hl₀,←hT] at hb
  have hq : (2:ℝ)^span ν ≤ L^3 := by
    rw [← log_le_log_iff (by positivity) (by positivity),span_pow,
      log_mul (by positivity) hs.ne',log_pow,log_pow,←hT]
    push_cast
    linarith only [ht,hb,Real.log_two_lt_d9]
  refine ⟨hq,?_⟩
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,←hT] at hq
  push_cast at hq
  linarith only [hq,ht,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (span ν))]

theorem height_lower (hl : 1 ≤ L) (ht : 100 ≤ T) (hT : T = log L)
    (hν : L^(-5/2:ℝ) ≤ ν) (ℓ : ℕ) : 1/L^3 ≤ height ν ℓ :=
  div_le_div₀ (by positivity) (one_le_pow₀ (by norm_num))
    (by positivity) (span_bound hl ht hT hν).1

end Slicing.Paper.Follow
end
end

@[expose] public section

/-! # §14. The quadratic estimate by completing a square -/
noncomputable section
namespace Slicing.Paper.Follow
open Finset Real
open scoped Classical
variable {m d v r ε μ U w : ℝ}

def H (d v : ℝ) := max (d-2*v) (d/2)

theorem H_half (d v : ℝ) : d ≤ 2*H d v := by
  linarith only [show d/2 ≤ H d v from le_max_right _ _]

theorem H_nn (hd : 0 ≤ d) (v : ℝ) : 0 ≤ H d v := by
  linarith only [H_half d v,hd]

theorem H_le (hd : 0 ≤ d) (hv : 0 ≤ v) : H d v ≤ d :=
  max_le (sub_le_self d (by positivity)) (half_le_self hd)

theorem H_shift (d v : ℝ) (hr : 0 ≤ r) :
    H (d+r) (v+r) ≤ H d v + r/2 := by
  apply max_le
  · linarith only [show d-2*v ≤ H d v from le_max_left _ _,hr]
  · linarith only [H_half d v]

theorem H_move (hd : d = μ^2+ε^2+v) (hv : 0 ≤ v) (hv' : 100*v ≤ d)
    (hm : 19/10 ≤ m) (hm' : m ≤ 2) (hw : 0 ≤ w) (U : ℝ) :
    H ((μ+U)^2+ε^2+m^2*(v+w)) (m^2*(v+w)) ≤
      H d v + (2*μ*U + 11/10*U^2 - 5/2*v + 2*w) := by
  have h₀ : d-2*v ≤ H d v := le_max_left _ _
  have h₁ : 7/2 ≤ m^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hm 2]
  have h₂ : m^2 ≤ 4 := by
    linarith only [pow_le_pow_left₀ (by linarith only [hm]) hm' 2]
  have ha := mul_le_mul_of_nonneg_right h₁ hv
  have hb := mul_le_mul_of_nonneg_right h₂ hv
  have hc := mul_le_mul_of_nonneg_right h₂ hw
  apply max_le
  · linarith only [hd,h₀,ha,hc,sq_nonneg U,mul_nonneg (sq_nonneg m) hw,hw]
  · linarith only [hd,h₀,hb,hc,hv',hv,sq_nonneg ε,sq_nonneg (5*μ+6*U)]

end Slicing.Paper.Follow
end
end

@[expose] public section

/-! # §14. Ratio comparisons, clipping, and the one-step bound before integration -/
noncomputable section
namespace Slicing.Paper.Follow
open Finset Real
open scoped Classical
variable {d v b z t v₀ v₁ v₂ d₁ d₂ Δ u μ ε U w m : ℝ}

theorem H_ratio (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 1)
    (hz : 0 ≤ z) (hb : 0 < b)
    (h₁ : b ≤ (1+Δ)*z) (h₂ : |d/b-1| ≤ Δ)
    (hv : v₀ + d ≤ v + b) :
    H d v ≤ (1+14*Δ)*H z v₀ := by
  have he := mul_le_mul_of_nonneg_right (abs_le.mp h₂).1 hb.le
  have hf := mul_le_mul_of_nonneg_right (abs_le.mp h₂).2 hb.le
  rw [sub_mul,div_mul_cancel₀ _ hb.ne'] at he hf
  have hg : Δ*b ≤ 2*Δ*z := by
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hΔ,
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hΔ hΔ') hz]
  have hp := mul_le_mul_of_nonneg_left (H_half z v₀) hΔ
  apply max_le
  · linarith only [he,hf,hg,hp,h₁,hv,show z-2*v₀ ≤ H z v₀ from le_max_left _ _]
  · linarith only [hf,hg,hp,h₁,H_half z v₀,mul_nonneg hΔ hz]

theorem H_clip (hu : 0 ≤ u) (hd₀ : 0 ≤ d) (hd₁ : 0 ≤ d₁) (hc : d₂ ≤ (1+u)*d₁+2*u*d) :
    H d₂ v₁ ≤ (1+2*u)*H d₁ v₁ + 2*u*d := by
  have ha := H_half d₁ v₁
  have hb := mul_le_mul_of_nonneg_left ha hu
  have hd : d₁/2 + u*d₁/2 + u*d ≤ (1+2*u)*H d₁ v₁ + 2*u*d := by
    linarith only [ha,hb,mul_nonneg hu hd₀,mul_nonneg hu hd₁]
  apply max_le
  · linarith only [hc,hb,show d₁-2*v₁ ≤ H d₁ v₁ from le_max_left _ _]
  · linarith only [hc,hd]

def noise (μ U v w : ℝ) := 2*μ*U + 11/10*U^2 - 5/2*v + 2*w

theorem H_step (hu : 0 ≤ u) (hu' : u ≤ 1/100) (hΔ : 0 ≤ Δ)
    (hd : d = μ^2+ε^2+v) (hv : 0 ≤ v) (hv' : 100*v ≤ d)
    (hm : 19/10 ≤ m) (hm' : m ≤ 2) (hw : 0 ≤ w)
    (hz : 0 ≤ z) (hr : H d v ≤ (1+14*Δ)*H z v₀)
    (hvar : v₁ = m^2*(v+w))
    (hc : d₂ ≤ (1+u)*((μ+U)^2+ε^2+m^2*(v+w))+2*u*d) :
    H d₂ v₁ ≤ (1+20*(Δ+u))*H z v₀ + (1+2*u)*noise μ U v w := by
  rw [hvar]
  have h₀ : 0 ≤ d := by rw [hd]; positivity
  have h₁ := H_move hd hv hv' hm hm' hw U
  have h₂ : (1+6*u)*(1+14*Δ) ≤ 1+20*(Δ+u) := by
    linarith only [hu,hΔ,mul_le_mul_of_nonneg_right hu' hΔ]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (H_nn hz v₀)
  have h₄ := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+6*u by positivity)
  have h₅ := mul_le_mul_of_nonneg_left (H_half d v) hu
  have h₆ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+2*u by positivity)
  have h₇ := H_clip (v₁:=m^2*(v+w)) hu h₀ (by positivity) hc
  unfold noise
  linarith only [h₃,h₄,h₅,h₆,h₇]


end Slicing.Paper.Follow
end
end

@[expose] public section

/-! # §14. The conditional expectation of the signed quadratic increment -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen.ProbeExit
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {x : Chosen h t hf} {U : Rows n m}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K C₂ : ℝ} {a : Driver μ} {A : Listed s.d w.F₀}
    (p : x.ProbeExit a U K C₂ A)


def charge (i : Fin k) (c : ℝ) (ω : p.q.α) :=
  (if p.clipped i ω then 1 else 0) +
  c*Follow.noise (x.input.μ i) (p.q.a.projection x.input.origin (s.d.v i) ω)
    (quad x.U (s.d.v i)) (quad (cov (p.q.a.V ω)) (s.d.v i))

private theorem noise_int (i : Fin k) :
    let f := fun ω => Follow.noise (x.input.μ i)
      (p.q.a.projection x.input.origin (s.d.v i) ω)
      (quad x.U (s.d.v i)) (quad (cov (p.q.a.V ω)) (s.d.v i))
    Integrable f p.q.plus ∧ (∫ ω, f ω ∂p.q.plus) ≤
      5*(∫ ω, quad (cov (p.q.a.V ω)) (s.d.v i) ∂p.q.plus) := by
  have := p.plus_prob
  intro f
  obtain ⟨hi,hj,hk,he,hb⟩ := p.q.plus_moments a p.generated
    (by linarith only [x.input.height_bounds.1]) x.input.height_bounds.2.le (s.d.v i)
  rw [p.b.whole] at hb
  let A := p.q.a.projection x.input.origin (s.d.v i)
  let B := fun ω => quad (cov (p.q.a.V ω)) (s.d.v i)
  have h₁ : Integrable (fun ω => 2*x.input.μ i*A ω + 11/10*(A ω)^2) p.q.plus :=
    (hi.const_mul _).add (hj.const_mul _)
  have h₂ : Integrable (fun ω => 2*x.input.μ i*A ω + 11/10*(A ω)^2 -
      5/2*quad x.U (s.d.v i)) p.q.plus := h₁.sub (integrable_const _)
  refine ⟨h₂.add (hk.const_mul _),?_⟩
  unfold f Follow.noise
  unfold A at h₁ h₂
  rw [integral_add h₂ (hk.const_mul _),integral_sub h₁ (integrable_const _),
    integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul,he,integral_const_mul]
  have hn : 0 ≤ ∫ ω, B ω ∂p.q.plus := integral_nonneg fun _ => quad_nn (factor_psd _) _
  unfold B at hn
  linarith only [hb,hn,quad_nn x.optimal.psd (s.d.v i)]

theorem charge_bound (i : Fin k) {c : ℝ} (hc : 0 ≤ c) (hc' : c*x.input.l2 x.U i ≤ 20) :
    Integrable (p.charge i c) p.q.plus ∧
    (∫ ω, p.charge i c ω ∂p.q.plus) ≤ p.q.plus.real {ω | p.clipped i ω} +
      100*(∫ ω, quad (cov (p.q.a.V ω)) (s.d.v i) ∂p.q.plus)/x.input.l2 x.U i := by
  have := p.plus_prob
  have hh := (integrable_const (1:ℝ) (μ:=p.q.plus)).indicator (p.clipped_meas i)
  have he : (fun ω => if p.clipped i ω then (1:ℝ) else 0) =
      {ω | p.clipped i ω}.indicator (fun _ => (1:ℝ)) := by
    ext ω; simp [Set.indicator]
  obtain ⟨hi,hb⟩ := p.noise_int i
  have hi' := hh.congr (ae_of_all _ (congrFun he.symm))
  refine ⟨hi'.add (hi.const_mul _),?_⟩
  unfold charge
  rw [integral_add hi' (hi.const_mul _),he,integral_indicator (p.clipped_meas i),setIntegral_const,smul_eq_mul,mul_one,integral_const_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hb hc).trans ?_)
  rw [le_div_iff₀ (show 0 < x.input.l2 x.U i from x.optimal.l2_pos i)]
  have hn : 0 ≤ ∫ ω, quad (cov (p.q.a.V ω)) (s.d.v i) ∂p.q.plus :=
    integral_nonneg fun _ => quad_nn (factor_psd _) _
  linarith only [mul_le_mul_of_nonneg_right hc' hn]

end Slicing.Paper.Signing.Chosen.ProbeExit
end
end

@[expose] public section

/-! # §14. A linear weight absorbing the multiplicative errors -/
noncomputable section
namespace Slicing.Paper.Follow
open Finset Real
open scoped Classical
variable {T ν Δ : ℝ} {ℓ : ℕ}

def weight (T ν : ℝ) (ℓ : ℕ) :=
  1 - (height ν ℓ)^(1/4:ℝ)/10 - (ℓ:ℝ)/(20*T)

theorem height_pos (ν : ℝ) (ℓ : ℕ) : 0 < height ν ℓ := by
  unfold height
  positivity

theorem height_growth (ν : ℝ) (ℓ : ℕ) :
    11/10 * (height ν ℓ)^(1/4:ℝ) ≤ (height ν (ℓ+1))^(1/4:ℝ) := by
  have hp := height_pos ν ℓ
  have hp' := height_pos ν (ℓ+1)
  have he : height ν (ℓ+1) = 2 * height ν ℓ := by
    rw [height,height,pow_succ]
    ring
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0),mul_pow,
    ← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp'.le,
    show (1/4:ℝ)*((4:ℕ):ℝ) = 1 by norm_num,Real.rpow_one,Real.rpow_one,he]
  linarith only [hp]

theorem weight_bounds (ht : 100 ≤ T) (hs : (span ν:ℝ) ≤ 5*T) (hℓ : ℓ ≤ span ν) :
    1/2 ≤ weight T ν ℓ ∧ weight T ν ℓ ≤ 1 := by
  have ht' : 0 < T := by linarith only [ht]
  have hh := height_pos ν ℓ
  have hm : height ν ℓ ≤ 1 := by
    rw [height_eq hℓ]
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hu : (height ν ℓ)^(1/4:ℝ) ≤ 1 :=
    Real.rpow_le_one hh.le hm (by norm_num)
  have hb : (ℓ:ℝ)/(20*T) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(Nat.cast_le.mpr hℓ : (ℓ:ℝ) ≤ span ν),hs]
  unfold weight
  constructor
  · linarith only [hu,hb]
  · exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

theorem clip_small (ht : 100 ≤ T) : 1/T^3 ≤ 1/100 :=
  one_div_le_one_div_of_le (by norm_num)
    (ht.trans (le_self_pow₀ (by linarith) (by decide)))

theorem weight_step (ht : 100 ≤ T)
    (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ (height ν ℓ)^(1/4:ℝ)/10^8 + 1/10^8/T)
    (hs : (span ν:ℝ) ≤ 5*T) (hℓ : ℓ < span ν) :
    weight T ν (ℓ+1)*(1+20*(Δ+1/T^3)) ≤ weight T ν ℓ := by
  have ht' : 0 < T := by linarith only [ht]
  have hc : 1/T^3 ≤ (1/10000)/T := by
    rw [div_le_div_iff₀ (by positivity) ht']
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 2) ht'.le
    linarith only [he]
  have hh := Real.rpow_pos_of_pos (height_pos ν ℓ) (1/4:ℝ)
  have hm := mul_le_mul_of_nonneg_right (weight_bounds ht hs hℓ).2
    (show 0 ≤ 20*(Δ+1/T^3) by positivity)
  rw [mul_add,mul_one]
  have ha : weight T ν (ℓ+1) + 20*(Δ+1/T^3) ≤ weight T ν ℓ := by
    unfold weight
    push_cast
    have hg := height_growth ν ℓ
    rw [show ((ℓ:ℝ)+1)/(20*T) = ℓ/(20*T)+(1/20)/T by ring]
    rw [div_eq_mul_inv (1/10^8)] at hΔ'
    rw [div_eq_mul_inv (1/10000)] at hc
    rw [div_eq_mul_inv (1/20)]
    linarith only [hg,hΔ',hc,hh,inv_pos.mpr ht']
  linarith only [ha,hm]


end Slicing.Paper.Follow
end
end

@[expose] public section

/-! # §14. A bounded stopping potential in the local row coordinates -/
noncomputable section
namespace Slicing.Paper.Follow
open Finset Real
open scoped Classical
variable {T ν D d v z t Δ c p ρ : ℝ} {ℓ : ℕ}

def unit (T ν : ℝ) (ℓ : ℕ) (z t D : ℝ) :=
  if ℓ < span ν then max 0 (1-weight T ν ℓ*H z t/(10*D)) else 0

theorem unit_nn (T ν : ℝ) (ℓ : ℕ) (z t D : ℝ) : 0 ≤ unit T ν ℓ z t D := by
  unfold unit
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem unit_le (ht : 100 ≤ T) (hs : (span ν:ℝ) ≤ 5*T)
    (hz : 0 ≤ z) (t : ℝ) (hd : 0 ≤ D) (ℓ : ℕ) :
    unit T ν ℓ z t D ≤ 1 := by
  unfold unit
  split
  next hℓ =>
    have hw : 0 ≤ weight T ν ℓ := (by norm_num : (0:ℝ) ≤ 1/2).trans
      (weight_bounds ht hs hℓ.le).1
    exact max_le zero_le_one (sub_le_self _ (div_nonneg
      (mul_nonneg hw (H_nn hz t)) (by positivity)))
  exact zero_le_one

theorem unit_scale (hc : 0 < c) (T ν : ℝ) (ℓ : ℕ) (z t D : ℝ) :
    unit T ν ℓ (c*z) (c*t) (c*D) = unit T ν ℓ z t D := by
  have hx : H (c*z) (c*t) = c*H z t := by
    rw [H,H,mul_max_of_nonneg _ _ hc.le]
    congr 1 <;> ring
  simp only [unit,hx,show weight T ν ℓ*(c*H z t) = c*(weight T ν ℓ*H z t) by ring,
    show 10*(c*D) = c*(10*D) by ring,mul_div_mul_left _ _ hc.ne']

theorem unit_start (ht : 100 ≤ T) (hs : (span ν:ℝ) ≤ 5*T)
    (hd : 0 < d) (hv : 0 ≤ v) (hν : ν = (p*d)⁻¹) (hp : 0 < p) (hρ : 1/2 ≤ ρ) :
    1/2 ≤ unit T ν 0 d v (ρ*size ν/p) := by
  have hρ' : 0 < ρ := by linarith only [hρ]
  have hsize := size_pos ν
  have hℓ : 0 < span ν := by unfold span;omega
  rw [unit,ite_eq_left hℓ]
  refine le_trans ?_ (le_max_right _ _)
  have h₁ := mul_le_of_le_one_left (H_nn hd.le v) (weight_bounds ht hs hℓ.le).2
  have h₂ := (h₁.trans (H_le hd.le hv)).trans (length_bound hp hd hν)
  have h₃ : weight T ν 0*H d v/(10*(ρ*size ν/p)) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    apply h₂.trans
    field_simp
    linarith only [hρ]
  linarith only [h₃]

theorem under_cap (ht : 100 ≤ T) (hs : (span ν:ℝ) ≤ 5*T)
    (hz : 0 ≤ z) (hD : 0 < D) (hΔ : Δ ≤ 1/100)
    (hr : H d v ≤ (1+14*Δ)*H z t) (hu : 0 < unit T ν ℓ z t D) :
    ℓ < span ν ∧ d ≤ 100*D := by
  unfold unit at hu
  split at hu
  next hℓ =>
    have hl := (div_lt_iff₀ (show 0 < 10*D by positivity)).mp
      (show weight T ν ℓ*H z t/(10*D) < 1 by
        linarith only [(lt_max_iff.mp hu).resolve_left (lt_irrefl _)])
    have hb := mul_le_mul_of_nonneg_right (weight_bounds ht hs hℓ.le).1 (H_nn hz t)
    have hc := mul_le_mul_of_nonneg_right hΔ (H_nn hz t)
    exact ⟨hℓ,by linarith only [hr,hb,hc,hl,H_half d v,hD]⟩
  exact (lt_irrefl _ hu).elim


end Slicing.Paper.Follow
end
end

@[expose] public section

/-! # §14. A one-step deficit estimate in endpoint units -/
noncomputable section
namespace Slicing.Paper.Follow
open Finset Real
open scoped Classical
variable {T ν D d v z t Δ c p ρ : ℝ} {ℓ : ℕ}

def delta (T ν : ℝ) (ℓ : ℕ) :=
  (height ν ℓ)^(1/4:ℝ)/10^8 + 1/10^8/T

theorem delta_bounds (ht : 100 ≤ T) (hℓ : ℓ < span ν) :
    0 ≤ delta T ν ℓ ∧ delta T ν ℓ ≤ 1/100 := by
  have hh := height_pos ν ℓ
  have ht' : 0 < T := by linarith only [ht]
  have hb := Real.rpow_le_one hh.le ((height_half hℓ).trans (by norm_num)) (by norm_num : (0:ℝ) ≤ 1/4)
  unfold delta
  refine ⟨by positivity,?_⟩
  linarith only [hb,div_le_self (by norm_num : (0:ℝ) ≤ 1/10^8) (by linarith : 1 ≤ T)]

def radius (ρ p ν : ℝ) (ℓ : ℕ) := ρ*size ν/(2^ℓ*p)

theorem radius_pos (hp : 0 < p) (hρ : 0 < ρ) (ν : ℝ) (ℓ : ℕ) :
    0 < radius ρ p ν ℓ := by
  have := size_pos ν
  unfold radius
  positivity

theorem radius_eq (hp : 0 < p) (ρ ν : ℝ) (ℓ : ℕ) :
    2^60*p*height ν ℓ*radius ρ p ν ℓ = ρ := by
  have := size_pos ν
  rw [radius,height,span_pow]
  field_simp

theorem radius_cap (hp : 0 < p) (hρ : 0 < ρ) (hc : d ≤ 100*radius ρ p ν ℓ) :
    10^12*p*height ν ℓ*d ≤ ρ := by
  have := height_pos ν ℓ
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ 10^12*p*height ν ℓ by positivity)
  linarith only [hm,radius_eq hp ρ ν ℓ,hρ]

theorem unexpired (hp : 0 < p) (hρ : 0 < ρ) (hc : d ≤ 100*radius ρ p ν ℓ)
    (hℓ : ℓ < span ν) (hd : ρ/(100*p) ≤ d) : ℓ+1 < span ν := by
  by_contra! hh
  have he : height ν ℓ = 1/2 := by
    rw [height_eq hℓ.le,show span ν - ℓ = 1 by omega,pow_one]
  have hm := radius_cap hp hρ hc
  rw [he] at hm
  linarith only [hm,(div_le_iff₀ (by positivity)).mp hd,hρ]

def coeff (T ν : ℝ) (ℓ : ℕ) (D : ℝ) :=
  weight T ν (ℓ+1)*(1+2*(1/T^3))/(10*D)

theorem coeff_bounds (ht : 100 ≤ T) (hs : (span ν:ℝ) ≤ 5*T)
    (hℓ : ℓ < span ν) (hD : 0 < D) (hc : d ≤ 100*D) :
    0 ≤ coeff T ν ℓ D ∧ coeff T ν ℓ D*d ≤ 20 := by
  have ht' : 0 < T := by linarith only [ht]
  obtain ⟨hl,hu⟩ := weight_bounds ht hs hℓ
  have hw : 0 ≤ weight T ν (ℓ+1) := by linarith only [hl]
  have hk := mul_le_of_le_one_left (show 0 ≤ 1+2*(1/T^3) by positivity) hu
  unfold coeff
  refine ⟨by positivity,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hq : weight T ν (ℓ+1)*(1+2*(1/T^3)) ≤ 2 := by linarith only [hk,clip_small ht]
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ weight T ν (ℓ+1)*(1+2*(1/T^3)))).trans
    ((mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 100*D)).trans_eq (by ring))

theorem deficit {Δ e y : ℝ} (ht : 100 ≤ T) (hs : (span ν:ℝ) ≤ 5*T)
    (hℓ : ℓ < span ν) (hD : 0 < D) (hz : 0 ≤ z)
    (hu : 0 < unit T ν ℓ z t D) (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ delta T ν ℓ)
    (hy : y ≤ (1+20*(Δ+1/T^3))*H z t + (1+2*(1/T^3))*e) :
    unit T ν ℓ z t D ≤ (1-weight T ν (ℓ+1)*y/(10*D)) + coeff T ν ℓ D*e := by
  have hw := (le_trans (by norm_num : (0:ℝ) ≤ 1/2) (weight_bounds ht hs hℓ).1)
  have h₁ := mul_le_mul_of_nonneg_left hy hw
  have h₂ := mul_le_mul_of_nonneg_right (weight_step ht hΔ hΔ' hs hℓ) (H_nn hz t)
  rw [unit,ite_eq_left hℓ] at hu ⊢
  rw [max_eq_right ((lt_max_iff.mp hu).resolve_left (lt_irrefl _)).le,coeff]
  have h₃ : weight T ν (ℓ+1)*y - weight T ν (ℓ+1)*(1+2*(1/T^3))*e ≤ weight T ν ℓ*H z t := by
    linarith only [h₁,h₂]
  rw [div_mul_eq_mul_div]
  linarith only [show weight T ν (ℓ+1)*y/(10*D) - weight T ν (ℓ+1)*(1+2*(1/T^3))*e/(10*D) ≤
    weight T ν ℓ*H z t/(10*D) by rw [← sub_div]; exact div_le_div_of_nonneg_right h₃ (by positivity)]

end Slicing.Paper.Follow
end
end

@[expose] public section

/-! # §14. The conditional charge controls the drop in the stopping potential -/
noncomputable section
namespace Slicing.Paper.LogData.Test
open Slicing.Frame
variable {n k : ℕ} {d : LogData n k} (t : d.Test)

def sqDen (i : Fin k) := (d.ell i+d.v i ⬝ᵥ t.D)^2+d.ε^2+quad t.S (d.v i)

theorem sqDen_nn (i : Fin k) : 0 ≤ t.sqDen i :=
  add_nonneg (by positivity) (quad_nn t.ok.2.1 _)

end Slicing.Paper.LogData.Test
end

noncomputable section
namespace Slicing.Paper.Signing.Chosen.ProbeExit
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open Follow
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {x : Chosen h t hf} {U : Rows n m}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K C₂ : ℝ} {a : Driver μ} {A : Listed s.d w.F₀}
    (p : x.ProbeExit a U K C₂ A)

variable {ν z v D : ℝ} {ℓ : ℕ}

theorem keep (i : Fin k)
    (hs : (Follow.span ν : ℝ) ≤ 5*s.d.T) (hℓ : ℓ+1 < Follow.span ν)
    (hz : 0 ≤ z) (hd : 0 < D) (hu : 0 < Follow.unit s.d.T ν ℓ z v D)
    (hr : Follow.H (x.input.l2 x.U i) (quad x.U (s.d.v i)) ≤
      (1+14*Follow.delta s.d.T ν ℓ)*Follow.H z v)
    (hv : 100*quad x.U (s.d.v i) ≤ x.input.l2 x.U i)
    (ω : p.q.α) :
    Follow.unit s.d.T ν ℓ z v D ≤
      Follow.unit s.d.T ν (ℓ+1) ((p.test ω).sqDen i) (quad (p.test ω).S (s.d.v i)) D +
      p.charge i (Follow.coeff s.d.T ν ℓ D) ω := by
  have ht : 100 ≤ s.d.T := x.input.ht
  have ht' : 0 < s.d.T := s.T_pos
  have hd' := (delta_bounds ht (Nat.lt_of_succ_lt hℓ)).1
  have hm := x.input.height_bounds
  let d' := if p.clipped i ω then 0 else (p.test ω).sqDen i
  have hc : d' ≤ (1+1/s.d.T^3) * ((x.input.μ i +
      p.q.a.projection x.input.origin (s.d.v i) ω)^2 + s.d.ε^2 +
      x.input.height^2*(quad x.U (s.d.v i)+quad (cov (p.q.a.V ω)) (s.d.v i))) +
      2*(1/s.d.T^3)*x.input.l2 x.U i := by
    unfold d'
    split
    · have := quad_nn x.optimal.psd (s.d.v i)
      have := quad_nn (factor_psd (p.q.a.V ω)) (s.d.v i)
      have : 0 < x.input.l2 x.U i := x.optimal.l2_pos i
      positivity
    next h => exact p.test_denominator i ω h
  have hy := H_step (μ:=x.input.μ i) (ε:=s.d.ε)
    (by positivity) (clip_small ht) hd' (show x.input.l2 x.U i = _ from rfl)
    (quad_nn x.optimal.psd (s.d.v i)) hv hm.1 hm.2.le (quad_nn (factor_psd _) _)
    hz hr (p.test_variance ω i) hc
  refine (Follow.deficit ht hs (Nat.lt_of_succ_lt hℓ) hd hz hu hd' le_rfl hy).trans ?_
  unfold charge
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  unfold d'
  split
  · have hn := Follow.H_nn (le_refl (0:ℝ)) (quad (p.test ω).S (s.d.v i))
    have hw := (by norm_num : (0:ℝ) ≤ 1/2).trans (weight_bounds ht hs hℓ.le).1
    have hu' := Follow.unit_nn s.d.T ν (ℓ+1) ((p.test ω).sqDen i)
      (quad (p.test ω).S (s.d.v i)) D
    linarith only [hu',div_nonneg (mul_nonneg hw hn) (show 0 ≤ 10*D by positivity)]
  rw [Follow.unit,ite_eq_left hℓ,add_zero]
  exact le_max_right _ _

end Slicing.Paper.Signing.Chosen.ProbeExit
end
end

@[expose] public section

/-! # §14. Data transported across adjacent tests -/
noncomputable section
namespace Slicing.Paper.Follow
open Finset Matrix Slicing.Frame Motion
open scoped Classical

structure Profile (n k : ℕ) where
  S : Finset (Fin k)
  ν : Fin k → ℝ
  dir : Fin k → Fin n → ℝ

namespace Profile
variable {n k : ℕ} {d : LogData n k} (b : Profile n k)
  (ℓ : ℕ) (w : d.Test)

structure Ready (b : Profile n k) (d : LogData n k) (F : Finset (Fin n)) : Prop where
  length : ∀ i ∈ b.S, d.L^(-5/2:ℝ) ≤ b.ν i
  unit : ∀ i ∈ b.S, ∑ j, (b.dir i j)^2 = 1
  support : ∀ i ∈ b.S, ∀ j ∉ F, b.dir i j = 0
  column : ∀ j, ∑ i ∈ b.S, (b.dir i j)^2 ≤ d.L^6/d.p
  positive : ∀ i ∈ b.S, 0 < (d.v i ⬝ᵥ b.dir i)^2

def h (i : Fin k) := height (b.ν i) ℓ
def D (d : LogData n k) (i : Fin k) := radius ((d.v i ⬝ᵥ b.dir i)^2) d.p (b.ν i) ℓ
def part (d : LogData n k) (i : Fin k) (a v : ℝ) :=
  b.h ℓ i * Follow.unit d.T (b.ν i) ℓ a v (b.D ℓ d i)

def potential (p : ℝ) (w : d.Test) :=
  ∑ i ∈ b.S, b.h ℓ i * Follow.unit d.T (b.ν i) ℓ (w.sqDen i) (quad w.S (d.v i))
    (radius ((d.v i ⬝ᵥ b.dir i)^2) p (b.ν i) ℓ)

theorem potential_nn (p : ℝ) : 0 ≤ b.potential ℓ p w :=
  sum_nonneg fun _ _ => mul_nonneg (height_pos _ _).le (unit_nn ..)

theorem expired (p : ℝ) (h : ∀ i ∈ b.S, span (b.ν i) ≤ ℓ) : b.potential ℓ p w = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [unit,ite_eq_right (not_lt.mpr (h i hi)),mul_zero]

variable {b ℓ} {F : Finset (Fin n)} (a : b.Ready d F)
  (ht : 100 ≤ d.T) (hl : d.T = Real.log d.L)

include a ht hl in
theorem Ready.length_bound {i} (hi : i ∈ b.S) :
    (span (b.ν i):ℝ) ≤ 5*d.T :=
  (span_bound d.L_ge ht hl (a.length i hi)).2

def Ready.list {ℓ : ℕ} (a : b.Ready d F) (ht : 100 ≤ d.T) (hl : d.T = Real.log d.L)
    {R : Finset (Fin k)} (hs : R ⊆ b.S) (he : ∀ i ∈ R, ℓ < span (b.ν i)) :
    Listed d F where
  S := R
  H := b.h ℓ
  dir := b.dir
  unit i hi := a.unit i (hs hi)
  support i hi := a.support i (hs hi)
  column _ j := (sum_le_sum_of_subset_of_nonneg
    ((filter_subset _ _).trans hs) (fun _ _ _ => sq_nonneg _)).trans (a.column j)
  minimum i hi := height_lower d.L_ge ht hl (a.length i (hs hi)) _
  maximum i hi := height_half (he i hi)

include a ht hl in
theorem Ready.card {R : Finset (Fin k)} (hs : R ⊆ b.S) (he : ∀ i ∈ R, ℓ < span (b.ν i)) :
    ((R.image (b.h ℓ)).card:ℝ) ≤ 5*d.T := by
  let m := ⌊5*d.T⌋₊
  let g (r : ℕ) : ℝ := 1/2^(r+1)
  have hi : R.image (b.h ℓ) ⊆ (range m).image g := by
    intro _ h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hr := he i hi
    have hb : span (b.ν i) ≤ m := Nat.le_floor (a.length_bound ht hl (hs hi))
    refine mem_image.mpr ⟨span (b.ν i) - ℓ - 1,mem_range.mpr (by omega),?_⟩
    unfold g
    rw [Profile.h,height_eq hr.le,show span (b.ν i) - ℓ - 1 + 1 = span (b.ν i) - ℓ by omega]
  exact (Nat.cast_le.mpr (((card_le_card hi).trans card_image_le).trans_eq (card_range m))).trans
    (Nat.floor_le (by linarith only [ht]))

end Profile
end Slicing.Paper.Follow
end
end

@[expose] public section

/-! # §14. Exact invariance of the potential under restriction of row coordinates -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Follow
open Manuscript (massFree)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {b : Profile n k} {ℓ : ℕ}

theorem Normalized.dir (g : u.Normalized d) (i : Fin k)
    {v : Fin n → ℝ} (hv : ∀ j ∈ u.J, v j = 0) :
    s.d.v i ⬝ᵥ v = massFree (s.d.v i) u.J * (d.v i ⬝ᵥ v) := by
  rw [dotProduct_comm,← Outgoing.dot_project u.J _ hv,g.row,dotProduct_smul,
    smul_eq_mul,dotProduct_comm]

theorem Scales.before_ready (g : u.Scales P d) {F : Finset (Fin n)}
    (a : b.Ready d F) (hF : F ⊆ w.F₀) (hp : Disjoint F u.J) : b.Ready s.d w.F₀ := by
  refine ⟨fun i hi => by rw [← g.large];exact a.length i hi,a.unit,
    fun i hi j hj => a.support i hi j (fun h => hj (hF h)),?_,?_⟩
  · intro j
    have ht := a.column j
    rw [g.price,g.large] at ht
    exact ht.trans (div_le_div_of_nonneg_left (by positivity) s.d.p_pos
      (by linarith only [s.d.p_pos]))
  intro i hi
  have hv (j) (hj : j ∈ u.J) := a.support i hi j (disjoint_right.mp hp hj)
  rw [g.toNormalized.dir i hv,mul_pow]
  exact mul_pos (sq_pos_of_pos (g.pos _)) (a.positive i hi)

theorem Scales.potential (g : u.Scales P d) (b : Profile n k) (ℓ : ℕ)
    (t : d.Test) (hf : t.Free u.J)
    (hF : ∀ i ∈ b.S, ∀ j ∈ u.J, b.dir i j = 0) :
    b.potential ℓ (d.p/2) t =
      ∑ i ∈ b.S, b.part ℓ s.d i (u.Zout t i) (quad t.S (s.d.v i)) := by
  apply sum_congr rfl
  intro i hi
  let a := massFree (s.d.v i) u.J
  have ha : 0 < a := g.pos i
  have hD : s.d.v i ⬝ᵥ t.D = a*(d.v i ⬝ᵥ t.D) := g.toNormalized.dir i hf.1
  have hS : quad t.S (s.d.v i) = a^2 * quad t.S (d.v i) := by
    rw [← hf.quad_project,g.row,quad,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,
      smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
    rfl
  have hε : u.rowFloor i = a*d.ε := by rw [rowFloor,g.floor,mul_comm]
  have hscore : u.after i = a*d.ell i := g.score i
  have hz : u.Zout t i = a^2*t.sqDen i := by
    rw [Zout,hscore,hD,hS,hε,LogData.Test.sqDen]
    ring
  have hd : b.D ℓ s.d i = a^2 * Follow.radius ((d.v i ⬝ᵥ b.dir i)^2) (d.p/2) (b.ν i) ℓ := by
    rw [Profile.D,g.toNormalized.dir i (hF i hi),g.price,mul_div_cancel_left₀ _ (by norm_num),
      Follow.radius,Follow.radius,mul_pow]
    unfold a
    ring
  rw [Profile.part,hz,hS,hd,unit_scale (sq_pos_of_pos ha),g.small,s.hT]

theorem Normalized.project_potential (g : u.Normalized d) (b : Profile n k) (ℓ : ℕ)
    (t : d.Test) :
    b.potential ℓ (d.p/2) (t.projectTo u.J) = b.potential ℓ (d.p/2) t := by
  apply sum_congr rfl
  intro i _
  simp only [LogData.Test.sqDen,LogData.Test.projectTo,Outgoing.dot_project _ _ (g.off i),
    Outgoing.trim_quad _ _ (g.off i)]

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §14. One upper-exit sample serves the whole family of rows -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen.ProbeExit
open Finset MeasureTheory Matrix Slicing.Frame Clip Motion Motion.Run Height.Input
open Follow
open scoped Classical
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {x : Chosen h t hf} {U : Rows n m}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K C₂ : ℝ} {a : Driver μ} {A : Listed s.d w.F₀}
    (p : x.ProbeExit a U K C₂ A)

def jump := ∫ ω, p.q.a.N ω ∂p.q.μ

def costs :=
  2*s.d.T^6*((s.B' (x.input.D+x.input.Y) x.U + p.jump)/s.d.L^190) +
    200*(6*p.jump + s.B' (x.input.D+x.input.Y) x.U/s.d.L^100)

def upperCost := x.input.upperGap p.q.a U p.q.μ (p.b.output p.q p.ξ)

theorem jump_nonneg : 0 ≤ p.jump := integral_nonneg p.q.counts

theorem costs_nonneg : 0 ≤ p.costs := by
  have ht := s.T_pos
  have hl := zero_lt_one.trans_le s.d.L_ge
  have hn := p.jump_nonneg
  have hb : 0 ≤ s.B' (x.input.D+x.input.Y) x.U := s.q.bn.trans x.optimal.B'_ge
  unfold costs
  positivity

set_option maxHeartbeats 1200000 in
theorem path (S : Finset (Fin k)) (H c : Fin k → ℝ)
    (hH : ∀ i ∈ S, 0 ≤ H i ∧ H i ≤ 1)
    (hc : ∀ i ∈ S, 0 ≤ c i ∧ c i*x.input.l2 x.U i ≤ 20)
    {F : ℝ} (hF : 0 ≤ F) :
    ∃ ω, (∑ i ∈ S, H i*p.charge i (c i) ω) + F/2*(p.test ω).gap ≤
      p.costs + F*p.upperCost := by
  have := p.plus_prob
  have hi (i) (h : i ∈ S) :=
    (p.charge_bound i (hc i h).1 (hc i h).2).1.const_mul (H i)
  have hj := p.test_gap.1.const_mul (F/2)
  have hsum := integrable_finsetSum S hi
  obtain ⟨ω,hω⟩ := exists_le_integral (hsum.add hj)
  refine ⟨ω,hω.trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hsum hj,integral_finsetSum S hi,integral_const_mul,p.test_gap.2]
  apply add_le_add
  · let r := fun i => (∫ ω, quad (cov (p.q.a.V ω)) (s.d.v i) ∂p.q.plus)/x.input.l2 x.U i
    have hr (i) : 0 ≤ r i := div_nonneg (integral_nonneg fun _ => quad_nn (factor_psd _) _)
      (x.optimal.l2_pos i).le
    let g := fun i => p.q.plus.real {ω | p.clipped i ω} + 100*r i
    have hg (i) : 0 ≤ g i :=
      add_nonneg measureReal_nonneg (mul_nonneg (by norm_num) (hr _))
    refine le_trans (b:=∑ i ∈ S, g i) (sum_le_sum fun i hi => ?_) ?_
    · rw [integral_const_mul]
      have h₁ := (p.charge_bound i (hc i hi).1 (hc i hi).2).2
      rw [mul_div_assoc] at h₁
      exact (mul_le_mul_of_nonneg_left h₁ (hH i hi).1).trans
        (mul_le_of_le_one_left (hg i) (hH i hi).2)
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hg i)).trans ?_
    unfold g
    rw [sum_add_distrib,← mul_sum,costs]
    exact add_le_add p.clipped_sum ((mul_le_mul_of_nonneg_left p.rate_sum
      (by norm_num : (0:ℝ) ≤ 100)).trans_eq (by unfold jump; ring))
  · have hu : 0 ≤ p.upperCost := p.gap
    change F/2*(x.input.height*p.upperCost) ≤ _
    linarith only [mul_le_mul_of_nonneg_left x.input.height_bounds.2.le (mul_nonneg hF hu)]

end Slicing.Paper.Signing.Chosen.ProbeExit
end
end

@[expose] public section

/-! # §14. Continuation, activation and stopping before the upper exit -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Follow
open Manuscript (massFree)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r₀ : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r₀} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {b : Profile n k} {ℓ : ℕ}
namespace Chosen
open Motion Clip Height.Input
variable (x : Chosen h t hf)

structure Visit (x : Chosen h t hf) (b : Profile n k) (ℓ : ℕ) where
  z : Fin k → ℝ
  v : Fin k → ℝ
  nonneg : ∀ i ∈ b.S, 0 ≤ z i
  ready : b.Ready s.d w.F₀

namespace Visit
variable {x} (r : x.Visit b ℓ)

def live :=
  b.S.filter fun i => 0 < Follow.unit s.d.T (b.ν i) ℓ (r.z i) (r.v i) (b.D ℓ s.d i)

def Good (i : Fin k) : Prop :=
  Follow.H (x.input.l2 x.U i) (quad x.U (s.d.v i)) ≤
      (1+14*Follow.delta s.d.T (b.ν i) ℓ)*Follow.H (r.z i) (r.v i) ∧
    (s.d.v i ⬝ᵥ b.dir i)^2/(100*s.d.p) ≤ x.input.l2 x.U i ∧
    s.d.ε^2*s.d.L^8 ≤ x.input.l2 x.U i

def active := r.live.filter r.Good

def small (_r : x.Visit b ℓ) (i : Fin k) :=
  100*quad x.U (s.d.v i) ≤ x.input.l2 x.U i

def moving := r.active.filter r.small

def paying := r.active.filter (fun i => ¬r.small i)

def stop := r.live \ r.active

theorem sub : r.active ⊆ b.S := (filter_subset _ _).trans (filter_subset _ _)

theorem live_length {i} (hi : i ∈ r.live) : ℓ < span (b.ν i) := by
  have he := (mem_filter.mp hi).2
  unfold Follow.unit at he
  split at he
  next hh => exact hh
  exact False.elim (lt_irrefl _ he)

include r in
theorem length {i} (hi : i ∈ b.S) : (span (b.ν i):ℝ) ≤ 5*s.d.T :=
  r.ready.length_bound x.input.ht (by rw [s.hT,s.hL];rfl) hi

include r in
theorem positive {i} (hi : i ∈ b.S) : 0 < b.D ℓ s.d i :=
  radius_pos s.d.p_pos (r.ready.positive _ hi) _ _

theorem cap {i} (hi : i ∈ r.active) : x.input.l2 x.U i ≤ 100*b.D ℓ s.d i :=
  (under_cap x.input.ht (r.length (r.sub hi)) (r.nonneg i (r.sub hi))
    (r.positive (r.sub hi)) (delta_bounds x.input.ht (r.live_length (mem_filter.mp hi).1)).2
    (mem_filter.mp hi).2.1 (mem_filter.mp (mem_filter.mp hi).1).2).2

theorem next {i} (hi : i ∈ r.active) : ℓ+1 < span (b.ν i) :=
  unexpired s.d.p_pos (r.ready.positive _ (r.sub hi)) (r.cap hi)
    (r.live_length (mem_filter.mp hi).1) (mem_filter.mp hi).2.2.1

theorem pay_sub : r.paying ⊆ b.S := (filter_subset _ _).trans r.sub
theorem move_sub : r.moving ⊆ b.S := (filter_subset _ _).trans r.sub

theorem pay_live {i} (hi : i ∈ r.paying) : ℓ < span (b.ν i) :=
  r.live_length (mem_filter.mp (mem_filter.mp hi).1).1

def list : Listed s.d w.F₀ :=
  r.ready.list x.input.ht (by rw [s.hT,s.hL];rfl) r.pay_sub (fun _ hi => r.pay_live hi)

theorem card : ((r.list.S.image r.list.H).card:ℝ) ≤ 5*s.d.T :=
  r.ready.card x.input.ht (by rw [s.hT,s.hL];rfl) r.pay_sub (fun _ hi => r.pay_live hi)

theorem prescribed {m : ℕ} (U : Rows n m) (hU : cov U = x.U) :
    r.list.Prescribed U x.input.origin := by
  intro i hi
  rw [x.auxList_length hU,hU]
  obtain ⟨ha,hs⟩ := mem_filter.mp (show i ∈ r.paying from hi)
  have hcap := radius_cap s.d.p_pos (r.ready.positive i (r.sub ha)) (r.cap ha)
  refine ⟨?_,hcap,(mem_filter.mp ha).2.2.2⟩
  have he : s.d.ell i+s.d.v i ⬝ᵥ x.input.origin = x.input.μ i := by
    rw [Height.Input.μ,w.g_eq,origin,dotProduct_add,add_assoc]
    rfl
  rw [he]
  have hx : x.input.l2 x.U i < 100*quad x.U (s.d.v i) := not_le.mp hs
  change (x.input.μ i)^2+s.d.ε^2+quad x.U (s.d.v i) < _ at hx
  linarith only [hx,sq_nonneg s.d.ε,quad_nn x.optimal.psd (s.d.v i)]

end Visit
end Chosen
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §14. Selection of a single predecessor for all continuing rows -/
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

def mass (i : Fin k) := b.part ℓ s.d i (r.z i) (r.v i)

def amount := ∑ i ∈ b.S, r.mass i

def fixedCost := (∑ i ∈ r.stop, b.h ℓ i) + (∑ i ∈ r.paying, b.h ℓ i)

def price (_r : x.Visit b ℓ) (i : Fin k) :=
  Follow.coeff s.d.T (b.ν i) ℓ (b.D ℓ s.d i)

theorem mass_le {i} (hi : i ∈ b.S) : r.mass i ≤ b.h ℓ i :=
  mul_le_of_le_one_right (height_pos _ _).le
    (unit_le x.input.ht (r.length hi) (r.nonneg i hi) _ (r.positive hi).le _)

theorem amount_le : r.amount ≤ r.fixedCost + ∑ i ∈ r.moving, r.mass i := by
  have he : r.amount = ∑ i ∈ r.live, r.mass i := by
    refine (sum_subset (filter_subset _ _) (fun i hi hh => ?_)).symm
    have ht := le_of_not_gt (fun h => hh (mem_filter.mpr ⟨hi,h⟩))
    rw [mass,Profile.part,le_antisymm ht (unit_nn ..),mul_zero]
  have hs : r.paying = r.active \ r.moving := by ext i; simp [paying,moving];tauto
  have hh : r.live ⊆ b.S := filter_subset _ _
  rw [he,← sum_sdiff (show r.active ⊆ r.live from filter_subset _ _) (f:=r.mass),
    ← sum_sdiff (show r.moving ⊆ r.active from filter_subset _ _) (f:=r.mass),←hs,←add_assoc]
  exact add_le_add (add_le_add
    (sum_le_sum fun _ hi => r.mass_le (hh (mem_sdiff.mp hi).1))
    (sum_le_sum fun _ hi => r.mass_le (r.pay_sub hi))) le_rfl

theorem next_part (i : Fin k) (hi : i ∈ r.moving) (ω : p.q.α) :
    r.mass i ≤ 1/2 * (b.h (ℓ+1) i * Follow.unit s.d.T (b.ν i) (ℓ+1)
      ((p.test ω).sqDen i) (quad (p.test ω).S (s.d.v i))
      (radius ((s.d.v i ⬝ᵥ b.dir i)^2) (s.d.p/2) (b.ν i) (ℓ+1))) +
        b.h ℓ i*p.charge i (r.price i) ω := by
  have ha := (mem_filter.mp hi).1
  have hS := r.move_sub hi
  have hk := p.keep i (r.length hS) (r.next ha) (r.nonneg _ hS) (r.positive hS)
    (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp ha).2.1 (mem_filter.mp hi).2 ω
  have he : b.h (ℓ+1) i = 2*b.h ℓ i := by rw [Profile.h,Profile.h,Follow.height,Follow.height,pow_succ]; ring
  rw [he,show radius ((s.d.v i ⬝ᵥ b.dir i)^2) (s.d.p/2) (b.ν i) (ℓ+1) = b.D ℓ s.d i by
    rw [Profile.D,radius,radius,pow_succ (2:ℝ) ℓ,show (2:ℝ)^ℓ*2*(s.d.p/2) = 2^ℓ*s.d.p by ring]]
  exact (mul_le_mul_of_nonneg_left hk (height_pos (b.ν i) ℓ).le).trans_eq
    (by unfold price Profile.h; ring)

theorem select {F : ℝ} (hF : 0 ≤ F) :
    ∃ w' : s.d.Test, r.amount + F/2*w'.gap ≤
      r.fixedCost + p.costs + F*p.upperCost + 1/2*b.potential (ℓ+1) (s.d.p/2) w' := by
  obtain ⟨ω,hω⟩ := p.path r.moving (b.h ℓ) r.price (fun i hi =>
    ⟨(height_pos _ _).le,(height_half (r.live_length
      (mem_filter.mp (mem_filter.mp hi).1).1)).trans (by norm_num)⟩) (fun i hi =>
    coeff_bounds x.input.ht (r.length (r.move_sub hi)) (r.live_length
      (mem_filter.mp (mem_filter.mp hi).1).1) (r.positive (r.move_sub hi))
      (r.cap (mem_filter.mp hi).1)) hF
  refine ⟨p.test ω,?_⟩
  have h₁ := sum_le_sum fun i hi => r.next_part p i hi ω
  rw [sum_add_distrib,← mul_sum] at h₁
  have h₂ := sum_le_sum_of_subset_of_nonneg r.move_sub
    (f:=fun i => b.h (ℓ+1) i * Follow.unit s.d.T (b.ν i) (ℓ+1)
      ((p.test ω).sqDen i) (quad (p.test ω).S (s.d.v i))
      (radius ((s.d.v i ⬝ᵥ b.dir i)^2) (s.d.p/2) (b.ν i) (ℓ+1)))
    (fun _ _ _ => mul_nonneg (height_pos _ _).le (unit_nn ..))
  unfold Profile.potential
  linarith only [r.amount_le,h₁,h₂,hω]

end Chosen.Visit
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §14. Endpoint profile, including the small loss on removed coordinates -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Follow
open Manuscript (massFree)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    {b : Profile n k} {ℓ : ℕ}
namespace Chosen
open Motion Clip Height.Input Slicing.Manuscript
variable (x : Chosen h t hf) {C K : ℝ} (e : s.ExitReady P C K)

def firstRows := s.d.frozenI.filter fun j => (L N)^(-5/2:ℝ) ≤ x.nu j

def first : Profile n k where
  S := x.firstRows.filter fun j => 1/2 ≤ ∑ i ∈ w.F₀, (s.d.v j i)^2
  ν := x.nu
  dir j := onFace (s.d.v j) w.J₀

theorem first_sub : x.first.S ⊆ x.firstRows := filter_subset _ _

theorem first_survive {j} (hj : j ∈ x.first.S) :
    1/2 ≤ ∑ i ∈ w.F₀, (s.d.v j i)^2 := (mem_filter.mp hj).2

include e in
theorem first_ready : x.first.Ready s.d w.F₀ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [s.hL]
    exact (mem_filter.mp (x.first_sub hj)).2
  · intro j hj
    exact onFace_unit (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (x.first_survive hj)))
  · intro j _ i hi
    have he : i ∈ w.J₀ := by
      by_contra he
      exact hi (mem_sdiff.mpr ⟨mem_univ _,he⟩)
    exact ite_eq_left he
  · intro j
    refine (sum_le_sum (fun i hi => onFace_coordinate (x.first_survive hi) j)).trans ?_
    rw [← mul_sum,le_div_iff₀ s.d.p_pos]
    have hu : x.first.S ⊆ s.d.frozenI := x.first_sub.trans (filter_subset _ _)
    have ht := sum_le_sum_of_subset_of_nonneg hu (f:=fun i => s.d.v i j ^ 2)
      (fun _ _ _ => sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left ht s.d.p_pos.le,e.col j]
  · intro i hi
    exact lt_of_lt_of_le (by norm_num) (onFace_dot (x.first_survive hi))

def beginVisit : x.Visit x.first 0 where
  z := x.input.l2 x.U
  v i := quad x.U (s.d.v i)
  nonneg i _ := (x.optimal.l2_pos i).le
  ready := x.first_ready e

theorem begin_part {i} (hi : i ∈ x.first.S) :
    min 1 (x.nu i) ≤ 2^61*(x.beginVisit e).mass i := by
  let ρ := (s.d.v i ⬝ᵥ x.first.dir i)^2
  have h₁ : 1/2 ≤ ρ := onFace_dot (x.first_survive hi)
  have hpos := s.d.p_pos
  have hν : 0 < x.nu i := inv_pos.mpr (mul_pos hpos (x.optimal.l2_pos i))
  have hu := unit_start (v:=quad x.U (s.d.v i)) (d:=x.input.l2 x.U i)
    x.input.ht ((x.beginVisit e).length hi) (x.optimal.l2_pos i)
    (quad_nn x.optimal.psd _) rfl hpos h₁
  change min 1 (x.nu i) ≤ 2^61*(Follow.height (x.nu i) 0 * Follow.unit s.d.T (x.nu i) 0
    (x.input.l2 x.U i) (quad x.U (s.d.v i)) (radius ρ s.d.p (x.nu i) 0))
  rw [radius,pow_zero,one_mul]
  refine (powers hν).2.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (height_pos _ _).le) (by norm_num))
  rw [Follow.height,pow_zero,span_pow]
  exact le_of_eq (by ring)

theorem start_bound (hcp : 0 ≤ s.cp) :
    x.V ≤ w.stepTerms + 2^61*(x.beginVisit e).amount := by
  have hL : 10^6 ≤ s.d.L := by linarith only [e.large]
  have hs : x.firstRows \ x.first.S ⊆ s.d.frozenI := sdiff_subset.trans (filter_subset _ _)
  have hh := e.col.lost (w:=w) P hL e.lambda e.unit hs (fun j hj => lt_of_not_ge
    (fun he => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,he⟩)))
  have hc : (∑ i ∈ x.firstRows \ x.first.S, min 1 (x.nu i)) ≤ w.E/s.d.L :=
    (sum_le_sum (fun _ _ => min_le_left _ _)).trans (by simpa using hh)
  have he := mul_le_mul_of_nonneg_right h.lower w.energy_nn
  rw [div_mul_eq_mul_div,one_mul] at he
  change (∑ i ∈ x.firstRows, min 1 (x.nu i)) ≤ _
  rw [← sum_sdiff x.first_sub,Visit.amount,mul_sum]
  refine add_le_add (hc.trans (he.trans ?_)) (sum_le_sum (fun _ hi => x.begin_part e hi))
  rw [Move.stepTerms]
  linarith only [s.Phi_nn w.z,s.Pi_nn x.input.ha.le hcp w.z,w.star_nn]

end Chosen
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §§11, 14. Passage from the local savings to a deterministic predecessor -/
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

theorem low :
    lowerScores s p.q.a p.q.μ (p.b.output p.q p.ξ) ≤ x.activeError C₂ +
      1/10000*((w.E+s.B' (x.input.D+x.input.Y) x.U)/s.d.L + p.q.gain + p.jump) +
      1/10000*(s.d.a*(w.E+s.B' (x.input.D+x.input.Y) x.U) + x.input.derivative x.U +
        p.q.gain + p.jump) := by
  have hm : Measurable (p.b.output p.q p.ξ) := p.b.atPoint_meas p.q.trip p.tracks.meas
  have hz : ∀ ω, ‖p.b.output p.q p.ξ ω‖ ≤ s.d.r :=
    p.b.box p.q.trip p.c.eq22 p.c.Y p.c.sc.scale_ge
  have hp := box_integrable (μ:=p.q.μ) hm hz (fun y => s.Phi (s.x+y))
    (s.continuous_Phi.comp (continuous_const.add continuous_id))
  have hi := box_integrable (μ:=p.q.μ) hm hz (fun y => s.Pi (s.x+y))
    (s.continuous_Pi.comp (continuous_const.add continuous_id))
  unfold lowerScores
  rw [integral_add hp.integrableOn hi.integrableOn]
  exact add_le_add p.lower p.pi

def InputForm : Prop :=
  (ℓ = 0 ∧ r.z = x.input.l2 x.U ∧ r.v = fun i => quad x.U (s.d.v i)) ∨
    (r.z = u.Zout t ∧ r.v = fun i => quad t.S (s.d.v i))

def Funded (K C₂ M B : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Driver μ} {U : Rows n (n+1+1+1)} (p : x.ProbeExit a U K C₂ r.list),
      r.fixedCost + p.costs + M*p.upperCost ≤ M*B

theorem from_fund {C M B : ℝ}
    (e : s.ExitReady P C K) (nz : Nonempty (Fin n)) (rp : s.PiReady P C)
    (h₂ : Driver.phiCoeff C 8 ≤ C₂) (hτ : Driver.phiCoeff C 8*s.τ*s.d.T ≤ 1/10000)
    (hM : 0 ≤ M) (hf : r.Funded K C₂ M B) :
    ∃ v : s.d.Test, r.amount + M/2*v.gap ≤ M*B +
      1/2*b.potential (ℓ+1) (s.d.p/2) v := by
  obtain ⟨Ω,mo,μ,pr,⟨a⟩⟩ := exists_driver
  obtain ⟨U,⟨p⟩⟩ := x.probe_exit a e nz rp r.list r.prescribed r.card h₂ hτ
  obtain ⟨v,hv⟩ := r.select p hM
  exact ⟨v,hv.trans (add_le_add (hf p) le_rfl)⟩

end Chosen.Visit

namespace Chosen
variable (x : Chosen h t hf) (rdy : b.Ready s.d w.F₀)

def ordinaryVisit (ℓ : ℕ) : x.Visit b ℓ where
  z := u.Zout t
  v i := quad t.S (s.d.v i)
  nonneg i _ := (u.Zout_pos t (h.pos i)).le
  ready := rdy

theorem normalized_visit (ℓ : ℕ) (ha : ∀ i ∈ b.S, ∀ j ∈ u.J, b.dir i j = 0) :
    (x.ordinaryVisit rdy ℓ).amount = b.potential ℓ (d.p/2) t :=
  (h.potential b ℓ t hf ha).symm

end Chosen
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §14. Saving part of the weighted counts in the supported comparison -/
noncomputable section
namespace Slicing.Paper
open Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} {d : LogData n k}

namespace Signing

private theorem weight_arith {T e ed X m f x y ε K A Cf Ch : ℝ}
    (hT : 1 ≤ T) (he : 0 ≤ e) (hd : 0 ≤ ed) (hX : 0 ≤ X) (hf : 0 ≤ f)
    (ha : 0 ≤ A) (hk : A+399 ≤ K) (hc : 4*K ≤ Cf) (hh : 8*(K+2*Cf) ≤ Ch)
    (hε : ε ≤ 1/8)
    (hm : X ≤ ed + m) (hx : x ≤ 2*X + f) (hy : y ≤ ε*X + f) :
    385*e/2 + A*T*(e+X+f) + (15+Cf)*T*x + Ch*T*y + T*e ≤
      Cf*T*e/2 + Ch*T*ed/2 + Ch/4*T*m + (K+Cf+Ch)*T*f := by
  have ht := zero_le_one.trans hT
  have ck : 0 ≤ K := by linarith only [ha,hk]
  have cf : 0 ≤ Cf := by linarith only [ck,hc]
  have ch : 0 ≤ Ch := by linarith only [ck,cf,hh]
  have h₁ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (15+Cf)*T)
  have h₂ := mul_le_mul_of_nonneg_left
    (hy.trans (add_le_add_left (mul_le_mul_of_nonneg_right hε hX) _))
    (by positivity : 0 ≤ Ch*T)
  have h₃ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ Ch/4*T)
  have h₄ := mul_le_mul_of_nonneg_left (show A + 194 ≤ Cf/2 by linarith only [hk,hc,ha])
    (mul_nonneg ht he)
  have h₅ := mul_le_mul_of_nonneg_left
    (show A+2*(15+Cf)+Ch/8 ≤ Ch/4 by linarith only [hk,hh]) (mul_nonneg ht hX)
  have h₆ := mul_le_mul_of_nonneg_left (show A+15 ≤ K by linarith only [hk])
    (mul_nonneg ht hf)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,mul_le_mul_of_nonneg_right hT he,
    mul_nonneg ht he,mul_nonneg ch (mul_nonneg ht hd)]

variable {u : Signing s w r} {o : OrderData N n k} {b : RowWidths N}
    {ε K A G F : ℝ}


theorem weighted_surplus (h : u.Estimates o b ε G F)
    (hnow : s.q.now ≠ 0) (hcp : 0 ≤ s.cp) (hf : 0 ≤ F)
    (ha : 0 ≤ A) (hk : A+399 ≤ K)
    (hc : 4*K ≤ s.d.Cf) (hh : 8*(K+2*s.d.Cf) ≤ s.d.Ch) (hε : ε ≤ 1/8) :
    s.gamma/2 + A*T N*(s.d.E.card+u.X+s.dFail w o b.D F) +
        (15+s.d.Cf)*T N*u.eNext + s.d.Ch*T N*u.edNext + T N*s.d.E.card ≤
      s.joint/2 + s.d.Ch/4*T N*u.markBound o b G F +
        (K+s.d.Cf+s.d.Ch)*T N*s.dFail w o b.D F := by
  have hfail : 0 ≤ s.dFail w o b.D F := by
    have ht := s.q.tp
    have hw := W_nn h.ha hcp w o
    unfold MaxInput.dFail
    split <;> positivity
  obtain ⟨hm,hd,he⟩ := u.bookkeeping h
  have hw := weight_arith s.q.tg (Nat.cast_nonneg s.d.E.card)
    (Nat.cast_nonneg s.d.ed) (show 0 ≤ u.X from Nat.cast_nonneg _) hfail ha hk hc hh hε hm he hd
  rw [MaxInput.joint,ite_eq_right hnow,s.betaPlus,s.hT,MaxInput.gamma]
  linarith only [hw]

end Signing
end Slicing.Paper

namespace Slicing.Paper
open Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} {d : LogData n k}
namespace Signing
variable {u : Signing s w r} {o : OrderData N n k} {b : RowWidths N}
    {ε K A G F R C : ℝ}

/-- Substituting (42), (61) leaves no outgoing row counts. -/
theorem late_surplus (h : u.Estimates o b ε G F)
    (hl : s.late = true) (hnow : s.q.now ≠ 0) (hcp : 0 ≤ s.cp) (hf : 0 ≤ F)
    (ha : 0 ≤ A) (hk : A+399 ≤ K)
    (hc : 4*K ≤ s.d.Cf) (hh : 8*(K+2*s.d.Cf) ≤ s.d.Ch) (hε : ε ≤ 1/8)
    (hM : s.d.Ch/4*G/s.q.M ≤ 1/2000)
    (hR : failCoeff s.d.Cf s.d.Ch R K G F ≤ C)
    (hsmall : failCoeff s.d.Cf s.d.Ch R K G F*T N^(-varsigma N b.D) ≤ 1/2000) :
    s.gamma/2 + A*T N*(s.d.E.card+u.X+s.dFail w o b.D F) +
        (15+s.d.Cf)*T N*u.eNext + s.d.Ch*T N*u.edNext +
        R*(T N^(-2-varsigma N b.D)*s.W w o) ≤
      s.joint/2 + (s.d.a*s.q.B + w.stepTerms)/1000 +
        C*T N^(-varsigma N b.D)*s.smallRows o := by
  have hm := weighted_surplus h hnow hcp hf ha hk hc hh hε
  have ht := s.q.tp
  have hv : 0 ≤ w.V := add_nonneg (add_nonneg s.q.bn w.energy_nn) (div_nonneg w.star_nn h.ha.le)
  have hv' := mul_nonneg h.ha.le hv
  have ht' := mul_nonneg ht.le (Nat.cast_nonneg s.d.E.card)
  have hv₁ : s.d.a*w.V ≤ s.mainRows w :=
    le_trans (le_add_of_nonneg_right (s.Pi_nn h.ha.le hcp w.z)) (le_add_of_nonneg_right ht')
  have hx := mul_le_mul_of_nonneg_right hM hv'
  have hr := mul_le_mul_of_nonneg_right hsmall (hv'.trans hv₁)
  have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR
    (Real.rpow_nonneg ht.le (-varsigma N b.D))) (s.smallRows_nn o)
  have hi := u.late_mark_identity o b R K G F hl
  linarith only [hm,ht',hv₁,hx,hr,hz,hi,s.mainRows_le w h.ha]

end Signing
end Slicing.Paper

namespace Slicing.Paper.Signing
open Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} {d : LogData n k}
    {u : Signing s w r} {P : Height.Params s.data}
    {h : u.Scales P d} {o : OrderData N n k} {I : Finset (Fin k)} {Yb : Fin n → ℝ}
    {t : d.Test} {hf : t.Free u.J} {b : RowWidths N}
    {ε G F D A B R K C g : ℝ}


theorem Chosen.surplus_comparison (c : Chosen h t hf)
    (p : u.LateConstants o b ε G F A B R K C)
    (h58 : s.d.a*s.d.p*(∑ i, (c.Y i)^2) ≤
      4*B*(T N^(-2-2*varsigma N b.D)*(s.W w o+u.X) +
        T N^(-2*varsigma N b.D)*(s.d.a*s.d.p*t.N)))
    {Z H : ℝ} (hz : c.input.ExitEstimate Z) (hh : u.RowEstimate o I Yb t c.input H)
    (hl : Z+H+d.Φ+g ≤
      s.gamma/2 + A*T N*(s.d.E.card+u.X+s.dFail w o b.D F) +
        R*(T N^(-2-varsigma N b.D)*s.W w o) +
        ((C-1)*s.d.a+s.iota)*s.q.B + c.activeError C + w.stepTerms/400 +
        99/100*(s.Phi w.z+s.Pi w.z) + w.Pstar/5 + s.d.a*s.d.p*t.N/20) :
    c.Comparison o I Yb b.D C (g + T N*(s.d.E.card+u.X+s.dFail w o b.D F) + s.d.a*s.q.B/2) := by
  refine ⟨Z,H,B,s.W w o+u.X,p.lift,h58,hz,hh,?_⟩
  have h₁ := late_surplus p.counts p.late p.now p.cp p.Fnn
    (add_nonneg p.Ann (by norm_num : (0:ℝ) ≤ 2)) (K := K) (by linarith only [p.direct]) p.cf p.ch p.miss p.marks p.rows p.small
  have h₂ := u.lift_loss p.counts.ha p.cp p.D p.Bnn p.lift p.Fnn o
  unfold losses room
  linarith only [h₁,h₂,hl,mul_nonneg p.counts.ha.le s.q.bn,w.terms_nn p.counts.ha.le p.cp]

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §14. Retaining the local surplus on every kept row -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Outgoing
open Manuscript (massFree)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (o : OrderData N n k) (Y₀ : Finset (Fin k)) (Yb : Fin n → ℝ)
  {d : LogData n k} (t : d.Test) (Y : Fin n → ℝ) (K : Finset (Fin k))
  (scale H : Fin k → ℝ) {θ v : ℝ}


def rowSlack (U : Matrix (Fin n) (Fin n) ℝ) (j : Fin k) :=
  u.term63 o Y₀ Yb t j + u.keptErr o Y₀ Yb t Y (H j) j -
    (u.psiOut t j - u.psiHat t Y U j)

theorem compare_late_surplus (hk : K ⊆ u.ordinary)
    (hpos : ∀ j ∈ u.ordinary, 0 < massFree (s.d.v j) u.J)
    (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hy : ∀ j ∈ K, |u.fallRatio Y j| ≤ 1/4)
    (hb : ∀ j ∈ u.linearRows o Y₀, |u.fixedShift o Yb j/w.g j| ≤ 1/4)
    (hscale : ∀ j ∈ u.ordinary \ K, 1 ≤ scale j)
    (hv : 1/2 ≤ v) (hv' : v ≤ 1) (hbox : ‖w.Dstar-v • Y‖ ≤ s.d.r) :
    (∑ j ∈ u.ordinary, u.psiOut t j) + w.Az Y ≤
      (∑ j, u.psiIn t Y (u.prescribedU t Y θ) j) + u.correction63 t o Y₀ Yb +
      u.lateTotal o Y₀ Yb t Y K scale H θ v -
      (∑ j ∈ K, u.rowSlack o Y₀ Yb t Y H (u.prescribedU t Y θ) j) := by
  have h₁ : (∑ j ∈ K, u.rowSlack o Y₀ Yb t Y H (u.prescribedU t Y θ) j) = _ :=
    sum_congr rfl (fun j _ => (show _ = u.term63 o Y₀ Yb t j + u.keptErr o Y₀ Yb t Y (H j) j -
      (u.psiOut t j - u.psiHat t Y (u.prescribedU t Y θ) j) from rfl))
  have h₂ := sum_le_sum (s := u.ordinary \ K) fun j hj =>
    u.skipped_row o Y₀ Yb t Y (mem_sdiff.mp hj).1 (hpos j (mem_sdiff.mp hj).1)
      (hunit j) he hθ hθ' (hscale j hj) (hb j)
  have h₃ := u.remove_lift t Y K (u.prescribedU t Y θ) hk hy hv hv' hbox
  have h₄ := sum_le_sum (s := u.exceptions) fun j _ => u.omitted_late t Y hθ hθ' j
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib] at h₁
  rw [sum_sub_distrib,sum_add_distrib] at h₂
  rw [sum_const_zero,sum_add_distrib,sum_const,nsmul_eq_mul] at h₄
  have h₅ := u.term63_sum o Y₀ Yb t
  rw [←sum_sdiff hk] at h₅
  have h₆ : (∑ j, u.psiIn t Y (u.prescribedU t Y θ) j) =
      ((∑ j ∈ u.ordinary \ K, u.psiIn t Y (u.prescribedU t Y θ) j) +
       (∑ j ∈ K, u.psiIn t Y (u.prescribedU t Y θ) j)) +
      (∑ j ∈ u.exceptions, u.psiIn t Y (u.prescribedU t Y θ) j) := by
    rw [sum_sdiff hk,ordinary,sum_sdiff (subset_univ _)]
  rw [←sum_sdiff hk,lateTotal,eNext]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]


end Slicing.Paper.Signing

namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Outgoing
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  {o : OrderData N n k} {Yb : Fin n → ℝ} {p : u.FallParts}
  {D A θ δ : ℝ} {b : ℕ}


namespace Chosen
variable (x : Chosen h t ht)

def slack (o : OrderData N n k) (Yb : Fin n → ℝ) :=
  u.rowSlack o ∅ Yb t x.Y x.numerator x.input.U

def rowSurplus (o : OrderData N n k) (Yb : Fin n → ℝ) :=
  ∑ j ∈ x.retained o, x.slack o Yb j

theorem slack_nn (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ i, (∑ j, s.d.v i j^2) ≤ 1)
    (hfixed : ∀ j ∈ u.linearRows o ∅, |u.fixedShift o Yb j/w.g j| ≤ 1/4)
    {j : Fin k} (hj : j ∈ x.retained o) :
    0 ≤ x.slack o Yb j := by
  have hx : u.prescribedU t x.Y P.θ = x.input.U := u.prescribedU_eq t x.input rfl rfl
  have hm : Real.log (u.Zout t j / u.Zin t x.Y (u.prescribedU t x.Y P.θ) j) ≤ x.numerator j :=
    hx ▸ le_max_left _ _
  have hrow := u.kept_row o ∅ Yb t x.Y (x.retained_sub _ hj) (h.pos j) (hunit j)
    he P.theta_pos (x.retained_small hj) (hfixed j) (le_max_right _ _) (fun _ => hm)
  rw [hx] at hrow
  exact sub_nonneg.mpr hrow

theorem signed_surplus (hb : 1 ≤ b) (hc : 0 ≤ s.cp)
    (hf : u.FallBounds p o D A θ δ x.Y)
    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1)
    (h22 : w.Eq22)
    (hfixed : ∀ j ∈ u.linearRows o ∅, |u.fixedShift o Yb j/w.g j| ≤ 1/4) :
    u.RowEstimate o ∅ Yb t x.input (x.budgetBound o Yb b D A - x.rowSurplus o Yb) := by

  let R := x.retained o
  have hk := x.retained_sub o
  have hy : ∀ j ∈ R, |u.fallRatio x.Y j| ≤ 1/4 := fun _ => x.retained_small
  obtain ⟨v,hv,hv',hs⟩ := w.trajectory_choice x.Y (univ \ R)
  have hY : ‖x.Y‖ ≤ s.d.r/8 := by
    refine x.small.trans (div_le_div_of_nonneg_left s.d.r_nn (by norm_num) ?_)
    exact le_trans (by norm_num : (8:ℝ) ≤ 100)
      ((Scales.large_L (s := s)).trans (le_self_pow₀ s.d.L_ge (by norm_num)))
  have hθ : P.θ ≤ 1 := by
    have ha : s.d.a ≤ 1/100 := P.ha'
    linarith only [ha,h.theta]
  have hx : u.prescribedU t x.Y P.θ = x.input.U :=
    u.prescribedU_eq t x.input rfl rfl

  have hrow := u.compare_late_surplus o ∅ Yb t x.Y R x.reinsertionScale x.numerator hk
    (fun j _ => h.pos j) hunit he P.theta_pos hθ hy hfixed (fun j _ => x.reinsertionScale_ge j)
    hv hv' (w.trajectory_feasible x.Y h22.2.2 hY (by linarith only [hv]) hv')
  rw [hx,add_sub_assoc] at hrow
  exact hrow.trans (add_le_add le_rfl (sub_le_sub
    ((x.total_le o Yb x.reinsertionScale hb hc h22 hk hy hv hv' hs).trans
    (x.totalBound_le Yb b hc hf he)) le_rfl))

end Chosen
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §14. A surplus in the comparison, including the full upper gap -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
    {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
    (x : Chosen h t hf)

def base (o : OrderData N n k) (D F : ℝ) :=
  w.stepTerms + s.d.a*s.d.p*t.N + T N*(s.d.E.card+u.X+s.dFail w o D F) + s.d.a*s.q.B +
    s.d.a*s.d.p*x.U.trace

def credits (o : OrderData N n k) (D F : ℝ) (Yb : Fin n → ℝ) (EG : ℝ) :=
  x.base o D F + EG + x.tangentRemainder + x.rowSurplus o Yb

end Slicing.Paper.Signing.Chosen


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
set_option maxHeartbeats 2500000 in
theorem SignedRaw.credits {U : Semis d z K w r} (hu : SignedRaw U c)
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
    (ex : (f t ht).ProbeExit dr U' J C₂ r₀.list) :
    ex.upperCost + (f t ht).credits o z.D (65*A) c.Yb ex.q.gain/200 ≤
      (1+1/T N)*t.gap + f.corrections.Cs o z.D C₀ := by
  let x := f t ht
  obtain ⟨hi,hm,_⟩ := before_counts d z.hd (padded K) (extend o.c) c hsg.stack hsg.before
    hsg.recent (d.padded_A z.hd K) hsg.agree hsg.size le_rfl rfl hsg.ready
  have hx : c.signing.LateConstants o z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀ :=
    ⟨hm,hnum.late,hnum.now,hnum.cp,hnum.D,hnum.Fnn,hnum.Ann,hnum.Bnn,hnum.direct,
      hnum.cf,hnum.ch,hnum.miss,hnum.marks,hnum.rows,hnum.small,hnum.lift⟩

  obtain ⟨hfall,hr⟩ := selected d z.hd (padded K) (extend o.c) c hsg.stack hy hsg.recent
    (d.padded_A z.hd K) hsg.agree hsg.size le_rfl hsg.tails hi
  obtain ⟨hn,hg⟩ := Blocks.count_gain ex.q
  have hd : ExitData x C₂ ex.jump ex.q.gain
      (lowerScores s ex.q.a ex.q.μ (ex.b.output ex.q ex.ξ)) ex.upperCost :=
    ⟨hn,hg,ex.gap,ex.upper,r₀.low ex⟩
  have hg' := (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) hd.1).trans hd.2.1
  have hrow := x.signed_surplus (b:=200) (by decide) hnum.cp hfall he hunit h22 hsg.shift
  have hall := hu.all_rows g x hU hsg hb p hp hout hpl hy hfall hr 200
  have hcmp := x.surplus_comparison (g:=x.margin ex.q.gain ex.upperCost + x.rowSurplus o c.Yb)
    hx hy.2.2.1 hd.2.2.2.1 hrow (by linarith! only [pf.absorb x hy hd,hall])
  have hsel := f.supported rfl hnum.cp t ht hcmp
  have hsur : 0 ≤ x.rowSurplus o c.Yb :=
    sum_nonneg (fun _ hj => x.slack_nn he hunit hsg.shift hj)
  have hfa : 0 ≤ s.dFail w o z.D (65*A) := by
    have ht' := s.q.tp
    have hw := Signing.W_nn P.ha hnum.cp w o
    have hA := hnum.Fnn
    unfold MaxInput.dFail
    split <;> positivity
  have htx : 0 ≤ T N*(s.d.E.card+c.signing.X+s.dFail w o z.D (65*A)) :=
    mul_nonneg s.q.tp.le (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hfa)
  have ha : 0 < s.d.a := P.ha
  have hder : 0 ≤ x.input.derivative x.U := x.optimal.derivative_nn
  unfold Signing.Chosen.margin at hsel
  unfold Signing.Chosen.credits Signing.Chosen.base
  linarith! only [hsel,hsur,htx,hder,hg',x.tangentRemainder_nn,mul_nonneg ha.le s.q.bn,
    mul_nonneg (mul_pos ha s.d.p_pos).le x.optimal.psd.trace_nonneg]

end Slicing.Paper.Correction.Dyadic.Tests
end
end
