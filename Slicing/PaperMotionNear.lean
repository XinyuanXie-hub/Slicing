module

public import Slicing.PaperClipParams
public import Slicing.PaperSavingStart
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

/-! # §5.1, page 10. Feasibility of the comparison and both additions in (24)

The free block is supported on F₀. The rank-one term with scalar
coefficient β is supported on its complement. -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Matrix Slicing.Frame
variable {n k : ℕ} {m : MoveData n k} {w : Move m} (x : Input w)

private theorem room (i : Fin n) :
    x.base i i + x.free i i + m.d.a*m.d.Γ/m.d.p^2 ≤ x.cap := by
  rw [x.base_diag,x.free_diag,← add_assoc]
  exact test_cap x.ha x.ha' m.d.p_pos x.hΓ x.hθ x.hθr m.d.r_nn
    (x.dstar_bound i) (x.hY i) (x.D_bound i) (x.hcap i)

theorem free_feasible : feasible x.slack x.free := by
  refine ⟨x.free_psd,fun i => ?_⟩
  by_cases hi : i ∈ w.F₀
  · rw [slack,ite_eq_left hi]
    have h : 0 ≤ m.d.a*m.d.Γ/m.d.p^2 :=
      div_nonneg (mul_nonneg x.ha.le x.hΓ.le) (sq_nonneg _)
    linarith only [x.room i,h]
  · simp [slack,hi,x.free_diag,x.hD₀ i hi,x.hS₀ i hi]

theorem slack_lower (i : Fin n) (hi : i ∈ w.F₀) :
    m.d.Γ/(2*m.d.p)^2 ≤ x.slack i := by
  have h := test_cap x.ha x.ha' m.d.p_pos x.hΓ x.hθ x.hθr m.d.r_nn
    (x.dstar_bound i) (x.hY i) (x.D_bound i) (le_refl (m.d.Γ/(2*m.d.p)^2))
  have h₁ := mul_nonneg x.hθ (sq_nonneg (x.D i))
  have h₂ := div_nonneg (mul_nonneg x.ha.le x.hΓ.le) (sq_nonneg m.d.p)
  rw [slack,ite_eq_left hi,x.base_diag,cap,height]
  linarith only [h,h₁,h₂]

theorem region_cap {S : Cov n} (hs : S ∈ x.region) (i : Fin n) : S i i ≤ x.cap := by
  obtain ⟨⟨A,β⟩,⟨hA,hβ⟩,rfl⟩ := hs
  change β ∈ Set.Icc 0 x.limit at hβ
  have hh : A i i ≤ x.slack i := hA.2 i
  change (x.base + A + β • vecMulVec x.d x.d) i i ≤ _
  rw [Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  by_cases hi : i ∈ w.F₀
  · rw [slack,ite_eq_left hi] at hh
    rw [d,ite_eq_left hi]
    linarith only [hh]
  · rw [slack,ite_eq_right hi] at hh
    have hl : x.limit ≤ x.c/m.d.T^2 := by
      unfold limit
      split
      · exact le_rfl
      · exact div_nonneg x.hc.le (sq_nonneg _)
    have hd := diagonal_cap x.ha x.ha' m.d.p_pos x.hΓ x.hθ x.hθr m.d.r_nn
      (x.dstar_bound i) (x.hY i) x.ht x.hc.le x.hcr hβ.1 (hβ.2.trans hl)
    rw [x.base_diag,d,ite_eq_right hi,cap,height]
    linarith only [hh,hd]

theorem final_slack (hf : m.finalRange = true) (i : Fin n) :
    x.free i i + (x.c*m.d.a/m.d.T)*(x.q i)^2 ≤ x.slack i := by
  by_cases hi : i ∈ w.F₀
  · have hh := final_cap x.ha x.ha' m.d.p_pos x.hΓ x.hθ x.hθr m.d.r_nn
      (x.dstar_bound i) (x.hY i) (x.D_bound i) ((x.final hf).2 i) x.ht
      (x.final hf).1 x.hc.le x.hcr
    rw [x.free_diag,q,ite_eq_left hi,slack,ite_eq_left hi,x.base_diag,cap,height]
    linarith only [hh]
  · simp [q,slack,hi,x.free_diag,x.hD₀ i hi,x.hS₀ i hi]

theorem final_limit (hf : m.finalRange = true) :
    x.c*m.d.a/m.d.T ≤ x.limit := by
  have ht : 0 < m.d.T := by linarith only [x.ht]
  rw [limit,ite_eq_left hf,div_le_div_iff₀ ht (sq_pos_of_pos ht)]
  have hh := mul_le_mul_of_nonneg_left (x.final hf).1 (mul_pos x.hc ht).le
  linarith only [hh]

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1, page 10. The optimizing covariance and the two remainders -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Matrix Finset Slicing.Frame
variable {n k : ℕ} {m : MoveData n k} {w : Move m} {x : Input w}

structure Optimal (x : Input w) (S : Cov n) : Prop where
  mem : S ∈ x.region
  max : ∀ T ∈ x.region, x.opt T ≤ x.opt S

theorem prescribed (x : Input w) : x.U ∈ x.region :=
  block_mem _ x.free_feasible _ x.limit_nn

theorem attained (x : Input w) : ∃ S, x.Optimal S := by
  have hn (i : Fin n) : 0 ≤ x.slack i :=
    (x.free_psd.diag_nonneg (i := i)).trans (x.free_feasible.2 i)
  obtain ⟨S,hs,hm⟩ := block_attained x.offset_pos x.base_psd hn x.d x.limit_nn m.d.v x.price
  exact ⟨S,hs,hm⟩

theorem opt_eq (x : Input w) (S : Cov n) :
    x.opt S = m.d.Fx (w.Dstar + (x.D + x.Y)) S - x.price * S.trace := by
  simp only [opt,objective,offset,μ,Move.g_eq,LogData.Fx,dotProduct_add]
  congr 1
  apply sum_congr rfl
  intro i _
  ring_nf

theorem derivative_trace (x : Input w) (S : Cov n) :
    x.derivative S =
      ((Covariance.F m.d.v x.offset S - x.price • (1 : Cov n)) * (S - x.U)).trace := by
  simp only [Matrix.sub_mul,Matrix.mul_sub,trace_sub,Matrix.smul_mul,Matrix.one_mul,trace_smul,
    smul_eq_mul,Covariance.trace_F,derivative,remainder]

namespace Optimal
variable {S : Cov n} (h : x.Optimal S)
include h

theorem psd : S.PosSemidef := block_psd x.base_psd h.mem

theorem upper (i : Fin n) : S i i ≤ x.cap := x.region_cap h.mem i

theorem l2_pos (j : Fin k) : 0 < x.l2 S j :=
  add_pos_of_pos_of_nonneg (x.offset_pos j) (quad_nn h.psd _)

theorem segment {T : Cov n} (hT : T ∈ x.region) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    x.opt ((1-t) • S + t • T) ≤ x.opt S :=
  h.max _ (block_segment h.mem hT ht ht')

theorem derivative_nn : 0 ≤ x.derivative S :=
  remainder_nonneg x.offset_pos h.psd (h.segment x.prescribed)

theorem ratio_positive (j : Fin k) : 0 < x.quotient S j :=
  ratio_pos x.offset_pos h.psd (x.base_psd.add x.free_psd) _ j

theorem log_sum :
    (∑ j, Real.log (x.quotient S j)) =
      x.price * (x.U.trace - S.trace) - x.derivative S - ∑ j, f₀ (x.quotient S j) :=
  log_identity x.offset_pos h.psd _ _ _

theorem comparison :
    x.opt S - x.opt x.U = x.derivative S + ∑ j, f₀ (x.quotient S j) :=
  objective_identity x.offset_pos h.psd (x.base_psd.add x.free_psd) _ _

theorem final_displacement (hf : m.finalRange = true) :
    (∑ j, (m.d.v j ⬝ᵥ (x.q + x.d))^2 / x.l2 S j) ≤
      2*x.price*(x.q ⬝ᵥ x.q + x.d ⬝ᵥ x.d) +
      4*(x.derivative S / (x.c*m.d.a/m.d.T)) := by
  have ht : 0 < m.d.T := by linarith only [x.ht]
  have hc := div_pos (mul_pos x.hc x.ha) ht
  apply displacement x.offset_pos h.psd hc
  · apply h.segment
    rw [U, add_assoc]
    exact block_mem _ (feasible_add_outer x.free_psd hc.le (x.final_slack hf)) _ x.limit_nn
  · exact h.segment ⟨(x.free,x.c*m.d.a/m.d.T),⟨x.free_feasible,hc.le,x.final_limit hf⟩,rfl⟩

end Optimal
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1, equation (24). The displacement on the two complementary sets -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Matrix Finset Slicing.Frame
variable {N n k : ℕ} {m : MoveData n k} {w : Move m}

theorem split_vector (x : Input w) : x.q + x.d = w.Dstar + (x.D + x.Y) := by
  funext i
  by_cases hi : i ∈ w.F₀
  · simp only [Pi.add_apply,q,d,ite_eq_left hi]
    ring
  · simp [q,d,hi,x.hD₀ i hi]

theorem split_energy (x : Input w) :
    x.q ⬝ᵥ x.q + x.d ⬝ᵥ x.d ≤
      2*((∑ i, (w.Dstar i)^2) + ∑ i, ((x.D+x.Y) i)^2) := by
  simp only [dotProduct,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hz : x.q i*x.d i = 0 := by
    by_cases hi : i ∈ w.F₀ <;> simp [q,d,hi]
  have hh : x.q i+x.d i = w.Dstar i+(x.D+x.Y) i := congrFun x.split_vector i
  have he := congrArg (fun t : ℝ => t^2) hh
  linarith only [he,hz,sq_nonneg (w.Dstar i - (x.D+x.Y) i)]

namespace Optimal
variable {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n} (h : x.Optimal S)
include h

theorem eq24 (hf : s.data.finalRange = true) :
    (∑ j, (s.d.v j ⬝ᵥ (w.Dstar + (x.D+x.Y)))^2 / x.l2 S j) ≤
      8*(w.E + s.B' (x.D+x.Y) S) + (4/x.c)*(s.d.T/s.d.a)*x.derivative S := by
  rw [← x.split_vector]
  refine (h.final_displacement hf).trans (add_le_add ?_ (le_of_eq ?_))
  · have hq : 0 ≤ x.q ⬝ᵥ x.q + x.d ⬝ᵥ x.d :=
      add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (sum_nonneg fun _ _ => mul_self_nonneg _)
    have hh : x.price ≤ 2*s.d.p := x.price_le
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
      x.split_energy hq (by have := s.d.p_pos; positivity)).trans ?_
    rw [Move.E,MaxInput.B']
    change _ ≤ 8*(s.d.p*(∑ i, w.Dstar i^2) + _)
    linarith only [s.q.bn,mul_nonneg s.d.p_pos.le h.psd.trace_nonneg]
  · change 4*(x.derivative S/(x.c*s.d.a/s.d.T)) = _
    rw [div_div_eq_mul_div]
    ring

theorem rho_bound {C d : ℝ} (hr : s.q.Rows s.rows s.c₁ C d) (hd : 0 ≤ d)
    (he : (s.d.E.card:ℝ) ≤ s.q.B) :
    (∑ j, quad S (s.d.v j) / x.l2 S j) ≤
      (1+C+3*C*d)*(w.E+s.B' (x.D+x.Y) S) :=
  s.rho_sum w (x.D+x.Y) hr hd he h.psd

theorem multipliers :
    ∃ ψ : Fin n → ℝ, (∀ i, 0 ≤ ψ i) ∧
      (∑ i, ψ i*x.slack i) ≤ ∑ j, quad S (s.d.v j)/x.l2 S j ∧
      ∀ v : Fin n → ℝ, (∀ i ∉ w.F₀, v i = 0) →
        (∑ j, (s.d.v j ⬝ᵥ v)^2/x.l2 S j) ≤
          x.price*(∑ i, v i^2) + ∑ i, ψ i*v i^2 := by
  have hp : 0 < s.data.d.Γ/(2*s.data.d.p)^2 :=
    div_pos x.hΓ (sq_pos_of_pos (mul_pos (by norm_num) s.data.d.p_pos))
  exact Covariance.block_dual x.offset_pos x.base_psd
    (fun i hi => hp.trans_le (x.slack_lower i hi))
    (fun i hi => by simp [slack,hi]) h.mem h.max x.price_pos.le

end Optimal
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1, equation (25). Lists chosen at the additional heights

The list is indexed by positions, so equal vectors at distinct positions
contribute separately to the covariance and to the number of selections. -/
noncomputable section
namespace Slicing.Paper
open Matrix Finset Slicing.Frame

structure Jump (n : ℕ) (F : Finset (Fin n)) (p L h : ℝ) where
  count : ℕ
  v : Fin count → Fin n → ℝ
  unit : ∀ j, ∑ i, (v j i)^2 = 1
  support : ∀ j i, i ∉ F → v j i = 0
  diagonal : ∀ i, (∑ j, (v j i)^2) ≤ 2*L^6/p

namespace Jump
variable {n : ℕ} {F : Finset (Fin n)} {p L h : ℝ}

def rate (J : Jump n F p L h) : Cov n :=
  (p*h)⁻¹ • ∑ j, vecMulVec (J.v j) (J.v j)

def empty (F : Finset (Fin n)) (L h : ℝ) (hp : 0 < p) : Jump n F p L h where
  count := 0
  v := Fin.elim0
  unit := fun j => Fin.elim0 j
  support := fun j => Fin.elim0 j
  diagonal := by intro i; simp only [Finset.univ_eq_empty,Finset.sum_empty]; positivity

@[simp] theorem empty_count (F : Finset (Fin n)) (L h : ℝ) (hp : 0 < p) :
    (empty F L h hp).count = 0 := rfl

@[simp] theorem empty_rate (F : Finset (Fin n)) (L h : ℝ) (hp : 0 < p) :
    (empty F L h hp).rate = 0 := by
  have hz : (Finset.univ : Finset (Fin (empty F L h hp).count)) = ∅ := by
    rw [empty_count]
    exact Finset.univ_eq_empty
  rw [rate,hz,Finset.sum_empty,smul_zero]


variable (J : Jump n F p L h)

theorem rate_psd (hp : 0 < p) (hh : 0 < h) : J.rate.PosSemidef := by
  refine PosSemidef.smul (Matrix.posSemidef_sum _ fun j _ => ?_) (by positivity)
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (J.v j)

theorem rate_trace : J.rate.trace = (J.count:ℝ)/(p*h) := by
  rw [rate,trace_smul,smul_eq_mul,trace_sum,inv_mul_eq_div]
  simp only [trace_vecMulVec,dotProduct,← sq,J.unit]
  simp

theorem rate_quad (v : Fin n → ℝ) :
    quad J.rate v = (∑ j, (v ⬝ᵥ J.v j)^2)/(p*h) := by
  rw [← Covariance.trace_rank,rate,Matrix.smul_mul,Matrix.sum_mul,trace_smul,trace_sum,
    smul_eq_mul,inv_mul_eq_div]
  exact congrArg (fun x => x/(p*h)) (sum_congr rfl fun j _ =>
    (Covariance.trace_rank _ _).trans (outer_quad v (J.v j)))

theorem rate_entry (i l : Fin n) :
    J.rate i l = (∑ j, J.v j i * J.v j l)/(p*h) := by
  simp only [rate,Matrix.smul_apply,smul_eq_mul,inv_mul_eq_div,Matrix.sum_apply,vecMulVec_apply]

theorem rate_off (i : Fin n) (hi : i ∉ F) (l : Fin n) : J.rate i l = 0 := by
  rw [rate_entry]
  simp [fun j => J.support j i hi]

theorem rate_diag (hp : 0 < p) (hL : 1 ≤ L) (hh : 1/L^3 ≤ h) (i : Fin n) :
    J.rate i i ≤ 2*L^9/p^2 := by
  have hL' := zero_lt_one.trans_le hL
  have hh' : 0 < h := (by positivity : 0 < 1/L^3).trans_le hh
  rw [rate_entry]
  simp only [← sq]
  refine (div_le_div_of_nonneg_right (J.diagonal i) (by positivity : 0 ≤ p*h)).trans ?_
  calc
    _ ≤ (2*L^6/p)/(p*(1/L^3)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hh hp.le)
    _ = _ := by field_simp

theorem frame {k : ℕ} {u : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {ψ : Fin n → ℝ}
    (hp : 0 < p) (hh : 0 < h) (hψ : ∀ i, 0 ≤ ψ i)
    (hframe : ∀ v : Fin n → ℝ, (∀ i ∉ F, v i = 0) →
      (∑ j, (u j ⬝ᵥ v)^2/b j) ≤ 2*p*(∑ i, v i^2) + ∑ i, ψ i*v i^2) :
    (∑ j, h*quad J.rate (u j)/b j) ≤
      2*(J.count:ℝ) + (2*L^6/p^2)*(∑ i, ψ i) := by
  have hj (j) : h*quad J.rate (u j)/b j =
      (∑ l, (u j ⬝ᵥ J.v l)^2/b j)/p := by
    rw [rate_quad,← Finset.sum_div]
    rw [← div_div_eq_mul_div]
    field_simp
  have hl (l) : (∑ j, (u j ⬝ᵥ J.v l)^2/b j) ≤ 2*p + ∑ i, ψ i*(J.v l i)^2 := by
    simpa only [J.unit,mul_one] using hframe (J.v l) (J.support l)
  have hdiag : (∑ l, ∑ i, ψ i*(J.v l i)^2) ≤ (2*L^6/p)*(∑ i, ψ i) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum,mul_comm _ (ψ i)]
    exact mul_le_mul_of_nonneg_left (J.diagonal i) (hψ i)
  simp_rw [hj]
  rw [← Finset.sum_div,Finset.sum_comm]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun l _ => hl l)) hp.le).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (div_le_div_of_nonneg_right (add_le_add le_rfl hdiag) hp.le).trans_eq ?_
  field_simp

end Jump
end Slicing.Paper
end
end

@[expose] public section

/-! # §5.1, page 11. Testing the free frame against a single jump in (26) -/
noncomputable section
namespace Slicing.Paper.Height.Input.Optimal
open Finset Matrix Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {x : Input w} {S : Cov n} (h : x.Optimal S)
include h

theorem B'_ge : s.q.B ≤ s.B' (x.D+x.Y) S := by
  unfold MaxInput.B'
  exact (le_add_of_nonneg_right (mul_nonneg s.d.p_pos.le
    (sum_nonneg fun _ _ => sq_nonneg _))).trans
    (le_add_of_nonneg_right (mul_nonneg s.d.p_pos.le h.psd.trace_nonneg))

theorem rho_late {C : ℝ} (hr : s.q.Rows s.rows s.c₁ C 1)
    (he : (s.d.E.card:ℝ) ≤ s.q.B) (h22 : w.Eq22)
    (ha : 1/s.d.L ≤ s.d.a) (hC : 1+4*C ≤ s.d.L) :
    ∑ j, quad S (s.d.v j) / x.l2 S j ≤ 3*s.d.L^2*s.B' (x.D+x.Y) S := by
  have hL := zero_lt_one.trans_le s.d.L_ge
  have hb := s.q.bn.trans h.B'_ge
  have he' : w.E ≤ 2*s.d.L*s.B' (x.D+x.Y) S := by
    calc
      w.E ≤ 2*s.q.B/s.d.a := h22.1
      _ ≤ 2*s.q.B/(1/s.d.L) := div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) s.q.bn) (by positivity) ha
      _ = 2*s.d.L*s.q.B := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h.B'_ge (by positivity)
  have hw : 0 ≤ w.E := mul_nonneg s.d.p_pos.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hx : s.B' (x.D+x.Y) S ≤ s.d.L*s.B' (x.D+x.Y) S :=
    le_mul_of_one_le_left hb s.d.L_ge
  refine (h.rho_bound hr zero_le_one he).trans ?_
  calc
    _ ≤ s.d.L*(2*s.d.L*s.B' (x.D+x.Y) S + s.d.L*s.B' (x.D+x.Y) S) :=
      mul_le_mul (by linarith only [hC]) (add_le_add he' hx) (add_nonneg hw hb) hL.le
    _ = _ := by ring

theorem free_frame :
    ∃ ψ : Fin n → ℝ, (∀ i, 0 ≤ ψ i) ∧
      (∑ i, ψ i)*(s.d.Γ/(2*s.d.p)^2) ≤ ∑ j, quad S (s.d.v j)/x.l2 S j ∧
      ∀ v : Fin n → ℝ, (∀ i ∉ w.F₀, v i = 0) →
        (∑ j, (s.d.v j ⬝ᵥ v)^2/x.l2 S j) ≤
          2*s.d.p*(∑ i, v i^2) + ∑ i, ψ i*v i^2 := by
  obtain ⟨ψ,hψ,ht,hf⟩ := h.multipliers
  refine ⟨fun i => if i ∈ w.F₀ then ψ i else 0,fun i => by
    dsimp only; split <;> first | exact hψ i | exact le_rfl,?_,?_⟩
  · rw [sum_mul]
    refine le_trans (sum_le_sum fun i _ => ?_) ht
    by_cases hi : i ∈ w.F₀
    · rw [ite_eq_left hi]
      exact mul_le_mul_of_nonneg_left (x.slack_lower i hi) (hψ i)
    · simp [slack,hi]
  · intro v hv
    refine (hf v hv).trans (add_le_add
      (mul_le_mul_of_nonneg_right x.price_le (sum_nonneg fun _ _ => sq_nonneg _))
      (sum_le_sum fun i _ => ?_))
    by_cases hi : i ∈ w.F₀
    · simp [hi]
    · simp [hi,hv i hi]

omit h in
private theorem tiny {L p Γ B u : ℝ} (hL : 100 ≤ L) (hp : 0 < p)
    (hb : 0 ≤ B) (hΓ : L^200 ≤ Γ)
    (hu : u * (Γ / (2*p)^2) ≤ 3*L^2*B) :
    3*(2*L^6/p^2*u) ≤ B/L^150 := by
  have h₁ : 1 ≤ L := by linarith only [hL]
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ : 0 < Γ := (by positivity : 0 < L^200).trans_le hΓ
  calc
    _ = 24*L^6/Γ * (u*(Γ/(2*p)^2)) := by field_simp; ring
    _ ≤ 24*L^6/Γ * (3*L^2*B) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 72*L^158*B/(Γ*L^150) := by field_simp; ring
    _ ≤ Γ*B/(Γ*L^150) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hb
      calc
        _ ≤ L*L^158 := mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
        _ = L^159 := by ring
        _ ≤ Γ := (pow_le_pow_right₀ h₁ (by norm_num : 159 ≤ 200)).trans hΓ
    _ = _ := by field_simp

theorem jump_frame {y : ℝ} (J : Jump n w.F₀ s.d.p s.d.L y) (hy : 0 < y)
    {C : ℝ} (hr : s.q.Rows s.rows s.c₁ C 1)
    (he : (s.d.E.card:ℝ) ≤ s.q.B) (h22 : w.Eq22)
    (ha : 1/s.d.L ≤ s.d.a) (hC : 1+4*C ≤ s.d.L)
    (hL : 100 ≤ s.d.L) (hΓ : s.d.L^200 ≤ s.d.Γ) :
    (y*(x.height-y)+y/x.height)*(∑ j, quad J.rate (s.d.v j)/x.l2 S j) ≤
      6*J.count + s.B' (x.D+x.Y) S/s.d.L^150 := by
  obtain ⟨ψ,hψ,ht,hf⟩ := h.free_frame
  have ht' := tiny hL s.d.p_pos (s.q.bn.trans h.B'_ge) hΓ
    (ht.trans (h.rho_late hr he h22 ha hC))
  have hj := J.frame s.d.p_pos hy hψ hf
  have hy' : y*(x.height-y)+y/x.height ≤ 3*y := by
    have hm := x.height_bounds
    have hh := div_le_self hy.le (show 1 ≤ x.height by linarith only [hm.1])
    nlinarith only [hh,hm.2,hy]
  refine (mul_le_mul_of_nonneg_right hy' (sum_nonneg fun j _ =>
    div_nonneg (quad_nn (J.rate_psd s.d.p_pos hy) _) (h.l2_pos j).le)).trans ?_
  conv_lhs at hj => arg 2; ext; rw [mul_div_assoc]
  rw [← mul_sum] at hj
  linarith only [ht',hj]

end Slicing.Paper.Height.Input.Optimal
end
end

@[expose] public section

/-! # §5.1, page 10. The stopped logarithm for the full list of rows

The lower height l is arbitrary. Starting at l + a and stopping at l or
l + m lets the same result be used between successive jump heights. -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory Matrix Finset Slicing.Frame Clip
open Slicing.Body (law)
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {a m : ℝ} {n r k : ℕ}

theorem stopped_Fx (d : LogData n k) (V : Rows n r) (D : Fin n → ℝ) (l : ℝ)
    (ha : 0 < a) (ham : a < m) :
    let F := fun z => d.Fx (D+b.displacement V a m z)
      ((l+b.endpoint a m z.1)^2 • cov V)
    Integrable F (P.prod (law r)) ∧
      d.Fx D ((l+a)^2 • cov V) ≤ ∫ z, F z ∂P.prod (law r) := by
  intro F
  let c (j : Fin k) := d.ell j + d.v j ⬝ᵥ D
  let f (j : Fin k) := b.rowLog V (d.v j) (c j) l a m d.ε
  have hi (j : Fin k) (_ : j ∈ univ) : Integrable (f j) (P.prod (law r)) :=
    b.row_integrable _ _ _ _ ha ham d.eps_pos
  have hq (z : ℝ) (v) : quad (z • cov V) v = z*quad (cov V) v := by
    simp only [quad,smul_mulVec,dotProduct_smul,smul_eq_mul]
  have he : F = fun z => ∑ j, f j z := by
    funext z
    simp only [F,LogData.Fx,f,c,rowLog,hq,dotProduct_add,add_assoc]
  rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp only [LogData.Fx,hq]
  exact sum_le_sum fun j _ => b.row_mean V (d.v j) (c j) l ha ham d.eps_pos

theorem at_one (d : LogData n k) (D : Fin n → ℝ) {S : Cov n} (hs : S.PosSemidef)
    (hm : 1 < m) :
    ∃ V : Rows n n, cov V = S ∧
      P.real {ω | b.endpoint 1 m ω = m} = 1/m ∧
      (∫ ω, (b.duration 1 m ω:ℝ) ∂P) = m-1 ∧
      (∀ j : ℕ, P.real {ω | j * (Real.toNNReal m)^2 < b.duration 1 m ω} ≤ (1/2:ℝ)^j) ∧
      d.Fx D S ≤ ∫ z, d.Fx (D+b.displacement V 1 m z)
        ((b.endpoint 1 m z.1)^2 • S) ∂P.prod (law n) := by
  obtain ⟨V,hV⟩ := factor hs
  have hc : cov V = S := by
    rw [← hV]
    ext i j
    simp [Frame.gram,cov,Matrix.mul_apply]
  refine ⟨V,hc,b.upper_prob zero_lt_one hm,by rw [b.duration_mean zero_lt_one hm,one_mul],
    b.duration_tail 1 (zero_lt_one.trans hm),?_⟩
  simpa only [zero_add,one_pow,one_smul,hc] using
    (b.stopped_Fx d V D 0 zero_lt_one hm).2

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §5.1. A history up to a prescribed height

The extra factor has one block per height already visited. X includes the
initial displacement, Z contains only the extra horizontal increments.
U represents the covariance of the original horizontal process. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Finset Matrix Slicing.Frame Clip
variable {α : Type} {n k r t : ℕ}

theorem factor_psd (V : Rows n r) : (cov V).PosSemidef := by
  have he : cov V = Matrix.of V * (Matrix.of V)ᵀ := by
    ext i j
    simp [cov,Matrix.mul_apply]
  rw [he]
  simpa only [conjTranspose_eq_transpose_of_trivial,transpose_transpose] using
    posSemidef_conjTranspose_mul_self ((Matrix.of V)ᵀ)

structure History (α : Type) (n r : ℕ) where
  y : α → ℝ
  X : α → Fin n → ℝ
  Z : α → Fin n → ℝ
  V : α → Rows n r
  N : α → ℝ
  G : α → ℝ

namespace History
variable (a : History α n r) (d : LogData n k) (U : Rows n t)

def score (ω : α) : ℝ := d.Fx (a.X ω) ((a.y ω)^2 • (cov U + cov (a.V ω)))
def moment (m : ℝ) (ω : α) : ℝ :=
  weighted d.v (fun _ => 1) m (a.y ω) (a.X ω) (cov U + cov (a.V ω))
def extra (b : Fin k → ℝ) (m : ℝ) (ω : α) : ℝ :=
  weighted d.v b m (a.y ω) (a.Z ω) (cov (a.V ω))

variable [MeasurableSpace α] (μ : Measure α)

structure Valid (a : History α n r) (μ : Measure α) (d : LogData n k) (U : Rows n t)
    (D : Fin n → ℝ) (b : Fin k → ℝ) (m h e : ℝ) : Prop where
  my : Measurable a.y
  mX : Measurable a.X
  mZ : Measurable a.Z
  mV : Measurable a.V
  boundary : ∀ᵐ ω ∂μ, a.y ω = h ∨ a.y ω = m
  height : (∫ ω, a.y ω ∂μ) = 1
  iN : Integrable a.N μ
  iG : Integrable a.G μ
  iF : Integrable (a.score d U) μ
  iM : Integrable (a.moment d U m) μ
  iZ : Integrable (a.extra d b m) μ
  compare : d.Fx D (cov U) + (∫ ω, a.G ω ∂μ) ≤ ∫ ω, a.score d U ω ∂μ
  energy : (∫ ω, a.extra d b m ω ∂μ) ≤ 6*(∫ ω, a.N ω ∂μ) + e

def start (D : Fin n → ℝ) : History α n 0 where
  y := fun _ => 1
  X := fun _ => D
  Z := fun _ => 0
  V := fun _ => 0
  N := fun _ => 0
  G := fun _ => 0

theorem start_valid [IsProbabilityMeasure μ] (D : Fin n → ℝ) (b : Fin k → ℝ) (m : ℝ) :
    (start D).Valid μ d U D b m 1 0 := by
  have h0 : cov (0 : Rows n 0) = 0 := by ext; simp [cov]
  refine ⟨measurable_const,measurable_const,measurable_const,measurable_const,
    ae_of_all _ (fun _ => Or.inl rfl),?_,integrable_const _,integrable_const _,
    ?_,?_,?_,?_,?_⟩
  · simp [start]
  · exact integrable_const (μ := μ)
      (d.Fx D ((1:ℝ)^2 • (cov U + cov (0 : Rows n 0))))
  · exact integrable_const (μ := μ)
      (weighted d.v (fun _ => 1) m 1 D (cov U + cov (0 : Rows n 0)))
  · exact integrable_const (μ := μ)
      (weighted d.v b m 1 0 (cov (0 : Rows n 0)))
  · simp [start,score,h0]
  · simp [start,extra,h0,weighted_split,quad]

end History
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # Section 5.1, page 11. Iterated bounds for expectations

Integrability on each conditional space and an integrable upper bound
on the conditional expectation give joint integrability when the
integrand has a fixed lower bound. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {F : Ω × Ω' → ℝ} {G : Ω → ℝ}

theorem tower_le [SFinite μ] [SFinite ν] (hF : Measurable F) (h0 : ∀ᵐ z ∂μ.prod ν, 0 ≤ F z)
    (hG : Integrable G μ)
    (h : ∀ᵐ ω ∂μ, Integrable (fun t => F (ω,t)) ν ∧ (∫ t, F (ω,t) ∂ν) ≤ G ω) :
    Integrable F (μ.prod ν) ∧ (∫ z, F z ∂μ.prod ν) ≤ ∫ ω, G ω ∂μ := by
  have hm : AEStronglyMeasurable F (μ.prod ν) := hF.aestronglyMeasurable
  have hi : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff hm).mpr ⟨h.mono fun _ hω => hω.1, ?_⟩
    refine hG.mono' hm.norm.integral_prod_right' ?_
    filter_upwards [h, Measure.ae_ae_of_ae_prod h0] with ω hω hω₀
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hω.2
    exact hω₀.mono fun t ht => (Real.norm_eq_abs _).trans (abs_of_nonneg ht)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  exact integral_mono_ae hi.integral_prod_left hG (h.mono fun _ hω => hω.2)

theorem tower_eq [SFinite μ] [SFinite ν] (hF : Measurable F) (h0 : ∀ᵐ z ∂μ.prod ν, 0 ≤ F z)
    (hG : Integrable G μ)
    (h : ∀ᵐ ω ∂μ, Integrable (fun t => F (ω,t)) ν ∧ (∫ t, F (ω,t) ∂ν) = G ω) :
    Integrable F (μ.prod ν) ∧ (∫ z, F z ∂μ.prod ν) = ∫ ω, G ω ∂μ := by
  have hi := (tower_le hF h0 hG (h.mono fun _ hω => ⟨hω.1,hω.2.le⟩)).1
  exact ⟨hi,(integral_prod _ hi).trans (integral_congr_ae (h.mono fun _ hω => hω.2))⟩

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ}

theorem tower_lower_le (hF : Measurable F) (hC : ∀ᵐ z ∂μ.prod ν, C ≤ F z)
    (hG : Integrable G μ)
    (h : ∀ᵐ ω ∂μ, Integrable (fun t => F (ω,t)) ν ∧ (∫ t, F (ω,t) ∂ν) ≤ G ω) :
    Integrable F (μ.prod ν) ∧ (∫ z, F z ∂μ.prod ν) ≤ ∫ ω, G ω ∂μ := by
  have hs : Integrable (fun z => F z - C) (μ.prod ν) := by
    refine (tower_le (hF.sub measurable_const) (hC.mono fun _ hz => sub_nonneg.mpr hz)
      (hG.sub (integrable_const (∫ _ : Ω', C ∂ν))) ?_).1
    filter_upwards [h] with ω hω
    refine ⟨hω.1.sub (integrable_const C), ?_⟩
    simp only [Pi.sub_apply]
    rw [integral_sub hω.1 (integrable_const C)]
    exact sub_le_sub hω.2 le_rfl
  have hi : Integrable F (μ.prod ν) := by
    exact (hs.add (integrable_const C)).congr (ae_of_all _ fun z => sub_add_cancel (F z) C)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  exact integral_mono_ae hi.integral_prod_left hG (h.mono fun _ hω => hω.2)

theorem tower_lower_eq (hF : Measurable F) (hC : ∀ᵐ z ∂μ.prod ν, C ≤ F z)
    (hG : Integrable G μ)
    (h : ∀ᵐ ω ∂μ, Integrable (fun t => F (ω,t)) ν ∧ (∫ t, F (ω,t) ∂ν) = G ω) :
    Integrable F (μ.prod ν) ∧ (∫ z, F z ∂μ.prod ν) = ∫ ω, G ω ∂μ := by
  have hi := (tower_lower_le hF hC hG (h.mono fun _ hω => ⟨hω.1,hω.2.le⟩)).1
  exact ⟨hi,(integral_prod _ hi).trans (integral_congr_ae (h.mono fun _ hω => hω.2))⟩

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. The rowwise logarithmic gain at a fixed height -/
noncomputable section
namespace Slicing.Paper.LogData
open Matrix Finset Slicing.Frame
variable {n k : ℕ} (d : LogData n k) (D : Fin n → ℝ) (y : ℝ)

def gain (Q C : Cov n) (j : Fin k) : ℝ :=
  Real.log ((d.ell j + d.v j ⬝ᵥ D)^2 + y^2*quad (Q+C) (d.v j) + d.ε^2) -
  Real.log ((d.ell j + d.v j ⬝ᵥ D)^2 + y^2*quad Q (d.v j) + d.ε^2)

theorem gain_sum (Q C : Cov n) :
    d.Fx D (y^2 • (Q+C)) = d.Fx D (y^2 • Q) + ∑ j, d.gain D y Q C j := by
  simp only [Fx,gain,quad,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,sum_sub_distrib,
    add_sub_cancel]

@[simp] theorem gain_zero (Q : Cov n) (j : Fin k) : d.gain D y Q 0 j = 0 := by
  simp [gain]

variable {Q C : Cov n}

theorem gain_log (hQ : Q.PosSemidef) (hC : C.PosSemidef) (j : Fin k) :
    d.gain D y Q C j = Real.log (1 + y^2*quad C (d.v j) /
      ((d.ell j + d.v j ⬝ᵥ D)^2 + y^2*quad Q (d.v j) + d.ε^2)) := by
  have he := d.eps_pos
  have hq := quad_nn hQ (d.v j)
  have hqc := quad_nn (hQ.add hC) (d.v j)
  have ha : quad (Q+C) (d.v j) = quad Q (d.v j) + quad C (d.v j) := by
    rw [quad,add_mulVec,dotProduct_add]
    rfl
  rw [gain,← Real.log_div (by positivity) (by positivity),ha]
  congr 1
  rw [one_add_div (by positivity)]
  congr 1
  ring

theorem gain_nn (hQ : Q.PosSemidef) (hC : C.PosSemidef) (j : Fin k) :
    0 ≤ d.gain D y Q C j := by
  have hq := quad_nn hQ (d.v j)
  have hc := quad_nn hC (d.v j)
  rw [d.gain_log D y hQ hC]
  exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))

theorem gain_le (hQ : Q.PosSemidef) (hC : C.PosSemidef) (j : Fin k) :
    d.gain D y Q C j ≤ y^2*quad C (d.v j)/d.ε^2 := by
  have hq := quad_nn hQ (d.v j)
  have hc := quad_nn hC (d.v j)
  rw [d.gain_log D y hQ hC]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [add_sub_cancel_left]
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos d.eps_pos)
    (le_add_of_nonneg_left (by positivity))

end Slicing.Paper.LogData
end
end

@[expose] public section

/-! # §5.1. Measurability for random rows and covariance updates -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset Matrix MeasureTheory Slicing.Frame Clip
variable {Ω : Type*} [MeasurableSpace Ω] {n k r s : ℕ}
  {y : Ω → ℝ} {Z : Ω → Fin n → ℝ} {V : Ω → Rows n r} {W : Ω → Rows n s}
  {Q C : Ω → Cov n}

@[fun_prop]
theorem meas_cov (hV : Measurable V) : Measurable (fun ω => cov (V ω)) := by
  refine Matrix.measurable_iff.mpr fun i j => ?_
  simp only [cov,of_apply]
  exact Finset.measurable_fun_sum _ fun a _ => hV.eval.eval.mul hV.eval.eval

@[fun_prop]
theorem meas_combine (hV : Measurable V) (hW : Measurable W) :
    Measurable (fun ω => combine (V ω) (W ω)) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  induction j using Fin.addCases
  · simp only [combine,Fin.append_left]
    exact hV.eval.eval
  · simp only [combine,Fin.append_right]
    exact hW.eval.eval

@[fun_prop]
theorem meas_quad (v : Fin n → ℝ) (hQ : Measurable Q) :
    Measurable (fun ω => quad (Q ω) v) := by
  unfold quad Matrix.mulVec dotProduct
  refine Finset.measurable_fun_sum _ fun i _ => measurable_const.mul ?_
  exact Finset.measurable_fun_sum _ fun j _ => hQ.eval_matrix.mul measurable_const

@[fun_prop]
theorem meas_weighted (u : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (m : ℝ)
    (hy : Measurable y) (hZ : Measurable Z) (hQ : Measurable Q) :
    Measurable (fun ω => weighted u d m (y ω) (Z ω) (Q ω)) := by
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  have hz : Measurable (fun ω => u j ⬝ᵥ Z ω) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul hZ.eval
  have hf : Measurable (fun ω => y ω*(m-y ω)+y ω/m) :=
    (hy.mul (measurable_const.sub hy)).add (hy.div measurable_const)
  exact ((hz.pow_const 2).add (hf.mul (meas_quad (u j) hQ))).div measurable_const

theorem meas_Fx (d : LogData n k) (hZ : Measurable Z) (hy : Measurable y)
    (hQ : Measurable Q) :
    Measurable (fun ω => d.Fx (Z ω) ((y ω)^2 • Q ω)) := by
  have hM : Measurable (fun ω => (y ω)^2 • Q ω) :=
    Matrix.measurable_iff.mpr fun i j => (hy.pow_const 2).mul hQ.eval_matrix
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  have hz : Measurable (fun ω => d.v j ⬝ᵥ Z ω) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul hZ.eval
  exact ((((measurable_const.add hz).pow_const 2).add
    (meas_quad (d.v j) hM)).add measurable_const).log

theorem meas_gain (d : LogData n k) (hZ : Measurable Z) (hy : Measurable y)
    (hQ : Measurable Q) (hC : Measurable C) (j : Fin k) :
    Measurable (fun ω => d.gain (Z ω) (y ω) (Q ω) (C ω) j) := by
  have hM : Measurable (fun ω => Q ω + C ω) :=
    Matrix.measurable_iff.mpr fun i j => hQ.eval_matrix.add hC.eval_matrix
  have hz : Measurable (fun ω => d.v j ⬝ᵥ Z ω) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul hZ.eval
  have hA : Measurable (fun ω => (d.ell j + d.v j ⬝ᵥ Z ω)^2) :=
    (measurable_const.add hz).pow_const _
  exact ((hA.add ((hy.pow_const 2).mul (meas_quad (d.v j) hM))).add measurable_const).log.sub
    ((hA.add ((hy.pow_const 2).mul (meas_quad (d.v j) hQ))).add measurable_const).log

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # Section 5.1, page 11. Expectations across an adaptive transition

The next covariance factor is measurable with respect to the past.
Conditioning first on that past preserves both the height and the
weighted second moment, including on the already stopped event. -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory Matrix Clip
open Slicing.Body (law)
variable {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α} [IsProbabilityMeasure μ]
    (b : Driver P) {n k r : ℕ} {l h m : ℝ}
    {y : α → ℝ} {V : α → Rows n r} {Z : α → Fin n → ℝ}

private theorem rows_psd (V : Rows n r) : (cov V).PosSemidef := by
  have he : cov V = (Matrix.of V) * (Matrix.of V)ᵀ := by
    ext i j
    simp only [cov, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  rw [he]
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    posSemidef_conjTranspose_mul_self ((Matrix.of V)ᵀ)

omit [IsProbabilityMeasure μ] in
theorem across_mean_boundary (hlh : l < h) (hhm : h < m)
    (hy : Measurable y) (hy' : ∀ᵐ a ∂μ, y a = h ∨ y a = m) :
    ∀ᵐ z ∂μ.prod (P.prod (law r)),
      b.nextY l h m (y z.1) z.2.1 = l ∨ b.nextY l h m (y z.1) z.2.1 = m := by
  have hm : Measurable (fun z : α × Ω × (Fin r → ℝ) => b.nextY l h m (y z.1) z.2.1) :=
    b.meas_nextY l h m (hy.comp measurable_fst) measurable_snd.fst
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact (measurableSet_eq_fun hm measurable_const).union
      (measurableSet_eq_fun hm measurable_const)
  · filter_upwards [hy'] with a ha
    exact Measure.quasiMeasurePreserving_fst.ae (b.nextY_boundary hlh hhm ha)

theorem across_height (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m)
    (hy : Measurable y) (hy' : ∀ᵐ a ∂μ, y a = h ∨ y a = m) :
    Integrable (fun z => b.nextY l h m (y z.1) z.2.1) (μ.prod (P.prod (law r))) ∧
      (∫ z, b.nextY l h m (y z.1) z.2.1 ∂μ.prod (P.prod (law r))) = ∫ a, y a ∂μ := by
  have h₁ := hl.trans hlh.le
  have h₂ := h₁.trans hhm.le
  have hi : Integrable y μ := by
    refine Integrable.of_bound hy.aestronglyMeasurable m ?_
    filter_upwards [hy'] with a ha
    rw [Real.norm_eq_abs]
    rcases ha with ha | ha
    · rw [ha,abs_of_nonneg h₁]; exact hhm.le
    · rw [ha,abs_of_nonneg h₂]
  refine tower_eq (b.meas_nextY l h m (hy.comp measurable_fst) measurable_snd.fst)
    ?_ hi ?_
  · filter_upwards [b.across_mean_boundary (r := r) hlh hhm hy hy'] with z hz
    exact hz.elim (fun e => hl.trans_eq e.symm) (fun e => h₂.trans_eq e.symm)
  · filter_upwards [hy'] with a ha
    rcases ha with ha | ha
    · simp only [ha,nextY,ite_true]
      refine ⟨(b.height_integrable hlh hhm).comp_fst (law r),?_⟩
      rw [integral_fun_fst (fun ω => l + b.endpoint (h-l) (m-l) ω),probReal_univ,
        one_smul,b.height_mean hlh hhm]
    · simp only [ha,nextY,ite_eq_right hhm.ne',integrable_const,integral_const,probReal_univ,
        one_smul,and_self]

theorem across_weighted (u : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (hd : ∀ j, 0 < d j)
    (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m)
    (hy : Measurable y) (hV : Measurable V) (hZ : Measurable Z)
    (hy' : ∀ᵐ a ∂μ, y a = h ∨ y a = m)
    (hi : Integrable (fun a => weighted u d m (y a) (Z a) (cov (V a))) μ) :
    Integrable (fun z => weighted u d m (b.nextY l h m (y z.1) z.2.1)
      (b.nextX (V z.1) l h m (y z.1) (Z z.1) z.2) (cov (V z.1)))
      (μ.prod (P.prod (law r))) ∧
    (∫ z, weighted u d m (b.nextY l h m (y z.1) z.2.1)
      (b.nextX (V z.1) l h m (y z.1) (Z z.1) z.2) (cov (V z.1))
        ∂μ.prod (P.prod (law r))) =
      ∫ a, weighted u d m (y a) (Z a) (cov (V a)) ∂μ := by
  refine tower_eq (meas_weighted u d m
    (b.meas_nextY l h m (hy.comp measurable_fst) measurable_snd.fst)
    (b.meas_nextX l h m (hV.comp measurable_fst) (hy.comp measurable_fst)
      (hZ.comp measurable_fst) measurable_snd)
    (meas_cov (hV.comp measurable_fst))) ?_ hi ?_
  · filter_upwards [b.across_mean_boundary (r := r) hlh hhm hy hy'] with z hz
    have hlm := (hlh.trans hhm).le
    refine weighted_nn _ _ _ _ _ _ hd ?_ ?_ (rows_psd (V z.1))
    · exact hz.elim (fun e => hl.trans_eq e.symm) (fun e => (hl.trans hlm).trans_eq e.symm)
    · exact hz.elim (fun e => e.le.trans hlm) (fun e => e.le)
  · filter_upwards [hy'] with a ha
    rcases ha with ha | ha
    · simp only [ha,nextY,nextX,ite_true]
      exact b.weighted_mean (V a) u d (Z a) hlh hhm
    · simp only [ha,nextY,nextX,ite_eq_right hhm.ne',integrable_const,integral_const,probReal_univ,
        one_smul,and_self]

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §5.1, page 11. Expected logarithm across a jump height -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory Slicing.Frame Clip
open Slicing.Body (law)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {n r k : ℕ} {V : α → Rows n r} {y : α → ℝ} {Z : α → Fin n → ℝ} {l h m : ℝ}

/-- Only samples at height h move. For those samples apply the stopped
logarithm inequality in the interval (l,m), conditionally on the input. -/
theorem across_log (d : LogData n k) (hlh : l < h) (hhm : h < m)
    (hi : Integrable (fun a => d.Fx (Z a) ((y a)^2 • cov (V a))) μ)
    (hf : Integrable (fun z => d.Fx (b.nextX (V z.1) l h m (y z.1) (Z z.1) z.2)
      ((b.nextY l h m (y z.1) z.2.1)^2 • cov (V z.1))) (μ.prod (P.prod (law r)))) :
    (∫ a, d.Fx (Z a) ((y a)^2 • cov (V a)) ∂μ) ≤
      ∫ z, d.Fx (b.nextX (V z.1) l h m (y z.1) (Z z.1) z.2)
        ((b.nextY l h m (y z.1) z.2.1)^2 • cov (V z.1)) ∂μ.prod (P.prod (law r)) := by
  rw [integral_prod _ hf]
  refine integral_mono_ae hi hf.integral_prod_left (ae_of_all _ fun a => ?_)
  by_cases he : y a = h
  · simpa only [nextX, nextY, he, ite_true, show l + (h-l) = h by ring] using
      (b.stopped_Fx d (V a) (Z a) l (sub_pos.mpr hlh) (sub_lt_sub_right hhm l)).2
  · simp [nextX, nextY, he]

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §5.1. Integrability of the logarithmic functional from weighted second moments -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset Matrix MeasureTheory Slicing.Frame
variable {n k : ℕ}

private theorem height_sq_le {m y : ℝ} (hm : m ≤ 2) (hy : 0 ≤ y) (hym : y ≤ m) :
    y^2 ≤ 4*(y*(m-y)+y/m) := by
  rcases (hy.trans hym).eq_or_lt with hz|hp
  · have h := le_antisymm (hym.trans_eq hz.symm) hy
    simp [h]
  have h₁ : y^2 ≤ 2*y := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hym.trans hm) hy
  have h₂ : 2*y ≤ 4*(y/m) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hm hy]
  linarith only [h₁,h₂,mul_nonneg hy (sub_nonneg.mpr hym)]

theorem Fx_upper (d : LogData n k) (Z : Fin n → ℝ) {m y : ℝ} {Q : Cov n}
    (hm : m ≤ 2) (hy : 0 ≤ y) (hym : y ≤ m) (hQ : Q.PosSemidef) :
    d.Fx Z (y^2 • Q) ≤ (∑ j, (2*(d.ell j)^2 + d.ε^2)) +
      4*weighted d.v (fun _ => 1) m y Z Q := by
  have hquad (v) : quad (y^2 • Q) v = y^2*quad Q v := by
    simp only [quad,smul_mulVec,dotProduct_smul,smul_eq_mul]
  simp only [LogData.Fx,hquad,weighted,potential,div_one,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hq := quad_nn hQ (d.v j)
  refine (Real.log_le_self (by positivity)).trans ?_
  linarith only [sq_nonneg (d.ell j - d.v j ⬝ᵥ Z),sq_nonneg (d.v j ⬝ᵥ Z),
    mul_le_mul_of_nonneg_right (height_sq_le hm hy hym) hq]

theorem Fx_lower (d : LogData n k) (Z : Fin n → ℝ) (y : ℝ) {Q : Cov n}
    (hQ : Q.PosSemidef) :
    (k:ℝ)*Real.log (d.ε^2) ≤ d.Fx Z (y^2 • Q) := by
  calc
    _ = ∑ _j : Fin k, Real.log (d.ε^2) := by simp
    _ ≤ _ := sum_le_sum fun j _ => Real.log_le_log (sq_pos_of_pos d.eps_pos)
      (le_add_of_nonneg_left (add_nonneg (sq_nonneg _)
        (quad_nn (hQ.smul (sq_nonneg y)) (d.v j))))

theorem integrable_Fx {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : LogData n k) {m : ℝ} {y : Ω → ℝ} {Z : Ω → Fin n → ℝ} {Q : Ω → Cov n}
    (hm : m ≤ 2) (hy : ∀ᵐ ω ∂μ, 0 ≤ y ω) (hym : ∀ᵐ ω ∂μ, y ω ≤ m)
    (hQ : ∀ᵐ ω ∂μ, (Q ω).PosSemidef)
    (hf : Measurable (fun ω => d.Fx (Z ω) ((y ω)^2 • Q ω)))
    (hw : Integrable (fun ω => weighted d.v (fun _ => 1) m (y ω) (Z ω) (Q ω)) μ) :
    Integrable (fun ω => d.Fx (Z ω) ((y ω)^2 • Q ω)) μ := by
  refine integrable_of_le_of_le hf.aestronglyMeasurable ?_ ?_
    (integrable_const ((k:ℝ)*Real.log (d.ε^2)))
    ((integrable_const (∑ j, (2*(d.ell j)^2 + d.ε^2))).add (hw.const_mul 4))
  · filter_upwards [hQ] with ω hq
    exact Fx_lower d (Z ω) (y ω) hq
  · filter_upwards [hy,hym,hQ] with ω h₁ h₂ hq
    exact Fx_upper d (Z ω) hm h₁ h₂ hq

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # Section 5.1, page 11. Carrying the history to the next height

Use the same Gaussian sample for the full displacement and its extra
part. Padding the extra factor by zeros removes precisely the original
columns. The two weighted moments are preserved in expectation and
the expected logarithmic functional can only increase. -/
noncomputable section
namespace Slicing.Paper.Motion.History
open MeasureTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
variable {α Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {n k r t : ℕ}

def across (a : History α n r) (U : Rows n t) (b : Driver P) (l h m : ℝ) :
    History (α × (Ω × (Fin (t+r) → ℝ))) n r where
  y := fun z => b.nextY l h m (a.y z.1) z.2.1
  X := fun z => b.nextX (combine U (a.V z.1)) l h m (a.y z.1) (a.X z.1) z.2
  Z := fun z => b.nextX (combine (0 : Rows n t) (a.V z.1)) l h m (a.y z.1) (a.Z z.1) z.2
  V := fun z => a.V z.1
  N := fun z => a.N z.1
  G := fun z => a.G z.1

variable [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {a : History α n r} {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ}
  {c : Fin k → ℝ} {m h l e : ℝ}

set_option maxHeartbeats 600000 in
theorem Valid.across (ha : a.Valid μ d U D c m h e) (b : Driver P)
    (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) (hm : m ≤ 2) (hd : ∀ j, 0 < c j) :
    (a.across U b l h m).Valid (μ.prod (P.prod (law (t+r)))) d U D c m l e := by
  let q := a.across U b l h m
  let ν := μ.prod (P.prod (law (t+r)))
  have hU : Measurable (fun ω => combine U (a.V ω)) := meas_combine measurable_const ha.mV
  have hZ : Measurable (fun ω => combine (0 : Rows n t) (a.V ω)) :=
    meas_combine measurable_const ha.mV
  have my : Measurable q.y := b.meas_nextY l h m (ha.my.comp measurable_fst) measurable_snd.fst
  have mX : Measurable q.X := b.meas_nextX l h m (hU.comp measurable_fst)
    (ha.my.comp measurable_fst) (ha.mX.comp measurable_fst) measurable_snd
  have mZ : Measurable q.Z := b.meas_nextX l h m (hZ.comp measurable_fst)
    (ha.my.comp measurable_fst) (ha.mZ.comp measurable_fst) measurable_snd
  have mV : Measurable q.V := ha.mV.comp measurable_fst
  have hy : ∀ᵐ z ∂ν, q.y z = l ∨ q.y z = m :=
    b.across_mean_boundary (r := t+r) hlh hhm ha.my ha.boundary
  have h₁ : (∫ z, q.y z ∂ν) = 1 :=
    (b.across_height (r := t+r) hl hlh hhm ha.my ha.boundary).2.trans ha.height
  have iM : Integrable (q.moment d U m) ν := by
    have hw := b.across_weighted d.v (fun _ => 1) (fun _ => zero_lt_one)
      hl hlh hhm ha.my hU ha.mX ha.boundary
      (by simp only [cov_combine]; exact ha.iM)
    simp only [cov_combine] at hw
    exact hw.1
  have hE := b.across_weighted d.v c hd hl hlh hhm ha.my hZ ha.mZ ha.boundary
    (by simp only [cov_zero_left]; exact ha.iZ)
  simp only [cov_zero_left] at hE
  have hQ : Measurable (fun z => cov U + cov (q.V z)) := by
    simpa only [cov_combine] using meas_cov (meas_combine (measurable_const (a := U)) mV)
  have iF : Integrable (q.score d U) ν := by
    have hlm := (hlh.trans hhm).le
    refine integrable_Fx d (μ := ν) (y := q.y) (Z := q.X)
      (Q := fun z => cov U + cov (q.V z)) hm ?_ ?_ ?_ (meas_Fx d mX my hQ) iM
    · filter_upwards [hy] with z hz
      exact hz.elim (fun h => hl.trans_eq h.symm) (fun h => (hl.trans hlm).trans_eq h.symm)
    · filter_upwards [hy] with z hz
      exact hz.elim (fun h => h.le.trans hlm) (fun h => h.le)
    · exact ae_of_all _ fun z => (factor_psd U).add (factor_psd (q.V z))
  refine ⟨my,mX,mZ,mV,hy,h₁,ha.iN.comp_fst _,ha.iG.comp_fst _,iF,iM,hE.1,?_,?_⟩
  · have hF := b.across_log d (μ := μ) (V := fun ω => combine U (a.V ω))
      (Z := a.X) (y := a.y) hlh hhm
      (by simp only [cov_combine]; exact ha.iF)
      (by simp only [cov_combine]; exact iF)
    simp only [cov_combine] at hF
    change d.Fx D (cov U) + (∫ z, a.G z.1 ∂μ.prod (P.prod (law (t+r)))) ≤
      ∫ z, q.score d U z ∂ν
    rw [integral_fun_fst a.G,probReal_univ,one_smul]
    exact ha.compare.trans hF
  · change (∫ z, q.extra d c m z ∂ν) ≤
      6*(∫ z, a.N z.1 ∂μ.prod (P.prod (law (t+r)))) + e
    rw [integral_fun_fst a.N,probReal_univ,one_smul]
    exact hE.2.trans_le ha.energy

end Slicing.Paper.Motion.History
end
end

@[expose] public section

/-! # §5.1, page 11. Finite choices at a deterministic height

Measurability of the choices allows arbitrary functions of each selected
list, in particular a covariance factor fixed once for each list. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Clip

structure Menu (α : Type) [MeasurableSpace α] (n : ℕ) (F : Finset (Fin n)) (p L h : ℝ) where
  J : α → Jump n F p L h
  finite : (Set.range J).Finite
  meas : ∀ j, MeasurableSet {a | J a = j}
  hp : 0 < p
  hh : 0 < h

namespace Menu
variable {α : Type} [MeasurableSpace α] {n : ℕ} {F : Finset (Fin n)} {p L h : ℝ}
  (M : Menu α n F p L h)

theorem meas_apply {β : Type*} [MeasurableSpace β] (f : Jump n F p L h → β) :
    Measurable (fun a => f (M.J a)) := by
  intro s _
  have he : (fun a => f (M.J a)) ⁻¹' s =
      ⋃ j ∈ Set.range M.J ∩ f ⁻¹' s, {a | M.J a = j} := by
    ext a
    constructor
    · exact fun ha => Set.mem_iUnion₂.mpr ⟨M.J a,⟨Set.mem_range_self a,ha⟩,rfl⟩
    · intro ha
      obtain ⟨j,hj,haj⟩ := Set.mem_iUnion₂.mp ha
      change M.J a = j at haj
      subst j
      exact hj.2
  rw [he]
  exact (M.finite.inter_of_left _).measurableSet_biUnion fun j _ => M.meas j

theorem integrable_apply (μ : Measure α) [IsFiniteMeasure μ] (f : Jump n F p L h → ℝ) :
    Integrable (fun a => f (M.J a)) μ := by
  obtain ⟨C,hC⟩ := (M.finite.image (fun j => ‖f j‖)).bddAbove
  exact Integrable.of_bound (M.meas_apply f).aestronglyMeasurable C
    (ae_of_all μ fun a => hC ⟨M.J a, Set.mem_range_self a, rfl⟩)

def factor (a : α) : Rows n n :=
  (Frame.factor ((M.J a).rate_psd M.hp M.hh)).choose

theorem cov_factor (a : α) : cov (M.factor a) = (M.J a).rate := by
  exact (Frame.factor ((M.J a).rate_psd M.hp M.hh)).choose_spec

theorem factor_meas : Measurable M.factor :=
  M.meas_apply (fun j => (Frame.factor (j.rate_psd M.hp M.hh)).choose)

end Menu
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 11. A measurable list chosen from the history

The list is empty whenever the height is missed. The total logarithm
increases by exactly its recorded gain. The same update adds the
remaining second moment of the newly selected columns. -/
noncomputable section
namespace Slicing.Paper.Motion.History
open MeasureTheory Matrix Finset Slicing.Frame Clip
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {n k r t : ℕ} {F : Finset (Fin n)} {p L h m : ℝ}
  (a : History α n r) (d : LogData n k) (U : Rows n t)
  (M : Menu α n F p L h)

def Missed : Prop := ∀ ω, a.y ω ≠ h → M.J ω = Jump.empty F L h M.hp

def gainAt (ω : α) :=
  ∑ j, d.gain (a.X ω) h (cov U + cov (a.V ω)) (M.J ω).rate j

def flux (b : Fin k → ℝ) (m : ℝ) (ω : α) :=
  (h*(m-h)+h/m) * ∑ j, quad (M.J ω).rate (d.v j) / b j

def insert : History α n (r+n) where
  y := a.y
  X := a.X
  Z := a.Z
  V := fun ω => combine (a.V ω) (M.factor ω)
  G := fun ω => a.G ω + a.gainAt d U M ω
  N := fun ω => a.N ω + (M.J ω).count

theorem gain_nn (ω : α) : 0 ≤ a.gainAt d U M ω :=
  sum_nonneg fun j _ => d.gain_nn _ _
    ((factor_psd U).add (factor_psd (a.V ω))) ((M.J ω).rate_psd M.hp M.hh) j

theorem gain_integrable (hX : Measurable a.X) (hV : Measurable a.V) :
    Integrable (a.gainAt d U M) μ := by
  have hi := M.integrable_apply μ
    (fun J => ∑ j, h^2 * quad J.rate (d.v j) / d.ε^2)
  apply hi.mono_nonneg _ (ae_of_all _ (a.gain_nn d U M))
  · exact ae_of_all _ fun ω => sum_le_sum fun j _ => d.gain_le _ _
      ((factor_psd U).add (factor_psd (a.V ω))) ((M.J ω).rate_psd M.hp M.hh) j
  · have hm : Measurable (fun ω => cov U + cov (a.V ω)) :=
      Matrix.measurable_iff.mpr fun i j => measurable_const.add (meas_cov hV).eval_matrix
    exact (Finset.measurable_fun_sum _ fun j _ =>
      meas_gain d hX measurable_const hm (M.meas_apply Jump.rate) j).aestronglyMeasurable

theorem flux_integrable (b : Fin k → ℝ) (m : ℝ) :
    Integrable (flux d M b m) μ :=
  M.integrable_apply μ (fun J => (h*(m-h)+h/m) * ∑ j, quad J.rate (d.v j)/b j)

theorem score_insert (hm : a.Missed M) :
    (a.insert d U M).score d U = fun ω => a.score d U ω + a.gainAt d U M ω := by
  funext ω
  simp only [insert,score,gainAt,cov_combine,M.cov_factor,← add_assoc]
  by_cases hy : a.y ω = h
  · rw [hy,d.gain_sum]
  · simp [hm ω hy]

theorem moment_insert (hm : a.Missed M) :
    (a.insert d U M).moment d U m =
      fun ω => a.moment d U m ω + flux d M (fun _ => 1) m ω := by
  funext ω
  simp only [insert,moment,flux,cov_combine,M.cov_factor,← add_assoc]
  by_cases hy : a.y ω = h
  · rw [hy,weighted_jump _ _ _ _ _ (cov U+cov (a.V ω))]
  · simp [hm ω hy,quad]

theorem extra_insert (b : Fin k → ℝ) (hm : a.Missed M) :
    (a.insert d U M).extra d b m = fun ω => a.extra d b m ω + flux d M b m ω := by
  funext ω
  simp only [insert,extra,flux,cov_combine,M.cov_factor]
  by_cases hy : a.y ω = h
  · rw [hy,weighted_jump]
  · simp [hm ω hy,quad]

variable {a d U} {D : Fin n → ℝ} {b : Fin k → ℝ} {e δ : ℝ}

theorem Valid.insert (ha : a.Valid μ d U D b m h e) (hm : a.Missed M)
    (hf : ∀ ω, flux d M b m ω ≤ 6*(M.J ω).count + δ) :
    (a.insert d U M).Valid μ d U D b m h (e+δ) := by
  have hG := a.gain_integrable (μ := μ) d U M ha.mX ha.mV
  have hN := M.integrable_apply μ (fun J => (J.count : ℝ))
  have hZ := flux_integrable (μ := μ) d M b m
  refine ⟨ha.my,ha.mX,ha.mZ,meas_combine ha.mV M.factor_meas,ha.boundary,ha.height,
    ha.iN.add hN,ha.iG.add hG,?_,?_,?_,?_,?_⟩
  · rw [score_insert _ _ _ _ hm]
    exact ha.iF.add hG
  · rw [moment_insert _ _ _ _ hm]
    exact ha.iM.add (flux_integrable _ _ _ _)
  · rw [extra_insert _ _ _ _ _ hm]
    exact ha.iZ.add hZ
  · rw [score_insert _ _ _ _ hm,integral_add ha.iF hG]
    change _ + (∫ ω, a.G ω + a.gainAt d U M ω ∂μ) ≤ _
    rw [integral_add ha.iG hG,← add_assoc]
    exact add_le_add ha.compare le_rfl
  · have hδ := integral_mono hZ ((hN.const_mul 6).add (integrable_const δ)) hf
    simp only [Pi.add_apply] at hδ
    rw [integral_add (hN.const_mul _) (integrable_const δ),integral_const_mul,
      integral_const,probReal_univ,one_smul] at hδ
    rw [extra_insert _ _ _ _ _ hm,integral_add ha.iZ hZ]
    change _ ≤ 6*(∫ ω, a.N ω + ((M.J ω).count:ℝ) ∂μ) + _
    rw [integral_add ha.iN hN]
    linarith only [ha.energy,hδ]

end Slicing.Paper.Motion.History
end
end

@[expose] public section

/-! # Section 5.1, equation (25). Diagonal bounds for the jump covariances

There are at most L additional heights. After rescaling to the upper
height, the sum of their diagonal entries fits in the remaining aΓ/p²
of the diagonal bound. -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Matrix Finset Slicing.Frame

variable {n k r : ℕ} {m : MoveData n k} {w : Move m} {h : Fin r → ℝ}

theorem rate_sum_diag (J : ∀ j, Jump n w.F₀ m.d.p m.d.L (h j))
    (hh : ∀ j, 1/m.d.L^3 ≤ h j) (hr : (r:ℝ) ≤ m.d.L) (i : Fin n) :
    (∑ j, (J j).rate) i i ≤ 2*m.d.L^10/m.d.p^2 := by
  have hL := zero_lt_one.trans_le m.d.L_ge
  rw [Matrix.sum_apply]
  calc
    _ ≤ ∑ _j : Fin r, 2*m.d.L^9/m.d.p^2 :=
      sum_le_sum fun j _ => (J j).rate_diag m.d.p_pos m.d.L_ge (hh j) i
    _ = (r:ℝ) * (2*m.d.L^9/m.d.p^2) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ m.d.L * (2*m.d.L^9/m.d.p^2) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by ring

theorem rate_sum_psd (J : ∀ j, Jump n w.F₀ m.d.p m.d.L (h j))
    (hh : ∀ j, 1/m.d.L^3 ≤ h j) :
    (∑ j, (J j).rate).PosSemidef := by
  have hL := zero_lt_one.trans_le m.d.L_ge
  exact Matrix.posSemidef_sum _ fun j _ => (J j).rate_psd m.d.p_pos
    ((by positivity : 0 < 1/m.d.L^3).trans_le (hh j))

private theorem reserve {L a Γ : ℝ} (hΓ : L^200 ≤ Γ) (ha : 1/L ≤ a)
    (hL : 100 ≤ L) : 8*L^10 ≤ a*Γ := by
  have h₁ : 1 ≤ L := by linarith only [hL]
  have hp : 0 < L := zero_lt_one.trans_le h₁
  calc
    _ ≤ L*L^10 := mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
    _ = L^11 := by ring
    _ ≤ L^199 := pow_le_pow_right₀ h₁ (by norm_num)
    _ = 1/L*L^200 := by field_simp
    _ ≤ _ := mul_le_mul ha hΓ (by positivity) ((by positivity : 0 ≤ 1/L).trans ha)

theorem scaled_jump_diag (x : Input w) (J : ∀ j, Jump n w.F₀ m.d.p m.d.L (h j))
    (hh : ∀ j, 1/m.d.L^3 ≤ h j) (hr : (r:ℝ) ≤ m.d.L)
    (hΓ : m.d.L^200 ≤ m.d.Γ) (ha : 1/m.d.L ≤ m.d.a) (hL : 100 ≤ m.d.L)
    (i : Fin n) :
    x.height^2 * (∑ j, (J j).rate) i i ≤ m.d.a*m.d.Γ/m.d.p^2 := by
  have hb : x.height^2 ≤ 4 := by
    have hp : 0 ≤ x.height := le_trans (by norm_num) x.height_bounds.1
    exact (pow_le_pow_left₀ hp x.height_bounds.2.le 2).trans_eq (by norm_num)
  calc
    _ ≤ x.height^2 * (2*m.d.L^10/m.d.p^2) :=
      mul_le_mul_of_nonneg_left (rate_sum_diag J hh hr i) (sq_nonneg _)
    _ ≤ 4 * (2*m.d.L^10/m.d.p^2) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = 8*m.d.L^10/m.d.p^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (reserve hΓ ha hL) (sq_nonneg _)

namespace Optimal
variable {x : Input w} {S : Cov n} (hopt : x.Optimal S)
include hopt

theorem jump_caps (J : ∀ j, Jump n w.F₀ m.d.p m.d.L (h j))
    (hh : ∀ j, 1/m.d.L^3 ≤ h j) (hr : (r:ℝ) ≤ m.d.L)
    (hΓ : m.d.L^200 ≤ m.d.Γ) (ha : 1/m.d.L ≤ m.d.a) (hL : 100 ≤ m.d.L) :
    (x.height^2 • (S + ∑ j, (J j).rate)).PosSemidef ∧
      ∀ i, (x.height^2 • (S + ∑ j, (J j).rate)) i i ≤ m.d.Γ/m.d.p^2 := by
  refine ⟨(hopt.psd.add (rate_sum_psd J hh)).smul (sq_nonneg _),fun i => ?_⟩
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hopt.upper i) (sq_nonneg _))
    (x.scaled_jump_diag J hh hr hΓ ha hL i)).trans_eq ?_
  have hp := m.d.p_pos
  have ht : 0 < x.height := lt_of_lt_of_le (by norm_num) x.height_bounds.1
  unfold cap
  field_simp
  ring

theorem jump_allowed (J : ∀ j, Jump n w.F₀ m.d.p m.d.L (h j))
    (hh : ∀ j, 1/m.d.L^3 ≤ h j) (hr : (r:ℝ) ≤ m.d.L)
    (hΓ : m.d.L^200 ≤ m.d.Γ) (ha : 1/m.d.L ≤ m.d.a) (hL : 100 ≤ m.d.L)
    {D : Fin n → ℝ} (hD : ‖D‖ ≤ m.d.r) :
    m.d.allowed D (x.height^2 • (S + ∑ j, (J j).rate)) :=
  ⟨hD,hopt.jump_caps J hh hr hΓ ha hL⟩

end Optimal
end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # §5.1, page 11. Clipping the additional horizontal motion

After at most ⌈300 L⌉ blocks of duration m², the square root of the exit
time is at most L². A coordinate can then reach the clipping radius only
if its Gaussian projection has absolute value at least L¹² / p. -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open Finset MeasureTheory ProbabilityTheory Clip
open Slicing.Body (law)
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {n r : ℕ} (V : Rows n r) {h m p L r₀ : ℝ}

private theorem block_bound (k : ℕ) (hk : 300*L ≤ (k:ℝ)) :
    (1/2:ℝ)^k ≤ Real.exp (-150*L) := by
  have he : (1/2:ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg,Real.exp_log (by norm_num),one_div]
  rw [he,← Real.exp_nat_mul,Real.exp_le_exp]
  linarith only [hk,mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) k)]

private theorem time_bound (hm : 0 < m) (hm' : m ≤ 2) (hL : 100 ≤ L)
    {t : ℝ≥0} (ht : t ≤ (⌈300*L⌉₊:ℝ≥0)*m.toNNReal^2) :
    Real.sqrt t ≤ L^2 := by
  have hLp : 0 < L := by linarith only [hL]
  have h := NNReal.coe_le_coe.mpr ht
  rw [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, Real.coe_toNNReal _ hm.le] at h
  refine Real.sqrt_le_iff.mpr ⟨sq_nonneg _,h.trans ?_⟩
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 300*L by positivity)
  have ht' : (1204:ℝ) ≤ L^3 :=
    (by norm_num : (1204:ℝ) ≤ 100^3).trans (pow_le_pow_left₀ (by norm_num) hL 3)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hm' 2) (by positivity)).trans ?_
  linarith only [hc,hL,mul_le_mul_of_nonneg_right ht' hLp.le]

private theorem large_radius (hp : 0 < p) (hL : 100 ≤ L) (hr : L^200 ≤ 9*p*r₀) :
    L^2*(L^12/p) ≤ r₀/L^20 := by
  have hLp : 0 < L := by linarith only [hL]
  have h1 : 1 ≤ L := by linarith only [hL]
  have h : 9*L^34 ≤ L^200 := calc
    _ ≤ L*L^34 := mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
    _ = L^35 := by ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  field_simp
  linarith only [h,hr]

private theorem jump_one_tail (v : Fin r → ℝ) (hp : 0 < p) (hL : 100 ≤ L)
    (hv : (∑ i, v i^2) ≤ 2*L^9/p^2) :
    (law r).real {g | L^12/p ≤ gaussian v g} ≤ Real.exp (-150*L) := by
  have h1 : 1 ≤ L := by linarith only [hL]
  have hLp := zero_lt_one.trans_le h1
  have h₂ : 151*L^9 ≤ L^12 := calc
    _ ≤ L^3*L^9 := mul_le_mul_of_nonneg_right
      ((by norm_num : (151:ℝ) ≤ 100^3).trans (pow_le_pow_left₀ (by norm_num) hL 3))
      (by positivity)
    _ = _ := by ring
  have h₃ : L ≤ L^9 := by
    simpa only [pow_one] using (pow_le_pow_right₀ h1 (by decide : 1 ≤ 9))
  refine (gaussian_tail v _ hp.le).trans (Real.exp_le_exp.mpr ?_)
  rw [neg_mul,mul_div_cancel₀ _ hp.ne']
  linarith only [h₂,h₃, (le_div_iff₀ (sq_pos_of_pos hp)).mp hv]

private theorem jump_abs_tail (v : Fin r → ℝ) (hp : 0 < p) (hL : 100 ≤ L)
    (hv : (∑ i, v i^2) ≤ 2*L^9/p^2) :
    (law r).real {g | L^12/p ≤ |gaussian v g|} ≤ 2*Real.exp (-150*L) := by
  have hneg : (∑ i, (-v) i^2) ≤ 2*L^9/p^2 := by simpa using hv
  have hs : {g | L^12/p ≤ |gaussian v g|} ⊆
      {g | L^12/p ≤ gaussian v g} ∪ {g | L^12/p ≤ gaussian (-v) g} := by
    intro g hg
    have he : gaussian (-v) g = -gaussian v g := by
      simp [gaussian,neg_mul,sum_neg_distrib]
    simp only [Set.mem_ofPred_eq,Set.mem_union,he]
    exact le_abs.mp hg
  rw [two_mul]
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add (jump_one_tail _ hp hL hv) (jump_one_tail _ hp hL hneg)))

theorem jump_clip_coord (hh : 0 < h) (hhm : h < m) (hm : m ≤ 2)
    (hp : 0 < p) (hL : 100 ≤ L) (hV : ∀ i, cov V i i ≤ 2*L^9/p^2)
    (_hr₀ : 0 < r₀) (hr : L^200 ≤ 9*p*r₀) (i : Fin n) :
    (P.prod (law r)).real {z | r₀/L^20 ≤ |b.displacement V h m z i|} ≤
      3*Real.exp (-150*L) := by
  let k := ⌈300*L⌉₊
  let A := {ω | (k:ℝ≥0)*m.toNNReal^2 < b.duration h m ω}
  let B := {g | L^12/p ≤ |gaussian (V i) g|}
  have hA : P.real A ≤ Real.exp (-150*L) :=
    (b.duration_tail h (hh.trans hhm) k).trans (block_bound k (Nat.le_ceil _))
  have hB : (law r).real B ≤ 2*Real.exp (-150*L) :=
    jump_abs_tail _ hp hL (by simpa [cov,sq] using hV i)
  have hs : {z | r₀/L^20 ≤ |b.displacement V h m z i|} ⊆
      (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ B) := by
    rintro ⟨ω,g⟩ hz
    by_cases ha : ω ∈ A
    · exact Or.inl ⟨ha,Set.mem_univ _⟩
    refine Or.inr ⟨Set.mem_univ _,?_⟩
    have ht := time_bound (hh.trans hhm) hm hL (t := b.duration h m ω) (le_of_not_gt ha)
    change r₀/L^20 ≤ |Real.sqrt (b.duration h m ω)*gaussian (V i) g| at hz
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hz
    apply le_of_mul_le_mul_left _ (show 0 < L^2 from sq_pos_of_pos (by linarith only [hL]))
    exact (large_radius hp hL hr).trans
      (hz.trans (mul_le_mul_of_nonneg_right ht (abs_nonneg _)))
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,probReal_univ,mul_one,one_mul]
  linarith only [hA,hB]

theorem jump_clip_union (hh : 0 < h) (hhm : h < m) (hm : m ≤ 2)
    (hp : 0 < p) (hL : 100 ≤ L) (hV : ∀ i, cov V i i ≤ 2*L^9/p^2)
    (hr₀ : 0 < r₀) (hr : L^200 ≤ 9*p*r₀) :
    (P.prod (law r)).real {z | ∃ i, r₀/L^20 ≤ |b.displacement V h m z i|} ≤
      n*(3*Real.exp (-150*L)) := by
  let E (i : Fin n) := {z | r₀/L^20 ≤ |b.displacement V h m z i|}
  have hs : {z | ∃ i, r₀/L^20 ≤ |b.displacement V h m z i|} ⊆ ⋃ i ∈ univ, E i := by
    rintro z ⟨i,hi⟩
    exact Set.mem_iUnion₂.mpr ⟨i,mem_univ _,hi⟩
  calc
    _ ≤ ∑ i, (P.prod (law r)).real (E i) :=
      (measureReal_mono hs (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ E)
    _ ≤ ∑ _i : Fin n, 3*Real.exp (-150*L) :=
      sum_le_sum fun i _ => b.jump_clip_coord V hh hhm hm hp hL hV hr₀ hr i
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

theorem jump_clip_rare (hh : 0 < h) (hhm : h < m) (hm : m ≤ 2)
    (hp : 0 < p) (hL : 100 ≤ L) (hV : ∀ i, cov V i i ≤ 2*L^9/p^2)
    (hr₀ : 0 < r₀) (hr : L^200 ≤ 9*p*r₀) {N : ℕ} (hn : n ≤ N)
    (hlog : L = Real.log (N:ℝ)) :
    (P.prod (law r)).real {z | ∃ i, r₀/L^20 ≤ |b.displacement V h m z i|} ≤
      ((N:ℝ)⁻¹)^100 := by
  have hN : 0 < (N:ℝ) := by
    by_contra! hz
    have hnz := le_antisymm hz (Nat.cast_nonneg _)
    rw [hlog,hnz,Real.log_zero] at hL
    norm_num at hL
  have heN : (N:ℝ) = Real.exp L := by rw [hlog,Real.exp_log hN]
  have h₃ : 3 ≤ Real.exp L := by linarith only [hL,Real.add_one_le_exp L]
  refine (b.jump_clip_union V hh hhm hm hp hL hV hr₀ hr).trans ?_
  have hne : (n:ℝ) ≤ Real.exp L := heN ▸ (show (n:ℝ) ≤ N by exact_mod_cast hn)
  refine (mul_le_mul hne (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [heN, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  norm_num
  linarith only [hL]

theorem jump_clip_error (hh : 0 < h) (hhm : h < m) (hm : m ≤ 2)
    (hp : 0 < p) (hL : 100 ≤ L) (hV : ∀ i, cov V i i ≤ 2*L^9/p^2)
    (hr₀ : 0 < r₀) (hr : L^200 ≤ 9*p*r₀) {N : ℕ} (hn : n ≤ N)
    (hlog : L = Real.log (N:ℝ)) :
    (P.prod (law r)).real
      {z | b.clipped V h m (r₀/L^20) z ≠ b.displacement V h m z} ≤ ((N:ℝ)⁻¹)^100 := by
  refine le_trans (measureReal_mono ?_) (b.jump_clip_rare V hh hhm hm hp hL hV hr₀ hr hn hlog)
  intro z hz
  by_contra he
  apply hz
  funext i
  have hi : |b.displacement V h m z i| < r₀/L^20 :=
    lt_of_not_ge fun hge => he ⟨i,hge⟩
  rw [clipped,min_eq_right (abs_le.mp hi.le).2,max_eq_right (abs_le.mp hi.le).1]

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §5.1. Repeated application of the stopped logarithm and jump bounds

The induction is over the actual finite experiment. Its indices keep the
probability space, history, current lower height and number of jump stages.
In particular the choices can depend on all previously drawn samples. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Finset Slicing.Frame Clip
open Slicing.Body (law)
variable {n k t : ℕ}

inductive Trip (d : LogData n k) (U : Rows n t) (D : Fin n → ℝ)
    (F : Finset (Fin n)) (m : ℝ) :
    {α : Type} → [_mα : MeasurableSpace α] → (μ : Measure α) →
      [_pμ : IsProbabilityMeasure μ] → {r : ℕ} → History α n r → ℝ → ℕ → Prop where
  | start : Trip d U D F m (Measure.dirac ()) (History.start D) 1 0
  | across {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
      {μ : Measure α} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
      {r j : ℕ} {a : History α n r} {h l : ℝ}
      (old : Trip d U D F m μ a h j)
      (b : Driver P) (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) :
      Trip d U D F m (μ.prod (P.prod (law (t+r)))) (a.across U b l h m) l j
  | insert {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
      {r j : ℕ} {a : History α n r} {h : ℝ}
      (old : Trip d U D F m μ a h j)
      (M : Menu α n F d.p d.L h) (miss : a.Missed M) (hh : 1/d.L^3 ≤ h)
      (half : h ≤ 1/2) :
      Trip d U D F m μ (a.insert d U M) h (j+1)

namespace Trip
variable {d : LogData n k} {U : Rows n t} {D : Fin n → ℝ} {F : Finset (Fin n)}
  {m : ℝ} {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {r j : ℕ} {a : History α n r} {h : ℝ}

theorem valid (ha : Trip d U D F m μ a h j) {b : Fin k → ℝ}
    (hm : m ≤ 2) (hb : ∀ j, 0 < b j) {δ : ℝ}
    (hf : ∀ y : ℝ, 0 < y → 1/d.L^3 ≤ y → y ≤ 1/2 → ∀ J : Jump n F d.p d.L y,
      (y*(m-y)+y/m)*(∑ i, quad J.rate (d.v i)/b i) ≤ 6*J.count+δ) :
    a.Valid μ d U D b m h (j*δ) := by
  induction ha with
  | start =>
    rw [Nat.cast_zero,zero_mul]
    exact History.start_valid _ _ _ _ _ _
  | across _ B hl hlh hhm ih => exact ih.across B hl hlh hhm hm hb
  | insert _ M miss hh half ih =>
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact History.Valid.insert M ih miss (fun ω => hf _ M.hh hh half (M.J ω))

end Trip
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # Section 5.1. Cosine at the two exit heights

By the Lipschitz bound for cosine, each boundary contributes at most
its distance from the initial height divided by four. Weighting by the
two exit probabilities yields a bound by the mean duration. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory

theorem cos_ge_half {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 2) :
    1/2 ≤ Real.cos (y/4) := by
  have h := (abs_le.mp (Real.abs_cos_sub_cos_le (y/4) 0)).1
  rw [sub_zero,abs_of_nonneg (by positivity),Real.cos_zero] at h
  linarith only [h,hy']

namespace Driver
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {l h m : ℝ}

theorem cos_gap (hlh : l < h) (hhm : h < m) (hg : 1/2 ≤ m-l) :
    Real.cos (h/4) - (∫ ω, Real.cos ((l + b.endpoint (h-l) (m-l) ω)/4) ∂P) ≤
      (h-l)*(m-h) := by
  have dl := (abs_le.mp (Real.abs_cos_sub_cos_le (h/4) (l/4))).2
  have dm := (abs_le.mp (Real.abs_cos_sub_cos_le (h/4) (m/4))).2
  rw [abs_of_nonneg (by linarith only [hlh])] at dl
  rw [abs_of_nonpos (by linarith only [hhm])] at dm
  have hd := sub_pos.mpr (hlh.trans hhm)
  have hl := sub_nonneg.mpr hlh.le
  have hm := sub_nonneg.mpr hhm.le
  rw [(b.height_law hlh hhm (fun y => Real.cos (y/4))).2]
  apply le_of_mul_le_mul_right _ hd
  rw [sub_mul,add_mul,mul_right_comm ((h-l)/(m-l)),div_mul_cancel₀ _ hd.ne']
  linarith only [mul_le_mul_of_nonneg_left dl hm, mul_le_mul_of_nonneg_left dm hl,
    mul_le_mul_of_nonneg_left hg (mul_nonneg hl hm)]

end Driver
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 11. Exponential moments along a horizontal segment

The two exponential moments at opposite parameters have identical
variance factors. Their average gives the hyperbolic cosine formula. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory Finset Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {n r : ℕ} (V : Rows n r) (v : Fin n → ℝ) (c z : ℝ) (T : ℝ≥0)

theorem horizontal_exp :
    Integrable (fun g => Real.exp (c*(z+v ⬝ᵥ horizontal V T g))) (law r) ∧
    (∫ g, Real.exp (c*(z+v ⬝ᵥ horizontal V T g)) ∂law r) =
      Real.exp (c*z) * Real.exp ((c^2*quad (cov V) v/2)*(T:ℝ)) := by
  let w (j : Fin r) := ∑ i, v i * V i j
  have hm : mgf (gaussian w) (law r) (c*Real.sqrt T) =
      Real.exp ((c^2*quad (cov V) v/2)*(T:ℝ)) := by
    unfold w
    rw [gaussian_mgf,vector_variance,mul_pow,Real.sq_sqrt T.coe_nonneg]
    congr 1
    ring
  have hi : Integrable (fun g => Real.exp ((c*Real.sqrt T)*gaussian w g)) (law r) :=
    mgf_pos_iff.mp (hm.symm ▸ Real.exp_pos _)
  simp only [horizontal_dot,mul_add,← mul_assoc c (Real.sqrt T),Real.exp_add]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  exact congrArg (Real.exp (c*z) * ·) hm

theorem horizontal_cosh :
    Integrable (fun g => Real.cosh (c*(z+v ⬝ᵥ horizontal V T g))) (law r) ∧
    (∫ g, Real.cosh (c*(z+v ⬝ᵥ horizontal V T g)) ∂law r) =
      Real.cosh (c*z) * Real.exp ((c^2*quad (cov V) v/2)*(T:ℝ)) := by
  obtain ⟨hi,hp⟩ := horizontal_exp V v c z T
  obtain ⟨hi',hn⟩ := horizontal_exp V v (-c) z T
  simp only [Real.cosh_eq,← neg_mul]
  refine ⟨(hi.add hi').div_const _,?_⟩
  rw [integral_div,integral_add hi hi',hp,hn,neg_sq]
  ring

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 11. Exponential test at the successive heights

At a rate increase the test is set to zero as soon as the new rate
exceeds q. Centering by 1 permits a bound proportional to the
row's actual second moment, even when that moment is very small. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Finset Slicing.Frame Clip
variable {n r t : ℕ}

def tilt (q y z R : ℝ) : ℝ :=
  if R ≤ q then Real.cos (y/4) * (Real.cosh (z/(4*Real.sqrt q)) - 1) else 0

theorem tilt_nn {q y z R : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 2) :
    0 ≤ tilt q y z R := by
  unfold tilt
  split
  · exact mul_nonneg (by linarith only [cos_ge_half hy hy']) (sub_nonneg.mpr (Real.one_le_cosh _))
  · exact le_rfl

theorem tilt_decrease {q y z R R' : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 2) (h : R ≤ R') :
    tilt q y z R' ≤ tilt q y z R := by
  by_cases hh : R' ≤ q
  · simp [tilt,hh,h.trans hh]
  · rw [tilt,ite_eq_right hh]
    exact tilt_nn hy hy'

theorem tilt_meas {α : Type} [MeasurableSpace α] {y z R : α → ℝ}
    (q : ℝ) (hy : Measurable y) (hz : Measurable z) (hR : Measurable R) :
    Measurable (fun ω => tilt q (y ω) (z ω) (R ω)) := by
  refine Measurable.ite (measurableSet_le hR measurable_const) ?_ measurable_const
  fun_prop

variable {α : Type} [MeasurableSpace α]

structure Tilted (μ : Measure α) (y X R : α → ℝ) (q : ℝ) : Prop where
  mx : Measurable X
  mr : Measurable R
  ir : Integrable R μ
  ix : Integrable (fun ω => (X ω)^2) μ
  it : Integrable (fun ω => tilt q (y ω) (X ω) (R ω)) μ
  bound : (∫ ω, tilt q (y ω) (X ω) (R ω) ∂μ) ≤ (∫ ω, (X ω)^2 ∂μ)/q

namespace Tilted
variable {μ : Measure α} {y X R : α → ℝ} {q : ℝ}

theorem increase (a : Tilted μ y X R q) (my : Measurable y)
    (hy : ∀ᵐ ω ∂μ, 0 ≤ y ω ∧ y ω ≤ 2)
    {S : α → ℝ} (hs : Measurable S) (hi : Integrable S μ)
    (hr : ∀ ω, R ω ≤ S ω) : Tilted μ y X S q := by
  have hh : ∀ᵐ ω ∂μ, tilt q (y ω) (X ω) (S ω) ≤ tilt q (y ω) (X ω) (R ω) :=
    hy.mono fun ω hω => tilt_decrease hω.1 hω.2 (hr ω)
  have ht := a.it.mono_nonneg (tilt_meas q my a.mx hs).aestronglyMeasurable
    (hy.mono fun _ h => tilt_nn h.1 h.2) hh
  exact ⟨a.mx,hs,hi,a.ix,ht,(integral_mono_ae ht a.it hh).trans a.bound⟩

theorem cosh (a : Tilted μ y X R q) (hy : ∀ᵐ ω ∂μ, 0 ≤ y ω ∧ y ω ≤ 2) :
    let f := {ω | R ω ≤ q}.indicator (fun ω => Real.cosh (X ω/(4*Real.sqrt q))-1)
    Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ 2*(∫ ω, (X ω)^2 ∂μ)/q := by
  intro f
  have hm : Measurable f := by
    have mx := a.mx
    exact Measurable.indicator (by fun_prop) (measurableSet_le a.mr measurable_const)
  have hn (ω) : 0 ≤ f ω :=
    Set.indicator_nonneg (fun _ _ => sub_nonneg.mpr (Real.one_le_cosh _)) _
  have hh : ∀ᵐ ω ∂μ, f ω ≤ 2*tilt q (y ω) (X ω) (R ω) := by
    filter_upwards [hy] with ω hω
    by_cases h : R ω ≤ q
    · simp only [f,Set.indicator_of_mem (show ω ∈ {ω | R ω ≤ q} from h),tilt,
        ite_eq_left h,← mul_assoc]
      exact le_mul_of_one_le_left (sub_nonneg.mpr (Real.one_le_cosh _))
        (by linarith only [cos_ge_half hω.1 hω.2])
    · simp [f,tilt,h]
  have ht := (a.it.const_mul 2).mono_nonneg hm.aestronglyMeasurable (ae_of_all _ hn) hh
  refine ⟨ht,(integral_mono_ae ht (a.it.const_mul 2) hh).trans ?_⟩
  rw [integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left a.bound (by norm_num)

end Tilted
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. The projection onto one row between two consecutive heights -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  (b : Driver P) {n r : ℕ} {l h m y : ℝ}

def stepZ (V : Rows n r) (v : Fin n → ℝ) (l h m y x : ℝ) (z : Ω × (Fin r → ℝ)) :=
  if y = h then x + v ⬝ᵥ b.displacement V (h-l) (m-l) z else x

theorem meas_stepZ {α : Type} [MeasurableSpace α]
    (v : Fin n → ℝ) (l h m : ℝ) {V : α → Rows n r} {Y X : α → ℝ}
    {t : α → Ω × (Fin r → ℝ)} (hv : Measurable V) (hy : Measurable Y)
    (hx : Measurable X) (ht : Measurable t) :
    Measurable (fun a => b.stepZ (V a) v l h m (Y a) (X a) (t a)) := by
  refine Measurable.ite (measurableSet_eq_fun hy measurable_const) (hx.add ?_) hx
  exact Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (b.meas_displacement _ _ hv ht).eval

theorem stepZ_sq [IsProbabilityMeasure P] (V : Rows n r) (v : Fin n → ℝ)
    (x : ℝ) (hlh : l < h) (hhm : h < m) :
    Integrable (fun z => (b.stepZ V v l h m y x z)^2) (P.prod (law r)) ∧
    (∫ z, (b.stepZ V v l h m y x z)^2 ∂P.prod (law r)) =
      x^2 + (if y = h then (h-l)*(m-h)*quad (cov V) v else 0) := by
  by_cases hy : y = h
  · simpa only [stepZ,ite_eq_left hy] using b.jump_sq V v x hlh hhm
  · simp [stepZ,hy]

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # Section 5.1, page 11. Exponential control of the vertical motion

The Gaussian characteristic function at frequency 1/4 gives the exact
decay exp(-u/32) of the cosine over an increment of duration u. The
opposite exponential factor therefore gives a martingale. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem gaussian_cos_mul (x t : ℝ) (u : ℝ≥0) :
    (∫ z, Real.cos (t*z) ∂gaussianReal x u) =
      Real.exp (-((u:ℝ)*t^2/2)) * Real.cos (t*x) := by
  have hi : Integrable (fun z : ℝ => Complex.exp ((t:ℂ)*z*Complex.I))
      (gaussianReal x u) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z => ?_)
    rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  have he := integral_re hi
  simp only [RCLike.re_eq_complex_re] at he
  rw [← charFun_apply_real,charFun_gaussianReal] at he
  have hu : (u:ℂ)*(t:ℂ)^2/2 = (((u:ℝ)*t^2/2:ℝ):ℂ) := by push_cast; rfl
  rw [hu,← Complex.ofReal_mul,Complex.exp_re] at he
  simpa only [← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,sub_zero,zero_sub,add_zero] using he

theorem gaussian_cos (x : ℝ) (u : ℝ≥0) :
    (∫ z, Real.cos ((x+z)/4) ∂gaussianReal 0 u) =
      Real.cos (x/4)*Real.exp (-(u:ℝ)/32) := by
  have he := gaussian_cos_mul x (1/4) u
  have h (z : ℝ) : (1:ℝ)/4*z = z/4 := by ring
  rw [show -((u:ℝ)*(1/4)^2/2) = -(u:ℝ)/32 by ring, mul_comm] at he
  simp_rw [h] at he
  rw [← integral_map (φ := fun z => x+z) (f := fun z : ℝ => Real.cos (z/4))
    (μ := gaussianReal 0 u) (by fun_prop) (by fun_prop),gaussianReal_map_const_add,zero_add]
  exact he

namespace Driver
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (b : Driver P)

def expCos (h : ℝ) (t : ℝ≥0) (ω : Ω) := Real.exp ((t:ℝ)/32)*Real.cos ((h+b.B t ω)/4)

theorem expCos_path (h : ℝ) (ω : Ω) : Continuous (fun t => b.expCos h t ω) := by
  have hc := b.cont ω
  unfold expCos
  fun_prop

theorem expCos_meas (h : ℝ) (t : ℝ≥0) : Measurable (b.expCos h t) := by
  have hm := b.meas t
  unfold expCos
  fun_prop

theorem expCos_bound (h : ℝ) (t : ℝ≥0) (ω : Ω) :
    |b.expCos h t ω| ≤ Real.exp ((t:ℝ)/32) := by
  rw [expCos,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

variable [IsProbabilityMeasure P]

theorem expCos_integrable (h : ℝ) (t : ℝ≥0) : Integrable (b.expCos h t) P :=
  Integrable.of_bound (b.expCos_meas h t).aestronglyMeasurable _
    (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (b.expCos_bound h t ω))

theorem expCos_integral (h : ℝ) (s u : ℝ≥0) {A : Set (Set.Iic s → ℝ)}
    (hA : MeasurableSet A) :
    (∫ ω in past b.B s ⁻¹' A, b.expCos h (s+u) ω ∂P) =
      ∫ ω in past b.B s ⁻¹' A, b.expCos h s ω ∂P := by
  let f (z : ℝ) := Real.exp (((s+u:ℝ≥0):ℝ)/32)*Real.cos ((h+z)/4)
  have hf : Continuous f := by unfold f; fun_prop
  have he := increment_integral_gaussian b.pre b.meas s u hA hf (b.expCos_integrable h (s+u))
  refine he.trans <| integral_congr_ae <| ae_of_all _ fun ω => ?_
  unfold f expCos
  simp only [← add_assoc]
  rw [integral_const_mul,gaussian_cos, mul_left_comm,← Real.exp_add,NNReal.coe_add,
    show ((s:ℝ)+u)/32 + -(u:ℝ)/32 = (s:ℝ)/32 by ring, mul_comm]

theorem expCos_sub (h : ℝ) : b.Sub (b.expCos h) :=
  fun s u _ hA => (b.expCos_integral h s u hA).symm.le

theorem expCos_neg_sub (h : ℝ) : b.Sub (fun t ω => -b.expCos h t ω) := by
  intro s u A hA
  rw [integral_neg,integral_neg,b.expCos_integral h s u hA]

end Driver
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. Exponential cosine at the vertical stopping time

On a fixed horizon the exponential factor is bounded. Optional sampling
on the grids thus passes to this horizon by dominated convergence.
At exit the cosine stays nonnegative, so Fatou removes the horizon.
-/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {l h m : ℝ}

/-- Optional sampling with a bound that only holds up to the chosen horizon. -/
theorem optional_horizon (a d : ℝ) (t : ℝ≥0) {X : ℝ≥0 → Ω → ℝ}
    (hi : ∀ s, Integrable (X s) P) (hs : b.Sub X)
    (hc : ∀ ω, Continuous (fun s => X s ω))
    {C : ℝ} (hb : ∀ s ≤ t, ∀ ω, |X s ω| ≤ C) :
    Integrable (fun ω => X (b.stop a d t ω) ω) P ∧
    (∫ ω, X 0 ω ∂P) ≤ ∫ ω, X (b.stop a d t ω) ω ∂P := by
  rcases eq_or_ne t 0 with rfl|ht
  · have hz (ω) : b.stop a d 0 ω = 0 := le_antisymm (b.stop_le a d 0 ω) zero_le
    simp only [hz]
    exact ⟨hi _,le_rfl⟩
  have hg := b.rounded_mean a d (pos_of_ne_zero ht) X hi hs
  let Y := fun (n : ℕ) (ω : Ω) => X (b.rounded a d t n ω) ω
  have hm (n) : AEStronglyMeasurable (Y n) P := (hg n).1.aestronglyMeasurable
  have htY : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (X (b.stop a d t ω) ω)) :=
    ae_of_all P fun ω => ((hc ω).tendsto _).comp (b.rounded_tendsto a d t ω)
  have hbY (n) : ∀ᵐ ω ∂P, ‖Y n ω‖ ≤ C :=
    ae_of_all P fun ω => (Real.norm_eq_abs _).trans_le (hb _ (b.rounded_bound a d t n ω) ω)
  have ht' := tendsto_integral_of_dominated_convergence (fun _ => C) hm
    (integrable_const C) hbY htY
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae _ hm htY) C ?_,
    ge_of_tendsto ht' (Eventually.of_forall fun n => (hg n).2.1)⟩
  exact ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hb _ (b.stop_le a d t ω) ω)

omit [IsProbabilityMeasure P] in
private theorem fatou_horizon {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (f n) P) (hn : ∀ n ω, 0 ≤ f n ω)
    (hb : ∀ n, (∫ ω, f n ω ∂P) ≤ C) (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, f n ω = g ω) :
    Integrable g P ∧ (∫ ω, g ω ∂P) ≤ C := by
  have hf (n) : 0 ≤ᵐ[P] f n := ae_of_all _ (hn n)
  have hg : 0 ≤ᵐ[P] g := by
    filter_upwards [he] with ω hω
    obtain ⟨n,hn'⟩ := hω.exists
    exact (hn n ω).trans_eq hn'
  have hm : AEStronglyMeasurable g P := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable)
    filter_upwards [he] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun _ h => h.symm)
  let X := fun (n : ℕ) (ω : Ω) => ENNReal.ofReal (f n ω)
  have hx (n) : AEMeasurable (X n) P := (hi n).aemeasurable.ennreal_ofReal
  have h₁ (n) : (∫⁻ ω, X n ω ∂P) ≤ ENNReal.ofReal C := by
    unfold X
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hf n)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have h₂ : (∫⁻ ω, ENNReal.ofReal (g ω) ∂P) ≤ ENNReal.ofReal C := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      ((lintegral_liminf_le' (u := atTop) hx).trans
        (liminf_le_of_frequently_le (Eventually.of_forall h₁).frequently))
    filter_upwards [he] with ω hω
    have ht : Tendsto (fun n => X n ω) atTop (𝓝 (ENNReal.ofReal (g ω))) :=
      tendsto_const_nhds.congr' (hω.mono fun n h => congrArg ENNReal.ofReal h.symm)
    exact ht.liminf_eq.symm
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hg).mpr (h₂.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hg hm]
  exact ENNReal.toReal_le_of_le_ofReal ((integral_nonneg (hn 0)).trans (hb 0)) h₂

theorem cos_stop (_hl : 0 ≤ l) (_hlh : l < h) (_hhm : h < m) (_hm : m ≤ 2) (t : ℝ≥0) :
    Integrable (fun ω => b.expCos h (b.stop (h-l) (m-l) t ω) ω) P ∧
    (∫ ω, b.expCos h (b.stop (h-l) (m-l) t ω) ω ∂P) ≤ Real.cos (h/4) := by
  have hb (s : ℝ≥0) (hs : s ≤ t) (ω) : |-b.expCos h s ω| ≤ Real.exp ((t:ℝ)/32) := by
    rw [abs_neg]
    exact (b.expCos_bound h s ω).trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hs) (by norm_num)))
  obtain ⟨hi,hh⟩ := b.optional_horizon (h-l) (m-l) t
    (X := fun s ω => -b.expCos h s ω) (fun s => (b.expCos_integrable h s).neg)
    (b.expCos_neg_sub h) (fun ω => (b.expCos_path h ω).neg) hb
  refine ⟨hi.neg.congr (ae_of_all P fun _ => neg_neg _),?_⟩
  have hz (ω : Ω) : b.expCos h 0 ω = Real.cos (h/4) := by simp [expCos,b.zero]
  simpa only [hz,integral_neg,neg_le_neg_iff,integral_const,probReal_univ,one_smul] using hh

omit [IsProbabilityMeasure P] in
theorem cos_stop_nn (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) (hm : m ≤ 2)
    (t : ℝ≥0) (ω : Ω) : 0 ≤ b.expCos h (b.stop (h-l) (m-l) t ω) ω := by
  obtain ⟨hl',hu'⟩ := hit_inside b.zero b.cont (sub_pos.mpr hlh)
    (sub_lt_sub_right hhm l) t ω
  unfold expCos stop
  apply mul_nonneg (Real.exp_pos _).le
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith only [hl,hl',Real.pi_gt_three])
    (by linarith only [hm,hu',Real.pi_gt_three])

theorem cos_duration (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) (hm : m ≤ 2) :
    Integrable (fun ω => Real.exp ((b.duration (h-l) (m-l) ω:ℝ)/32)*
      Real.cos ((l+b.endpoint (h-l) (m-l) ω)/4)) P ∧
    (∫ ω, Real.exp ((b.duration (h-l) (m-l) ω:ℝ)/32)*
      Real.cos ((l+b.endpoint (h-l) (m-l) ω)/4) ∂P) ≤ Real.cos (h/4) := by
  refine fatou_horizon (f := fun n ω => b.expCos h (b.stop (h-l) (m-l) n ω) ω)
    (fun n => (b.cos_stop hl hlh hhm hm n).1) (fun n => b.cos_stop_nn hl hlh hhm hm n)
    (fun n => (b.cos_stop hl hlh hhm hm n).2) ?_
  filter_upwards [b.stop_eventually (sub_pos.mpr hlh) (sub_lt_sub_right hhm l)] with ω hω
  filter_upwards [hω] with n hn
  simp only [expCos,endpoint,hn,← add_assoc,add_sub_cancel]

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # Section 5.1, page 11. The exponential estimate for a partial variance

Separate the existing factor C − 1 from the new exponential increment.
Convexity makes the increment proportional to the variance fraction v. -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {l h m v C : ℝ}

private theorem tilt_scalar (hv : 0 ≤ v) (hv' : v ≤ 1) (hC : 1 ≤ C)
    {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 ≤ z*(C*Real.exp ((v/32)*t)-1) ∧
    z*(C*Real.exp ((v/32)*t)-1) ≤
      (C-1)*(Real.exp (t/32)*z)+v*(Real.exp (t/32)*z-z) := by
  have hc := convexOn_exp.2 (Set.mem_univ (t/32)) (Set.mem_univ 0) hv
    (sub_nonneg.mpr hv') (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at hc
  rw [show v/32*t = v*(t/32) by ring]
  have he := Real.exp_le_exp.mpr (mul_le_of_le_one_left (by positivity : 0 ≤ t/32) hv')
  refine ⟨mul_nonneg hz (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_exp_iff.mpr (by positivity)))),?_⟩
  have h : C*Real.exp (v*(t/32))-1 ≤ (C-1)*Real.exp (t/32)+v*(Real.exp (t/32)-1) := by
    linarith only [hc,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hC)]
  exact (mul_le_mul_of_nonneg_left h hz).trans_eq (by ring)

theorem tilt_bound (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) (hm : m ≤ 2)
    (hg : 1/2 ≤ m-l) (hv : 0 ≤ v) (hv' : v ≤ 1) (hC : 1 ≤ C) :
    Integrable (fun ω => Real.cos ((l+b.endpoint (h-l) (m-l) ω)/4) *
      (C*Real.exp ((v/32)*(b.duration (h-l) (m-l) ω:ℝ)) - 1)) P ∧
    (∫ ω, Real.cos ((l+b.endpoint (h-l) (m-l) ω)/4) *
      (C*Real.exp ((v/32)*(b.duration (h-l) (m-l) ω:ℝ)) - 1) ∂P) ≤
      Real.cos (h/4)*(C-1) + v*((h-l)*(m-h)) := by
  let Z (ω : Ω) := Real.cos ((l+b.endpoint (h-l) (m-l) ω)/4)
  let T (ω : Ω) := (b.duration (h-l) (m-l) ω:ℝ)
  let X (ω : Ω) := Real.exp (T ω/32)*Z ω
  let f (ω : Ω) := Z ω*(C*Real.exp ((v/32)*T ω)-1)
  let g (ω : Ω) := (C-1)*X ω+v*(X ω-Z ω)
  have hx : Integrable X P := (b.cos_duration hl hlh hhm hm).1
  have hz : Integrable Z P := (b.height_law hlh hhm (fun y => Real.cos (y/4))).1
  have hi : Integrable g P := (hx.const_mul _).add ((hx.sub hz).const_mul _)
  have hfg : ∀ᵐ ω ∂P, 0 ≤ f ω ∧ f ω ≤ g ω := by
    filter_upwards [b.duration_boundary (sub_pos.mpr hlh) (sub_lt_sub_right hhm l)] with ω hω
    change b.endpoint (h-l) (m-l) ω = 0 ∨ b.endpoint (h-l) (m-l) ω = m-l at hω
    apply tilt_scalar hv hv' hC (NNReal.zero_le_coe)
    refine le_trans (by norm_num : (0:ℝ) ≤ 1/2) ?_
    unfold Z
    rcases hω with he|he
    · rw [he,add_zero]
      exact cos_ge_half hl ((hlh.trans hhm).le.trans hm)
    · rw [he,add_sub_cancel]
      exact cos_ge_half (hl.trans (hlh.trans hhm).le) hm
  have hf : Measurable f := by
    have ht : Measurable T := (b.duration_meas _ _).coe_nnreal_real
    have he := b.endpoint_meas (h-l) (m-l)
    unfold f Z
    fun_prop
  have hle : f ≤ᵐ[P] g := hfg.mono fun _ hω => hω.2
  have hfi := hi.mono_nonneg hf.aestronglyMeasurable (hfg.mono fun _ hω => hω.1) hle
  refine ⟨hfi,(integral_mono_ae hfi hi hle).trans ?_⟩
  have hX : (∫ ω, X ω ∂P) ≤ Real.cos (h/4) := (b.cos_duration hl hlh hhm hm).2
  have hd : Integrable (fun ω => X ω - Z ω) P := hx.sub hz
  unfold g
  rw [integral_add (hx.const_mul _) (hd.const_mul _),
    integral_const_mul, integral_const_mul,integral_sub hx hz,mul_comm (C-1)]
  exact add_le_add (mul_le_mul_of_nonneg_right hX (sub_nonneg.mpr hC))
    (mul_le_mul_of_nonneg_left ((sub_le_sub hX le_rfl).trans (b.cos_gap hlh hhm hg)) hv)

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # Section 5.1, page 11. One transition of the exponential test

The conditional horizontal Gaussian average has exponent R/(32q)
times the duration. Above the threshold q the test vanishes. -/
noncomputable section
namespace Slicing.Paper.Motion.Driver
open MeasureTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal

variable {n r : ℕ} (V : Rows n r) (v : Fin n → ℝ) (x : ℝ) {q : ℝ}

private theorem tilt_horizontal (y : ℝ) (t : ℝ≥0) (hq : 0 < q) (hR : quad (cov V) v ≤ q) :
    Integrable (fun g => tilt q y (x+v ⬝ᵥ horizontal V t g) (quad (cov V) v)) (law r) ∧
    (∫ g, tilt q y (x+v ⬝ᵥ horizontal V t g) (quad (cov V) v) ∂law r) =
      Real.cos (y/4) * (Real.cosh (x/(4*Real.sqrt q)) *
        Real.exp ((quad (cov V) v/q/32)*(t:ℝ)) - 1) := by
  have he : (1/(4*Real.sqrt q))^2*quad (cov V) v/2 = quad (cov V) v/q/32 := by
    rw [div_pow,mul_pow,Real.sq_sqrt hq.le]
    ring
  have hd (w : ℝ) : 1/(4*Real.sqrt q)*w = w/(4*Real.sqrt q) := by ring
  obtain ⟨hi,hm⟩ := horizontal_cosh V v (1/(4*Real.sqrt q)) x t
  simp only [he,hd] at hi hm
  simp only [tilt,ite_eq_left hR]
  refine ⟨(hi.sub (integrable_const 1)).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub hi (integrable_const 1),hm,integral_const,
    probReal_univ,one_smul]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {l h m : ℝ}

theorem tilt_single (b : Driver P) (V : Rows n r) (v : Fin n → ℝ) (x : ℝ)
    (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) (hm : m ≤ 2)
    (hg : 1/2 ≤ m-l) (hq : 0 < q) :
    Integrable (fun z => tilt q (l+b.endpoint (h-l) (m-l) z.1)
      (x+v ⬝ᵥ b.displacement V (h-l) (m-l) z) (quad (cov V) v)) (P.prod (law r)) ∧
    (∫ z, tilt q (l+b.endpoint (h-l) (m-l) z.1)
      (x+v ⬝ᵥ b.displacement V (h-l) (m-l) z) (quad (cov V) v) ∂P.prod (law r)) ≤
      tilt q h x (quad (cov V) v) + ((h-l)*(m-h)*quad (cov V) v)/q := by
  have hr := quad_nn (factor_psd V) v
  by_cases hR : quad (cov V) v ≤ q
  · let F (z : Ω × (Fin r → ℝ)) := tilt q (l+b.endpoint (h-l) (m-l) z.1)
      (x+v ⬝ᵥ b.displacement V (h-l) (m-l) z) (quad (cov V) v)
    have hF : Measurable F := by
      have hd := b.displacement_meas V (h-l) (m-l)
      refine tilt_meas _ (measurable_const.add
        ((b.endpoint_meas (h-l) (m-l)).comp measurable_fst)) ?_ measurable_const
      unfold dotProduct
      fun_prop
    have h0 : ∀ᵐ z ∂P.prod (law r), 0 ≤ F z := by
      have hb : ∀ᵐ z ∂P.prod (law r),
          b.endpoint (h-l) (m-l) z.1 = 0 ∨ b.endpoint (h-l) (m-l) z.1 = m-l :=
        Measure.quasiMeasurePreserving_fst.ae
          (b.duration_boundary (sub_pos.mpr hlh) (sub_lt_sub_right hhm l))
      filter_upwards [hb] with z hz
      unfold F
      rcases hz with hz|hz
      · rw [hz,add_zero]
        exact tilt_nn hl ((hlh.trans hhm).le.trans hm)
      · rw [hz,add_sub_cancel]
        exact tilt_nn (hl.trans (hlh.trans hhm).le) hm
    obtain ⟨hi,ht⟩ := b.tilt_bound hl hlh hhm hm hg (div_nonneg hr hq.le)
      ((div_le_one hq).mpr hR) (Real.one_le_cosh (x/(4*Real.sqrt q)))
    have hw := tower_eq hF h0 hi (ae_of_all _ fun ω =>
      tilt_horizontal V v x (l+b.endpoint (h-l) (m-l) ω) (b.duration (h-l) (m-l) ω) hq hR)
    refine ⟨hw.1,hw.2.trans_le (ht.trans_eq ?_)⟩
    rw [tilt,ite_eq_left hR]
    ring
  · simp only [tilt,ite_eq_right hR,integrable_const,integral_zero,zero_add,true_and]
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hlh.le)
      (sub_nonneg.mpr hhm.le)) hr) hq.le

end Slicing.Paper.Motion.Driver
end
end

@[expose] public section

/-! # §5.1. The rare event at a fixed endpoint

For t ≥ 0, exp t − 1 ≥ t exp(t/2). Squaring this inequality gives
a lower bound on cosh(2t) − 1 that cancels the factor 1/q in the
moment estimate when t = 1/(16√q).
-/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory

private theorem cosh_growth {t : ℝ} (ht : 0 ≤ t) :
    t^2/2 * Real.exp t ≤ Real.cosh (2*t) - 1 := by
  have he : t * Real.exp (t/2) ≤ Real.exp t - Real.exp (-t) := by
    calc
      _ ≤ 2 * Real.sinh (t/2) * Real.exp (t/2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith only [Real.self_le_sinh_iff.mpr (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2))]
      _ = Real.exp t - 1 := by
        rw [Real.sinh_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sub_mul,
          ← Real.exp_add,← Real.exp_add,neg_add_cancel,Real.exp_zero,add_halves]
      _ ≤ _ := sub_le_sub_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)) _
  calc
    _ = (t * Real.exp (t/2))^2 / 2 := by
      rw [mul_pow,sq (Real.exp _),← Real.exp_add,add_halves]
      ring
    _ ≤ (Real.exp t - Real.exp (-t))^2 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) (by norm_num)
    _ = _ := by
      have h : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
      rw [Real.cosh_eq,show 2*t = t+t by ring,neg_add,Real.exp_add,Real.exp_add]
      nlinarith only [h]

theorem cosh_threshold {x q : ℝ} (hq : 0 < q) (hx : 1/2 ≤ |x|) :
    Real.exp (1/(16*Real.sqrt q))/(512*q) ≤ Real.cosh (x/(4*Real.sqrt q))-1 := by
  let t := 1/(16*Real.sqrt q)
  have hp := Real.sqrt_pos.mpr hq
  have ht : 0 < t := by unfold t; positivity
  have he : t^2/2 = 1/(512*q) := by
    unfold t
    rw [div_pow,mul_pow,Real.sq_sqrt hq.le]
    ring
  calc
    _ = t^2/2 * Real.exp t := by rw [he]; unfold t; ring
    _ ≤ _ := (cosh_growth ht.le).trans (sub_le_sub_right (by
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_pos (by positivity : 0 < 2*t),abs_div,abs_of_pos (by positivity : 0 < 4*Real.sqrt q)]
      have h₂ : 2*t = (1/2)/(4*Real.sqrt q) := by unfold t; ring
      rw [h₂]
      exact div_le_div_of_nonneg_right hx (by positivity)) _)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X R : Ω → ℝ) {q D : ℝ}

theorem cosh_tail_all (hX : Measurable X) (hR : Measurable R) (hq : 0 < q)
    (hi : Integrable ({ω | R ω ≤ q}.indicator
      (fun ω => Real.cosh (X ω/(4*Real.sqrt q))-1)) μ)
    (hb : (∫ ω, {ω | R ω ≤ q}.indicator
      (fun ω => Real.cosh (X ω/(4*Real.sqrt q))-1) ω ∂μ) ≤ 2*D/q) :
    μ.real {ω | R ω ≤ q ∧ 1/2 ≤ |X ω|} ≤ 1024*D*Real.exp (-1/(16*Real.sqrt q)) := by
  let E := {ω | R ω ≤ q ∧ 1/2 ≤ |X ω|}
  have hE : MeasurableSet E := (measurableSet_le hR measurable_const).inter
    (measurableSet_le measurable_const (continuous_abs.measurable.comp hX))
  let t := 1/(16*Real.sqrt q)
  let K := Real.exp t/(512*q)
  have hk : 0 < K := by unfold K; positivity
  have h : μ.real E * K ≤ 2*D/q := by
    rw [← smul_eq_mul,← integral_indicator_const K hE]
    refine (integral_mono ((integrable_const K).indicator hE) hi ?_).trans hb
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω,Set.indicator_of_mem (show ω ∈ {ω | R ω ≤ q} from hω.1)]
      exact cosh_threshold hq hω.2
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ => sub_nonneg.mpr (Real.one_le_cosh _)) ω
  rw [neg_div,Real.exp_neg]
  refine (le_of_mul_le_mul_right ?_ hk)
  exact h.trans_eq (by unfold K t; field_simp; ring)

theorem cosh_tail (hX : Measurable X) (hR : Measurable R) (hq : 0 < q) (_hq' : q ≤ 1/4) (_hD : 0 ≤ D)
    (hi : Integrable ({ω | R ω ≤ q}.indicator
      (fun ω => Real.cosh (X ω/(4*Real.sqrt q))-1)) μ)
    (hb : (∫ ω, {ω | R ω ≤ q}.indicator
      (fun ω => Real.cosh (X ω/(4*Real.sqrt q))-1) ω ∂μ) ≤ 2*D/q) :
    μ.real {ω | R ω ≤ q ∧ 1/2 ≤ |X ω|} ≤ 1024*D*Real.exp (-1/(16*Real.sqrt q)) :=
  cosh_tail_all μ X R hX hR hq hi hb

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 11. Clipping under a hyperbolic cosine moment bound

Outside the clipping interval, one half of the exponent bounds the
square and the other half supplies the required power of L. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory
variable {L Q R : ℝ}

private theorem log_large (hL : 100 ≤ L) : 1 ≤ Real.log L :=
  (Real.le_log_iff_exp_le (by linarith only [hL])).mpr
    (by linarith only [hL,Real.exp_one_lt_d9])

private theorem exp_decay (hL : 100 ≤ L) {y : ℝ} (hy : 7500*Real.log L ≤ |y|) :
    1024 * Real.exp (-(|y|/2)) ≤ (L⁻¹)^250 := by
  have h := log_large hL
  have hp : 0 < L := by linarith only [hL]
  have hk : 1024 ≤ Real.exp (100*Real.log L) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (100*Real.log L)
      (by linarith only [h]) 2)
    norm_num [Nat.factorial]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2]
  have he : (L⁻¹)^250 = Real.exp ((250:ℝ)*(-Real.log L)) := by
    simpa only [Nat.cast_ofNat,Real.exp_neg,Real.exp_log hp] using
      (Real.exp_nat_mul (-Real.log L) 250).symm
  refine (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans ?_
  rw [he,← Real.exp_add,Real.exp_le_exp]
  linarith only [h,hy]

private theorem cosh_tail_square (hL : 100 ≤ L) {y : ℝ} (hy : 7500*Real.log L ≤ |y|) :
    y^2 ≤ (L⁻¹)^250/32 * (Real.cosh y - 1) := by
  have he : Real.exp |y| ≤ 4*(Real.cosh y-1) := by
    rw [← Real.cosh_abs y,Real.cosh_eq]
    linarith only [Real.exp_pos (-|y|),Real.add_one_le_exp |y|,log_large hL,hy]
  have hp := Real.pow_div_factorial_le_exp (|y|/2) (by positivity) 2
  norm_num [Nat.factorial,div_pow,sq_abs] at hp
  calc
    y^2 ≤ 8 * Real.exp (|y|/2) := by linarith only [hp]
    _ = 8 * Real.exp (-(|y|/2)) * Real.exp |y| := by
      rw [mul_assoc,← Real.exp_add,show -(|y|/2)+|y| = |y|/2 by ring]
    _ ≤ 8 * Real.exp (-(|y|/2)) * (4*(Real.cosh y-1)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = (1024 * Real.exp (-(|y|/2)))/32 * (Real.cosh y-1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (exp_decay hL hy) (by norm_num))
      (sub_nonneg.mpr (Real.one_le_cosh y))

private theorem clip_distance (hR : 0 ≤ R) (x : ℝ) :
    (max (-R) (min R x) - x)^2 ≤ x^2 := by
  rcases le_total x (-R) with h|h
  · rw [min_eq_right (h.trans (neg_le_self hR)),max_eq_left h]
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (h.trans (neg_nonpos.mpr hR))]
    linarith only [hR]
  rcases le_total x R with h'|h'
  · rw [min_eq_right h',max_eq_right h,sub_self]
    simpa using sq_nonneg x
  · rw [min_eq_left h',max_eq_right (neg_le_self hR)]
    apply sq_le_sq.mpr
    rw [abs_of_nonpos (sub_nonpos.mpr h'),abs_of_nonneg (hR.trans h')]
    linarith only [hR]

theorem cosh_clipping_pointwise (hQ : 0 < Q) (hL : 100 ≤ L)
    (hR : 1000*(30*Real.log L)*Real.sqrt Q ≤ R) (x : ℝ) :
    (max (-R) (min R x) - x)^2 ≤
      ((L⁻¹)^250*Q/2)*(Real.cosh (x/(4*Real.sqrt Q)) - 1) := by
  have hp : 0 < L := by linarith only [hL]
  have hl := zero_lt_one.trans_le (log_large hL)
  have hr := (by positivity : 0 ≤ 1000*(30*Real.log L)*Real.sqrt Q).trans hR
  rcases le_total |x| R with hx|hx
  · rw [min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1,sub_self]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_cosh _))
  let y := x/(4*Real.sqrt Q)
  have hy : 7500*Real.log L ≤ |y| := by
    unfold y
    rw [abs_div,abs_of_pos (by positivity : 0 < 4*Real.sqrt Q),le_div_iff₀ (by positivity)]
    linarith only [hR,hx]
  refine (clip_distance hr x).trans ?_
  calc
    x^2 = (4*Real.sqrt Q)^2*y^2 := by
      rw [← mul_pow,mul_div_cancel₀ _ (by positivity : 4*Real.sqrt Q ≠ 0)]
    _ ≤ (4*Real.sqrt Q)^2*((L⁻¹)^250/32 * (Real.cosh y - 1)) :=
      mul_le_mul_of_nonneg_left (cosh_tail_square hL hy) (sq_nonneg _)
    _ = _ := by rw [mul_pow,Real.sq_sqrt hQ.le]; unfold y; ring

theorem cosh_clipping_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) (hQ : 0 < Q)
    (hi : Integrable (fun ω => Real.cosh (X ω/(4*Real.sqrt Q)) - 1) μ)
    (hmean : (∫ ω, Real.cosh (X ω/(4*Real.sqrt Q)) - 1 ∂μ) ≤ 2) (hL : 100 ≤ L)
    (hR : 1000*(30*Real.log L)*Real.sqrt Q ≤ R) :
    Integrable (fun ω => (max (-R) (min R (X ω)) - X ω)^2) μ ∧
    (∫ ω, (max (-R) (min R (X ω)) - X ω)^2 ∂μ) ≤ (L⁻¹)^250*Q := by
  have hp : 0 < L := by linarith only [hL]
  have hc : 0 ≤ (L⁻¹)^250*Q/2 := by positivity
  have hu := hi.const_mul ((L⁻¹)^250*Q/2)
  have hle (ω : Ω) := cosh_clipping_pointwise hQ hL hR (X ω)
  have he : Integrable (fun ω => (max (-R) (min R (X ω)) - X ω)^2) μ :=
    hu.mono_nonneg (by fun_prop) (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hle)
  refine ⟨he,(integral_mono he hu hle).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hmean hc).trans_eq (by ring)

end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. Propagation of the exponential test along the adaptive history -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Finset Slicing.Frame Clip
open Slicing.Body (law)
variable {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α} [IsProbabilityMeasure μ]
  {n r : ℕ} {l h m q : ℝ}

namespace Driver
theorem tilt_step (b : Driver P) (V : Rows n r) (v : Fin n → ℝ) (y x : ℝ)
    (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) (hm : m ≤ 2) (hg : 1/2 ≤ m-l)
    (hq : 0 < q) :
    let f := fun z => tilt q (b.nextY l h m y z.1) (b.stepZ V v l h m y x z) (quad (cov V) v)
    Integrable f (P.prod (law r)) ∧
      (∫ z, f z ∂P.prod (law r)) ≤ tilt q y x (quad (cov V) v) +
        (if y = h then (h-l)*(m-h)*quad (cov V) v else 0)/q := by
  intro f
  by_cases hy : y = h
  · subst y
    simpa only [f,nextY,stepZ,ite_true] using b.tilt_single V v x hl hlh hhm hm hg hq
  · simp [f,nextY,stepZ,hy]

end Driver

namespace Tilted
variable {y X R : α → ℝ}

set_option maxHeartbeats 700000 in
theorem across (a : Tilted μ y X R q) (b : Driver P) {V : α → Rows n r}
    (v : Fin n → ℝ) (hV : Measurable V) (hr : ∀ a, R a = quad (cov (V a)) v)
    (hy : Measurable y) (hy' : ∀ᵐ w ∂μ, y w = h ∨ y w = m)
    (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m) (hm : m ≤ 2) (hg : 1/2 ≤ m-l)
    (hq : 0 < q) :
    Tilted (μ.prod (P.prod (law r))) (fun z => b.nextY l h m (y z.1) z.2.1)
      (fun z => b.stepZ (V z.1) v l h m (y z.1) (X z.1) z.2) (fun z => R z.1) q := by
  let f (z : α × Ω × (Fin r → ℝ)) := b.stepZ (V z.1) v l h m (y z.1) (X z.1) z.2
  let g (z : α × Ω × (Fin r → ℝ)) := b.nextY l h m (y z.1) z.2.1
  let Δ := fun w => if y w = h then (h-l)*(m-h)*R w else 0
  have hi : Integrable Δ μ :=
    (a.ir.const_mul ((h-l)*(m-h))).indicator (measurableSet_eq_fun hy measurable_const)
  have hf : Measurable f := b.meas_stepZ v l h m (hV.comp measurable_fst)
    (hy.comp measurable_fst) (a.mx.comp measurable_fst) measurable_snd
  have hG : Measurable g := b.meas_nextY l h m (hy.comp measurable_fst) measurable_snd.fst
  have hx := tower_eq (ν := P.prod (law r)) (hf.pow_const 2)
    (ae_of_all _ fun _ => sq_nonneg _) (a.ix.add hi) (by
      refine ae_of_all _ fun w => ?_
      simp only [f,Pi.add_apply,Δ,hr w]
      exact b.stepZ_sq (V w) v (X w) hlh hhm)
  have ht := tower_le (ν := P.prod (law r))
    (tilt_meas q hG hf (a.mr.comp measurable_fst)) (by
      filter_upwards [b.across_mean_boundary (r := r) hlh hhm hy hy'] with z hz
      have hg' : g z = l ∨ g z = m := hz
      have hlm := (hlh.trans hhm).le
      apply tilt_nn <;> rcases hg' with h₁|h₁ <;> linarith only [h₁,hl,hlm,hm])
    (a.it.add (hi.div_const q)) (by
      refine ae_of_all _ fun w => ?_
      simp only [Function.comp_apply,g,f,Pi.add_apply,Δ,hr w]
      exact b.tilt_step (V w) v (y w) (X w) hl hlh hhm hm hg hq)
  refine ⟨hf,a.mr.comp measurable_fst,a.ir.comp_fst _,hx.1,ht.1,ht.2.trans ?_⟩
  change _ ≤ (∫ z, (f z)^2 ∂μ.prod (P.prod (law r)))/q
  rw [hx.2]
  simp only [Pi.add_apply]
  rw [integral_add a.ix hi,integral_add a.it (hi.div_const q),integral_div,add_div]
  exact add_le_add a.bound le_rfl

end Tilted
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 11. The low-rate event at any prescribed stopping height

The choice of lists may depend on the entire past. Keeping the
exponential test only while the rate is at most q gives the estimate
needed at the last candidate height and at the upper exit. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Finset Slicing.Frame Clip
open Slicing.Body (law)
variable {α Ω : Type} {n r t k : ℕ}

def History.projection (a : History α n r) (D v : Fin n → ℝ) (ω : α) :=
  v ⬝ᵥ (a.X ω - D)

def History.variance (a : History α n r) (U : Rows n t) (v : Fin n → ℝ) (ω : α) :=
  quad (cov U + cov (a.V ω)) v

namespace Trip
variable {d : LogData n k} {D v : Fin n → ℝ} {U : Rows n t}
    {F : Finset (Fin n)} {m h l q : ℝ} {j : ℕ}
    [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {a : History α n r}

private structure Control (μ : Measure α) (a : History α n r) (U : Rows n t)
    (D v : Fin n → ℝ) (m h q : ℝ) : Prop where
  hh : 0 ≤ h ∧ h ≤ 1
  my : Measurable a.y
  mv : Measurable a.V
  hy : ∀ᵐ ω ∂μ, a.y ω = h ∨ a.y ω = m
  tilt : Tilted μ a.y (a.projection D v) (a.variance U v) q

omit [IsProbabilityMeasure μ] in
private theorem Control.heights (ha : Control μ a U D v m h q)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) : ∀ᵐ ω ∂μ, 0 ≤ a.y ω ∧ a.y ω ≤ 2 := by
  filter_upwards [ha.hy] with ω hw
  rcases hw with hw|hw <;> constructor <;> linarith only [hw,ha.hh.1,ha.hh.2,hm,hm']

private theorem Control.insert (ha : Control μ a U D v m h q)
    (M : Menu α n F d.p d.L h) (hm : 3/2 ≤ m) (hm' : m ≤ 2) :
    Control μ (a.insert d U M) U D v m h q := by
  refine ⟨ha.hh,ha.my,meas_combine ha.mv M.factor_meas,ha.hy,?_⟩
  have he : (a.insert d U M).variance U v =
      fun ω => a.variance U v ω + quad (M.J ω).rate v := by
    funext ω
    simp only [History.variance,History.insert,cov_combine,M.cov_factor,
      quad,add_mulVec,dotProduct_add,add_assoc]
  rw [he]
  have hi := M.integrable_apply μ (fun J => quad J.rate v)
  have hs := M.meas_apply (fun J => quad J.rate v)
  exact ha.tilt.increase ha.my (ha.heights hm hm') (ha.tilt.mr.add hs)
    (ha.tilt.ir.add hi) fun ω => le_add_of_nonneg_right
      (quad_nn ((M.J ω).rate_psd M.hp M.hh) v)

private theorem project_step [MeasurableSpace Ω] {P : Measure Ω} (b : Driver P)
    (V : Rows n r) (y : ℝ) (D X v : Fin n → ℝ) (z : Ω × (Fin r → ℝ)) :
    v ⬝ᵥ (b.nextX V l h m y X z - D) =
      b.stepZ V v l h m y (v ⬝ᵥ (X-D)) z := by
  unfold Driver.nextX Driver.stepZ
  split
  · rw [add_sub_right_comm,dotProduct_add]
  · rfl

private theorem Control.across [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : Control μ a U D v m h q) (b : Driver P)
    (hl : 0 ≤ l) (hlh : l < h) (hhm : h < m)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) (hq : 0 < q) :
    Control (μ.prod (P.prod (law (t+r)))) (a.across U b l h m) U D v m l q := by
  have hV : Measurable (fun ω => combine U (a.V ω)) := meas_combine measurable_const ha.mv
  have hg : 1/2 ≤ m-l := by linarith only [hlh,hm,ha.hh.2]
  let a' := a.across U b l h m
  have hy : Measurable a'.y := b.meas_nextY l h m (ha.my.comp measurable_fst)
    measurable_snd.fst
  have hv : Measurable a'.V := ha.mv.comp measurable_fst
  have hb := b.across_mean_boundary (r := t+r) hlh hhm ha.my ha.hy
  have he : (a.across U b l h m).projection D v =
      fun z => b.stepZ (combine U (a.V z.1)) v l h m (a.y z.1) (a.projection D v z.1) z.2 := by
    funext z
    exact project_step (l:=l) (h:=h) (m:=m) b (combine U (a.V z.1)) (a.y z.1)
      D (a.X z.1) v z.2
  have hcov (ω) : a.variance U v ω = quad (cov (combine U (a.V ω))) v := by
    exact congrArg (fun W => quad W v) (cov_combine U (a.V ω)).symm
  have ht := Tilted.across ha.tilt b v hV hcov ha.my ha.hy hl hlh hhm hm' hg hq
  rw [← he] at ht
  exact ⟨⟨hl,hlh.le.trans ha.hh.2⟩,hy,hv,hb,ht⟩

private theorem control (ha : Trip d U D F m μ a h j) (v : Fin n → ℝ)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) (hq : 0 < q) :
    Control μ a U D v m h q := by
  induction ha with
  | start =>
    refine ⟨⟨zero_le_one,le_rfl⟩, measurable_const,measurable_const,
      ae_of_all _ fun _ => Or.inl rfl,?_⟩
    change Tilted _ (fun _ => 1) (fun _ => v ⬝ᵥ (D-D))
      (fun _ => quad (cov U + cov (0 : Rows n 0)) v) q
    refine ⟨measurable_const,measurable_const,integrable_const _,integrable_const _,
      integrable_const _,?_⟩
    simp [tilt]
  | across _ B hl hlh hhm ih => exact ih.across B hl hlh hhm hm hm' hq
  | insert _ M _ _ _ ih => exact ih.insert M hm hm'

theorem tilted (ha : Trip d U D F m μ a h j) (v : Fin n → ℝ)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) (hq : 0 < q) :
    Tilted μ a.y (a.projection D v) (a.variance U v) q :=
  (ha.control v hm hm' hq).tilt

theorem low_rate (ha : Trip d U D F m μ a h j) (v : Fin n → ℝ)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) (hq : 0 < q) :
    μ.real {ω | a.variance U v ω ≤ q ∧ 1/2 ≤ |a.projection D v ω|} ≤
      1024*(∫ ω, (a.projection D v ω)^2 ∂μ)*Real.exp (-1/(16*Real.sqrt q)) := by
  have H := ha.control v hm hm' hq
  have ht := H.tilt.cosh (H.heights hm hm')
  exact cosh_tail_all μ _ _ H.tilt.mx H.tilt.mr hq ht.1 ht.2

end Trip
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, pages 11–12. The last jump and the inverse square root of the rate

A dyadic induction on s bounds the conditional probability on the set
R ≤ s². At s ≤ c the probability bound 1 suffices, even at R = 0. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Finset Slicing.Frame Clip
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

def rare (X R : α → ℝ) (s : ℝ) := {ω | R ω ≤ s^2 ∧ 1/2 ≤ |X ω|}

theorem dyadic_density {X R p : α → ℝ} {A c : ℝ}
    (hx : Measurable X) (hr : Measurable R) (hp : Integrable p μ)
    (hp₀ : ∀ ω, 0 ≤ p ω) (hp₁ : ∀ ω, p ω ≤ 1) (ha : 0 ≤ A) (hc : 0 < c)
    (hsmall : ∀ s : ℝ, 0 < s → μ.real (rare X R s) ≤ A*s^2)
    (hb : ∀ ω, p ω * Real.sqrt (R ω) ≤ c)
    {s : ℝ} (hs : 0 < s) :
    (∫ ω, (rare X R s).indicator p ω ∂μ) ≤ 4*A*c*s := by
  have hm (v : ℝ) : MeasurableSet (rare X R v) :=
    (measurableSet_le hr measurable_const).inter (measurableSet_le measurable_const hx.abs)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (s/c) (by norm_num : (1:ℝ) < 2)
  have hsn : s ≤ 2^n*c := ((div_lt_iff₀ hc).mp hn).le
  clear hn
  induction n generalizing s with
  | zero =>
    simp only [pow_zero,one_mul] at hsn
    have hi := integral_mono (hp.indicator (hm s)) ((integrable_const (1:ℝ)).indicator (hm s))
      (show (rare X R s).indicator p ≤ (rare X R s).indicator (fun _ => (1:ℝ)) by
        intro ω
        simp only [Set.indicator]
        split
        · exact hp₁ _
        · exact le_rfl)
    rw [integral_indicator_const _ (hm s),smul_eq_mul,mul_one] at hi
    exact (hi.trans (hsmall s hs)).trans (by
      linarith only [mul_le_mul_of_nonneg_left hsn (show 0 ≤ A*s by positivity),
        show 0 ≤ A*c*s by positivity])
  | succ n ih =>
    rw [pow_succ] at hsn
    have hh := ih (s := s/2) (by positivity) (by linarith only [hsn])
    let g := (rare X R s).indicator (fun _ => 2*c/s)
    have hi := (integrable_const (μ := μ) (2*c/s)).indicator (hm s)
    have hle : (rare X R s).indicator p ≤ (rare X R (s/2)).indicator p + g := by
      intro ω
      simp only [g,Pi.add_apply,Set.indicator]
      by_cases hv : ω ∈ rare X R s
      · rw [ite_eq_left hv,ite_eq_left hv]
        split
        · exact le_add_of_nonneg_right (by positivity)
        next hn =>
          rw [zero_add]
          have hr' : (s/2)^2 < R ω := lt_of_not_ge fun h => hn ⟨h,hv.2⟩
          have h₀ := Real.sqrt_le_sqrt hr'.le
          rw [Real.sqrt_sq (by positivity)] at h₀
          exact (le_div_iff₀ hs).mpr (by linarith only [hb ω,mul_le_mul_of_nonneg_left h₀ (hp₀ ω)])
      · rw [ite_eq_right hv,ite_eq_right hv,add_zero]
        split
        · exact hp₀ ω
        · exact le_rfl
    have hm' := integral_mono (hp.indicator (hm s)) ((hp.indicator (hm (s/2))).add hi) hle
    simp only [Pi.add_apply] at hm'
    rw [integral_add (hp.indicator (hm (s/2))) hi,
      integral_indicator_const _ (hm s),smul_eq_mul] at hm'
    have hu : μ.real (rare X R s) * (2*c/s) ≤ 2*A*c*s := by
      refine (mul_le_mul_of_nonneg_right (hsmall s hs) (by positivity : 0 ≤ 2*c/s)).trans ?_
      field_simp
      exact le_rfl
    linarith only [hu,hh,hm']

namespace Trip
variable {n r t k : ℕ} {d : LogData n k} {D : Fin n → ℝ} {U : Rows n t}
    {F : Finset (Fin n)} {m h : ℝ} {j : ℕ} {a : History α n r}

theorem rare_prob (ha : Trip d U D F m μ a h j) (v : Fin n → ℝ)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) (s : ℝ) (hs : 0 < s) :
    μ.real (rare (a.projection D v) (a.variance U v) s) ≤
      524288*(∫ ω, (a.projection D v ω)^2 ∂μ)*s^2 := by
  have ht := ha.low_rate v hm hm' (sq_pos_of_pos hs)
  rw [Real.sqrt_sq hs.le] at ht
  have he : Real.exp (-1/(16*s)) ≤ 512*s^2 := by
    rw [neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hh := Real.pow_div_factorial_le_exp (1/(16*s)) (by positivity) 2
    norm_num [Nat.factorial] at hh
    field_simp at hh
    rw [mul_comm s 16] at hh
    linarith only [hh]
  have hp : 0 ≤ ∫ ω, (a.projection D v ω)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine ht.trans ?_
  linarith only [mul_le_mul_of_nonneg_left he hp]

end Trip
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1, page 11. The density estimate on the lower exit

For a fixed vertical path the horizontal row is Gaussian with variance
equal to its rate times the duration. Integrate the conditional bound
using the inverse square-root moment on lower exits. -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory ProbabilityTheory Set Matrix Clip Slicing.Frame
open Slicing.Body (law)
open scoped NNReal
variable {n r : ℕ} {t : ℝ}

private theorem scaled_gaussian_interval {q d : ℝ} (Y : ℝ)
    (hq : 0 < q) (hd : 0 < d) (ht : 0 < t) :
    (gaussianReal 0 q.toNNReal).real (Icc ((-4*t-Y)/d) ((4*t-Y)/d)) ≤
      (8*t/Real.sqrt q)*d⁻¹ := by
  have hp : Real.sqrt q ≤ Real.sqrt (2*Real.pi*q) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left hq.le (by linarith only [Real.pi_gt_three]))
  have hpdf (x) : gaussianPDFReal 0 q.toNNReal x ≤ (Real.sqrt q)⁻¹ := by
    rw [gaussianPDFReal_def,Real.coe_toNNReal _ hq.le]
    refine (mul_le_of_le_one_right (by positivity) ?_).trans
      (inv_anti₀ (Real.sqrt_pos.mpr hq) hp)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [measureReal_def,gaussianReal_apply_eq_integral 0 (Real.toNNReal_pos.mpr hq).ne',
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine (integral_mono (integrable_gaussianPDFReal _ _).integrableOn
    (integrableOn_const measure_Icc_lt_top.ne) hpdf).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,
    show (4*t-Y)/d - (-4*t-Y)/d = 8*t/d by ring,max_eq_left (by positivity)]
  ring

theorem horizontal_interval (V : Rows n r) (v : Fin n → ℝ) (Y : ℝ)
    (hR : 0 < quad (cov V) v) {s : ℝ≥0} (hs : 0 < s) (ht : 0 < t) :
    (law r).real {g | |Y + v ⬝ᵥ horizontal V s g| ≤ 4*t} ≤
      (8*t/Real.sqrt (quad (cov V) v))*(Real.sqrt s)⁻¹ := by
  let u (j : Fin r) := ∑ i, v i * V i j
  have hp : 0 < Real.sqrt s := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hs)
  have hm : MeasurePreserving (gaussian u) (law r)
      (gaussianReal 0 (quad (cov V) v).toNNReal) := by
    refine ⟨(show Continuous (gaussian u) by unfold gaussian; fun_prop).measurable,?_⟩
    unfold u
    rw [gaussian_law,vector_variance]
  refine le_trans ?_ (scaled_gaussian_interval Y hR hp ht)
  rw [← hm.measureReal_preimage measurableSet_Icc.nullMeasurableSet]
  refine measureReal_mono ?_
  intro g hg
  change |Y + v ⬝ᵥ horizontal V s g| ≤ 4*t at hg
  rw [horizontal_dot] at hg
  obtain ⟨h₁,h₂⟩ := abs_le.mp hg
  refine ⟨(div_le_iff₀ hp).mpr ?_,(le_div_iff₀ hp).mpr ?_⟩ <;>
    unfold u <;> linarith only [h₁,h₂]

namespace Driver
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (b : Driver P) {h m : ℝ}

theorem lower_density (V : Rows n r) (v : Fin n → ℝ) (Y : ℝ)
    (hR : 0 < quad (cov V) v) (hh : 0 < h) (hhm : h < m) (ht : 0 < t) :
    (P.prod (law r)).real {z | b.endpoint h m z.1 = 0 ∧
      |Y + v ⬝ᵥ b.displacement V h m z| ≤ 4*t} ≤ 16*t/(h*Real.sqrt (quad (cov V) v)) := by
  let E := {z : Ω × (Fin r → ℝ) | b.endpoint h m z.1 = 0 ∧
    |Y + v ⬝ᵥ b.displacement V h m z| ≤ 4*t}
  let A := {ω | b.endpoint h m ω = 0}
  let c := 8*t/Real.sqrt (quad (cov V) v)
  let f (ω : Ω) := c*(Real.sqrt (b.duration h m ω))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hA : MeasurableSet A := b.lower_meas h m
  have hE : MeasurableSet E := by
    have hd := b.displacement_meas V h m
    refine (hA.preimage measurable_fst).inter (measurableSet_le
      (f := fun z => |Y + v ⬝ᵥ b.displacement V h m z|) (g := fun _ => 4*t) ?_ measurable_const)
    unfold dotProduct
    fun_prop
  obtain ⟨hi,hb⟩ := b.lower_inv_sqrt_sharp hh hhm
  have hf : Integrable f (P.restrict A) := hi.const_mul _
  have hn : 0 ≤ᵐ[P.restrict A] f :=
    ae_of_all _ fun _ => mul_nonneg hc (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc
    (P.prod (law r)).real E ≤ ∫ ω in A, f ω ∂P := by
      rw [measureReal_def,Measure.prod_apply hE,
        integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable]
      refine ENNReal.toReal_mono ((hasFiniteIntegral_iff_ofReal hn).mp hf.hasFiniteIntegral).ne ?_
      rw [← lintegral_indicator hA]
      apply lintegral_mono
      intro ω
      by_cases hw : ω ∈ A
      · rw [indicator_of_mem hw]
        have hd : 0 < b.duration h m ω :=
          lt_of_le_of_ne bot_le (b.duration_ne_zero_of_lower hh hw).symm
        refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
          (mul_nonneg hc (inv_nonneg.mpr (Real.sqrt_nonneg _)))).mpr ?_
        exact (measureReal_mono (fun _ hx => hx.2)).trans (horizontal_interval V v Y hR hd ht)
      · have he : Prod.mk ω ⁻¹' E = ∅ := Set.eq_empty_of_forall_notMem fun _ hz => hw hz.1
        simp [he,hw]
    _ ≤ c*(2/h) := by
      unfold f
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb hc
    _ = _ := by unfold c; ring

end Driver
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # Section 5.1. Small intervals away from zero at the lower exit

Conditionally on the exit time, the horizontal projection is Gaussian.
For small radii use the shifted density estimate. For larger radii the
event requires displacement at least 1/8, so the second moment suffices.
In both cases the probability is bounded by a multiple of the variance. -/
noncomputable section
namespace Slicing.Paper.Motion
open Finset MeasureTheory Matrix Slicing.Frame Clip
open Slicing.Body (law)
open scoped NNReal
variable {n r : ℕ} {t Y : ℝ}

private theorem gaussian_far (w : Fin r → ℝ) (ht : 0 < t) (ht' : t < 1/32)
    (hY : 1/4 ≤ |Y|) :
    (law r).real {g | |Y + gaussian w g| ≤ 4*t} ≤ 10^8*t*(∑ i, w i^2) := by
  have hn : 0 ≤ ∑ i, w i^2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases le_or_gt t (1/80) with ht₀|ht₀
  · have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hY 2
    rw [sq_abs] at hs
    have hq : 1/16 ≤ Y^2 + t^2 := by linarith only [hs,sq_nonneg t]
    refine (measureReal_mono ?_).trans
      ((baseline_small_shift Y ht w (t := 20*t) (by positivity)
        (by linarith only [ht₀])).trans ?_)
    · intro g hg
      have h₁ := pow_le_pow_left₀ (abs_nonneg _) (show |Y + gaussian w g| ≤ 4*t from hg) 2
      rw [sq_abs] at h₁
      change (Y + gaussian w g)^2 + t^2 ≤ (20*t)^2*(Y^2+t^2)
      linarith only [h₁,mul_le_mul_of_nonneg_left hq (sq_nonneg (20*t)),sq_nonneg t]
    · rw [div_le_iff₀ (by positivity)]
      have hp := mul_nonneg ht.le hn
      linarith only [hp,mul_le_mul_of_nonneg_left hq hp]
  · have hp : (0:ℝ) < 1/64 := by norm_num
    have hs := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (gaussian_sq_integrable w) (1/64)
    rw [gaussian_sq_mean] at hs
    apply le_of_mul_le_mul_left _ hp
    refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hp.le).trans (hs.trans ?_)
    · intro g hg
      have h₁ : |Y + gaussian w g| ≤ 4*t := hg
      have h₂ := abs_add_le (Y + gaussian w g) (-(gaussian w g))
      rw [← sub_eq_add_neg,add_sub_cancel_right,abs_neg] at h₂
      have h₃ : 1/8 ≤ |gaussian w g| := by linarith only [hY,h₁,h₂,ht']
      have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) h₃ 2
      rw [sq_abs] at h₄
      change 1/64 ≤ (gaussian w g)^2
      linarith only [h₄]
    · linarith only [mul_le_mul_of_nonneg_right ht₀.le hn,hn]

theorem horizontal_far (V : Rows n r) (v : Fin n → ℝ) (τ : ℝ≥0)
    (ht : 0 < t) (ht' : t < 1/32) (hY : 1/4 ≤ |Y|) :
    (law r).real {g | |Y + v ⬝ᵥ horizontal V τ g| ≤ 4*t} ≤
      10^8*t*quad (cov V) v*(τ:ℝ) := by
  let w (j : Fin r) := Real.sqrt τ*(∑ i, v i*V i j)
  have he (g : Fin r → ℝ) : v ⬝ᵥ horizontal V τ g = gaussian w g := by
    rw [horizontal_dot]
    rw [gaussian,gaussian,mul_sum]
    exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  have hw : (∑ j, w j^2) = (τ:ℝ)*quad (cov V) v := by
    simp only [w,mul_pow,Real.sq_sqrt τ.coe_nonneg,← mul_sum,vector_variance]
  simp only [he]
  exact (gaussian_far w ht ht' hY).trans_eq (by rw [hw]; ring)

namespace Driver
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Driver P) {h m : ℝ}

theorem lower_far (V : Rows n r) (v : Fin n → ℝ)
    (hh : 0 < h) (hhm : h < m) (hm : m ≤ 2) (ht : 0 < t) (ht' : t < 1/32)
    (hY : 1/4 ≤ |Y|) :
    (P.prod (law r)).real {z | |Y + v ⬝ᵥ b.displacement V h m z| ≤ 4*t} ≤
      10^8*t*quad (cov V) v := by
  let E := {z | |Y + v ⬝ᵥ b.displacement V h m z| ≤ 4*t}
  have hE : MeasurableSet E := by
    have hd := b.displacement_meas V h m
    unfold E dotProduct
    exact measurableSet_le (by fun_prop) measurable_const
  let C := 10^8*t*quad (cov V) v
  have hc : 0 ≤ C := by
    unfold C
    rw [← vector_variance]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  have h₁ : h*(m-h) ≤ 1 := by
    linarith only [sq_nonneg (h-1),mul_le_mul_of_nonneg_left hm hh.le]
  change (P.prod (law r)).real E ≤ C
  rw [measureReal_def,Measure.prod_apply hE]
  apply ENNReal.toReal_le_of_le_ofReal hc
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (C*(b.duration h m ω:ℝ)) ∂P := by
      refine lintegral_mono fun ω =>
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr ?_
      exact horizontal_far V v (b.duration h m ω) ht ht' hY
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((b.duration_integrable h (hh.trans hhm)).const_mul C)
        (ae_of_all _ fun ω => mul_nonneg hc (b.duration h m ω).coe_nonneg),
        integral_const_mul,b.duration_mean hh hhm]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hc h₁)

end Driver
end Slicing.Paper.Motion
end
end

@[expose] public section

/-! # §5.1. Integrating the last lower exit over the jump history -/
noncomputable section
namespace Slicing.Paper.Motion
open MeasureTheory Matrix Finset Slicing.Frame Clip
open Slicing.Body (law)
variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {n r t k : ℕ}

namespace Trip
variable {d : LogData n k} {D : Fin n → ℝ} {U : Rows n t}
    {F : Finset (Fin n)} {m h : ℝ} {j : ℕ} {a : History α n r}

theorem integrate_lower (ha : Trip d U D F m μ a h j) (v : Fin n → ℝ)
    (hm : 3/2 ≤ m) (hm' : m ≤ 2) {p : α → ℝ} (hp : Integrable p μ)
    (hp₀ : ∀ ω, 0 ≤ p ω) (hp₁ : ∀ ω, p ω ≤ 1)
    {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hnear : ∀ ω, p ω * Real.sqrt (a.variance U v ω) ≤ c)
    (hfar : ∀ ω, a.variance U v ω ≤ 1/4 → |a.projection D v ω| < 1/2 →
      p ω ≤ B * a.variance U v ω) :
    (∫ ω, p ω ∂μ) ≤ (B+8*c)*(∫ ω, a.variance U v ω ∂μ) +
      1048576*c*(∫ ω, (a.projection D v ω)^2 ∂μ) := by
  have ht := ha.tilted v hm hm' zero_lt_one
  have hn : 0 ≤ ∫ ω, (a.projection D v ω)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hq := dyadic_density ht.mx ht.mr hp hp₀ hp₁ (by positivity) hc
    (ha.rare_prob v hm hm') hnear (by norm_num : (0:ℝ) < 1/2)
  let E := rare (a.projection D v) (a.variance U v) (1/2)
  have hE : MeasurableSet E :=
    (measurableSet_le ht.mr measurable_const).inter (measurableSet_le measurable_const ht.mx.abs)
  have hi := ht.ir.const_mul (B+8*c)
  have hu : ∀ ω, p ω ≤ (B+8*c)*a.variance U v ω + E.indicator p ω := by
    intro ω
    have hr : 0 ≤ a.variance U v ω :=
      quad_nn ((factor_psd U).add (factor_psd (a.V ω))) _
    by_cases he : ω ∈ E
    · rw [Set.indicator_of_mem he]
      exact le_add_of_nonneg_left (by positivity)
    rw [Set.indicator_of_notMem he,add_zero]
    by_cases hw : a.variance U v ω ≤ 1/4
    · have hs : |a.projection D v ω| < 1/2 :=
        lt_of_not_ge fun h => he ⟨by linarith only [hw],h⟩
      exact (hfar ω hw hs).trans (mul_le_mul_of_nonneg_right (by linarith) hr)
    have hc' := Real.sqrt_le_sqrt (show (1/2:ℝ)^2 ≤ a.variance U v ω by linarith)
    rw [Real.sqrt_sq (by norm_num)] at hc'
    linarith only [mul_le_mul_of_nonneg_left hc' (hp₀ ω),hnear ω,
      mul_le_mul_of_nonneg_left (not_le.mp hw).le hc.le,mul_nonneg hB hr]
  refine (integral_mono hp (hi.add (hp.indicator hE)) hu).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi (hp.indicator hE),integral_const_mul]
  exact add_le_add le_rfl (hq.trans_eq (by ring))

end Trip
end Slicing.Paper.Motion
end
end
