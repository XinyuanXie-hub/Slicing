module

public import Slicing.PaperOutgoingPayThreshold
public import Slicing.PaperGaussianDisplaceNumeric

@[expose] public section

/-! # §7. The terminal correction residual as a normalized list -/
noncomputable section
namespace Slicing.Paper.Correction
open Matrix Finset Slicing.Manuscript.MatrixDrop
variable {N n m k J t : ℕ}

namespace Frozen
variable (f : Frozen k m n J) (u : ℝ)

def terminalList (j : Fin k) := u⁻¹ • (f.A J j ᵥ* R (f.base J))

theorem terminal_energy (i : Fin n) :
    (∑ j, (f.terminalList u j i)^2) = (f.rowStage J).residual i / u^2 := by
  rw [residual_eq]
  change _ = normSq (f.A J *ᵥ (R (f.base J)).col i) / u^2
  simp only [normSq,dotProduct,mulVec,← Finset.mul_sum,terminalList,Pi.smul_apply,smul_eq_mul,
    vecMul,Matrix.col,transpose_apply,mul_pow,inv_pow,← sq,div_eq_inv_mul]

theorem terminal_cap (i : Fin n) :
    (∑ j, (f.terminalList u j i)^2) ≤ f.tests u i := by
  have h (s : Stage k n) : 0 ≤ s.residual i := (residual_eq s i).symm ▸ normSq_nn _
  rw [terminal_energy,tests]
  exact (single_le_sum (f := fun l => (f.rowStage l).residual i / u^2)
    (fun _ _ => div_nonneg (h _) (sq_nonneg _)) (mem_range.mpr (Nat.lt_succ_self J))).trans
      (le_add_of_nonneg_left (add_nonneg (f.test_nn _) (div_nonneg (h _) (sq_nonneg _))))

theorem terminal_face (e : Fin t ↪ Fin n)
    (hz : ∀ i ∉ Set.range e, f.absent i) (j : Fin k) (i : Fin t) :
    f.terminalList u j (e i) = (f.face e).terminalList u j i := by
  have hh : R (f.base J) * inclusion e = inclusion e * R ((f.face e).base J) :=
    R_face e (f.base_psd J) (fun l hl p => (f.absent_base l (hz l hl) J p).1)
  have hd : f.A J * inclusion e = (f.face e).A J := by
    ext l a
    rw [mul_embedding]
    rfl
  change u⁻¹ * (f.A J * R (f.base J)) j (e i) =
    u⁻¹ * ((f.face e).A J * R ((f.face e).base J)) j i
  rw [← mul_embedding (f.A J * R (f.base J)) e j i,Matrix.mul_assoc,hh,← Matrix.mul_assoc,hd]

theorem terminal_zero (i : Fin n) (hi : f.absent i) (j : Fin k) :
    f.terminalList u j i = 0 := by
  have he : ∀ l, R (f.base J) l i = if l = i then 1 else 0 :=
    R_omitted (f.base_psd J) i (fun l => (f.absent_base i hi J l).2)
  simp [terminalList,vecMul,dotProduct,he,hi.2]

end Frozen

namespace Dyadic
variable {o : OrderData N n k} {D : ℝ} (d : Dyadic o) (hD : 1 < D)

/-- Restrict the terminal test on the halted face to the original coordinate type. -/
theorem terminal_columns (K F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card)
    (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (p : ColumnTest F₁.card)
    (ht : ∀ i, ((d.beforeFace hD F₁).face e).tests (eta N D/L N^2) i + p.score e i ≤ 1)
    (i : Fin n) :
    (∑ j, (((d.paddedChain hD K).freeze D).terminalList (eta N D/L N^2) j i)^2) ≤ 1 := by
  let v := e.trans (F₁.orderEmbOfFin rfl).toEmbedding
  let f := (d.paddedChain hD K).freeze D
  have hK (i : Fin n) : i ∈ K ↔ i ∈ Set.range v := by
    simp only [hk,mem_map,mem_univ,true_and,Set.mem_range,v]
  have hz (i) (hi : i ∉ Set.range v) : f.absent i :=
    d.padded_absent hD K i (mt (hK i).mp hi)
  change (∑ j, (f.terminalList (eta N D/L N^2) j i)^2) ≤ 1
  by_cases hi : i ∈ Set.range v
  · obtain ⟨a,rfl⟩ := hi
    simp_rw [f.terminal_face (eta N D/L N^2) v hz]
    rw [d.padded_face hD v K (fun i => (hK _).mpr ⟨i,rfl⟩)]
    exact (((d.beforeFace hD F₁).face e).terminal_cap _ a).trans
      ((le_add_of_nonneg_right (p.nn e a)).trans (ht a))
  simp [f.terminal_zero (eta N D/L N^2) i (hz i hi)]

theorem terminal_row {ι : Type*} {s : MaxInput N n k ι} {K : Finset (Fin n)}
    (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)
    (hA : (d.chain hD incl A₀).A = o.restrict K) (ha : o.Agrees K s)
    {j : Fin k} (hj : j ∈ o.Bplus) (ho : j ∈ s.q.ordinary) :
    s.rows.c j ᵥ* LateSign.terminal (d.chain hD incl A₀) D =
      (eta N D/L N^2) •
        ((d.chain hD incl A₀).freeze D).terminalList (eta N D/L N^2) j := by
  have hη := eta_pos (by linarith only [o.ht] : 1 < T N) hD
  have hL := o.lp
  have he : ((d.chain hD incl A₀).freeze D).A d.last j = s.rows.c j := by
    change mask (d.chain hD incl A₀).A (d.cumulative d.last) j = _
    funext i
    simp only [d.cumulative_last,hA,mask,of_apply,hj,ite_true,ha j (mem_filter.mp hj).1 ho]
  rw [Frozen.terminalList,smul_inv_smul₀ (by positivity),he]
  rfl

end Dyadic
end Slicing.Paper.Correction
end
end

@[expose] public section

/-! # §§9–10. Deriving the counts before formation of the outgoing test

The zero test supplies blocks for the fixed correction, hence (61).
For the actual outgoing test use the variable lift, retaining the same
signs and the same fixed correction. -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Lift OrderData Reserved Slicing.Manuscript.MatrixDrop
open LiftEnergy (falling pairedLift matchedPair Stacked)
open Slicing.Body (signingConstant)
variable {N n m k : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {C μ B D δ θ A ε₁ K₀ : ℝ} {I K : Finset (Fin n)}
  {r : Proposal s.q s.rows} {d : LogData n k} {z : RowWidths N}
  (l : Correction.Dyadic o) (hD : 1 < D) (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)
  {q : Setup ((l.chain hD incl A₀).freeze D) l.group
    ((l.chain hD incl A₀).fixed D (falling w r)) w I C μ}
  {input : Reserved.Data (system q) r} (c : input.Choice)
  {P : Height.Params s.data}

theorem before_counts (hc : Stacked q B) (hy : c.beforeTests D B K)
    (hf : falling w r ⊆ o.recent)
    (hAK : (l.chain hD incl A₀).A = o.restrict K) (ha : o.Agrees K s)
    (hl : 180*signingConstant*Real.sqrt (2*(B+16)) ≤ L N)
    (hδ : tolerance N ≤ δ) (hz : z.D = D)
    (h : (c.parts (terminal (l.chain hD incl A₀) D *ᵥ c.ξ)).Ready o z A θ δ ε₁ K₀) :
    c.signing.FallInput (c.parts (terminal (l.chain hD incl A₀) D *ᵥ c.ξ)) o D A θ δ ∧
    c.signing.Estimates o z ε₁ K₀ (65*A) ∧
    c.signing.edNext ≤ ε₁*c.signing.X + s.dFail w o D (65*A) ∧
    c.signing.eNext ≤ 2*c.signing.X + s.dFail w o D (65*A) := by
  obtain ⟨t,_⟩ := s.d.zero_test
  obtain ⟨y,y',ht,_⟩ := hy s.d t
  have hI := (dyadic_count l hD incl A₀ q (budget_of_coord o hl)).trans hδ
  have hh := h (dyadic_blocks l hD incl A₀ c hc.scalar ht hf hAK ha) hI
  rw [hz] at hh
  exact hh

theorem select_with_estimates (hc : Stacked q B) (hy : c.beforeTests D B K)
    (hf : falling w r ⊆ o.recent)
    (hAK : (l.chain hD incl A₀).A = o.restrict K) (ha : o.Agrees K s)
    (hl : 180*signingConstant*Real.sqrt (2*(B+16)) ≤ L N)
    (hδ : tolerance N ≤ δ) (hz : z.D = D)
    (h : (c.parts (terminal (l.chain hD incl A₀) D *ᵥ c.ξ)).Ready o z A θ δ ε₁ K₀)
    (htail : TailLists input (terminal (l.chain hD incl A₀) D) (tolerance N))
    (hs : c.signing.Scales P d) :
    c.signing.Estimates o z ε₁ K₀ (65*A) ∧
    c.signing.edNext ≤ ε₁*c.signing.X + s.dFail w o D (65*A) ∧
    c.signing.eNext ≤ 2*c.signing.X + s.dFail w o D (65*A) ∧
    ∃ F : Signing.Selection (hs.withLinear o ∅ c.Yb),
      ∀ (t : (c.result d).Test) (ht : t.Free c.signing.J),
        c.matched D B K t (F t ht).Y ∧
        c.signing.FallBounds (c.parts (terminal (l.chain hD incl A₀) D *ᵥ c.ξ))
          o D (65*A) θ δ (F t ht).Y ∧
        (∀ j ∈ o.Bplus ∩ s.nonfalls w, 1/4 < |(c.signing.test64 t j).1| →
          |c.signing.fallResidual c.ζ (F t ht).Y j| ≤ 3*tolerance N) := by
  obtain ⟨hi,hc₀,hc₁,hc₂⟩ := before_counts l hD incl A₀ c hc hy hf hAK ha hl hδ hz h
  obtain ⟨F,hF⟩ := c.select hy hs
  refine ⟨hc₀,hc₁,hc₂,F,fun t ht => ⟨hF t ht,?_⟩⟩
  exact selected l hD incl A₀ c hc (hF t ht) hf hAK ha hl hδ htail hi

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §9.1. Projecting the signs and their estimates onto the original blocks -/
noncomputable section
namespace Slicing.Paper.Reserved.Data.Choice
open Matrix Finset
variable {N n k b b' : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)} {r : Proposal s.q s.rows}
  {q : System w o J C μ b} {q' : System w o J C μ b'}
  {p : Data q r} {p' : Data q' r} (c : p.Choice) (c' : p'.Choice)
  {u v : Signing s w r} {a : u.FallParts} {a' : v.FallParts}

private theorem signing_ext (hi : u.incoming = v.incoming) (hj : u.J = v.J)
    (he : u.ε = v.ε) (hs : u.stopped = v.stopped) (hr : u.reserve = v.reserve)
    (h₀ : u.earlier = v.earlier) (h₁ : u.last = v.last) :
    u = v := by
  cases u
  cases v
  simp_all only

private theorem parts_ext (h : u = v) (hx : a.ξ = a'.ξ) (hz : a.ζ = a'.ζ)
    (hg : a.G = a'.G) (ht : a.endξ = a'.endξ) (hG : a.G₀ζ = a'.G₀ζ)
    (hy : a.Yb = a'.Yb) : HEq a a' := by
  subst v
  apply heq_of_eq
  cases a
  cases a'
  simp_all only

theorem project_ready {E : Matrix (Fin n) (Fin n) ℝ} {z : RowWidths N}
    {A θ δ ε₁ K : ℝ}
    (h : (c.parts (E *ᵥ c.ξ)).Ready o z A θ δ ε₁ K)
    (hi : p.incoming = p'.incoming) (he : c.ε = c'.ε)
    (hs : p.H = p'.H) (hr : p.d = p'.d) (h₀ : c.earlier = c'.earlier)
    (hx : c.ξ = c'.ξ) (hz : c.ζ = c'.ζ) (hg : c.G = c'.G)
    (hG : p.G₀ = p'.G₀) (hy : c.Yb = c'.Yb) :
    (c'.parts (E *ᵥ c'.ξ)).Ready o z A θ δ ε₁ K := by
  have hh : c.last = c'.last := by rw [last,last,h₀,he,hy]
  have hsign : c.signing = c'.signing :=
    signing_ext hi rfl he hs (congrArg (fun d j => d j/(L N)^40) hr) h₀ hh
  intro Y I ε B hI
  exact h.transfer hsign (parts_ext (a' := c'.parts (E *ᵥ c'.ξ)) hsign hx hz hg (congrArg (E *ᵥ ·) hx)
    (by change p.G₀ *ᵥ c.ζ = p'.G₀ *ᵥ c'.ζ; rw [hG,hz]) hy) B hI

end Slicing.Paper.Reserved.Data.Choice
end
end

@[expose] public section

/-! # §10. The fixed part of the shift in (63) -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix OrderData Correction
open LiftEnergy (falling includesTest first_sign second_sign fixed_pointwise)
open Slicing.Body (signingConstant)
open scoped Classical
variable {N n m k J : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {C μ D : ℝ} {I K : Finset (Fin n)}
  {r : Proposal s.q s.rows} {b : Chain o m J} {g : ℕ → o.Component}
  {q : Setup (b.freeze D) g (b.fixed D (falling w r)) w I C μ}
  {input : Reserved.Data (system q) r} (c : input.Choice)

private theorem thin_scale (hD : 1 < D) {j : Fin k} (hj : j ∉ o.B) :
    o.uSq D j ≤ 1/L N := by
  have hh : j ∉ o.heavy := fun h => hj (mem_filter.mp h).1
  have hm : j ∉ o.middle := fun h => hj (mem_filter.mp h).1
  have ht : 1 < T N := by linarith only [o.ht]
  have hsl := slack_gt_one ht hD
  have hη : eta N D ≤ 1 :=
    div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le
      (Real.one_le_sqrt.mpr ht.le) hsl.le)
  have he : 0 ≤ eta N D := by unfold eta; positivity
  simp only [uSq,ite_eq_right hh,ite_eq_right hm,ite_eq_right hj]
  exact mul_le_of_le_one_left (div_nonneg zero_le_one o.lp.le) (pow_le_one₀ he hη)

theorem fixed_shift (hD : 1 < D) (hb : includesTest input) (hl : s.late = true)
    (hAK : b.A = o.restrict K) (ha : o.Agrees K s)
    (hsize : 25600 * signingConstant^2 ≤ L N * s.c₁^2) :
    ∀ j ∈ c.signing.linearRows o ∅, |c.signing.fixedShift o c.Yb j / w.g j| ≤ 1/4 := by
  intro j hj
  rw [Signing.fixedShift]
  split
  next h =>
    rw [Signing.linearRows_late _ _ _ hl] at hj
    have hnf := (mem_inter.mp (mem_sdiff.mp hj).1).2
    have h₀ := q.hr.constants.1
    have h₁ := MaxInput.nonfall_gap w q.hr hnf
    have h₂ := (mem_filter.mp hnf).1
    have he : b.A j = s.rows.c j := by rw [hAK,ha j (mem_filter.mp h.2).1 h₂]
    have hpoint : ∀ j, (((b.freeze D).D *ᵥ c.Yb) j)^2 ≤ 400*signingConstant^2 := by
      rw [← fixedPair_sum c]
      exact ((first_sign c hb).fixed_pair (second_sign c hb)).1
    have hp := fixed_pointwise o (b.freeze D) hD (b.scaled D) (fun j _ => hpoint j) j h.2
    rw [he] at hp
    have hq : |s.rows.c j ⬝ᵥ c.Yb| ≤ s.c₁/8 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs]
      refine hp.trans ((mul_le_mul_of_nonneg_left (thin_scale hD (mem_sdiff.mp hj).2)
        (by positivity)).trans ?_)
      rw [← mul_div_assoc,div_le_iff₀ o.lp]
      linarith only [hsize]
    rw [← MaxInput.test_ratio w q.hr h₂,abs_div,div_le_iff₀ (by linarith only [h₀,h₁])]
    exact hq.trans (by linarith only [h₁])
  · norm_num

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §9.1. The corrected signing after omitting the extra chain columns -/
noncomputable section
namespace Slicing.Paper.Reserved.Data.Choice
open Matrix Finset Lift LateSign Slicing.Manuscript.MatrixDrop
variable {N n k m J d : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {g : ℕ → o.Component}
  {I : Finset (Fin n)} {C μ : ℝ} {f : Correction.Frozen k m n J}
  {p : ℕ → Submodule ℝ (X (n+k))} {z : Slots g J d}
  {q : Setup f g p w I C μ} {H : Rows d n}
  {ht : ∀ i ∈ I, f.test i + Slicing.Manuscript.MatrixDrop.normSq (H.col i) ≤ 1}
  {r : Proposal s.q s.rows} {u : Data (z.system q H ht) r}
  (c : u.Choice) (hc : z.Compatible q)

theorem base_ready {E : Matrix (Fin n) (Fin n) ℝ} {b : RowWidths N} {A θ δ ε₁ K : ℝ}
    (h : (c.parts (E *ᵥ c.ξ)).Ready o b A θ δ ε₁ K) :
    ((c.base hc).parts (E *ᵥ (c.base hc).ξ)).Ready o b A θ δ ε₁ K := by
  intro Y I ε B hI
  exact c.project_ready (c.base hc) h rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (c.base_fixed hc).symm B hI

end Slicing.Paper.Reserved.Data.Choice
end
end

@[expose] public section

/-! # §9.1. The Gaussian test on all ordinary rows -/
noncomputable section
namespace Slicing.Paper.LateSign
open Matrix Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {C μ : ℝ}

def ordinaryGaussian (s : MaxInput N n k ι) (j : Fin k) :=
  (6*tolerance N)⁻¹ • s.rows.c j

theorem tolerance_pos (h : 0 < L N) : 0 < tolerance N := Real.rpow_pos_of_pos h _

theorem gaussian_row (s : MaxInput N n k ι) (j : Fin k) :
    s.rows.c j = (6*tolerance N) • ordinaryGaussian s j := by
  have ht := tolerance_pos (zero_lt_one.trans_le s.q.hl)
  rw [ordinaryGaussian,smul_inv_smul₀ (by positivity)]

private theorem ordinary_length (hr : s.q.Rows s.rows s.c₁ C μ) (hl : s.late = true)
    {j : Fin k} (hj : j ∈ s.q.ordinary) :
    (∑ i, (s.rows.c j i)^2) ≤ C*(15*s.q.p*s.q.mStar) := by
  obtain ⟨a,ha,hj⟩ := mem_biUnion.mp hj
  have hw := s.q.weight_pos _ ha
  have hc := hr.constants.2
  have hsum := s.q.total_weights (s.q.eligible_late (s.late_iff.mp hl) ▸
    Subset.rfl : s.q.I ⊆ s.q.eligible)
  have hb := (single_le_sum (f:=s.q.w) (fun i hi => (s.q.weight_pos i hi).le) ha).trans hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hc.le)
  have h := (single_le_sum (f := fun a => (∑ i, s.rows.c a i*s.rows.c j i)^2)
    (fun _ _ => sq_nonneg _) hj).trans ((hr.eq1 _ ha).matrix (s.rows.c j))
  simp_rw [← sq] at h
  by_cases hn : 0 < ∑ i, (s.rows.c j i)^2
  · rw [sq] at h
    exact le_of_mul_le_mul_right h hn
  exact (le_of_not_gt hn).trans (mul_nonneg hc.le hw.le)

theorem gaussian_bound (hr : s.q.Rows s.rows s.c₁ C μ) (hl : s.late = true)
    (hsize : 60*C*s.q.mStar ≤ L N^(7/5:ℝ))
    (I : Finset (Fin n)) {j : Fin k} (hj : j ∈ s.q.ordinary) :
    (RowWidths.σ N s.d.p)^2 * (∑ i ∈ I, (ordinaryGaussian s j i)^2) ≤ 1/(144*L N) := by
  have hL := zero_lt_one.trans_le s.q.hl
  have hp := s.q.pp
  have ht := tolerance_pos hL
  have he : L N^(7/5:ℝ) = (tolerance N)^2 * L N^5 := by
    rw [tolerance,← Real.rpow_mul_natCast hL.le,
      ← Real.rpow_natCast (L N) 5,← Real.rpow_add hL]
    norm_num
  rw [he] at hsize
  simp only [ordinaryGaussian,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
  have hs := (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (f:=fun i => (s.rows.c j i)^2) (fun _ _ _ => sq_nonneg _)).trans (ordinary_length hr hl hj)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
    (sq_nonneg _)).trans ?_
  rw [RowWidths.σ,s.hp,div_pow,Real.sq_sqrt hp.le]
  field_simp
  linarith only [hsize]

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §9.1. A common list for the correction endpoint and all ordinary Gaussian shifts -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Correction
open scoped Classical
open Slicing.Body (signingConstant signingConstant_pos)
variable {N n m k b : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {C μ D : ℝ} {I K : Finset (Fin n)}
  {r : Proposal s.q s.rows} {q : Reserved.System w o I C μ b}
  {input : Reserved.Data q r} (d : Dyadic o) (hD : 1 < D)
  (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)

include hD in
theorem terminal_tolerance (hT : 1 < T N) (hL : 1 ≤ L N)
    (hC : 4*signingConstant ≤ L N^(1/5:ℝ)) :
    |eta N D/L N^2| *(4*signingConstant) ≤ tolerance N := by
  have hl := zero_lt_one.trans_le hL
  have hp := eta_pos hT hD
  have hsign := signingConstant_pos
  have hη : eta N D ≤ 1 :=
    div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le
      (Real.one_le_sqrt.mpr hT.le) (slack_gt_one hT hD).le)
  rw [abs_of_pos (by positivity)]
  refine (mul_le_mul (div_le_div_of_nonneg_right hη (sq_nonneg _))
    hC (by positivity) (by positivity)).trans_eq ?_
  rw [tolerance,one_div,← Real.rpow_natCast (L N) 2,← Real.rpow_neg hl.le,
    ← Real.rpow_add hl]
  norm_num

/-- The data stored before both signings. -/
structure OrdinaryLists (input : Reserved.Data q r) : Prop where
  last : ∀ j, ∃ i, ((d.chain hD incl A₀).freeze D).terminalList (eta N D/L N^2) j = input.B i
  shift : ∀ j ∈ s.q.ordinary, input.U j = ordinaryGaussian s j

theorem OrdinaryLists.terminalR (h : OrdinaryLists d hD incl A₀ input)
    (hA : (d.chain hD incl A₀).A = o.restrict K) (ha : o.Agrees K s)
    {j : Fin k} (hj : j ∈ o.Bplus) (ho : j ∈ s.q.ordinary) :
    ∃ i, s.rows.c j ᵥ* terminal (d.chain hD incl A₀) D = (eta N D/L N^2) • input.B i := by
  obtain ⟨i,hi⟩ := h.last j
  exact ⟨i, (d.terminal_row hD incl A₀ hA ha hj ho).trans (congrArg _ hi)⟩

theorem OrdinaryLists.tails (h : OrdinaryLists d hD incl A₀ input)
    (hA : (d.chain hD incl A₀).A = o.restrict K) (ha : o.Agrees K s)
    (hC : 4*signingConstant ≤ L N^(1/5:ℝ)) :
    TailLists input (terminal (d.chain hD incl A₀) D) (tolerance N) := by
  constructor
  · intro j hj
    obtain ⟨hb,hn⟩ := mem_inter.mp hj
    obtain ⟨i,hi⟩ := h.terminalR d hD incl A₀ hA ha hb (mem_filter.mp hn).1
    exact ⟨i,_,hi,terminal_tolerance hD (by linarith only [o.ht]) o.hl hC⟩
  · intro j hj
    have ht := tolerance_pos o.lp
    refine ⟨6*tolerance N,?_,(abs_of_pos (by positivity)).le⟩
    rw [h.shift j (mem_filter.mp (mem_inter.mp hj).2).1]
    exact gaussian_row s j

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §§7 and 9.1. The actual first-space row lists on the halted face -/
noncomputable section
namespace Slicing.Paper.Correction.Frozen
open Finset Matrix Slicing.Manuscript.MatrixDrop
open LiftEnergy (testRows firstTest testCol)
variable {n m k J t l : ℕ} (f : Frozen k m n J) (u : ℝ)
  (p : ℕ → Submodule ℝ (Lift.X (n+k)))

/-- The fixed correction, raw D and correction endpoint, followed by the
remaining first-space lists from the simultaneous deletion test. -/
def firstRows (W : Fin l → Fin n → ℝ) :=
  Fin.append (testRows f p) (Fin.append (fun j => f.D j) (Fin.append (f.terminalList u) W))

theorem first_energy (i : Fin n) :
    (∑ j, (testRows f p j i)^2) + (∑ j, (f.D j i)^2) ≤ f.test i := by
  have hh : normSq (testCol f p i) ≤
      21 * ∑ j ∈ range (J+1), normSq ((f.columns j).col i) :=
    f.combined_column i (fun j => proj (p j)) (fun j _ => proj_le _)
  have hn := normSq_nn (testCol f p i)
  have hd := f.column_test i
  simp only [normSq,dotProduct,← sq,Matrix.col,transpose_apply] at hh hn hd
  simp only [testRows,firstTest,div_pow,← sum_div]
  linarith only [hh,hn,hd]

theorem terminal_combined (i : Fin n) :
    f.test i + (∑ j, (f.terminalList u j i)^2) ≤ f.tests u i := by
  have h (s : Stage k n) : 0 ≤ s.residual i := (residual_eq s i).symm ▸ normSq_nn _
  rw [terminal_energy,tests]
  exact add_le_add (le_add_of_nonneg_right (div_nonneg (h _) (sq_nonneg _)))
    (single_le_sum (f := fun l => (f.rowStage l).residual i / u^2)
      (fun _ _ => div_nonneg (h _) (sq_nonneg _)) (mem_range.mpr (Nat.lt_succ_self J)))

theorem first_cap (W : Fin l → Fin n → ℝ) (e : Fin t ↪ Fin n)
    (hz : ∀ i ∉ Set.range e, f.absent i) (i : Fin t) :
    (∑ j, (f.firstRows u p W j (e i))^2) ≤
      (f.face e).tests u i + ∑ j, (W j (e i))^2 := by
  simp only [firstRows,Fin.sum_univ_add,Fin.append_left,Fin.append_right,← add_assoc]
  refine add_le_add (le_trans (add_le_add (f.first_energy p _) le_rfl) ?_) le_rfl
  simp_rw [f.face_test e hz i,f.terminal_face u e hz]
  exact (f.face e).terminal_combined u i

end Slicing.Paper.Correction.Frozen
end
end

@[expose] public section

/-! # §7. Combining all first-space tests on the halted face -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix Slicing.Manuscript.MatrixDrop OrderData ColumnTest
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N n k t : ℕ} {o : OrderData N n k} {D : ℝ}
  (d : Dyadic o) (hD : 1 < D) (K : Finset (Fin n)) (final : Bool)
  (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card) (old : Finset (Fin k))

def endStack : Rows (size n k (o.terminalStage+1)) n :=
  stack (d.ambient hD K final) (terminal o K) (eta N D/L N^2)

def rawList (o : OrderData N n k) (K : Finset (Fin n)) (S : Finset (Fin k))
    (u : ℝ) (j : Fin k) : Fin n → ℝ :=
  if j ∈ S then u⁻¹ • (o.restrict K j) else 0

def extraRows :=
  Fin.append (fun a => d.endStack hD K final a)
    (Fin.append (rawList o K (o.recent \ o.C) (width N D))
      (rawList o K old (oldWidth N)))

theorem raw_score (S : Finset (Fin k)) (u : ℝ)
    (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (i : Fin t) :
    (∑ j, (rawList o K S u j (F₁.orderEmbOfFin rfl (e i)))^2) =
      (total S (fun j => raw (unscaled o F₁ j) u)).score e i := by
  have hi : F₁.orderEmbOfFin rfl (e i) ∈ K := by
    rw [hk]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  simp only [rawList,ite_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,OrderData.restrict,
    ite_eq_left hi,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),← sum_filter,filter_mem_eq_inter,
    univ_inter,total,raw,mul_pow,inv_pow,div_eq_inv_mul,unscaled]

theorem end_score
    (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding)) (i : Fin t) :
    (∑ a, (d.endStack hD K final a (F₁.orderEmbOfFin rfl (e i)))^2) =
      (pair (d.chains hD F₁ final) (terminalRows o F₁) (eta N D/L N^2)).score e i := by
  let v := e.trans (F₁.orderEmbOfFin rfl).toEmbedding
  let u := eta N D/L N^2
  have ha := (d.ambient_support hD K final u v hk).on i
  rw [pair_stack,pair_stack,show (fun b => subchain (d.ambient hD K final b) v) =
    (fun b => subchain (d.chains hD F₁ final b) e) from
    funext (d.ambient_subchain hD K final F₁ e hk),terminal_submatrix K F₁ e o hk] at ha
  rw [pair_stack]
  exact ha

theorem extra_cap
    (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding)) (i : Fin t) :
    (∑ a, (d.extraRows hD K final old a (F₁.orderEmbOfFin rfl (e i)))^2) ≤
      (d.more hD F₁ final old).score e i := by
  simp only [extraRows,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  rw [d.end_score hD K final F₁ e hk i,raw_score K F₁ e _ _ hk i,raw_score K F₁ e _ _ hk i]
  exact add_le_add le_rfl (le_add_of_nonneg_right
    ((total o.B (fun j => moving (unscaled o F₁ j) o.lp o.pp (eta N D))).nn e i))

def allRows (p : ℕ → Submodule ℝ (Lift.X (n+k))) :=
  ((d.paddedChain hD K).freeze D).firstRows (eta N D/L N^2) p (d.extraRows hD K final old)

theorem all_cap (p : ℕ → Submodule ℝ (Lift.X (n+k)))
    (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace hD F₁).face e).tests (eta N D/L N^2) i +
      (d.more hD F₁ final old).score e i ≤ 1) (i : Fin n) (hi : i ∈ K) :
    (∑ j, (d.allRows hD K final old p j i)^2) ≤ 1 := by
  let v := e.trans (F₁.orderEmbOfFin rfl).toEmbedding
  let f := (d.paddedChain hD K).freeze D
  have hK (i) : i ∈ K ↔ i ∈ Set.range v := by
    simp only [hk,mem_map,mem_univ,true_and,Set.mem_range,v]
  have hz (i) (hi : i ∉ Set.range v) : f.absent i :=
    d.padded_absent hD K i (mt (hK i).mp hi)
  obtain ⟨a,rfl⟩ := (hK i).mp hi
  refine (f.first_cap _ p (d.extraRows hD K final old) v hz a).trans ?_
  rw [d.padded_face hD v K (fun j => (hK _).mpr ⟨j,rfl⟩)]
  exact (add_le_add le_rfl (d.extra_cap hD K final F₁ e old hk a)).trans (hall a)

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§7 and 9.1. The four reserved vectors in (53) -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix Slicing.Manuscript.MatrixDrop OrderData ColumnTest
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N n k t : ℕ} {o : OrderData N n k} {D : ℝ}
  (d : Dyadic o) (hD : 1 < D) (K : Finset (Fin n)) (final : Bool)
  (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card) (old : Finset (Fin k))

def recentList (j : Fin k) :=
  if j ∈ o.C then ((d.paddedChain hD K).freeze D).D j
  else rawList o K (o.recent \ o.C) (width N D) j

def moveScale (o : OrderData N n k) (K : Finset (Fin n)) (D : ℝ) (j : Fin k) :=
  eta N D * Real.sqrt (1/L N + (∑ i ∈ K, (o.c j i)^2)/o.p)

def moveList (o : OrderData N n k) (K : Finset (Fin n)) (D : ℝ) (j : Fin k) :=
  if j ∈ o.B then (moveScale o K D j)⁻¹ • o.restrict K j else 0

def endList (b : Fin 2) (j : Fin k) :=
  d.endStack hD K final (pack n k _ (b,Sum.inr j))

def four :=
  ![d.recentList hD K, rawList o K old (oldWidth N), moveList o K D, d.endList hD K final 0]

theorem move_score
    (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding)) (i : Fin t) :
    (∑ j, (moveList o K D j (F₁.orderEmbOfFin rfl (e i)))^2) =
      (total o.B (fun j => moving (unscaled o F₁ j) o.lp o.pp (eta N D))).score e i := by
  have hi : F₁.orderEmbOfFin rfl (e i) ∈ K := by
    rw [hk]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  simp only [moveList,ite_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,OrderData.restrict,
    ite_eq_left hi,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),← sum_filter,filter_mem_eq_inter,
    univ_inter,total,moving,mul_pow,inv_pow]
  refine sum_congr rfl fun j _ => ?_
  have hm : (∑ i ∈ K, (o.c j i)^2) = mass (unscaled o F₁ j) e := by
    rw [hk,sum_map]; rfl
  rw [moveScale,mul_pow,hm,Real.sq_sqrt]
  · rw [mul_inv,div_eq_inv_mul _ (eta N D ^ 2),div_eq_inv_mul]
    simp only [unscaled,mul_assoc,div_eq_inv_mul]
  have h₁ := o.lp
  have h₂ := o.pp
  have h₃ := mass_nn (unscaled o F₁ j) e
  positivity

theorem end_le (b : Fin 2) (i : Fin n) :
    (∑ j, (d.endList hD K final b j i)^2) ≤ ∑ j, (d.endStack hD K final j i)^2 := by
  let f : Fin k ↪ Fin (size n k (o.terminalStage+1)) :=
    ⟨fun j => pack n k _ (b,Sum.inr j),by
      intro a b he
      exact Sum.inr.inj (Prod.mk.inj ((pack _ _ _).injective he)).2⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun a => (d.endStack hD K final a i)^2)
    (subset_univ (univ.map f)) (fun _ _ _ => sq_nonneg _)
  rw [sum_map] at h
  exact h

theorem recent_le (i : Fin n) :
    (∑ j, (d.recentList hD K j i)^2) ≤
      (∑ j, (((d.paddedChain hD K).freeze D).D j i)^2) +
      (∑ j, (rawList o K (o.recent \ o.C) (width N D) j i)^2) := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [recentList]
  split
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

private theorem remove_two {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : a+(b+(c+(d+(e+f)))) ≤ 1) : b+e ≤ 1 ∧ f ≤ 1 ∧ d ≤ 1 := by
  constructor
  · linarith
  constructor <;> linarith

theorem four_cap
    (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace hD F₁).face e).tests (eta N D/L N^2) i +
      (d.more hD F₁ final old).score e i ≤ 1)
    (r : Fin 4) (i : Fin n) (hi : i ∈ K) :
    (∑ j, (d.four hD K final old r j i)^2) ≤ 1 := by
  have h := d.all_cap hD K final F₁ e old 0 hk hall i hi
  simp only [allRows,Frozen.firstRows,extraRows,Fin.sum_univ_add,
    Fin.append_left,Fin.append_right] at h
  have h' := remove_two (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) h
  fin_cases r
  · exact (d.recent_le hD K i).trans h'.1
  · exact h'.2.1
  · obtain ⟨a,_,rfl⟩ := mem_map.mp (hk ▸ hi)
    have h₁ := hall a
    have h₂ := ((d.beforeFace hD F₁).face e).test_nn a
    have h₃ := ((d.beforeFace hD F₁).face e).test_le (eta N D/L N^2) a
    have h₄ := (pair (d.chains hD F₁ final) (terminalRows o F₁) (eta N D/L N^2)).nn e a
    have h₅ := ((total (o.recent \ o.C) (fun j => raw (unscaled o F₁ j) (width N D))).join
      (total old (fun j => raw (unscaled o F₁ j) (oldWidth N)))).nn e a
    exact (move_score (o:=o) (D:=D) K F₁ e hk a).trans_le
      ((le_add_of_nonneg_left h₅).trans ((le_add_of_nonneg_left h₄).trans
        ((le_add_of_nonneg_left (h₂.trans h₃)).trans h₁)))
  · exact (d.end_le hD K final 0 i).trans h'.2.2

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§7 and 9.1. Reading back the original rows from the normalized lists -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix Slicing.Manuscript.MatrixDrop OrderData
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N n k : ℕ} {o : OrderData N n k} {D : ℝ}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  (d : Dyadic o) (hD : 1 < D) (K : Finset (Fin n)) (final : Bool)
  (old : Finset (Fin k)) (p : ℕ → Submodule ℝ (Lift.X (n+k))) {j : Fin k}

theorem all_fixed (j : Fin k) : ∃ i, LiftEnergy.testRows ((d.paddedChain hD K).freeze D) p j =
    d.allRows hD K final old p i :=
  ⟨Fin.castAdd _ j,by simp only [allRows,Frozen.firstRows,Fin.append_left]⟩

theorem all_terminal (j : Fin k) : ∃ i, ((d.paddedChain hD K).freeze D).terminalList
    (eta N D / L N^2) j = d.allRows hD K final old p i :=
  ⟨Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ j)),by
    simp only [allRows,Frozen.firstRows,Fin.append_left,Fin.append_right]⟩

theorem all_extra (j) : ∃ i, d.extraRows hD K final old j = d.allRows hD K final old p i :=
  ⟨Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ j)),by
    simp only [allRows,Frozen.firstRows,Fin.append_right]⟩

theorem all_recent (j : Fin k) : ∃ i, d.recentList hD K j = d.allRows hD K final old p i := by
  rw [recentList]
  split
  · refine ⟨Fin.natAdd k (Fin.castAdd _ j),?_⟩
    simp only [allRows,Frozen.firstRows,Fin.append_left,Fin.append_right]
  · obtain ⟨i,hi⟩ := d.all_extra hD K final old p
      (Fin.natAdd (size n k (o.terminalStage+1)) (Fin.castAdd k j))
    exact ⟨i,(by simpa only [extraRows,Fin.append_right,Fin.append_left] using hi)⟩

theorem all_old (j : Fin k) : ∃ i, rawList o K old (oldWidth N) j =
    d.allRows hD K final old p i := by
  obtain ⟨i,hi⟩ := d.all_extra hD K final old p
    (Fin.natAdd (size n k (o.terminalStage+1)) (Fin.natAdd k j))
  exact ⟨i,(by simpa only [extraRows,Fin.append_right] using hi)⟩

theorem all_end (b : Fin 2) (j : Fin k) :
    ∃ i, d.endList hD K final b j = d.allRows hD K final old p i := by
  obtain ⟨i,hi⟩ := d.all_extra hD K final old p
    (Fin.castAdd (k+k) (pack n k (o.terminalStage+1) (b,Sum.inr j)))
  exact ⟨i,(by simpa only [endList,extraRows,Fin.append_left] using hi)⟩

theorem recent_eq (ha : o.Agrees K s) (hm : o.M ≤ T N)
    (hj : j ∈ o.recent) (ho : j ∈ s.q.ordinary) :
    s.rows.c j = (Real.sqrt (o.uSq D j)) • d.recentList hD K j := by
  rw [recentList]
  split
  next hc =>
    have hp := Real.sqrt_pos.mpr (LiftEnergy.scale_pos o hD j)
    funext i
    rw [Pi.smul_apply,smul_eq_mul,(d.paddedChain hD K).scaled D _ hc,
      d.padded_A hD K,ha j hj ho,mul_div_cancel₀ _ hp.ne']
  next hc =>
    have hn : j ∉ o.B := fun h => hc (o.Bplus_subset_C hm (o.B_subset_Bplus h))
    have hw := width_pos o.lp (by linarith only [o.ht]) hD
    rw [o.uSq_outside D hn,Real.sqrt_sq hw.le,rawList,ite_eq_left (mem_sdiff.mpr ⟨hj,hc⟩),
      smul_inv_smul₀ hw.ne',ha j hj ho]

theorem old_eq (ho : o.restrict K j = s.rows.c j) (hj : j ∈ old) :
    s.rows.c j = oldWidth N • rawList o K old (oldWidth N) j := by
  rw [rawList,ite_eq_left hj,smul_inv_smul₀ (oldWidth_pos o.lp).ne',ho]

include hD in
theorem move_eq (ha : o.Agrees K s) (hj : j ∈ o.B) (ho : j ∈ s.q.ordinary) :
    s.rows.c j = moveScale o K D j • moveList o K D j := by
  have hp := o.pp
  have he := eta_pos (by linarith only [o.ht] : 1 < T N) hD
  have hl := o.lp
  have hh : 0 < moveScale o K D j := by unfold moveScale; positivity
  rw [moveList,ite_eq_left hj,smul_inv_smul₀ hh.ne',ha j (mem_filter.mp hj).1 ho]

theorem end_eq (h : d.Tests hD K final w S) (ha : o.Agrees K s)
    (hj : j ∈ o.Bplus) (ho : j ∈ s.q.ordinary) (b : Fin 2) :
    s.rows.c j ᵥ* h.test.endAt b = (eta N D/L N^2) • d.endList hD K final b j := by
  have hp := o.lp
  have he := eta_pos (by linarith only [o.ht] : 1 < T N) hD
  have hz : terminal o K j = s.rows.c j := by
    rw [← ha j (mem_filter.mp hj).1 ho]
    funext i
    simp only [terminal,survivingMatrix,mask,of_apply,hj,ite_true,OrderData.restrict]
  have hs : d.endList hD K final b j =
      (eta N D/L N^2)⁻¹ • (terminal o K j ᵥ* h.test.endAt b) := by
    funext i
    rw [endList,endStack,stack_apply]
    rfl
  rw [hs,hz,smul_inv_smul₀ (by positivity)]

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §10. First and third entries of (53) for every surviving recent row -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix
variable {N n k b : ℕ} {o : OrderData N n k} {D : ℝ}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {C μ : ℝ}
  {I : Finset (Fin n)} {q : Reserved.System w o I C μ b} {r : Proposal s.q s.rows}
  (d : Dyadic o) (hD : 1 < D) (K : Finset (Fin n)) (final : Bool) (old : Finset (Fin k))

theorem num_lists (input : Reserved.Data q r) (hz : input.Z = d.four hD K final old)
    (ha : o.Agrees K s) (hp : o.p = s.d.p) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1) :
    input.NumLists D 1 := by
  constructor
  · intro j hj ho
    rw [one_mul,hz]
    exact d.recent_eq hD K ha q.hm hj ho
  intro j hj ho
  refine ⟨moveScale o K D j,?_,?_⟩
  · rw [hz]
    exact move_eq hD K ha hj ho
  have h := ha j (mem_filter.mp hj).1 ho
  have hl := o.lp
  have h₁ := o.pp
  have hu : (∑ i ∈ K, o.c j i ^ 2) = ∑ i, (s.rows.c j i)^2 := by
    simp only [← h,OrderData.restrict,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),
      ← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [moveScale,mul_pow,Real.sq_sqrt (by positivity),one_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply add_le_add le_rfl
  rw [hu,hp,Reserved.Data.normSq]
  simp only [RowData.c,MaxInput.rows,div_pow,← sum_div]
  exact (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (hunit j) (sq_nonneg _)) s.d.p_pos.le).trans_eq (by
      rw [div_div,one_div,mul_comm])

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §6. The protected part of (35), with no hypothesis on survival of its norm. -/
noncomputable section
namespace Slicing.Paper.FallMoments
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {j : Fin k}

theorem eps_floor (s : MaxInput N n k ι) (he : s.d.ε = 1/(N:ℝ)^10) :
    s.d.ε ≤ 1/(N:ℝ)^3 := by
  have hN : 1 ≤ (N:ℝ) := by
    have hN : N ≠ 0 := by
      intro e
      have h := s.q.hl
      norm_num [e,L] at h
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hn := zero_lt_one.trans_le hN
  rw [he]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hN (by decide))

theorem protected_floor (e : s.q.Exceptions s.rows) (hj : j ∈ e.prot)
    (he : s.d.ε = 1/(N:ℝ)^10)
    (hp : 4*Real.sqrt s.q.p*s.q.mStar ≤ (N:ℝ)^3)
    (hf : |w.g j| < |s.d.ell j|/2) (hz : w.Z j < s.q.mStar) :
    1/(N:ℝ)^3 ≤ |w.g j| := by
  have hr := Real.sqrt_pos.mpr s.q.pp
  have hm := zero_lt_one.trans_le s.q.star_ge
  have hn := lt_of_lt_of_le (by positivity) hp
  have hep := s.d.eps_pos
  have ht : 1/Real.sqrt s.q.p ≤ |s.d.ell j| := (e.protect j hj).1.trans (e.protect j hj).2
  have hscore : w.g j = s.d.ell j + s.d.v j ⬝ᵥ w.Dstar := w.g_eq j
  have hu := abs_add_le (w.g j) (-(s.d.v j ⬝ᵥ w.Dstar))
  rw [hscore,add_neg_cancel_right,abs_neg,← hscore] at hu
  by_contra! hg
  have hroot : Real.sqrt ((w.g j)^2+s.d.ε^2) ≤ 2*(1/(N:ℝ)^3) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hh := pow_le_pow_left₀ (abs_nonneg _) hg.le 2
    rw [sq_abs] at hh
    linarith only [hh, pow_le_pow_left₀ hep.le (eps_floor s he) 2,sq_nonneg (1/(N:ℝ)^3)]
  change |s.d.v j ⬝ᵥ w.Dstar| / Real.sqrt ((w.g j)^2+s.d.ε^2) < s.q.mStar at hz
  have hz' := ((div_lt_iff₀ (by positivity)).mp hz).trans_le
    (mul_le_mul_of_nonneg_left hroot hm.le)
  have h₀ : 2*(s.q.mStar*(2*(1/(N:ℝ)^3))) ≤ 1/Real.sqrt s.q.p := by
    rw [le_div_iff₀ hr]
    rw [show 2*(s.q.mStar*(2*(1/(N:ℝ)^3)))*Real.sqrt s.q.p = 4*Real.sqrt s.q.p*s.q.mStar/(N:ℝ)^3 by ring,div_le_one hn]
    linarith only [hp]
  linarith only [ht,hu,hf,hz',h₀]

theorem eq35_all {X₀ S : Finset (Fin k)} {C M : ℝ} (e : s.q.Exceptions s.rows)
    (ha : 0 < s.d.a) (hd : r.Dstar = w.Dstar) (hphase : r.phaseOne = false)
    (he : s.d.ε = 1/(N:ℝ)^10) (hp : 8*(r.C*s.q.p*s.q.mStar) ≤ (N:ℝ)^6)
    (hp' : 4*Real.sqrt s.q.p*s.q.mStar ≤ (N:ℝ)^3)
    (hC : 0 ≤ C) (hM : coefficient C (min r.c₁ 1) ≤ M)
    (h32 : Tail w.Z (L N^3) (C*w.V))
    (hS : S ⊆ ((s.q.ordinary ∪ e.prot) \ X₀).filter fun j => w.fall (s.q.ordinary ∪ e.prot) j)
    (hI : r.I s.q.mStar ⊆ X₀)
    (hn : ∀ j ∈ s.q.ordinary \ X₀, 1/4 ≤ ∑ i ∈ r.F₁, (s.d.v j i)^2)
    (hs : ((s.q.ordinary ∪ e.prot).filter fun j =>
      w.fall (s.q.ordinary ∪ e.prot) j ∧ s.q.mStar ≤ w.Z j) ⊆ X₀) :
    (S.card:ℝ) ≤ M*w.V ∧
      (∑ j ∈ S, |s.target j/w.g j|) ≤ M*(T N*w.V) ∧
      (∑ j ∈ S, (s.target j / w.g j)^2) ≤ M*(s.q.mStar*w.V) := by
  have hv : 0 ≤ w.V := (add_nonneg s.q.bn
    (mul_nonneg s.q.pp.le (sum_nonneg fun _ _ => sq_nonneg _))).trans
    (MaxInput.V_lower w r hd ha)
  have hf (j) (hj : j ∈ S) := (mem_filter.mp (hS hj)).2
  have hx (j) (hj : j ∈ S) := (mem_sdiff.mp (mem_filter.mp (hS hj)).1).2
  have hz (j) (hj : j ∈ S) : w.Z j < s.q.mStar :=
    lt_of_not_ge fun hu => hx j hj (hs (mem_filter.mpr ⟨(hf j hj).1,hf j hj,hu⟩))
  refine moments_of_target hv hC (lt_min r.rows.constants.1 zero_lt_one) hM h32
    (fun j hj => (hf j hj).2) (fun j hj => e.target_on r.rows (hf j hj).1) ?_
    (fun j hj => (hz j hj).le)
  intro j hj
  apply (eps_floor s he).trans
  rcases mem_union.mp (hf j hj).1 with ho|ho
  · exact (floor hd hphase he (fun hi => hx j hj (hI hi))
      (hn j (mem_sdiff.mpr ⟨ho,hx j hj⟩)) hp).2
  · exact protected_floor e ho he hp' (hf j hj).2 (hz j hj)

end Slicing.Paper.FallMoments
end
end

@[expose] public section

/-! # §9. Late exceptional tests in the units of the incoming caps -/
noncomputable section
namespace Slicing.Paper.FallMoments
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {j : Fin k}

theorem unmarked (hd : r.Dstar = w.Dstar) (he : s.d.ε = 1/(N:ℝ)^10)
    (hx : j ∉ r.X) : s.d.ε ≤ |w.g j| := by
  have h := r.floor j hx
  rw [hd] at h
  rw [w.g_eq]
  exact (eps_floor s he).trans h

theorem protected_scale (e : s.q.Exceptions s.rows)
    (hs : ((s.q.ordinary ∪ e.prot).filter fun j =>
      w.fall (s.q.ordinary ∪ e.prot) j ∧ s.q.mStar ≤ w.Z j) ⊆ r.X)
    (hp : j ∈ e.prot) (hx : j ∉ r.X) (he : s.d.ε ≤ |w.g j|) :
    (4/w.g j)^2 ≤ (16*s.q.mStar)^2 / (s.target j)^2 := by
  have ht : 0 < s.target j := e.prot_pos hp
  have hℓ : s.target j ≤ |s.d.ell j| := (e.protect j hp).2
  have hm := zero_lt_one.trans_le s.q.star_ge
  have hg := s.d.eps_pos.trans_le he
  have hr : |s.target j / w.g j| ≤ 4*s.q.mStar := by
    by_cases hf : |w.g j| < |s.d.ell j|/2
    · have hx' : w.Z j < s.q.mStar := by
        exact lt_of_not_ge fun hz => hx (hs (mem_filter.mpr
          ⟨mem_union_right _ hp,⟨mem_union_right _ hp,hf⟩,hz⟩))
      have h := (ratio_of_target zero_lt_one hf ⟨ht,by simpa using hℓ⟩ he).2
      rw [div_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left hx'.le (by norm_num))
    rw [abs_div,abs_of_pos ht]
    exact ((div_le_iff₀ hg).mpr (by linarith only [hf,hℓ] : s.target j ≤ 2*|w.g j|)).trans
      (by linarith only [s.q.star_ge])
  rw [le_div_iff₀ (sq_pos_of_pos ht),← mul_pow,
    show (4/w.g j)*s.target j = 4*(s.target j/w.g j) by ring,← sq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hr]) 2

theorem unprotected_scale (hd : r.Dstar = w.Dstar)
    (hphase : r.phaseOne = false) (he : s.d.ε = 1/(N:ℝ)^10)
    (hx : j ∉ r.X) (hn : 1/4 ≤ ∑ i ∈ r.F₁, (s.d.v j i)^2) :
    (4/w.g j)^2 ≤ 128*r.C*s.q.mStar*s.q.p := by
  have h := hn.trans (row_bound hd hphase he (fun hu => hx (r.endpoint hu)))
  have hg := unmarked hd he hx
  have hε := pow_le_pow_left₀ s.d.eps_pos.le hg 2
  rw [sq_abs] at hε
  have hC := r.rows.constants.2
  have hm := zero_lt_one.trans_le s.q.star_ge
  have hp := s.q.pp
  rw [div_pow,div_le_iff₀ (sq_pos_of_ne_zero (abs_pos.mp (s.d.eps_pos.trans_le hg)))]
  linarith only [h,mul_le_mul_of_nonneg_left hε (show 0 ≤ r.C*s.q.p*s.q.mStar by positivity)]

variable (q : Groups N k ι)

theorem star_bound : q.mStar ≤ q.M*L N*T N := by
  unfold Groups.mStar
  split
  · exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left q.hcube (zero_le_one.trans q.hm)) q.tp.le)
  · exact le_rfl

theorem widths (z : RowWidths N) {C : ℝ} (hC : 0 ≤ C) :
    (16*q.mStar)^2*z.W₀^2 + (128*C*q.mStar)*(z.Wu .lateTwo)^2 ≤
      (16*q.M*z.ce*z.cw)^2 + 128*C*q.M*z.cu^2 := by
  have hm := zero_lt_one.trans_le q.hm
  have ht := q.tp
  have hl := zero_lt_one.trans_le q.hl
  have hs := zero_lt_one.trans_le q.star_ge
  have he := z.he
  have hw := z.hw
  apply add_le_add
  · rw [← mul_pow,RowWidths.W₀,RowWidths.δ₀]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (star_bound q) (by norm_num : (0:ℝ) ≤ 16))
        (by positivity : 0 ≤ z.cw*(z.ce/(L N*T N)))).trans_eq (by field_simp)
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (star_bound q) (by positivity : 0 ≤ 128*C))
        (sq_nonneg (z.Wu .lateTwo))).trans ?_
    have hh := slack_gt_one (by linarith only [q.ht] : 1 < T N) z.hd
    have hsl := zero_lt_one.trans hh
    rw [RowWidths.Wu,price,H,mul_pow,mul_pow,div_pow,mul_pow,mul_pow,
      Real.sq_sqrt hl.le,Real.sq_sqrt ht.le]
    refine le_trans (le_of_eq ?_) (div_le_self
      (by positivity : 0 ≤ 128*C*q.M*z.cu^2) (one_le_pow₀ hh.le (n:=2)))
    field_simp


theorem σ_bound (x : ℝ) (hx : x^2 ≤ 256*L N^4*q.p) :
    (RowWidths.σ N q.p)^2*x^2 ≤ 1/(144*L N) := by
  have hp := q.pp
  have hl := zero_lt_one.trans_le q.hl
  have hL : 100^3 ≤ L N :=
    (pow_le_pow_left₀ (by norm_num) q.ht 3).trans q.hcube
  refine (mul_le_mul_of_nonneg_left hx (sq_nonneg (RowWidths.σ N q.p))).trans ?_
  rw [RowWidths.σ,div_pow,Real.sq_sqrt hp.le]
  field_simp
  linarith only [hL]

theorem protected_σ {x t : ℝ} (ht : 1/Real.sqrt q.p ≤ t)
    (hx : x^2 ≤ (16*q.mStar)^2/t^2) :
    (RowWidths.σ N q.p)^2*x^2 ≤ 1/(144*L N) := by
  have hp := Real.sqrt_pos.mpr q.pp
  have hm := zero_lt_one.trans_le q.star_ge
  refine σ_bound q x (hx.trans ?_)
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left q.star_le (by norm_num : (0:ℝ) ≤ 16)) 2)
    (sq_nonneg t)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) ht 2)).trans_eq ?_
  rw [div_pow,Real.sq_sqrt q.pp.le,one_pow,one_div,div_inv_eq_mul]
  ring

theorem unprotected_σ {x C : ℝ} (hC : C ≤ L N) (hx : x^2 ≤ 128*C*q.mStar*q.p) :
    (RowWidths.σ N q.p)^2*x^2 ≤ 1/(144*L N) := by
  have hl := zero_lt_one.trans_le q.hl
  have hm := zero_lt_one.trans_le q.star_ge
  refine σ_bound q x (hx.trans (mul_le_mul_of_nonneg_right ?_ q.pp.le))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 128))
    q.star_le hm.le (by positivity)).trans ?_
  linarith only [pow_le_pow_right₀ q.hl (by decide : 3 ≤ 4), pow_nonneg hl.le 3]

end Slicing.Paper.FallMoments
end
end

@[expose] public section

/-! # §9. The common reserved-sign and Gaussian list for all late exceptions. -/
noncomputable section
namespace Slicing.Paper.FallMoments
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {C cw : ℝ}

theorem exception_columns (e : s.q.Exceptions s.rows) (z : RowWidths N)
    (hcap : e.Caps z .lateTwo C) (a : Fin k → ℝ)
    (ha : ∀ j ∉ e.prot ∪ e.unprotected, a j = 0)
    (hp : ∀ j ∈ e.prot, (a j)^2 ≤ (16*s.q.mStar)^2 / (s.target j)^2)
    (hu : ∀ j ∈ e.unprotected, (a j)^2 ≤ 128*r.C*s.q.mStar*s.q.p)
    (i : Fin n) :
    (∑ j, (a j*s.d.v j i)^2) ≤ (16*s.q.M*z.ce*z.cw)^2 + 128*r.C*s.q.M*z.cu^2 := by
  have hdis : Disjoint e.prot e.unprotected := e.disjoint.mono_right subset_union_right
  have hm := zero_lt_one.trans_le s.q.star_ge
  have hC := r.rows.constants.2
  rw [← sum_subset (subset_univ (e.prot ∪ e.unprotected))
      (fun j _ hj => by simp [ha j hj]),sum_union hdis]
  refine le_trans (add_le_add ?_ ?_) (widths s.q z hC.le)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hcap.protected_cap i)
      (sq_nonneg (16*s.q.mStar)))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    change (a j*s.d.v j i)^2 ≤ (16*s.q.mStar)^2*(s.d.v j i / s.target j)^2
    rw [mul_pow,div_pow]
    exact (mul_le_mul_of_nonneg_right (hp j hj) (sq_nonneg _)).trans_eq (by ring)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hcap.unprotected_cap i)
      (show 0 ≤ 128*r.C*s.q.mStar by positivity))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    change (a j*s.d.v j i)^2 ≤ (128*r.C*s.q.mStar)*(Real.sqrt s.q.p*s.d.v j i)^2
    rw [mul_pow,mul_pow,Real.sq_sqrt s.q.pp.le]
    exact (mul_le_mul_of_nonneg_right (hu j hj) (sq_nonneg _)).trans_eq (by ring)


theorem exceptional (e : s.q.Exceptions s.rows) (z : RowWidths N) (J : Finset (Fin n))
    (hd : r.Dstar = w.Dstar) (hphase : r.phaseOne = false) (he : s.d.ε = 1/(N:ℝ)^10)
    (hcap : e.Caps z .lateTwo C) (hdef : e.deferred ⊆ r.X)
    (hs : ((s.q.ordinary ∪ e.prot).filter fun j =>
      w.fall (s.q.ordinary ∪ e.prot) j ∧ s.q.mStar ≤ w.Z j) ⊆ r.X)
    (hn : ∀ j ∈ e.unprotected \ r.X, 1/4 ≤ ∑ i ∈ r.F₁, (s.d.v j i)^2)
    (hunit : ∀ j, (∑ i, (s.d.v j i)^2) ≤ 1)
    (hC : r.C ≤ L N) (hcw : (16*s.q.M*z.ce*z.cw)^2 + 128*r.C*s.q.M*z.cu^2 ≤ cw^2) :
    ∃ E : Fin k → Fin n → ℝ, (∀ i ∈ J, (∑ j, (E j i)^2) ≤ cw^2) ∧
      (∀ j ∈ s.q.ordinary, E j = 0) ∧
      (∀ j, (RowWidths.σ N s.d.p)^2 * (∑ i ∈ J, (E j i)^2) ≤ 1/(144*L N)) ∧
      (∀ j ∈ s.q.exceptional \ r.X, ∃ x, s.d.v j = (x:ℝ) • E j ∧ |x| ≤ |w.g j|/4) := by
  let a := fun j => if j ∈ s.q.exceptional \ r.X then 4/w.g j else 0
  have ha (j) (hj : j ∉ e.prot ∪ e.unprotected) : a j = 0 := by
    suffices h : j ∉ s.q.exceptional \ r.X by simp only [a,ite_eq_right h]
    intro h
    rw [← e.cover,mem_sdiff,mem_union,mem_union] at h
    exact hj (mem_union.mpr (h.1.imp_right fun hu => hu.resolve_left fun hd' => h.2 (hdef hd')))
  have hp (j) (hj : j ∈ e.prot) : (a j)^2 ≤ (16*s.q.mStar)^2/(s.target j)^2 := by
    unfold a
    split
    next hx =>
      have hu := (mem_sdiff.mp hx).2
      exact protected_scale e hs hj hu (unmarked hd he hu)
    next => rw [zero_pow (by decide : 2 ≠ 0)]; positivity
  have hu (j) (hj : j ∈ e.unprotected) : (a j)^2 ≤ 128*r.C*s.q.mStar*s.q.p := by
    unfold a
    split
    next hx =>
      have hx' := (mem_sdiff.mp hx).2
      exact unprotected_scale hd hphase he hx' (hn j (mem_sdiff.mpr ⟨hj,hx'⟩))
    next =>
      have hc := r.rows.constants.2
      have hm := zero_lt_one.trans_le s.q.star_ge
      have hq := s.q.pp
      rw [zero_pow (by decide : 2 ≠ 0)]
      positivity
  refine ⟨fun j => a j • s.d.v j,fun i _ => (exception_columns e z hcap a ha hp hu i).trans hcw,
    ?_,?_,?_⟩
  · intro j hj
    have hx : j ∉ s.q.exceptional \ r.X := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 hj
    simp only [a,ite_eq_right hx,zero_smul]
  · intro j
    rw [s.hp]
    have hh : (∑ i ∈ J, ((a j • s.d.v j) i)^2) ≤ (a j)^2 := by
      simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) ((sum_le_sum_of_subset_of_nonneg
        (subset_univ J) (fun _ _ _ => sq_nonneg _)).trans (hunit j))
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
    by_cases hv : j ∈ e.prot ∪ e.unprotected
    · rcases mem_union.mp hv with hj|hj
      · exact protected_σ s.q (e.protect j hj).1 (hp j hj)
      · exact unprotected_σ s.q hC (hu j hj)
    rw [ha j hv,zero_pow (by decide : 2 ≠ 0),mul_zero]
    have hl := s.q.hl
    positivity
  · intro j hj
    have hg := abs_pos.mp (s.d.eps_pos.trans_le (unmarked hd he (mem_sdiff.mp hj).2))
    refine ⟨w.g j/4,?_,by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]⟩
    rw [smul_smul,show w.g j/4*a j = 1 by simp only [a,ite_eq_left hj]; field_simp,one_smul]

end Slicing.Paper.FallMoments
end
end

@[expose] public section

/-! # §§7–9. Preparing the signs on the halted set -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset Slicing.Manuscript
open scoped Classical
open Slicing.Body (signingConstant)
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} {I : Finset (Fin n)}
  {z : RowWidths N}

/-- Parameters for the reserved set and stopped marks. -/
structure Reservation (w : Move s.data) (r : Proposal s.q s.rows) (I : Finset (Fin n))
    (z : RowWidths N) where
  incoming : s.q.Exceptions s.rows
  matchesIn : incoming.Matches s.d
  marked : incoming.deferred ⊆ r.X
  hd : r.Dstar = w.Dstar
  H : Finset (Fin k)
  sub : H ⊆ r.X
  level : Fin k → ℝ
  l₀ : ℕ
  δ : ℝ
  κ : ℝ
  cw : ℝ
  K : ℝ
  hx : ∀ i ∈ I, |w.z i| ≤ 1/2
  hl : 0 < l₀
  hδ : 0 < δ
  hδ' : δ ≤ 1/6
  hκ : 0 < κ
  hK : 0 < K
  hcw : 0 ≤ cw
  hcw' : 12*signingConstant*cw ≤ 1
  positive : ∀ j ∈ H, 0 < level j
  blocks : ∀ j ∈ H, Marks.Blocks (s.d.v j) I l₀ (δ*RowWidths.σ N s.d.p) (level j)

namespace Reservation
variable (a : Reservation w r I z)

structure Conditions : Prop where
  phase : r.phaseOne = false
  eps : s.d.ε = 1/(N:ℝ)^10
  cap : ∃ C, a.incoming.Caps z .lateTwo C
  steep : ((s.q.ordinary ∪ a.incoming.prot).filter fun j =>
    w.fall (s.q.ordinary ∪ a.incoming.prot) j ∧ s.q.mStar ≤ w.Z j) ⊆ r.X
  norm : ∀ j ∈ a.incoming.unprotected \ r.X, 1/4 ≤ ∑ i ∈ r.F₁, (s.d.v j i)^2
  unit : ∀ j, (∑ i, (s.d.v j i)^2) ≤ 1
  capBound : r.C ≤ L N
  widths : (16*s.q.M*z.ce*z.cw)^2 + 128*r.C*s.q.M*z.cu^2 ≤ a.cw^2
  price : 1/L N^3 ≤ s.d.p
  gaussian : ∃ C μ, s.q.Rows s.rows s.c₁ C μ ∧ 60*C*s.q.mStar ≤ L N^(7/5:ℝ)
  nle : n ≤ N
  kle : k ≤ N

variable {a}
namespace Conditions
variable (h : a.Conditions)
include h

theorem σ_bound : (RowWidths.σ N s.d.p)^2 ≤ 1/(16*L N) := by
  have hl : 4 ≤ L N := by linarith only [s.q.ht,s.q.hcube, le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)]
  have hp := s.d.p_pos
  have hL := zero_lt_one.trans_le s.q.hl
  rw [RowWidths.σ,div_pow,Real.sq_sqrt hp.le]
  refine le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h.price) ?_
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num) hl 2]

theorem lists (hl : s.late = true) :
    ∃ U E : Fin k → Fin n → ℝ,
      (∀ j, (RowWidths.σ N s.d.p)^2 * (∑ i ∈ I, (U j i)^2) ≤ 1/(144*L N)) ∧
      (∀ i ∈ I, (∑ j, (E j i)^2) ≤ a.cw^2) ∧
      (∀ j, E j = U j ∨ E j = 0) ∧
      (∀ j ∈ s.q.ordinary, U j = LateSign.ordinaryGaussian s j) ∧
      (∀ j ∈ s.q.exceptional \ r.X, ∃ x, s.d.v j = (x:ℝ) • E j ∧ |x| ≤ |w.g j|/4) := by
  obtain ⟨_,hc⟩ := h.cap
  obtain ⟨E,he,ho,hs,hx⟩ := FallMoments.exceptional a.incoming z I a.hd h.phase h.eps hc
    a.marked h.steep h.norm h.unit h.capBound h.widths
  refine ⟨fun j => if j ∈ s.q.ordinary then LateSign.ordinaryGaussian s j else E j,
    E,?_,he,?_,fun j hj => ite_eq_left hj,hx⟩
  · intro j
    by_cases hj : j ∈ s.q.ordinary
    · obtain ⟨_,_,hrows,hga⟩ := h.gaussian
      simp only [ite_eq_left hj]
      exact LateSign.gaussian_bound hrows hl hga I hj
    simp only [ite_eq_right hj]
    exact hs j
  · intro j
    dsimp only
    split
    next hj => exact Or.inr (ho _ hj)
    exact Or.inl rfl

end Conditions
end Reservation
end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §§8–9. A common frame constant for the projection and signing estimates -/
noncomputable section
namespace Slicing.Paper
open Finset

theorem OrderData.Prepared.enlarge {N n k : ℕ} {o : OrderData N n k} {A C : ℝ}
    (h : o.Prepared A) (he : A ≤ C) : o.Prepared C := by
  refine ⟨h.pos.trans_le he,fun j hj => (h.row j hj).trans
    (mul_le_mul_of_nonneg_right he (o.f_pos hj).le),?_⟩
  intro u hu hu' z
  have ht := o.pp
  have hpos := lt_of_lt_of_le (one_div_pos.mpr (mul_pos (mul_pos o.mp o.lp) o.tp)) hu
  refine (h.light u hu hu' z).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)) ht.le) hpos.le

namespace Correction.Dyadic.Tests
open Matrix Finset LateSign LiftEnergy Slicing.Manuscript.MatrixDrop
variable {N n k t : ℕ} {ι κ : Type*} {o : OrderData N n k} {D μ : ℝ}
    {d : Dyadic o} {hD : 1 < D} {K I : Finset (Fin n)} {final : Bool}
    {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
    (h : d.Tests hD K final w S) {q₀ : Groups N k κ} {x₀ : RowData n k}

set_option maxHeartbeats 900000 in
theorem setup_for_signing_large {C : ℝ} (r : Proposal s.q s.rows) (v : h.test.pair.Split w.V)
    (hn : n ≤ N) (hk : k ≤ N)
    (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (ha : 0 < s.d.a) (pl : Bool)
    (ho : o = prev.order hph s.d.a ha pl) (hd : q₀.RecentDoubling)
    (haT : o.a ≤ 1/T N) (heC : prev.C ≤ C) (hC : C*T N ≤ L N)
    {face : Finset (Fin n)} (hJ : o.Agrees face s) (hr : s.q.Rows s.rows s.c₁ C μ)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card) (old : Finset (Fin k))
    (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace hD F₁).face e).tests (eta N D/L N^2) i +
      (d.more hD F₁ final old).score e i ≤ 1) :
    let b := d.paddedChain hD K
    let c := -(∑ j ∈ v.S, (w.g j)⁻¹ • (s.d.v j ᵥ* h.test.beginAt 1))
    ∃ ht : ∀ i ∈ I, (b.freeze D).test i + normSq (h.test.vertical.col i) ≤ 1,
    ∃ q : Setup (b.freeze D) d.group (b.fixed D (falling w r)) w I C μ,
      Stacked q 4 ∧ q.c = c ∧ d.slots.Compatible q ∧
      ∀ u : Reserved.Data (d.slots.system q h.test.vertical ht) r,
        u.falls = v.S →
        ∀ row : Fin 2 → Fin k → Fin u.rows,
        (∀ a, ∀ j ∈ u.falls, s.rows.c j ᵥ* h.test.endAt a =
          (eta N u.D/L N^2) • u.B (row a j)) → Nonempty (u.Packing h.test) := by
  intro b c
  have hm : o.M ≤ T N := by rw [ho]; exact q₀.hm'
  have hp : o.Prepared C := by rw [ho]; exact (prev.order_prepared hph hl₀ _ ha pl).enlarge heC
  have hf : ∀ j ∈ o.recent, 1/L N^80 ≤ o.f j := by
    rw [ho]
    exact prev.order_recent_ratio hph _ ha pl hd
  have ht : ∀ i ∈ I, (b.freeze D).test i + normSq (h.test.vertical.col i) ≤ 1 :=
    fun i _ => h.joint_test F₁ e old he hall i
  let q := d.slots.setup h.test v.S (b.freeze D) (b.fixed D (falling w r)) w c
    (stacked b.A s.rows.c) 4 (by norm_num) (stacked_count d haT hm (size_bound o hn hk))
    hp haT hC hJ hr hm h.min hf ht
  refine ⟨ht,q,⟨fun _ hz => hz.2,fun _ hz => hz⟩,rfl,?_,?_⟩
  · exact d.slots.compatible h.test q (S:=v.S) (A:=stacked b.A s.rows.c) (B:=4) rfl
  · intro u hu row ht'
    refine ⟨d.slots.packing h.test q ht u (A:=stacked b.A s.rows.c) (B:=4) ?_ ?_ row ht'⟩
    · rw [hu]; rfl
    · rw [hu]; exact v.sub

end Correction.Dyadic.Tests
end Slicing.Paper
end
end

@[expose] public section

/-! # §9.1. The three signing lists constructed on the same halted columns -/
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

/-- All first-space rows, four extra tests and normalized exceptional rows. -/
structure Stored (u : Reserved.Data q r) : Prop where
  D : u.D = z.D
  level : u.a = h.test.a
  low : u.G₀ = v.G₀ h.test.vertical
  high : u.G₁ = v.G₁ h.test.vertical
  Z : u.Z = d.four z.hd K final old
  B : ∀ j, ∃ i, d.allRows z.hd K final old ((d.paddedChain z.hd K).fixed z.D
    (falling w r)) j = u.B i
  U : ∀ j ∈ s.q.ordinary, u.U j = ordinaryGaussian s j
  exception : ∀ j ∈ s.q.exceptional \ r.X, ∃ x, s.d.v j = (x:ℝ) • u.E j ∧ |x| ≤ |w.g j|/4
  incoming : u.incoming = a.incoming
  l₀ : u.l₀ = a.l₀
  δ : u.δ = a.δ
  κ : u.κ = a.κ
  cw : u.cw = a.cw
  threshold : u.K = a.K

theorem enlarged_columns (hg : h.test.Realizes w) (hC : h.test.pair.C ≤ C) :
    Fall.Columns (v.G₀ h.test.vertical) (v.G₁ h.test.vertical) (L N) h.test.a C
      w.V (T N^(varsigma N z.D)) := by
  have H := hg.columns v
  refine ⟨H.rank,H.large,?_,?_,H.centered⟩
  · intro i
    exact (H.small i).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC (by norm_num)) (by change 0 ≤ T N ^ varsigma N z.D; exact
        (Real.rpow_pos_of_pos o.tp _).le))
  · intro i
    exact (H.signed i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hC (by norm_num))) (Real.log_nonneg o.hl)) (Real.sqrt_nonneg _))

theorem prepare (q : Reserved.System w o I C μ b) (hc : a.Conditions)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card)
    (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace z.hd F₁).face e).tests (eta N z.D/L N^2) i +
      (d.more z.hd F₁ final old).score e i ≤ 1)
    (hi : I ⊆ K) (hC : h.test.pair.C ≤ C) :
    ∃ u : Reserved.Data q r, Stored h v a old u := by
  obtain ⟨U,E,hu,he,hue,hU,hE⟩ := hc.lists h.late
  have hm := size_bound o hc.nle hc.kle
  have hp := o.lp
  have hL : 2 ≤ L N := by linarith only [o.ht,T_le_L o]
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
  exact ⟨u,rfl,rfl,rfl,rfl,rfl,fun j => ⟨j,rfl⟩, hU,hE,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §9.1. Retrieving the normalized ordinary and terminal rows -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix Slicing.Manuscript Slicing.Manuscript.MatrixDrop
open LateSign LiftEnergy Reserved
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n k b : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ : ℝ} {q : Reserved.System w o I C μ b}
  {u : Reserved.Data q r} (g : Stored h v a old u)

private theorem recent_le_eta (o : OrderData N n k) (z : RowWidths N)
    (ha : o.a ≤ 1/T N) (j : Fin k) :
    Real.sqrt (o.uSq z.D j) ≤ eta N z.D := by
  have he := eta_pos (T_strict o) z.hd
  rw [Real.sqrt_le_iff]
  refine ⟨he.le,?_⟩
  rw [OrderData.uSq]
  apply mul_le_of_le_one_right (sq_nonneg _)
  have hx := div_le_self zero_le_one o.hl
  split
  · exact max_le hx (min_le_right _ _)
  split
  · exact ha.trans (div_le_self zero_le_one o.tg)
  split
  · exact max_le hx ((min_le_right _ _).trans (min_le_right _ _))
  exact hx

def capTotal (N : ℕ) (D K : ℝ) :=
  max (eta N D) (2*oldWidth N)*(4*signingConstant+K) + tolerance N

namespace Stored
include g

theorem endpoint (ha : o.Agrees K s) {j : Fin k}
    (hj : j ∈ o.Bplus) (ho : j ∈ s.q.ordinary) :
    ∃ i, s.rows.c j ᵥ* h.test.beginAt 1 = (eta N z.D/L N^2) • u.B i := by
  obtain ⟨i,hr⟩ := d.all_terminal z.hd K final old
    ((d.paddedChain z.hd K).fixed z.D (falling w r)) j
  obtain ⟨m,hm⟩ := g.B i
  have hh := d.terminal_row z.hd (padded K) (extend o.c) (d.padded_A z.hd K) ha hj ho
  rw [h.end_eq]
  exact ⟨m,hh.trans (congrArg _ (hr.trans hm))⟩

theorem ends (ha : o.Agrees K s) {j : Fin k}
    (hj : j ∈ o.Bplus) (ho : j ∈ s.q.ordinary) (b : Fin 2) :
    ∃ i, s.rows.c j ᵥ* h.test.endAt b = (eta N z.D/L N^2) • u.B i := by
  obtain ⟨i,hr⟩ := d.all_end z.hd K final old
    ((d.paddedChain z.hd K).fixed z.D (falling w r)) b j
  obtain ⟨m,hm⟩ := g.B i
  exact ⟨m,(d.end_eq z.hd K final h ha hj ho b).trans (congrArg _ (hr.trans hm))⟩

theorem normalized (ha : o.Agrees K s) {j : Fin k} (ho : j ∈ s.q.ordinary)
    (hr : j ∉ o.recent → j ∈ old ∧ ∃ a : ℝ, s.rows.c j = a • o.restrict K j ∧ |a| ≤ 2) :
    ∃ i l x, s.rows.c j = (x:ℝ) • u.B i ∧ s.rows.c j = x • u.Z l j ∧
      |x| ≤ max (eta N z.D) (2*oldWidth N) := by
  let p := (d.paddedChain z.hd K).fixed z.D (falling w r)
  rw [g.Z]
  by_cases hj : j ∈ o.recent
  · obtain ⟨i,h₀⟩ := d.all_recent z.hd K final old p j
    obtain ⟨a,ha'⟩ := g.B i
    have he := d.recent_eq z.hd K ha q.hm hj ho
    refine ⟨a,0,_,he.trans (congrArg _ (h₀.trans ha')),he,?_⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (recent_le_eta o z q.ha j).trans (le_max_left _ _)
  obtain ⟨hj',x,hx,hx'⟩ := hr hj
  obtain ⟨i,h₀⟩ := d.all_old z.hd K final old p j
  obtain ⟨a,ha'⟩ := g.B i
  have hw := oldWidth_pos o.lp
  have he : s.rows.c j = (x*oldWidth N) • rawList o K old (oldWidth N) j := by
    rw [rawList,ite_eq_left hj',← smul_smul,smul_inv_smul₀ hw.ne',hx]
  refine ⟨a,1,_,he.trans (congrArg _ (h₀.trans ha')),he,?_⟩
  rw [abs_mul,abs_of_pos hw]
  exact (mul_le_mul_of_nonneg_right hx' hw.le).trans (le_max_right _ _)

theorem ordinary (ha : o.Agrees K s) {j : Fin k} (ho : j ∈ s.q.ordinary)
    (hr : j ∉ o.recent → j ∈ old ∧ ∃ a : ℝ, s.rows.c j = a • o.restrict K j ∧ |a| ≤ 2)
    (hc : capTotal N z.D a.K ≤ r.c₁/8) :
    ∃ i l x y w, s.rows.c j = (x:ℝ) • u.B i ∧ s.rows.c j = (y:ℝ) • u.Z l j ∧
      s.rows.c j = (w:ℝ) • u.U j ∧ |x| *(4*signingConstant) + |y| *u.K + |w|/6 ≤ r.c₁/8 := by
  obtain ⟨i,l,x,hx,hy,hn⟩ := g.normalized ha ho hr
  have ht := tolerance_pos o.lp
  have hk := a.hK
  have hsg := signingConstant_pos
  refine ⟨i,l,x,x,6*tolerance N,hx,hy,?_,?_⟩
  · rw [g.U j ho]
    exact gaussian_row s j
  rw [g.threshold,abs_of_pos (by positivity : 0 < 6*tolerance N),← mul_add,
    mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)]
  exact (add_le_add (mul_le_mul_of_nonneg_right hn (by positivity)) le_rfl).trans hc

end Stored
end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §9.1. The two realized endpoints and all the surviving ordinary rows -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix Slicing.Manuscript Slicing.Manuscript.MatrixDrop
open LateSign LiftEnergy Reserved
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n k b : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ : ℝ} {q : Reserved.System w o I C μ b}
  {u : Reserved.Data q r} (g : Stored h v a old u)

structure FaceRows (o : OrderData N n k) (K : Finset (Fin n)) (old : Finset (Fin k))
    (w : Move s.data) (r : Proposal s.q s.rows) : Prop where
  agree : o.Agrees K s
  older : ∀ j ∈ s.q.ordinary \ r.X, j ∉ o.recent →
    j ∈ old ∧ ∃ a : ℝ, s.rows.c j = a • o.restrict K j ∧ |a| ≤ 2
  sub : falling w r ⊆ o.Bplus

namespace Stored
include g

theorem aligned (hf : FaceRows o K old w r)
    {X₀ : Finset (Fin k)} (hi : S = (s.q.ordinary \ X₀).filter fun j => w.fall s.q.ordinary j)
    (hx : r.X = v.marks X₀)
    (hor : q.c = -(∑ j ∈ v.S, (w.g j)⁻¹ • (s.d.v j ᵥ* h.test.beginAt 1)))
    (hc : capTotal N z.D a.K ≤ r.c₁/8)
    (hC : 4*signingConstant ≤ L N^(1/5:ℝ)) :
    InsertionTest.Aligned u h.test v X₀ (tolerance N) := by
  have hs : falling w r = v.S := v.falls_after u X₀ hi hx
  have hm {j} (hj : j ∈ v.S) : j ∈ o.Bplus ∧ j ∈ s.q.ordinary := by
    rw [← hs] at hj
    exact ⟨hf.sub hj,(mem_sdiff.mp (mem_filter.mp hj).1).1⟩
  refine ⟨hi,hx,g.level,?_,?_,g.low,g.high,?_,hor,?_,?_,?_,?_,g.exception⟩
  · rw [g.D]; exact h.test_size
  · rw [g.D]; rfl
  · rw [g.D]
    exact fun _ hj => g.endpoint hf.agree (hm hj).1 (hm hj).2
  · rw [g.D,g.Z]
    exact fun _ hj => d.end_eq z.hd K final h hf.agree (hm hj).1 (hm hj).2 0
  · rw [g.D]
    exact terminal_tolerance z.hd (T_strict o) o.hl hC
  · intro j hj
    rw [g.U _ (hm hj).2]
    have ht := tolerance_pos o.lp
    exact ⟨_,gaussian_row s j,(abs_of_pos (by positivity)).le⟩
  · intro j hj _
    exact g.ordinary hf.agree (mem_sdiff.mp hj).1 (hf.older _ hj) hc

theorem packed (hf : FaceRows o K old w r)
    (pack : ∀ row : Fin 2 → Fin k → Fin u.rows,
      (∀ a, ∀ j ∈ u.falls, s.rows.c j ᵥ* h.test.endAt a =
        (eta N u.D/L N^2) • u.B (row a j)) → Nonempty (u.Packing h.test)) :
    Nonempty (u.Packing h.test) := by
  have hrow (l : Fin 2) (j : Fin k) : ∃ i, d.endList z.hd K final l j = u.B i := by
    obtain ⟨i,hi⟩ := d.all_end z.hd K final old
      ((d.paddedChain z.hd K).fixed z.D (falling w r)) l j
    obtain ⟨a,ha⟩ := g.B i
    exact ⟨a,hi.trans ha⟩
  choose row hrow using hrow
  refine pack row (fun l j hj => ?_)
  rw [g.D,← hrow]
  exact d.end_eq z.hd K final h hf.agree (hf.sub hj) (mem_sdiff.mp (mem_filter.mp hj).1).1 l

theorem ordinaryLists : OrdinaryLists d z.hd (padded K) (extend o.c) u := by
  refine ⟨?_,g.U⟩
  intro j
  obtain ⟨i,hi⟩ := d.all_terminal z.hd K final old
    ((d.paddedChain z.hd K).fixed z.D (falling w r)) j
  obtain ⟨a,ha⟩ := g.B i
  exact ⟨a,hi.trans ha⟩

theorem tests (j : Fin k) :
    ∃ i, testRows ((d.paddedChain z.hd K).freeze z.D)
      ((d.paddedChain z.hd K).fixed z.D (falling w r)) j = u.B i := by
  obtain ⟨a,ha⟩ := d.all_fixed z.hd K final old
    ((d.paddedChain z.hd K).fixed z.D (falling w r)) j
  obtain ⟨i,hi⟩ := g.B a
  exact ⟨i,ha.trans hi⟩

end Stored
end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §9.1. Disjoint coordinates for the raw map D and the two insertion chains -/
noncomputable section
namespace Slicing.Paper
open Matrix Finset Lift LateSign Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N n k m J d l : ℕ} {o : OrderData N n k} {g : ℕ → o.Component}

namespace LateSign.Slots

def after (g : ℕ → o.Component) (h : d+l ≤ o.scales.card * Width n k J) :
    Slots g J l where
  e := (⟨Fin.natAdd d,fun i j he => by
    have h := congrArg Fin.val he
    simp only [Fin.val_natAdd] at h
    exact Fin.ext (Nat.add_left_cancel h)⟩ :
    Fin l ↪ Fin (d+l)).trans (place g h).e
  free z := (place g h).free (Fin.natAdd d z)

theorem after_disjoint (g : ℕ → o.Component)
    (h : d+l ≤ o.scales.card * Width n k J)
    (h' : d ≤ o.scales.card * Width n k J) (i : Fin d) (j : Fin l) :
    (place g h').e i ≠ (after g h).e j := by
  intro he
  have hx : (place g h).e (Fin.castAdd l i) = (place g h).e (Fin.natAdd d j) := he
  have hval := congrArg Fin.val ((place g h).e.injective hx)
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
  omega

theorem scales_three (o : OrderData N n k) : 3 ≤ o.scales.card := by
  have ht : T N ≤ L N := (Real.log_le_sub_one_of_pos o.lp).trans (sub_le_self _ zero_le_one)
  have hl : 4 ≤ L N := by linarith only [o.ht,ht]
  have h : 2 ∈ o.scales := o.mem_scales.mpr (o.fend_le.trans
    ((one_div_le_one_div_of_le (by norm_num) hl).trans_eq (by norm_num [OrderData.F])))
  rw [OrderData.scales,mem_range] at h
  rw [OrderData.scales,card_range]
  exact h

theorem room_extra (u : Correction.Dyadic o) (hl : l ≤ o.scales.card + 1) :
    size n k l + k ≤ o.scales.card * Width n k u.last := by
  have hu : l ≤ u.last + 1 := by unfold Correction.Dyadic.last; omega
  have hk : k ≤ Width n k u.last := by
    rw [Width,Nat.mul_add]
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_left _ _)
  have hn : l*n + k ≤ Width n k u.last := by
    rw [Width,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right n hu) (Nat.le_mul_of_pos_left _ (by omega))
  have hs : size n k l = 2*(l*n+k) := by
    simp [size,Pair,Slot,Fintype.card_sum,Fintype.card_prod]
  rw [hs]
  exact le_trans (by omega : 2*(l*n+k)+k ≤ 3*Width n k u.last)
    (Nat.mul_le_mul_right _ (scales_three o))

end LateSign.Slots

namespace Correction.Dyadic
variable (u : Dyadic o)

def rawSlots : Slots u.group u.last k :=
  Slots.after u.group (Slots.room_extra u (l:=o.terminalStage+1)
    (by simp [OrderData.terminalStage,OrderData.scales]))

theorem slots_disjoint (i : Fin (size n k (o.terminalStage+1))) (j : Fin k) :
    u.slots.e i ≠ u.rawSlots.e j :=
  Slots.after_disjoint u.group (Slots.room_extra u (l:=o.terminalStage+1)
    (by simp [OrderData.terminalStage,OrderData.scales]))
    (Slots.room u (l:=o.terminalStage+1) (by simp [OrderData.terminalStage,OrderData.scales])) i j

end Correction.Dyadic
end Slicing.Paper
end
end

@[expose] public section

/-! # §§8–9. (31), (32), (42) and the signed estimates at a halted preparation -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix Slicing.Manuscript Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
open LateSign LiftEnergy Reserved
open Slicing.Body (signingConstant)
open scoped Classical
variable {N n k b : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S X₀ : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ} {q : Reserved.System w o I C μ b}
  {u : Reserved.Data q r} {P : Height.Params s.data}

structure Bounds (h : d.Tests z.hd K final w S) (v : h.test.pair.Split w.V)
    (a : Reservation w r I z) (P : Height.Params s.data) (X₀ old : Finset (Fin k))
    (C A ε H : ℝ) where
  X : S = (s.q.ordinary \ X₀).filter fun j => w.fall s.q.ordinary j
  marks : r.X = v.marks X₀
  conditions : a.Conditions
  rows : FaceRows o K old w r
  M : ℝ
  F : ℝ
  G : ℝ
  C₃₂ : ℝ
  first : r.I s.q.mStar ⊆ X₀
  steep : ((s.q.ordinary ∪ a.incoming.prot).filter fun j =>
    w.fall (s.q.ordinary ∪ a.incoming.prot) j ∧ s.q.mStar ≤ w.Z j) ⊆ X₀
  survival : FallMoments.Survival w X₀
  tail : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V)
  premarks : ((X₀ \ a.incoming.deferred).card:ℝ) ≤
    H*(s.d.a*w.V/(s.q.M*T N)) + s.dFail w o z.D G
  price : 8*(r.C*s.q.p*s.q.mStar) ≤ (N:ℝ)^6
  drad : P.drad = 1
  terminal : 4*signingConstant ≤ L N^(1/5:ℝ)
  shift : 25600*signingConstant^2 ≤ L N*s.c₁^2
  cap : capTotal N z.D a.K ≤ r.c₁/8
  tail_nn : 0 ≤ C₃₂
  moment : FallMoments.coefficient C₃₂ r.c₁ ≤ M
  reserve : 9*reserveCoeff (2*((a.l₀:ℝ)+1/a.κ^2)) C a.K M s.q.M ≤ A
  alpha : P.α⁻¹ ≤ A
  width : 4/r.c₁ ≤ T N
  chain : 1 + 96*(comparisonConstant h.test.C)^2 ≤ F
  scales : (4*signingConstant)^2*M*s.q.M ≤ F
  main : chainCoeff F ≤ A
  small : ε ≤ 1
  count : r.C ≤ H
  rate : totalRate a.l₀ a.δ a.κ a.cw a.K (L N) ≤ ε/2
  loss : (65*A)/T N^(varsigma N z.D) ≤ ε/2
  extra : G + (32*h.test.pair.C^2+4*h.test.pair.C) ≤ H*(65*A)
  comparison : h.test.pair.C ≤ C

theorem Stored.ready (g : Stored h v a old u) (hb : Bounds h v a P X₀ old C A ε H)
    (hg : h.test.Realizes w) (hp : u.Packing h.test)
    (hor : q.c = -(∑ j ∈ v.S, (w.g j)⁻¹ • (s.d.v j ᵥ* h.test.beginAt 1)))
    (c : u.Choice) :
    (c.parts (LateSign.terminal (d.paddedChain z.hd K) z.D *ᵥ c.ξ)).Ready
      o z A P.θ (tolerance N) ε H := by
  have hal := g.aligned hb.rows hb.X hb.marks hor hb.cap hb.terminal
  have ht := tolerance_pos o.lp
  have ht' : tolerance N ≤ T N*L N^(-9/5:ℝ) :=
    le_mul_of_one_le_left ht.le o.tg
  have har : 9*reserveCoeff u.reserveFactor C u.K hb.M s.q.M ≤ A := by
    rw [Reserved.Data.reserveFactor,g.l₀,g.κ,g.threshold]
    exact hb.reserve
  intro Y J l B hJ
  have he : LateSign.terminal (d.paddedChain z.hd K) z.D = h.test.beginAt 1 := h.end_eq.symm
  rw [he] at B ⊢
  refine c.actual_ready_of_survival hg hp hal P z g.D.symm h.late hb.drad h.cp h.price
    hb.tail_nn hb.moment har hb.alpha ht.le ht' hb.conditions.eps hb.width hb.conditions.phase
    hb.price hb.tail hb.first ?_ hb.survival hb.chain hb.scales hb.main hb.small hb.count ?_ ?_
    hb.extra ?_ B hJ
  · rw [Reserved.Data.steep,g.incoming]
    exact hb.steep
  · rw [g.l₀,g.δ,g.κ,g.cw,g.threshold]
    exact hb.rate
  · rw [g.D]
    exact hb.loss
  · rw [g.incoming,g.D]
    exact hb.premarks

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §9.1. The same estimates for every admissible choice of signs -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix Slicing.Manuscript Slicing.Manuscript.MatrixDrop
open LateSign LiftEnergy Reserved
open Slicing.Body (signingConstant)
open scoped Classical
variable {N n k : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ : ℝ}
  {q : Setup ((d.paddedChain z.hd K).freeze z.D) d.group
    ((d.paddedChain z.hd K).fixed z.D (falling w r)) w I C μ}
  {ht : ∀ i ∈ I, ((d.paddedChain z.hd K).freeze z.D).test i + normSq (h.test.vertical.col i) ≤ 1}
  {u : Reserved.Data (d.slots.system q h.test.vertical ht) r}
  {q₀ : Groups N k κ} {x₀ : RowData n k}

theorem Stored.base (g : Stored h v a old u) : Stored h v a old u.base :=
  ⟨g.D,g.level,g.low,g.high,g.Z,g.B,g.U,g.exception,g.incoming,g.l₀,g.δ,g.κ,g.cw,g.threshold⟩

set_option maxHeartbeats 1200000 in
theorem for_all_choices {input : Reserved.Data (LateSign.system q) r}
    (c : input.Choice) (hb : includesTest input)
    (P : Height.Params s.data) (hl : s.late = true) (hc : 0 ≤ s.cp)
    (ha : o.a = s.d.a) (hp : o.p = s.d.p)
    (hf : falling w r ⊆ o.recent)
    (hu : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2))
    (hstack : Stacked q 4) (hfull : ∀ i, ((d.paddedChain z.hd K).freeze z.D).test i ≤ 1)
    (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*((4:ℝ)+16)) ≤ L N) :
    c.beforeTests z.D 4 K := by
  intro m t
  obtain ⟨y,y',hy⟩ := choose_lifts c t
  refine ⟨y,y',hy,?_,?_,?_⟩
  · exact hstack.coordinates (l:=d) (hD:=z.hd) (incl:=padded K) (A₀:=extend o.c)
      c hb hy hfull hp P hΛ hlarge
  · exact hstack.old (l:=d) (hD:=z.hd) (incl:=padded K) (A₀:=extend o.c)
      c hb hy hp hl
  · intro X hx
    exact eq58_choice d z.hd (padded K) (extend o.c) c hb hy hl hc ha hp hx hf
      (d.padded_A z.hd K) hu

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §§7–9. Choosing all signs and producing (53)–(61) from the halted face -/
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

abbrev Sys (d : Dyadic o) (z : RowWidths N) (K I : Finset (Fin n))
    (w : Move s.data) (r : Proposal s.q s.rows) (C μ : ℝ) :=
  Setup ((d.paddedChain z.hd K).freeze z.D) d.group
    ((d.paddedChain z.hd K).fixed z.D (falling w r)) w I C μ

variable {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
    {c : input.Choice}

structure Signed (P : Height.Params s.data) (A ε H : ℝ) (c : input.Choice) : Prop where
  stack : Stacked q 4
  before : c.beforeTests z.D 4 K
  recent : falling w r ⊆ o.recent
  agree : o.Agrees K s
  size : 180*signingConstant*Real.sqrt (2*((4:ℝ)+16)) ≤ L N
  ready : (c.parts (LateSign.terminal (d.paddedChain z.hd K) z.D *ᵥ c.ξ)).Ready
    o z A P.θ (tolerance N) ε H
  tails : TailLists input (LateSign.terminal (d.paddedChain z.hd K) z.D) (tolerance N)
  shift : ∀ j ∈ c.signing.linearRows o ∅, |c.signing.fixedShift o c.Yb j/w.g j| ≤ 1/4
  num : input.NumLists z.D 1

theorem Signed.counts (hs : Signed P A ε H c) :
    c.signing.Estimates o z ε H (65*A) ∧
    c.signing.edNext ≤ ε*c.signing.X + s.dFail w o z.D (65*A) ∧
    c.signing.eNext ≤ 2*c.signing.X + s.dFail w o z.D (65*A) :=
  (before_counts d z.hd (padded K) (extend o.c) c hs.stack hs.before hs.recent
    (d.padded_A z.hd K) hs.agree hs.size le_rfl rfl hs.ready).2

set_option maxHeartbeats 1600000 in
theorem Bounds.sign (hb : Bounds h v a P X₀ old C A ε H)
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
      ∃ c : u.Choice, Stored h v a old u ∧ Signed P A ε H c := by
  obtain ⟨ht,q,hstack,hori,hcomp,hpack⟩ := h.setup_for_signing_large (I:=I) r v
    hb.conditions.nle hb.conditions.kle prev hph hl₀ P.ha pl ho hd haT heC hC hb.rows.agree
    hr F₁ e old he hall
  obtain ⟨u,g⟩ := h.prepare v a old (d.slots.system q h.test.vertical ht)
    hb.conditions F₁ e he hall hi hb.comparison
  have hf := g.aligned hb.rows hb.X hb.marks hori hb.cap hb.terminal
  obtain ⟨pack⟩ := g.packed hb.rows (hpack u hf.falls)
  obtain ⟨c⟩ := u.choose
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
  refine ⟨q,u.base,c.base hcomp,gb,hstack,?_,hre,hb.rows.agree,hlarge,?_,?_,?_,?_⟩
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

/-! # §§4 and 9. The joint lift and two signing seminorms of (19) -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Lift LateSign
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise

namespace LateSign

/-- The last seminorm is used on the orthogonal complement of the fixed
coordinates. Its mean is only needed there. The other two are imposed on each
raw signing, before either outgoing lift has been chosen. -/
structure Seminorms {d b : ℕ} (p : Fin d → Submodule ℝ (X b)) where
  raw : Seminorm ℝ (Blocks d b)
  fixed : Seminorm ℝ (Blocks d b)
  lift : Seminorm ℝ (Blocks d b)
  raw_dom : Dominated raw
  fixed_dom : Dominated fixed
  lift_dom : Dominated lift
  raw_mean : (∫ x, raw x ∂law d b) ≤ 1
  fixed_mean : (∫ x, fixed x ∂law d b) ≤ 1
  lift_mean : (∫ x, lift (res p x) ∂law d b) ≤ 1

namespace Seminorms
variable {d b : ℕ} {p : Fin d → Submodule ℝ (X b)} (u : Seminorms p)

def pair (i : Fin 2) := if i = 0 then u.raw else u.fixed

def direct := constraints u.pair (fun i : Fin 0 => Fin.elim0 i) 0 1

theorem pair_dom (i : Fin 2) : Dominated (u.pair i) := by
  unfold pair
  split
  · exact u.raw_dom
  · exact u.fixed_dom

theorem direct_body : Lift.Body u.direct :=
  constraints_body u.pair _ le_rfl le_rfl u.pair_dom

theorem direct_loss : (law d b).real u.directᶜ ≤ 1/1000 := by
  refine constraints_loss u.pair _ le_rfl le_rfl (by norm_num) u.pair_dom ?_
  intro j
  by_cases hj : j = 0
  · simpa only [pair,ite_eq_left hj] using u.raw_mean
  · simpa only [pair,ite_eq_right hj] using u.fixed_mean

theorem direct_bound {v : Blocks d b} (h : v ∈ signingConstant • u.direct) :
    u.raw v ≤ signingConstant*semiBound 2 ∧ u.fixed v ≤ signingConstant*semiBound 2 := by
  have h' := (mem_scaled_constraints u.pair _ signingConstant_pos.le h).1
  exact ⟨by simpa [pair] using h' 0,by simpa [pair] using h' 1⟩

end Seminorms
end LateSign

namespace Reserved
variable {N n k b : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {J : Finset (Fin n)} {C μ : ℝ}
  {q : System w o J C μ b} {r : Proposal s.q s.rows}

def System.Room (q : System w o J C μ b) :=
  (law (o.scales.card+1) b).real q.Aᶜ ≤ 79/1000

def System.tighten (q : System w o J C μ b) (u : Seminorms q.p) (hq : q.Room) :
    System w o J C μ b :=
  { q with A := q.A ∩ u.direct
           hA := q.hA.inter u.direct_body
           hother := by
             rw [Set.compl_inter]
             exact (MeasureTheory.measureReal_union_le _ _).trans
               ((add_le_add hq u.direct_loss).trans (by norm_num)) }

variable {u : Seminorms q.p} {hq : q.Room} {S : Finset (Fin n)}
  {x : Fin n → ℝ} {ε : Vertex n}

theorem System.relax (h : (q.tighten u hq).Signed S x ε) :
    q.Signed S x ε ∧ errorVec q.u (fill S x ε) ε ∈ signingConstant • u.direct := by
  have hb : errorVec q.u (fill S x ε) ε ∈ signingConstant • (q.A ∩ u.direct) := h.body
  obtain ⟨v,⟨h₀,h₁⟩,he⟩ := Set.mem_smul_set.mp hb
  exact ⟨⟨h.orient,Set.mem_smul_set.mpr ⟨v,h₀,he⟩,h.length,h.lifts⟩,
    Set.mem_smul_set.mpr ⟨v,h₁,he⟩⟩

namespace Data

def tighten (a : Data q r) (u : Seminorms q.p) (hq : q.Room) :
    Data (q.tighten u hq) r := { a with }

theorem choose_direct (a : Data q r) (u : Seminorms q.p) (hq : q.Room) :
    ∃ c : a.Choice, errorVec q.u (fill (a.first c.t c.R) w.z c.α) c.α ∈
      signingConstant • u.direct ∧
      errorVec q.u (fill (c.t.J₂ a.κ) (w.z+c.G) c.β) c.β ∈ signingConstant • u.direct := by
  obtain ⟨c⟩ := (a.tighten u hq).choose
  obtain ⟨hα,hα'⟩ := System.relax c.hα
  obtain ⟨hβ,hβ'⟩ := System.relax c.hβ
  exact ⟨⟨c.t,c.R,c.sub,c.sup,c.card,c.α,c.g,c.β,c.u,hα,c.hαB,c.hαE,
    c.hg,hβ,c.hβB,c.hβE,c.bounds,c.failures⟩,hα',hβ'⟩

end Data
end Reserved
end Slicing.Paper
end
end

@[expose] public section

/-! §10. The cutoff (64) satisfies the radial derivative requirement in (19). -/
noncomputable section
namespace Slicing.Paper.Outgoing
open MeasureTheory Set Filter Topology
open scoped NNReal
variable {t x y a b : ℝ}

private theorem euler_aux (hx : |x| ≤ 1/2) (y : ℝ) :
    |2*((x^2+y^2)*((1+x)^2+y^2)-2*y^2)/((1+x)^2+y^2)^2| ≤
      72*min (x^2+y^2) 1 := by
  let D := (1+x)^2+y^2
  let R := x^2+y^2
  have hd : 1/4 ≤ D := den_quarter hx y
  have hd' : 0 < D := by linarith only [hd]
  have hr : 0 ≤ R := by unfold R; positivity
  have hr' : R ≤ D := by unfold D R; linarith only [(abs_le.mp hx).1]
  have hy : y^2 ≤ R := le_add_of_nonneg_left (sq_nonneg _)
  have hy' : 2*y^2 ≤ 8*(R*D) := by linarith only [hy,mul_le_mul_of_nonneg_left hd hr]
  have hu : R ≤ 4*min R 1 *D := by
    rcases le_total R 1 with h|h
    · rw [min_eq_left h]
      linarith only [mul_le_mul_of_nonneg_left hd hr]
    rw [min_eq_right h]
    linarith only [hr',hd]
  change |2*(R*D-2*y^2)/D^2| ≤ 72*min R 1
  rw [abs_div,abs_of_pos (sq_pos_of_pos hd'), div_le_iff₀ (sq_pos_of_pos hd')]
  have h := mul_le_mul_of_nonneg_right hu hd'.le
  apply abs_le.mpr
  constructor <;> linarith only [hy',h,sq_nonneg y,mul_nonneg hr hd'.le]

private theorem fraction_ray (hx : |t*a| ≤ 1/2) (b : ℝ) :
    ∃ v : ℝ, HasDerivAt (fun u : ℝ => fraction (u*a) (u*b)) v t ∧
    |t*v-(fraction (t*a) (t*b)-2)| ≤ 72*min ((t*a)^2+(t*b)^2) 1 := by
  have hn : (1+t*a)^2+(t*b)^2 ≠ 0 := by linarith only [den_quarter hx (t*b)]
  have h₁ := ((hasDerivAt_id' t).mul_const a).const_add 1
  have h₂ := (hasDerivAt_id' t).mul_const b
  refine ⟨_,(h₁.const_mul 2).div ((h₁.pow 2).add (h₂.pow 2)) hn,?_⟩
  refine le_trans (le_of_eq (congrArg abs ?_)) (euler_aux hx (t*b))
  dsimp [fraction]
  rw [mul_pow] at hn
  field_simp [hn]
  ring

private theorem χ₀_mid (hx : 1/4 ≤ |x|) (hx' : |x| ≤ 1/2) :
    χ₀ x = 2-4*|x| := by
  rw [χ₀,min_eq_right (by linarith only [hx]),max_eq_right (by linarith only [hx'])]

private theorem min_sixteen (hx : 1/4 ≤ |x|) (y : ℝ) :
    1/16 ≤ min (x^2+y^2) 1 := by
  have h := pow_le_pow_left₀ (by norm_num) hx 2
  rw [sq_abs] at h
  exact le_min (by linarith only [h,sq_nonneg y]) (by norm_num)

private theorem mid_bound {v : ℝ} (hx : 1/4 < |t*a|) (hx' : |t*a| < 1/2)
    (hv : |t*v-(fraction (t*a) (t*b)-2)| ≤ 72*min ((t*a)^2+(t*b)^2) 1) :
    |t*((-4*|a|)*fraction (t*a) (t*b)+χ₀ (t*a)*v) - (χ₀ (t*a)*fraction (t*a) (t*b)-2)| ≤
      1000*min ((t*a)^2+(t*b)^2) 1 := by
  set f := fraction (t*a) (t*b)
  have hχ := χ₀_bounds (t*a)
  have hf : |f| ≤ 4 := fraction_four hx'.le _
  have h₂ : |t*(-4*|a|)| ≤ 2 := by
    rw [abs_mul,abs_mul,abs_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
    rw [abs_mul] at hx'
    linarith only [hx']
  rw [show t*((-4*|a|)*f+χ₀ (t*a)*v)-(χ₀ (t*a)*f-2) =
    χ₀ (t*a)*(t*v-(f-2)) + (t*(-4*|a|))*f + (2-2*χ₀ (t*a)) by ring]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  rw [abs_mul,abs_of_nonneg hχ.1,abs_mul,abs_of_nonneg (show 0 ≤ 2-2*χ₀ (t*a) by
    linarith only [hχ.2])]
  have h₁ := (mul_le_of_le_one_left (abs_nonneg _) hχ.2).trans hv
  linarith only [h₁,mul_le_mul h₂ hf (abs_nonneg _) (by norm_num),hχ.1,
    min_sixteen hx.le (t*b)]

private theorem χ₀_deriv (ht : 0 < t) (hx : 1/4 < |t*a|) (hx' : |t*a| < 1/2) :
    HasDerivAt (fun u : ℝ => χ₀ (u*a)) (-4*|a|) t := by
  have hd := (((hasDerivAt_id' t).mul_const |a|).const_mul 4).const_sub 2
  have he : HasDerivAt (fun u : ℝ => 2-4*(u*|a|)) (-4*|a|) t := by
    simpa only [one_mul,neg_mul] using hd
  apply he.congr_of_eventuallyEq
  have hc : ContinuousAt (fun u : ℝ => |u*a|) t := by fun_prop
  filter_upwards [Ioi_mem_nhds ht,hc (Ioo_mem_nhds hx hx')] with u hu h
  change 1/4 < |u*a| ∧ |u*a| < 1/2 at h
  rw [χ₀_mid h.1.le h.2.le,abs_mul,abs_of_pos (show 0 < u from hu)]

private theorem F64_ray (ht : 0 < t)
    (h₁ : |t*a| ≠ 1/4) (h₂ : |t*a| ≠ 1/2) (b : ℝ) :
    ∃ v, HasDerivAt (fun u : ℝ => F64 (u*a,u*b)) v t ∧
      |t*v - F64 (t*a,t*b)| ≤ 1000*min ((t*a)^2+(t*b)^2) 1 := by
  have hc : ContinuousAt (fun u : ℝ => |u*a|) t := by fun_prop
  rcases h₂.lt_or_gt with hx | hx
  · obtain ⟨v,hd,hv⟩ := fraction_ray hx.le b
    rcases h₁.lt_or_gt with h|h
    · refine ⟨v, (hd.sub_const 2).congr_of_eventuallyEq ?_, ?_⟩
      · filter_upwards [hc (Iio_mem_nhds h)] with u hu
        change |u*a| < 1/4 at hu
        simp [F64,χ₀_inner hu.le]
      simp only [F64,χ₀_inner h.le,one_mul]
      refine hv.trans (mul_le_mul_of_nonneg_right (by norm_num) (le_min ?_ zero_le_one))
      positivity
    exact ⟨_,((χ₀_deriv ht h hx).mul hd).sub_const 2,mid_bound h hx hv⟩
  refine ⟨0,(hasDerivAt_const t (-2 : ℝ)).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hc (Ioi_mem_nhds hx)] with u hu
    change 1/2 < |u*a| at hu
    simp [F64,χ₀_outer hu.le]
  norm_num [F64,χ₀_outer hx.le]
  linarith only [min_sixteen (show 1/4 ≤ |t*a| by linarith only [hx]) (t*b)]

private theorem ae_avoid (a : ℝ) (hx : 0 < x) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), |t*a| ≠ x := by
  filter_upwards [Measure.ae_ne _ (x/|a|),ae_restrict_mem measurableSet_Ioi] with t ht ht'
  intro h
  rw [abs_mul,abs_of_pos (show 0<t from ht')] at h
  have hn : |a| ≠ 0 := by
    intro h'
    rw [h',mul_zero] at h
    exact hx.ne h
  exact ht ((eq_div_iff hn).2 h)

theorem scalar_F64 : Gauss.ScalarTest F64 1000 where
  zero := F64_zero
  lip := F64_lip.lipschitzOnWith
  ray z _ := by
    filter_upwards [ae_avoid z.1 (show 0 < (1/4:ℝ) by norm_num),
      ae_avoid z.1 (show 0 < (1/2:ℝ) by norm_num),ae_restrict_mem measurableSet_Ioi]
      with t h₁ h₂ ht
    rw [show t^2*(z.1^2+z.2^2) = (t*z.1)^2+(t*z.2)^2 by ring]
    norm_num only [NNReal.coe_ofNat]
    exact F64_ray ht h₁ h₂ z.2

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! §10. Applying (19) on the product of all blocks. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Finset Matrix Lift Gauss MeasureTheory Slicing.Frame
variable {d b n k : ℕ} {u : ℝ}

private theorem transpose {r : ℕ} (M : Fin k → Fin r → ℝ)
    (hM : ∀ x : Fin r → ℝ, (∑ j, (∑ i, M j i*x i)^2) ≤ u^2 * ∑ i, x i^2)
    (a : Fin k → ℝ) :
    (∑ i, (∑ j, M j i*a j)^2) ≤ u^2 * ∑ j, a j^2 := by
  let x i := ∑ j, M j i*a j
  let y j := ∑ i, M j i*x i
  change (∑ i, x i^2) ≤ _
  have he : (∑ i, x i^2) = ∑ j, y j*a j := by
    simp only [y, sum_mul]
    rw [sum_comm (s:=univ (α:=Fin k))]
    exact sum_congr rfl fun i _ => by
      rw [sq,show x i = ∑ j, M j i*a j from rfl, sum_mul]
      apply sum_congr rfl
      intros; ring
  have h := (sum_mul_sq_le_sq_mul_sq univ y a).trans
    (mul_le_mul_of_nonneg_right (hM x) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [← he] at h
  rcases (show 0 ≤ ∑ i, x i^2 from sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with h₀|h₀
  · rw [← h₀]
    positivity
  exact le_of_mul_le_mul_left (by linarith only [h]) h₀

structure Operator (d b k : ℕ) (u : ℝ) where
  A : Blocks d b →ₗ[ℝ] (Fin k → ℝ)
  bound : ∀ x, (∑ j, A x j^2) ≤ u^2 * ∑ i, ‖x i‖^2

namespace Operator
variable (O : Operator d b k u)

def mat (j : Fin k) (l : Fin (d*b)) := O.A (assemble d b (Pi.single l 1)) j

theorem mat_eq (x : Fin (d*b) → ℝ) (j : Fin k) :
    (∑ l, O.mat j l * x l) = O.A (assemble d b x) j := by
  have he : ∑ i, x i • (Pi.single i 1 : Fin (d*b) → ℝ) = x := by
    ext
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [← he]
  simp only [mat,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem mat_bound (a : Fin k → ℝ) :
    (∑ i, (∑ j, O.mat j i*a j)^2) ≤ u^2 * ∑ j, a j^2 := by
  apply transpose
  intro x
  simp only [O.mat_eq]
  have h := O.bound (assemble d b x)
  rw [← assemble_norm,LinearEquiv.symm_apply_apply] at h
  exact h
end Operator

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! §10. A single seminorm for all outgoing tests in the signed sum of (64). -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Finset Matrix Lift Gauss MeasureTheory Slicing.Frame
open scoped NNReal
variable {d b n k : ℕ} {u : ℝ}

private theorem F64_trivial (D : Fin n → ℝ) {S : Cov n} (hs : S.PosSemidef)
    (hn : (∑ i, D i^2)+S.trace ≤ 0) (v : Fin n → ℝ) :
    F64 (v ⬝ᵥ D, Real.sqrt (quad S v)) = 0 := by
  obtain ⟨U,rfl⟩ := factor hs
  rw [gram_trace] at hn
  have hd : (∑ i, D i^2) = 0 := by
    linarith only [hn,show (0:ℝ) ≤ ∑ i, D i^2 by positivity,
      show (0:ℝ) ≤ ∑ i, ∑ j, U i j^2 by positivity]
  have hu : (∑ i, ∑ j, U i j^2) = 0 := by
    linarith only [hd,hn,show (0:ℝ) ≤ ∑ i, ∑ j, U i j^2 by positivity]
  have hd' (i) : D i = 0 :=
    sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hd i (mem_univ _))
  have hu' (i j) : U i j = 0 := by
    have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp
      hu i (mem_univ _)
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h j (mem_univ _))
  simp only [gram_quad,dotProduct,hd',hu',mul_zero,sum_const_zero,zero_pow (by norm_num : 2 ≠ 0),
    Real.sqrt_zero]
  exact F64_zero

def testBudget (v : Fin k → Fin n → ℝ) (σ : Fin k → ℝ) (u : ℝ) :=
  scalarConstant 1000 * u * Real.sqrt (B1 v σ)

theorem testBudget_nn (v : Fin k → Fin n → ℝ) (σ : Fin k → ℝ) (hu : 0 ≤ u) :
    0 ≤ testBudget v σ u := by
  have hm := Slicing.Body.meanAbs_pos
  unfold testBudget scalarConstant
  positivity

namespace Operator
variable (O : Operator d b k u) (v : Fin k → Fin n → ℝ) (σ : Fin k → ℝ)

def Tested (H : Seminorm ℝ (Blocks d b)) : Prop :=
  ∀ (x : Blocks d b) (D : Fin n → ℝ) (S : Cov n), S.PosSemidef →
    |∑ j, σ j * O.A x j * F64 (v j ⬝ᵥ D, Real.sqrt (quad S (v j)))| ≤
      testBudget v σ u * H x * Real.sqrt ((∑ i, D i^2)+S.trace)

private theorem scalar_apply (x : Blocks d b) (D : Fin n → ℝ) {S : Cov n} (hs : S.PosSemidef)
    (hn : 0 < (∑ i, D i^2)+S.trace) :
    |∑ j, σ j * O.A x j * F64 (v j ⬝ᵥ D, Real.sqrt (quad S (v j)))| ≤
      scalarSup F64 v σ O.mat ((assemble d b).symm x)*Real.sqrt ((∑ i, D i^2)+S.trace) := by
  let g := (assemble d b).symm x
  have hw := Set.mem_insert_of_mem (0:ℝ) (show scalarValue F64 v σ O.mat g D S ∈
    {y : ℝ | ∃ (D : Fin n → ℝ) (S : Cov n), S.PosSemidef ∧
      0 < (∑ i, D i ^ 2) + S.trace ∧ y = scalarValue F64 v σ O.mat g D S} from
    ⟨D,S,hs,hn,rfl⟩)
  rw [scalar_range_eq] at hw
  obtain ⟨a,he⟩ := hw
  dsimp only at he
  have h := le_absSup (scalar_F64.coeffSet_bounded v σ O.mat O.mat_bound) a.property g
  rw [he,← scalarSup_eq,scalarValue,div_le_iff₀ (Real.sqrt_pos.2 hn)] at h
  simp only [O.mat_eq,g,LinearEquiv.apply_symm_apply] at h
  exact h


def rawTest (x : Blocks d b) :=
  (testBudget v σ u)⁻¹ * scalarSup F64 v σ O.mat ((assemble d b).symm x)

theorem seminorm (hu : 0 ≤ u) : ∃ H : Seminorm ℝ (Blocks d b), Dominated H ∧
    (∫ x, H x ∂law d b) ≤ 1 ∧ O.Tested v σ H ∧ (∀ x, H x = O.rawTest v σ x) := by
  obtain ⟨G,hG,he,hb⟩ := scalar_F64.eq19_seminorm v σ O.mat hu O.mat_bound
  let c := testBudget v σ u
  have hc : 0 ≤ c := testBudget_nn v σ hu
  let H := G.comp (c⁻¹ • (assemble d b).symm.toLinearMap)
  have hx (x : Blocks d b) : H x = c⁻¹*G ((assemble d b).symm x) := by
    change G (c⁻¹ • (assemble d b).symm x) = _
    rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hc)]
  refine ⟨H,?_,?_,?_,fun x => by rw [hx,he]; rfl⟩
  · intro x
    rw [hx,← assemble_norm]
    change c⁻¹*G _ ≤ length _
    rcases hc.eq_or_lt with h|h
    · rw [← h,_root_.inv_zero,zero_mul]
      exact length_nn _
    exact (inv_mul_le_iff₀ h).mpr (hb _)
  · let e := (assemble d b).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving e (Slicing.Body.law (d*b)) (law d b) := assemble_preserving d b
    rw [← hmp.integral_comp' H]
    change (∫ x, H (assemble d b x) ∂Slicing.Body.law (d*b)) ≤ _
    simp only [hx,LinearEquiv.symm_apply_apply,he]
    rw [integral_const_mul]
    rcases hc.eq_or_lt with h|h
    · rw [← h,_root_.inv_zero,zero_mul]
      exact zero_le_one
    rw [inv_mul_le_iff₀ h,mul_one]
    exact (scalar_F64.eq19 v σ O.mat hu O.mat_bound).2
  intro x D S hs
  rcases le_or_gt ((∑ i, D i^2)+S.trace) 0 with hn|hn
  · simp only [F64_trivial D hs hn,mul_zero,sum_const_zero,abs_zero]
    exact mul_nonneg (mul_nonneg hc (apply_nonneg _ _)) (Real.sqrt_nonneg _)
  apply (O.scalar_apply v σ x D hs hn).trans
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [← he,hx]
  change G _ ≤ c*(c⁻¹*G _)
  rcases hc.eq_or_lt with h|h
  · have h' : G ((assemble d b).symm x) ≤ c*length _ := hb ((assemble d b).symm x)
    rw [← h,zero_mul] at h' ⊢
    exact h'
  rw [mul_inv_cancel_left₀ h.ne']

end Operator
end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! §10. Three simultaneous seminorms for the raw, fixed and lift maps.
They are fixed before either signing or the choice of an outgoing test. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Finset Matrix Lift Gauss MeasureTheory Slicing.Frame
variable {d b n k : ℕ} {u : ℝ}
namespace Operator
variable (O : Operator d b k u) (p : Fin d → Submodule ℝ (X b))

def projected : Operator d b k u where
  A := O.A.comp ({
    toFun := res p
    map_add' x y := by
      ext i j
      simp [res,proj]
      ring
    map_smul' a x := by
      simp only [RingHom.id_apply,res,proj_smul,smul_sub] } : Blocks d b →ₗ[ℝ] Blocks d b)
  bound x := (O.bound (res p x)).trans
    (mul_le_mul_of_nonneg_left (res_energy_le p x) (sq_nonneg _))

theorem rawTest_projected (v : Fin k → Fin n → ℝ) (σ : Fin k → ℝ) (x : Blocks d b) :
    O.rawTest v σ (res p x) = (O.projected p).rawTest v σ x := by
  simp only [rawTest,scalarSup,scalarValue,O.mat_eq,(O.projected p).mat_eq,
    LinearEquiv.apply_symm_apply]
  rfl

end Operator

variable {u₁ u₂ u₃ : ℝ} (p : Fin d → Submodule ℝ (X b))
  (R : Operator d b k u₁) (F : Operator d b k u₂) (G : Operator d b k u₃)
  (v : Fin k → Fin n → ℝ) (σ : Fin k → ℝ)

structure Tested (H : LateSign.Seminorms p) : Prop where
  raw : R.Tested v σ H.raw
  fixed : F.Tested v σ H.fixed
  lift : G.Tested v σ H.lift

theorem choose_tests (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) (h₃ : 0 ≤ u₃) :
    ∃ H : LateSign.Seminorms p, Tested p R F G v σ H := by
  obtain ⟨A,hA,ia,ta,_⟩ := R.seminorm v σ h₁
  obtain ⟨B,hB,ib,tb,_⟩ := F.seminorm v σ h₂
  obtain ⟨C,hC,_,tc,ec⟩ := G.seminorm v σ h₃
  obtain ⟨D,_,id,_,ed⟩ := (G.projected p).seminorm v σ h₃
  have ic : (∫ x, C (res p x) ∂law d b) ≤ 1 := by
    simp only [ec,G.rawTest_projected,← ed]
    exact id
  exact ⟨⟨A,B,C,hA,hB,hC,ia,ib,ic⟩,ta,tb,tc⟩
end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! §10. Operators in the signed term before the scalar row weights.
All variable blocks enter the same sum using the joint estimate (57). -/
noncomputable section
namespace Slicing.Paper.Outgoing.Operator
open Finset Matrix Lift LateSign Slicing.Manuscript.MatrixDrop
variable {N d b n m k J : ℕ} {u : ℝ}

def raw (d b : ℕ) (e : Fin k ↪ Fin (d*b)) : Operator d b k 1 where
  A := {
    toFun := fun x => (assemble d b).symm x ∘ e
    map_add' x y := by ext; simp
    map_smul' a x := by ext; simp }
  bound x := by
    simp only [one_pow,one_mul,← assemble_norm,LinearMap.coe_mk,AddHom.coe_mk,
      Function.comp_apply]
    let f (i : Fin (d*b)) := ((assemble d b).symm x i)^2
    change (∑ j, f (e j)) ≤ ∑ i, f i
    rw [← sum_map]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)

def fixed (O : Operator d b k u) (p : Fin d → Submodule ℝ (X b)) : Operator d b k u where
  A := O.A.comp (projCLM p).toLinearMap
  bound x := (O.bound (proj p x)).trans <| mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      ((p i).norm_starProjection_apply_le (x i)) 2) (sq_nonneg _)

variable (o : OrderData N n k) (f : Correction.Frozen k m n J) (g : ℕ → o.Component)

def total : Blocks (o.scales.card+1) (Width n k J) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x := ∑ c, grouped o f g c *ᵥ (x c).ofLp
  map_add' x y := by simp only [Pi.add_apply,WithLp.ofLp_add,mulVec_add,sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,WithLp.ofLp_smul,mulVec_smul,Finset.smul_sum,RingHom.id_apply]

def joint : Operator (o.scales.card+1) (Width n k J) k 5 where
  A := f.D.mulVecLin.comp (total o f g)
  bound x := by
    change (∑ j, (f.D *ᵥ ∑ c, grouped o f g c *ᵥ (x c).ofLp) j ^ 2) ≤ _
    rw [grouped_sum]
    have h := (f.eq57_D (extracted o g x)).trans
      (mul_le_mul_of_nonneg_left (extracted_total o g x) (by norm_num))
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
    simp only [LiftEnergy.liftSum,normSq,dotProduct,sq,le_refl]

end Slicing.Paper.Outgoing.Operator
end
end

@[expose] public section

/-! §10. Size of the scalar tests on all recent nonheavy nonfalls in B. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Finset Matrix Gauss LiftEnergy OrderData Slicing.Frame
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {j : Fin k}
  {D C μ : ℝ} {K : Finset (Fin n)}

theorem min_le_charge (hj : j ∈ o.B) : min (o.d j) (1/L N) ≤ o.q j := by
  refine le_trans ?_ (o.ω_le_q hj)
  apply le_min (min_le_left _ _)
  refine le_min ?_ ((min_le_right _ _).trans (div_le_self zero_le_one o.hl))
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (div_nonneg (o.d_nn j) o.lp.le),sq,← mul_one_div (o.d j)]
  have hm := le_min (o.d_nn j) (one_div_nonneg.mpr o.lp.le)
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hm (o.d_nn j)

theorem uSq_d (ha : 1/L N ≤ o.a) (hj : j ∈ o.B) (hh : j ∉ o.heavy) :
    o.uSq D j * o.d j ≤ eta N D^2 * o.a * o.q j := by
  by_cases hm : j ∈ o.middle
  · rw [o.uSq_middle D hm]
    exact mul_le_mul_of_nonneg_left (o.d_le_q hm) (mul_nonneg (sq_nonneg _) o.ap.le)
  have hd : o.d j ≤ o.a := le_of_not_ge fun h => hm
    (mem_filter.mpr ⟨hj,o.nonheavy_f (mem_filter.mp hj).1 hh,h,o.nonheavy_d hj hh⟩)
  refine (mul_le_mul_of_nonneg_right (scale_le o D j) (o.d_nn j)).trans ?_
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hq := (o.q_pos (mem_filter.mp hj).1).le
  rcases le_total (1/L N) (o.q j) with hs|hs
  · rw [max_eq_right hs,mul_comm]
    exact mul_le_mul_of_nonneg_right hd hq
  have hg : o.d j ≤ o.q j ∨ 1/L N ≤ o.q j := min_le_iff.mp (min_le_charge hj)
  rw [max_eq_left hs]
  rcases hg with hg|hg
  · exact mul_le_mul ha hg (o.d_nn j) o.ap.le
  rw [mul_comm]
  exact mul_le_mul hd hg (one_div_nonneg.mpr o.lp.le) o.ap.le

def rows64 (w : Move s.data) (o : OrderData N n k) := (o.B \ o.heavy) ∩ s.nonfalls w

def normals (w : Move s.data) (j : Fin k) := (w.g j)⁻¹ • s.d.v j

def weights (w : Move s.data) (o : OrderData N n k) (D : ℝ) (j : Fin k) :=
  if j ∈ rows64 w o then Real.sqrt (o.uSq D j)/s.inUnits w j else 0

theorem normal_dot (w : Move s.data) (j : Fin k) (x : Fin n → ℝ) :
    normals w j ⬝ᵥ x = (s.d.v j ⬝ᵥ x)/w.g j := by
  rw [normals,smul_dotProduct,smul_eq_mul,div_eq_inv_mul]

theorem normal_test {r : Proposal s.q s.rows} (u : Signing s w r) {d : LogData n k}
    (t : d.Test) (j : Fin k) :
    (normals w j ⬝ᵥ t.D, Real.sqrt (quad t.S (normals w j))) = u.test64 t j := by
  rw [normal_dot]
  refine Prod.ext ?_ ?_
  · rfl
  dsimp only [Signing.test64]
  rw [normals,quad,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,←mul_assoc,←sq,inv_pow,←div_eq_inv_mul,
    ←quad,Real.sqrt_div (quad_nn t.ok.2.1 _),Real.sqrt_sq_eq_abs]

theorem normal_row (hr : s.q.Rows s.rows s.c₁ C μ) (ho : j ∈ s.q.ordinary) :
    normals w j = (s.inUnits w j)⁻¹ • s.rows.c j := by
  have ht : 0 < s.target j := (hr.ordinary_target ho).1
  funext i
  change (w.g j)⁻¹ * s.d.v j i = (w.g j / s.target j)⁻¹ * (s.d.v j i/s.target j)
  rw [inv_div,div_eq_mul_inv,div_eq_mul_inv]
  field_simp

theorem unit_inv (hr : s.q.Rows s.rows s.c₁ C μ) (hn : j ∈ s.nonfalls w) :
    |(s.inUnits w j)⁻¹| ≤ 2/s.c₁ := by
  rw [abs_inv,← one_div,show 2/s.c₁ = 1/(s.c₁/2) by ring]
  exact one_div_le_one_div_of_le (half_pos hr.constants.1) (MaxInput.nonfall_gap w hr hn)

theorem normal_mass (hr : s.q.Rows s.rows s.c₁ C μ) (hag : o.Agrees K s)
    (ha : 1/L N ≤ o.a) (hD : 1 < D) (hj : j ∈ rows64 w o) :
    (weights w o D j)^2 * length (normals w j)^2 ≤
      ((2/s.c₁)^4 * eta N D^2 * o.a * o.p) * o.q j := by
  obtain ⟨hb,hn⟩ := mem_inter.mp hj
  obtain ⟨hh,he⟩ := mem_sdiff.mp hb
  have ho := (mem_filter.mp hn).1
  have hv : (∑ i, s.rows.c j i ^ 2) ≤ o.d j*o.p := by
    rw [← hag j (mem_filter.mp hh).1 ho,OrderData.d,div_mul_cancel₀ _ o.pp.ne']
    refine sum_le_sum fun i _ => ?_
    unfold OrderData.restrict
    split
    · exact le_rfl
    simpa using sq_nonneg (o.c j i)
  rw [weights,ite_eq_left hj,div_eq_mul_inv,mul_pow,Real.sq_sqrt (scale_pos o hD j).le,
    length_sq,normal_row hr ho]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
  have h := pow_le_pow_left₀ (abs_nonneg _) (unit_inv hr hn) 4
  rw [show |(s.inUnits w j)⁻¹|^4 = ((s.inUnits w j)⁻¹)^4 by
    rw [show 4 = 2*2 from rfl,pow_mul,pow_mul,sq_abs]] at h
  have hi := mul_le_mul_of_nonneg_left hv (scale_pos o hD j).le
  rw [←mul_assoc] at hi
  have hn' := hi.trans (mul_le_mul_of_nonneg_right (uSq_d ha hh he) o.pp.le)
  have hs := mul_le_mul h hn'
    (mul_nonneg (scale_pos o hD j).le (sum_nonneg fun _ _ => sq_nonneg _))
    (by positivity)
  linarith only [hs]

theorem total_mass (w : Move s.data) (hr : s.q.Rows s.rows s.c₁ C μ) (hag : o.Agrees K s)
    (ha : 1/L N ≤ o.a) (hD : 1 < D) :
    B1 (normals w) (weights w o D) ≤ (2/s.c₁)^4 * eta N D^2 * o.a * o.p * o.Q := by
  unfold B1
  rw [← sum_subset (subset_univ (rows64 w o)) (by intro j _ hj; simp [weights,hj])]
  refine (sum_le_sum fun j hj => normal_mass hr hag ha hD hj).trans ?_
  rw [← mul_sum]
  have hp := o.pp
  have he := o.ap
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg
    (fun j hj => (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hj).1).1).1)
    (fun j hj _ => (o.q_pos hj).le)

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! §10. The signed sum of (64), simultaneously for all tests. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Slicing.Frame Finset Matrix Gauss LiftEnergy OrderData Lift
open scoped Classical
variable {N n k a b m J : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {j : Fin k}
  {D C μ : ℝ} {K : Finset (Fin n)} {r : Proposal s.q s.rows}
  (u : Signing s w r) {d : LogData n k} (t : d.Test)

def signedForm (o : OrderData N n k) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun Y := ∑ j ∈ rows64 w o, ((s.d.v j ⬝ᵥ Y)/w.g j)*F64 (u.test64 t j)
  map_add' x y := by simp only [dotProduct_add,add_div,add_mul,sum_add_distrib]
  map_smul' a x := by
    simp only [dotProduct_smul,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem signedForm_apply (o : OrderData N n k) (Y : Fin n → ℝ) :
    signedForm u t o Y = ∑ j ∈ rows64 w o, ((s.d.v j ⬝ᵥ Y)/w.g j)*F64 (u.test64 t j) :=
  rfl

theorem scalar_identity (b : Correction.Chain o m J) (hD : 1 < D)
    (he : b.A = o.restrict K) (hr : s.q.Rows s.rows s.c₁ C μ)
    (hag : o.Agrees K s) (hm : o.M ≤ T N) (Y : Fin n → ℝ) :
    (∑ j, weights w o D j * ((b.freeze D).D *ᵥ Y) j *
      F64 (normals w j ⬝ᵥ t.D, Real.sqrt (quad t.S (normals w j)))) =
      signedForm u t o Y := by
  rw [← sum_subset (subset_univ (rows64 w o)) (by intro j _ hj; simp [weights,hj]),
    signedForm_apply]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨hb,hn⟩ := mem_inter.mp hj
  have ho := (mem_filter.mp hn).1
  have hB := (mem_sdiff.mp hb).1
  have hc := o.Bplus_subset_C hm (o.B_subset_Bplus hB)
  have ha : b.A j = s.rows.c j := by rw [he,hag j (mem_filter.mp hB).1 ho]
  have hd : ((b.freeze D).D *ᵥ Y) j =
      (∑ i, s.rows.c j i*Y i) / Real.sqrt (o.uSq D j) := by
    simp only [Matrix.mulVec,dotProduct,b.scaled D j hc,ha,div_mul_eq_mul_div,← sum_div]
  rw [normal_test u,weights,ite_eq_left hj,hd,← MaxInput.test_ratio w hr ho]
  have ht := Real.sqrt_pos.mpr (scale_pos o hD j)
  rw [div_mul_div_comm,mul_comm (s.inUnits w j),mul_div_mul_left _ _ ht.ne']

theorem bound_signedForm {U : ℝ} {O : Operator a b k U} {H : Seminorm ℝ (Blocks a b)}
    (h : O.Tested (normals w) (weights w o D) H) (hU : 0 ≤ U)
    (B : Correction.Chain o m J) (hD : 1 < D)
    (he : B.A = o.restrict K) (hr : s.q.Rows s.rows s.c₁ C μ)
    (hag : o.Agrees K s) (hm : o.M ≤ T N) {Y : Fin n → ℝ} {x : Blocks a b}
    (hx : O.A x = (B.freeze D).D *ᵥ Y) {c : ℝ} (hc : H x ≤ c) :
    |signedForm u t o Y| ≤ testBudget (normals w) (weights w o D) U * c * Real.sqrt t.N := by
  have ht := h x t.D t.S t.ok.2.1
  rw [hx,scalar_identity u t B hD he hr hag hm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (testBudget_nn _ _ hU)) (Real.sqrt_nonneg _))

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! §10. Two raw errors, two fixed corrections, and the joint variable lift. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Finset Matrix Gauss LiftEnergy OrderData Lift LateSign
open Slicing.Body (signingConstant)
open scoped Classical
variable {N n k m J : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data}
  {D C μ : ℝ} {K : Finset (Fin n)} {r : Proposal s.q s.rows}
  {d : LogData n k} (u : Signing s w r) (t : d.Test)
  (B : Correction.Chain o m J) (g : ℕ → o.Component)
  (p : o.Component → Submodule ℝ (X (Width n k J)))
  (e : Fin k ↪ Fin ((o.scales.card+1)*Width n k J))

def SignedTests (w : Move s.data) (B : Correction.Chain o m J) (D : ℝ)
    (g : ℕ → o.Component) (p : o.Component → Submodule ℝ (X (Width n k J)))
    (e : Fin k ↪ Fin ((o.scales.card+1)*Width n k J)) (H : Seminorms p) :=
  let A := Operator.joint o (B.freeze D) g
  Tested p (Operator.raw _ _ e) (A.fixed p) A (normals w) (weights w o D) H

theorem signedTests_exist (w : Move s.data) (D : ℝ) :
    ∃ H, SignedTests w B D g p e H :=
  choose_tests _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)

def jointRate (s : MaxInput N n k ι) :=
  112000 * signingConstant * scalarConstant 1000 * (2/s.c₁)^2

def jointValue (w : Move s.data) (o : OrderData N n k) (D R : ℝ) :=
  112000 * signingConstant * testBudget (normals w) (weights w o D) 1 * Real.sqrt R

set_option maxHeartbeats 800000 in
theorem signed_joint (hD : 1 < D)
    (he : B.A = o.restrict K) (hr : s.q.Rows s.rows s.c₁ C μ)
    (hag : o.Agrees K s) (hm : o.M ≤ T N) {H : Seminorms p}
    (h : SignedTests w B D g p e H)
    {Y ξ : Fin n → ℝ} {x y : o.Component → X (Width n k J)}
    (hx : (assemble _ _).symm x ∘ e = (B.freeze D).D *ᵥ ξ)
    (hy : Y = Operator.total o (B.freeze D) g (proj p x) + Operator.total o (B.freeze D) g y)
    (h₁ : H.raw x ≤ 2 * (signingConstant * semiBound 2))
    (h₂ : H.fixed x ≤ 2 * (signingConstant * semiBound 2))
    (h₃ : H.lift y ≤ 2 * (signingConstant * semiBound 1)) :
    |signedForm u t o (ξ-Y)| ≤ jointValue w o D t.N := by
  unfold SignedTests at h
  have hraw := bound_signedForm u t h.raw (by norm_num) B hD he hr hag hm
    (Y:=ξ) (x:=x) hx h₁
  have hfix := bound_signedForm u t h.fixed (by norm_num) B hD he hr hag hm
    (Y:=Operator.total o (B.freeze D) g (proj p x)) (x:=x) rfl h₂
  have hvar := bound_signedForm u t h.lift (by norm_num) B hD he hr hag hm
    (Y:=Operator.total o (B.freeze D) g y) (x:=y) rfl h₃
  rw [hy,map_sub,map_add]
  exact (abs_sub _ _).trans ((add_le_add hraw
    ((abs_add_le _ _).trans (add_le_add hfix hvar))).trans_eq (by
      unfold jointValue testBudget semiBound
      norm_num
      ring))

theorem jointValue_bound (w : Move s.data) (hr : s.q.Rows s.rows s.c₁ C μ) (hag : o.Agrees K s)
    (ha : 1/L N ≤ o.a) (hD : 1 < D) {R : ℝ} (hR : 0 ≤ R) :
    jointValue w o D R ≤ jointRate s * eta N D * Real.sqrt (o.Q * (o.a*o.p*R)) := by
  have he := eta_pos (T_strict o) hD
  have hc := Slicing.Body.signingConstant_pos
  have hs := Slicing.Body.meanAbs_pos
  have hq := o.Q_nn
  have hp := o.pp
  have ht := o.ap
  have hn : 0 ≤ scalarConstant 1000 := by unfold scalarConstant; positivity
  have h : Real.sqrt (B1 (normals w) (weights w o D))*Real.sqrt R ≤
      (2/s.c₁)^2 * eta N D * Real.sqrt (o.Q * (o.a*o.p*R)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (B1_nonneg _ _),Real.sq_sqrt hR,Real.sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_right (total_mass w hr hag ha hD) hR).trans_eq (by ring)
  unfold jointValue jointRate testBudget
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ 112000*signingConstant*scalarConstant 1000 by positivity)]

end Slicing.Paper.Outgoing
end
end
