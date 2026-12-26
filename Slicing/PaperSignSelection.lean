module

public import Slicing.PaperReservedPass

@[expose] public section

/-! # §9.1. Matching by blocks and summing the errors on preceding rows -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Lift OrderData Slicing.Manuscript.MatrixDrop
variable {N n m k J : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {C : ℝ}
  {f : Correction.Frozen k m n J} {g : ℕ → o.Component}
  {p : ℕ → Submodule ℝ (X (n+k))}
  {x : Fin n → ℝ} {ε : Vertex n} {y : o.Component → X (Width n k J)}
  {d : LogData n k} {t : d.Test}

def blockGap (f : Correction.Frozen k m n J) (ξ : Fin n → ℝ)
    (z u : ℕ → Fin (n+k) → ℝ) (a : Fin n → ℝ) (i : ℕ) :=
  a ⬝ᵥ (f.block i *ᵥ (z i + u i)) - a ⬝ᵥ (f.P i *ᵥ ξ)

theorem gap_sum (f : Correction.Frozen k m n J) (ξ : Fin n → ℝ)
    (z u : ℕ → Fin (n+k) → ℝ) (a : Fin n → ℝ) :
    ∑ i ∈ range (J+1), blockGap f ξ z u a i =
      a ⬝ᵥ (LiftEnergy.liftSum f z + LiftEnergy.liftSum f u - (1-R (f.base J)) *ᵥ ξ) := by
  simp only [blockGap,LiftEnergy.liftSum,mulVec_add,dotProduct_add,dotProduct_sub,
    sum_sub_distrib,sum_add_distrib,dotProduct_sum]
  rw [← f.P_sum,sum_mulVec,dotProduct_sum]

theorem component_match
    (h : Matched (groupedSpace o g p J) (grouped o f g) (signedColumns o f g) x ε w C t y)
    (c : o.Component) (j : Fin k) (hj : j ∈ o.candidates (s.nonfalls w) (o.component c))
    (hg : 1/4 < |(s.d.v j ⬝ᵥ t.D) / w.g j|) :
    let z := extracted o g (J:=J) (k:=k) (fixed (groupedSpace o g p J) (signedColumns o f g) x ε)
    let u := extracted o g (J:=J) (k:=k) y
    (∑ i ∈ range (J+1) with g i = c, blockGap f (point ε-x) z u (s.rows.c j) i) = 0 := by
  intro z u
  have hm := h.large c j hj hg
  rw [grouped_raw,correction,WithLp.ofLp_add,mulVec_add,
    grouped_eval o f g (fixed (groupedSpace o g p J) (signedColumns o f g) x ε) c,
    grouped_eval o f g y c] at hm
  simp only [blockGap,sum_sub_distrib,← dotProduct_sum,mulVec_add,sum_add_distrib]
  exact sub_eq_zero.mpr hm


theorem fixed_match {b : Correction.Chain o m J} {D : ℝ} {falls : Finset (Fin k)}
    (h : Matched (groupedSpace o g (b.fixed D falls) J) (grouped o (b.freeze D) g)
      (signedColumns o (b.freeze D) g) x ε w C t y)
    (j : Fin k) (hj : j ∈ o.heavy ∪ falls) (i : ℕ) (hi : i ≤ J)
    (hn : j ∉ b.preceding i) :
    let z := extracted o g (J:=J) (k:=k) (fixed (groupedSpace o g (b.fixed D falls) J)
      (signedColumns o (b.freeze D) g) x ε)
    let u := extracted o g (J:=J) (k:=k) y
    blockGap (b.freeze D) (point ε-x) z u (b.A j) i = 0 := by
  intro z u
  have hs : j ∈ b.selected falls i := mem_sdiff.mpr ⟨hj,hn⟩
  have hz := extracted_fixed o g (b.fixed D falls) (b.freeze D) x ε i hi
  have hu := extracted_kernel o g (b.fixed D falls) (J:=J) (v:=y) h.kernel i hi
  unfold blockGap
  rw [mulVec_add,dotProduct_add,(b.freeze D).variable_zero (b.selected falls i) b.A i hs _ hu,
    add_zero]
  exact sub_eq_zero.mpr ((congrArg (fun a => b.A j ⬝ᵥ ((b.freeze D).block i *ᵥ a)) hz).trans
    ((b.freeze D).fixed_match (b.selected falls i) b.A i hi hs _))


theorem fiber_gap (g : ℕ → o.Component) (v : ℕ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ c, (∑ i ∈ range (J+1) with g i = c, v i) = 0 ∨
      ∀ i ≤ J, g i = c → |v i| ≤ δ) :
    |∑ i ∈ range (J+1), v i| ≤ ((J+1:ℕ):ℝ)*δ := by
  have he : ((J+1:ℕ):ℝ)*δ = ∑ _i ∈ range (J+1), δ := by simp
  rw [he,← Finset.sum_fiberwise (range (J+1)) g v,
    ← Finset.sum_fiberwise (range (J+1)) g (fun _ => δ)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  rcases h c with hc|hc
  · rw [hc,abs_zero]
    exact sum_nonneg fun _ _ => hδ
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    exact hc i (Nat.le_of_lt_succ (mem_range.mp hi)) hg


/-- Outside the preceding lists the heavy and fallen rows are matched
block by block. On the other rows, there is one equation per component. -/
theorem matching_gap {b : Correction.Chain o m J} {D δ : ℝ} {falls : Finset (Fin k)}
    (h : Matched (groupedSpace o g (b.fixed D falls) J) (grouped o (b.freeze D) g)
      (signedColumns o (b.freeze D) g) x ε w C t y)
    (j : Fin k) (hδ : 0 ≤ δ)
    (hj : j ∈ o.heavy ∪ falls ∨
      b.A j = s.rows.c j ∧ 1/4 < |(s.d.v j ⬝ᵥ t.D) / w.g j| ∧
        ∀ i ≤ J, j ∉ b.preceding i → j ∈ o.candidates (s.nonfalls w) (o.component (g i))) :
    let f := b.freeze D
    let z := extracted o g (J:=J) (k:=k) (fixed (groupedSpace o g (b.fixed D falls) J)
      (signedColumns o f g) x ε)
    let u := extracted o g (J:=J) (k:=k) y
    (∀ i ≤ J, j ∈ b.preceding i → |blockGap f (point ε-x) z u (b.A j) i| ≤ δ) →
    |b.A j ⬝ᵥ (LiftEnergy.liftSum f z + LiftEnergy.liftSum f u -
      (1-R (f.base J)) *ᵥ (point ε-x))| ≤ ((J+1:ℕ):ℝ)*δ := by
  intro f z u hprior
  rw [← gap_sum]
  apply fiber_gap g _ hδ
  intro c
  rcases hj with hj|⟨he,hg,hc⟩
  · right
    intro i hi _
    by_cases hp : j ∈ b.preceding i
    · exact hprior i hi hp
    · have hz : blockGap f (point ε-x) z u (b.A j) i = 0 := fixed_match h j hj i hi hp
      rw [hz,abs_zero]
      exact hδ
  · by_cases hh : j ∈ o.candidates (s.nonfalls w) (o.component c)
    · left
      rw [he]
      exact component_match h c j hh hg
    · right
      intro i hi hi'
      apply hprior i hi
      by_contra hp
      exact hh (hi' ▸ hc i hi hp)

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §9.1. Scalar tests in the joint signing and their dual norm bounds -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Lift OrderData Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise
variable {N n m k J r : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {C μ B : ℝ} {I : Finset (Fin n)}
  {p : ℕ → Submodule ℝ (X (n+k))}

section Forms
variable (f : Correction.Frozen k m n J) (g : ℕ → o.Component)

def blockLinear (i : Fin (J+1)) (a : Fin n → ℝ) :
    (o.Component → X (Width n k J)) →ₗ[ℝ] ℝ where
  toFun v := a ⬝ᵥ (f.block i *ᵥ extracted o g (J:=J) (k:=k) v i)
  map_add' v v' := by
    simp only [extracted,dite_eq_left i.isLt,Pi.add_apply,WithLp.ofLp_add,map_add,
      mulVec_add,dotProduct_add]
  map_smul' c v := by
    simp only [extracted,dite_eq_left i.isLt,Pi.smul_apply,WithLp.ofLp_smul,map_smul,
      mulVec_smul,dotProduct_smul,RingHom.id_apply]

def forms (A : Fin r → Fin n → ℝ) (j : Fin ((J+1)*r)) :
    StrongDual ℝ (o.Component → X (Width n k J)) :=
  let t := finProdFinEquiv.symm j
  (blockLinear f g t.1 (A t.2)).toContinuousLinearMap

theorem form_apply (A : Fin r → Fin n → ℝ) (i : Fin (J+1)) (j : Fin r)
    (v : o.Component → X (Width n k J)) :
    forms f g A (finProdFinEquiv (i,j)) v =
      A j ⬝ᵥ (f.block i *ᵥ extracted o g (J:=J) (k:=k) v i) := by
  simp only [forms,Equiv.symm_apply_apply]
  rfl

theorem form_norm (A : Fin r → Fin n → ℝ) (i : Fin (J+1)) (j : Fin r)
    {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x, (A j ⬝ᵥ (f.block i *ᵥ x))^2 ≤ t^2 * normSq x) :
    euclidNorm (forms f g A (finProdFinEquiv (i,j))) ≤ t := by
  apply ContinuousLinearMap.opNorm_le_bound _ ht
  intro x
  let v := unpack (o.scales.card+1) (Width n k J) x
  let u := extracted o g (J:=J) (k:=k) v
  have hu : normSq (u i) ≤ ‖x‖^2 := by
    rw [← unpack_energy (d:=o.scales.card+1) (m:=Width n k J)]
    exact (single_le_sum (s:=range (J+1)) (f:=fun l => normSq (u l))
      (fun _ _ => normSq_nn _) (mem_range.mpr i.isLt)).trans (extracted_total o g (k:=k) v)
  change ‖forms f g A (finProdFinEquiv (i,j)) v‖ ≤ _
  rw [form_apply,Real.norm_eq_abs]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,mul_pow]
  exact (h _).trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))

end Forms


section Bodies
variable (f : Correction.Frozen k m n J) (g : ℕ → o.Component)
  (A : Fin r → Fin n → ℝ) (p : ℕ → Submodule ℝ (X (n+k)))

def emptyTests (d b : ℕ) (i : Fin 0) : Seminorm ℝ (Blocks d b) := Fin.elim0 i

def liftBody (B : ℝ) :=
  constraints (emptyTests _ _) (forms f g A) B (L N)

def signedBody (B : ℝ) :=
  extraBody (emptyTests _ _) (forms f g A) (groupedSpace o g p J) B (L N)

theorem lift_body (hb : 0 ≤ B) : Lift.Body (liftBody f g A B) :=
  constraints_body _ _ hb o.hl (fun i => Fin.elim0 i)

theorem signed_body (hb : 0 ≤ B) : Lift.Body (signedBody f g A p B) :=
  extraBody_body _ _ _ hb o.hl (fun i => Fin.elim0 i)

theorem lift_loss (hb : 0 ≤ B) (hr : (((J+1)*r:ℕ):ℝ) ≤ Real.exp (B*L N)) :
    (law (o.scales.card+1) (Width n k J)).real
      (res (groupedSpace o g p J) ⁻¹' liftBody f g A B)ᶜ ≤ 1/1000 :=
  constraints_kernel_loss _ _ _ hb o.hl hr (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem signed_loss (hb : 0 ≤ B) (hr : (((J+1)*r:ℕ):ℝ) ≤ Real.exp (B*L N)) :
    (law (o.scales.card+1) (Width n k J)).real (signedBody f g A p B)ᶜ ≤ 1/500 :=
  extraBody_loss _ _ _ hb o.hl hr (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)


theorem scalar_of_lift {v : o.Component → X (Width n k J)}
    (hv : v ∈ signingConstant • liftBody f g A B)
    (i : Fin (J+1)) (j : Fin r) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x, (A j ⬝ᵥ (f.block i *ᵥ x))^2 ≤ t^2 * normSq x) :
    |A j ⬝ᵥ (f.block i *ᵥ extracted o g (J:=J) (k:=k) v i)| ≤
      signingConstant*(formBound B (L N)*t) := by
  have hh := (mem_scaled_constraints _ (forms f g A) signingConstant_pos.le hv).2
    (finProdFinEquiv (i,j))
  rw [form_apply] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (form_norm f g A i j ht h)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) signingConstant_pos.le)

theorem signed_parts {v : o.Component → X (Width n k J)}
    (hv : v ∈ signingConstant • signedBody f g A p B) :
    v ∈ signingConstant • liftBody f g A B ∧
      proj (groupedSpace o g p J) v ∈ signingConstant • liftBody f g A B := by
  obtain ⟨v,⟨h,h'⟩,rfl⟩ := Set.mem_smul_set.mp hv
  exact ⟨Set.mem_smul_set.mpr ⟨v,h,rfl⟩,Set.mem_smul_set.mpr
    ⟨proj (groupedSpace o g p J) v,h',(proj_smul _ _ _).symm⟩⟩

end Bodies


theorem gap_bound {f : Correction.Frozen k m n J} {g : ℕ → o.Component}
    {A : Fin r → Fin n → ℝ} {v : o.Component → X (Width n k J)}
    {x : Fin n → ℝ} {ε : Vertex n}
    (hv : v ∈ signingConstant • liftBody f g A B)
    (he : errorVec (signedColumns o f g) x ε ∈ signingConstant • signedBody f g A p B)
    (i : Fin (J+1)) (j : Fin r) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x, (A j ⬝ᵥ (f.block i *ᵥ x))^2 ≤ t^2 * normSq x) :
    let z := extracted o g (J:=J) (k:=k) (fixed (groupedSpace o g p J) (signedColumns o f g) x ε)
    let u := extracted o g (J:=J) (k:=k) v
    |blockGap f (point ε-x) z u (A j) i| ≤ 3*(signingConstant*(formBound B (L N)*t)) := by
  intro z u
  obtain ⟨he,hz⟩ := signed_parts f g A p he
  have h₁ := scalar_of_lift f g A he i j ht h
  have h₂ := scalar_of_lift f g A hz i j ht h
  have h₃ := scalar_of_lift f g A hv i j ht h
  have hi := Nat.le_of_lt_succ i.isLt
  rw [extracted_error o f g x ε i hi,mulVec_mulVec,f.maps i hi] at h₁
  rw [blockGap,mulVec_add,dotProduct_add]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₂ h₃)) h₁).trans_eq
    (by ring))

theorem preceding_norm (b : Correction.Chain o m J) (D : ℝ)
    (i : Fin (J+1)) (j : Fin k) (hj : j ∈ b.preceding i)
    (hh : (b.freeze D).ρ*(b.freeze D).h i ≤ 1/L N^12) (x : Fin (n+k) → ℝ) :
    (b.A j ⬝ᵥ ((b.freeze D).block i *ᵥ x))^2 ≤ (1/L N^6)^2*normSq x := by
  let f := b.freeze D
  have hi := Nat.le_of_lt_succ i.isLt
  have h := Correction.eq56_preceding f.D (Correction.initial i) _
    (f.P_psd i hi) (f.hp i hi) (f.prev_psd i) (f.P_le i) f.hρ (f.prior_bound i) x
  let v := f.prior i *ᵥ (f.block i *ᵥ x)
  have hv : v j ^2 ≤ normSq v := by
    rw [sq]
    exact single_le_sum (s:=univ) (f:=fun l => v l*v l)
      (fun _ _ => mul_self_nonneg _) (mem_univ j)
  have he : v j = b.A j ⬝ᵥ ((b.freeze D).block i *ᵥ x) := by
    change (b.freeze D).prior i j ⬝ᵥ _ = _
    rw [b.prior_row D hj]
  rw [← he,div_pow,one_pow,← pow_mul]
  exact hv.trans (h.trans (mul_le_mul_of_nonneg_right hh (normSq_nn _)))


theorem scalar_matching_gap {b : Correction.Chain o m J} {D : ℝ} {falls : Finset (Fin k)}
    {g : ℕ → o.Component} {d : LogData n k} {t : d.Test}
    {y : o.Component → X (Width n k J)} {x : Fin n → ℝ} {ε : Vertex n}
    (h : Matched (groupedSpace o g (b.fixed D falls) J) (grouped o (b.freeze D) g)
      (signedColumns o (b.freeze D) g) x ε w C t y)
    (hy : y ∈ signingConstant • liftBody (b.freeze D) g b.A B)
    (he : errorVec (signedColumns o (b.freeze D) g) x ε ∈
      signingConstant • signedBody (b.freeze D) g b.A (b.fixed D falls) B)
    (hh : ∀ i ≤ J, (b.freeze D).ρ*(b.freeze D).h i ≤ 1/L N^12)
    (j : Fin k)
    (hj : j ∈ o.heavy ∪ falls ∨
      b.A j = s.rows.c j ∧ 1/4 < |(s.d.v j ⬝ᵥ t.D) / w.g j| ∧
        ∀ i ≤ J, j ∉ b.preceding i → j ∈ o.candidates (s.nonfalls w) (o.component (g i))) :
    let f := b.freeze D
    let z := extracted o g (J:=J) (k:=k) (fixed (groupedSpace o g (b.fixed D falls) J)
      (signedColumns o f g) x ε)
    let u := extracted o g (J:=J) (k:=k) y
    |b.A j ⬝ᵥ (LiftEnergy.liftSum f z + LiftEnergy.liftSum f u -
      (1-R (f.base J)) *ᵥ (point ε-x))| ≤
        ((J+1:ℕ):ℝ)*(3*(signingConstant*(formBound B (L N)*(1/L N^6)))) := by
  have hl := o.lp
  have hs := signingConstant_pos
  refine matching_gap h j (by unfold formBound; positivity) hj ?_
  intro i hi hp
  let l : Fin (J+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  exact gap_bound hy he l j (by positivity) (preceding_norm b D l j hp (hh i hi))


/-- Add the block scalar constraints before the two signings. The
remaining body may contain additional quadratic or truncated tests. -/
def scalarSetup (f : Correction.Frozen k m n J) (g : ℕ → o.Component)
    (p : ℕ → Submodule ℝ (X (n+k))) (w : Move s.data)
    (c : Fin n → ℝ) (A : Fin r → Fin n → ℝ) (B : ℝ)
    (hb : 0 ≤ B) (hc : (((J+1)*r:ℕ):ℝ) ≤ Real.exp (B*L N))
    (hp : o.Prepared C) (ha : o.a ≤ 1/T N) (hC : C*T N ≤ L N)
    {face : Finset (Fin n)} (hJ : o.Agrees face s) (hr : s.q.Rows s.rows s.c₁ C μ)
    (hm : o.M ≤ T N) (ha' : 1/L N ≤ o.a)
    (hf : ∀ j ∈ o.recent, 1/L N^80 ≤ o.f j)
    (ht : ∀ i ∈ I, f.test i ≤ 1)
    {G : Set (o.Component → X (Width n k J))} (hG : Lift.Body G)
    (hl : (law (o.scales.card+1) (Width n k J)).real Gᶜ ≤ 1/20) :
    Setup f g p w I C μ where
  c := c
  A := G ∩ signedBody f g A p B
  K := liftBody f g A B
  hp := hp
  ha := ha
  hC := hC
  hJ := ⟨face,hJ⟩
  hr := hr
  hm := hm
  ha' := ha'
  hf := hf
  hK := lift_body f g A hb
  hA := hG.inter (signed_body f g A p hb)
  hsmall := lift_loss f g A p hb hc
  hother := by
    rw [Set.compl_inter]
    exact (MeasureTheory.measureReal_union_le _ _).trans
      ((add_le_add hl (signed_loss f g A p hb hc)).trans (by norm_num))
  test := ht

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §9.1. Candidate coverage and matching on the dyadic chain -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Lift OrderData Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise
variable {N n m k : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {C B D : ℝ}
  (u : Correction.Dyadic o) (hD : 1 < D) (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)

theorem candidate_of_not_preceding {E : Finset (Fin k)} {j : Fin k}
    (hj : j ∈ (o.Bplus \ o.heavy) ∩ E) (i : ℕ) (hi : i ≤ u.last)
    (hn : j ∉ (u.chain hD incl A₀).preceding i) :
    j ∈ o.candidates E (o.component (u.group i)) := by
  obtain ⟨hb,he⟩ := mem_inter.mp hj
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨hb,?_⟩,he⟩
  rw [u.group_index i hi]
  by_cases h : i ≤ u.r + 2
  · rw [Nat.sub_eq_zero_of_le h]
    simpa only [F,pow_zero,Fhat] using min_le_left (1:ℝ) (max (o.f j) (T N * o.d j))
  rcases i with _|_|i
  · omega
  · omega
  change j ∉ u.cumulative (i+1) at hn
  rw [Correction.Dyadic.cumulative,ite_eq_right (show ¬i ≤ u.r by omega)] at hn
  rw [show i+2-(u.r+2) = i-(u.r+1)+1 by omega,F_succ]
  exact le_of_not_gt fun hh => hn (mem_union_right _ (mem_filter.mpr ⟨hb,hh⟩))

variable {d : LogData n k} {t : d.Test} {falls : Finset (Fin k)}
  {x : Fin n → ℝ} {ε : Vertex n}
  {y : o.Component → X (Width n k u.last)}

def MatchingRow (o : OrderData N n k) (w : Move s.data) (t : d.Test) (falls : Finset (Fin k))
    (j : Fin k) : Prop :=
  j ∈ o.heavy ∪ falls ∨
    j ∈ (o.Bplus \ o.heavy) ∩ s.nonfalls w ∧ 1/4 < |(s.d.v j ⬝ᵥ t.D) / w.g j|


/-- Heavy rows and falls are handled by the fixed projections. The same
estimate holds on every nonheavy nonfall in B⁺ with a large test. -/
theorem dyadic_match (ha : o.a ≤ 1) (hm : o.M ≤ T N)
    (heq : ∀ j ∈ o.Bplus, (u.chain hD incl A₀).A j = s.rows.c j) :
    let b := u.chain hD incl A₀
    let f := b.freeze D
    let p := b.fixed D falls
    Matched (groupedSpace o u.group p u.last) (grouped o f u.group)
      (signedColumns o f u.group) x ε w C t y →
    y ∈ signingConstant • liftBody f u.group b.A B →
    errorVec (signedColumns o f u.group) x ε ∈ signingConstant • signedBody f u.group b.A p B →
    let z := extracted o u.group (J:=u.last) (k:=k)
      (fixed (groupedSpace o u.group p u.last) (signedColumns o f u.group) x ε)
    let v := extracted o u.group (J:=u.last) (k:=k) y
    ∀ j, MatchingRow o w t falls j →
      |b.A j ⬝ᵥ (LiftEnergy.liftSum f z + LiftEnergy.liftSum f v -
        (1-R (f.base u.last)) *ᵥ (point ε-x))| ≤
        33*T N*(signingConstant*(formBound B (L N)*(1/L N^6))) := by
  intro b f p h hy he z v j hj
  have hh := b.price_height D u.group hD hm (u.group_height D)
  refine (scalar_matching_gap h hy he hh j ?_).trans ?_
  · rcases hj with hj|⟨hj,hg⟩
    · exact Or.inl hj
    · exact Or.inr ⟨heq j (mem_sdiff.mp (mem_inter.mp hj).1).1,hg,
        candidate_of_not_preceding u hD incl A₀ hj⟩
  · have hs := signingConstant_pos
    have hl := o.lp
    exact (mul_le_mul_of_nonneg_right (u.count ha hm)
      (by unfold formBound; positivity)).trans_eq (by ring)

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §9.1. One scalar family for the current rows, coordinates and old rows -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Lift OrderData
open Slicing.Body (signingConstant)
open scoped Pointwise
variable {N n m k J a b : ℕ} {o : OrderData N n k}
  {f : Correction.Frozen k m n J} {g : ℕ → o.Component}
  {p : ℕ → Submodule ℝ (X (n+k))} {B : ℝ}
  {v : o.Component → X (Width n k J)}

theorem lift_sub {A : Fin a → Fin n → ℝ} {A' : Fin b → Fin n → ℝ}
    (h : ∀ j, ∃ j', A' j' = A j) :
    liftBody f g A' B ⊆ liftBody f g A B := by
  intro z hz
  have hm := (mem_constraints _ (forms f g A')).mp
    (show z ∈ constraints (emptyTests _ _) (forms f g A') B (L N) from hz)
  refine (mem_constraints _ (forms f g A)).mpr ⟨hm.1,?_⟩
  intro l
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective l
  obtain ⟨j',he⟩ := h j
  have heq : forms f g A (finProdFinEquiv (i,j)) =
      forms f g A' (finProdFinEquiv (i,j')) := by
    simp only [forms,Equiv.symm_apply_apply,he]
  rw [heq]
  exact hm.2 _

theorem signed_sub {A : Fin a → Fin n → ℝ} {A' : Fin b → Fin n → ℝ}
    (h : ∀ j, ∃ j', A' j' = A j) :
    signedBody f g A' p B ⊆ signedBody f g A p B :=
  fun z hz => ⟨lift_sub (f:=f) (g:=g) (B:=B) h hz.1,
    lift_sub (f:=f) (g:=g) (B:=B) h
      (show proj (groupedSpace o g p J) z ∈ liftBody f g A' B from hz.2)⟩

def stacked (A : Fin a → Fin n → ℝ) (Aold : Fin b → Fin n → ℝ) :=
  Fin.append A (Fin.append (fun i : Fin n => Pi.single i 1) Aold)

section
variable {A : Fin a → Fin n → ℝ} {Aold : Fin b → Fin n → ℝ}

theorem stacked_left (j : Fin a) : ∃ l, stacked A Aold l = A j :=
  ⟨_,Fin.append_left _ _ j⟩

theorem stacked_mid (i : Fin n) : ∃ l, stacked A Aold l = Pi.single i 1 := by
  refine ⟨Fin.natAdd a (Fin.castAdd b i),?_⟩
  rw [stacked,Fin.append_right,Fin.append_left]

theorem stacked_right (j : Fin b) : ∃ l, stacked A Aold l = Aold j := by
  refine ⟨Fin.natAdd a (Fin.natAdd n j),?_⟩
  rw [stacked,Fin.append_right,Fin.append_right]


theorem unstack_lift (hv : v ∈ signingConstant • liftBody f g (stacked A Aold) B) :
    v ∈ signingConstant • liftBody f g A B ∧
    v ∈ signingConstant • liftBody f g (fun i : Fin n => Pi.single i 1) B ∧
    v ∈ signingConstant • liftBody f g Aold B := by
  obtain ⟨z,hz,rfl⟩ := Set.mem_smul_set.mp hv
  exact ⟨Set.mem_smul_set.mpr ⟨z,lift_sub stacked_left hz,rfl⟩,
    Set.mem_smul_set.mpr ⟨z,lift_sub stacked_mid hz,rfl⟩,
    Set.mem_smul_set.mpr ⟨z,lift_sub stacked_right hz,rfl⟩⟩

theorem unstack_signed (hv : v ∈ signingConstant • signedBody f g (stacked A Aold) p B) :
    v ∈ signingConstant • signedBody f g A p B ∧
    v ∈ signingConstant • signedBody f g (fun i : Fin n => Pi.single i 1) p B ∧
    v ∈ signingConstant • signedBody f g Aold p B := by
  obtain ⟨z,hz,rfl⟩ := Set.mem_smul_set.mp hv
  exact ⟨Set.mem_smul_set.mpr ⟨z,signed_sub stacked_left hz,rfl⟩,
    Set.mem_smul_set.mpr ⟨z,signed_sub stacked_mid hz,rfl⟩,
    Set.mem_smul_set.mpr ⟨z,signed_sub stacked_right hz,rfl⟩⟩

end
end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # Section 9.1, page 24. The fixed lift and the remaining rows -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset Matrix Correction Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions (frobSq)
variable {N n k m J : ℕ} {D C M V : ℝ} (o : OrderData N n k)
    (f : Correction.Frozen k m n J) {A Aold : Fin k → Fin n → ℝ}
    {Y : Fin n → ℝ}

theorem fixed_pointwise (hD : 1 < D)
    (hrow : ∀ j ∈ o.C, ∀ i, f.D j i = A j i / Real.sqrt (o.uSq D j))
    (hpoint : ∀ j ∈ o.C, ((f.D *ᵥ Y) j)^2 ≤ C) (j : Fin k) (hj : j ∈ o.C) :
    (A j ⬝ᵥ Y)^2 ≤ C * o.uSq D j := by
  have he : (f.D *ᵥ Y) j = A j ⬝ᵥ Y / Real.sqrt (o.uSq D j) := by
    simp only [mulVec,dotProduct,hrow j hj,div_mul_eq_mul_div,← sum_div]
  have h := hpoint j hj
  rw [he,div_pow,Real.sq_sqrt (scale_pos o hD j).le] at h
  exact (div_le_iff₀ (scale_pos o hD j)).mp h

theorem old_out (ha : 1/L N ≤ o.a) (hC : 0 ≤ C) {old : Finset (Fin k)}
    (ho : rows Aold old Y ≤ C*o.p/L N^20 * (∑ i, Y i^2))
    (hu : rows A (o.recent \ o.C) Y ≤ C*o.a*o.p/T N^5 * (∑ i, Y i^2)) :
    rows Aold old Y + rows A (o.recent \ o.C) Y ≤
      (2*C)*(o.a*o.p*(∑ i, Y i^2))/T N^5 := by
  have hl := o.lp
  have ht := o.tp
  have hp := o.pp
  have h₁ : 1/L N^20 ≤ o.a/T N^5 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ T N^5))
    field_simp
    exact (pow_le_pow_left₀ ht.le (T_le_L o) 5).trans (pow_le_pow_right₀ o.hl (by decide))
  have h₂ : C*o.p/L N^20 ≤ C*o.a*o.p/T N^5 := by
    have h := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hC hp.le)
    rw [← mul_div_assoc,mul_one,← mul_div_assoc, mul_right_comm] at h
    exact h
  refine (add_le_add ho hu).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right h₂
    (sum_nonneg fun _ _ => sq_nonneg _)) le_rfl).trans_eq ?_
  ring

theorem frozen_fixed (p : ℕ → Submodule ℝ (Lift.X (n+k))) (hD : 1 < D) (hC : 0 ≤ C)
    (hrow : ∀ j ∈ o.C, ∀ i, f.D j i = A j i / Real.sqrt (o.uSq D j))
    (hf : normSq Y ≤ C*∑ j ∈ range (J+1), frobSq (f.block j * proj (p j)))
    (hd : normSq (f.D *ᵥ Y) ≤ C*∑ j ∈ range (J+1), frobSq (f.D * f.block j * proj (p j)))
    (hr : o.a*o.p*(∑ j ∈ range (J+1), f.h j * (Module.finrank ℝ (p j):ℝ)) ≤
      M*(eta N D^2*(o.Q + T N*o.a*V)))
    (hr' : (∑ j ∈ range (J+1), (Module.finrank ℝ (p j):ℝ)) ≤
      M*(Real.sqrt (L N/o.a)*o.Q + T N*V)) :
    o.a*o.p*(∑ i, (Y i)^2) ≤ C*M*(eta N D^2*(o.Q + T N*o.a*V)) ∧
    scaled o D A Y ≤ (20*C)*M*(Real.sqrt (L N/o.a)*o.Q + T N*V) := by
  have h₁ := hf.trans (mul_le_mul_of_nonneg_left (f.frob_fixed p) hC)
  have h₂ := hd.trans (mul_le_mul_of_nonneg_left (f.frob_fixed_D p) hC)
  rw [← mul_assoc,mul_comm C 20] at h₂
  refine ⟨fixed_norm o hC ?_ hr,
    fixed_scaled o (by positivity) ((frozen_scaled o f hD hrow).trans h₂) hr'⟩
  simpa only [normSq,dotProduct,sq] using h₁

end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # Section 9.1. Applying (58) directly to the frozen correction maps -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset Matrix Correction OrderData Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions (frobSq)
variable {N n k m J : ℕ} {D C X : ℝ} {d : LogData n k}
    {ι : Type*} {s : MaxInput N n k ι}

set_option maxHeartbeats 800000 in
theorem eq58_frozen (w : Move s.data) (o : OrderData N n k) (t : d.Test)
    (f : Correction.Frozen k m n J) (g : ℕ → o.Component)
    (z u : ℕ → Fin (n+k) → ℝ) (A Aold : Fin k → Fin n → ℝ)
    (old : Finset (Fin k)) (I : ℕ → Finset (Fin k))
    (hl : s.late = true) (hc : 0 ≤ s.cp) (ha : o.a = s.d.a) (hp : o.p = s.d.p)
    (hD : 1 < D) (hX : 0 ≤ X) (hC : 1 ≤ C) (haL : 1/L N ≤ o.a) (ha1 : o.a ≤ 1)
    (hm : o.M ≤ T N) (hJ : ((J+1:ℕ):ℝ) ≤ C*T N)
    (hrow : ∀ j ∈ o.C, ∀ i, f.D j i = A j i / Real.sqrt (o.uSq D j))
    (hρ : f.ρ = o.p/L N^14)
    (hs : ∀ i ≤ J, f.h i ≤ eta N D^2 / (o.p*F (o.component (g i))))
    (he : ∀ b, componentSq o u g (J := J) b ≤
      C*(o.p*F (o.component b)*t.N + o.Q/L N^17))
    (hzero : ∀ i ≤ J, ∀ j ∈ o.heavy, A j ⬝ᵥ (f.block i *ᵥ u i) = 0 ∨ (f.prior i) j = A j)
    (hpoint : ∀ j ∈ o.C, ((f.D *ᵥ liftSum f z) j)^2 ≤ C)
    (hf : normSq (liftSum f z) ≤
      C*∑ j ∈ range (J+1), frobSq (f.block j * proj (f.fixed (I j) A j)))
    (hd : normSq (f.D *ᵥ liftSum f z) ≤
      C*∑ j ∈ range (J+1), frobSq (f.D * f.block j * proj (f.fixed (I j) A j)))
    (hr : o.a*o.p*(∑ j ∈ range (J+1), f.h j * ((I j).card:ℝ)) ≤
      C*(eta N D^2*(o.Q + T N*o.a*w.V)))
    (hr' : (∑ j ∈ range (J+1), ((I j).card:ℝ)) ≤
      C*(Real.sqrt (L N/o.a)*o.Q + T N*w.V))
    (ho : ∀ Y, rows Aold old Y ≤ C*o.p/L N^20 * (∑ i, Y i^2))
    (hu : ∀ Y, rows A (o.recent \ o.C) Y ≤ C*o.a*o.p/T N^5 * (∑ i, Y i^2)) :
    let Y := liftSum f z + liftSum f u
    let E := s.W w o + X
    let B := 126*C^2
    s.d.a*s.d.p*(∑ i, (Y i)^2) ≤
      4*B*(T N^(-2-2*varsigma N D)*E + T N^(-2*varsigma N D)*(s.d.a*s.d.p*t.N)) ∧
    rows A o.C Y + rows Aold old Y + rows A (o.recent \ o.C) Y ≤
      (8*B+4*B^2)*(T N^(-2-2*varsigma N D)*E + T N^(-1-2*varsigma N D)*(s.d.a*s.d.p*t.N)) := by
  intro Y E B
  have hC₀ := zero_le_one.trans hC
  have hlp := o.lp
  have htp := o.tp
  have hap := o.ap
  have hpp := o.pp
  have hq := o.Q_nn
  have hn := t.nn
  have hv := MaxInput.V_nonneg_lift w (ha ▸ o.ap.le)
  have hdim (j : ℕ) : (Module.finrank ℝ (f.fixed (I j) A j):ℝ) ≤ (I j).card :=
    Nat.cast_le.mpr (f.fixed_dim (I j) A j)
  have hd₁ := (mul_le_mul_of_nonneg_left (sum_le_sum (s := range (J+1)) fun j hj =>
    mul_le_mul_of_nonneg_left (hdim j) (f.hp j (Nat.le_of_lt_succ (mem_range.mp hj))).le)
    (mul_pos o.ap o.pp).le).trans hr
  have hd₂ := (sum_le_sum (s := range (J+1)) (fun j _ => hdim j)).trans hr'
  obtain ⟨hb,hb'⟩ := frozen_fixed o f (fun j => f.fixed (I j) A j) hD hC₀ hrow hf hd hd₁ hd₂
  obtain ⟨hc₁,hc₂,hc₃⟩ := frozen_variable o t f u g hD haL ha1 hC₀ hm hC₀ hJ hs he
    hrow (f.price_height o g hD hm hρ hs) hzero
  have hbmax := fixed_pointwise o f hD hrow hpoint
  have ho' := old_out o haL hC₀ (ho Y) (hu Y)
  have hsq : C ≤ C^2 := le_self_pow₀ hC (by decide)
  have hB : 0 ≤ B := by unfold B; positivity
  refine MaxInput.eq58 (Yb := liftSum f z) (Yc := liftSum f u)
    w o t hl hc ha hp hD hX hB haL ha1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hb.trans (mul_le_mul_of_nonneg_right (by unfold B; nlinarith only [hsq,hC₀])
      (by positivity))
  · exact fun j hj => (hbmax j hj).trans (mul_le_mul_of_nonneg_right
      (by unfold B; linarith only [hsq,hC₀]) (scale_pos o hD j).le)
  · exact hb'.trans (mul_le_mul_of_nonneg_right (by unfold B; nlinarith only [hsq,hC₀])
      (by positivity))
  · exact hc₁.trans (mul_le_mul_of_nonneg_right (by unfold B; linarith only [hsq,hC₀])
      (by positivity))
  · exact hc₂.trans (mul_le_mul_of_nonneg_right (by unfold B; linarith only [hsq,hC₀])
      (by positivity))
  · exact hc₃.trans (mul_le_mul_of_nonneg_right (by unfold B; nlinarith only [hsq,hC₀])
      (by positivity))
  · exact ho'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold B; linarith only [hsq,hC₀]) (by positivity)) (by positivity))

end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # §9.1. The frame contribution from old rows and from rows outside C -/
noncomputable section
namespace Slicing.Paper
open Finset LiftEnergy Slicing.Manuscript.Assign
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {c₁ C d : ℝ}

namespace Groups
variable {q : Groups N k ι} {x : RowData n k}

theorem Rows.old_frame (h : q.Rows x c₁ C d) (hl : q.lateStart ≤ q.now) (Y : Fin n → ℝ) :
    rows x.c q.oldRows Y ≤ C*q.p/L N^20 * (∑ i, Y i^2) := by
  let S := q.I.filter (fun i => (q.G i).old N)
  have hw := q.old_weights (S := S) (q.eligible_late hl ▸ filter_subset _ _)
    (fun _ hi => (mem_filter.mp hi).2)
  have hd : (↑S : Set ι).PairwiseDisjoint (fun i => (q.G i).rows) :=
    fun i hi j hj hn => h.disjoint i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hn
  rw [rows,oldRows,sum_biUnion hd]
  refine (sum_le_sum (fun i hi => (h.eq1 i (mem_filter.mp hi).1).matrix Y)).trans ?_
  change (∑ i ∈ S, C*q.w i * ∑ l, Y l^2) ≤ _
  rw [← sum_mul,← mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw h.constants.2.le)
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem recent_below (q : Groups N k ι)
    (hl : q.lateStart ≤ q.now) (hr : q.HighRule) (hd : q.p = 2*q.pAt (q.now-1))
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    {S : Finset ι} (hs : S ⊆ q.I) (ho : ∀ i ∈ S, ¬ (q.G i).old N)
    (hw : ∀ i ∈ S, q.w i < u*q.p) : ∑ i ∈ S, q.w i ≤ 3*u*q.p := by
  have hph (i) (hi : i ∈ S) : q.phaseOne i = false :=
    Bool.eq_false_iff.mpr fun h => ho i hi (q.first_old i (hs hi) h hl).1
  have h1 (i) (hi : i ∈ S) : q.h i = 1 := by
    by_contra hn
    have hh := lt_of_le_of_ne (q.level_bounds i (hs hi)).1 (Ne.symm hn)
    have h := hw i hi
    rw [q.high_weight hr hd i (hs hi) (hph i hi) hh] at h
    exact (not_lt_of_ge ((mul_le_of_le_one_left q.pp.le hu').trans
      (le_mul_of_one_le_right q.pp.le hh.le))) h
  have hg := q.separated hs fun i hi j hj =>
    ⟨(hph i hi).trans (hph j hj).symm,(h1 i hi).trans (h1 j hj).symm⟩
  have hup := mul_nonneg hu q.pp.le
  refine (geometric_sum hg (by norm_num) hup (fun i hi => (q.weight_pos i (hs hi)).le)
    (fun i hi => (hw i hi).le)).trans ?_
  linarith only [hup]

end Groups
namespace OrderData
variable (o : OrderData N n k)

theorem fStar_bound (ha : 1/L N ≤ o.a) (hpl : o.plateau = true → o.a = 1/T N) :
    0 ≤ o.fStar ∧ o.fStar ≤ 1 ∧ o.fStar ≤ o.a/T N^5 := by
  have ht := o.tp
  have hl := o.lp
  rw [fStar]
  split
  next h =>
    refine ⟨by positivity, div_le_self zero_le_one o.hl, ?_⟩
    have hb := Real.pow_div_factorial_le_exp (T N) ht.le 10
    rw [show Real.exp (T N) = L N by exact Real.exp_log hl] at hb
    rw [hpl h,div_div]
    have hs : T N^6 ≤ L N := by
      refine le_trans ?_ hb
      norm_num [Nat.factorial]
      have h₄ : 3628800 ≤ T N^4 := le_trans (by norm_num : (3628800:ℝ) ≤ 100^4)
        (pow_le_pow_left₀ (by norm_num) o.ht _)
      linarith only [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ T N^6 by positivity)]
    convert one_div_le_one_div_of_le (by positivity : 0 < T N^6) hs using 1
    ring
  next =>
    refine ⟨by positivity,div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le o.hl
      (one_le_pow₀ o.tg)), ?_⟩
    rw [← div_div]
    exact (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ T N^6)).trans
      (div_le_div_of_nonneg_left o.ap.le (by positivity) (pow_le_pow_right₀ o.tg (by decide)))

end OrderData
namespace Proposal
variable {q : Groups N k ι} {x : RowData n k} (r : Proposal q x)

theorem order_out (hph : r.phaseOne = false) (hl : q.lateStart ≤ q.now+1)
    (a : ℝ) (ha : 0 < a) (pl : Bool) (haL : 1/L N ≤ a)
    (hpl : pl = true → a = 1/T N) (Y : Fin n → ℝ) :
    let o := r.order hph a ha pl
    LiftEnergy.rows o.c (o.recent \ o.C) Y ≤ (3*r.C)*o.a*o.p/T N^5 * (∑ i, Y i^2) := by
  intro o
  let Q := r.proposed hph
  let S := Q.I.filter fun i => ¬ (Q.G i).old N ∧ Q.w i < o.fStar*Q.p
  let R := fun i => (r.proposedGroup i).rows
  obtain ⟨h₀,h₁,h₂⟩ := o.fStar_bound haL hpl
  have hw := Q.recent_below hl (r.proposed_rule hph) (r.proposed_double hph) h₀ h₁
    (show S ⊆ Q.I from filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2.1)
    (fun _ hi => (mem_filter.mp hi).2.2)
  have hs : (o.recent \ o.C) ⊆ S.biUnion R := by
    intro j hj
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hj
    have hf : o.f j < o.fStar := lt_of_not_ge fun hx => hn (mem_filter.mpr ⟨hr,hx⟩)
    obtain ⟨hi,hj'⟩ := r.label_recent hr
    refine mem_biUnion.mpr ⟨r.labelOf j,mem_filter.mpr ⟨hi,(mem_filter.mp hr).2,?_⟩,hj'⟩
    change _ < o.fStar*(r.proposed hph).p
    rw [r.proposed_price]
    exact (div_lt_iff₀ o.pp).mp hf
  have hd : (↑S : Set (ι ⊕ ℝ)).PairwiseDisjoint R :=
    fun i hi j hj hn => r.labels_disjoint i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hn
  unfold LiftEnergy.rows
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [sum_biUnion hd]
  refine (sum_le_sum fun i hi => r.prepared_frame hph i (mem_filter.mp hi).1 Y).trans ?_
  rw [← sum_mul,← mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  have hp : Q.p = o.p := r.proposed_price hph
  rw [hp] at hw
  exact (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (by norm_num)) o.pp.le)) r.rows.constants.2.le).trans_eq
      (show r.C*(3*(o.a/T N^5)*o.p) = 3*r.C*o.a*o.p/T N^5 by ring)

end Proposal

theorem OrderData.out_restrict (o : OrderData N n k) (K : Finset (Fin n)) (h : 0 ≤ C)
    (hf : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ C*o.a*o.p/T N^5 * (∑ i, Y i^2)) (Y : Fin n → ℝ) :
    rows (o.restrict K) (o.recent \ o.C) Y ≤ C*o.a*o.p/T N^5 * (∑ i, Y i^2) := by
  let Z := fun i => if i ∈ K then Y i else 0
  have he : rows (o.restrict K) (o.recent \ o.C) Y = rows o.c (o.recent \ o.C) Z := by
    apply sum_congr rfl
    intro j _
    congr 1
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ K <;> simp [restrict,Z,hi]
  rw [he]
  have ha := o.ap
  have hp := o.pp
  have ht := o.tp
  exact (hf Z).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => by by_cases hi : i ∈ K <;> simp [Z,hi,sq_nonneg]) (by positivity))

end Slicing.Paper
end
end

@[expose] public section

/-! # §9.1. The single first-space test for the fixed correction -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset Matrix LateSign Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant)
open Slicing.Manuscript.MatrixDrop.Insertions (frobSq)
open scoped Pointwise
variable {N n k m J : ℕ} (o : OrderData N n k) (f : Correction.Frozen k m n J)
  (g : ℕ → o.Component) (p : ℕ → Submodule ℝ (Lift.X (n+k)))

def testCol (i : Fin n) : Fin k → ℝ :=
  ∑ j ∈ range (J+1), f.D *ᵥ (f.block j *ᵥ
    (Correction.proj (p j) *ᵥ (f.columns j).col i))

def firstTest (i : Fin n) (j : Fin k) := testCol f p i j / 5

theorem firstTest_le (i : Fin n) (ht : f.test i ≤ 1) :
    ∑ j, (firstTest f p i j)^2 ≤ 1 := by
  have h : normSq (testCol f p i) ≤ 21 := f.proj_column p i ht
  simp only [normSq,dotProduct,← sq] at h
  simp only [firstTest,div_pow,← sum_div]
  linarith only [h]

theorem secondTest_le (i : Fin n) (ht : f.test i ≤ 1) :
    ∑ c, ‖signedColumns o f g i c‖^2 ≤ 1 := by
  rw [column_energy]
  exact (le_add_of_nonneg_left (normSq_nn _)).trans ((f.column_test i).trans ht)

def fixedVec (x : Fin n → ℝ) (ε : Vertex n) : ℕ → Fin (n+k) → ℝ :=
  extracted o g (J:=J) (k:=k) (fixed (groupedSpace o g p J) (signedColumns o f g) x ε)

def liftVec (y : o.Component → Lift.X (Width n k J)) : ℕ → Fin (n+k) → ℝ :=
  extracted o g (J:=J) (k:=k) y

theorem grouped_correction (x : Fin n → ℝ) (ε : Vertex n)
    (y : o.Component → Lift.X (Width n k J)) :
    (∑ c, correction (groupedSpace o g p J) (grouped o f g) (signedColumns o f g) x ε y c) =
      liftSum f (fixedVec o f g p x ε) + liftSum f (liftVec o g (J:=J) (k:=k) y) := by
  unfold fixedVec liftVec
  rw [← grouped_sum,← grouped_sum,← sum_add_distrib]
  exact sum_congr rfl fun c _ => by rw [correction,WithLp.ofLp_add,mulVec_add]

theorem test_eval (x : Fin n → ℝ) (ε : Vertex n) :
    f.D *ᵥ liftSum f (fixedVec o f g p x ε) =
      ∑ i, (point ε i-x i) • testCol f p i := by
  rw [liftSum,mulVec_sum]
  simp only [testCol,smul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun j hj => ?_
  rw [fixedVec,extracted_fixed o g p f x ε j (Nat.le_of_lt_succ (mem_range.mp hj))]
  have he : f.columns j *ᵥ (point ε-x) =
      ∑ i, (point ε i - x i) • (f.columns j).col i := by
    ext l
    simp only [mulVec,dotProduct,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  simp only [mulVec_sum,mulVec_smul]

theorem fixed_point (x : Fin n → ℝ) (ε : Vertex n)
    (hb : ∀ j, |∑ i, (point ε i-x i)*firstTest f p i j| ≤ 2*signingConstant) (j : Fin k) :
    |(f.D *ᵥ liftSum f (fixedVec o f g p x ε)) j| ≤ 5*(2*signingConstant) := by
  have he : (f.D *ᵥ liftSum f (fixedVec o f g p x ε)) j =
      5 * ∑ i, (point ε i-x i)*firstTest f p i j := by
    rw [test_eval,Finset.sum_apply,mul_sum]
    exact sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul,firstTest]; ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5)]
  exact mul_le_mul_of_nonneg_left (hb j) (by norm_num)

theorem sum_lift (z u : ℕ → Fin (n+k) → ℝ) :
    liftSum f (z + u) = liftSum f z + liftSum f u := by
  simp only [liftSum,Pi.add_apply,mulVec_add,sum_add_distrib]

end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # §9.1. Pairing the two signings before applying the energy estimate -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset Matrix LateSign Reserved OrderData Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant signingConstant_pos)
open Slicing.Manuscript.MatrixDrop.Insertions (frobSq)
open scoped Pointwise

variable {N n k m J : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {I S R : Finset (Fin n)}
  {f : Correction.Frozen k m n J} {g : ℕ → o.Component}
  {p : ℕ → Submodule ℝ (Lift.X (n+k))} {x x' : Fin n → ℝ} {ε ε' : Vertex n}

def testRows (f : Correction.Frozen k m n J) (p : ℕ → Submodule ℝ (Lift.X (n+k)))
    (j : Fin k) (i : Fin n) := firstTest f p i j

theorem testRows_le (q : Setup f g p w I C μ) (i : Fin n) (hi : i ∈ I) :
    ∑ j, (testRows f p j i)^2 ≤ 1 :=
  firstTest_le f p i (q.test i hi)

structure Signing (q : Setup f g p w I C μ) (S : Finset (Fin n)) (x : Fin n → ℝ)
    (ε : Vertex n) : Prop where
  signed : (system q).Signed S x ε
  first : ∀ j, |testRows f p j ⬝ᵥ displacement S x ε| ≤ 2*signingConstant

theorem choose_signing (q : Setup f g p w I C μ) (hS : S ⊆ I)
    (x : Fin n → ℝ) (hx : ∀ i ∈ S, |x i| ≤ 1) :
    ∃ ε, Signing q S x ε := by
  obtain ⟨ε,h,hb⟩ := joint_frob q hS x hx (testRows f p) (fun i hi => testRows_le q i (hS hi))
  exact ⟨ε,h.signed,fun j => (hb j).trans (by linarith only [signingConstant_pos])⟩

variable {q : Setup f g p w I C μ}

theorem Signing.point (h : Signing q S x ε) (j : Fin k) :
    |(f.D *ᵥ liftSum f (projected q S x ε)) j| ≤ 5*(2*signingConstant) := by
  apply fixed_point o f g p (fill S x ε) ε
  intro b
  have he := h.first b
  rw [dotProduct_comm] at he
  exact he

private theorem pair_aux {m : ℕ} {a b : Fin m → ℝ} {V : ℝ}
    (ha : normSq a ≤ 100*signingConstant^2*V)
    (hb : normSq b ≤ 100*signingConstant^2*V) :
    normSq (a+b) ≤ 400*signingConstant^2*V := by
  have hh : normSq (a+b) ≤ 2*(normSq a + normSq b) := by
    simpa only [sq,normSq,dotProduct] using norm_add a b
  linarith only [ha,hb,hh]

theorem Signing.fixed_pair (h : Signing q S x ε) (h' : Signing q R x' ε') :
    let z := projected q S x ε + projected q R x' ε'
    (∀ j, ((f.D *ᵥ liftSum f z) j)^2 ≤ 400*signingConstant^2) ∧
    normSq (liftSum f z) ≤
      400*signingConstant^2*∑ j ∈ range (J+1), frobSq (f.block j * Correction.proj (p j)) ∧
    normSq (f.D *ᵥ liftSum f z) ≤
      400*signingConstant^2*∑ j ∈ range (J+1), frobSq (f.D * f.block j * Correction.proj (p j)) := by
  dsimp only
  rw [sum_lift,mulVec_add]
  have a := of_signed q h.signed
  have b := of_signed q h'.signed
  refine ⟨fun j => ?_,pair_aux a.fixed_frob b.fixed_frob,pair_aux a.fixed_D b.fixed_D⟩
  rw [Pi.add_apply,← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans
    (add_le_add (h.point j) (h'.point j))) 2).trans_eq (by ring)

def pairedLift (q : Setup f g p w I C μ)
    (y y' : o.Component → Lift.X (Width n k J)) :=
  ∑ c, (system q).U c *ᵥ (y c + y' c).ofLp

theorem pairedLift_eq (q : Setup f g p w I C μ)
    (y y' : o.Component → Lift.X (Width n k J)) :
    pairedLift q y y' = liftSum f (liftVec o g (k:=k) (J:=J) y + liftVec o g (k:=k) (J:=J) y') := by
  rw [sum_lift,liftVec,liftVec,← grouped_sum,← grouped_sum,← sum_add_distrib]
  exact sum_congr rfl fun c _ => by rw [WithLp.ofLp_add,mulVec_add]; rfl

def counterpart (q : Setup f g p w I C μ) (S : Finset (Fin n))
    (x : Fin n → ℝ) (ε : Vertex n) {d : LogData n k}
    (t : d.Test) (y : o.Component → Lift.X (Width n k J)) : Prop :=
  y ∈ signingConstant • q.K ∧
    Matched (system q).p (system q).U (system q).u (fill S x ε) ε w C t y

theorem Signing.lifts (h : Signing q S x ε) {d : LogData n k} (t : d.Test) :
    ∃ y, counterpart q S x ε t y := h.signed.lifts d t

theorem variable_pair {d : LogData n k} {t : d.Test} {y y' : o.Component → Lift.X (Width n k J)}
    (hy : counterpart q S x ε t y) (hy' : counterpart q R x' ε' t y') :
    let u := liftVec o g (J:=J) (k:=k) y + liftVec o g (J:=J) (k:=k) y'
    (∀ i ≤ J, Correction.proj (p i) *ᵥ u i = 0) ∧
    (∀ c, componentSq o u g (J:=J) c ≤ 4*liftCoeff C s.c₁ *
      (o.p*F (o.component c)*t.N + o.Q/L N^17)) := by
  intro u
  constructor
  · intro i hi
    unfold u liftVec
    rw [Pi.add_apply,mulVec_add,extracted_kernel o g p (J:=J) (v:=y) hy.2.kernel i hi,
      extracted_kernel o g p (J:=J) (v:=y') hy'.2.kernel i hi,add_zero]
  exact two_signings o t g (extracted_energy o g (J:=J) (k:=k) y)
    (extracted_energy o g (J:=J) (k:=k) y') hy.2.length hy'.2.length

end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # §9.1. Equation (58) on the two actual signings -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset Matrix LateSign OrderData Correction Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant)
open Slicing.Manuscript.MatrixDrop.Insertions (frobSq)
variable {N n k m J : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ D X H : ℝ} {I S R : Finset (Fin n)}
  {g : ℕ → o.Component} {x x' : Fin n → ℝ} {ε ε' : Vertex n}
  {d : LogData n k} {t : d.Test} {falls : Finset (Fin k)}

/-- The conclusion of (58), retaining the exact powers of T. -/
def Energy (w : Move s.data) (o : OrderData N n k) (t : d.Test) (D X B : ℝ)
    (A : Fin k → Fin n → ℝ) (Y : Fin n → ℝ) : Prop :=
  let E := s.W w o + X
  s.d.a*s.d.p*(∑ i, (Y i)^2) ≤
    4*B*(T N^(-2-2*varsigma N D)*E + T N^(-2*varsigma N D)*(s.d.a*s.d.p*t.N)) ∧
  rows A o.C Y + rows s.rows.c s.q.oldRows Y + rows A (o.recent \ o.C) Y ≤
    (8*B+4*B^2)*(T N^(-2-2*varsigma N D)*E + T N^(-1-2*varsigma N D)*(s.d.a*s.d.p*t.N))

def fixedSum {f : Frozen k m n J} {p : ℕ → Submodule ℝ (Lift.X (n+k))}
    (q : Setup f g p w I C μ) (S : Finset (Fin n)) (x : Fin n → ℝ) (ε : Vertex n)
    (R : Finset (Fin n)) (x' : Fin n → ℝ) (ε' : Vertex n) :=
  pairedLift q (fixed (system q).p (system q).u (Reserved.fill S x ε) ε)
    (fixed (system q).p (system q).u (Reserved.fill R x' ε') ε')

private theorem frob_nn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobSq A := by
  rw [frob_rows]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

set_option maxHeartbeats 950000 in
theorem eq58_signed {b : Chain o m J} {q : Setup (b.freeze D) g (b.fixed D falls) w I C μ}
    (h : Signing q S x ε) (h' : Signing q R x' ε')
    {y y' : o.Component → Lift.X (Width n k J)}
    (hy : counterpart q S x ε t y) (hy' : counterpart q R x' ε' t y')
    (hl : s.late = true) (hc : 0 ≤ s.cp) (ha : o.a = s.d.a) (hp : o.p = s.d.p)
    (hD : 1 < D) (hX : 0 ≤ X)
    (hH : 1 ≤ H) (hC : C ≤ H) (hf : 400*signingConstant^2 ≤ H) (he : 4*liftCoeff C s.c₁ ≤ H)
    (hJ : ((J+1:ℕ):ℝ) ≤ H*T N)
    (hs : ∀ i ≤ J, b.h i ≤ eta N D^2 / (o.p*F (o.component (g i))))
    (hr : o.a*o.p*(∑ j ∈ range (J+1), b.h j * ((b.selected falls j).card:ℝ)) ≤
      H*(eta N D^2*(o.Q + T N*o.a*w.V)))
    (hr' : (∑ j ∈ range (J+1), ((b.selected falls j).card:ℝ)) ≤
      H*(Real.sqrt (L N/o.a)*o.Q + T N*w.V))
    (hu : ∀ Y, rows b.A (o.recent \ o.C) Y ≤ H*o.a*o.p/T N^5 * (∑ i, Y i^2)) :
    Energy w o t D X (126*H^2) b.A (fixedSum q S x ε R x' ε' + pairedLift q y y') := by
  obtain ⟨hpt,hfr,hfd⟩ := h.fixed_pair h'
  obtain ⟨hker,hcomp⟩ := variable_pair hy hy'
  let z := projected q S x ε + projected q R x' ε'
  let u := liftVec o g (J:=J) (k:=k) y + liftVec o g (J:=J) (k:=k) y'
  rw [fixedSum,pairedLift_eq,pairedLift_eq]
  have ha1 := q.ha.trans (div_le_self zero_le_one o.tg)
  have hL := o.lp
  have hT := o.tp
  have hP := o.pp
  refine eq58_frozen w o t (b.freeze D) g z u b.A s.rows.c s.q.oldRows (b.selected falls)
    hl hc ha hp hD hX hH q.ha' ha1 q.hm hJ (b.scaled D) rfl hs ?_
    (b.zero_or_prior D falls u hker) (fun j _ => (hpt j).trans hf) ?_ ?_ hr hr' ?_ hu
  · intro c
    have hF := F_pos (o.component c)
    have ht := t.nn
    have hQ := o.Q_nn
    exact (hcomp c).trans (mul_le_mul_of_nonneg_right he (by positivity))
  · exact hfr.trans (mul_le_mul_of_nonneg_right hf (sum_nonneg fun _ _ => frob_nn _))
  · exact hfd.trans (mul_le_mul_of_nonneg_right hf (sum_nonneg fun _ _ => frob_nn _))
  · intro Y
    rw [hp,s.hp]
    exact (q.hr.old_frame (s.late_iff.mp hl) Y).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC s.q.pp.le) (by positivity))
      (sum_nonneg fun _ _ => sq_nonneg _))
end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # §9.1, page 23. Projection counts for heavy rows

Summing the heights on a prefix gives at most five times its last
height. Comparing every height with the initial one therefore bounds
the unweighted count as well, with no logarithmic estimate needed. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset OrderData
variable {m n k N : ℕ} {o : OrderData N n k} (d : Dyadic o)

theorem mono : Monotone d.multiplier := monotone_nat_of_le_succ fun j => (d.spacing j).1

theorem prefix_sum (i : ℕ) :
    (∑ j ∈ range (i+1), d.multiplier j) ≤ 5*d.multiplier i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => rw [sum_range_succ,sum_range_zero,zero_add]; linarith only [d.pos 0]
    | 1 =>
      rw [sum_range_succ,sum_range_one]
      linarith only [(d.spacing 0).1,d.pos 1]
    | 2 =>
      rw [sum_range_succ,sum_range_succ,sum_range_one]
      linarith only [(d.spacing 0).1,(d.spacing 1).1,d.pos 2]
    | j+3 =>
      rw [sum_range_succ,sum_range_succ]
      linarith only [ih (j+1) (by omega),d.two_steps j,(d.spacing (j+2)).1,d.pos (j+3)]

theorem sum_capped (I : Finset ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ j ∈ I, o.a*d.multiplier j ≤ 2*r) :
    o.a*(∑ j ∈ I, d.multiplier j) ≤ 10*r := by
  rcases I.eq_empty_or_nonempty with hi|hi
  · rw [hi,sum_empty,mul_zero]; positivity
  have hs : I ⊆ range (I.max' hi+1) :=
    fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_max' I j hj))
  have h := (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => (d.pos j).le)).trans
    (d.prefix_sum (I.max' hi))
  linarith only [mul_le_mul_of_nonneg_left h o.ap.le,hc _ (I.max'_mem hi)]

theorem start_weight :
    o.a * d.multiplier 0 = Real.sqrt (o.a/L N) := by
  have ha := o.ap
  have hl := o.lp
  rw [multiplier,← Real.sqrt_sq (by positivity : 0 ≤ o.a * (1 / Real.sqrt (o.a*L N))),
    mul_pow,div_pow,Real.sq_sqrt (by positivity)]
  congr 1
  field_simp

theorem heavy_lower (ha : o.a ≤ 1) {j : Fin k} (hj : j ∈ o.heavy) :
    o.a * d.multiplier 0 ≤ o.q j := by
  obtain ⟨hb,hh⟩ := mem_filter.mp hj
  have h₀ : o.a * d.multiplier 0 ≤ o.a :=
    mul_le_of_le_one_right o.ap.le ((d.spacing 0).1.trans (by
      simpa [multiplier] using F_le_one d.r))
  rcases hh with hf|hd
  · exact h₀.trans ((le_mul_of_one_le_right o.ap.le hf).trans (o.af_le_q j))
  have h₁ : o.a ≤ o.d j := (le_mul_of_one_le_left o.ap.le
    (show 1 ≤ o.bStar by rw [bStar]; split; exact le_rfl; exact o.tg)).trans hd
  refine le_trans ?_ (o.ω_le_q hb)
  refine le_min (h₀.trans h₁) (le_min ?_ (h₀.trans ha))
  rw [d.start_weight]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h₁ o.lp.le)

def before (i : ℕ) := d.cumulative (i-1)
def active (i : ℕ) := o.heavy \ d.before i
def indices (j : Fin k) := (range (d.last+1)).filter fun i => j ∈ d.active i

theorem active_bound (ha : o.a ≤ 1) {i : ℕ} {j : Fin k} (hj : j ∈ d.active i) :
    o.a*d.multiplier i ≤ 2*o.q j := by
  obtain ⟨hh,hb⟩ := mem_sdiff.mp hj
  have he := d.heavy_lower ha hh
  match i with
  | 0 => linarith only [he,mul_pos o.ap (d.pos 0)]
  | 1 => linarith only [he,mul_le_mul_of_nonneg_left (d.spacing 0).2 o.ap.le]
  | l+2 =>
    have hl : l < d.r := lt_of_not_ge fun h => hb (d.heavy_in h hh)
    change j ∉ d.cumulative (l+1) at hb
    rw [cumulative,ite_eq_left hl.le] at hb
    have h₁ := lt_of_not_ge fun h => hb (mem_filter.mpr ⟨hh,h⟩)
    have h₂ := (lt_div_iff₀ o.ap).mp (h₁.trans_le (min_le_right _ _))
    rw [d.twice _ hl.ne,multiplier,ite_eq_left hl.le]
    linarith only [h₂]

theorem active_sum (ha : o.a ≤ 1) {j : Fin k} (hj : j ∈ o.heavy) :
    o.a*(∑ i ∈ d.indices j, d.multiplier i) ≤ 10*o.q j :=
  d.sum_capped _ (o.q_pos (mem_filter.mp (mem_filter.mp hj).1).1).le
    (fun _ hi => d.active_bound ha (mem_filter.mp hi).2)

theorem active_count (ha : o.a ≤ 1) {j : Fin k} (hj : j ∈ o.heavy) :
    ((d.indices j).card:ℝ) ≤ 10*Real.sqrt (L N/o.a)*o.q j := by
  have hp := o.ap
  have hl := o.lp
  have he : Real.sqrt (L N/o.a) * (o.a*d.multiplier 0) = 1 := by
    rw [d.start_weight,← Real.sqrt_mul (by positivity),show L N/o.a*(o.a/L N)=1 by field_simp,
      Real.sqrt_one]
  calc
    _ = Real.sqrt (L N/o.a) * (o.a*∑ _i ∈ d.indices j, d.multiplier 0) := by
      rw [sum_const,nsmul_eq_mul,mul_left_comm o.a,mul_left_comm _ ((d.indices j).card:ℝ),he,mul_one]
    _ ≤ Real.sqrt (L N/o.a) * (o.a*∑ i ∈ d.indices j, d.multiplier i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => d.mono (Nat.zero_le i)) hp.le) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (d.active_sum ha hj) (Real.sqrt_nonneg _)).trans_eq (by ring)

theorem active_swap (w : ℕ → ℝ) :
    (∑ i ∈ range (d.last+1), w i * ((d.active i).card:ℝ)) =
    ∑ j ∈ o.heavy, ∑ i ∈ d.indices j, w i := by
  unfold indices
  simp_rw [sum_filter]
  rw [sum_comm (s := o.heavy)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show d.active i ⊆ o.heavy from
    sdiff_subset),sum_const,nsmul_eq_mul,mul_comm]

theorem heavy_total : (∑ j ∈ o.heavy, o.q j) ≤ o.Q := by
  refine sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.mp (mem_filter.mp hj).1).1)
    (fun j hj _ => (o.q_pos hj).le)

theorem active_total (ha : o.a ≤ 1) :
    (∑ i ∈ range (d.last+1), ((d.active i).card:ℝ)) ≤ 10*Real.sqrt (L N/o.a)*o.Q := by
  have he := d.active_swap (fun _ => 1)
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at he
  rw [he]
  refine (sum_le_sum (fun j hj => d.active_count ha hj)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left heavy_total (by positivity)

theorem active_weight (ha : o.a ≤ 1) :
    o.a*(∑ i ∈ range (d.last+1), d.multiplier i * ((d.active i).card:ℝ)) ≤ 10*o.Q := by
  rw [d.active_swap,mul_sum]
  refine (sum_le_sum (fun j hj => d.active_sum ha hj)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left heavy_total (by norm_num)

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §9.1, page 23. Counting all projected rows

Only nonheavy falls can remain after the last heavy block. At a later
scale F each of them has f ≤ F. Their count bound cancels 1/F in the
height of that block. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset OrderData
variable {m n k N : ℕ} {o : OrderData N n k} (d : Dyadic o) (falls : Finset (Fin k))
    {V C D : ℝ}

def rest (i : ℕ) := (falls \ o.heavy) \ d.before i

theorem rest_freq (hf : falls ⊆ o.recent) {i : ℕ} (hi : i ≤ d.last)
    {j : Fin k} (hj : j ∈ d.rest falls i) : o.f j ≤ F (o.component (d.group i)) := by
  obtain ⟨h₁,hb⟩ := mem_sdiff.mp hj
  obtain ⟨hfj,hn⟩ := mem_sdiff.mp h₁
  have hr := hf hfj
  by_cases h : i ≤ d.r+2
  · rw [d.group_index i hi,Nat.sub_eq_zero_of_le h]
    simpa [F] using (o.nonheavy_f hr hn).le
  by_cases hp : j ∈ o.Bplus
  · let l := i-(d.r+3)
    have he : i = d.r+3+l := by unfold l; omega
    have h₂ : o.Fhat j ≤ F l/2 := by
      by_contra! h₂
      apply hb
      rw [before,show i-1 = (d.r+1+l)+1 by omega,cumulative,
        ite_eq_right (show ¬d.r+1+l ≤ d.r by omega),Nat.add_sub_cancel_left]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp,hn⟩,h₂⟩)
    rw [d.group_index i hi,show i-(d.r+2) = l+1 by omega,F_succ]
    exact le_trans (le_min (o.nonheavy_f hr hn).le (le_max_left _ _)) h₂
  have hle := lt_of_not_ge fun h => hp (mem_filter.mpr ⟨hr,h⟩)
  exact hle.le.trans (o.mem_scales.mp (o.component_mem _))

theorem mult_le (i : ℕ) (hi : i ≤ d.last) :
    d.multiplier i ≤ 1 / F (o.component (d.group i)) := by
  rw [d.group_index i hi]
  cases i with
  | zero => simpa [multiplier,F] using d.cover.trans (F_le_one d.r)
  | succ j =>
    rw [multiplier]
    split
    next hj =>
      rw [Nat.sub_eq_zero_of_le (show j+1 ≤ d.r+2 by omega)]
      simpa [F] using F_le_one (d.r-j)
    next => rw [show j+1-(d.r+2)=j-(d.r+1) by omega]

def fallCount (o : OrderData N n k) (falls : Finset (Fin k)) (C V : ℝ) :=
  ∀ l ∈ o.scales, (((falls \ o.heavy).filter fun j => o.f j ≤ F l).card:ℝ) ≤ C*F l*V

theorem rest_weight (hf : falls ⊆ o.recent) (hc : fallCount o falls C V)
    (i : ℕ) (hi : i ≤ d.last) :
    d.multiplier i * ((d.rest falls i).card:ℝ) ≤ C*V := by
  let l := o.component (d.group i)
  have hs : d.rest falls i ⊆ (falls \ o.heavy).filter (fun j => o.f j ≤ F l) :=
    fun _ hj => mem_filter.mpr ⟨(mem_sdiff.mp hj).1,d.rest_freq falls hf hi hj⟩
  have hm : ((d.rest falls i).card:ℝ) ≤ C*F l*V :=
    (Nat.cast_le.mpr (card_le_card hs)).trans (hc l (o.component_mem _))
  have hp := F_pos l
  refine (mul_le_mul (d.mult_le i hi) hm (Nat.cast_nonneg _) (one_div_pos.mpr hp).le).trans_eq ?_
  change (1/F l) * (C * F l * V) = C * V
  field_simp

variable (hD : 1 < D) (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)
theorem selected_le (i : ℕ) :
    (((d.chain hD incl A₀).selected falls i).card:ℝ) ≤
      ((d.active i).card:ℝ) + ((d.rest falls i).card:ℝ) := by
  have he : (d.chain hD incl A₀).preceding i = d.before i := by cases i <;> rfl
  have hs : (d.chain hD incl A₀).selected falls i ⊆ d.active i ∪ d.rest falls i := by
    rw [Chain.selected,he]
    intro j hj
    obtain ⟨hm,hb⟩ := mem_sdiff.mp hj
    by_cases hh : j ∈ o.heavy
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hh,hb⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨(mem_union.mp hm).resolve_left hh,hh⟩,hb⟩)
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

theorem selected_total (ha : o.a ≤ 1) (hm : o.M ≤ T N)
    (hC : 1 ≤ C) (hV : 0 ≤ V) (hc : (falls.card:ℝ) ≤ C*V) :
    (∑ i ∈ range (d.last+1), (((d.chain hD incl A₀).selected falls i).card:ℝ)) ≤
      11*C*(Real.sqrt (L N/o.a)*o.Q + T N*V) := by
  have hh := sum_le_sum (s := range (d.last+1)) fun i _ => d.selected_le falls hD incl A₀ i
  rw [sum_add_distrib] at hh
  have he (i : ℕ) : ((d.rest falls i).card:ℝ) ≤ C*V :=
    (Nat.cast_le.mpr (card_le_card (show d.rest falls i ⊆ falls from
      sdiff_subset.trans sdiff_subset))).trans hc
  have hr := sum_le_sum (s := range (d.last+1)) fun i _ => he i
  rw [sum_const,card_range,nsmul_eq_mul] at hr
  have hc' := zero_le_one.trans hC
  have hs := hr.trans (mul_le_mul_of_nonneg_right (d.count ha hm) (mul_nonneg hc' hV))
  have hn := mul_nonneg (Real.sqrt_nonneg (L N/o.a)) o.Q_nn
  linarith only [hh,hs,d.active_total ha,hn,le_mul_of_one_le_left hn hC]

theorem selected_weight (ha : o.a ≤ 1) (hm : o.M ≤ T N)
    (hC : 1 ≤ C) (hV : 0 ≤ V) (hf : falls ⊆ o.recent) (hc : fallCount o falls C V) :
    o.a*o.p*(∑ i ∈ range (d.last+1),
      (d.chain hD incl A₀).h i * (((d.chain hD incl A₀).selected falls i).card:ℝ)) ≤
      11*C*(eta N D^2*(o.Q+T N*o.a*V)) := by
  let S i := (((d.chain hD incl A₀).selected falls i).card:ℝ)
  have hh := sum_le_sum (s := range (d.last+1)) fun i _ =>
    mul_le_mul_of_nonneg_left (d.selected_le falls hD incl A₀ i) (d.pos i).le
  simp only [mul_add,sum_add_distrib] at hh
  have hr := sum_le_sum (s := range (d.last+1)) fun i hi =>
    d.rest_weight falls hf hc i (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul] at hr
  have hs := hr.trans (mul_le_mul_of_nonneg_right (d.count ha hm)
    (mul_nonneg (zero_le_one.trans hC) hV))
  have hw : o.a*(∑ i ∈ range (d.last+1), d.multiplier i*S i) ≤
      11*C*(o.Q+T N*o.a*V) := by
    unfold S
    linarith only [mul_le_mul_of_nonneg_left hh o.ap.le,
      mul_le_mul_of_nonneg_left hs o.ap.le,d.active_weight ha,o.Q_nn,le_mul_of_one_le_left o.Q_nn hC]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hw (sq_nonneg (eta N D))).trans_eq
    (by ring))
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change o.a*o.p*(d.height D i * S i) = _
  have hp := o.pp
  unfold height
  field_simp

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # Section 10, page 25. Summing (63) over the ordinary early nonfalls

Choose the exceptional list of (3) first. The row frame controls both
the displacement and the covariance of every subsequent test. A nonfall
changes the squared denominator by a factor of at most four. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Frame
open scoped Classical
open Manuscript (massFree)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} {d : LogData n k}

theorem RowData.frame.test_bound {x : RowData n k} {I : Finset (Fin k)} {g : Fin k → ℝ}
    {A : ℝ} (hf : x.frame I g A) (t : d.Test) :
    (∑ j ∈ I, ((x.v j ⬝ᵥ t.D)^2 + quad t.S (x.v j))/(g j)^2) ≤ A*t.N := by
  have hD := hf t.D
  simp only [div_mul_eq_mul_div,← Finset.sum_div,div_pow] at hD
  simp only [add_div,sum_add_distrib,LogData.Test.N,mul_add]
  exact add_le_add hD (hf.quad_bound t.ok.2.1)

namespace Signing
variable (u : Signing s w r) (o : OrderData N n k) (Y₀ : Finset (Fin k))
  (Yb : Fin n → ℝ) (t : d.Test) {δ θ : ℝ}

theorem testSize63_nn (j : Fin k) : 0 ≤ u.testSize63 t j :=
  div_nonneg (add_nonneg (sq_nonneg _) (quad_nn t.ok.2.1 _)) (sq_nonneg _)

theorem testSize63_nonfall {j : Fin k} (hj : j ∈ s.nonfalls w) :
    u.testSize63 t j ≤ 4*(((s.d.v j ⬝ᵥ t.D)^2 + quad t.S (s.d.v j))/(s.d.ell j)^2) := by
  obtain ⟨ho,hn⟩ := mem_filter.mp hj
  obtain ⟨ht,hg⟩ := r.rows.ordinary_target ho
  have he : 0 < |s.d.ell j| := (mul_pos r.rows.constants.1 ht).trans_le hg
  have hl : |s.d.ell j|/2 ≤ |w.g j| := le_of_not_gt fun h => hn ⟨ho,h⟩
  have hq := (pow_le_pow_left₀ (half_pos he).le hl 2).trans_eq (sq_abs _)
  rw [testSize63]
  refine (div_le_div_of_nonneg_left (add_nonneg (sq_nonneg _) (quad_nn t.ok.2.1 _))
    (sq_pos_of_pos (half_pos he)) hq).trans_eq ?_
  rw [div_pow,sq_abs]
  ring

theorem sum_testSize63 (hearly : s.late = false)
    (hf : s.rows.frame (s.q.ordinary \ Y₀) s.rows.ell (r.C*r.multiplier*s.q.p)) :
    (∑ j ∈ u.linearRows o Y₀, u.testSize63 t j) ≤ 4*((r.C*r.multiplier*s.q.p)*t.N) := by
  have hK : u.linearRows o Y₀ ⊆ s.q.ordinary \ Y₀ := by
    intro j hj
    have ho := (mem_filter.mp (u.mem_linearRows o Y₀ hj).2).1
    rw [u.linearRows_early o Y₀ hearly] at hj
    exact mem_sdiff.mpr ⟨ho,(mem_sdiff.mp hj).2⟩
  refine (sum_le_sum fun j hj =>
    u.testSize63_nonfall t (u.mem_linearRows o Y₀ hj).2).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sum_le_sum_of_subset_of_nonneg hK fun _ _ _ =>
    div_nonneg (add_nonneg (sq_nonneg _) (quad_nn t.ok.2.1 _)) (sq_nonneg _)).trans
      (hf.test_bound t)

def earlyErr63 (N : ℕ) (δ θ : ℝ) := 1000*(δ + 1/(N:ℝ)^14 + δ^2/θ)

theorem ordinary_early (hearly : s.late = false)
    (hf : s.rows.frame (s.q.ordinary \ Y₀) s.rows.ell (r.C*r.multiplier*s.q.p))
    (hpos : ∀ j ∈ u.ordinary, 0 < massFree (s.d.v j) u.J)
    (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1) (he : s.d.ε = 1/(N:ℝ)^10)
    (hδ : 0 ≤ δ) (hr : ∀ j ∈ u.linearRows o Y₀, |u.delta j/w.g j| ≤ δ)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hD : ∀ i ∈ u.J, t.D i = 0) :
    (∑ j ∈ u.linearRows o Y₀, u.psiOut t j) ≤
      (∑ j ∈ u.linearRows o Y₀, u.psiIn t 0 (u.prescribedU t 0 θ) j) +
      (u.linear63 o Y₀ Yb t.D - w.Az t.D) +
      earlyErr63 N δ θ * (4*((r.C*r.multiplier*s.q.p)*t.N)) := by
  have hE : 0 ≤ earlyErr63 N δ θ := by unfold earlyErr63; positivity
  have h (j : Fin k) (hj : j ∈ u.linearRows o Y₀) :
      u.psiOut t j ≤ u.psiIn t 0 (u.prescribedU t 0 θ) j +
        u.coeff63 j (u.fixedShift o Yb j) * (s.d.v j ⬝ᵥ t.D) +
        earlyErr63 N δ θ * u.testSize63 t j := by
    have ha := (u.mem_linearRows o Y₀ hj).1
    refine (u.row63_early t o Y₀ Yb hearly hj (hpos j ha) (hunit j) he hθ hθ').trans ?_
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (u.testSize63_nn t j))
    have hr₂ := pow_le_pow_left₀ (abs_nonneg _) (hr j hj) 2
    rw [sq_abs] at hr₂
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hr j hj) le_rfl)
      (div_le_div_of_nonneg_right hr₂ hθ.le)) (by norm_num)
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,u.linear63_apply o Y₀ Yb hD,add_sub_cancel_left]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (u.sum_testSize63 o Y₀ t hearly hf) hE)

/-- The early list Y₀, its size, and the comparison for every subsequent
outgoing data set and supported test. The coefficient of each row is fixed
even if the outgoing functional determines the optimizing test. -/
theorem exists_early63 (hearly : s.late = false)
    (hpos : ∀ j ∈ u.ordinary, 0 < massFree (s.d.v j) u.J)
    (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1) (he : s.d.ε = 1/(N:ℝ)^10)
    (hδ : 0 ≤ δ) (hr : ∀ j ∈ u.ordinary ∩ s.nonfalls w, |u.delta j/w.g j| ≤ δ)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ∃ Y₀ : Finset (Fin k), (Y₀.card:ℝ) ≤ r.C*s.q.B ∧
      s.rows.frame (s.q.ordinary \ Y₀) s.rows.ell (r.C*r.multiplier*s.q.p) ∧
      ∀ (d : LogData n k) (t : (u.withLinear63 o Y₀ 0 d).Test),
        (∀ i ∈ u.J, t.D i = 0) →
        (∑ j ∈ u.linearRows o Y₀, u.psiOut t j) ≤
          (∑ j ∈ u.linearRows o Y₀, u.psiIn t 0 (u.prescribedU t 0 θ) j) +
          ((u.withLinear63 o Y₀ 0 d).A t.D - w.Az t.D) +
          earlyErr63 N δ θ * (4*((r.C*r.multiplier*s.q.p)*t.N)) := by
  obtain ⟨I,hI,hf⟩ := r.rows.eq3
  refine ⟨I,hI,hf,fun _ t hD => u.ordinary_early o I 0 t hearly hf hpos hunit he hδ ?_ hθ hθ' hD⟩
  exact fun j hj => hr j (mem_sdiff.mp hj).1

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 10. Direct comparison on the short early lists

The gain on a successful exception or a row in Y₀ is bounded without
the linear correction and independently of the size of the test. For
omitted rows the incoming logarithm has a uniform lower bound. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Frame
open Manuscript (massFree log_large_denominator log_large_direct firstLog_exceptional)

namespace Outgoing
variable {G g x s e f θ : ℝ}

private theorem direct_norm {r : ℝ} (hG : G = 1+r) (hr : |r| ≤ 1/4)
    (hs : 0 ≤ s) (hf : 0 ≤ f) (he : f ≤ e) (hθ : 0 < θ)
    (hz : 0 < (G+x)^2+s+f^2) :
    Real.log ((G+x)^2+s+f^2) - Real.log (G^2+f^2) ≤
      Real.log ((1+x)^2+s+θ*x^2+e^2) - Real.log (1+e^2) +
      20*(|r|+e^2+r^2/θ) := by
  have hr₂ : 0 ≤ r^2/θ := by positivity
  rcases le_total (1/2) |x| with hx|hx
  · exact (log_large_direct hG hr hs hf he hx hθ hz).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  let A := (1+x)^2+s+θ*x^2+e^2
  have hA : 1/4 ≤ A := by
    unfold A
    linarith only [(abs_le.mp hx).1,sq_nonneg (x+1/2),hs,
      mul_nonneg hθ.le (sq_nonneg x),sq_nonneg e]
  have hp : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hx' : |2+2*x+r| ≤ 4 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    obtain ⟨hl',hu'⟩ := abs_le.mp hr
    exact abs_le.mpr ⟨by linarith only [hl,hl'],by linarith only [hu,hu']⟩
  have hd : (G+x)^2+s+f^2 - A ≤ 4*|r| := by
    have hm := (le_abs_self ((2+2*x+r)*r)).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hx' (abs_nonneg _)))
    unfold A
    rw [hG]
    linarith only [hm,pow_le_pow_left₀ hf he 2,mul_nonneg hθ.le (sq_nonneg x)]
  have hn : Real.log ((G+x)^2+s+f^2) - Real.log A ≤ 16*|r| := by
    rw [← Real.log_div hz.ne' hp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hz hp)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hp]
    linarith only [hd,mul_le_mul_of_nonneg_left hA (abs_nonneg r)]
  change _ ≤ Real.log A - _ + _
  linarith only [hn,log_large_denominator (e:=e) (f:=f) hG hr,sq_nonneg e,hr₂]

theorem direct (hg : g ≠ 0) (hr : |G/g-1| ≤ 1/4)
    (hs : 0 ≤ s) (hf : 0 < f) (he : f ≤ e) (hθ : 0 < θ) :
    Real.log ((G+x)^2+s+f^2) - Real.log (G^2+f^2) ≤
      Real.log ((g+x)^2+s+θ*x^2+e^2) - Real.log (g^2+e^2) +
      20*(|G/g-1|+(e/g)^2+(G/g-1)^2/θ) := by
  have he' := hf.trans_le he
  have hg₂ := sq_pos_of_ne_zero hg
  have hg' := abs_pos.mpr hg
  have h := direct_norm (show G/g = 1+(G/g-1) by ring) hr
    (div_nonneg hs hg₂.le) (div_nonneg hf.le hg'.le)
    (div_le_div_of_nonneg_right he hg'.le) hθ (x := x/g) (by positivity)
  have hz : (1+x/g)^2+s/g^2+θ*(x/g)^2 =
      ((g+x)^2+s+θ*x^2)/g^2 := by
    rw [show (1:ℝ) = g/g from (div_self hg).symm,← add_div,div_pow,div_pow,← mul_div_assoc,
      ← add_div,← add_div]
  rw [hz,← add_div,div_pow,div_pow,sq_abs,← add_div,← add_div,
    div_pow,← add_div,div_pow,sq_abs,← add_div,show 1+e^2/g^2 = (g^2+e^2)/g^2 by
      rw [add_div,div_self hg₂.ne'],← div_pow e g] at h
  simp only [Real.log_div (by positivity : (G+x)^2+s+f^2 ≠ 0) hg₂.ne',
    Real.log_div (by positivity : G^2+f^2 ≠ 0) hg₂.ne',
    Real.log_div (by positivity : (g+x)^2+s+θ*x^2+e^2 ≠ 0) hg₂.ne',
    Real.log_div (by positivity : g^2+e^2 ≠ 0) hg₂.ne',sub_sub_sub_cancel_right] at h
  exact h

end Outgoing

namespace Signing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {d : LogData n k} (t : d.Test) {θ δ : ℝ} {j : Fin k}

private theorem incoming_early (hθ : 0 ≤ θ) (j : Fin k) :
    Real.log ((w.g j + s.d.v j ⬝ᵥ t.D)^2 + quad t.S (s.d.v j) +
      θ*(s.d.v j ⬝ᵥ t.D)^2 + s.d.ε^2) - Real.log ((w.g j)^2 + s.d.ε^2) ≤
        u.psiIn t 0 (u.prescribedU t 0 θ) j := by
  have he := s.d.eps_pos
  have hs := quad_nn t.ok.2.1 (s.d.v j)
  rw [psiIn,Zin,add_zero,add_assoc _ (quad t.S (s.d.v j)) (θ*(s.d.v j ⬝ᵥ t.D)^2)]
  exact sub_le_sub (Real.log_le_log (by positivity)
    (add_le_add (add_le_add le_rfl (u.reserve_D t 0 hθ j)) le_rfl)) le_rfl

theorem omitted_early (hθ : 0 < θ) (hθ' : θ ≤ 1) (j : Fin k) :
    0 ≤ u.psiIn t 0 (u.prescribedU t 0 θ) j + Real.log (100/θ) :=
  (firstLog_exceptional hθ hθ' (quad_nn t.ok.2.1 _) s.d.eps_pos).trans
    (add_le_add (u.incoming_early t hθ.le j) le_rfl)

theorem direct_early (hj : j ∈ u.ordinary)
    (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hr : |u.delta j/w.g j| ≤ δ) (hθ : 0 < θ) :
    u.psiOut t j ≤ u.psiIn t 0 (u.prescribedU t 0 θ) j +
      20*(δ + 1/(N:ℝ)^14 + δ^2/θ) := by
  have hg := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp hj).1)
  have h : u.after j/w.g j - 1 = u.delta j/w.g j := by
    rw [div_sub_one hg,after,add_sub_cancel_left]
  have hd := Outgoing.direct hg (show |u.after j/w.g j - 1| ≤ 1/4 by
    rw [h]; exact u.success_rel hj) (quad_nn t.ok.2.1 (s.d.v j)) (u.rowFloor_pos hpos)
    (u.rowFloor_le hunit) hθ (x := s.d.v j ⬝ᵥ t.D)
  rw [h] at hd
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at h₂
  exact hd.trans (add_le_add (u.incoming_early t hθ.le j)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hr (u.eps_ratio63 hj he))
      (div_le_div_of_nonneg_right h₂ hθ.le)) (by norm_num)))

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 10, page 25. The early falls

On a fall the tested rank-one matrix from Dstar gives a reserve of
order θ times the squared target. Only the denominator estimate uses
the ratio of the target to the score, and it uses that ratio linearly. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame
open scoped Classical
open Manuscript (massFree log_large_denominator)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {d : LogData n k} (t : d.Test) {θ δ : ℝ} {j : Fin k}

theorem denominator63 (hj : j ∈ u.ordinary) (he : s.d.ε = 1/(N:ℝ)^10) :
    Real.log ((w.g j)^2+s.d.ε^2) - Real.log ((u.after j)^2+(u.rowFloor j)^2) ≤
      4*(|u.delta j/w.g j| + 1/(N:ℝ)^14) := by
  have hg := u.unmarked_pos (u.mem_ordinary.mp hj).1
  have ha := (mul_pos (by norm_num : (0:ℝ) < 3/4) hg).trans_le (u.success_gap hj)
  have hz := (sq_pos_of_ne_zero (abs_pos.mp hg)).ne'
  have h₁ : 0 < (w.g j)^2+s.d.ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos s.d.eps_pos)
  have h₂ := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_pos.mp ha)) (sq_nonneg (u.rowFloor j))
  have h := log_large_denominator (e := s.d.ε/w.g j) (f := u.rowFloor j/w.g j)
    (show u.after j / w.g j = 1 + u.delta j/w.g j by
      rw [after,add_div,div_self (abs_pos.mp hg)]) (u.success_rel hj)
  rw [div_pow,div_pow,div_pow,← add_div,show 1+s.d.ε^2/(w.g j)^2 =
      ((w.g j)^2+s.d.ε^2)/(w.g j)^2 by rw [add_div,div_self hz],
    Real.log_div h₁.ne' hz,Real.log_div h₂.ne' hz,sub_sub_sub_cancel_right,← div_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (u.eps_ratio63 hj he)) (by norm_num))

theorem fall_gap63 (hj : j ∈ u.falls) :
    r.c₁*s.target j/2 ≤ |s.d.v j ⬝ᵥ w.Dstar| := by
  have hf : |w.g j| < |s.d.ell j|/2 := (mem_filter.mp hj).2.2
  have he : w.g j = s.d.ell j + s.d.v j ⬝ᵥ w.Dstar := w.g_eq j
  have ht : r.c₁*s.target j ≤ |s.d.ell j| :=
    (r.rows.ordinary_target (mem_sdiff.mp (mem_filter.mp hj).1).1).2
  have h := abs_add_le (w.g j) (-(s.d.v j ⬝ᵥ w.Dstar))
  rw [he,add_neg_cancel_right,abs_neg,← he] at h
  linarith only [ht,hf,h]

theorem fall_early (hj : j ∈ u.passingFalls)
    (hpos : 0 < massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hr : |u.delta j/s.target j| ≤ δ) (hθ : 0 < θ) :
    u.psiOut t j ≤ u.psiIn t 0 (u.prescribedU t 0 θ) j +
      (4*δ*|s.target j/w.g j| + (4*(1/(N:ℝ)^14) + (2*δ/r.c₁)^2/θ)) := by
  obtain ⟨hf,ho⟩ := mem_inter.mp hj
  have ht := u.fall_target hf
  have hc := r.rows.constants.1
  have hδ := (abs_nonneg _).trans hr
  have hfall := (mem_filter.mp hf).2
  have hn := u.eq62_fall t 0 hpos hunit hθ hfall
  have hp : 0 < u.Zin t 0 (u.prescribedU t 0 θ) j := by
    have hs := quad_nn t.ok.2.1 (s.d.v j)
    have he := s.d.eps_pos
    rw [Zin,u.prescribed_quad]
    positivity
  rw [Real.log_div (u.Zout_pos t hpos).ne' hp.ne',dotProduct_zero,sub_zero] at hn
  have hsmall : |u.delta j/w.g j| ≤ δ*|s.target j/w.g j| := by
    rw [← div_mul_div_cancel₀ ht.ne',abs_mul]
    exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  have hratio : |u.delta j/(s.d.v j ⬝ᵥ w.Dstar)| ≤ 2*δ/r.c₁ := by
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht] at hr
    rw [abs_div]
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (u.fall_gap63 hf)).trans ?_
    exact (div_le_div_of_nonneg_right hr (by positivity : 0 ≤ r.c₁*s.target j/2)).trans_eq
      (by field_simp)
  have hh := pow_le_pow_left₀ (abs_nonneg _) hratio 2
  rw [sq_abs,div_pow] at hh
  rw [mul_comm θ,← div_div] at hn
  rw [psiOut,psiIn]
  linarith only [hn,div_le_div_of_nonneg_right hh hθ.le,u.denominator63 ho he,hsmall]

def earlyFallErr (δ θ : ℝ) :=
  4*δ*(∑ j ∈ u.falls, |s.target j/w.g j|) +
    u.falls.card*(4*(1/(N:ℝ)^14) + (2*δ/r.c₁)^2/θ)

theorem sum_fall_early (hpos : ∀ j ∈ u.ordinary, 0 < massFree (s.d.v j) u.J)
    (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1) (he : s.d.ε = 1/(N:ℝ)^10)
    (hδ : 0 ≤ δ) (hr : ∀ j ∈ u.passingFalls, |u.delta j/s.target j| ≤ δ)
    (hθ : 0 < θ) :
    (∑ j ∈ u.passingFalls, u.psiOut t j) ≤
      (∑ j ∈ u.passingFalls, u.psiIn t 0 (u.prescribedU t 0 θ) j) + u.earlyFallErr δ θ := by
  have hh := sum_le_sum (s := u.passingFalls) fun j hj =>
    u.fall_early t hj (hpos j (mem_inter.mp hj).2) (hunit j) he (hr j hj) hθ
  rw [sum_add_distrib] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  refine (sum_le_sum_of_subset_of_nonneg u.passing_sub (fun _ _ _ => by positivity)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,earlyFallErr]

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §9.1. The weighted projection estimate from (11)

A fall has normalized displacement at least c₁/2. At a nonheavy scale
the light rows have f below min(1,2F), including the endpoint F=1.
Testing the corresponding input frame on Dstar supplies the count. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset OrderData
variable {m n k N : ℕ} {o : OrderData N n k} {ι : Type*}
  {s : MaxInput N n k ι} {w : Move s.data} {r : Proposal s.q s.rows}
  (u : Signing s w r) {C : ℝ}

theorem fall_count (hp : o.p = s.d.p) (ha : o.a = s.d.a)
    (hprep : o.Prepared C) (hf : u.falls ⊆ o.recent)
    (hc : ∀ j ∈ u.falls, o.c j = s.rows.c j) :
    fallCount o u.falls (32*C/r.c₁^2) w.V := by
  intro l hl
  let I := (u.falls \ o.heavy).filter fun j => o.f j ≤ F l
  let v := min 1 (2*F l)
  have hF := F_pos l
  have hu : 1/(o.M*L N*T N) ≤ v := by
    refine le_min (o.fend_lower.trans (o.fend_le.trans (div_le_self zero_le_one o.hl))) ?_
    exact (o.fend_lower.trans (o.mem_scales.mp hl)).trans (by linarith)
  have hI : I ⊆ o.recent.filter (fun j => o.f j < v) := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    exact mem_filter.mpr ⟨hf hj,lt_min (o.nonheavy_f (hf hj) hn) (by linarith only [hj',hF])⟩
  have hp₁ := r.rows.constants.1
  have h₁ (j) (hj : j ∈ I) : (r.c₁/2)^2 ≤ (∑ i, o.c j i*w.Dstar i)^2 := by
    have hh := (mem_sdiff.mp (mem_filter.mp hj).1).1
    rw [hc j hh]
    simp only [RowData.c,MaxInput.rows,div_mul_eq_mul_div,← sum_div]
    change _ ≤ (s.d.v j ⬝ᵥ w.Dstar / s.target j)^2
    rw [← sq_abs (s.d.v j ⬝ᵥ w.Dstar / s.target j)]
    apply pow_le_pow_left₀ (by positivity)
    rw [abs_div,abs_of_pos (u.fall_target hh),le_div_iff₀ (u.fall_target hh)]
    exact le_trans (le_of_eq (by ring)) (u.fall_gap63 hh)
  have hb : w.E ≤ w.V := (le_add_of_nonneg_left s.q.bn).trans
    (le_add_of_nonneg_right (div_nonneg w.star_nn (show 0 ≤ s.data.d.a from ha ▸ o.ap.le)))
  have he : 0 ≤ w.V := w.energy_nn.trans hb
  have hC := hprep.pos
  have h₂ := (sum_le_sum h₁).trans ((sum_le_sum_of_subset_of_nonneg hI
    (fun _ _ _ => sq_nonneg _)).trans (hprep.light v hu (min_le_left _ _) w.Dstar))
  rw [sum_const,nsmul_eq_mul,hp] at h₂
  have h₃ : (I.card:ℝ)*(r.c₁/2)^2 ≤ 4*C*v*w.E := by
    refine h₂.trans_eq ?_
    change _ = 4*C*v*(s.d.p * ∑ i, w.Dstar i^2)
    ring
  have hv : v ≤ 2*F l := min_le_right _ _
  have h₄ := h₃.trans (mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity))
    hb w.energy_nn (by positivity))
  change (I.card:ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (show 0 < r.c₁ / 2 by positivity))
  refine h₄.trans_eq ?_
  field_simp
  ring

theorem selected_light (d : Dyadic o) {D : ℝ} (hD : 1 < D)
    (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)
    (hp : o.p = s.d.p) (ha : o.a = s.d.a) (ha₁ : o.a ≤ 1) (hm : o.M ≤ T N)
    (hprep : o.Prepared C) (hf : u.falls ⊆ o.recent)
    (hc : ∀ j ∈ u.falls, o.c j = s.rows.c j)
    {B : ℝ} (hB : 1 ≤ B) (hB' : 32*C/r.c₁^2 ≤ B) :
    let c := d.chain hD incl A₀
    (∑ i ∈ range (d.last+1), ((c.selected u.falls i).card:ℝ)) ≤
      11*B*(Real.sqrt (L N/o.a)*o.Q + T N*w.V) ∧
    o.a*o.p*(∑ i ∈ range (d.last+1), c.h i * ((c.selected u.falls i).card:ℝ)) ≤
      11*B*(eta N D^2*(o.Q+T N*o.a*w.V)) := by
  intro c
  have hv : 0 ≤ w.V := add_nonneg (add_nonneg s.q.bn w.energy_nn)
    (div_nonneg w.star_nn (show 0 ≤ s.data.d.a from ha ▸ o.ap.le))
  have hbc : fallCount o u.falls B w.V := fun l hl =>
    (fall_count u hp ha hprep hf hc l hl).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB' (F_pos l).le) hv)
  refine ⟨?_,d.selected_weight u.falls hD incl A₀ ha₁ hm hB hv hf hbc⟩
  have hrest : (((u.falls \ o.heavy)).card:ℝ) ≤ B*w.V := by
    have he : (u.falls \ o.heavy).filter (fun j => o.f j ≤ F 0) = u.falls \ o.heavy :=
      filter_true_of_mem fun j hj => by
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
        simpa [F] using (o.nonheavy_f (hf h₁) h₂).le
    have hz := hbc 0 o.zero_mem_scales
    rw [he,F,pow_zero,mul_one] at hz
    exact hz
  have he : ∀ i, c.selected u.falls i = c.selected (u.falls \ o.heavy) i := by
    intro i
    unfold Chain.selected
    rw [union_sdiff_self_eq_union]
  simp_rw [he]
  exact d.selected_total _ hD incl A₀ ha₁ hm hB hv hrest

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §9.1. The projection counts on the surviving face

The weights, heavy list and labels use the original rows. The frame
test uses the current displacement restricted to the surviving face.
-/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset OrderData
open scoped Classical
variable {m n k N : ℕ} {o : OrderData N n k} {ι : Type*}
  {s : MaxInput N n k ι} {w : Move s.data} {r : Proposal s.q s.rows}
  (u : Signing s w r) {C : ℝ} {K : Finset (Fin n)}

theorem fall_count_restrict (hp : o.p = s.d.p) (ha : o.a = s.d.a)
    (hprep : o.Prepared C) (hf : u.falls ⊆ o.recent)
    (hc : o.Agrees K s) :
    fallCount o u.falls (32*C/r.c₁^2) w.V := by
  intro l hl
  let I := (u.falls \ o.heavy).filter fun j => o.f j ≤ F l
  let v := min 1 (2*F l)
  have hF := F_pos l
  have hu : 1/(o.M*L N*T N) ≤ v := by
    refine le_min (o.fend_lower.trans (o.fend_le.trans (div_le_self zero_le_one o.hl))) ?_
    exact (o.fend_lower.trans (o.mem_scales.mp hl)).trans (by linarith)
  have hI : I ⊆ o.recent.filter (fun j => o.f j < v) := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    exact mem_filter.mpr ⟨hf hj,lt_min (o.nonheavy_f (hf hj) hn) (by linarith only [hj',hF])⟩
  let z := fun i => if i ∈ K then w.Dstar i else 0
  have hz : (∑ i, z i^2) ≤ ∑ i, w.Dstar i^2 := by
    exact sum_le_sum fun i _ => by by_cases hi : i ∈ K <;> simp [z,hi,sq_nonneg]
  have hp₁ := r.rows.constants.1
  have h₁ (j) (hj : j ∈ I) : (r.c₁/2)^2 ≤ (∑ i, o.c j i*z i)^2 := by
    have hh := (mem_sdiff.mp (mem_filter.mp hj).1).1
    have hm : (∑ i, o.c j i * z i) = ∑ i, o.restrict K j i * w.Dstar i := by
      exact sum_congr rfl fun i _ => by by_cases hi : i ∈ K <;> simp [z,OrderData.restrict,hi]
    rw [hm,hc j (hf hh) (mem_sdiff.mp (mem_filter.mp hh).1).1]
    simp only [RowData.c,MaxInput.rows,div_mul_eq_mul_div,← sum_div]
    change _ ≤ (s.d.v j ⬝ᵥ w.Dstar / s.target j)^2
    rw [← sq_abs (s.d.v j ⬝ᵥ w.Dstar / s.target j)]
    apply pow_le_pow_left₀ (by positivity)
    rw [abs_div,abs_of_pos (u.fall_target hh),le_div_iff₀ (u.fall_target hh)]
    exact le_trans (le_of_eq (by ring)) (u.fall_gap63 hh)
  have hb : w.E ≤ w.V := (le_add_of_nonneg_left s.q.bn).trans
    (le_add_of_nonneg_right (div_nonneg w.star_nn (show 0 ≤ s.data.d.a from ha ▸ o.ap.le)))
  have he : 0 ≤ w.V := w.energy_nn.trans hb
  have hC := hprep.pos
  have hv₀ : 0 ≤ v := (one_div_pos.mpr (mul_pos (mul_pos o.mp o.lp) o.tp)).le.trans hu
  have hp' := o.pp
  have h₂ := (sum_le_sum h₁).trans ((sum_le_sum_of_subset_of_nonneg hI
    (fun _ _ _ => sq_nonneg _)).trans ((hprep.light v hu (min_le_left _ _) z).trans (mul_le_mul_of_nonneg_left hz (by positivity))))
  rw [sum_const,nsmul_eq_mul,hp] at h₂
  have h₃ : (I.card:ℝ)*(r.c₁/2)^2 ≤ 4*C*v*w.E := by
    refine h₂.trans_eq ?_
    change _ = 4*C*v*(s.d.p * ∑ i, w.Dstar i^2)
    ring
  have hv : v ≤ 2*F l := min_le_right _ _
  have h₄ := h₃.trans (mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity))
    hb w.energy_nn (by positivity))
  change (I.card:ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (show 0 < r.c₁ / 2 by positivity))
  refine h₄.trans_eq ?_
  field_simp
  ring

theorem selected_light_restrict (d : Dyadic o) {D : ℝ} (hD : 1 < D)
    (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)
    (hp : o.p = s.d.p) (ha : o.a = s.d.a) (ha₁ : o.a ≤ 1) (hm : o.M ≤ T N)
    (hprep : o.Prepared C) (hf : u.falls ⊆ o.recent)
    (hc : o.Agrees K s)
    {B : ℝ} (hB : 1 ≤ B) (hB' : 32*C/r.c₁^2 ≤ B) :
    let c := d.chain hD incl A₀
    (∑ i ∈ range (d.last+1), ((c.selected u.falls i).card:ℝ)) ≤
      11*B*(Real.sqrt (L N/o.a)*o.Q + T N*w.V) ∧
    o.a*o.p*(∑ i ∈ range (d.last+1), c.h i * ((c.selected u.falls i).card:ℝ)) ≤
      11*B*(eta N D^2*(o.Q+T N*o.a*w.V)) := by
  intro c
  have hv : 0 ≤ w.V := add_nonneg (add_nonneg s.q.bn w.energy_nn)
    (div_nonneg w.star_nn (show 0 ≤ s.data.d.a from ha ▸ o.ap.le))
  have hbc : fallCount o u.falls B w.V := fun l hl =>
    (fall_count_restrict u hp ha hprep hf hc l hl).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB' (F_pos l).le) hv)
  refine ⟨?_,d.selected_weight u.falls hD incl A₀ ha₁ hm hB hv hf hbc⟩
  have hrest : (((u.falls \ o.heavy)).card:ℝ) ≤ B*w.V := by
    have he : (u.falls \ o.heavy).filter (fun j => o.f j ≤ F 0) = u.falls \ o.heavy :=
      filter_true_of_mem fun j hj => by
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
        simpa [F] using (o.nonheavy_f (hf h₁) h₂).le
    have hz := hbc 0 o.zero_mem_scales
    rw [he,F,pow_zero,mul_one] at hz
    exact hz
  have he : ∀ i, c.selected u.falls i = c.selected (u.falls \ o.heavy) i := by
    intro i
    unfold Chain.selected
    rw [union_sdiff_self_eq_union]
  simp_rw [he]
  exact d.selected_total _ hD incl A₀ ha₁ hm hB hv hrest

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §9.1. Equation (58) for the dyadic lists of §7 -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset Matrix LateSign OrderData Correction
open Slicing.Body (signingConstant)
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ D X H : ℝ} {I S R K : Finset (Fin n)}
  {x x' : Fin n → ℝ} {ε ε' : Vertex n}
  {d : LogData n k} {t : d.Test} {r : Proposal s.q s.rows}

def baseCoeff (C c₁ e : ℝ) := max (max 1 (32*C/e^2))
  (max (3*C) (max (400*signingConstant^2) (4*liftCoeff C c₁)))

def energyCoeff (C c₁ e : ℝ) := 126*(11*baseCoeff C c₁ e)^2

set_option maxHeartbeats 1250000 in
theorem eq58_dyadic (v : Slicing.Paper.Signing s w r) (l : Dyadic o)
    (hD : 1 < D) (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)
    {q : Setup ((l.chain hD incl A₀).freeze D) l.group
      ((l.chain hD incl A₀).fixed D v.falls) w I C μ}
    (h : LiftEnergy.Signing q S x ε) (h' : LiftEnergy.Signing q R x' ε')
    {y y' : o.Component → Lift.X (Width n k l.last)}
    (hy : counterpart q S x ε t y) (hy' : counterpart q R x' ε' t y')
    (hl : s.late = true) (hc : 0 ≤ s.cp) (ha : o.a = s.d.a) (hp : o.p = s.d.p)
    (hX : 0 ≤ X)
    (hf : v.falls ⊆ o.recent)
    (hAK : (l.chain hD incl A₀).A = o.restrict K)
    (hu : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2)) :
    Energy w o t D X (energyCoeff C s.c₁ r.c₁) (o.restrict K)
      (fixedSum q S x ε R x' ε' + pairedLift q y y') := by
  let B := baseCoeff C s.c₁ r.c₁
  have hb : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hc₁ : 32*C/r.c₁^2 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hbm : B ≤ 11*B := by linarith only [hb]
  have hC : 3*C ≤ 11*B := (le_max_left _ _).trans ((le_max_right _ _).trans hbm)
  have ht : 400*signingConstant^2 ≤ 11*B :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hbm))
  have he : 4*liftCoeff C s.c₁ ≤ 11*B :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hbm))
  have ha₁ := q.ha.trans (div_le_self zero_le_one o.tg)
  have hJ := (l.count ha₁ q.hm).trans (mul_le_mul_of_nonneg_right
    (show (11:ℝ) ≤ 11*B by linarith only [hb]) o.tp.le)
  obtain ⟨hr',hr⟩ := Dyadic.selected_light_restrict v l hD incl A₀ hp ha ha₁ q.hm q.hp hf q.hJ.choose_spec hb hc₁
  rw [← hAK]
  refine eq58_signed (b:=l.chain hD incl A₀) (falls:=v.falls) (g:=l.group) (q:=q)
    h h' hy hy' hl hc ha hp hD hX (hb.trans hbm)
    (by linarith only [hC,q.hp.pos]) ht he hJ (l.group_height D) hr hr' ?_
  intro Y
  rw [hAK]
  have hp' := o.pp
  have ha' := o.ap
  have hT := o.tp
  refine (o.out_restrict K (mul_nonneg (by norm_num) q.hp.pos.le) hu Y).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC ha'.le) hp'.le) (by positivity))
    (sum_nonneg fun _ _ => sq_nonneg _)

end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # §9.1. The reserved signs and (58) for every subsequent outgoing test -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset Matrix LateSign OrderData Correction
open scoped Classical
variable {N n k m J : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ D X : ℝ} {I K : Finset (Fin n)}
  {r : Proposal s.q s.rows}

/-- This list precedes both signings and does not depend on the outcome. -/
def falling (w : Move s.data) (r : Proposal s.q s.rows) :=
  (s.q.ordinary \ r.X).filter fun j => w.fall s.q.ordinary j

section
variable {f : Frozen k m n J} {g : ℕ → o.Component} {p : ℕ → Submodule ℝ (Lift.X (n+k))}
  {q : Setup f g p w I C μ} {input : Reserved.Data (system q) r} (c : input.Choice)

def includesTest (input : Reserved.Data (system q) r) : Prop :=
  ∀ j, ∃ i, testRows f p j = input.B i

theorem first_sign (hb : includesTest input) :
    LiftEnergy.Signing q (input.first c.t c.R) w.z c.α := by
  refine ⟨c.hα,fun j => ?_⟩
  obtain ⟨i,h⟩ := hb j
  rw [h]
  exact c.hαB i

theorem second_sign (hb : includesTest input) :
    LiftEnergy.Signing q (c.t.J₂ input.κ) (w.z+c.G) c.β := by
  refine ⟨c.hβ,fun j => ?_⟩
  obtain ⟨i,h⟩ := hb j
  rw [h]
  exact c.hβB i

def matchedPair {d : LogData n k} (t : d.Test)
    (y y' : o.Component → Lift.X (Width n k J)) : Prop :=
  counterpart q (input.first c.t c.R) w.z c.α t y ∧
  counterpart q (c.t.J₂ input.κ) (w.z+c.G) c.β t y'

theorem choose_lifts {d : LogData n k} (t : d.Test) :
    ∃ y y', matchedPair c t y y' := by
  obtain ⟨y,h₁,h₂⟩ := c.hα.lifts d t
  obtain ⟨y',h₁',h₂'⟩ := c.hβ.lifts d t
  exact ⟨y,y',⟨h₁,h₂⟩,h₁',h₂'⟩

end

section
variable (l : Dyadic o) (hD : 1 < D) (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)
  {q : Setup ((l.chain hD incl A₀).freeze D) l.group
    ((l.chain hD incl A₀).fixed D (falling w r)) w I C μ}
  {input : Reserved.Data (system q) r}

set_option maxHeartbeats 1200000 in
theorem eq58_choice (c : input.Choice) (hb : includesTest input)
    {d : LogData n k} {t : d.Test} {y y' : o.Component → Lift.X (Width n k l.last)}
    (hy : matchedPair c t y y')
    (hl : s.late = true) (hc : 0 ≤ s.cp) (ha : o.a = s.d.a) (hp : o.p = s.d.p)
    (hX : 0 ≤ X)
    (hf : falling w r ⊆ o.recent)
    (hAK : (l.chain hD incl A₀).A = o.restrict K)
    (hu : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2)) :
    Energy w o t D X (energyCoeff C s.c₁ r.c₁) (o.restrict K)
      (c.Yb + pairedLift q y y') :=
  eq58_dyadic c.signing l hD incl A₀ (q:=q) (first_sign c hb) (second_sign c hb)
    hy.1 hy.2 hl hc ha hp hX hf hAK hu

set_option maxHeartbeats 1200000 in
theorem choose_with_energy (input : Reserved.Data (system q) r) (hb : includesTest input)
    (hl : s.late = true) (hc : 0 ≤ s.cp) (ha : o.a = s.d.a) (hp : o.p = s.d.p)
    (hf : falling w r ⊆ o.recent)
    (hAK : (l.chain hD incl A₀).A = o.restrict K)
    (hu : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2)) :
    ∃ c : input.Choice, ∀ (d : LogData n k) (t : d.Test), ∃ y y',
      matchedPair c t y y' ∧ ∀ X : ℝ, 0 ≤ X →
      Energy w o t D X (energyCoeff C s.c₁ r.c₁) (o.restrict K)
        (c.Yb + pairedLift q y y') := by
  obtain ⟨c⟩ := input.choose
  refine ⟨c,fun d t => ?_⟩
  obtain ⟨y,y',hy⟩ := choose_lifts c t
  exact ⟨y,y',hy,fun X hX => eq58_choice l hD incl A₀ c hb hy hl hc ha hp hX hf hAK hu⟩

end
end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # §9.1. Fixed and variable errors separately on a single signing -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Lift OrderData Reserved Slicing.Manuscript.MatrixDrop
open LiftEnergy (liftSum liftVec counterpart falling)
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise
variable {N n m k J : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {C μ B D : ℝ} {I S : Finset (Fin n)}
  {b : Correction.Chain o m J} {g : ℕ → o.Component} {falls : Finset (Fin k)}
  {q : Setup (b.freeze D) g (b.fixed D falls) w I C μ}
  {x : Fin n → ℝ} {ε : Vertex n} {y : o.Component → X (Width n k J)}
  {d : LogData n k} {t : d.Test}

/-- The scalar constraints may coexist with any other conditions
imposed before the two signings. -/
structure Scalar (q : Setup (b.freeze D) g (b.fixed D falls) w I C μ) (B : ℝ) : Prop where
  raw : ∀ z ∈ signingConstant • q.A, z ∈ signingConstant • signedBody
    (b.freeze D) g b.A (b.fixed D falls) B
  lift : ∀ z ∈ signingConstant • q.K, z ∈ signingConstant • liftBody (b.freeze D) g b.A B

def blockTolerance (N : ℕ) (B : ℝ) :=
  signingConstant*(formBound B (L N)*(1/L N^6))

theorem blockTolerance_nn (N : ℕ) (B : ℝ) : 0 ≤ blockTolerance N B := by
  have hs := signingConstant_pos
  have hl : 0 ≤ L N^6 := Even.pow_nonneg (by decide) _
  exact mul_nonneg hs.le (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (div_nonneg zero_le_one hl))

def Piece (b : Correction.Chain o m J) (D : ℝ) (ξ : Fin n → ℝ)
    (z v : ℕ → Fin (n+k) → ℝ) (j : Fin k) (i : ℕ) (δ : ℝ) : Prop :=
  let f := b.freeze D
  let a := b.A j
  let raw := a ⬝ᵥ (f.P i *ᵥ ξ)
  let fixed := a ⬝ᵥ (f.block i *ᵥ z i)
  let lift := a ⬝ᵥ (f.block i *ᵥ v i)
  if j ∈ b.preceding i then |raw| ≤ δ ∧ |fixed| ≤ δ ∧ |lift| ≤ δ
  else fixed = raw ∧ lift = 0

theorem Piece.add {ξ ξ' : Fin n → ℝ} {z v z' v' : ℕ → Fin (n+k) → ℝ}
    {j : Fin k} {i : ℕ} {δ : ℝ}
    (h : Piece b D ξ z v j i δ) (h' : Piece b D ξ' z' v' j i δ) :
    Piece b D (ξ+ξ') (z+z') (v+v') j i (2*δ) := by
  simp only [Piece,Pi.add_apply,mulVec_add,dotProduct_add,two_mul] at h h' ⊢
  by_cases hj : j ∈ b.preceding i
  · rw [ite_eq_left hj] at h h' ⊢
    exact ⟨(abs_add_le _ _).trans (add_le_add h.1 h'.1),
      (abs_add_le _ _).trans (add_le_add h.2.1 h'.2.1),
      (abs_add_le _ _).trans (add_le_add h.2.2 h'.2.2)⟩
  · rw [ite_eq_right hj] at h h' ⊢
    rw [h.1,h'.1,h.2,h'.2,add_zero]
    exact ⟨rfl,rfl⟩


theorem Scalar.piece (hc : Scalar q B) (hs : (system q).Signed S x ε)
    (hy : counterpart q S x ε t y)
    (hh : ∀ i ≤ J, (b.freeze D).ρ*(b.freeze D).h i ≤ 1/L N^12)
    (j : Fin k) (hj : j ∈ o.heavy ∪ falls) (i : ℕ) (hi : i ≤ J) :
    Piece b D (displacement S x ε) (projected q S x ε) (liftVec o g (J:=J) (k:=k) y)
      j i (blockTolerance N B) := by
  let f := b.freeze D
  let p := b.fixed D falls
  let l : Fin (J+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  by_cases hp : j ∈ b.preceding i
  · obtain ⟨he,hz⟩ := signed_parts f g b.A p (hc.raw _ (of_signed q hs).body)
    have ht := div_nonneg zero_le_one (pow_pos o.lp 6).le
    have h := preceding_norm b D l j hp (hh i hi)
    have he' := scalar_of_lift f g b.A he l j ht h
    rw [extracted_error o f g (fill S x ε) ε l hi,mulVec_mulVec,f.maps l hi] at he'
    simp only [Piece,ite_eq_left hp]
    exact ⟨he',scalar_of_lift f g b.A hz l j ht h,
      scalar_of_lift f g b.A (hc.lift y hy.1) l j ht h⟩
  · have hi' : j ∈ b.selected falls i := mem_sdiff.mpr ⟨hj,hp⟩
    have hz := extracted_fixed o g p f (fill S x ε) ε i hi
    have hv := extracted_kernel o g p (J:=J) (v:=y) hy.2.kernel i hi
    simp only [Piece,ite_eq_right hp]
    exact ⟨(congrArg (fun z => b.A j ⬝ᵥ (f.block i *ᵥ z)) hz).trans
      (f.fixed_match (b.selected falls i) b.A i hi hi' _),
      f.variable_zero (b.selected falls i) b.A i hi' _ hv⟩

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §9.1. Energy of the correction prepared at the preceding step

The age cutoff and (42) imply that every unmarked fall belongs to
the original list of recent proposals. All light-frame estimates are
taken before the optional deletion.
-/
noncomputable section
namespace Slicing.Paper
open Finset OrderData
open scoped Classical
variable {N n k m : ℕ} {ι κ : Type*}

theorem Proposal.recent_of_cutoff {q : Groups N k κ} {x : RowData n k}
    (r : Proposal q x) (hph : r.phaseOne = false) (hl : q.lateStart ≤ q.now + 1)
    {a : ℝ} (ha : 0 < a) (pl : Bool) {j : Fin k} (hj : j ∉ r.X)
    (hf : (r.order hph a ha pl).fend ≤ (r.order hph a ha pl).f j) :
    j ∈ (r.order hph a ha pl).recent := by
  let Q := r.proposed hph
  let o := r.order hph a ha pl
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hj⟩,fun ho => ?_⟩
  let i := r.labelOf j
  have hi : i ∈ Q.I := (r.label_mem hj).1
  have hs : ({i} : Finset (κ ⊕ ℝ)) ⊆ Q.eligible :=
    singleton_subset_iff.mpr (mem_filter.mpr ⟨hi,Or.inr hl⟩)
  have hw := Q.old_weights hs (fun t ht => (mem_singleton.mp ht).symm ▸ ho)
  rw [sum_singleton] at hw
  have h₁ : o.f j ≤ 1/L N^20 := by
    change Q.w i/(2*q.p) ≤ _
    rw [← r.proposed_price hph]
    exact (div_le_iff₀ Q.pp).mpr (hw.trans_eq (by ring))
  have hL : 1 < L N := by
    have h := (le_self_pow₀ q.tg (by decide : (3:ℕ) ≠ 0)).trans q.hcube
    linarith only [q.ht,h]
  have h₂ : 1/L N^20 < 1/(q.M*L N*T N) := by
    have hp : 0 < q.M*L N*T N := mul_pos (mul_pos o.mp o.lp) o.tp
    exact one_div_lt_one_div_of_lt hp (q.range_le.trans_lt
      (pow_lt_pow_right₀ hL (by decide)))
  exact (h₁.trans_lt h₂).not_ge (o.fend_lower.trans hf)

namespace LiftEnergy
open LateSign Correction
variable {s : MaxInput N n k ι} {w : Move s.data} {o : OrderData N n k}
  {C μ D : ℝ} {I K : Finset (Fin n)} {r : Proposal s.q s.rows}
  {q₀ : Groups N k κ} {x₀ : RowData n k}

theorem prepared_data (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (ha : 0 < s.d.a) (pl : Bool)
    (ho : o = prev.order hph s.d.a ha pl)
    (hp : s.d.p = 2*q₀.p) (hpl : pl = true → s.d.a = 1/T N)
    (haL : 1/L N ≤ o.a) (hC : prev.C ≤ C)
    (hkeep : ∀ j ∈ s.q.ordinary, j ∉ prev.X ∧ s.q.rowRatio j = o.f j)
    (hmark : ∀ j ∈ s.q.ordinary, w.fall s.q.ordinary j → s.q.rowRatio j < o.fend → j ∈ r.X) :
    o.a = s.d.a ∧ o.p = s.d.p ∧ falling w r ⊆ o.recent ∧
    ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2) := by
  subst o
  let o := prev.order hph s.d.a ha pl
  refine ⟨rfl,hp.symm,?_,?_⟩
  · intro j hj
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    obtain ⟨hj,hx⟩ := mem_sdiff.mp hj
    obtain ⟨hk,he⟩ := hkeep j hj
    apply prev.recent_of_cutoff hph hl₀ ha pl hk
    rw [← he]
    exact le_of_not_gt (fun ht => hx (hmark j hj hf ht))
  · intro Y
    refine (prev.order_out hph hl₀ s.d.a ha pl haL hpl Y).trans ?_
    have hT := o.tp
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC (by norm_num)) o.ap.le) o.pp.le) (by positivity))
      (sum_nonneg fun _ _ => sq_nonneg _)

set_option maxHeartbeats 1200000 in
theorem choose_prepared (l : Dyadic o) (hD : 1 < D) (incl : Fin n ↪ Fin m)
    (A₀ : Fin k → Fin m → ℝ)
    {q : Setup ((l.chain hD incl A₀).freeze D) l.group
      ((l.chain hD incl A₀).fixed D (falling w r)) w I C μ}
    (input : Reserved.Data (system q) r) (hb : includesTest input)
    (hl : s.late = true) (hc : 0 ≤ s.cp) (prev : Proposal q₀ x₀)
    (hph : prev.phaseOne = false) (hl₀ : q₀.lateStart ≤ q₀.now+1) (ha : 0 < s.d.a) (pl : Bool)
    (ho : o = prev.order hph s.d.a ha pl)
    (hp : s.d.p = 2*q₀.p) (hpl : pl = true → s.d.a = 1/T N) (hC : prev.C ≤ C)
    (hkeep : ∀ j ∈ s.q.ordinary, j ∉ prev.X ∧ s.q.rowRatio j = o.f j)
    (hmark : ∀ j ∈ s.q.ordinary, w.fall s.q.ordinary j → s.q.rowRatio j < o.fend → j ∈ r.X)
    (hAK : (l.chain hD incl A₀).A = o.restrict K) :
    ∃ c : input.Choice, ∀ (d : LogData n k) (t : d.Test), ∃ y y',
      matchedPair c t y y' ∧ ∀ X : ℝ, 0 ≤ X →
      Energy w o t D X (energyCoeff C s.c₁ r.c₁) (o.restrict K)
        (c.Yb + pairedLift q y y') := by
  obtain ⟨ha',hp',hf,hu⟩ := prepared_data prev hph hl₀ ha pl ho hp hpl q.ha' hC hkeep hmark
  exact choose_with_energy l hD incl A₀ input hb hl hc ha' hp' hf hAK hu

end LiftEnergy
end Slicing.Paper
end
end

@[expose] public section

/-! # §9.1. The coordinate estimate of (58)

The scalar constraints are imposed on all blocks simultaneously. Their
dual norm on a coordinate is bounded by the corresponding height. The
sum of these heights is controlled by the last dyadic scale. -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset Matrix LateSign OrderData Correction Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise

variable {N n k m J r : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ D B : ℝ} {I S R : Finset (Fin n)}
  {f : Frozen k m n J} {g : ℕ → o.Component}
  {p : ℕ → Submodule ℝ (Lift.X (n+k))} {x x' : Fin n → ℝ} {ε ε' : Vertex n}
  {a : LogData n k} {t : a.Test}

theorem form_lift {A : Fin r → Fin n → ℝ} {v : o.Component → Lift.X (Width n k J)}
    (hv : v ∈ signingConstant • liftBody f g A B)
    (j : Fin r) (u : ℕ → ℝ) (hu : ∀ i ≤ J, 0 ≤ u i)
    (h : ∀ i ≤ J, ∀ x, (A j ⬝ᵥ (f.block i *ᵥ x))^2 ≤ u i ^2 * normSq x) :
    |A j ⬝ᵥ liftSum f (liftVec o g (J:=J) (k:=k) v)| ≤
      signingConstant*(Lift.formBound B (L N)*(∑ i ∈ range (J+1), u i)) := by
  rw [liftSum,dotProduct_sum, mul_sum,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  exact scalar_of_lift f g A hv ⟨i,mem_range.mp hi⟩ j (hu i hi') (h i hi')

theorem coord_norm (ht : ∀ i, f.test i ≤ 1) (j : Fin n) (i : ℕ) (hi : i ≤ J)
    (x : Fin (n+k) → ℝ) :
    (Pi.single j (1:ℝ) ⬝ᵥ (f.block i *ᵥ x))^2 ≤ f.h i ^ 2 * normSq x := by
  have hh : normSq ((f.block i).row j) ≤ f.h i ^ 2 :=
    eq56_row f.D (initial i) (f.P_psd i hi) (f.hp i hi).le j (f.diag_of_test j (ht j) i hi)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (normSq_nn x))
  rw [single_dotProduct,one_mul]
  simpa only [normSq,dotProduct,mulVec,sq,Matrix.row] using
    sum_mul_sq_le_sq_mul_sq univ (f.block i j) x

theorem form_signed {q : Setup f g p w I C μ} {A : Fin r → Fin n → ℝ}
    (h : Signing q S x ε) (h' : Signing q R x' ε')
    {y y' : o.Component → Lift.X (Width n k J)}
    (hy : counterpart q S x ε t y) (hy' : counterpart q R x' ε' t y')
    (hA : ∀ v ∈ signingConstant • q.A, v ∈ signingConstant • signedBody f g A p B)
    (hK : ∀ v ∈ signingConstant • q.K, v ∈ signingConstant • liftBody f g A B)
    (j : Fin r) (u : ℕ → ℝ) (hu : ∀ i ≤ J, 0 ≤ u i)
    (hh : ∀ i ≤ J, ∀ x, (A j ⬝ᵥ (f.block i *ᵥ x))^2 ≤ u i ^2 * normSq x) :
    |A j ⬝ᵥ (fixedSum q S x ε R x' ε' + pairedLift q y y')| ≤
      4*(signingConstant*(Lift.formBound B (L N)*(∑ i ∈ range (J+1), u i))) := by
  have hv := (signed_parts f g A p (hA _ (of_signed q h.signed).body)).2
  have hv' := (signed_parts f g A p (hA _ (of_signed q h'.signed).body)).2
  have h₁ := form_lift hv j u hu hh
  have h₂ := form_lift hv' j u hu hh
  have h₃ := form_lift (hK _ hy.1) j u hu hh
  have h₄ := form_lift (hK _ hy'.1) j u hu hh
  rw [fixedSum,pairedLift_eq,pairedLift_eq,sum_lift,sum_lift,
    dotProduct_add,dotProduct_add,dotProduct_add]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    ((abs_add_le _ _).trans (add_le_add h₃ h₄))).trans_eq (by ring))

theorem height_total (d : Dyadic o) (hD : 1 < D) (hm : o.M ≤ T N) :
    (∑ i ∈ range (d.last+1), d.height D i) ≤ 5*L N^2/o.p := by
  have ht : T N ^ 2 ≤ L N :=
    (pow_le_pow_right₀ o.tg (by decide : 2 ≤ 3)).trans o.log_cube
  have hu := (d.mult_le d.last le_rfl).trans ((o.component_inv hm (d.group d.last)).trans
    ((mul_le_mul_of_nonneg_left ht o.lp.le).trans_eq (sq _).symm))
  simp only [Dyadic.height,← sum_div,← mul_sum]
  apply div_le_div_of_nonneg_right _ o.pp.le
  exact (mul_le_of_le_one_left (sum_nonneg fun i _ => (d.pos i).le)
    (eta_range o hD).2).trans ((d.prefix_sum d.last).trans
      (mul_le_mul_of_nonneg_left hu (by norm_num)))

theorem coord_scalar (hp : o.p = s.d.p) (P : Height.Params s.data)
    (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*(B+16)) ≤ L N) :
    4*(signingConstant*(Lift.formBound B (L N)*(5*L N^2/o.p))) ≤ s.d.r/s.d.L^10 := by
  have hpp := o.pp
  have hl := o.lp
  have hr : s.d.r = P.drad*s.d.Λ/(9*o.p) := by rw [hp]; exact P.hr
  have hsq : Real.sqrt (L N) ≤ L N := Real.sqrt_le_iff.mpr
    ⟨hl.le,le_self_pow₀ o.hl (by decide)⟩
  have h1 := mul_le_mul hlarge hsq (Real.sqrt_nonneg _) hl.le
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ L N ^ 12)
  have h3 : L N * L N * L N ^ 12 ≤ P.drad*s.d.Λ := by
    rw [show L N * L N * L N ^ 12 = L N ^ 14 by ring]
    exact ((pow_le_pow_right₀ o.hl (by decide : 14 ≤ 200)).trans hΛ).trans
      (le_mul_of_one_le_left (show 0 ≤ s.d.Λ from P.hΛ.le) P.hd)
  rw [hr,s.hL,Lift.formBound]
  field_simp
  linarith only [h2.trans h3]

theorem coord_signed {d : Dyadic o} {hD : 1 < D} {incl : Fin n ↪ Fin m}
    {A₀ : Fin k → Fin m → ℝ}
    {q : Setup ((d.chain hD incl A₀).freeze D) d.group p w I C μ}
    (h : Signing q S x ε) (h' : Signing q R x' ε')
    {y y' : o.Component → Lift.X (Width n k d.last)}
    (hy : counterpart q S x ε t y) (hy' : counterpart q R x' ε' t y')
    (ht : ∀ i, ((d.chain hD incl A₀).freeze D).test i ≤ 1)
    (hA : ∀ v ∈ signingConstant • q.A, v ∈ signingConstant • signedBody
      ((d.chain hD incl A₀).freeze D) d.group (fun i : Fin n => Pi.single i 1) p B)
    (hK : ∀ v ∈ signingConstant • q.K, v ∈ signingConstant • liftBody
      ((d.chain hD incl A₀).freeze D) d.group (fun i : Fin n => Pi.single i 1) B)
    (hp : o.p = s.d.p) (P : Height.Params s.data) (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*(B+16)) ≤ L N) :
    ‖fixedSum q S x ε R x' ε' + pairedLift q y y'‖ ≤ s.d.r/s.d.L^10 := by
  have hl : 0 < s.d.L := s.hL.symm ▸ o.lp
  apply (pi_norm_le_iff_of_nonneg (div_nonneg s.d.r_nn (pow_nonneg hl.le _))).mpr
  intro j
  have hv := form_signed h h' hy hy' hA hK j (d.height D)
    (fun i _ => (d.height_pos D hD i).le) (coord_norm ht j)
  rw [single_dotProduct,one_mul] at hv
  rw [Real.norm_eq_abs]
  refine hv.trans (le_trans ?_ (coord_scalar hp P hΛ hlarge))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (height_total d hD q.hm)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) signingConstant_pos.le)
    (by norm_num)

end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # §9.1. Enforcing the three families of scalar tests in a single signing -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset Matrix LateSign OrderData Correction
open Slicing.Body (signingConstant)
open scoped Pointwise

variable {N n k m J : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ D B : ℝ} {I : Finset (Fin n)}
  {g : ℕ → o.Component} {b : Chain o m J} {r : Proposal s.q s.rows}
  {p : ℕ → Submodule ℝ (Lift.X (n+k))}

/-- For the system built by scalarSetup, the two proofs are projection
onto the second factor of an intersection and inclusion by equality. -/
structure Stacked (q : Setup (b.freeze D) g p w I C μ) (B : ℝ) : Prop where
  raw : q.A ⊆ signedBody (b.freeze D) g (stacked b.A s.rows.c) p B
  lifts : q.K ⊆ liftBody (b.freeze D) g (stacked b.A s.rows.c) B

section
variable {q : Setup (b.freeze D) g p w I C μ} (h : Stacked q B)

theorem Stacked.raw_tests (h : Stacked q B) {v : o.Component → Lift.X (Width n k J)}
    (hv : v ∈ signingConstant • q.A) :
    v ∈ signingConstant • signedBody (b.freeze D) g b.A p B ∧
    v ∈ signingConstant • signedBody (b.freeze D) g (fun i : Fin n => Pi.single i 1) p B ∧
    v ∈ signingConstant • signedBody (b.freeze D) g s.rows.c p B := by
  obtain ⟨z,hz,rfl⟩ := Set.mem_smul_set.mp hv
  exact unstack_signed (Set.mem_smul_set.mpr ⟨z,h.raw hz,rfl⟩)

theorem Stacked.lift_tests (h : Stacked q B) {v : o.Component → Lift.X (Width n k J)}
    (hv : v ∈ signingConstant • q.K) :
    v ∈ signingConstant • liftBody (b.freeze D) g b.A B ∧
    v ∈ signingConstant • liftBody (b.freeze D) g (fun i : Fin n => Pi.single i 1) B ∧
    v ∈ signingConstant • liftBody (b.freeze D) g s.rows.c B := by
  obtain ⟨z,hz,rfl⟩ := Set.mem_smul_set.mp hv
  exact unstack_lift (Set.mem_smul_set.mpr ⟨z,h.lifts hz,rfl⟩)

end

theorem Stacked.scalar {falls : Finset (Fin k)}
    {q : Setup (b.freeze D) g (b.fixed D falls) w I C μ}
    (h : Stacked q B) : LateSign.Scalar q B :=
  ⟨fun _ hv => (h.raw_tests hv).1,fun _ hv => (h.lift_tests hv).1⟩

variable {l : Dyadic o} {hD : 1 < D} {incl : Fin n ↪ Fin m}
    {A₀ : Fin k → Fin m → ℝ}
    {q : Setup ((l.chain hD incl A₀).freeze D) l.group
      ((l.chain hD incl A₀).fixed D (falling w r)) w I C μ}
    {input : Reserved.Data (system q) r}

theorem Stacked.coordinates (h : Stacked q B) (c : input.Choice) (hb : includesTest input)
    {d : LogData n k} {t : d.Test} {y y' : o.Component → Lift.X (Width n k l.last)}
    (hy : matchedPair c t y y')
    (ht : ∀ i, ((l.chain hD incl A₀).freeze D).test i ≤ 1)
    (hp : o.p = s.d.p) (P : Height.Params s.data) (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*(B+16)) ≤ L N) :
    ‖c.Yb + pairedLift q y y'‖ ≤ s.d.r/s.d.L^10 :=
  coord_signed (first_sign c hb) (second_sign c hb) hy.1 hy.2 ht
    (fun _ hv => (h.raw_tests hv).2.1) (fun _ hv => (h.lift_tests hv).2.1) hp P hΛ hlarge

end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # §9.1. The old row bound at the correction in (58) -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset Matrix LateSign OrderData Correction Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise

variable {N n k m J r : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ D B : ℝ} {I S R : Finset (Fin n)}
  {f : Frozen k m n J} {g : ℕ → o.Component}
  {p : ℕ → Submodule ℝ (Lift.X (n+k))} {x x' : Fin n → ℝ} {ε ε' : Vertex n}
  {a : LogData n k} {t : a.Test}

theorem old_norm (q : Setup f g p w I C μ)
    (hp : o.p = s.d.p) (hl : s.late = true) (j : Fin k) (hj : j ∈ s.q.oldRows)
    (i : ℕ) (hi : i ≤ J) (hh : f.h i ≤ L N^2/o.p) (x : Fin (n+k) → ℝ) :
    (s.rows.c j ⬝ᵥ (f.block i *ᵥ x))^2 ≤ (Real.sqrt C/L N^9)^2 * normSq x := by
  let v := f.block i *ᵥ x
  have h₀ : (s.rows.c j ⬝ᵥ v)^2 ≤ rows s.rows.c s.q.oldRows v :=
    single_le_sum (f := fun l => (s.rows.c l ⬝ᵥ v)^2) (fun _ _ => sq_nonneg _) hj
  have h₁ : rows s.rows.c s.q.oldRows v ≤ C*o.p/L N^20 * normSq v := by
    rw [hp,s.hp]
    simpa only [normSq,dotProduct,sq] using q.hr.old_frame (s.late_iff.mp hl) v
  have h₂ : normSq v ≤ f.h i * normSq x :=
    eq56_op f.D (initial i) (f.P_psd i hi) (f.hp i hi).le (f.P_le_one i) x
  have hc := q.hr.constants.2
  have hp' := o.pp
  have hl' := o.lp
  refine (h₀.trans h₁).trans ((mul_le_mul_of_nonneg_left
    (h₂.trans (mul_le_mul_of_nonneg_right hh (normSq_nn _)))
    (by positivity : 0 ≤ C*o.p/L N^20)).trans_eq ?_)
  rw [div_pow,Real.sq_sqrt hc.le]
  field_simp

theorem old_scalar (o : OrderData N n k) (C B : ℝ)
    (hJ : ((J+1:ℕ):ℝ) ≤ 11 * T N) :
    4*(signingConstant*(Lift.formBound B (L N)*
      (∑ _i ∈ range (J+1), Real.sqrt C/L N^9))) ≤
      44*signingConstant*Real.sqrt (2*(B+16))*Real.sqrt C/L N^8 := by
  have hl := o.lp
  have ht : T N^2 ≤ L N := (pow_le_pow_right₀ o.tg (by decide : 2 ≤ 3)).trans o.log_cube
  have h₀ := Real.le_sqrt_of_sq_le ht
  have h₁ := hJ.trans (mul_le_mul_of_nonneg_left h₀ (by norm_num))
  have hs := signingConstant_pos
  rw [sum_const,card_range,nsmul_eq_mul,Lift.formBound]
  calc
    _ ≤ 4*(signingConstant*(Real.sqrt (2*(B+16))*Real.sqrt (L N)*
        (11*Real.sqrt (L N)*(Real.sqrt C/L N^9)))) := by gcongr
    _ = _ := by
      field_simp
      ring_nf
      rw [Real.sq_sqrt hl.le]
      ring

section Signed
variable {d : Dyadic o} {hD : 1 < D} {incl : Fin n ↪ Fin m}
    {A₀ : Fin k → Fin m → ℝ}
    {q : Setup ((d.chain hD incl A₀).freeze D) d.group p w I C μ}
    {y y' : o.Component → Lift.X (Width n k d.last)}

theorem old_signed (h : Signing q S x ε) (h' : Signing q R x' ε')
    (hy : counterpart q S x ε t y) (hy' : counterpart q R x' ε' t y')
    (hA : ∀ v ∈ signingConstant • q.A, v ∈ signingConstant • signedBody
      ((d.chain hD incl A₀).freeze D) d.group s.rows.c p B)
    (hK : ∀ v ∈ signingConstant • q.K, v ∈ signingConstant • liftBody
      ((d.chain hD incl A₀).freeze D) d.group s.rows.c B)
    (hp : o.p = s.d.p) (hl : s.late = true) (j : Fin k) (hj : j ∈ s.q.oldRows) :
    |s.rows.c j ⬝ᵥ (fixedSum q S x ε R x' ε' + pairedLift q y y')| ≤
      44*signingConstant*Real.sqrt (2*(B+16))*Real.sqrt C/L N^8 := by
  have ha := q.ha.trans (div_le_self zero_le_one o.tg)
  refine le_trans ?_ (old_scalar o C B (d.count ha q.hm))
  refine form_signed h h' hy hy' hA hK j (fun _ => Real.sqrt C/L N^9)
    (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (pow_nonneg o.lp.le 9)) ?_
  intro i hi
  refine old_norm q hp hl j hj i hi ?_
  have ht : T N^2 ≤ L N := (pow_le_pow_right₀ o.tg (by decide : 2 ≤ 3)).trans o.log_cube
  have hu := (d.mult_le i hi).trans ((o.component_inv q.hm (d.group i)).trans
    ((mul_le_mul_of_nonneg_left ht o.lp.le).trans_eq (sq _).symm))
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (d.pos i).le (eta_range o hD).2).trans hu) o.pp.le

end Signed
end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # §9.1. Simultaneous energy, radius and old-row estimates -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset Matrix LateSign OrderData Correction
open Slicing.Body (signingConstant)
open scoped Pointwise

variable {N n k m J : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ D B : ℝ} {I K : Finset (Fin n)}
  {r : Proposal s.q s.rows} {q₀ : Groups N k κ} {x₀ : RowData n k}

section
variable {l : Dyadic o} {hD : 1 < D} {incl : Fin n ↪ Fin m}
    {A₀ : Fin k → Fin m → ℝ}
    {q : Setup ((l.chain hD incl A₀).freeze D) l.group
      ((l.chain hD incl A₀).fixed D (falling w r)) w I C μ}
    {input : Reserved.Data (system q) r}

theorem Stacked.old (h : Stacked q B) (c : input.Choice) (hb : includesTest input)
    {d : LogData n k} {t : d.Test} {y y' : o.Component → Lift.X (Width n k l.last)}
    (hy : matchedPair c t y y')
    (hp : o.p = s.d.p) (hl : s.late = true) (j : Fin k) (hj : j ∈ s.q.oldRows) :
    |s.rows.c j ⬝ᵥ (c.Yb + pairedLift q y y')| ≤
      44*signingConstant*Real.sqrt (2*(B+16))*Real.sqrt C/L N^8 :=
  old_signed (first_sign c hb) (second_sign c hb) hy.1 hy.2
    (fun _ hv => (h.raw_tests hv).2.2) (fun _ hv => (h.lift_tests hv).2.2) hp hl j hj

end

set_option maxHeartbeats 1200000 in
theorem choose_complete (l : Dyadic o) (hD : 1 < D) (incl : Fin n ↪ Fin m)
    (A₀ : Fin k → Fin m → ℝ)
    {q : Setup ((l.chain hD incl A₀).freeze D) l.group
      ((l.chain hD incl A₀).fixed D (falling w r)) w I C μ}
    (input : Reserved.Data (system q) r) (hb : includesTest input)
    (hl : s.late = true) (hc : 0 ≤ s.cp) (prev : Proposal q₀ x₀)
    (hph : prev.phaseOne = false) (hl₀ : q₀.lateStart ≤ q₀.now+1) (ha : 0 < s.d.a) (pl : Bool)
    (ho : o = prev.order hph s.d.a ha pl)
    (hp : s.d.p = 2*q₀.p) (hpl : pl = true → s.d.a = 1/T N) (hC : prev.C ≤ C)
    (hkeep : ∀ j ∈ s.q.ordinary, j ∉ prev.X ∧ s.q.rowRatio j = o.f j)
    (hmark : ∀ j ∈ s.q.ordinary, w.fall s.q.ordinary j → s.q.rowRatio j < o.fend → j ∈ r.X)
    (hAK : (l.chain hD incl A₀).A = o.restrict K)
    (h : Stacked q B) (ht : ∀ i, ((l.chain hD incl A₀).freeze D).test i ≤ 1)
    (P : Height.Params s.data) (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*(B+16)) ≤ L N) :
    ∃ c : input.Choice, ∀ (d : LogData n k) (t : d.Test), ∃ y y',
      matchedPair c t y y' ∧
      ‖c.Yb + pairedLift q y y'‖ ≤ s.d.r/s.d.L^10 ∧
      (∀ j ∈ s.q.oldRows, |s.rows.c j ⬝ᵥ (c.Yb + pairedLift q y y')| ≤
        44*signingConstant*Real.sqrt (2*(B+16))*Real.sqrt C/L N^8) ∧
      ∀ X : ℝ, 0 ≤ X →
      Energy w o t D X (energyCoeff C s.c₁ r.c₁) (o.restrict K)
        (c.Yb + pairedLift q y y') := by
  have hp' : o.p = s.d.p := by rw [ho,hp]; rfl
  obtain ⟨c,hs⟩ := choose_prepared l hD incl A₀ input hb hl hc prev hph hl₀ ha pl ho hp hpl hC
    hkeep hmark hAK
  refine ⟨c,fun d t => ?_⟩
  obtain ⟨y,y',hy,he⟩ := hs d t
  exact ⟨y,y',hy,h.coordinates c hb hy ht hp' P hΛ hlarge,h.old c hb hy hp' hl,he⟩

end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # §11. A single choice of the lifts and optimizers in (14)

Extend a family on free tests by projecting first. Every score used in
the supremum is obtained from a supported test, with no increase of the
corresponding gap on projection. -/
noncomputable section
namespace Slicing.Paper
open Finset Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} {d : LogData n k}
    {u : Signing s w r} {P : Height.Params s.data}

namespace LogData.Test

theorem Free.project {t : d.Test} {J : Finset (Fin n)} (hf : t.Free J) :
    t.projectTo J = t := by
  obtain ⟨U,hU⟩ := factor t.ok.2.1
  have hu (i) (hi : i ∈ J) (l) : U i l = 0 := by
    have he := hf.2 i hi
    rw [← hU,gram_diag] at he
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp he l (mem_univ _))
  have hm : Outgoing.trim J t.S = t.S := by
    ext i l
    rw [Outgoing.trim_apply,← hU]
    split
    next h =>
      rcases h with hi|hl
      · simp [gram,Matrix.mul_apply,hu i hi]
      · simp [gram,Matrix.mul_apply,hu l hl]
    rfl
  have he : Manuscript.Transfer.project J t.D = t.D := Outgoing.project_eq hf.1
  simp only [projectTo,he,hm]

end LogData.Test
namespace Signing

structure Chosen (h : u.Scales P d) (t : d.Test) (hf : t.Free u.J) where
  Y : Fin n → ℝ
  small : ‖Y‖ ≤ s.d.r/s.d.L^10
  U : Cov n
  optimal : (h.input t hf Y small).Optimal U

namespace Chosen
variable {h : u.Scales P d} {t : d.Test} {hf : t.Free u.J}
  (c : Chosen h t hf)

def input := h.input t hf c.Y c.small

def nu (j : Fin k) := (s.d.p*c.input.l2 c.U j)⁻¹

def V :=
  ∑ j ∈ s.d.frozenI.filter (fun j => (L N)^(-5/2:ℝ) ≤ c.nu j), min 1 (c.nu j)

theorem exists_of_lift (h : u.Scales P d) (t : d.Test) (hf : t.Free u.J)
    (Y : Fin n → ℝ) (hy : ‖Y‖ ≤ s.d.r/s.d.L^10) :
    ∃ c : Chosen h t hf, c.Y = Y := by
  obtain ⟨U,hU⟩ := (h.input t hf Y hy).attained
  exact ⟨⟨Y,hy,U,hU⟩,rfl⟩

end Chosen

abbrev Selection (h : u.Scales P d) := ∀ t : d.Test, ∀ hf : t.Free u.J, Chosen h t hf

namespace Selection
variable {h : u.Scales P d} (f : Selection h)

def extend (t : d.Test) := f (t.projectTo u.J) (t.projected_free u.J)

def corrections : Corrections s w d where
  Y t := (t.projectTo u.J).D + (extend f t).Y - t.D
  U t := (extend f t).U
  psd t := (extend f t).optimal.psd

theorem score (t : d.Test) (j : Fin k) :
    (corrections f).sqScore t j = (extend f t).input.l2 (extend f t).U j := by
  unfold Corrections.sqScore
  simp only [corrections,add_sub_cancel]
  rfl

theorem projected_value (t : d.Test) :
    (corrections f).V t = (extend f t).V := by
  have e : (corrections f).nu t = (extend f t).nu := by
    ext j
    rw [Corrections.nu,score]
    rfl
  simp only [Corrections.V,e,Chosen.V]

theorem free_value (t : d.Test) (hf : t.Free u.J) :
    (corrections f).V t = (f t hf).V := by
  rw [projected_value]
  have he (v : d.Test) (hv : v.Free u.J) (e : v = t) : (f v hv).V = (f t hf).V := by
    subst v
    rfl
  exact he _ (t.projected_free u.J) hf.project

end Selection
end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §11. From supported comparisons to (16)

The local inequality below is for the errors from (27), (58), and
the signed logarithms. Its right side has no outgoing allowance or gap.
A single selection builds the supremum in (14) and yields a comparison
for all free tests, including nonmaximizers. -/
noncomputable section
namespace Slicing.Paper
open Finset Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} {d : LogData n k}
    {u : Signing s w r} {P : Height.Params s.data}
    {h : u.Scales P d} {o : OrderData N n k} {I : Finset (Fin k)} {Yb : Fin n → ℝ}
    {t : d.Test} {hf : t.Free u.J}

namespace Signing.Chosen
variable (c : Chosen h t hf)

def activeError (C : ℝ) := if s.active then C*s.τ*c.V else 0

def losses (_c : Chosen h t hf) (K H B D E : ℝ) :=
  K + H + 112*B*(T N^(-2-2*varsigma N D)*E) + d.Φ +
    (15+s.d.Cf)*T N*u.eNext + s.d.Ch*T N*u.edNext

def room (o : OrderData N n k) (D C : ℝ) :=
  s.joint/2 + (C*s.d.a+s.iota)*s.q.B + C*T N^(-varsigma N D)*s.smallRows o +
  c.activeError C + w.stepTerms/250 + 99/100*(s.Phi w.z+s.Pi w.z) +
  w.Pstar/5 + s.d.a*s.d.p*t.N/20

/-- The quantity g can retain the upper gap and the local savings in (73). -/
structure Comparison (c : Chosen h t hf) (o : OrderData N n k)
    (I : Finset (Fin k)) (Yb : Fin n → ℝ) (D C g : ℝ) : Prop where
  estimates : ∃ K H B E : ℝ,
    4*B*T N^(-2*varsigma N D) ≤ 1/1000 ∧
    s.d.a*s.d.p*(∑ i, (c.Y i)^2) ≤
      4*B*(T N^(-2-2*varsigma N D)*E + T N^(-2*varsigma N D)*(s.d.a*s.d.p*t.N)) ∧
    c.input.ExitEstimate K ∧ u.RowEstimate o I Yb t c.input H ∧
    c.losses K H B D E + g ≤ c.room o D C

end Signing.Chosen

namespace Signing.Selection
variable (f : Selection h) {D C : ℝ}

theorem error (t : d.Test) (hf : t.Free u.J) (C : ℝ) :
    (f t hf).activeError C ≤ (corrections f).err C + t.gap/T N := by
  unfold Chosen.activeError
  split
  next ha =>
    rw [← free_value f t hf]
    exact (corrections f).eq14 C ha t
  exact add_nonneg ((corrections f).err_nn _) (div_nonneg t.gap_nn s.q.tp.le)

theorem supported (hA : d.A = u.linear63 o I Yb) (hcp : 0 ≤ s.cp)
    (t : d.Test) (hf : t.Free u.J) {g : ℝ} (hc : (f t hf).Comparison o I Yb D C g) :
    w.stepTerms/200 + s.d.a*s.d.p*t.N/200 + g ≤
      (1+1/T N)*t.gap + (corrections f).Cs o D C := by
  obtain ⟨K,H,B,E,hb,hy,hk,hh,hl⟩ := hc.estimates
  have ht := h.transfer hA t hf (f t hf).Y (f t hf).small hb hy hk hh
  have he := error f t hf C
  have ha : 0 < s.d.a := P.ha
  have hp := s.d.p_pos
  have hn := mul_nonneg (mul_pos ha hp).le t.nn
  have hw := mul_nonneg ha.le w.energy_nn
  unfold Chosen.losses Chosen.room MaxInput.smallRows Move.stepTerms at hl
  rw [Move.stepTerms,Corrections.Cs,Corrections.increment]
  rw [add_mul (1:ℝ) (1/T N),one_mul,div_mul_eq_mul_div,one_mul]
  linarith only [ht,hl,he,hn,hw,w.star_nn,s.Phi_nn w.z,s.Pi_nn ha.le hcp w.z]

theorem eq16 (hA : d.A = u.linear63 o I Yb) (hcp : 0 ≤ s.cp)
    (hc : ∀ t : d.Test, ∀ hf : t.Free u.J, t.gap = 0 →
      ∃ g : ℝ, 0 ≤ g ∧ (f t hf).Comparison o I Yb D C g) :
    (corrections f).Eq16 o D C (1/200) := by
  intro t hg
  have ht : ∀ v, d.A (Manuscript.Transfer.project u.J v) = d.A v := by
    intro v
    rw [hA,u.linear63_trim]
  obtain ⟨hz,hn⟩ := t.zero_project u.J h.toNormalized.off ht h.a_pos hg
  obtain ⟨g,hg',hc'⟩ := hc _ (t.projected_free u.J) hz
  have hb := supported f hA hcp _ (t.projected_free u.J) hc'
  rw [hz,mul_zero,zero_add] at hb
  rw [hn]
  have ha : 0 < s.d.a := P.ha
  have hv := mul_nonneg (mul_pos ha s.d.p_pos).le (t.projectTo u.J).nn
  split <;> linarith only [hb,hg',hv]

end Signing.Selection
end Slicing.Paper
end
end

@[expose] public section

/-! # §11. Late comparison after substituting (42), (58), and (61) -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} {d : LogData n k}
    {u : Signing s w r} {P : Height.Params s.data}
    {h : u.Scales P d} {o : OrderData N n k} {I : Finset (Fin k)} {Yb : Fin n → ℝ}
    {t : d.Test} {hf : t.Free u.J} {b : RowWidths N}
    {ε G F D A B R K C g : ℝ}

theorem lift_loss (u : Signing s w r)
    (ha : 0 < s.d.a) (hcp : 0 ≤ s.cp) (hD : 1 < D) (hB : 0 ≤ B)
    (hb : 4*B*T N^(-2*varsigma N D) ≤ 1/1000) (hF : 0 ≤ F)
    (o : OrderData N n k) :
    112*B*(T N^(-2-2*varsigma N D)*(s.W w o+u.X)) ≤
      112*B*(T N^(-2-varsigma N D)*s.W w o) +
        T N*(s.d.E.card+u.X+s.dFail w o D F) := by
  have ht := s.q.tp
  have hw := W_nn ha hcp w o
  have hs := (varsigma_bounds (lt_of_lt_of_le (by norm_num) s.q.ht) hD).1
  have hx : 0 ≤ u.X := Nat.cast_nonneg _
  have hd : 0 ≤ s.dFail w o D F := by
    unfold MaxInput.dFail
    split <;> positivity
  have h₁ := Real.rpow_le_rpow_of_exponent_le s.q.tg
    (show -2-2*varsigma N D ≤ -2-varsigma N D by linarith)
  have h₂ := Real.rpow_le_rpow_of_exponent_le s.q.tg
    (show -2-2*varsigma N D ≤ -2*varsigma N D by linarith)
  have h₃ : 112*B*T N^(-2-2*varsigma N D) ≤ T N := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hB,hb,s.q.tg]
  rw [mul_add (T N^(-2-2*varsigma N D)),mul_add (112*B),← mul_assoc (112*B) _ u.X]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hw)
    (by positivity)) (mul_le_mul h₃ (by linarith only [hd,(Nat.cast_nonneg s.d.E.card : (0:ℝ) ≤ _)]) hx ht.le)

/-- Only fixed coefficients and the mark and failure estimates occur here. -/
structure LateConstants (u : Signing s w r) (o : OrderData N n k)
    (b : RowWidths N) (ε G F A B R K C : ℝ) : Prop where
  counts : u.Estimates o b ε G F
  late : s.late = true
  now : s.q.now ≠ 0
  cp : 0 ≤ s.cp
  D : 1 < b.D
  Fnn : 0 ≤ F
  Ann : 0 ≤ A
  Bnn : 0 ≤ B
  direct : A+1+400 ≤ K
  cf : 4*K ≤ s.d.Cf
  ch : 8*(K+2*s.d.Cf) ≤ s.d.Ch
  miss : ε ≤ 1/8
  marks : s.d.Ch/4*G/s.q.M ≤ 1/2000
  rows : failCoeff s.d.Cf s.d.Ch (R+112*B) K G F ≤ C
  small : failCoeff s.d.Cf s.d.Ch (R+112*B) K G F*T N^(-varsigma N b.D) ≤ 1/2000
  lift : 4*B*T N^(-2*varsigma N b.D) ≤ 1/1000

theorem Chosen.lateComparison (c : Chosen h t hf)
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
    c.Comparison o I Yb b.D C g := by
  refine ⟨Z,H,B,s.W w o+u.X,p.lift,h58,hz,hh,?_⟩
  have h₁ := late_weighted_counts p.counts p.late p.now p.cp p.Fnn
    (add_nonneg p.Ann zero_le_one) p.direct p.cf p.ch p.miss p.marks p.rows p.small
  have h₂ := u.lift_loss p.counts.ha p.cp p.D p.Bnn p.lift p.Fnn o
  unfold losses room
  linarith only [h₁,h₂,hl,mul_nonneg p.counts.ha.le s.q.bn,w.terms_nn p.counts.ha.le p.cp]

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §§9–11. The signed restriction, the functional and the correction family

Choose the signs and Yb before the functional is formed. Once the
outgoing data have been normalized, choose the two lifts and covariance
optimizer for every free test. This supplies exactly the selection for
the supremum in (14). -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix LateSign OrderData Correction
open LiftEnergy (matchedPair pairedLift Energy energyCoeff falling includesTest Stacked)
open Slicing.Body (signingConstant)

variable {N n k m J : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ D B : ℝ} {I K : Finset (Fin n)}
  {r : Proposal s.q s.rows} {q₀ : Groups N k κ} {x₀ : RowData n k}
  {P : Height.Params s.data} {d : LogData n k}
  {f : Frozen k m n J} {g : ℕ → o.Component} {p : ℕ → Submodule ℝ (Lift.X (n+k))}
  {q : Setup f g p w I C μ} {input : Reserved.Data (system q) r}

namespace Reserved.Data.Choice

def result (c : input.Choice) (d : LogData n k) :=
  c.signing.withLinear63 o ∅ c.Yb d

def beforeTests (c : input.Choice) (D B : ℝ) (K : Finset (Fin n)) :=
  ∀ (d : LogData n k) (t : d.Test), ∃ y y',
    matchedPair c t y y' ∧ ‖c.Yb + pairedLift q y y'‖ ≤ s.d.r/s.d.L^10 ∧
    (∀ j ∈ s.q.oldRows, |s.rows.c j ⬝ᵥ (c.Yb + pairedLift q y y')| ≤
      44*signingConstant*Real.sqrt (2*(B+16))*Real.sqrt C/L N^8) ∧
    ∀ X : ℝ, 0 ≤ X →
      Energy w o t D X (energyCoeff C s.c₁ r.c₁) (o.restrict K) (c.Yb + pairedLift q y y')

variable (c : input.Choice)

def matched (D B : ℝ) (K : Finset (Fin n)) (t : d.Test) (Y : Fin n → ℝ) :=
  (∃ y y', matchedPair c t y y' ∧ Y = c.Yb + pairedLift q y y') ∧
  (∀ j ∈ s.q.oldRows, |s.rows.c j ⬝ᵥ Y| ≤
    44*signingConstant*Real.sqrt (2*(B+16))*Real.sqrt C/L N^8) ∧
  Energy w o t D c.signing.X (energyCoeff C s.c₁ r.c₁) (o.restrict K) Y

theorem select (hc : c.beforeTests D B K) (h : c.signing.Scales P d) :
    ∃ F : Signing.Selection (h.withLinear o ∅ c.Yb),
      ∀ (t : (c.result d).Test) (ht : t.Free c.signing.J), c.matched D B K t (F t ht).Y := by
  have hx (t : (c.result d).Test) (ht : t.Free c.signing.J) :
      ∃ F : Signing.Chosen (h.withLinear o ∅ c.Yb) t ht, c.matched D B K t F.Y := by
    obtain ⟨y,y',hy,hY,ho,he⟩ := hc _ t
    obtain ⟨F,hf⟩ := Signing.Chosen.exists_of_lift (h.withLinear o ∅ c.Yb) t ht _ hY
    refine ⟨F,?_⟩
    rw [hf]
    exact ⟨⟨y,y',hy,rfl⟩,ho,he _ (Nat.cast_nonneg _)⟩
  exact ⟨fun t ht => Classical.choose (hx t ht),fun t ht => Classical.choose_spec (hx t ht)⟩

end Reserved.Data.Choice
end Slicing.Paper
end
end
