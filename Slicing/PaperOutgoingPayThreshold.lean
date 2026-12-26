module

public import Slicing.PaperSignSelection

@[expose] public section

/-! # §9.1. The two chosen signings and the actual blocks for (59) -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Lift OrderData Reserved Slicing.Manuscript.MatrixDrop
open LiftEnergy (liftSum liftVec counterpart falling pairedLift matchedPair)
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise Classical
variable {N n m k J : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {C μ B D : ℝ} {I K : Finset (Fin n)}
  {b : Correction.Chain o m J} {g : ℕ → o.Component}
  {r : Proposal s.q s.rows}
  {q : Setup (b.freeze D) g (b.fixed D (falling w r)) w I C μ}
  {input : Reserved.Data (system q) r} (c : input.Choice)
  {y y' : o.Component → X (Width n k J)}
  {d : LogData n k} {t : d.Test}

def terminal (b : Correction.Chain o m J) (D : ℝ) :=
  R ((b.freeze D).base J)

def fixedPair :=
  projected q (input.first c.t c.R) w.z c.α + projected q (c.t.J₂ input.κ) (w.z+c.G) c.β

theorem fixedPair_sum : liftSum (b.freeze D) (fixedPair c) = c.Yb := by
  exact (LiftEnergy.pairedLift_eq q
    (fixed (system q).p (system q).u (fill (input.first c.t c.R) w.z c.α) c.α)
    (fixed (system q).p (system q).u (fill (c.t.J₂ input.κ) (w.z+c.G) c.β) c.β)).symm

theorem Scalar.paired (hc : Scalar q B) (hy : matchedPair c t y y')
    (hh : ∀ i ≤ J, (b.freeze D).ρ*(b.freeze D).h i ≤ 1/L N^12)
    (j : Fin k) (hj : j ∈ o.heavy ∪ falling w r) (i : ℕ) (hi : i ≤ J) :
    Piece b D c.ξ (fixedPair c)
      (liftVec o g (J:=J) (k:=k) y + liftVec o g (J:=J) (k:=k) y')
      j i (2*blockTolerance N B) :=
  (hc.piece c.hα hy.1 hh j hj i hi).add (hc.piece c.hβ hy.2 hh j hj i hi)


def choice_blocks (hc : Scalar q B) (hy : matchedPair c t y y')
    (hh : ∀ i ≤ J, (b.freeze D).ρ*(b.freeze D).h i ≤ 1/L N^12)
    (hf : falling w r ⊆ o.recent) (hAK : b.A = o.restrict K) (ha : o.Agrees K s) :
    (c.parts (terminal b D *ᵥ c.ξ)).Blocks (c.Yb + pairedLift q y y')
      (range (J+1)) (2*blockTolerance N B) where
  raw i := (b.freeze D).P i *ᵥ c.ξ
  fixed i := (b.freeze D).block i *ᵥ fixedPair c i
  lift i := (b.freeze D).block i *ᵥ (liftVec o g (J:=J) (k:=k) y i +
    liftVec o g (J:=J) (k:=k) y' i)
  raw_eq := by
    rw [← sum_mulVec,(b.freeze D).P_sum,sub_mulVec,one_mulVec]
    rfl
  fixed_eq := fixedPair_sum c
  lift_eq := by
    change _ = c.Yb + pairedLift q y y' - c.Yb
    rw [add_sub_cancel_left,LiftEnergy.pairedLift_eq]
    rfl
  nonneg := mul_nonneg (by norm_num) (blockTolerance_nn _ _)
  row j hj i hi := by
    have hfall : j ∈ falling w r := (mem_sdiff.mp hj).1
    have he : b.A j = s.rows.c j := by
      rw [hAK,ha j (hf hfall) (mem_sdiff.mp (mem_filter.mp hfall).1).1]
    rw [← he]
    have hp := hc.paired c hy hh j (mem_union_right _ hfall) i (Nat.le_of_lt_succ (mem_range.mp hi))
    by_cases h : j ∈ b.preceding i
    · simp only [Piece,ite_eq_left h] at hp
      exact Or.inr hp
    · simp only [Piece,ite_eq_right h] at hp
      exact Or.inl hp


theorem Scalar.matching (hc : Scalar q B)
    {S : Finset (Fin n)} {x : Fin n → ℝ} {ε : Vertex n}
    (hs : (system q).Signed S x ε) (hy : counterpart q S x ε t y)
    (hh : ∀ i ≤ J, (b.freeze D).ρ*(b.freeze D).h i ≤ 1/L N^12)
    (j : Fin k) (he : b.A j = s.rows.c j)
    (hj : j ∈ o.heavy ∪ falling w r ∨
      1/4 < |(s.d.v j ⬝ᵥ t.D) / w.g j| ∧
        ∀ i ≤ J, j ∉ b.preceding i → j ∈ o.candidates (s.nonfalls w) (o.component (g i))) :
    let f := b.freeze D
    |s.rows.c j ⬝ᵥ (liftSum f (projected q S x ε) + liftSum f (liftVec o g (J:=J) (k:=k) y) -
      (1-terminal b D) *ᵥ displacement S x ε)| ≤
      ((J+1:ℕ):ℝ)*(3*blockTolerance N B) := by
  rw [← he]
  exact scalar_matching_gap (b:=b) (g:=g) (D:=D) (falls:=falling w r)
    (x:=fill S x ε) (ε:=ε) (w:=w) (t:=t) (C:=C) (y:=y)
    hy.2 (hc.lift y hy.1) (hc.raw _ (of_signed q hs).body) hh j
    (hj.imp_right (fun h => ⟨he,h⟩))

set_option maxHeartbeats 800000 in
theorem choice_match (hc : Scalar q B) (hy : matchedPair c t y y')
    (hh : ∀ i ≤ J, (b.freeze D).ρ*(b.freeze D).h i ≤ 1/L N^12)
    (j : Fin k) (he : b.A j = s.rows.c j)
    (hj : j ∈ o.heavy ∪ falling w r ∨
      1/4 < |(s.d.v j ⬝ᵥ t.D) / w.g j| ∧
        ∀ i ≤ J, j ∉ b.preceding i → j ∈ o.candidates (s.nonfalls w) (o.component (g i))) :
    |(c.parts (terminal b D *ᵥ c.ξ)).mismatch (c.Yb + pairedLift q y y') j / s.target j| ≤
      3*((J+1:ℕ):ℝ)*(2*blockTolerance N B) := by
  have h₁ := hc.matching c.hα hy.1 hh j he hj
  have h₂ := hc.matching c.hβ hy.2 hh j he hj
  have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [← dotProduct_add,sub_add_sub_comm,← mulVec_add,add_add_add_comm,
    ← LiftEnergy.sum_lift,← LiftEnergy.sum_lift] at h
  change |s.rows.c j ⬝ᵥ (liftSum (b.freeze D) (fixedPair c) +
    liftSum (b.freeze D) (liftVec o g (J:=J) (k:=k) y + liftVec o g (J:=J) (k:=k) y') -
    (1 - terminal b D) *ᵥ c.ξ)| ≤ _ at h
  rw [fixedPair_sum,← LiftEnergy.pairedLift_eq q y y',sub_mulVec,one_mulVec] at h
  have hrow (x : Fin n → ℝ) : s.rows.c j ⬝ᵥ x = (s.d.v j ⬝ᵥ x) / s.target j := by
    simp only [RowData.c,MaxInput.rows,dotProduct,div_mul_eq_mul_div,← sum_div]
  rw [hrow,dotProduct_sub,dotProduct_sub,sub_sub_eq_add_sub,add_sub_right_comm] at h
  exact h.trans_eq (by ring)


theorem scalar_stacked {Aold : Fin k → Fin n → ℝ}
    (ha : ∀ z ∈ signingConstant • q.A, z ∈ signingConstant •
      signedBody (b.freeze D) g (stacked b.A Aold) (b.fixed D (falling w r)) B)
    (hk : ∀ z ∈ signingConstant • q.K, z ∈ signingConstant •
      liftBody (b.freeze D) g (stacked b.A Aold) B) :
    Scalar q B := ⟨fun z hz => (unstack_signed (ha z hz)).1,fun z hz => (unstack_lift (hk z hz)).1⟩

theorem choice_falls {δ θ A : ℝ} (hc : Scalar q B) (hy : matchedPair c t y y')
    (hh : ∀ i ≤ J, (b.freeze D).ρ*(b.freeze D).h i ≤ 1/L N^12)
    (hf : falling w r ⊆ o.recent) (hAK : b.A = o.restrict K) (ha : o.Agrees K s)
    (hδ : 3*((J+1:ℕ):ℝ)*(2*blockTolerance N B) ≤ δ)
    (h : c.signing.FallInput (c.parts (terminal b D *ᵥ c.ξ)) o D A θ δ) :
    c.signing.FallBounds (c.parts (terminal b D *ᵥ c.ξ)) o D (65*A) θ δ
      (c.Yb + pairedLift q y y') := by
  exact h.bounds (choice_blocks c hc hy hh hf hAK ha) (by rw [card_range]; exact hδ)


theorem count_tolerance (o : OrderData N n k)
    (hJ : ((J+1:ℕ):ℝ) ≤ 11*T N)
    (hl : 66*signingConstant*Real.sqrt (2*(B+16)) ≤ L N^2) :
    3*((J+1:ℕ):ℝ)*(2*blockTolerance N B) ≤ L N^(-9/5:ℝ) := by
  have hs := signingConstant_pos
  have hp := o.lp
  have ht := o.tp
  have htL : T N ≤ L N := (le_self_pow₀ o.tg (by decide : (3:ℕ) ≠ 0)).trans o.log_cube
  have hl' : Real.sqrt (L N) ≤ L N :=
    Real.sqrt_le_iff.mpr ⟨hp.le,le_self_pow₀ o.hl (by decide)⟩
  unfold blockTolerance formBound
  calc
    _ ≤ 3*(11*T N)*(2*(signingConstant*(Real.sqrt (2*(B+16))*Real.sqrt (L N)*(1/L N^6)))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by norm_num)) (by positivity)
    _ = (66*signingConstant*Real.sqrt (2*(B+16)))*(T N*Real.sqrt (L N)) / L N^6 := by ring
    _ ≤ L N^2*(L N*L N) / L N^6 := by gcongr
    _ = L N^(-(2:ℝ)) := by
      rw [Real.rpow_neg hp.le,Real.rpow_two]
      field_simp
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le o.hl (by norm_num)

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §9.1 to §10. One correction for (59), (60) and the large tests in (64) -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Lift OrderData Reserved Slicing.Manuscript.MatrixDrop
open LiftEnergy (falling pairedLift matchedPair)
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise Classical
variable {N n m k : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {C μ B D : ℝ} {I K : Finset (Fin n)}
  {r : Proposal s.q s.rows}
  (l : Correction.Dyadic o) (hD : 1 < D) (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)
  {q : Setup ((l.chain hD incl A₀).freeze D) l.group
    ((l.chain hD incl A₀).fixed D (falling w r)) w I C μ}
  {input : Reserved.Data (system q) r} (c : input.Choice)
  {y y' : o.Component → X (Width n k l.last)}
  {d : LogData n k} {t : d.Test}

/-- The terminal and Gaussian bounds hold regardless of the outgoing test. -/
structure TailLists {J : ℕ} {q : Reserved.System w o I C μ J}
    (input : Reserved.Data q r) (E : Mat n) (δ : ℝ) : Prop where
  last : ∀ j ∈ o.Bplus ∩ s.nonfalls w, ∃ i a, s.rows.c j ᵥ* E = (a:ℝ) • input.B i ∧
    |a| *(4*signingConstant) ≤ δ
  shift : ∀ j ∈ o.Bplus ∩ s.nonfalls w, ∃ a, s.rows.c j = (a:ℝ) • input.U j ∧ |a| ≤ 6*δ

def tolerance (N : ℕ) := L N^(-9/5:ℝ)

theorem dyadic_count (q : Setup ((l.chain hD incl A₀).freeze D) l.group
    ((l.chain hD incl A₀).fixed D (falling w r)) w I C μ)
    (hl : 66*signingConstant*Real.sqrt (2*(B+16)) ≤ L N^2) :
    3*((range (l.last+1)).card:ℝ)*(2*blockTolerance N B) ≤ tolerance N := by
  rw [card_range]
  exact count_tolerance o (l.count (q.ha.trans (div_le_self zero_le_one o.tg)) q.hm) hl

def dyadic_blocks (hc : Scalar q B) (hy : matchedPair c t y y')
    (hf : falling w r ⊆ o.recent) (hAK : (l.chain hD incl A₀).A = o.restrict K)
    (ha : o.Agrees K s) :
    (c.parts (terminal (l.chain hD incl A₀) D *ᵥ c.ξ)).Blocks (c.Yb + pairedLift q y y')
      (range (l.last+1)) (2*blockTolerance N B) :=
  choice_blocks c hc hy ((l.chain hD incl A₀).price_height D l.group hD q.hm
    (l.group_height D)) hf hAK ha


theorem choice_large (hc : Scalar q B) (hy : matchedPair c t y y')
    (hAK : (l.chain hD incl A₀).A = o.restrict K) (ha : o.Agrees K s)
    (hl : 66*signingConstant*Real.sqrt (2*(B+16)) ≤ L N^2)
    (j : Fin k) (hj : j ∈ o.Bplus ∩ s.nonfalls w)
    (ht : 1/4 < |(c.signing.test64 t j).1|) :
    |(c.parts (terminal (l.chain hD incl A₀) D *ᵥ c.ξ)).mismatch
      (c.Yb + pairedLift q y y') j / s.target j| ≤ tolerance N := by
  obtain ⟨hb,hn⟩ := mem_inter.mp hj
  have he : (l.chain hD incl A₀).A j = s.rows.c j := by
    rw [hAK,ha j (mem_filter.mp hb).1 (mem_filter.mp hn).1]
  have hh := (l.chain hD incl A₀).price_height D l.group hD q.hm (l.group_height D)
  have hδ := dyadic_count l hD incl A₀ q hl
  rw [card_range] at hδ
  refine (choice_match c hc hy hh j he ?_).trans hδ
  by_cases hh' : j ∈ o.heavy
  · exact Or.inl (mem_union_left _ hh')
  · exact Or.inr ⟨ht,candidate_of_not_preceding l hD incl A₀
      (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hb,hh'⟩,hn⟩)⟩

theorem choice_residual (hc : Scalar q B) (hy : matchedPair c t y y')
    (hAK : (l.chain hD incl A₀).A = o.restrict K) (ha : o.Agrees K s)
    (hl : 66*signingConstant*Real.sqrt (2*(B+16)) ≤ L N^2)
    (h : TailLists input (terminal (l.chain hD incl A₀) D) (tolerance N))
    (j : Fin k) (hj : j ∈ o.Bplus ∩ s.nonfalls w)
    (ht : 1/4 < |(c.signing.test64 t j).1|) :
    |c.signing.fallResidual c.ζ (c.Yb + pairedLift q y y') j| ≤ 3*tolerance N := by
  let E := terminal (l.chain hD incl A₀) D
  let Y := c.Yb + pairedLift q y y'
  have units (x : Fin n → ℝ) : s.d.v j ⬝ᵥ x / s.target j = s.rows.c j ⬝ᵥ x := by
    simp only [RowData.c,MaxInput.rows,dotProduct,div_mul_eq_mul_div,← sum_div]
  have he : |s.d.v j ⬝ᵥ (E *ᵥ c.ξ) / s.target j| ≤ tolerance N := by
    obtain ⟨i,a,hrow,hb⟩ := h.last j hj
    rw [units,dotProduct_mulVec,show s.rows.c j ᵥ* E = _ from hrow,
      smul_dotProduct,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (c.auxiliary i) (abs_nonneg a)).trans hb
  have hg : |s.d.v j ⬝ᵥ c.G / s.target j| ≤ tolerance N := by
    obtain ⟨a,hrow,hb⟩ := h.shift j hj
    rw [units,hrow,smul_dotProduct,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (c.gaussian j) (abs_nonneg a)).trans (by linarith only [hb])
  have hm := choice_large l hD incl A₀ c hc hy hAK ha hl j hj ht
  have hr : c.signing.fallResidual c.ζ Y j =
      s.d.v j ⬝ᵥ (E *ᵥ c.ξ) / s.target j + s.d.v j ⬝ᵥ c.G / s.target j -
        (c.parts (E *ᵥ c.ξ)).mismatch Y j / s.target j := by
    have hd : c.signing.delta j = s.d.v j ⬝ᵥ c.ξ + s.d.v j ⬝ᵥ c.ζ + s.d.v j ⬝ᵥ c.G := c.delta j
    rw [Signing.fallResidual,hd,Signing.FallParts.mismatch]
    simp only [Reserved.Data.Choice.parts]
    ring
  change |c.signing.fallResidual c.ζ Y j| ≤ _
  rw [hr]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add he hg)) hm).trans_eq (by ring))


theorem reserve_square {a x z u δ c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    (hu : 0 < u) (ha : c/8 ≤ |a/u|) (hx : |(x-z)/u| ≤ δ) :
    x^2/(θ*a^2) ≤ 128*((z/u)^2+δ^2)/(θ*c^2) := by
  have he : c^2/64 ≤ (a/u)^2 := by
    have h := pow_le_pow_left₀ (by positivity) ha 2
    rw [sq_abs,div_pow] at h
    exact h.trans' (by norm_num)
  have hp : 0 < (a/u)^2 := lt_of_lt_of_le (by positivity) he
  have hf := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,sub_div] at hf
  have h : (x/u)^2 ≤ 2*((z/u)^2+δ^2) := by
    linarith only [hf,sq_nonneg (x/u-2*(z/u))]
  calc
    _ = (x/u)^2 / (θ*(a/u)^2) := by
      rw [div_pow,div_pow,← mul_div_assoc,div_div_div_cancel_right₀ (sq_pos_of_pos hu).ne']
    _ ≤ (2*((z/u)^2+δ^2)) / (θ*(c^2/64)) :=
      div_le_div₀ (by positivity) h (by positivity) (mul_le_mul_of_nonneg_left he hθ.le)
    _ = _ := by ring

def numerator (N : ℕ) (θ c z : ℝ) := 128*(z^2+(3*tolerance N)^2)/(θ*c^2)

theorem numerator_nn {θ c : ℝ} (hθ : 0 ≤ θ) (z : ℝ) : 0 ≤ numerator N θ c z := by
  unfold numerator
  positivity


theorem choice_num (hc : Scalar q B) (hy : matchedPair c t y y')
    (hAK : (l.chain hD incl A₀).A = o.restrict K) (ha : o.Agrees K s)
    (hl : 66*signingConstant*Real.sqrt (2*(B+16)) ≤ L N^2)
    (h : TailLists input (terminal (l.chain hD incl A₀) D) (tolerance N))
    (j : Fin k) (hj : j ∈ o.Bplus ∩ s.nonfalls w)
    (ht : 1/4 < |(c.signing.test64 t j).1|)
    {θ : ℝ} (hθ : 0 < θ)
    (hpos : 0 < Manuscript.massFree (s.d.v j) c.signing.J)
    (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1) :
    let Y := c.Yb + pairedLift q y y'
    Real.log (c.signing.Zout t j / c.signing.Zin t Y (c.signing.prescribedU t Y θ) j) ≤
      numerator N θ s.c₁ (s.d.v j ⬝ᵥ c.ζ / s.target j) := by
  intro Y
  have hu : 0 < s.target j := (q.hr.ordinary_target (mem_filter.mp (mem_inter.mp hj).2).1).1
  have hgap : s.c₁/2 ≤ |w.g j / s.target j| :=
    MaxInput.nonfall_gap w q.hr (mem_inter.mp hj).2
  have hp : 0 < s.c₁ := q.hr.constants.1
  have ha' : s.d.v j ⬝ᵥ t.D ≠ 0 := by
    intro hz
    norm_num [Signing.test64,hz] at ht
  have hg : w.g j ≠ 0 := by
    intro hz
    rw [hz,zero_div,abs_zero] at hgap
    linarith
  have hh : s.c₁/8 ≤ |(s.d.v j ⬝ᵥ t.D)/s.target j| := by
    have h₁ := mul_le_mul ht.le hgap (by positivity) (abs_nonneg _)
    change 1/4 * (s.c₁/2) ≤ |(s.d.v j ⬝ᵥ t.D)/w.g j| * |w.g j / s.target j| at h₁
    rw [← abs_mul,div_mul_div_cancel₀ hg] at h₁
    exact (by ring : s.c₁/8 = 1/4*(s.c₁/2)).trans_le h₁
  refine (c.signing.eq62_D t Y hpos hunit hθ ha').trans
    (reserve_square hp hθ hu hh ?_)
  rw [sub_right_comm]
  exact choice_residual l hD incl A₀ c hc hy hAK ha hl h j hj ht


theorem choice_eq64 (hc : Scalar q B) (hy : matchedPair c t y y')
    (hAK : (l.chain hD incl A₀).A = o.restrict K) (ha : o.Agrees K s)
    (hl : 66*signingConstant*Real.sqrt (2*(B+16)) ≤ L N^2)
    (h : TailLists input (terminal (l.chain hD incl A₀) D) (tolerance N))
    (j : Fin k) (hj : j ∈ o.Bplus ∩ s.nonfalls w) (ho : j ∈ c.signing.ordinary)
    {θ : ℝ} (hθ : 0 < θ) (he : s.d.ε = 1/(N:ℝ)^10)
    (hpos : 0 < Manuscript.massFree (s.d.v j) c.signing.J)
    (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (hY : |c.signing.fallRatio (c.Yb + pairedLift q y y') j| ≤ 1/4) :
    let u := c.signing
    let Y := c.Yb + pairedLift q y y'
    u.psiOut t j - u.psiHat t Y (u.prescribedU t Y θ) j ≤
      (u.delta j/w.g j-u.fallRatio Y j)*Outgoing.F64 (u.test64 t j) +
      u.square64 t Y j + if 1/4 < |(u.test64 t j).1| then
        numerator N θ s.c₁ (s.d.v j ⬝ᵥ c.ζ / s.target j) else 0 := by
  exact c.signing.eq64_of_num t _ ho hpos hunit he hθ hY (numerator_nn hθ.le _)
    (fun ht => choice_num l hD incl A₀ c hc hy hAK ha hl h j hj ht hθ hpos hunit)


theorem choice_eq59 {A δ θ H : ℝ} (hc : Scalar q B) (hy : matchedPair c t y y')
    (hf : falling w r ⊆ o.recent) (hAK : (l.chain hD incl A₀).A = o.restrict K)
    (ha : o.Agrees K s)
    (hl : 66*signingConstant*Real.sqrt (2*(B+16)) ≤ L N^2)
    (hδ : tolerance N ≤ δ)
    (h : c.signing.FallInput (c.parts (terminal (l.chain hD incl A₀) D *ᵥ c.ξ)) o D A θ δ)
    (hH : 0 ≤ H) :
    let u := c.signing
    let Y := c.Yb + pairedLift q y y'
    (∀ j ∈ u.passingFalls, |u.fallRatio Y j| ≤ 1/16) ∧
    (∑ j ∈ u.passingFalls, (-2*(u.delta j/w.g j - u.fallRatio Y j) +
      H*((u.delta j/w.g j)^2+(u.fallRatio Y j)^2))) ≤
      (13+11*H)*(65*A)*(T N^(1-varsigma N D)*u.X + T N^(-2-varsigma N D)*s.W w o) ∧
    (∑ j ∈ u.passingFalls, (u.fallResidual c.ζ Y j)^2/θ) ≤
      9*(65*A)^2*T N^(-2*varsigma N D)*s.d.a*w.V :=
  h.signed_falls hH (dyadic_blocks l hD incl A₀ c hc hy hf hAK ha)
    ((dyadic_count l hD incl A₀ q hl).trans hδ)

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §10, p.27. The reserved error enters by the triangle inequality

Applying (62) only to the remaining difference keeps the reserved
quadratic term out of the denominator θ. -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Slicing.Frame
open scoped Classical

theorem triangle_numerator {a e z s f σ Z : ℝ}
    (hs : 0 ≤ s) (hf : 0 ≤ f) (hσ : 0 < σ)
    (hZ : a^2+s+f+σ ≤ Z) (hz : 0 < (a+e+z)^2+s+f) :
    Real.log (((a+e+z)^2+s+f)/Z) ≤
      2*Real.log (1+|z| / Real.sqrt Z) + e^2/σ := by
  have hp : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have hq : 0 ≤ e^2/σ := by positivity
  have h₁ : (a+e)^2+s+f ≤ Z*(1+e^2/σ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hZ (by positivity))
    field_simp
    linarith only [sq_nonneg (a*e-σ),mul_nonneg hs (sq_nonneg e),mul_nonneg hf (sq_nonneg e)]
  have h₂ : |a+e| ≤ Real.sqrt Z*(1+e^2/σ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt hp.le]
    exact (le_trans (by linarith only [hs,hf] : (a+e)^2 ≤ (a+e)^2+s+f) h₁).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith only [hq]) (by decide)) hp.le)
  have h₃ := (le_abs_self ((a+e)*z)).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)))
  have hz' : ((a+e+z)^2+s+f)/Z ≤ (1+|z|/Real.sqrt Z)^2*(1+e^2/σ) := by
    rw [div_le_iff₀ hp, mul_right_comm,← Real.sq_sqrt hp.le,Real.sqrt_sq (Real.sqrt_nonneg _),
      ← mul_pow,add_mul,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne',one_mul]
    rw [add_sq (Real.sqrt Z),Real.sq_sqrt hp.le,sq_abs]
    linarith only [h₁,h₃,mul_nonneg (sq_nonneg z) hq]
  refine (Real.log_le_log (div_pos hz hp) hz').trans ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  exact add_le_add le_rfl ((Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring))

variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {d : LogData n k} {θ σ : ℝ}
  (u : Signing s w r) (t : d.Test) (Y ζ : Fin n → ℝ)


def reserveLog (θ : ℝ) (j : Fin k) :=
  2*Real.log (1 + |s.d.v j ⬝ᵥ ζ| / Real.sqrt (u.Zin t Y (u.prescribedU t Y θ) j))

theorem reserveLog_nn (θ : ℝ) (j : Fin k) : 0 ≤ reserveLog u t Y ζ θ j :=
  mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

theorem eq62_split {j : Fin k}
    (hpos : 0 < Manuscript.massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (hσ : 0 < σ)
    (hr : quad t.S (s.d.v j) + σ ≤ quad (u.prescribedU t Y θ) (s.d.v j)) :
    Real.log (u.Zout t j / u.Zin t Y (u.prescribedU t Y θ) j) ≤ reserveLog u t Y ζ θ j +
      (u.delta j - s.d.v j ⬝ᵥ ζ - s.d.v j ⬝ᵥ Y)^2/σ := by
  have hf := pow_le_pow_left₀ (u.rowFloor_pos hpos).le (u.rowFloor_le hunit) 2
  let a := w.g j + s.d.v j ⬝ᵥ (t.D + Y)
  let e := u.delta j - s.d.v j ⬝ᵥ ζ - s.d.v j ⬝ᵥ Y
  have he : u.after j + s.d.v j ⬝ᵥ t.D = a + e + s.d.v j ⬝ᵥ ζ := by
    rw [Signing.after]
    unfold a e
    rw [dotProduct_add]
    ring
  have hz := u.Zout_pos t hpos
  rw [Signing.Zout,he] at hz ⊢
  refine triangle_numerator (quad_nn t.ok.2.1 _) (sq_nonneg _) hσ ?_ hz
  change a^2 + _ + _ + σ ≤ a^2 + _ + _
  linarith only [hf,hr]


def splitNum (θ b : ℝ) (j : Fin k) :=
  reserveLog u t Y ζ θ j + (u.fallResidual ζ Y j)^2/(θ*b^2)

theorem splitNum_nn (hθ : 0 ≤ θ) (b : ℝ) (j : Fin k) :
    0 ≤ splitNum u t Y ζ θ b j :=
  add_nonneg (reserveLog_nn _ _ _ _ _ _) (by positivity)

theorem split_comparison {j : Fin k} {a b : ℝ}
    (hpos : 0 < Manuscript.massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (hθ : 0 < θ) (hb : 0 < b) (ht : 0 < s.target j) (ha : b*s.target j ≤ |a|)
    (hr : quad t.S (s.d.v j) + θ*a^2 ≤ quad (u.prescribedU t Y θ) (s.d.v j)) :
    Real.log (u.Zout t j / u.Zin t Y (u.prescribedU t Y θ) j) ≤ splitNum u t Y ζ θ b j := by
  have he := pow_le_pow_left₀ (mul_pos hb ht).le ha 2
  rw [sq_abs] at he
  have hh := add_le_add_right (mul_le_mul_of_nonneg_left he hθ.le) (quad t.S (s.d.v j))
  refine (eq62_split u t Y ζ hpos hunit (by positivity) (hh.trans hr)).trans_eq ?_
  rw [splitNum,Signing.fallResidual,div_pow,mul_pow]
  ring

theorem split_fall {j : Fin k}
    (hpos : 0 < Manuscript.massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (hθ : 0 < θ) (hj : j ∈ u.falls) :
    Real.log (u.Zout t j / u.Zin t Y (u.prescribedU t Y θ) j) ≤
      splitNum u t Y ζ θ (r.c₁/2) j :=
  split_comparison u t Y ζ hpos hunit hθ (half_pos r.rows.constants.1)
    (u.fall_target hj) ((div_mul_eq_mul_div _ _ _).trans_le (u.fall_gap63 hj))
    (u.reserve_star t Y hθ.le j)

theorem split_large {j : Fin k} {C μ : ℝ}
    (hpos : 0 < Manuscript.massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (hθ : 0 < θ) (hj : j ∈ s.nonfalls w) (hr : s.q.Rows s.rows s.c₁ C μ)
    (ht : 1/4 < |(u.test64 t j).1|) :
    Real.log (u.Zout t j / u.Zin t Y (u.prescribedU t Y θ) j) ≤
      splitNum u t Y ζ θ (s.c₁/8) j := by
  have hu : 0 < s.target j := (hr.ordinary_target (mem_filter.mp hj).1).1
  have hgap : s.c₁/2 ≤ |w.g j / s.target j| := MaxInput.nonfall_gap w hr hj
  have hp : 0 < s.c₁ := hr.constants.1
  have hg : w.g j ≠ 0 := by
    intro hz
    rw [hz,zero_div,abs_zero] at hgap
    linarith
  refine split_comparison u t Y ζ hpos hunit hθ (by positivity) hu ?_ (u.reserve_D t Y hθ.le j)
  have h₁ := mul_le_mul ht.le hgap (by positivity) (abs_nonneg _)
  change 1/4 * (s.c₁/2) ≤ |(s.d.v j ⬝ᵥ t.D)/w.g j| * |w.g j / s.target j| at h₁
  rw [← abs_mul,div_mul_div_cancel₀ hg,abs_div,abs_of_pos hu,le_div_iff₀ hu] at h₁
  exact (by ring : s.c₁/8 = 1/4*(s.c₁/2)) ▸ h₁

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §§9–10. Matching and the refined comparison for the selected correction -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Lift OrderData Reserved Slicing.Manuscript.MatrixDrop
open LiftEnergy (falling pairedLift matchedPair Stacked)
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise Classical
variable {N n m k : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {C μ B D δ θ A : ℝ} {I K : Finset (Fin n)}
  {r : Proposal s.q s.rows} {d : LogData n k} {t : d.Test} {Y : Fin n → ℝ}

section
variable (u : Signing s w r) (t : d.Test) (Y ζ : Fin n → ℝ)

def rowNum (θ : ℝ) (j : Fin k) :=
  if j ∈ u.passingFalls then splitNum u t Y ζ θ (r.c₁/2) j
  else splitNum u t Y ζ θ (s.c₁/8) j

theorem rowNum_nn (hθ : 0 ≤ θ) (j : Fin k) : 0 ≤ rowNum u t Y ζ θ j := by
  unfold rowNum
  split <;> exact splitNum_nn _ _ _ _ hθ _ _

theorem rowNum_valid (hθ : 0 < θ) {j : Fin k}
    (hj : j ∈ u.ordinary) (ho : j ∈ s.q.ordinary) (hr : s.q.Rows s.rows s.c₁ C μ)
    (hpos : 0 < Manuscript.massFree (s.d.v j) u.J) (hunit : (∑ i, s.d.v j i ^ 2) ≤ 1)
    (h : j ∈ u.passingFalls ∨ 1/4 < |(u.test64 t j).1|) :
    Real.log (u.Zout t j / u.Zin t Y (u.prescribedU t Y θ) j) ≤ rowNum u t Y ζ θ j := by
  rw [rowNum]
  split
  next hf => exact split_fall u t Y ζ hpos hunit hθ (u.passing_sub hf)
  next hf =>
    refine split_large u t Y ζ hpos hunit hθ ?_ hr (h.resolve_left hf)
    exact mem_filter.mpr ⟨ho,fun hh => hf (mem_inter.mpr ⟨mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨ho,(u.mem_ordinary.mp hj).1⟩,hh⟩,hj⟩)⟩

end


variable (l : Correction.Dyadic o) (hD : 1 < D) (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)
  {q : Setup ((l.chain hD incl A₀).freeze D) l.group
    ((l.chain hD incl A₀).fixed D (falling w r)) w I C μ}
  {input : Reserved.Data (system q) r} (c : input.Choice)

theorem budget_of_coord (o : OrderData N n k)
    (hl : 180*signingConstant*Real.sqrt (2*(B+16)) ≤ L N) :
    66*signingConstant*Real.sqrt (2*(B+16)) ≤ L N^2 := by
  refine le_trans ?_ (hl.trans (le_self_pow₀ o.hl (by decide)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) signingConstant_pos.le) (Real.sqrt_nonneg _)

theorem selected_blocks (hc : Stacked q B)
    (hy : c.matched D B K t Y)
    (hf : falling w r ⊆ o.recent) (hAK : (l.chain hD incl A₀).A = o.restrict K)
    (ha : o.Agrees K s) :
    Nonempty ((c.parts (terminal (l.chain hD incl A₀) D *ᵥ c.ξ)).Blocks Y
      (range (l.last+1)) (2*blockTolerance N B)) := by
  obtain ⟨y,y',h,rfl⟩ := hy.1
  exact ⟨dyadic_blocks l hD incl A₀ c hc.scalar h hf hAK ha⟩

theorem selected (hc : Stacked q B) (hy : c.matched D B K t Y)
    (hf : falling w r ⊆ o.recent)
    (hAK : (l.chain hD incl A₀).A = o.restrict K) (ha : o.Agrees K s)
    (hl : 180*signingConstant*Real.sqrt (2*(B+16)) ≤ L N)
    (hδ : tolerance N ≤ δ)
    (h : TailLists input (terminal (l.chain hD incl A₀) D) (tolerance N))
    (hi : c.signing.FallInput (c.parts (terminal (l.chain hD incl A₀) D *ᵥ c.ξ)) o D A θ δ) :
    c.signing.FallBounds (c.parts (terminal (l.chain hD incl A₀) D *ᵥ c.ξ))
      o D (65*A) θ δ Y ∧
    (∀ j ∈ o.Bplus ∩ s.nonfalls w, 1/4 < |(c.signing.test64 t j).1| →
      |c.signing.fallResidual c.ζ Y j| ≤ 3*tolerance N) := by
  obtain ⟨y,y',hyy,rfl⟩ := hy.1
  have hh := budget_of_coord o hl
  exact ⟨hi.bounds (dyadic_blocks l hD incl A₀ c hc.scalar hyy hf hAK ha)
      ((dyadic_count l hD incl A₀ q hh).trans hδ),
    choice_residual l hD incl A₀ c hc.scalar hyy hAK ha hh h⟩

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # Section 10, page 27. Adding the reserved error before using (62)

The tangent at 1/2 bounds log(z+d) uniformly for z ≤ 1/2.
Consequently the residual error is at most 4d in both ranges of z.
No extra sum of squared normalized errors is needed here. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Slicing.Frame Real
open Manuscript (log_numerator_reserve)
variable {z d a e f S σ Z L : ℝ}

theorem tangent_shift (hz : 0 < z) (hd : 0 ≤ d) :
    2*Real.log (1+d/z) ≤ f₀ (z^2) - min (f₀ (z^2)) (1/10) + 4*d := by
  rcases le_total (1/2) z with h|h
  · have h₁ := Real.log_le_sub_one_of_pos (show 0 < 1+d/z by positivity)
    have h₂ : d/z ≤ 2*d := (div_le_iff₀ hz).mpr
      (by linarith only [mul_le_mul_of_nonneg_left h hd])
    linarith only [h₁,h₂,min_le_left (f₀ (z^2)) (1/10)]
  have hp : 0 < z+d := by positivity
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < 2*(z+d) by positivity)
  rw [Real.log_mul (by norm_num) hp.ne'] at h₁
  have h₂ := min_le_right (f₀ (z^2)) (1/10)
  rw [show 1+d/z = (z+d)/z by rw [add_div,div_self hz.ne'],Real.log_div hp.ne' hz.ne']
  unfold f₀ at h₂ ⊢
  rw [Real.log_pow,Nat.cast_ofNat] at h₂ ⊢
  linarith only [h₁,h₂,h,sq_nonneg z,Real.log_two_gt_d9]

theorem tangent_shift_scaled (hZ : 0 < Z) (hL : 0 < L) (d : ℝ) :
    2*Real.log (1+|d| / Real.sqrt Z) ≤
      f₀ (Z/L) - min (f₀ (Z/L)) (1/10) + 4*(|d| / Real.sqrt L) := by
  have h := tangent_shift (Real.sqrt_pos.mpr (div_pos hZ hL))
    (div_nonneg (abs_nonneg d) (Real.sqrt_nonneg L))
  rw [Real.sq_sqrt (by positivity),Real.sqrt_div hZ.le,div_div_div_cancel_right₀
    (Real.sqrt_pos.mpr hL).ne'] at h
  exact h

theorem reserved_triangle (hσ : 0 < σ) (hs : 0 ≤ S)
    (hZ : a^2+S+σ+e^2 ≤ Z) (d : ℝ) :
    Real.log ((a+d)^2+S+σ+e^2) - Real.log Z ≤ 2*Real.log (1+|d| / Real.sqrt Z) := by
  have hp : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have h := Real.sqrt_pos.mpr hp
  have hs' := Real.sq_sqrt hp.le
  have ha : |a| ≤ Real.sqrt Z := Real.le_sqrt_of_sq_le (by
    rw [sq_abs]
    linarith only [hZ,hs,hσ,sq_nonneg e])
  have hm : a*d ≤ Real.sqrt Z*|d| :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _)))
  have heq : (1+|d| / Real.sqrt Z)^2*Z = (Real.sqrt Z+|d|)^2 := by
    rw [show 1+|d| / Real.sqrt Z = (Real.sqrt Z+|d|)/Real.sqrt Z by
      rw [add_div,div_self h.ne'],div_pow,hs',div_mul_cancel₀ _ hp.ne']
  rw [←Real.log_div (by positivity) hp.ne',←Nat.cast_ofNat (R:=ℝ) (n:=2),
    ←Real.log_pow]
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ hp,heq]
  linarith only [hZ,hs',hm,sq_abs d]

theorem reserved_numerator {u : ℝ} (hσ : 0 < σ) (hs : 0 ≤ S)
    (hf : f^2 ≤ e^2) (hZ : a^2+S+σ+e^2 ≤ Z)
    (hz : 0 < (a+d+u)^2+S+f^2) (hL : 0 < L) :
    max (Real.log (((a+d+u)^2+S+f^2)/Z)) 0 ≤
      f₀ (Z/L) - min (f₀ (Z/L)) (1/10) + 4*(|d| / Real.sqrt L) + u^2/σ := by
  have hp : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  apply max_le
  · rw [Real.log_div hz.ne' hp.ne']
    linarith only [log_numerator_reserve hσ hs hf hz,
      (reserved_triangle hσ hs hZ d).trans (tangent_shift_scaled hp hL d)]
  exact add_nonneg (add_nonneg (sub_nonneg.mpr (min_le_left _ _)) (by positivity)) (by positivity)

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! # Section 10. The quantitative bound after removing the lift

The free integer b controls the fraction of Φ and Π on the right.
A single parameter from the uniform averaging argument handles all
omissions and the variations of both score penalties. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Outgoing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (Y : Fin n → ℝ) (K : Finset (Fin k)) (b : ℕ)

def penaltyBound :=
  480*s.q.B*s.d.T/s.d.L^10 + 3/2*s.d.a*s.d.p*(∑ i, (Y i)^2) +
  (s.Phi w.z + s.Pi w.z)/b +
  (phiLiftCoeff b*s.τ + 16*(b+1:ℝ)*s.cp/s.d.T)*(∑ j ∈ K, (u.fallRatio Y j)^2) +
  (s.τ + 64*s.cp + 32)*(univ \ K).card

def liftBound :=
  2*u.penaltyBound Y K b + 36*∑ j ∈ K, (u.fallRatio Y j)^2

theorem T_le_L10 (s : MaxInput N n k ι) : 160*s.d.T ≤ s.d.L^10 := by
  have hT := s.q.ht
  have hT₁ := s.q.tg
  have hL := s.q.hl
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 2
  have h₃ := mul_le_mul_of_nonneg_right h₂ s.q.tp.le
  rw [s.hT,s.hL]
  exact le_trans (by linarith only [h₃,s.q.tp]) (s.q.hcube.trans
    (le_self_pow₀ hL (by norm_num : 10 ≠ (0:ℕ))))

theorem small_eighth {x : ℝ} (h : x ≤ s.d.r/s.d.L^10) : x ≤ s.d.r/8 := by
  have hh := T_le_L10 s
  have ht : 100 ≤ s.d.T := by rw [s.hT]; exact s.q.ht
  exact h.trans (div_le_div_of_nonneg_left s.d.r_nn (by norm_num) (by linarith only [hh,ht]))

theorem lift_bound_at (hb : 1 ≤ b) (hk : K ⊆ u.ordinary)
    (hy : ∀ j ∈ K, |u.fallRatio Y j| ≤ 1/4)
    (ha : 0 ≤ s.d.a) (hc : 0 ≤ s.cp) (hr : 0 < s.d.r)
    (hbox : ‖w.Dstar‖ ≤ 7*s.d.r/8) (hY : ‖Y‖ ≤ s.d.r/s.d.L^10) {v : ℝ}
    (hv : 1/2 ≤ v) (hv' : v ≤ 1)
    (h : (∑ j ∈ univ \ K, max (-w.trajectory Y v j) 0) ≤ 32*(univ \ K).card) :
    u.liftErr Y K v ≤ u.liftBound Y K b := by
  have hv₀ : 0 < v := by linarith only [hv]
  have hT : 1 ≤ s.d.T := by rw [s.hT]; exact s.q.tg
  have h₁ : s.data.P (w.Dstar-v • Y) - s.data.P w.Dstar ≤
      480*s.q.B*s.d.T/s.d.L^10 :=
    w.radial_change Y s.q.bn hr hT (T_le_L10 s) hbox hY hv₀.le hv'
  have h₂ := u.phi_change Y K b hb hk hv₀.le hv'
  have h₃ := u.pi_change Y K b hb hk hy ha hc hv₀.le hv'
  have h₄ : -(∑ j ∈ univ \ K, w.trajectory Y v j) ≤ 32*(univ \ K).card := by
    rw [←sum_neg_distrib]
    exact (sum_le_sum fun _ _ => le_max_left _ _).trans h
  have h₅ := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*s.cp by positivity)
  have hp := s.d.p_pos
  have h₆ := mul_le_mul_of_nonneg_right (by nlinarith : v^2 ≤ 1)
    (show 0 ≤ 3/2*s.d.a*s.d.p*(∑ i, (Y i)^2) by positivity)
  have hh : u.liftRest Y K v ≤ u.penaltyBound Y K b := by
    change (s.data.P (w.Dstar-v • Y) + s.Phi (s.x+(w.Dstar-v • Y)) +
      s.Pi (s.x+(w.Dstar-v • Y))) -
      (s.data.P w.Dstar + s.Phi w.z + s.Pi w.z) +
      3/2*s.d.a*s.d.p*v^2*(∑ i, (Y i)^2) -
      (∑ j ∈ univ \ K, w.trajectory Y v j) ≤ _
    rw [penaltyBound,add_div]
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆]
  have hn : 0 ≤ u.penaltyBound Y K b := by
    have hc' := phiLiftCoeff_nn b
    have hB := s.q.bn
    have ht := s.ht
    have hT' := s.T_pos
    have hφ := s.Phi_nn w.z
    have hπ := s.Pi_nn ha hc w.z
    unfold penaltyBound
    positivity
  rw [liftErr,liftBound]
  refine add_le_add ((div_le_iff₀ hv₀).mpr ?_) le_rfl
  linarith only [hh,mul_le_mul_of_nonneg_left hv hn]

theorem lift_bound (hb : 1 ≤ b) (hk : K ⊆ u.ordinary)
    (hy : ∀ j ∈ K, |u.fallRatio Y j| ≤ 1/4)
    (ha : 0 ≤ s.d.a) (hc : 0 ≤ s.cp) (hr : 0 < s.d.r)
    (hbox : ‖w.Dstar‖ ≤ 7*s.d.r/8) (hY : ‖Y‖ ≤ s.d.r/s.d.L^10) :
    ∃ v : ℝ, 1/2 ≤ v ∧ v ≤ 1 ∧ u.liftErr Y K v ≤ u.liftBound Y K b := by
  obtain ⟨v,hv,hv',h⟩ := w.trajectory_choice Y (univ \ K)
  exact ⟨v,hv,hv',u.lift_bound_at Y K b hb hk hy ha hc hr hbox hY hv hv' h⟩

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §11. Applying the signed comparison to the optimizer chosen in (14) -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix

variable {N n k m J : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ D B : ℝ} {I K : Finset (Fin n)}
  {r : Proposal s.q s.rows} {q₀ : Groups N k κ} {x₀ : RowData n k}
  {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r}

namespace Signing.Chosen
variable {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht)

def numerator (j : Fin k) :=
  max (Real.log (u.Zout t j / u.Zin t x.Y x.input.U j)) 0

def total (o : OrderData N n k) (Yb : Fin n → ℝ) (R : Finset (Fin k))
    (scale : Fin k → ℝ) (v : ℝ) :=
  u.lateTotal o ∅ Yb t x.Y R scale x.numerator P.θ v

theorem signed_row {R : Finset (Fin k)} {Yb : Fin n → ℝ} {scale : Fin k → ℝ}
    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1)
    (h22 : w.Eq22) (hk : R ⊆ u.ordinary)
    (hy : ∀ j ∈ R, |u.fallRatio x.Y j| ≤ 1/4)
    (hb : ∀ j ∈ u.linearRows o ∅, |u.fixedShift o Yb j/w.g j| ≤ 1/4)
    (hscale : ∀ j ∈ u.ordinary \ R, 1 ≤ scale j) :
    ∃ v : ℝ, 1/2 ≤ v ∧ v ≤ 1 ∧
      (∑ j ∈ univ \ R, max (-w.trajectory x.Y v j) 0) ≤ 32*(univ \ R).card ∧
      u.RowEstimate o ∅ Yb t x.input (x.total o Yb R scale v) := by
  obtain ⟨v,hv,hv',hs⟩ := w.trajectory_choice x.Y (univ \ R)
  refine ⟨v,hv,hv',hs,?_⟩
  have hY : ‖x.Y‖ ≤ s.d.r/8 := by
    refine x.small.trans (div_le_div_of_nonneg_left s.d.r_nn (by norm_num) ?_)
    exact le_trans (by norm_num : (8:ℝ) ≤ 100)
      ((Scales.large_L (s := s)).trans (le_self_pow₀ s.d.L_ge (by norm_num)))
  have hθ : P.θ ≤ 1 := by
    have ha : s.d.a ≤ 1/100 := P.ha'
    linarith only [ha,h.theta]
  have hx : u.prescribedU t x.Y P.θ = x.input.U :=
    u.prescribedU_eq t x.input rfl rfl
  have hm (j : Fin k) (hj : j ∈ R)
      (_ : j ∈ u.passingFalls ∨ 1/4 < |(u.test64 t j).1|) :
      Real.log (u.Zout t j / u.Zin t x.Y (u.prescribedU t x.Y P.θ) j) ≤ x.numerator j := by
    rw [hx]
    exact le_max_left _ _
  have hrow := u.compare_late o ∅ Yb t x.Y R scale x.numerator hk
    (fun j _ => h.toNormalized.pos j) hunit he P.theta_pos hθ hy hb hscale
    (fun _ _ => le_max_right _ _) hm hv hv'
    (w.trajectory_feasible x.Y h22.2.2 hY (by linarith only [hv]) hv')
  rw [hx] at hrow
  exact hrow

end Signing.Chosen
end Slicing.Paper
end
end

@[expose] public section

/-! # §11. The late zero-gap implication with the simultaneous signing of §9

All tests use one signing c, and the functional in c.result is (63).
Only the correction and the optimizing covariance depend on the test.
The local analytic hypotheses below contain no outgoing allowance. -/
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

  {u : Signing s w r} {b : RowWidths N} {ε G F A R K₀ C₀ : ℝ}

namespace Signing.Chosen
variable {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht)

/-- Residual exit and logarithm estimates, before substitution of (61). -/
def lateErrors (o : OrderData N n k) (Yb : Fin n → ℝ) (D F A R C₀ : ℝ) :=
  ∃ (Z : ℝ) (S : Finset (Fin k)) (scale : Fin k → ℝ),
    x.input.ExitEstimate Z ∧ S ⊆ u.ordinary ∧
    (∀ j ∈ S, |u.fallRatio x.Y j| ≤ 1/4) ∧
    (∀ j ∈ u.ordinary \ S, 1 ≤ scale j) ∧
    ∀ v : ℝ, 1/2 ≤ v → v ≤ 1 →
      (∑ j ∈ univ \ S, max (-w.trajectory x.Y v j) 0) ≤ 32*(univ \ S).card →
      Z + x.total o Yb S scale v + d.Φ ≤
        s.gamma/2 + A*T N*(s.d.E.card+u.X+s.dFail w o D F) +
        R*(T N^(-2-varsigma N D)*s.W w o) +
        ((C₀-1)*s.d.a+s.iota)*s.q.B + x.activeError C₀ + w.stepTerms/400 +
        99/100*(s.Phi w.z+s.Pi w.z) + w.Pstar/5 + s.d.a*s.d.p*t.N/20

end Signing.Chosen

namespace Reserved.Data.Choice
variable (c : input.Choice)

set_option maxHeartbeats 800000 in
theorem late_eq16 (hc : c.beforeTests b.D B K) (h : c.signing.Scales P d)
    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1)
    (h22 : w.Eq22)
    (hb : ∀ j ∈ c.signing.linearRows o ∅, |c.signing.fixedShift o c.Yb j/w.g j| ≤ 1/4)
    (hp : c.signing.LateConstants o b ε G F A (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    (hlog : ∀ (t : (c.result d).Test) (ht : t.Free c.signing.J)
      (x : Signing.Chosen (h.withLinear o ∅ c.Yb) t ht),
      c.matched b.D B K t x.Y → x.lateErrors o c.Yb b.D F A R C₀) :
    ∃ f : Signing.Selection (h.withLinear o ∅ c.Yb),
      (∀ (t : (c.result d).Test) (ht : t.Free c.signing.J),
        c.matched b.D B K t (f t ht).Y) ∧
      (Signing.Selection.corrections f).Eq16 o b.D C₀ (1/200) := by
  obtain ⟨f,hm⟩ := c.select hc h
  refine ⟨f,hm,Signing.Selection.eq16 f (I := ∅) (Yb := c.Yb) rfl hp.cp ?_⟩
  intro t ht _
  obtain ⟨Z,S,scale,hZ,hS,hy,hscale,herr⟩ := hlog t ht (f t ht) (hm t ht)
  obtain ⟨v,hv,hv',hs,hrow⟩ := (f t ht).signed_row he hunit h22 hS hy hb hscale
  exact ⟨0,le_rfl,(f t ht).lateComparison hp (hm t ht).2.2.1 hZ hrow
    (by rw [add_zero]; exact herr v hv hv' hs)⟩

end Reserved.Data.Choice
end Slicing.Paper
end
end

@[expose] public section

/-! # Sections 10–11. The late estimate for the chosen correction

The scalar v, its exceptional set and the change in the three penalties
have all been eliminated. The two remaining sums use the chosen
covariance and the original fixed coefficient of (63). -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {Yb : Fin n → ℝ}
  {S : Finset (Fin k)} {scale : Fin k → ℝ} {b : ℕ}

def totalBound (o : OrderData N n k) (Yb : Fin n → ℝ) (S : Finset (Fin k))
    (scale : Fin k → ℝ) (b : ℕ) :=
  u.liftBound x.Y S b + u.eNext*Real.log (4/P.θ) +
    (∑ j ∈ S, u.keptErr o ∅ Yb t x.Y (x.numerator j) j) +
    (∑ j ∈ u.ordinary \ S, u.skippedErr o ∅ t (scale j) P.θ j)

theorem total_le (o : OrderData N n k) (Yb : Fin n → ℝ) (scale : Fin k → ℝ)
    (hb : 1 ≤ b) (hc : 0 ≤ s.cp) (h22 : w.Eq22)
    (hk : S ⊆ u.ordinary) (hy : ∀ j ∈ S, |u.fallRatio x.Y j| ≤ 1/4)
    {v : ℝ} (hv : 1/2 ≤ v) (hv' : v ≤ 1)
    (hneg : (∑ j ∈ univ \ S, max (-w.trajectory x.Y v j) 0) ≤ 32*(univ \ S).card) :
    x.total o Yb S scale v ≤ x.totalBound o Yb S scale b := by
  have hr : 0 < s.data.d.r := by
    rw [P.hr]
    exact div_pos (mul_pos P.drad_pos P.hΛ) (mul_pos (by norm_num) s.data.d.p_pos)
  have h₁ := u.lift_bound_at x.Y S b hb hk hy P.ha.le hc hr h22.2.2 x.small hv hv' hneg
  exact add_le_add (add_le_add (add_le_add h₁ le_rfl) le_rfl) le_rfl

theorem signed_row_bound (hb : 1 ≤ b) (hc : 0 ≤ s.cp)
    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1)
    (h22 : w.Eq22) (hk : S ⊆ u.ordinary) (hy : ∀ j ∈ S, |u.fallRatio x.Y j| ≤ 1/4)
    (hfixed : ∀ j ∈ u.linearRows o ∅, |u.fixedShift o Yb j/w.g j| ≤ 1/4)
    (hscale : ∀ j ∈ u.ordinary \ S, 1 ≤ scale j) :
    u.RowEstimate o ∅ Yb t x.input (x.totalBound o Yb S scale b) := by
  obtain ⟨v,hv,hv',hs,hrow⟩ := x.signed_row he hunit h22 hk hy hfixed hscale
  exact hrow.trans (add_le_add le_rfl (x.total_le o Yb scale hb hc h22 hk hy hv hv' hs))

theorem lateErrors_of_bound {D F A R C₀ Z : ℝ}
    (hb : 1 ≤ b) (hc : 0 ≤ s.cp) (h22 : w.Eq22)
    (hZ : x.input.ExitEstimate Z) (hk : S ⊆ u.ordinary)
    (hy : ∀ j ∈ S, |u.fallRatio x.Y j| ≤ 1/4)
    (hscale : ∀ j ∈ u.ordinary \ S, 1 ≤ scale j)
    (hbound : Z + x.totalBound o Yb S scale b + d.Φ ≤
        s.gamma/2 + A*T N*(s.d.E.card+u.X+s.dFail w o D F) +
        R*(T N^(-2-varsigma N D)*s.W w o) +
        ((C₀-1)*s.d.a+s.iota)*s.q.B + x.activeError C₀ + w.stepTerms/400 +
        99/100*(s.Phi w.z+s.Pi w.z) + w.Pstar/5 + s.d.a*s.d.p*t.N/20) :
    x.lateErrors o Yb D F A R C₀ := by
  refine ⟨Z,S,scale,hZ,hk,hy,hscale,fun v hv hv' hneg => ?_⟩
  exact (add_le_add (add_le_add le_rfl
    (x.total_le o Yb scale hb hc h22 hk hy hv hv' hneg)) le_rfl).trans hbound

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # Section 10. The retained list and the signed estimate (59)

The two temporary omissions preserve every passing fall. In particular,
the signed sum in (59) is still over its original list. We include the
retained square error from the lift in the coefficient used there. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame Outgoing
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  {o : OrderData N n k} {Yb : Fin n → ℝ} {p : u.FallParts}
  {D A θ δ : ℝ} {b : ℕ}

def rowCoeff (_u : Signing s w r) (b : ℕ) :=
  2*(phiLiftCoeff b*s.τ + 16*(b+1:ℝ)*s.cp/s.d.T)+36

theorem rowCoeff_nn (u : Signing s w r) (b : ℕ) (hc : 0 ≤ s.cp) :
    0 ≤ u.rowCoeff b := by
  have h₁ := phiLiftCoeff_nn b
  have h₂ := s.ht
  have h₃ := s.T_pos
  unfold rowCoeff
  positivity

theorem FallBounds.weighted_denominator {Y : Fin n → ℝ} {M : ℝ}
    (hf : u.FallBounds p o D A θ δ Y)
    (he : s.d.ε = 1/(N:ℝ)^10) (hm : 0 ≤ M) :
    (∑ j ∈ u.passingFalls, (u.fallDen Y j + M*(u.fallRatio Y j)^2)) ≤
      (13+11*(4+M))*A*(T N^(1-varsigma N D)*u.X + T N^(-2-varsigma N D)*s.W w o) +
      u.passingFalls.card*(1/(N:ℝ)^14) := by
  have hr (j) (hj : j ∈ u.passingFalls) :
      u.fallDen Y j + M*(u.fallRatio Y j)^2 ≤
        (-2*(u.delta j/w.g j-u.fallRatio Y j) +
          (4+M)*((u.delta j/w.g j)^2+(u.fallRatio Y j)^2)) + 1/(N:ℝ)^14 := by
    have ho := (mem_inter.mp hj).2
    have hg := abs_pos.mp (u.unmarked_pos (u.mem_ordinary.mp ho).1)
    have h₁ := SignedFall.log_row s.d.ε (u.rowFloor j) hg (u.success_rel ho)
      (show |(s.d.v j ⬝ᵥ Y)/w.g j| ≤ 1/16 from hf.y_small hj)
    unfold fallDen fallRatio after
    linarith only [h₁,u.eps_ratio63 ho he,mul_nonneg hm (sq_nonneg (u.delta j/w.g j))]
  refine (sum_le_sum hr).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (hf.eq59 (by positivity)) le_rfl

namespace Chosen
variable (x : Chosen h t ht)

def retained (o : OrderData N n k) :=
  (u.ordinary ∩ s.q.ordinary).filter fun j =>
    |u.fallRatio x.Y j| ≤ 1/4 ∧
    (j ∈ u.passingFalls ∨ j ∈ o.Bplus ∨ |(u.test64 t j).1| ≤ 1/4)

def reinsertionScale (_x : Chosen h t ht) (j : Fin k) :=
  if j ∈ s.q.ordinary then (1:ℝ) else s.d.L^5

theorem retained_sub (o : OrderData N n k) : x.retained o ⊆ u.ordinary :=
  fun _ hj => (mem_inter.mp (mem_filter.mp hj).1).1

theorem retained_small {j : Fin k} (hj : j ∈ x.retained o) :
    |u.fallRatio x.Y j| ≤ 1/4 := (mem_filter.mp hj).2.1

theorem reinsertionScale_ge (j : Fin k) : 1 ≤ x.reinsertionScale j := by
  unfold reinsertionScale
  split
  · exact le_rfl
  exact one_le_pow₀ s.d.L_ge

theorem falls_retained (hf : u.FallBounds p o D A θ δ x.Y) :
    u.passingFalls ⊆ x.retained o := by
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨h₂,(mem_sdiff.mp (mem_filter.mp h₁).1).1⟩,
    (hf.y_small hj).trans (by norm_num),Or.inl hj⟩

def budgetBound (o : OrderData N n k) (Yb : Fin n → ℝ) (b : ℕ) (D A : ℝ) :=
  2*(480*s.q.B*s.d.T/s.d.L^10 + 3/2*s.d.a*s.d.p*(∑ i, (x.Y i)^2) +
    (s.Phi w.z+s.Pi w.z)/b +
    (s.τ+64*s.cp+32)*(univ \ x.retained o).card) +
  u.eNext*Real.log (4/P.θ) +
  (13+11*(4+u.rowCoeff b))*A*
    (T N^(1-varsigma N D)*u.X + T N^(-2-varsigma N D)*s.W w o) +
  u.passingFalls.card*(1/(N:ℝ)^14) + (∑ j ∈ u.passingFalls, x.numerator j) +
  (∑ j ∈ x.retained o \ u.passingFalls,
    (u.keptErr o ∅ Yb t x.Y (x.numerator j) j + u.rowCoeff b*(u.fallRatio x.Y j)^2)) +
  (∑ j ∈ u.ordinary \ x.retained o, u.skippedErr o ∅ t (x.reinsertionScale j) P.θ j)

theorem totalBound_le (Yb : Fin n → ℝ) (b : ℕ) (hc : 0 ≤ s.cp)
    (hf : u.FallBounds p o D A θ δ x.Y) (he : s.d.ε = 1/(N:ℝ)^10) :
    x.totalBound o Yb (x.retained o) x.reinsertionScale b ≤ x.budgetBound o Yb b D A := by
  let f := fun j => u.keptErr o ∅ Yb t x.Y (x.numerator j) j +
    u.rowCoeff b*(u.fallRatio x.Y j)^2
  have h₁ : (∑ j ∈ u.passingFalls, f j) = (∑ j ∈ u.passingFalls,
      (u.fallDen x.Y j + u.rowCoeff b*(u.fallRatio x.Y j)^2)) +
      (∑ j ∈ u.passingFalls, x.numerator j) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    simp only [f,keptErr,ite_eq_left hj]
    ring
  have h₂ := hf.weighted_denominator he (u.rowCoeff_nn b hc)
  have h₃ := sum_sdiff (x.falls_retained hf) (f := f)
  rw [h₁] at h₃
  dsimp only [f] at h₃
  rw [sum_add_distrib (s:=x.retained o),←mul_sum] at h₃
  unfold totalBound liftBound penaltyBound budgetBound
  unfold rowCoeff at h₂ h₃ ⊢
  linarith only [h₂,h₃]

theorem signed_budget (hb : 1 ≤ b) (hc : 0 ≤ s.cp)
    (hf : u.FallBounds p o D A θ δ x.Y)
    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1)
    (h22 : w.Eq22)
    (hfixed : ∀ j ∈ u.linearRows o ∅, |u.fixedShift o Yb j/w.g j| ≤ 1/4) :
    u.RowEstimate o ∅ Yb t x.input (x.budgetBound o Yb b D A) := by
  have hrow := x.signed_row_bound hb hc he hunit h22 (x.retained_sub o)
    (fun _ => x.retained_small) hfixed (fun j _ => x.reinsertionScale_ge j)
  exact hrow.trans (add_le_add le_rfl (x.totalBound_le Yb b hc hf he))

theorem lateErrors_of_budget {F A₀ R C₀ Z : ℝ}
    (hb : 1 ≤ b) (hc : 0 ≤ s.cp) (he : s.d.ε = 1/(N:ℝ)^10) (h22 : w.Eq22)
    (hf : u.FallBounds p o D A θ δ x.Y) (hZ : x.input.ExitEstimate Z)
    (hbound : Z + x.budgetBound o Yb b D A + d.Φ ≤
        s.gamma/2 + A₀*T N*(s.d.E.card+u.X+s.dFail w o D F) +
        R*(T N^(-2-varsigma N D)*s.W w o) +
        ((C₀-1)*s.d.a+s.iota)*s.q.B + x.activeError C₀ + w.stepTerms/400 +
        99/100*(s.Phi w.z+s.Pi w.z) + w.Pstar/5 + s.d.a*s.d.p*t.N/20) :
    x.lateErrors o Yb D F A₀ R C₀ :=
  x.lateErrors_of_bound hb hc h22 hZ (x.retained_sub o) (fun _ => x.retained_small)
    (fun j _ => x.reinsertionScale_ge j)
    ((add_le_add (add_le_add le_rfl (x.totalBound_le Yb b hc hf he)) le_rfl).trans hbound)

end Chosen
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # Section 10. Reserved numerators at the actual chosen optimizer

We keep the remainder min(f₀(q),1/10) on every row. Only the linear
sum of absolute reserved errors divided by the optimizing lengths,
and the nonreserved square divided by the relevant reserve, remain. -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix Slicing.Frame Outgoing
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {j : Fin k}

def reserve (_x : Chosen h t ht) (j : Fin k) :=
  P.θ * (if j ∈ u.passingFalls then (s.d.v j ⬝ᵥ w.Dstar)^2 else (s.d.v j ⬝ᵥ t.D)^2)

def normalizedError (e : Fin k → ℝ) (j : Fin k) :=
  |e j| / Real.sqrt (x.input.l2 x.U j)

def residualNum (e : Fin k → ℝ) (j : Fin k) :=
  (u.delta j - e j - s.d.v j ⬝ᵥ x.Y)^2 / x.reserve j

def saving (j : Fin k) :=
  let f := f₀ (x.input.quotient x.U j)
  f - min f (1/10)

theorem saving_nn (j : Fin k) : 0 ≤ x.saving j :=
  sub_nonneg.mpr (min_le_left _ _)

theorem reserve_pos (hj : j ∈ u.passingFalls ∨ 1/4 < |(u.test64 t j).1|) :
    0 < x.reserve j := by
  refine mul_pos P.theta_pos ?_
  split
  next hf =>
    refine sq_pos_of_ne_zero ?_
    intro hz
    have hfall := (mem_filter.mp (mem_inter.mp hf).1).2
    have ha : |w.g j| < |s.d.ell j|/2 := hfall.2
    have hg : w.g j = s.d.ell j + s.d.v j ⬝ᵥ w.Dstar := w.g_eq j
    rw [hg,hz,add_zero] at ha
    linarith only [ha,abs_nonneg (s.d.ell j)]
  next hf =>
    refine sq_pos_of_ne_zero ?_
    intro hz
    have ha := hj.resolve_left hf
    norm_num [test64,hz] at ha

theorem reserve_le (j : Fin k) :
    quad t.S (s.d.v j) + x.reserve j ≤ quad x.input.U (s.d.v j) := by
  have hx : u.prescribedU t x.Y P.θ = x.input.U := u.prescribedU_eq t x.input rfl rfl
  rw [←hx,reserve]
  split
  · exact u.reserve_star t x.Y P.theta_pos.le j
  exact u.reserve_D t x.Y P.theta_pos.le j

theorem quotient_eq (j : Fin k) :
    x.input.quotient x.U j = u.Zin t x.Y x.input.U j / x.input.l2 x.U j := by
  rw [Height.Input.quotient,Slicing.Frame.ratio,Zin,add_right_comm]
  rfl

theorem numerator_bound (e : Fin k → ℝ) (hunit : (∑ i, s.d.v j i^2) ≤ 1)
    (hj : j ∈ u.passingFalls ∨ 1/4 < |(u.test64 t j).1|) :
    x.numerator j ≤ x.saving j + 4*x.normalizedError e j + x.residualNum e j := by
  let a := w.g j + s.d.v j ⬝ᵥ (t.D+x.Y)
  let b := u.delta j - e j - s.d.v j ⬝ᵥ x.Y
  have hid : u.after j + s.d.v j ⬝ᵥ t.D = a + e j + b := by
    unfold after a b
    rw [dotProduct_add]
    ring
  have hZ : a^2 + quad t.S (s.d.v j) + x.reserve j + s.d.ε^2 ≤ u.Zin t x.Y x.input.U j := by
    rw [Zin,add_assoc (a^2) _ (x.reserve j)]
    exact add_le_add (add_le_add le_rfl (x.reserve_le j)) le_rfl
  have hf := pow_le_pow_left₀ (u.rowFloor_pos (h.toNormalized.pos j)).le (u.rowFloor_le hunit) 2
  have hz := u.Zout_pos t (h.toNormalized.pos j)
  rw [numerator,saving,x.quotient_eq]
  rw [Zout,hid] at hz ⊢
  exact reserved_numerator (x.reserve_pos hj) (quad_nn t.ok.2.1 _) hf hZ hz
    (x.optimal.l2_pos j)

theorem error_sq (e : Fin k → ℝ) (j : Fin k) :
    (x.normalizedError e j)^2 = (s.d.p*(e j)^2)*x.nu j := by
  have hp := s.d.p_pos
  have hq : 0 < x.input.l2 x.U j := x.optimal.l2_pos j
  rw [normalizedError,div_pow,sq_abs,Real.sq_sqrt hq.le,nu]
  field_simp

theorem error_sum (e : Fin k → ℝ) (S : Finset (Fin k)) :
    (∑ j ∈ S, x.normalizedError e j) ≤
      Real.sqrt ((∑ j ∈ S, s.d.p*(e j)^2)*(∑ j ∈ S, x.nu j)) := by
  have hp := s.d.p_pos
  have hν (j) : 0 ≤ x.nu j := inv_nonneg.mpr (mul_nonneg hp.le (x.optimal.l2_pos j).le)
  have hp₂ (j) : 0 ≤ s.d.p*(e j)^2 := by positivity
  have h₁ (j) : x.normalizedError e j =
      Real.sqrt (s.d.p*(e j)^2) * Real.sqrt (x.nu j) := by
    rw [← Real.sqrt_mul (by positivity),←x.error_sq,Real.sqrt_sq (by unfold normalizedError; positivity)]
  apply Real.le_sqrt_of_sq_le
  simp_rw [h₁]
  exact (sum_mul_sq_le_sq_mul_sq S (fun j => Real.sqrt (s.d.p*(e j)^2))
    (fun j => Real.sqrt (x.nu j))).trans_eq
    (by simp only [Real.sq_sqrt (hν _),Real.sq_sqrt (hp₂ _)])

theorem numerator_sum (e : Fin k → ℝ) (S : Finset (Fin k))
    (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1)
    (hs : ∀ j ∈ S, j ∈ u.passingFalls ∨ 1/4 < |(u.test64 t j).1|) :
    (∑ j ∈ S, x.numerator j) ≤ (∑ j, x.saving j) +
      4*Real.sqrt ((∑ j ∈ S, s.d.p*(e j)^2)*(∑ j ∈ S, x.nu j)) +
      (∑ j ∈ S, x.residualNum e j) := by
  refine (sum_le_sum (s:=S) fun j hj => x.numerator_bound e (hunit j) (hs j hj)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,←mul_sum]
  exact add_le_add (add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => x.saving_nn j))
    (mul_le_mul_of_nonneg_left (x.error_sum e S) (by norm_num))) le_rfl

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # Section 10. Paying the reserved errors from a single tangent sum

Every passing fall contributes exactly one numerator. Every other retained
row contributes one if and only if the test is large. Thus the tangent
sum occurs only once, even though (63), (64) and (59) differ. -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix Slicing.Frame Outgoing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {Yb : Fin n → ℝ} {p : u.FallParts}
  {D A θ δ : ℝ} {b : ℕ}

def largeOthers (o : OrderData N n k) :=
  (x.retained o \ u.passingFalls).filter (fun j => 1/4 < |(u.test64 t j).1|)

def exposed (o : OrderData N n k) := u.passingFalls ∪ x.largeOthers o

theorem exposed_mem {j : Fin k} (hj : j ∈ x.exposed o) :
    j ∈ u.passingFalls ∨ 1/4 < |(u.test64 t j).1| :=
  (mem_union.mp hj).imp_right (fun h : j ∈ x.largeOthers o => (mem_filter.mp h).2)

theorem exposed_disjoint (o : OrderData N n k) :
    Disjoint u.passingFalls (x.largeOthers o) :=
  disjoint_left.mpr fun _ hj hx => (mem_sdiff.mp (mem_filter.mp hx).1).2 hj

theorem kept_num (o : OrderData N n k) (Yb : Fin n → ℝ)
    {j : Fin k} (hj : j ∉ u.passingFalls) :
    u.keptErr o ∅ Yb t x.Y (x.numerator j) j =
      u.keptErr o ∅ Yb t x.Y 0 j +
        if 1/4 < |(u.test64 t j).1| then x.numerator j else 0 := by
  simp only [keptErr,ite_eq_right hj,linErr,heavyErr]
  split_ifs <;> ring

def stripped (o : OrderData N n k) (Yb : Fin n → ℝ) (b : ℕ) (D A : ℝ) :=
  2*(480*s.q.B*s.d.T/s.d.L^10 + 3/2*s.d.a*s.d.p*(∑ i, (x.Y i)^2) +
    (s.Phi w.z+s.Pi w.z)/b +
    (s.τ+64*s.cp+32)*(univ \ x.retained o).card) +
  u.eNext*Real.log (4/P.θ) +
  (13+11*(4+u.rowCoeff b))*A*
    (T N^(1-varsigma N D)*u.X + T N^(-2-varsigma N D)*s.W w o) +
  u.passingFalls.card*(1/(N:ℝ)^14) +
  (∑ j ∈ x.retained o \ u.passingFalls,
    (u.keptErr o ∅ Yb t x.Y 0 j + u.rowCoeff b*(u.fallRatio x.Y j)^2)) +
  (∑ j ∈ u.ordinary \ x.retained o, u.skippedErr o ∅ t (x.reinsertionScale j) P.θ j)

theorem split_budget (o : OrderData N n k) (Yb : Fin n → ℝ) (b : ℕ) (D A : ℝ) :
    x.budgetBound o Yb b D A =
      x.stripped o Yb b D A + (∑ j ∈ x.exposed o, x.numerator j) := by
  have hs : (∑ j ∈ x.retained o \ u.passingFalls,
      (u.keptErr o ∅ Yb t x.Y (x.numerator j) j + u.rowCoeff b*(u.fallRatio x.Y j)^2)) =
      (∑ j ∈ x.retained o \ u.passingFalls,
        (u.keptErr o ∅ Yb t x.Y 0 j + u.rowCoeff b*(u.fallRatio x.Y j)^2)) +
      (∑ j ∈ x.largeOthers o, x.numerator j) := by
    rw [largeOthers,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [x.kept_num o Yb (mem_sdiff.mp hj).2]
    ring
  rw [budgetBound,stripped,exposed,sum_union (x.exposed_disjoint o),hs]
  ring

def reservedBound (o : OrderData N n k) (e : Fin k → ℝ) :=
  4*(∑ j ∈ x.exposed o, x.normalizedError e j) +
    (∑ j ∈ x.exposed o, x.residualNum e j)

theorem reserved_le_of_subset (e : Fin k → ℝ) {J : Finset (Fin k)}
    (hJ : J ⊆ x.exposed o) (he : ∀ j ∈ x.exposed o, j ∉ J → e j = 0) :
    x.reservedBound o e ≤
      4*Real.sqrt ((∑ j ∈ J, s.d.p*(e j)^2)*(∑ j ∈ J, x.nu j)) +
      (∑ j ∈ x.exposed o, x.residualNum e j) := by
  have heq : (∑ j ∈ J, x.normalizedError e j) = ∑ j ∈ x.exposed o, x.normalizedError e j :=
    sum_subset hJ (fun j hj hj' => by simp [normalizedError,he j hj hj'])
  rw [reservedBound,←heq]
  exact add_le_add (mul_le_mul_of_nonneg_left (x.error_sum e J) (by norm_num)) le_rfl

def tangentRemainder :=
  ∑ j, min (f₀ (x.input.quotient x.U j)) (1/10)

theorem numerator_payment (o : OrderData N n k) (Yb : Fin n → ℝ) (b : ℕ) (D A : ℝ)
    (e : Fin k → ℝ) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1) :
    x.budgetBound o Yb b D A + x.tangentRemainder ≤
      x.stripped o Yb b D A + x.reservedBound o e + ∑ j, f₀ (x.input.quotient x.U j) := by
  have hs := sum_le_sum (s:=x.exposed o) fun j hj =>
    x.numerator_bound e (hunit j) (x.exposed_mem hj)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at hs
  have hv := sum_le_sum_of_subset_of_nonneg (s:=x.exposed o) (t:=univ)
    (f:=x.saving) (subset_univ _) (fun j _ _ => x.saving_nn j)
  have h₀ : (∑ j, x.saving j) = (∑ j, f₀ (x.input.quotient x.U j)) - x.tangentRemainder := by
    simp only [saving,tangentRemainder,sum_sub_distrib]
  rw [h₀,tangentRemainder] at hv
  rw [x.split_budget,reservedBound,tangentRemainder]
  linarith only [hs,hv]

theorem lateErrors_of_payment {F A₀ R C₀ Z : ℝ} (e : Fin k → ℝ)
    (hb : 1 ≤ b) (hc : 0 ≤ s.cp) (he : s.d.ε = 1/(N:ℝ)^10)
    (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1) (h22 : w.Eq22)
    (hf : u.FallBounds p o D A θ δ x.Y)
    (hZ : x.input.ExitEstimate (Z - ∑ j, f₀ (x.input.quotient x.U j)))
    (hbound : Z + x.stripped o Yb b D A + x.reservedBound o e + d.Φ - x.tangentRemainder ≤
        s.gamma/2 + A₀*T N*(s.d.E.card+u.X+s.dFail w o D F) +
        R*(T N^(-2-varsigma N D)*s.W w o) +
        ((C₀-1)*s.d.a+s.iota)*s.q.B + x.activeError C₀ + w.stepTerms/400 +
        99/100*(s.Phi w.z+s.Pi w.z) + w.Pstar/5 + s.d.a*s.d.p*t.N/20) :
    x.lateErrors o Yb D F A₀ R C₀ := by
  refine x.lateErrors_of_budget (b:=b) hb hc he h22 hf hZ ?_
  linarith only [hbound,x.numerator_payment o Yb b D A e hunit]

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # Section 10, (65). Optimizing lengths on rows meeting the reserve

Use each row restricted to F₀ as a trial vector in the frame from the
maximization. Keeping the row unnormalized avoids a separate column
estimate for its normalization. -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix Slicing.Frame Outgoing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {J : Finset (Fin k)}

theorem nu_nn (j : Fin k) : 0 ≤ x.nu j :=
  inv_nonneg.mpr (mul_nonneg s.d.p_pos.le (x.optimal.l2_pos j).le)

private theorem row_nu {b p q C ν : ℝ} (hb : 1/2 ≤ b) (hp : 0 < p) (hq : 0 < q)
    (hν : ν = (p*q)⁻¹) (hf : b^2/q ≤ 2*p*b + C) (hc : 0 ≤ C) :
    ν ≤ 4 * min 1 ν + 4/p * C := by
  have hνp : 0 ≤ ν := by rw [hν]; positivity
  rcases le_total ν 1 with hv | hv
  · rw [min_eq_right hv]
    linarith only [hνp, show 0 ≤ 4/p*C by positivity]
  rw [min_eq_left hv]
  have he : p*ν*b^2 = b^2/q := by rw [hν]; field_simp
  have h₁ : 2*p*b ≤ 4*p*b^2 := by
    have h₂ : 0 ≤ 2*b^2-b := by nlinarith only [hb,sq_nonneg (b-1/2)]
    linarith only [mul_nonneg hp.le h₂]
  have h₂ : (p*(ν-4))*b^2 ≤ C := by linarith only [hf,he,h₁]
  rcases le_total ν 4 with h₃|h₃
  · linarith only [h₃,show 0 ≤ 4/p*C by positivity]
  have h₄ : p*(ν-4)*(1/4) ≤ C :=
    (mul_le_mul_of_nonneg_left (by nlinarith only [hb,sq_nonneg (b-1/2)] : 1/4 ≤ b^2)
      (mul_nonneg hp.le (sub_nonneg.mpr h₃))).trans h₂
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hp]
  linarith only [h₄]

def restrictRow (w : Move s.data) (j : Fin k) (i : Fin n) :=
  if i ∈ w.F₀ then s.d.v j i else 0

theorem nu_row {ψ : Fin n → ℝ} (hψ : ∀ i, 0 ≤ ψ i)
    (hframe : ∀ z : Fin n → ℝ, (∀ i ∉ w.F₀, z i = 0) →
        (∑ j, (s.d.v j ⬝ᵥ z)^2/x.input.l2 x.U j) ≤
          x.input.price*(∑ i, z i^2) + ∑ i, ψ i*z i^2)
    (j : Fin k) (hb : 1/2 ≤ ∑ i ∈ w.F₀, s.d.v j i^2) :
    x.nu j ≤ 4 * min 1 (x.nu j) + 4/s.d.p * (∑ i, ψ i*restrictRow w j i^2) := by
  let z := restrictRow w j
  have hs : (∑ i, z i^2) = ∑ i ∈ w.F₀, s.d.v j i^2 := by
    simp [z,restrictRow,ite_pow]
  have he : s.d.v j ⬝ᵥ z = ∑ i, z i^2 := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ w.F₀ <;> simp [z,restrictRow,hi,sq]
  have h₀ := hframe z (fun i hi => ite_eq_right hi)
  have h₁ := single_le_sum (s:=univ) (f:=fun l => (s.d.v l ⬝ᵥ z)^2/x.input.l2 x.U l)
    (fun l _ => div_nonneg (sq_nonneg _) (x.optimal.l2_pos l).le) (mem_univ j)
  rw [he] at h₁
  refine row_nu (hb.trans_eq hs.symm) s.d.p_pos (x.optimal.l2_pos j) rfl
    (h₁.trans (h₀.trans (add_le_add ?_ le_rfl))) ?_
  · exact mul_le_mul_of_nonneg_right x.input.price_le (sum_nonneg fun _ _ => sq_nonneg _)
  · exact sum_nonneg fun i _ => mul_nonneg (hψ i) (sq_nonneg _)

theorem min_nu_sum (hJ : J ⊆ s.d.frozenI) :
    (∑ j ∈ J, min 1 (x.nu j)) ≤ x.V + J.card*(L N)^(-5/2:ℝ) := by
  have hL : 0 ≤ L N := by rw [←s.hL]; exact zero_le_one.trans s.d.L_ge
  have h₁ := sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter (fun j => (L N)^(-5/2:ℝ) ≤ x.nu j) hJ)
    (f:=fun j => min 1 (x.nu j)) (fun j _ _ => le_min zero_le_one (x.nu_nn j))
  rw [← sum_filter_add_sum_filter_not J (fun j => (L N)^(-5/2:ℝ) ≤ x.nu j)
    (fun j => min 1 (x.nu j))]
  refine add_le_add h₁ ?_
  refine (sum_le_sum fun j hj => (min_le_right _ (x.nu j)).trans
    (not_le.mp (mem_filter.mp hj).2).le).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)

def ratioMass := ∑ j, quad x.U (s.d.v j)/x.input.l2 x.U j

theorem ratioMass_nn : 0 ≤ x.ratioMass :=
  sum_nonneg fun j _ => div_nonneg (quad_nn x.optimal.psd _) (x.optimal.l2_pos j).le

theorem nu_sum {C : ℝ} (hC : 0 ≤ C) (hJ : J ⊆ s.d.frozenI)
    (hb : ∀ j ∈ J, 1/2 ≤ ∑ i ∈ w.F₀, s.d.v j i^2)
    (hcol : ∀ i ∈ w.F₀, (∑ j ∈ J, s.d.v j i^2) ≤ C) :
    (∑ j ∈ J, x.nu j) ≤
      4*(x.V + J.card*(L N)^(-5/2:ℝ)) + 16*C*s.d.p/s.d.Γ*x.ratioMass := by
  obtain ⟨ψ,hψ,hq,hf⟩ := x.optimal.multipliers
  have hp := s.d.p_pos
  have hΓ : 0 < s.d.Γ := x.input.hΓ
  have hq' : (∑ i, ψ i*x.input.slack i) ≤ x.ratioMass := hq
  have haux (i : Fin n) : (∑ j ∈ J, ψ i*restrictRow w j i^2) ≤
      C*(2*s.d.p)^2/s.d.Γ*(ψ i*x.input.slack i) := by
    by_cases hi : i ∈ w.F₀
    · simp only [restrictRow,ite_eq_left hi,← mul_sum]
      have hs : s.d.Γ/(2*s.d.p)^2 ≤ x.input.slack i := x.input.slack_lower i hi
      calc
        _ ≤ ψ i*C := mul_le_mul_of_nonneg_left (hcol i hi) (hψ i)
        _ = C*(2*s.d.p)^2/s.d.Γ*(ψ i*(s.d.Γ/(2*s.d.p)^2)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (hψ i))
          (by positivity)
    · simp [restrictRow,hi,Height.Input.slack]
  have hs := sum_le_sum (s:=J) fun j hj => x.nu_row hψ hf j (hb j hj)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (s:=J)] at hs
  refine hs.trans (add_le_add (mul_le_mul_of_nonneg_left (x.min_nu_sum hJ) (by norm_num)) ?_)
  calc
    _ ≤ 4/s.d.p * ∑ i, C*(2*s.d.p)^2/s.d.Γ*(ψ i*x.input.slack i) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => haux i) (by positivity)
    _ = 16*C*s.d.p/s.d.Γ * ∑ i, ψ i*x.input.slack i := by rw [←mul_sum]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq' (by positivity)

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # Section 10, (65). The reserved part of the signed comparison

The scalar tangent estimate in PaperOutgoingTangent leaves a linear
error. Consequently only the collective square bound on P is needed,
without a separate maximum bound on the reserved increments. -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix Slicing.Frame Outgoing
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {J : Finset (Fin k)}

private theorem young {a b c X W B : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ X) (hw : 0 < W) (ha : a ≤ c*X) (hB : b ≤ B) :
    4*Real.sqrt (a*b) ≤ W*X + 4*c/W*B := by
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ha hb))
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB
    (by positivity : 0 ≤ 4*c/W)))
  have H := sq_nonneg (Real.sqrt (W*X)-Real.sqrt (4*c/W*b))
  rw [sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),mul_assoc,
    ←Real.sqrt_mul (by positivity),show W*X*(4*c/W*b)=4*(c*X*b) by field_simp,
    Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 from Real.sqrt_eq_cases.mpr (Or.inl
      ⟨by norm_num,by norm_num⟩)] at H
  linarith only [H]

/-- A weighted estimate before specializing the proportionality constants. -/
theorem reserved_weighted (e : Fin k → ℝ) {C W A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hW : 0 < W)
    (hJ : J ⊆ s.d.frozenI) (hb : ∀ j ∈ J, 1/2 ≤ ∑ i ∈ w.F₀, s.d.v j i^2)
    (hcol : ∀ i ∈ w.F₀, (∑ j ∈ J, s.d.v j i^2) ≤ C)
    (hE : J ⊆ x.exposed o) (he : ∀ j ∈ x.exposed o, j ∉ J → e j = 0)
    (he₂ : (∑ j ∈ J, s.d.p*(e j)^2) ≤ A*u.X) :
    x.reservedBound o e ≤ W*u.X + 4*A/W*
      (4*(x.V + J.card*(L N)^(-5/2:ℝ)) + 16*C*s.d.p/s.d.Γ*x.ratioMass) +
      (∑ j ∈ x.exposed o, x.residualNum e j) := by
  refine (x.reserved_le_of_subset e hE he).trans (add_le_add ?_ le_rfl)
  exact young (sum_nonneg fun j _ => x.nu_nn j) hA (by unfold X; positivity) hW he₂
    (x.nu_sum hC hJ hb hcol)

theorem eta_weight {D : ℝ} (ht : 1 < T N) (hD : 1 < D) :
    (eta N D)^2 / T N^(1-varsigma N D) = T N^(-2-varsigma N D) := by
  have hp := zero_lt_one.trans ht
  rw [eta_eq ht hD,div_pow,one_pow,div_div,one_div,
    ←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp,←Real.rpow_neg hp.le]
  congr 1
  norm_num
  ring

theorem reserved65 (e : Fin k → ℝ) {A D : ℝ}
    (hA : 0 ≤ A) (hD : 1 < D)
    (hJ : J ⊆ s.d.frozenI) (hb : ∀ j ∈ J, 1/2 ≤ ∑ i ∈ w.F₀, s.d.v j i^2)
    (hcol : ∀ i ∈ w.F₀, (∑ j ∈ J, s.d.v j i^2) ≤ L N/s.d.p)
    (hE : J ⊆ x.exposed o) (he : ∀ j ∈ x.exposed o, j ∉ J → e j = 0)
    (he₂ : (∑ j ∈ J, s.d.p*(e j)^2) ≤ A*(eta N D)^2*u.X) :
    x.reservedBound o e ≤ T N^(1-varsigma N D)*u.X + 16*A*T N^(-2-varsigma N D)*
      (x.V + J.card*(L N)^(-5/2:ℝ) + 4*L N/s.d.Γ*x.ratioMass) +
      (∑ j ∈ x.exposed o, x.residualNum e j) := by
  have hp := s.d.p_pos
  have ht : 1 < T N := lt_of_lt_of_le (by norm_num) s.q.ht
  have hL : 0 ≤ L N := by rw [← s.hL]; exact zero_le_one.trans s.d.L_ge
  have hw : 0 < T N^(1-varsigma N D) := Real.rpow_pos_of_pos (zero_lt_one.trans ht) _
  apply (x.reserved_weighted e (by positivity) (by positivity) hw hJ hb hcol hE he he₂).trans_eq
  rw [←eta_weight ht hD,show 16*(L N/s.d.p)*s.d.p = 16*L N by field_simp]
  ring

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # Section 10. The remaining squares in (62)

A single estimate covers both alternatives for the reserve. It uses (60)
on every passing fall and leaves the matched large tests and the reserved
increments on the complementary list as two separate sums. -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix Slicing.Frame Outgoing
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {J : Finset (Fin k)} {j : Fin k}

theorem largeOthers_nonfall (hj : j ∈ x.largeOthers o) : j ∈ s.nonfalls w := by
  obtain ⟨hr,hf⟩ := mem_sdiff.mp (mem_filter.mp hj).1
  obtain ⟨hu,ho⟩ := mem_inter.mp (mem_filter.mp hr).1
  refine mem_filter.mpr ⟨ho,fun hfall => hf (mem_inter.mpr ⟨?_,hu⟩)⟩
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ho,(u.mem_ordinary.mp hu).1⟩,hfall⟩

theorem largeOthers_sub (o : OrderData N n k) : x.largeOthers o ⊆ o.Bplus := by
  intro j hj
  obtain ⟨hr,hf⟩ := mem_sdiff.mp (mem_filter.mp hj).1
  exact (((mem_filter.mp hr).2.2).resolve_left hf).resolve_right (not_le.mpr (mem_filter.mp hj).2)

theorem exposed_ordinary (hj : j ∈ x.exposed o) : j ∈ s.q.ordinary := by
  rcases mem_union.mp hj with hj|hj
  · exact (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hj).1).1).1
  · exact (mem_filter.mp (x.largeOthers_nonfall hj)).1

theorem reserve_floor (hj : j ∈ x.exposed o) :
    P.θ*(r.c₁*s.target j/8)^2 ≤ x.reserve j := by
  obtain ⟨ht,hg⟩ := r.rows.ordinary_target (x.exposed_ordinary hj)
  change 0 < s.target j at ht
  change r.c₁*s.target j ≤ |s.d.ell j| at hg
  have hc := r.rows.constants.1
  have hn : 0 ≤ r.c₁*s.target j/8 := by positivity
  rw [reserve]
  apply mul_le_mul_of_nonneg_left _ P.theta_pos.le
  split
  next hf =>
    refine (pow_le_pow_left₀ hn ?_ 2).trans_eq (sq_abs _)
    linarith only [hn,u.fall_gap63 (u.passing_sub hf)]
  next hf =>
    have hj := (mem_union.mp hj).resolve_left hf
    obtain ⟨ho,hnf⟩ := mem_filter.mp (x.largeOthers_nonfall hj)
    have hgap : |s.d.ell j|/2 ≤ |w.g j| := le_of_not_gt fun ha => hnf ⟨ho,ha⟩
    have hp : 0 < |w.g j| := (half_pos ((mul_pos hc ht).trans_le hg)).trans_le hgap
    have htest : 1/4 < |(s.d.v j ⬝ᵥ t.D)/w.g j| := (mem_filter.mp hj).2
    rw [abs_div,lt_div_iff₀ hp] at htest
    refine (pow_le_pow_left₀ hn ?_ 2).trans_eq (sq_abs _)
    linarith only [hg,hgap,htest]

def reservePart (_x : Chosen h t ht) (ζ : Fin n → ℝ) (J : Finset (Fin k)) (j : Fin k) :=
  if j ∈ J then s.d.v j ⬝ᵥ ζ else 0

theorem residual_row (ζ : Fin n → ℝ) (J : Finset (Fin k)) (hj : j ∈ x.exposed o) :
    x.residualNum (x.reservePart ζ J) j ≤ 128/r.c₁^2 *
      ((u.fallResidual ζ x.Y j)^2/P.θ + if j ∈ J then 0 else
        ((s.d.v j ⬝ᵥ ζ)/s.target j)^2/P.θ) := by
  have ht : 0 < s.target j := (r.rows.ordinary_target (x.exposed_ordinary hj)).1
  have hc := r.rows.constants.1
  have hθ := P.theta_pos
  let a := u.delta j - s.d.v j ⬝ᵥ ζ - s.d.v j ⬝ᵥ x.Y
  let b := s.d.v j ⬝ᵥ ζ - x.reservePart ζ J j
  have he : u.delta j - x.reservePart ζ J j - s.d.v j ⬝ᵥ x.Y = a+b := by unfold a b; ring
  have hb : (if j ∈ J then (0:ℝ) else ((s.d.v j ⬝ᵥ ζ)/s.target j)^2/P.θ) =
      (b/s.target j)^2/P.θ := by by_cases hj : j ∈ J <;> simp [b,reservePart,hj]
  rw [residualNum,he,hb]
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (x.reserve_floor hj)).trans ?_
  have hh : (a+b)^2 ≤ 2*(a^2+b^2) := by linarith only [sq_nonneg (a-b)]
  refine (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ P.θ*(r.c₁*s.target j/8)^2)).trans_eq ?_
  change _ = 128/r.c₁^2*((a/s.target j)^2/P.θ+(b/s.target j)^2/P.θ)
  field_simp
  ring

def smallReserved (o : OrderData N n k) (ζ : Fin n → ℝ) (J : Finset (Fin k)) :=
  ∑ j ∈ x.exposed o \ J, ((s.d.v j ⬝ᵥ ζ)/s.target j)^2/P.θ

def largeResidual (o : OrderData N n k) (ζ : Fin n → ℝ) :=
  ∑ j ∈ x.largeOthers o, (u.fallResidual ζ x.Y j)^2/P.θ

theorem residual_sum {p : u.FallParts} {D A δ : ℝ}
    (hf : u.FallBounds p o D A P.θ δ x.Y) (J : Finset (Fin k)) :
    (∑ j ∈ x.exposed o, x.residualNum (x.reservePart p.ζ J) j) ≤
      128/r.c₁^2*(9*A^2*T N^(-2*varsigma N D)*s.d.a*w.V +
        x.largeResidual o p.ζ + x.smallReserved o p.ζ J) := by
  refine (sum_le_sum (s:=x.exposed o) fun j hj => x.residual_row p.ζ J hj).trans ?_
  rw [← mul_sum,sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · rw [exposed,sum_union (x.exposed_disjoint o)]
    exact add_le_add hf.eq60 le_rfl
  · rw [smallReserved,show x.exposed o \ J = (x.exposed o).filter (fun j => j ∉ J) by
      ext j; simp, sum_filter]
    exact le_of_eq (sum_congr rfl fun j _ => by by_cases hj : j ∈ J <;> simp [hj])

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # Section 10. The list P of reserved errors -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix Slicing.Frame Outgoing
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {J : Finset (Fin k)} {j : Fin k}

def reserveRows (o : OrderData N n k) :=
  (x.exposed o ∩ o.B).filter (fun j => s.d.p*(s.target j)^2 ≤ L N)

theorem reserveRows_sub (o : OrderData N n k) : x.reserveRows o ⊆ x.exposed o :=
  (filter_subset _ _).trans inter_subset_left

theorem reserveRows_frozen (ho : ∀ j ∈ o.B, j ∉ s.q.oldRows) :
    x.reserveRows o ⊆ s.d.frozenI := by
  rw [s.frozenI_eq]
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
  obtain ⟨h₃,h₄⟩ := mem_inter.mp h₁
  have hj := x.exposed_ordinary h₃
  refine mem_filter.mpr ⟨hj,?_⟩
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  have hn : ¬(s.q.G i).old N := fun hx =>
    ho j h₄ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,hj⟩)
  have hr : |s.d.ell j| ≤ 2*s.target j := (r.rows.eq1 i hi).recent hn j hj
  rw [← s.hp,← sq_abs]
  calc
    _ ≤ s.d.p*(2*s.target j)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hr 2) s.d.p_pos.le
    _ ≤ L N * 4 := by linarith only [h₂]
    _ ≤ L N * L N^4 := by
      have hL : 100 ≤ L N := by rw [←s.hL]; exact Scales.large_L
      exact mul_le_mul_of_nonneg_left ((by norm_num : (4:ℝ) ≤ 100^4).trans
        (pow_le_pow_left₀ (by norm_num) hL 4)) (by linarith only [hL])
    _ = _ := by ring

theorem reserveRows_columns {W : ℝ} (hW : W^2 ≤ 1)
    (hcol : s.rows.columns s.q.ordinary W) (o : OrderData N n k) (i : Fin n) :
    (∑ j ∈ x.reserveRows o, s.d.v j i^2) ≤ L N/s.d.p := by
  have hp := s.d.p_pos
  have hL : 0 < L N := o.lp
  have hJ : x.reserveRows o ⊆ s.q.ordinary := fun _ hj =>
    x.exposed_ordinary (x.reserveRows_sub o hj)
  have h₁ := (sum_le_sum_of_subset_of_nonneg hJ (f:=fun j => (s.rows.c j i)^2)
    (fun _ _ _ => sq_nonneg _)).trans ((hcol i).trans hW)
  have h₂ (j) (hj : j ∈ x.reserveRows o) :
      s.d.v j i^2 ≤ L N/s.d.p * (s.rows.c j i)^2 := by
    have ht : 0 < s.target j := (r.rows.ordinary_target (hJ hj)).1
    have hs : (s.target j)^2 ≤ L N/s.d.p :=
      (le_div_iff₀ hp).mpr ((mul_comm _ _).le.trans (mem_filter.mp hj).2)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hs (sq_nonneg (s.rows.c j i)))
    change _ = (s.target j)^2*(s.d.v j i/s.target j)^2
    rw [←mul_pow,mul_div_cancel₀ _ ht.ne']
  refine (sum_le_sum h₂).trans ?_
  rw [←mul_sum]
  exact mul_le_of_le_one_right (by positivity) h₁

theorem largeOthers_card (o : OrderData N n k) :
    ((x.largeOthers o).card:ℝ) ≤ r.C*s.q.B + 64*(r.C*r.multiplier*s.q.p)*t.N := by
  obtain ⟨I,hI,hf⟩ := r.rows.eq3
  let S := x.largeOthers o \ I
  have hS : S ⊆ s.q.ordinary \ I := fun j hj =>
    mem_sdiff.mpr ⟨(mem_filter.mp (x.largeOthers_nonfall (mem_sdiff.mp hj).1)).1,
      (mem_sdiff.mp hj).2⟩
  let f (j : Fin k) := ((s.d.v j ⬝ᵥ t.D)^2 + quad t.S (s.d.v j))/(s.d.ell j)^2
  have hf' : (∑ j ∈ S, f j) ≤ r.C*r.multiplier*s.q.p*t.N :=
    (sum_le_sum_of_subset_of_nonneg hS (f:=f) (fun j _ _ =>
      div_nonneg (add_nonneg (sq_nonneg _) (quad_nn t.ok.2.1 _)) (sq_nonneg _))).trans
      (hf.test_bound t)
  have hr (j) (hj : j ∈ S) : 1/16 ≤ 4*f j := by
    have h₁ := (mem_sdiff.mp hj).1
    have h₂ : 1/4 < |(s.d.v j ⬝ᵥ t.D)/w.g j| := (mem_filter.mp h₁).2
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) h₂.le 2
    rw [sq_abs,div_pow,div_pow] at hs
    refine le_trans ?_ (u.testSize63_nonfall t (x.largeOthers_nonfall h₁))
    rw [testSize63,add_div]
    linarith only [hs,div_nonneg (quad_nn t.ok.2.1 (s.d.v j)) (sq_nonneg (w.g j))]
  have hc := sum_le_sum hr
  rw [sum_const,nsmul_eq_mul,←mul_sum] at hc
  have hsub : x.largeOthers o ⊆ S ∪ I := by simp [S]
  have hcard : ((x.largeOthers o).card:ℝ) ≤ S.card + I.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith only [hf',hc,hcard,hI]

theorem reserveRows_card {p : u.FallParts} {D A θ δ : ℝ}
    (hf : u.FallBounds p o D A θ δ x.Y) :
    ((x.reserveRows o).card:ℝ) ≤ A*w.V + r.C*s.q.B + 64*(r.C*r.multiplier*s.q.p)*t.N := by
  have hc := (card_le_card (x.reserveRows_sub o)).trans (card_union_le _ _)
  have hp := (Nat.cast_le (α:=ℝ)).mpr (card_le_card u.passing_sub)
  have hs : ((x.reserveRows o).card:ℝ) ≤ u.passingFalls.card + (x.largeOthers o).card := by
    exact_mod_cast hc
  linarith only [hs,hp,hf.count,x.largeOthers_card o]

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # Section 10. Taking the first and third lists from (53)

The two lists are specified before choosing the signs. The resulting
bound holds on all subsets, including ones chosen by later tests. -/
noncomputable section
namespace Slicing.Paper.Reserved.Data
open Finset Matrix Signing
open scoped Classical
variable {N n k b : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ D M : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows} {p : Data q r}

def normSq (s : MaxInput N n k ι) (j : Fin k) := (s.d.p*(s.target j)^2)⁻¹

structure NumLists (p : Data q r) (D M : ℝ) : Prop where
  recent : ∀ j ∈ o.recent, j ∈ s.q.ordinary →
    s.rows.c j = (M*Real.sqrt (o.uSq D j)) • p.Z 0 j
  dense : ∀ j ∈ o.B, j ∈ s.q.ordinary →
    ∃ a : ℝ, s.rows.c j = a • p.Z 2 j ∧ a^2 ≤ (M*eta N D)^2*(1/L N + normSq s j)

namespace Choice
variable (c : p.Choice)

def pairMoment (j : Fin k) := (p.Z 0 j ⬝ᵥ c.ζ)^2 + (p.Z 2 j ⬝ᵥ c.ζ)^2

theorem pairMoment_sum (U : Finset (Fin k)) :
    (∑ j ∈ U, c.pairMoment j) ≤ 415000*p.reserveFactor*c.signing.X := by
  let f (i : Fin 4) (j : Fin k) := (p.Z i j ⬝ᵥ c.ζ)^2
  have h₀ (i) : (∑ j ∈ U, f i j) ≤ ∑ j, f i j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h : (∑ i, ∑ j, f i j) ≤ 5*(83000*c.R.card) := c.bounds.normalized
  rw [Fin.sum_univ_four] at h
  simp only [pairMoment,sum_add_distrib]
  change (∑ j ∈ U, f 0 j)+(∑ j ∈ U, f 2 j) ≤ _
  have hn (i) : 0 ≤ ∑ j, f i j := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h,h₀ 0,h₀ 2,hn 1,hn 3,c.reserve_count]

theorem dense_sq (hl : p.NumLists D M) {j : Fin k}
    (hb : j ∈ o.B) (ho : j ∈ s.q.ordinary) :
    ((s.d.v j ⬝ᵥ c.ζ)/s.target j)^2 ≤
      M^2*(eta N D)^2*(1/L N + normSq s j)*(p.Z 2 j ⬝ᵥ c.ζ)^2 := by
  obtain ⟨a,ha,hb⟩ := hl.dense j hb ho
  have he : (s.d.v j ⬝ᵥ c.ζ)/s.target j = s.rows.c j ⬝ᵥ c.ζ := by
    simp only [MaxInput.rows,RowData.c,dotProduct,sum_div,div_mul_eq_mul_div]
  rw [he,ha,smul_dotProduct,smul_eq_mul,mul_pow,←mul_pow M]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

theorem dense_energy (hl : p.NumLists D M) {j : Fin k}
    (hb : j ∈ o.B) (ho : j ∈ s.q.ordinary) (hj : s.d.p*(s.target j)^2 ≤ L N) :
    s.d.p*(s.d.v j ⬝ᵥ c.ζ)^2 ≤ 2*M^2*(eta N D)^2*c.pairMoment j := by
  have ht : 0 < s.target j := (r.rows.ordinary_target ho).1
  have hp := s.d.p_pos
  have hL := o.lp
  let a := s.d.p*(s.target j)^2
  have ha : 0 < a := by unfold a; positivity
  have h₂ : a*(1/L N + normSq s j) ≤ 2 := by
    change a*(1/L N + a⁻¹) ≤ 2
    rw [mul_add,mul_inv_cancel₀ ha.ne',←mul_div_assoc,mul_one]
    linarith only [(div_le_one hL).mpr (show a ≤ L N from hj)]
  calc
    _ = a*((s.d.v j ⬝ᵥ c.ζ)/s.target j)^2 := by unfold a; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (c.dense_sq hl hb ho) ha.le
    _ = a*(1/L N + normSq s j)*(M^2*(eta N D)^2)*(p.Z 2 j ⬝ᵥ c.ζ)^2 := by ring
    _ ≤ 2*(M^2*(eta N D)^2)*c.pairMoment j :=
      mul_le_mul (mul_le_mul_of_nonneg_right h₂ (by positivity))
        (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem sparse_energy (hl : p.NumLists D M) {j : Fin k}
    (hr : j ∈ o.recent) (ho : j ∈ s.q.ordinary) (hj : j ∈ o.B → L N < s.d.p*(s.target j)^2) :
    ((s.d.v j ⬝ᵥ c.ζ)/s.target j)^2 ≤ 2*M^2*(eta N D)^2/L N*c.pairMoment j := by
  have hL := o.lp
  by_cases hb : j ∈ o.B
  · have hs : normSq s j ≤ 1/L N := by
      rw [normSq,←one_div]
      exact one_div_le_one_div_of_le hL (hj hb).le
    refine (c.dense_sq hl hb ho).trans ?_
    refine mul_le_mul ?_ (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _) (by positivity)
    have h₁ : 1/L N + normSq s j ≤ 2/L N := (add_le_add le_rfl hs).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ M^2*(eta N D)^2)).trans_eq
      (by ring)
  · have he : (s.d.v j ⬝ᵥ c.ζ)/s.target j = s.rows.c j ⬝ᵥ c.ζ := by
      simp only [MaxInput.rows,RowData.c,dotProduct,sum_div,div_mul_eq_mul_div]
    rw [he,hl.recent j hr ho,smul_dotProduct,smul_eq_mul,mul_pow,mul_pow,o.uSq_outside D hb,
      Real.sq_sqrt (sq_nonneg _),width,div_pow,Real.sq_sqrt hL.le]
    refine mul_le_mul ?_ (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) (by positivity)
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [mul_nonneg (sq_nonneg M) (sq_nonneg (eta N D))]) hL.le

def weight53 (p : Data q r) (M : ℝ) := 830000*M^2*p.reserveFactor

theorem weight53_nn (p : Data q r) (M : ℝ) : 0 ≤ weight53 p M := by
  unfold weight53 reserveFactor
  positivity

variable {P : Height.Params s.data} {d : LogData n k}
  {h : c.signing.Scales P d} {t : d.Test} {ht : t.Free c.signing.J}
  (x : Chosen h t ht)

theorem reserve_moment (hl : p.NumLists D M) :
    (∑ j ∈ x.reserveRows o, s.d.p*(x.reservePart c.ζ (x.reserveRows o) j)^2) ≤
      weight53 p M*(eta N D)^2*c.signing.X := by
  have hs (j : Fin k) (hj : j ∈ x.reserveRows o) :
      s.d.p*(x.reservePart c.ζ (x.reserveRows o) j)^2 ≤ 2*M^2*(eta N D)^2*c.pairMoment j := by
    rw [Chosen.reservePart,ite_eq_left hj]
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    obtain ⟨h₃,h₄⟩ := mem_inter.mp h₁
    exact c.dense_energy hl h₄ (x.exposed_ordinary h₃) h₂
  refine (sum_le_sum hs).trans ?_
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (c.pairMoment_sum _)
    (by positivity : 0 ≤ 2*M^2*(eta N D)^2)).trans_eq (by unfold weight53; ring)

theorem small_moment (hl : p.NumLists D M) (hf : c.signing.falls ⊆ o.recent) :
    x.smallReserved o c.ζ (x.reserveRows o) ≤
      weight53 p M*(eta N D)^2/(L N*P.θ)*c.signing.X := by
  have hθ := P.theta_pos
  have hL := o.lp
  have hs (j : Fin k) (hj : j ∈ x.exposed o \ x.reserveRows o) :
      ((s.d.v j ⬝ᵥ c.ζ)/s.target j)^2/P.θ ≤ 2*M^2*(eta N D)^2/(L N*P.θ)*c.pairMoment j := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
    have hr : j ∈ o.recent := by
      rcases mem_union.mp h₁ with hj|hj
      · exact hf (c.signing.passing_sub hj)
      · exact (mem_filter.mp (x.largeOthers_sub o hj)).1
    have hthin : j ∈ o.B → L N < s.d.p*(s.target j)^2 := fun hb =>
      lt_of_not_ge fun hz => h₂ (mem_filter.mpr ⟨mem_inter.mpr ⟨h₁,hb⟩,hz⟩)
    exact (div_le_div_of_nonneg_right (c.sparse_energy hl hr (x.exposed_ordinary h₁) hthin)
      hθ.le).trans_eq (by ring)
  refine (sum_le_sum hs).trans ?_
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (c.pairMoment_sum _)
    (by positivity : 0 ≤ 2*M^2*(eta N D)^2/(L N*P.θ))).trans_eq (by unfold weight53; ring)

end Choice
end Slicing.Paper.Reserved.Data
end
end

@[expose] public section

/-! # Section 10. The numerical contribution of all exposed numerators

The signs and the two reserved lists have already been chosen. Apply (3)
to the actual large tests and (60) to the passing falls, using the same
moment estimate (53) for both. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Signing Slicing.Frame LateSign
open scoped Classical
variable {N n k b : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ D M A δ W : ℝ} {J : Finset (Fin n)}
  {q : Reserved.System w o J C μ b} {r : Proposal s.q s.rows} {p : Reserved.Data q r}
  {P : Height.Params s.data} {d : LogData n k}

namespace Signing.Chosen
variable {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht)

def countLarge (_x : Chosen h t ht) :=
  r.C*s.q.B + 64*(r.C*r.multiplier*s.q.p)*t.N

theorem large_match {ζ : Fin n → ℝ}
    (hr : ∀ j ∈ o.Bplus ∩ s.nonfalls w, 1/4 < |(u.test64 t j).1| →
      |u.fallResidual ζ x.Y j| ≤ 3*tolerance N) :
    x.largeResidual o ζ ≤ x.countLarge*(3*tolerance N)^2/P.θ := by
  have hs (j : Fin k) (hj : j ∈ x.largeOthers o) :
      (u.fallResidual ζ x.Y j)^2/P.θ ≤ (3*tolerance N)^2/P.θ := by
    have hh := hr j (mem_inter.mpr ⟨x.largeOthers_sub o hj,x.largeOthers_nonfall hj⟩)
      (mem_filter.mp hj).2
    rw [←sq_abs]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hh 2) P.theta_pos.le
  refine (sum_le_sum hs).trans ?_
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (x.largeOthers_card o)
    (sq_nonneg _)) P.theta_pos.le

def payment65 (D A B : ℝ) :=
  T N^(1-varsigma N D)*u.X + 16*B*T N^(-2-varsigma N D)*
    (x.V + (A*w.V+x.countLarge)*(L N)^(-5/2:ℝ) + 4*L N/s.d.Γ*x.ratioMass) +
  128/r.c₁^2*(9*A^2*T N^(-2*varsigma N D)*s.d.a*w.V +
    x.countLarge*(3*tolerance N)^2/P.θ + B*(eta N D)^2/(L N*P.θ)*u.X)

end Signing.Chosen

namespace Reserved.Data.Choice
variable (c : p.Choice) {h : c.signing.Scales P d} {t : d.Test} {ht : t.Free c.signing.J}
  (x : Chosen h t ht) {z : c.signing.FallParts}

theorem paid65 (hl : p.NumLists D M) (ho : ∀ j ∈ o.B, j ∉ s.q.oldRows)
    (hW : W^2 ≤ 1) (hcol : s.rows.columns s.q.ordinary W)
    (hb : ∀ j ∈ x.reserveRows o, 1/2 ≤ ∑ i ∈ w.F₀, s.d.v j i^2)
    (hfall : c.signing.falls ⊆ o.recent) (hz : z.ζ = c.ζ)
    (hf : c.signing.FallBounds z o D A P.θ δ x.Y)
    (hr : ∀ j ∈ o.Bplus ∩ s.nonfalls w, 1/4 < |(c.signing.test64 t j).1| →
      |c.signing.fallResidual c.ζ x.Y j| ≤ 3*tolerance N) :
    x.reservedBound o (x.reservePart c.ζ (x.reserveRows o)) ≤
      x.payment65 D A (weight53 p M) := by
  have hw := weight53_nn p M
  have h₀ := x.reserved65 _ hw hf.hD (x.reserveRows_frozen ho) hb
    (fun i _ => x.reserveRows_columns hW hcol o i) (x.reserveRows_sub o)
    (fun j _ hj => ite_eq_right hj) (c.reserve_moment x hl)
  have h₁ := x.residual_sum hf (x.reserveRows o)
  rw [hz] at h₁
  have hL := o.lp
  have hT := o.tp
  have hc : ((x.reserveRows o).card:ℝ) ≤ A*w.V+x.countLarge := by
    rw [Chosen.countLarge,←add_assoc]
    exact x.reserveRows_card hf
  refine h₀.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hc (by positivity))) le_rfl) (by positivity)))
    (h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))))
  exact add_le_add (add_le_add le_rfl (x.large_match hr)) (c.small_moment x hl hfall)

theorem budget_payment (hl : p.NumLists D M) (ho : ∀ j ∈ o.B, j ∉ s.q.oldRows)
    (hW : W^2 ≤ 1) (hcol : s.rows.columns s.q.ordinary W)
    (hb : ∀ j ∈ x.reserveRows o, 1/2 ≤ ∑ i ∈ w.F₀, s.d.v j i^2)
    (hfall : c.signing.falls ⊆ o.recent) (hz : z.ζ = c.ζ)
    (hf : c.signing.FallBounds z o D A P.θ δ x.Y)
    (hr : ∀ j ∈ o.Bplus ∩ s.nonfalls w, 1/4 < |(c.signing.test64 t j).1| →
      |c.signing.fallResidual c.ζ x.Y j| ≤ 3*tolerance N)
    (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1) (a : ℕ) :
    x.budgetBound o c.Yb a D A + x.tangentRemainder ≤
      x.stripped o c.Yb a D A + x.payment65 D A (weight53 p M) +
        ∑ j, f₀ (x.input.quotient x.U j) := by
  exact (x.numerator_payment o c.Yb a D A _ hunit).trans
    (add_le_add (add_le_add le_rfl (c.paid65 x hl ho hW hcol hb hfall hz hf hr)) le_rfl)

theorem budget_outgoing (hl : p.NumLists D M) (ho : ∀ j ∈ o.B, j ∉ s.q.oldRows)
    (hW : W^2 ≤ 1) (hcol : s.rows.columns s.q.ordinary W)
    (hb : ∀ j ∈ x.reserveRows o, 1/2 ≤ ∑ i ∈ w.F₀, s.d.v j i^2)
    (hfall : c.signing.falls ⊆ o.recent) (hz : z.ζ = c.ζ)
    (hf : c.signing.FallBounds z o D A P.θ δ x.Y)
    (hr : ∀ j ∈ o.Bplus ∩ s.nonfalls w, 1/4 < |(c.signing.test64 t j).1| →
      |c.signing.fallResidual c.ζ x.Y j| ≤ 3*tolerance N)
    (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1) (a : ℕ) (ha : 1 ≤ a)
    {Z L₀ : ℝ} (hZ : x.input.ExitEstimate (Z - ∑ j, f₀ (x.input.quotient x.U j)))
    (hbudget : Z + x.stripped o c.Yb a D A + x.payment65 D A (weight53 p M) +
      d.Φ - x.tangentRemainder ≤ L₀) :
    ∃ (Z : ℝ) (a : ℕ), 1 ≤ a ∧ x.input.ExitEstimate Z ∧
      Z + x.budgetBound o c.Yb a D A + d.Φ ≤ L₀ := by
  exact ⟨_,a,ha,hZ,by
    linarith only [hbudget,c.budget_payment x hl ho hW hcol hb hfall hz hf hr hunit a]⟩

end Reserved.Data.Choice
end Slicing.Paper
end
end

@[expose] public section

/-! # Section 10. Scalar estimates in the last line of (65) -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Finset LateSign
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {D A θ : ℝ}

theorem fourth_le (ht : 100 ≤ T N) (hL : 0 < L N) : T N^4 ≤ L N := by
  have ht' : 0 < T N := by linarith
  have h := Real.pow_div_factorial_le_exp (T N) ht'.le 6
  rw [show Real.exp (T N) = L N by exact Real.exp_log hL] at h
  refine le_trans ?_ h
  norm_num [Nat.factorial]
  have h₂ : 720 ≤ T N^2 := le_trans (by norm_num : (720:ℝ) ≤ 100^2)
    (pow_le_pow_left₀ (by norm_num) ht _)
  linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ T N^4 by positivity)]

theorem tol_theta (ht : 100 ≤ T N) (hL : 1 ≤ L N) (ha : 0 ≤ A)
    (hi : θ⁻¹ ≤ A*L N*T N^2) :
    (3*tolerance N)^2/θ ≤ 9*A/L N^2 := by
  have hp := zero_lt_one.trans_le hL
  have h₂ : T N^2 ≤ L N^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    rw [←pow_mul]
    exact fourth_le ht hp
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left (hi.trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))) (sq_nonneg _)).trans ?_
  calc
    _ = 9*A*L N^((-9/5:ℝ)*(2:ℕ)+1+1/2) := by
      rw [Real.rpow_add hp,Real.rpow_add hp,Real.rpow_mul_natCast hp.le,
        Real.rpow_one,tolerance]
      ring
    _ ≤ 9*A*L N^(-(2:ℕ):ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by positivity)
    _ = _ := by rw [Real.rpow_neg hp.le,Real.rpow_natCast,div_eq_mul_inv]

theorem eta_theta (ht : 1 < T N) (hL : 0 < L N) (hD : 1 < D) (ha : 0 ≤ A)
    (hi : θ⁻¹ ≤ A*L N*T N^2) :
    (eta N D)^2/(L N*θ) ≤ A*T N^(1-varsigma N D) := by
  have hp := zero_lt_one.trans ht
  have hs := (varsigma_bounds ht hD).1
  rw [←div_div,div_eq_mul_inv _ θ]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hi
      (by positivity : 0 ≤ (eta N D)^2/L N)
    _ = A*T N^(-2*varsigma N D+1) := by
      rw [eta_eq ht hD, div_pow,one_pow,one_div,← Real.rpow_mul_natCast hp.le,
        ←Real.rpow_neg hp.le,show -2*varsigma N D+1 =
        -((1/2:ℝ)+varsigma N D)*(2:ℕ)+2 by push_cast; ring,
        neg_mul,Real.rpow_add hp,Real.rpow_ofNat]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith only [hs])) ha

theorem gamma_large (P : Height.Params s.data) (hR : 1/L N ≤ P.cR)
    (hΛ : L N^200 ≤ s.d.Λ) : L N^91 ≤ s.d.Γ := by
  have hl : 1 ≤ L N := s.q.hl
  have hp := zero_lt_one.trans_le hl
  have hΓ : 0 < s.d.Γ := P.Γ_pos
  have hz : P.cR*s.d.Λ^2 ≤ s.d.T^2*s.d.Γ := P.Γ_scaled
  rw [s.hT] at hz
  have ht : T N^2 ≤ L N :=
    (pow_le_pow_right₀ s.q.tg (by decide : 2 ≤ 3)).trans s.q.hcube
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ L N^399 := by rw [←pow_succ']; exact pow_le_pow_right₀ hl (by decide)
    _ = 1/L N*(L N^200)^2 := by rw [←pow_mul]; field_simp
    _ ≤ P.cR*s.d.Λ^2 := mul_le_mul hR (pow_le_pow_left₀ (by positivity) hΛ _)
      (sq_nonneg _) P.hR.le
    _ ≤ _ := hz.trans (mul_le_mul_of_nonneg_right ht hΓ.le)

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! # Section 10. Quantitative bounds for the entire numerator payment -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix Slicing.Frame Outgoing LateSign
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {p : u.FallParts} {D A B δ : ℝ}

def payment (o : OrderData N n k) (D A B : ℝ) :=
  T N^(1-varsigma N D)*u.X +
  16*B*(T N^(-2-varsigma N D)*x.V + (A*w.V+x.countLarge)/L N^2 +
    4*x.ratioMass/L N^90) +
  128/r.c₁^2*(9*A^2*(T N^(-2-varsigma N D)*s.W w o) +
    9*A*x.countLarge/L N^2 + B*A*T N^(1-varsigma N D)*u.X)

theorem countLarge_nn (o : OrderData N n k) : 0 ≤ x.countLarge :=
  (Nat.cast_nonneg _).trans (x.largeOthers_card o)

private theorem fall_weight (hf : u.FallBounds p o D A P.θ δ x.Y) :
    T N^(-2*varsigma N D)*(s.d.a*w.V) ≤ T N^(-2-varsigma N D)*s.W w o := by
  have ht := s.q.tp
  have hs := (varsigma_bounds (lt_of_lt_of_le (by norm_num) s.q.ht) hf.hD).1
  calc
    _ ≤ T N^(-varsigma N D)*(s.d.a*w.V) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le s.q.tg
        (by linarith only [hs])) (mul_nonneg x.input.ha.le hf.hV)
    _ = T N^(-2-varsigma N D)*(T N^2*(s.d.a*w.V)) := by
      rw [←mul_assoc (T N^(-2-varsigma N D)),←Real.rpow_natCast (T N) 2,← Real.rpow_add ht]
      push_cast
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hf.hW (by positivity)

private theorem high_weight (hD : 1 < D) (hΓ : L N^91 ≤ s.d.Γ) {a : ℝ} (ha : 0 ≤ a) :
    T N^(-2-varsigma N D)*(x.V + a*(L N)^(-5/2:ℝ) + 4*L N/s.d.Γ*x.ratioMass) ≤
      T N^(-2-varsigma N D)*x.V + a/L N^2 + 4*x.ratioMass/L N^90 := by
  have hs := (varsigma_bounds (lt_of_lt_of_le (by norm_num) s.q.ht) hD).1
  have hL := zero_lt_one.trans_le s.q.hl
  have h₁ : T N^(-2-varsigma N D) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos s.q.tg (by linarith only [hs])
  have h₂ : L N^(-5/2:ℝ) ≤ (L N^2)⁻¹ := by
    rw [←Real.rpow_natCast (L N) 2,←Real.rpow_neg hL.le]
    exact Real.rpow_le_rpow_of_exponent_le s.q.hl (by norm_num)
  rw [mul_add,mul_add]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · exact (mul_le_of_le_one_left (by positivity) h₁).trans
      ((mul_le_mul_of_nonneg_left h₂ ha).trans_eq (div_eq_mul_inv _ _).symm)
  · have hP : 0 < s.d.Γ := x.input.hΓ
    have hm := x.ratioMass_nn
    exact (mul_le_of_le_one_left (by positivity) h₁).trans
      ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
        (by positivity) hΓ) hm).trans_eq (by field_simp))

theorem payment65_le (hB : 0 ≤ B) (hΓ : L N^91 ≤ s.d.Γ)
    (hf : u.FallBounds p o D A P.θ δ x.Y) :
    x.payment65 D A B ≤ x.payment o D A B := by
  have ha := zero_le_one.trans hf.hA
  have hx : 0 ≤ u.X := Nat.cast_nonneg _
  have hc := x.countLarge_nn o
  have he := tol_theta s.q.ht s.q.hl ha hf.invθ
  have ht := eta_theta (lt_of_lt_of_le (by norm_num) s.q.ht) o.lp hf.hD ha hf.invθ
  have h₁ := x.high_weight hf.hD hΓ (add_nonneg (mul_nonneg ha hf.hV) hc)
  have h₂ := x.fall_weight hf
  unfold payment65 payment
  refine add_le_add (add_le_add le_rfl ?_) (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add ?_ ?_) ?_) (by positivity))
  · rw [mul_assoc (16*B)]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  · exact (show _ = 9*A^2*(T N^(-2*varsigma N D)*(s.d.a*w.V)) by ring).le.trans
      (mul_le_mul_of_nonneg_left h₂ (by positivity))
  · exact (show _ = x.countLarge*((3*tolerance N)^2/P.θ) by ring).le.trans
      ((mul_le_mul_of_nonneg_left he hc).trans_eq (by ring))
  · exact (show _ = B*((eta N D)^2/(L N*P.θ))*u.X by ring).le.trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hB) hx).trans_eq (by ring))

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # Section 11. The initial inactive steps and the mass on frozen rows

We keep the input sum on the entire frozen set. The displacement terms
are estimated on the complement of the exceptional set in (3). -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Slicing.Frame
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  {C μ : ℝ}

def MaxInput.frozenMass (s : MaxInput N n k ι) :=
  ∑ j ∈ s.d.frozenI, 1/(s.d.p*(s.d.ell j)^2)

namespace Signing.Chosen
variable (x : Chosen h t ht)

theorem tangentRemainder_nn : 0 ≤ x.tangentRemainder := by
  apply sum_nonneg
  intro j _
  refine le_min (f₀_nonneg ?_) (by norm_num)
  rw [x.quotient_eq]
  exact div_pos (u.Zin_pos t x.Y (x.input.base_psd.add x.input.free_psd) j) (x.optimal.l2_pos j)

theorem V_nonneg : 0 ≤ x.V :=
  sum_nonneg fun j _ => le_min zero_le_one (x.nu_nn j)

theorem ratioMass_bound (hr : s.q.Rows s.rows s.c₁ C μ) (hμ : 0 ≤ μ)
    (he : (s.d.E.card:ℝ) ≤ s.q.B) :
    x.ratioMass ≤ (1+C+3*C*μ)*(w.E+s.B' (x.input.D+x.input.Y) x.U) :=
  x.optimal.rho_bound hr hμ he

private theorem V_row (hr : s.q.Rows s.rows s.c₁ C μ) {j : Fin k}
    (hj : j ∈ s.d.frozenI) :
    min 1 (x.nu j) ≤ 3*(1/(s.d.p*(s.d.ell j)^2) +
      (s.d.v j ⬝ᵥ w.Dstar / s.d.ell j)^2 +
      (s.d.v j ⬝ᵥ (x.input.D+x.input.Y) / s.d.ell j)^2) := by
  rw [s.frozenI_eq] at hj
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp (mem_filter.mp hj).1
  have hl : 0 < |s.d.ell j| := (mul_pos hr.constants.1
    ((hr.eq1 i hi).positive j hj)).trans_le ((hr.eq1 i hi).gap _ hj)
  let q := min 1 (x.nu j)
  have hq : 0 ≤ q := le_min zero_le_one (x.nu_nn j)
  have hq' : q ≤ 1 := min_le_left _ _
  have hp := s.d.p_pos
  have hlen : 0 < x.input.l2 x.U j := x.optimal.l2_pos j
  have hm : q * (x.input.μ j)^2 ≤ 1/s.d.p := by
    calc
      _ ≤ x.nu j * x.input.l2 x.U j := mul_le_mul (min_le_right _ _)
        ((le_add_of_nonneg_right (sq_nonneg s.d.ε)).trans
          (le_add_of_nonneg_right (quad_nn x.optimal.psd (s.d.v j)))) (sq_nonneg _) (x.nu_nn j)
      _ = 1/s.d.p := by unfold nu; field_simp
  change q ≤ _
  rw [Height.Input.μ,w.g_eq] at hm
  let a := s.d.v j ⬝ᵥ w.Dstar
  let b := s.d.v j ⬝ᵥ (x.input.D+x.input.Y)
  have hs : (s.d.ell j)^2 ≤ 3*((s.d.ell j + a + b)^2 + a^2 + b^2) := by
    linarith only [sq_nonneg (s.d.ell j + a+b+a),sq_nonneg (s.d.ell j + a+b+b),sq_nonneg (a-b)]
  rw [div_mul_eq_div_div,div_pow,div_pow,←add_div,←add_div,←mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hl))).mpr
  change q*(s.d.ell j+a+b)^2 ≤ 1/s.d.p at hm
  change _ ≤ 3*(1/s.d.p+a^2+b^2)
  linarith only [mul_le_mul_of_nonneg_left hs hq,hm,
    mul_le_of_le_one_left (sq_nonneg a) hq',mul_le_of_le_one_left (sq_nonneg b) hq']

theorem V_bound (hr : s.q.Rows s.rows s.c₁ C μ) :
    x.V ≤ C*s.q.B + 3*s.frozenMass +
      3*C*μ*(w.E + s.d.p*(∑ i, ((x.input.D+x.input.Y) i)^2)) := by
  obtain ⟨Y,hY,hf⟩ := hr.eq3
  let J := s.d.frozenI \ Y
  have hs : J ⊆ s.d.frozenI := sdiff_subset
  have hu : s.d.frozenI \ J ⊆ Y := by
    intro j hj
    exact by_contradiction fun h => (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,h⟩)
  have hsub : J ⊆ s.q.ordinary \ Y := by
    unfold J
    rw [s.frozenI_eq]
    exact sdiff_subset_sdiff (filter_subset _ _) Subset.rfl
  have hz (z : Fin n → ℝ) :
      (∑ j ∈ J, (s.d.v j ⬝ᵥ z / s.d.ell j)^2) ≤ C*μ*s.q.p*∑ i, z i^2 := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => sq_nonneg _)).trans ?_
    simpa only [MaxInput.rows,div_mul_eq_mul_div,←Finset.sum_div,dotProduct] using hf z
  have he : (∑ j ∈ s.d.frozenI \ J, min 1 (x.nu j)) ≤ C*s.q.B := by
    calc
      _ ≤ ∑ _j ∈ s.d.frozenI \ J, (1:ℝ) := sum_le_sum fun j _ => min_le_left _ _
      _ = ((s.d.frozenI \ J).card:ℝ) := by simp
      _ ≤ (Y.card:ℝ) := by exact_mod_cast card_le_card hu
      _ ≤ _ := hY
  have hm : (∑ j ∈ J, 1/(s.d.p*(s.d.ell j)^2)) ≤ s.frozenMass :=
    sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by have := s.d.p_pos; positivity)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun j _ _ => le_min zero_le_one (x.nu_nn j))).trans ?_
  rw [←sum_sdiff hs]
  refine (add_le_add he (sum_le_sum (fun j hj => x.V_row hr (hs hj)))).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_add_distrib]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hm (hz w.Dstar)) (hz (x.input.D+x.input.Y))) (by norm_num))).trans_eq ?_
  rw [Move.E]
  change _ = C*s.q.B + 3*s.frozenMass +
    3*C*μ*(s.d.p*(∑ i, (w.Dstar i)^2) + s.d.p*(∑ i, ((x.input.D+x.input.Y) i)^2))
  rw [s.hp]
  ring

end Signing.Chosen
end Slicing.Paper
end
end

@[expose] public section

/-! # §5.1. The complete scalar remainder of (27) in phase two -/
noncomputable section
namespace Slicing.Paper.Height.Input
open Finset Matrix Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {x : Input w} {S : Cov n}

def exitZ (x : Input w) (S : Cov n) (γ EN EG low gap : ℝ) : ℝ :=
  γ/x.height + 3*EN - EG - s.d.a*s.d.p*S.trace +
  4096*s.q.B*(x.θ + 1/s.d.L^6) + s.B' (x.D+x.Y) S / s.d.L^9 +
  low - gap - x.derivative S

private theorem absorb {a p m D W T EN L : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/100) (hp : 0 < p) (_hm : 19/10 ≤ m) (hm' : m ≤ 2)
    (hd : 0 ≤ D) (ht : 0 ≤ T) (hen : 0 ≤ EN) (hl : 100 ≤ L)
    (hw : W ≤ 3/2*(m-1)*T + 40/p*EN) :
    (3/2+1/38)*a*p*(D+W) + m*p*T + m*EN + EN/L^9 ≤
      8/5*a*p*D + (1+2*a)*m*p*T - a*p*T + 3*EN := by
  have h₀ : 100 ≤ L^9 := hl.trans (le_self_pow₀ (by linarith only [hl]) (by norm_num))
  have h₁ := div_le_div_of_nonneg_left hen (by norm_num : (0:ℝ)<100) h₀
  have h₂ : p*W ≤ p*(3/2*(m-1)*T)+40*EN := by
    refine (mul_le_mul_of_nonneg_left hw hp.le).trans_eq ?_
    field_simp
  have hap : 0 ≤ a*p*T := by positivity
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ ha.le,
    mul_le_mul_of_nonneg_right ha' hen,mul_le_mul_of_nonneg_right hm' hen,
    mul_le_mul_of_nonneg_right hm' hap, hap, hen, show 0 ≤ a*p*D by positivity]

theorem Optimal.subtract_exit (h : x.Optimal S) {γ EN EG low gap W : ℝ}
    (hL : 100 ≤ s.d.L) (hen : 0 ≤ EN)
    (hw : W ≤ 3/2*(x.height-1)*S.trace + 40/s.d.p*EN)
    (he : s.d.Fx (w.Dstar+(x.D+x.Y)) S + EG - (s.B' (x.D+x.Y) S + EN)/s.d.L^9 ≤
      s.d.Fx w.Dstar 0 + w.Az (x.D+x.Y) +
      (3/2+1/38)*s.d.a*s.d.p*((∑ i, ((x.D+x.Y) i)^2)+W) +
      x.height*s.d.p*S.trace + x.height*EN + γ/x.height - gap -
      s.d.a*w.E/(40*x.height) - w.Pstar/4 +
      4096*s.q.B*(x.θ + 1/s.d.L^6) + low - s.Phi w.z - s.Pi w.z) :
    x.ExitEstimate (x.exitZ S γ EN EG low gap - ∑ j, f₀ (x.quotient S j)) := by
  have hm := x.height_bounds
  have h₁ := absorb x.ha x.ha' s.d.p_pos hm.1 hm.2.le
    (sum_nonneg (s := univ) (fun i _ => sq_nonneg ((x.D+x.Y) i))) h.psd.trace_nonneg hen hL hw
  have h₂ := h.comparison
  rw [x.opt_eq,x.opt_eq] at h₂
  rw [add_div] at he
  unfold ExitEstimate exitZ
  unfold price at h₂ ⊢
  simp only [show s.data.d.a = s.d.a from rfl,show s.data.d.p = s.d.p from rfl,
    show s.data.d.Fx = s.d.Fx from rfl] at h₁ h₂ ⊢
  linarith only [h₁,h₂,he]

end Slicing.Paper.Height.Input
end
end

@[expose] public section

/-! # Section 11. Scalar rates in the payment (65)

The activation switch is retained since the pre-activation bound
for V is needed only on the first 100 T late inputs. -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {C μ A F H D C₀ : ℝ}

def offRate (s : MaxInput N n k ι) (D F : ℝ) :=
  if s.active then 0 else 16*F*T N^(-2-varsigma N D)

theorem offRate_nn (s : MaxInput N n k ι) (D : ℝ) (hF : 0 ≤ F) :
    0 ≤ offRate s D F := by
  have ht := s.q.tp
  unfold offRate
  split <;> positivity

theorem V_rate (hr : s.q.Rows s.rows s.c₁ C μ) (hμ : 0 ≤ μ)
    (hF : 0 ≤ F) (hH : ¬s.active → s.frozenMass ≤ H*T N*s.q.B)
    (ha : s.active → 16*F*T N^(-2-varsigma N D) ≤ C₀*s.τ) :
    16*F*T N^(-2-varsigma N D)*x.V ≤ x.activeError C₀ +
      offRate s D F*((C+3*H*T N)*s.q.B +
        3*C*μ*(w.E + s.B' (x.input.D+x.input.Y) x.U)) := by
  by_cases hs : s.active
  · rw [offRate,ite_eq_left hs,zero_mul,add_zero,activeError,ite_eq_left hs]
    exact mul_le_mul_of_nonneg_right (ha hs) x.V_nonneg
  have ho := offRate_nn s D hF
  rw [offRate,ite_eq_right hs] at ho
  rw [offRate,ite_eq_right hs,activeError,ite_eq_right hs,zero_add]
  refine mul_le_mul_of_nonneg_left ((x.V_bound hr).trans ?_) ho
  have hC := hr.constants.2
  have hB : s.d.p*(∑ i, ((x.input.D+x.input.Y) i)^2) ≤
      s.B' (x.input.D+x.input.Y) x.U :=
    (le_add_of_nonneg_left s.q.bn).trans
      (le_add_of_nonneg_right (mul_nonneg s.d.p_pos.le x.optimal.psd.trace_nonneg))
  linarith only [hH hs,mul_le_mul_of_nonneg_left hB
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hC.le) hμ)]

def payB (r : Proposal s.q s.rows) (C H D A F : ℝ) :=
  offRate s D F * (C+3*H*T N) + (16*F+1152/r.c₁^2*A)*r.C/L N^2

def payR (s : MaxInput N n k ι) (C μ D F : ℝ) :=
  offRate s D F*(3*C*μ) + 64*F*(1+C+3*C*μ)/L N^90

def payN (r : Proposal s.q s.rows) (A F : ℝ) :=
  (16*F+1152/r.c₁^2*A)*64*r.C*r.multiplier/L N^2

theorem payR_nn (s : MaxInput N n k ι) {C μ D F : ℝ} (hC : 0 ≤ C)
    (hμ : 0 ≤ μ) (hF : 0 ≤ F) : 0 ≤ payR s C μ D F := by
  have := offRate_nn s D hF
  unfold payR
  positivity

set_option maxHeartbeats 1800000 in
theorem payment_rate (hr : s.q.Rows s.rows s.c₁ C μ) (hμ : 0 ≤ μ)
    (he : (s.d.E.card:ℝ) ≤ s.q.B) (hF : 0 ≤ F)
    (hH : ¬s.active → s.frozenMass ≤ H*T N*s.q.B)
    (ha : s.active → 16*F*T N^(-2-varsigma N D) ≤ C₀*s.τ) (o : OrderData N n k)
    (A : ℝ) :
    x.payment o D A F ≤ x.activeError C₀ +
      payR s C μ D F*(w.E + s.B' (x.input.D+x.input.Y) x.U) +
      payB r C H D A F*s.q.B + 16*F*A/L N^2 * w.V +
      payN r A F*(s.d.p*t.N) +
      (1+128/r.c₁^2*F*A)*T N^(1-varsigma N D)*u.X +
      1152/r.c₁^2*A^2*(T N^(-2-varsigma N D)*s.W w o) := by
  have hv := x.V_rate hr hμ hF hH ha
  have hm := mul_le_mul_of_nonneg_left (x.ratioMass_bound hr hμ he)
    (by positivity : 0 ≤ 64*F/L N^90)
  rw [payment,countLarge,payB,payN,payR,←s.hp]
  simp only [div_eq_mul_inv] at hv hm ⊢
  linarith only [hv,hm]

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11. Absorbing the jump and derivative terms in (27), (67), (71) -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {C μ A F H D C₀ : ℝ}

theorem height_gamma (hg : s.gamma ≤ s.q.B) :
    s.gamma/x.input.height ≤ s.gamma/2 + 3*s.d.a*s.q.B := by
  have hh := x.input.height_bounds.1
  have hp : 0 < x.input.height := lt_of_lt_of_le (by norm_num) hh
  have ha : 0 < s.d.a := x.input.ha
  have hb := mul_nonneg ha.le s.q.bn
  apply (div_le_iff₀ hp).mpr
  have h₁ := mul_le_mul_of_nonneg_left hh hb
  rw [show x.input.height = 2*(1-5*s.d.a) from rfl] at h₁ ⊢
  linarith only [h₁,mul_le_mul_of_nonneg_left hg ha.le,hb]

theorem active_add (F G : ℝ) : x.activeError (F+G) = x.activeError F + x.activeError G := by
  unfold activeError
  split <;> ring

theorem active_mono {F G : ℝ} (hle : F ≤ G) :
    x.activeError F ≤ x.activeError G := by
  unfold activeError
  split
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle s.ht) x.V_nonneg
  exact le_rfl

theorem radial_saving (hL : 100 ≤ s.d.L) :
    4096*s.q.B*(x.input.θ+1/s.d.L^6) ≤ 2*s.d.a*s.q.B ∧
    s.B' (x.input.D+x.input.Y) x.U/s.d.L^9 ≤
      s.d.a/10000*s.B' (x.input.D+x.input.Y) x.U := by
  have hp := zero_lt_one.trans_le s.d.L_ge
  have hs : 1/s.d.L^6 ≤ s.d.a/10000 := by
    have hz : 10000 ≤ s.d.L^5 :=
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 2)).trans
        (pow_le_pow_right₀ s.d.L_ge (by decide))
    refine le_trans (b:=1/s.d.L/10000) ?_ (by have := h.lower; linarith only [this])
    field_simp
    exact hz
  have hu : 1/s.d.L^9 ≤ s.d.a/10000 :=
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ s.d.L_ge (by decide))).trans hs
  constructor
  · have he : x.input.θ ≤ s.d.a/10000 := h.theta
    have ha : 0 < s.d.a := x.input.ha
    linarith only [mul_le_mul_of_nonneg_right he s.q.bn,mul_le_mul_of_nonneg_right hs s.q.bn,
      mul_nonneg ha.le s.q.bn]
  · have hw : 0 ≤ s.B' (x.input.D+x.input.Y) x.U := s.q.bn.trans x.optimal.B'_ge
    simpa only [div_mul_eq_mul_div,one_mul] using mul_le_mul_of_nonneg_right hu hw

def margin (EG gap : ℝ) :=
  gap + EG/4 + x.input.derivative x.U/2 + s.d.a*s.d.p*x.U.trace/2 + x.tangentRemainder

theorem margin_nn {EG gap : ℝ} (he : 0 ≤ EG) (hg : 0 ≤ gap) : 0 ≤ x.margin EG gap := by
  have h₁ : 0 ≤ x.input.derivative x.U := x.optimal.derivative_nn
  have h₂ := x.tangentRemainder_nn
  have h₃ := x.optimal.psd.trace_nonneg
  have h₄ : 0 < s.d.a := x.input.ha
  have h₅ := s.d.p_pos
  unfold margin
  positivity

theorem exit_rate {EN EG low gap : ℝ} (hg : s.gamma ≤ s.q.B)
    (hL : 100 ≤ s.d.L) (hn : 0 ≤ EN) (hG : 5*EN ≤ EG)
    (hlo : low ≤ x.activeError C₀ +
      1/10000*((w.E+s.B' (x.input.D+x.input.Y) x.U)/s.d.L + EG + EN) +
      1/10000*(s.d.a*(w.E+s.B' (x.input.D+x.input.Y) x.U) +
        x.input.derivative x.U + EG + EN)) :
    x.input.exitZ x.U s.gamma EN EG low gap + x.margin EG gap - x.tangentRemainder ≤
      s.gamma/2 + 5*s.d.a*s.q.B + x.activeError C₀ +
      3*s.d.a/10000*(w.E+s.B' (x.input.D+x.input.Y) x.U) -
      s.d.a*s.d.p*x.U.trace/2 := by
  have hh := mul_le_mul_of_nonneg_right h.lower
    (add_nonneg w.energy_nn (s.q.bn.trans x.optimal.B'_ge))
  rw [div_mul_eq_mul_div,one_mul] at hh
  have ha : 0 < s.d.a := x.input.ha
  obtain ⟨h₁,h₂⟩ := x.radial_saving hL
  rw [Height.Input.exitZ,margin]
  have hd : 0 ≤ x.input.derivative x.U := x.optimal.derivative_nn
  change (w.E+s.B' (x.input.D+x.input.Y) x.U)/s.d.L ≤ s.d.a*(w.E+s.B' (x.input.D+x.input.Y) x.U) at hh
  linarith only [h₁,h₂,hh,hn,hG,hlo,x.height_gamma hg,hd,
    mul_nonneg ha.le w.energy_nn]

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11. Eliminating the optimizer trace and the two test-dependent energies -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {C μ A F H D C₀ : ℝ}

theorem B'_bound {Y : ℝ}
    (hy : s.d.a*s.d.p*(∑ i, (x.Y i)^2) ≤ Y) :
    s.d.a*s.B' (x.input.D+x.input.Y) x.U ≤
      s.d.a*s.q.B + 2*(s.d.a*s.d.p*t.N) + 17*Y + s.d.a*s.d.p*x.U.trace := by
  have ha : 0 < s.d.a := x.input.ha
  have hp := mul_pos ha s.d.p_pos
  have hu : (∑ i, ((x.input.D+x.input.Y) i)^2) ≤ 2*t.N + 17*(∑ i, (x.Y i)^2) := by
    refine x.input.split_norm.trans ?_
    change 17/16*(∑ i, (t.D i)^2) + 17*(∑ i, (x.Y i)^2) ≤ _
    linarith only [t.norm_le,t.nn]
  rw [MaxInput.B']
  linarith only [mul_le_mul_of_nonneg_left hu hp.le,hy]

def coeffX (r : Proposal s.q s.rows) (D A F : ℝ) :=
  (1+128/r.c₁^2*F*A)*T N^(-varsigma N D)

def coeffW (r : Proposal s.q s.rows) (A : ℝ) := 1152/r.c₁^2*A^2

structure PayRates (r : Proposal s.q s.rows) (C μ D H A F C₁ : ℝ) : Prop where
  active : s.active → 16*F*T N^(-2-varsigma N D) ≤ C₁*s.τ
  rb : payB r C H D A F ≤ s.d.a
  rr : payR s C μ D F ≤ s.d.a/10000
  rn : payN r A F ≤ s.d.a/10000
  rv : 16*F*A/L N^2 ≤ s.d.a/10000

set_option maxHeartbeats 2000000 in
theorem pay_absorb {C₁ C₂ Y EN EG low gap : ℝ}
    (hr : s.q.Rows s.rows s.c₁ C μ) (hμ : 0 ≤ μ) (hcp : 0 ≤ s.cp)
    (he : (s.d.E.card:ℝ) ≤ s.q.B) (hF : 0 ≤ F)
    (hH : ¬s.active → s.frozenMass ≤ H*T N*s.q.B)
    (c : PayRates r C μ D H A F C₁) (hs : C₁+C₂ ≤ C₀) (o : OrderData N n k)
    (hy : s.d.a*s.d.p*(∑ i, (x.Y i)^2) ≤ Y)
    (hg : s.gamma ≤ s.q.B) (hL : 100 ≤ s.d.L)
    (hn : 0 ≤ EN) (hG : 5*EN ≤ EG)
    (hlo : low ≤ x.activeError C₂ +
      1/10000*((w.E+s.B' (x.input.D+x.input.Y) x.U)/s.d.L + EG + EN) +
      1/10000*(s.d.a*(w.E+s.B' (x.input.D+x.input.Y) x.U) +
        x.input.derivative x.U + EG + EN)) :
    x.input.exitZ x.U s.gamma EN EG low gap + x.payment o D A F +
      x.margin EG gap - x.tangentRemainder ≤
      s.gamma/2 + 7*s.d.a*s.q.B + x.activeError C₀ + w.stepTerms/1000 +
      s.d.a*s.d.p*t.N/1000 + Y/100 +
      coeffX r D A F*T N*u.X + coeffW r A*(T N^(-2-varsigma N D)*s.W w o) := by
  have ha : 0 < s.d.a := x.input.ha
  have ht := s.q.tp
  have hp := s.d.p_pos
  have hb := s.q.bn
  have hN := t.nn
  have htr := x.optimal.psd.trace_nonneg
  have hi : 0 ≤ s.B' (x.input.D+x.input.Y) x.U := hb.trans x.optimal.B'_ge
  have hv : 0 ≤ w.V := add_nonneg (add_nonneg hb w.energy_nn) (div_nonneg w.star_nn ha.le)
  have h₀ := x.exit_rate (gap:=gap) hg hL hn hG hlo
  have h₁ := x.payment_rate hr hμ he hF hH c.active o A
  have h₂ := x.active_mono hs
  rw [x.active_add] at h₂
  have h₃ := mul_le_mul_of_nonneg_right c.rr (add_nonneg w.energy_nn hi)
  have h₄ := mul_le_mul_of_nonneg_right c.rb hb
  have h₅ := mul_le_mul_of_nonneg_right c.rn (mul_nonneg hp.le hN)
  have h₆ := mul_le_mul_of_nonneg_right c.rv hv
  have h₇ := x.B'_bound hy
  have h₈ := s.aV w ha
  have h₉ : 0 ≤ Y := le_trans (by positivity) hy
  have hX : T N^(1-varsigma N D) = T N^(-varsigma N D)*T N := by
    rw [sub_eq_neg_add,Real.rpow_add ht,Real.rpow_one]
  rw [hX] at h₁
  rw [coeffX,coeffW,Move.stepTerms]
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,s.Phi_nn w.z,s.Pi_nn ha.le hcp w.z,
    w.star_nn, mul_nonneg ha.le w.energy_nn, mul_nonneg ha.le hb,
    mul_nonneg (mul_pos ha hp).le hN,mul_nonneg (mul_pos ha hp).le htr]

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # §11. The scalar inequalities for (65) hold beyond a fixed threshold in slack -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {C μ D H A F C₁ X : ℝ}

/-- Independent of the stage, the signs and the exit test. -/
def payThreshold (C c μ C' μ' H A F : ℝ) :=
  max (16*F) (max (32*F*(C+3*H))
    (max (960000*F*C*μ)
    (max (10000*(16*F+1152/c^2*A)*64*C'*(1+|μ'|))
    (max (1280000*F*(1+C+3*C*μ)) (160000*F*A)))))

theorem discount (ht : 1 < T N) (hD : 1 < D)
    (hx : X ≤ slack N D) : X*T N^(-2-varsigma N D) ≤ 1/T N^2 := by
  have hp := zero_lt_one.trans ht
  have hs := zero_lt_one.trans (slack_gt_one ht hD)
  rw [show (-2-varsigma N D) = -(2+varsigma N D) by ring,
    Real.rpow_neg hp.le,Real.rpow_add hp,Real.rpow_ofNat,rpow_varsigma ht hD,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans_eq (by ring)

theorem slab (ht : 1 < T N) (hL : T N ≤ L N)
    {X a : ℝ} (hx : X ≤ slack N D) (ha : 1/L N ≤ a) :
    X/L N^2 ≤ a := by
  have hl := (zero_lt_one.trans ht).trans_le hL
  have hh : slack N D ≤ L N := (min_le_right _ _).trans
    ((Real.rpow_le_self_of_one_le ht.le (by norm_num)).trans hL)
  exact (div_le_div_of_nonneg_right (hx.trans hh) (sq_nonneg _)).trans
    ((show L N/L N^2 = 1/L N by field_simp).le.trans ha)

theorem pay_of_threshold (hC : 0 ≤ C) (hμ : 0 ≤ μ)
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hD : 1 < D)
    (ha : 1/L N ≤ s.d.a) (hoff : ¬s.active → s.d.a = 1/T N)
    (hτ : 1/T N^2 ≤ C₁*s.τ)
    (hs : payThreshold C r.c₁ μ r.C r.multiplier H A F ≤ slack N D) :
    PayRates r C μ D H A F C₁ := by
  have hp := s.q.tp
  have ht : 1 < T N := by linarith only [s.q.ht]
  have hl := zero_lt_one.trans_le s.q.hl
  have hl' : T N ≤ L N := Real.log_le_self hl.le
  have hrc := r.rows.constants.2
  have hA' := (one_div_nonneg.mpr hl.le).trans ha
  simp only [payThreshold,max_le_iff] at hs
  obtain ⟨hf,hb,hr,hn,hr',hv⟩ := hs
  have he : 10000*(16*F+1152/r.c₁^2*A)*64*r.C*(1+|r.multiplier|)/L N^2 ≤ s.d.a :=
    slab ht hl' hn ha
  have hh : 0 ≤ (16*F+1152/r.c₁^2*A)*r.C/L N^2 := by positivity
  have hc : 10000*((16*F+1152/r.c₁^2*A)*64*r.C/L N^2) ≤ s.d.a :=
    (show _ ≤ _ from (le_mul_of_one_le_right (show 0 ≤ 10000*((16*F+1152/r.c₁^2*A)*64*r.C/L N^2)
      by positivity) (le_add_of_nonneg_right (abs_nonneg r.multiplier) : 1 ≤ 1+|r.multiplier|))).trans
      ((le_of_eq (by ring)).trans he)
  have hb' : 2*(offRate s D F*(C+3*H*T N)) ≤ s.d.a := by
    by_cases hx : s.active
    · rw [offRate,ite_eq_left hx,zero_mul,mul_zero]
      exact hA'
    rw [offRate,ite_eq_right hx,hoff hx]
    have h₀ := mul_le_mul_of_nonneg_right (discount ht hD hb) hp.le
    have h₁ : C+3*H*T N ≤ (C+3*H)*T N := by
      linarith only [le_mul_of_one_le_right hC ht.le]
    have h₂ := mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ 16*F*T N^(-2-varsigma N D) by positivity)
    rw [show 1/T N^2*T N = 1/T N by field_simp] at h₀
    linarith only [h₀,h₂]
  have hr₀ : 20000*(offRate s D F*(3*C*μ)) ≤ s.d.a := by
    by_cases hx : s.active
    · rw [offRate,ite_eq_left hx,zero_mul,mul_zero]
      exact hA'
    rw [offRate,ite_eq_right hx,hoff hx]
    have h₀ := (discount ht hD hr).trans
      (one_div_le_one_div_of_le hp (le_self_pow₀ ht.le (by decide)))
    linarith only [h₀]
  have hr₁ := (div_le_div_of_nonneg_left (show 0 ≤ 1280000*F*(1+C+3*C*μ) by positivity)
    (show 0 < L N^2 by positivity)
    (pow_le_pow_right₀ s.q.hl (by decide : 2 ≤ 90))).trans (slab ht hl' hr' ha)
  refine ⟨fun _ => (discount ht hD hf).trans hτ,?_,?_,?_,?_⟩
  · unfold payB
    simp only [div_eq_mul_inv] at hc hh hb' ⊢
    linarith only [hc,hh,hb']
  · unfold payR
    simp only [div_eq_mul_inv] at hr₀ hr₁ ⊢
    linarith only [hr₀,hr₁]
  · unfold payN
    have h₀ := mul_le_mul_of_nonneg_left (show r.multiplier ≤ 1+|r.multiplier| from
      (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
      (show 0 ≤ 10000*(16*F+1152/r.c₁^2*A)*64*r.C/L N^2 by positivity)
    simp only [div_eq_mul_inv] at he h₀ ⊢
    linarith only [he,h₀]
  · have h₀ := slab ht hl' hv ha
    simp only [div_eq_mul_inv] at h₀ ⊢
    linarith only [h₀]

end Slicing.Paper.Signing.Chosen
end
end
