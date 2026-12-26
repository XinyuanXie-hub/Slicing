module

public import Slicing.PaperMultiplier
public import Slicing.FrameBlock
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! # §5, (20). Covariance optimization

The derivative at S is represented by the concrete matrix F. Testing
the multiplier bound on rank-one matrices gives the Loewner inequality.
For an additional family of diagonal constraints after the map Q, the
dual matrix acquires the summand Qᵀ diag(ν) Q.
-/
noncomputable section
namespace Slicing.Paper.Covariance
open Slicing.Frame Matrix Finset MeasureTheory
open scoped MatrixOrder
variable {n m k : ℕ} {S T : Cov n} {d : Fin n → ℝ} {a : Fin k → ℝ}
    {u : Fin k → Fin n → ℝ} {ω : ℝ} {Q : Matrix (Fin m) (Fin n) ℝ} {e : Fin m → ℝ}

def F (u : Fin k → Fin n → ℝ) (a : Fin k → ℝ) (S : Cov n) : Cov n :=
  ∑ j, (a j + quad S (u j))⁻¹ • vecMulVec (u j) (u j)

theorem F_psd (ha : ∀ j, 0 < a j) (hs : S.PosSemidef) (u : Fin k → Fin n → ℝ) :
    (F u a S).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun j _ => PosSemidef.smul ?_
    (inv_nonneg.mpr (add_nonneg (ha j).le (quad_nn hs _)))
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (u j)

theorem trace_F (u : Fin k → Fin n → ℝ) (a : Fin k → ℝ) (S T : Cov n) :
    (F u a S * T).trace = pairing u a S T := by
  rw [F,Matrix.sum_mul,trace_sum,pairing]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm,mul_vecMulVec,
    trace_vecMulVec,dotProduct_comm,inv_mul_eq_div]
  rfl

theorem trace_rank (M : Cov n) (v : Fin n → ℝ) :
    (M * vecMulVec v v).trace = quad M v := by
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  rfl

theorem quad_F (u : Fin k → Fin n → ℝ) (a : Fin k → ℝ) (S : Cov n) (x : Fin n → ℝ) :
    quad (F u a S) x = ∑ j, (u j ⬝ᵥ x)^2/(a j + quad S (u j)) := by
  rw [← trace_rank,trace_F,pairing]
  refine sum_congr rfl fun j _ => ?_
  rw [quad,vecMulVec_mulVec,dotProduct_smul,dotProduct_comm x,sq]
  rfl

theorem order_of_trace {G H : Cov n} (hg : G.IsHermitian) (hh : H.IsHermitian)
    (ht : ∀ T : Cov n, T.PosSemidef → (G*T).trace ≤ (H*T).trace) : G ≤ H := by
  refine Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg (hh.sub hg) fun x => ?_)
  have hr : (vecMulVec x x).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star x
  have h := ht _ hr
  rw [trace_rank,trace_rank] at h
  rw [star_trivial,sub_mulVec,dotProduct_sub]
  exact sub_nonneg.mpr h

theorem trace_price (ω : ℝ) (μ : Fin n → ℝ) (T : Cov n) :
    ((ω • (1 : Cov n) + diagonal μ)*T).trace = ω*T.trace + ∑ i, μ i*T i i := by
  rw [Matrix.add_mul,Matrix.smul_mul,one_mul,trace_add,trace_smul,smul_eq_mul]
  simp only [Matrix.trace,diag_apply,diagonal_mul]

theorem price_hermitian (ω : ℝ) (μ : Fin n → ℝ) :
    (ω • (1 : Cov n) + diagonal μ).IsHermitian :=
  (isHermitian_one.smul (show IsSelfAdjoint ω from star_trivial ω)).add (isHermitian_diagonal μ)

def slope (G : Cov n) (ω : ℝ) : Cov n →ₗ[ℝ] ℝ where
  toFun T := (G*T).trace - ω*T.trace
  map_add' X Y := by rw [Matrix.mul_add,trace_add,trace_add]; ring
  map_smul' c X := by
    simp only [Matrix.mul_smul,trace_smul,smul_eq_mul,RingHom.id_apply]
    ring

def feasibleTwo (d : Fin n → ℝ) (Q : Matrix (Fin m) (Fin n) ℝ) (e : Fin m → ℝ)
    (T : Cov n) := feasible d T ∧ ∀ j, quad T (Q j) ≤ e j

def readings (Q : Matrix (Fin m) (Fin n) ℝ) : Cov n →ₗ[ℝ] (Fin (n+m) → ℝ) where
  toFun T := Fin.append (fun i => T i i) (fun j => quad T (Q j))
  map_add' X Y := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun j => ?_) l <;>
      simp [quad,add_mulVec,dotProduct_add]
  map_smul' c X := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun j => ?_) l <;>
      simp [quad,smul_mulVec,dotProduct_smul]

theorem pulled_diag (Q : Matrix (Fin m) (Fin n) ℝ) (T : Cov n) (j : Fin m) :
    (Q*T*Qᵀ) j j = quad T (Q j) := by
  rw [quad,dotProduct_mulVec]
  rfl

theorem trace_pull (Q : Matrix (Fin m) (Fin n) ℝ) (ν : Fin m → ℝ) (T : Cov n) :
    (Qᵀ * diagonal ν * Q * T).trace = ∑ j, ν j * quad T (Q j) := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
  simp only [Matrix.trace,diag_apply,diagonal_mul,pulled_diag]

theorem pull_hermitian (Q : Matrix (Fin m) (Fin n) ℝ) (ν : Fin m → ℝ) :
    (Qᵀ * diagonal ν * Q).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    isHermitian_conjTranspose_mul_mul Q (isHermitian_diagonal ν)

theorem segment_two (hs : feasibleTwo d Q e S) (ht : feasibleTwo d Q e T)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : feasibleTwo d Q e ((1-t) • S + t • T) := by
  refine ⟨Frame.segment hs.1 ht.1 h0 h1,fun j => ?_⟩
  rw [quad,add_mulVec,dotProduct_add,smul_mulVec,smul_mulVec,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul]
  change (1-t)*quad S (Q j) + t*quad T (Q j) ≤ e j
  linarith only [mul_le_mul_of_nonneg_left (hs.2 j) (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left (ht.2 j) h0]


theorem eq20 (ha : ∀ j, 0 < a j) (hd : ∀ i, 0 < d i) (hs : feasible d S)
    (hmax : ∀ T, feasible d T → objective u a ω T ≤ objective u a ω S) :
    ∃ μ : Fin n → ℝ, (∀ i, 0 ≤ μ i) ∧ F u a S ≤ ω • (1 : Cov n) + diagonal μ ∧
      ω*S.trace + (∑ i, μ i*d i) = (F u a S * S).trace := by
  obtain ⟨μ,hm,he,h⟩ := multiplier_eq (diagLinearMap (Fin n) ℝ ℝ) (slope (F u a S) ω)
    hd hs.1 hs.2 (by
      intro T ht hc
      change (F u a S*T).trace - ω*T.trace ≤ (F u a S*S).trace - ω*S.trace
      rw [trace_F,trace_F]
      exact Frame.support ha hs hmax ⟨ht,hc⟩)
  refine ⟨μ,hm,order_of_trace (F_psd ha hs.1 u).isHermitian (price_hermitian ω μ) ?_,?_⟩
  · intro T ht
    rw [trace_price]
    exact sub_le_iff_le_add'.mp (h T ht)
  · exact (eq_sub_iff_add_eq'.mp he)

/-- Convert the two finite sets of cap constraints into one vector. -/
theorem readings_le (Q : Matrix (Fin m) (Fin n) ℝ) (T : Cov n) :
    (∀ l, readings Q T l ≤ Fin.append d e l) ↔
      (∀ i, T i i ≤ d i) ∧ (∀ j, quad T (Q j) ≤ e j) := by
  constructor
  · intro h
    exact ⟨fun i => by simpa [readings] using h (i.castAdd m),
      fun j => by simpa [readings] using h (j.natAdd n)⟩
  · rintro ⟨h,h'⟩ l
    refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · simpa [readings] using h i
    · simpa [readings] using h' j


theorem eq20_two (ha : ∀ j, 0 < a j) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hs : feasibleTwo d Q e S)
    (hmax : ∀ T, feasibleTwo d Q e T → objective u a ω T ≤ objective u a ω S) :
    ∃ (μ : Fin n → ℝ) (ν : Fin m → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ ν j) ∧
      F u a S ≤ ω • (1 : Cov n) + diagonal μ + Qᵀ * diagonal ν * Q ∧
      ω*S.trace + (∑ i, μ i*d i) + (∑ j, ν j*e j) = (F u a S * S).trace := by
  have hb (l : Fin (n+m)) : 0 < Fin.append d e l := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · simpa using hd i
    · simpa using he j
  obtain ⟨p,hp,heq,h⟩ := multiplier_eq (readings Q) (slope (F u a S) ω) hb hs.1.1
    ((readings_le Q S).mpr ⟨hs.1.2,hs.2⟩) (by
      intro T ht hc
      obtain ⟨hc,hc'⟩ := (readings_le Q T).mp hc
      have ht' : feasibleTwo d Q e T := ⟨⟨ht,hc⟩,hc'⟩
      change (F u a S*T).trace - ω*T.trace ≤ (F u a S*S).trace - ω*S.trace
      rw [trace_F,trace_F]
      exact Frame.support_segment ha hs.1.1 fun _ h0 h1 => hmax _ (segment_two hs ht' h0 h1))
  let μ := fun i : Fin n => p (i.castAdd m)
  let ν := fun j : Fin m => p (j.natAdd n)
  refine ⟨μ,ν,fun _ => hp _,fun _ => hp _,order_of_trace (F_psd ha hs.1.1 u).isHermitian
    ((price_hermitian ω μ).add (pull_hermitian Q ν)) ?_,?_⟩
  · intro T ht
    rw [Matrix.add_mul,trace_add,trace_price,trace_pull,add_assoc]
    specialize h T ht
    rw [Fin.sum_univ_add] at h
    simp only [readings,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,Fin.append_right] at h
    exact sub_le_iff_le_add'.mp h
  · rw [Fin.sum_univ_add] at heq
    simp only [Fin.append_left,Fin.append_right] at heq
    rw [add_assoc]
    exact eq_sub_iff_add_eq'.mp heq


theorem quad_price (ω : ℝ) (μ : Fin n → ℝ) (v : Fin n → ℝ) :
    quad (ω • (1 : Cov n) + diagonal μ) v = ∑ i, (ω + μ i)*v i^2 := by
  rw [← trace_rank,trace_price,trace_vecMulVec,dotProduct,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [vecMulVec_apply,sq,add_mul]

theorem quad_pull (Q : Matrix (Fin m) (Fin n) ℝ) (ν : Fin m → ℝ) (v : Fin n → ℝ) :
    quad (Qᵀ * diagonal ν * Q) v = ∑ i, ν i*((Q i) ⬝ᵥ v)^2 := by
  rw [← trace_rank,trace_pull]
  refine sum_congr rfl fun j _ => ?_
  rw [quad,vecMulVec_mulVec,dotProduct_smul,dotProduct_comm v,sq]
  rfl

theorem quad_le {G H : Cov n} (h : G ≤ H) (v : Fin n → ℝ) : quad G v ≤ quad H v := by
  have hq := quad_nn (Matrix.le_iff.mp h) v
  rw [quad,sub_mulVec,dotProduct_sub] at hq
  exact sub_nonneg.mp hq

section Random
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin n → ℝ} {δ : ℝ}

theorem weighted_moment {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hi : ∀ i, Integrable (fun b => Z b i ^ 2) P)
    (hz : ∀ i, (∫ b, Z b i ^ 2 ∂P) ≤ δ*d i) :
    Integrable (fun b => ∑ i, r i * Z b i ^ 2) P ∧
    (∫ b, ∑ i, r i * Z b i ^ 2 ∂P) ≤ δ*(∑ i, r i*d i) := by
  have hi' (i : Fin n) : Integrable (fun b => r i*Z b i^2) P :=
    (hi i).const_mul _
  refine ⟨integrable_finsetSum _ fun i _ => hi' i,?_⟩
  rw [integral_finsetSum _ (fun i _ => hi' i),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_const_mul,mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left (hz i) (hr i)

theorem price_moment {μ : Fin n → ℝ} (hω : 0 ≤ ω) (hm : ∀ i, 0 ≤ μ i)
    (hs : feasible d S) (hδ : 0 ≤ δ) (hi : ∀ i, Integrable (fun b => Z b i ^ 2) P)
    (hz : ∀ i, (∫ b, Z b i ^ 2 ∂P) ≤ δ*S i i) :
    Integrable (fun b => quad (ω • (1 : Cov n) + diagonal μ) (Z b)) P ∧
    (∫ b, quad (ω • (1 : Cov n) + diagonal μ) (Z b) ∂P) ≤
      δ*(ω*S.trace + (∑ i, μ i*d i)) := by
  simp_rw [quad_price]
  obtain ⟨hi',he⟩ := weighted_moment (d := fun i => S i i)
    (r := fun i => ω + μ i) (fun i => add_nonneg hω (hm i)) hi hz
  refine ⟨hi',he.trans (mul_le_mul_of_nonneg_left ?_ hδ)⟩
  rw [Matrix.trace,Finset.mul_sum,← sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [add_mul,diag_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hs.2 i) (hm i)) _

theorem expectation_of_order {G H : Cov n} (hG : G.PosSemidef) (ho : G ≤ H)
    (hZ : Measurable Z) (hi : Integrable (fun b => quad H (Z b)) P) :
    Integrable (fun b => quad G (Z b)) P ∧
    (∫ b, quad G (Z b) ∂P) ≤ (∫ b, quad H (Z b) ∂P) := by
  have hq : Integrable (fun b => quad G (Z b)) P := by
    have hc : Continuous (quad G) := by unfold quad mulVec dotProduct; fun_prop
    refine hi.mono' (hc.measurable.comp hZ).aestronglyMeasurable (ae_of_all _ fun b => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (quad_nn hG _)]
    exact quad_le ho _
  exact ⟨hq,integral_mono hq hi (fun _ => quad_le ho _)⟩

theorem expectation (ha : ∀ j, 0 < a j) (hd : ∀ i, 0 < d i) (hω : 0 ≤ ω)
    (hs : feasible d S) (hmax : ∀ T, feasible d T → objective u a ω T ≤ objective u a ω S)
    (hδ : 0 ≤ δ) (hZ : Measurable Z) (hi : ∀ i, Integrable (fun b => Z b i ^ 2) P)
    (hz : ∀ i, (∫ b, Z b i ^ 2 ∂P) ≤ δ*S i i) :
    Integrable (fun b => quad (F u a S) (Z b)) P ∧
    (∫ b, quad (F u a S) (Z b) ∂P) ≤ δ*(F u a S*S).trace := by
  obtain ⟨μ,hm,ho,he⟩ := eq20 ha hd hs hmax
  obtain ⟨hi',h'⟩ := price_moment hω hm hs hδ hi hz
  obtain ⟨hq,hq'⟩ := expectation_of_order (F_psd ha hs.1 u) ho hZ hi'
  rw [he] at h'
  exact ⟨hq,hq'.trans h'⟩



theorem expectation_two (ha : ∀ j, 0 < a j) (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (hω : 0 ≤ ω) (hs : feasibleTwo d Q e S)
    (hmax : ∀ T, feasibleTwo d Q e T → objective u a ω T ≤ objective u a ω S)
    (hδ : 0 ≤ δ) (hZ : Measurable Z) (hi : ∀ i, Integrable (fun b => Z b i ^ 2) P)
    (hz : ∀ i, (∫ b, Z b i ^ 2 ∂P) ≤ δ*S i i)
    (hiQ : ∀ j, Integrable (fun b => (Q j ⬝ᵥ Z b) ^ 2) P)
    (hzQ : ∀ j, (∫ b, (Q j ⬝ᵥ Z b) ^ 2 ∂P) ≤ δ*quad S (Q j)) :
    Integrable (fun b => quad (F u a S) (Z b)) P ∧
    (∫ b, quad (F u a S) (Z b) ∂P) ≤ δ*(F u a S*S).trace := by
  obtain ⟨μ,ν,hm,hn,ho,heq⟩ := eq20_two ha hd he hs hmax
  obtain ⟨hi',h'⟩ := price_moment hω hm hs.1 hδ hi hz
  obtain ⟨hi'',h''⟩ := weighted_moment (d := e) (Z := fun b j => Q j ⬝ᵥ Z b) hn hiQ
    (fun j => (hzQ j).trans (mul_le_mul_of_nonneg_left (hs.2 j) hδ))
  have hsplit (v : Fin n → ℝ) :
      quad (ω • (1 : Cov n) + diagonal μ + Qᵀ * diagonal ν * Q) v =
      quad (ω • (1 : Cov n) + diagonal μ) v + ∑ j, ν j*(Q j ⬝ᵥ v)^2 := by
    rw [← quad_pull,quad,add_mulVec,dotProduct_add]
    rfl
  have hint : Integrable
      (fun b => quad (ω • (1 : Cov n) + diagonal μ + Qᵀ * diagonal ν * Q) (Z b)) P := by
    simp_rw [hsplit]
    exact hi'.add hi''
  obtain ⟨hq,hq'⟩ := expectation_of_order (F_psd ha hs.1.1 u) ho hZ hint
  refine ⟨hq,hq'.trans ?_⟩
  simp_rw [hsplit]
  rw [integral_add hi' hi'',← heq,mul_add]
  exact add_le_add h' h''

end Random


/-- The optimizer exists for both constraint families, even with zero caps.
Strict positivity is needed only for the multipliers above. -/
theorem attained_two (ha : ∀ j, 0 < a j) (hd : ∀ i, 0 ≤ d i) (he : ∀ j, 0 ≤ e j)
    (Q : Matrix (Fin m) (Fin n) ℝ) (u : Fin k → Fin n → ℝ) (ω : ℝ) :
    ∃ S, feasibleTwo d Q e S ∧
      ∀ T, feasibleTwo d Q e T → objective u a ω T ≤ objective u a ω S := by
  have hc : IsCompact {S | feasibleTwo d Q e S} := by
    change IsCompact ({S | feasible d S} ∩ {S | ∀ j, quad S (Q j) ≤ e j})
    apply (compact_feasible d).inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)) continuous_const
  have hf : ContinuousOn (objective u a ω) {S | feasibleTwo d Q e S} := by
    unfold objective
    refine ContinuousOn.sub (continuousOn_finsetSum _ fun j _ =>
      ContinuousOn.log (Continuous.continuousOn ?_) ?_)
      (Continuous.continuousOn (continuous_const.mul continuous_id.matrix_trace))
    · exact continuous_const.add
        (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
    · exact fun S hs => (add_pos_of_pos_of_nonneg (ha j) (quad_nn hs.1.1 _)).ne'
  have h0 : feasibleTwo d Q e 0 :=
    ⟨⟨PosSemidef.zero,fun i => hd i⟩,fun j => by simpa [quad] using he j⟩
  obtain ⟨S,hs,hm⟩ := hc.exists_isMaxOn ⟨0,h0⟩ hf
  exact ⟨S,hs,fun _ ht => hm ht⟩

end Slicing.Paper.Covariance
