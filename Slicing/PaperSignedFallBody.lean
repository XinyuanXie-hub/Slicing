module

public import Slicing.PaperSignSelection

@[expose] public section

/-! # §8. The split (52) on a common surviving set of falls

The set of falls has size at most a constant times V. We allow up to L*V
rows, center the remaining rows already at V ≥ L^291, and apply the
small-column estimate with the actual number of rows below that threshold.
This retains the rank bound V/L^290 even for sets larger than V. -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix Slicing.Frame Slicing.Manuscript.Fall
variable {n k : ℕ} {u : Fin k → Fin n → ℝ} {P : Cov n} {L a C V s : ℝ}

private theorem center_early (h : Projector P) (hl : 2 ≤ L) (hv : 0 ≤ V)
    (hr : (P.rank:ℝ) ≤ V/L^294) (u : Fin k → Fin n → ℝ) (R : Finset (Fin k)) :
    ∃ Q : Cov n, Projector Q ∧ (Q.rank:ℝ) ≤ V/L^290 ∧
      (∀ x, Q *ᵥ x = 0 → P *ᵥ x = 0) ∧
      (L^291 ≤ V → ∀ x, Q *ᵥ x = 0 → ∑ j ∈ R, u j ⬝ᵥ x = 0) := by
  have hl1 : 1 ≤ L := by linarith
  have hl' := zero_lt_one.trans_le hl1
  by_cases hv' : L^291 ≤ V
  · obtain ⟨Q,hQ,hq,hw,hker⟩ := h.enlarge (∑ j ∈ R, u j)
    refine ⟨Q,hQ,hq.trans ?_,hker,fun _ x hx => ?_⟩
    · have hv1 : 1 ≤ V/L^291 := (one_le_div (by positivity : 0 < L^291)).mpr hv'
      have h2 : (P.rank:ℝ) ≤ V/L^291 := hr.trans
        (div_le_div_of_nonneg_left hv (by positivity) (pow_le_pow_right₀ hl1 (by decide)))
      refine (add_le_add h2 hv1).trans ?_
      rw [← two_mul,← mul_div_assoc]
      field_simp
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left hl hv
    · rw [← sum_dotProduct,← hw,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,
        hQ.symm,hx,zero_dotProduct]
  · exact ⟨P,h,hr.trans (div_le_div_of_nonneg_left hv (by positivity)
      (pow_le_pow_right₀ hl1 (by decide))),fun _ hx => hx,fun hf => (hv' hf).elim⟩

theorem split_columns (h : Estimate43 u L (a^2) C)
    (hc : 1 ≤ C) (hl : 2 ≤ L) (ht : 1 ≤ Real.log L)
    (ha : 0 ≤ a) (hv : 0 ≤ V)
    (hs : 1 ≤ s) (hs' : s ≤ L^3) (has : a^2*s^2 ≤ L^12 * V)
    (S : Finset (Fin k)) (hsize : (S.card:ℝ) ≤ L*V) (hS : (S.card:ℝ)/L^2 ≤ a^2)
    (hop : ∀ x : Fin n → ℝ, x ⬝ᵥ x ≤ 1 → (∑ j ∈ S, (u j ⬝ᵥ x)^2) ≤ L^6) :
    ∃ (I : Finset (Fin k)) (Q : Cov n), I ⊆ S ∧ (I.card:ℝ) ≤ 4*C*a^2*s ∧
      Projector Q ∧ (Q.rank:ℝ) ≤ V/L^290 ∧
      ∀ {m : ℕ} (H : Matrix (Fin n) (Fin m) ℝ),
        (∀ i, H.col i ⬝ᵥ H.col i ≤ 1) →
        let M := rows u (S \ I)
        let G₀ := M * (1-Q) * H
        let G₁ := M * Q * H
        G₀ + G₁ = M * H ∧ (G₁.rank:ℝ) ≤ V/L^290 ∧
        ∀ i, (∑ j, (G₁ j i)^2) ≤ L^6 ∧ (∑ j, (G₀ j i)^2) ≤ 6*C/s ∧
          |∑ j, G₀ j i| ≤ (2+68*C)*Real.log L*a ∧
          (L^292 ≤ V → ∑ j, G₀ j i = 0) := by
  have hl1 : 1 ≤ L := by linarith
  have hc' := zero_lt_one.trans_le hc
  have ht' := zero_lt_one.trans_le ht
  have hs0 := zero_lt_one.trans_le hs
  obtain ⟨J,P,hJ,hP,hr,hq⟩ := h.pack51 hc' hl1 hs hs' has
  let I := S ∩ J
  let R := S \ I
  have hR : R ⊆ S := sdiff_subset
  have hRJ : R ⊆ univ \ J := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => hj' (mem_inter.mpr ⟨hj,h⟩)⟩
  have hsmall (x : Fin n → ℝ) (hx : x ⬝ᵥ x ≤ 1) : (∑ j ∈ R, (u j ⬝ᵥ x)^2) ≤ L^6 :=
    (sum_le_sum_of_subset_of_nonneg hR fun j _ _ => sq_nonneg _).trans (hop x hx)
  obtain ⟨Q,hQ,hQr,hker,hcenter⟩ := center_early hP hl hv hr u R
  refine ⟨I,Q,inter_subset_left,(Nat.cast_le.mpr (card_le_card inter_subset_right)).trans hJ,
    hQ,hQr,fun {m} H hH => ?_⟩
  dsimp only
  refine ⟨?_,?_,fun i => ?_⟩
  · rw [← Matrix.add_mul,← Matrix.mul_add,sub_add_cancel,Matrix.mul_one]
  · exact (Nat.cast_le.mpr ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))).trans hQr
  · let x := (1-Q) *ᵥ H.col i
    have hx := (hQ.complement.contraction (H.col i)).trans (hH i)
    have hk : Q *ᵥ x = 0 := by
      unfold x
      rw [mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,hQ.idem,sub_self,zero_mulVec]
    have hX : (∑ j ∈ R, (u j ⬝ᵥ x)^2) ≤ 6*C/s :=
      (sum_le_sum_of_subset_of_nonneg hRJ fun j _ _ => sq_nonneg _).trans
        ((hq x (hker x hk)).trans (mul_le_of_le_one_right (by positivity) hx))
    have hh := rows_sum u R (1-Q) H i (fun t => t) rfl
    refine ⟨(rows_sum u R Q H i (fun t => t^2) (by norm_num)).trans_le
      (hsmall _ ((hQ.contraction _).trans (hH i))),
      (rows_sum u R (1-Q) H i (fun t => t^2) (by norm_num)).trans_le hX,
      ?_,fun hlarge => hh.trans (hcenter ((pow_le_pow_right₀ hl1 (by decide)).trans hlarge) x hk)⟩
    rw [hh]
    by_cases hlarge : L^291 ≤ V
    · rw [hcenter hlarge x hk,abs_zero]
      positivity
    · by_cases hz : S = ∅
      · have hr : R = ∅ := Subset.antisymm (hR.trans hz.le) (empty_subset _)
        rw [hr,sum_empty,abs_zero]
        positivity
      have hcard : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hz))
      have hlim : (S.card:ℝ) ≤ L^292 :=
        hsize.trans ((mul_le_mul_of_nonneg_left (le_of_not_ge hlarge)
          (by linarith : 0 ≤ L)).trans_eq (by ring))
      have hap : 0 < a := ha.lt_of_ne fun he => by
        have hpos := (by positivity : 0 < (S.card:ℝ)/L^2).trans_le hS
        rw [← he] at hpos
        norm_num at hpos
      exact (abs_sum_le_sum_abs _ _).trans (h.small_columns hc hl1 ht hap hcard
        hlim hS R (Nat.cast_le.mpr (card_le_card hR)) hx (hsmall x hx))

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §9.1. Fourth moments for the additional signing constraints in (54)

The fourth power of the norm of each linear functional bounds its
contribution to every fixed-threshold outlier count. Since (50) sums
the squares of the row variances, one may impose the fourth-moment
bound itself on the second space. -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix MeasureTheory ProbabilityTheory Lift Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant)
open scoped Pointwise
variable {b d r : ℕ}

private theorem fourth_deriv (v : ℝ) :
    iteratedDeriv 4 (fun t : ℝ => Real.exp (v*t^2/2)) 0 = 3*v^2 := by
  let f := fun t : ℝ => Real.exp (v*t^2/2)
  have h (t : ℝ) : HasDerivAt f (v*t*f t) t := by
    have hf := ((((hasDerivAt_id' t).pow 2).const_mul v).div_const 2).exp
    convert hf using 1
    unfold f
    norm_num
    ring
  have h₁ : deriv f = fun t => v*t*f t := funext fun t => (h t).deriv
  have h₂ : deriv (fun t => v*t*f t) = fun t => (v+v^2*t^2)*f t := by
    funext t
    refine (((hasDerivAt_id' t).const_mul v).mul (h t)).deriv.trans ?_
    ring
  have h₃ : deriv (fun t => (v+v^2*t^2)*f t) = fun t => (3*v^2*t+v^3*t^3)*f t := by
    funext t
    refine (((((hasDerivAt_id' t).pow 2).const_mul (v^2)).const_add v).mul (h t)).deriv.trans ?_
    simp only [Pi.pow_apply]
    norm_num
    ring
  have h₄ := ((((hasDerivAt_id' (0:ℝ)).const_mul (3*v^2)).add
    (((hasDerivAt_id' 0).pow 3).const_mul (v^3))).mul (h 0)).deriv
  change iteratedDeriv 4 f 0 = _
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,h₁,h₂,h₃]
  refine h₄.trans ?_
  simp [f]

theorem dot_fourth (v : Fin b → ℝ) :
    Integrable (fun x => (v ⬝ᵥ x)^4) (Slicing.Body.law b) ∧
    (∫ x, (v ⬝ᵥ x)^4 ∂Slicing.Body.law b) = 3*(normSq v)^2 := by
  have h : 0 ∈ interior (integrableExpSet (Clip.gaussian v) (Slicing.Body.law b)) := by
    have he : integrableExpSet (Clip.gaussian v) (Slicing.Body.law b) = Set.univ := by
      refine Set.eq_univ_of_forall fun t => mgf_pos_iff.mp ?_
      rw [Clip.gaussian_mgf]
      exact Real.exp_pos _
    simp [he]
  refine ⟨integrable_pow_of_mem_interior_integrableExpSet h 4,?_⟩
  refine (iteratedDeriv_mgf_zero h 4).symm.trans ?_
  rw [funext (Clip.gaussian_mgf v),fourth_deriv]
  simp only [normSq,dotProduct,sq]

def fourthSum (M : Rows r b) := ∑ j, normSq (M j)^2
def fourthNorm (x : Fin r → ℝ) := ∑ j, x j ^ 4

theorem fourthSum_nn (M : Rows r b) : 0 ≤ fourthSum M :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem fourthNorm_nn (x : Fin r → ℝ) : 0 ≤ fourthNorm x :=
  sum_nonneg fun _ _ => by positivity

theorem fourth_bound (M : Rows r b) (x : Fin b → ℝ) :
    fourthNorm (M *ᵥ x) ≤ fourthSum M * normSq x ^ 2 := by
  rw [fourthSum,sum_mul]
  refine sum_le_sum fun j _ => ?_
  have h : ((M *ᵥ x) j)^2 ≤ normSq (M j) * normSq x := by
    simpa only [normSq,dotProduct,sq,mulVec] using sum_mul_sq_le_sq_mul_sq univ (M j) x
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) h 2

theorem fourth_mean (M : Rows r b) :
    Integrable (fun x => fourthNorm (M *ᵥ x)) (Slicing.Body.law b) ∧
    (∫ x, fourthNorm (M *ᵥ x) ∂Slicing.Body.law b) = 3*fourthSum M := by
  refine ⟨integrable_finsetSum _ (fun i _ => (dot_fourth (M i)).1),?_⟩
  simp only [fourthNorm,Matrix.mulVec]
  rw [integral_finsetSum _ (fun i _ => (dot_fourth (M i)).1),fourthSum,mul_sum]
  exact sum_congr rfl fun i _ => (dot_fourth _).2

theorem fourth_tail (M : Rows r b) :
    (Slicing.Body.law b).real {x | 300*fourthSum M < fourthNorm (M *ᵥ x)} ≤ 1/100 := by
  rcases (fourthSum_nn M).eq_or_lt with hz|hp
  · have he : {x | 300*fourthSum M < fourthNorm (M *ᵥ x)} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact (not_lt_of_ge ((fourth_bound M x).trans (by rw [← hz]; simp))) hx
    rw [he,measureReal_empty]
    norm_num
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 300*fourthSum M)
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => fourthNorm_nn _)
    (fourth_mean M).1 (300*fourthSum M)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)).trans
    (hm.trans ((fourth_mean M).2.trans_le (by linarith)))
  exact fun x hx => (show 300*fourthSum M < _ from hx).le


section Body
variable (M : Rows r (d*b))

def fourthBody : Set (Blocks d b) :=
  {v | fourthNorm (M *ᵥ (assemble d b).symm v) ≤ 300*fourthSum M}

theorem fourth_body : Lift.Body (fourthBody M) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply isClosed_le _ continuous_const
    have hc := (assemble d b).symm.toLinearMap.continuous_of_finiteDimensional
    change Continuous ((assemble d b).symm : Blocks d b → _) at hc
    simp only [fourthNorm,mulVec,dotProduct]
    fun_prop
  · intro x hx y hy a c ha hc he
    change fourthNorm _ ≤ _
    rw [map_add,map_smul,map_smul,mulVec_add,mulVec_smul,mulVec_smul]
    refine le_trans ?_ (show a*fourthNorm (M *ᵥ (assemble d b).symm x) +
      c*fourthNorm (M *ᵥ (assemble d b).symm y) ≤ 300*fourthSum M from
      (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)).trans_eq
        (by rw [← add_mul,he,one_mul]))
    rw [fourthNorm,fourthNorm,fourthNorm,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    exact (show Even (4:ℕ) by decide).convexOn_pow (𝕜:=ℝ) |>.2
      (Set.mem_univ _) (Set.mem_univ _) ha hc he
  · intro x hx
    simpa only [fourthBody,Set.mem_ofPred_eq,map_neg,mulVec_neg,fourthNorm,Pi.neg_apply,
      Even.neg_pow (by decide : Even (4:ℕ))] using hx
  · intro v hv
    apply (fourth_bound M _).trans
    rw [mul_comm 300]
    apply mul_le_mul_of_nonneg_left _ (fourthSum_nn M)
    have h : normSq ((assemble d b).symm v) = ∑ i, ‖v i‖^2 := by
      simpa only [normSq,dotProduct,sq] using assemble_norm v
    exact (pow_le_pow_left₀ (normSq_nn _) (h.trans_le hv) 2).trans (by norm_num)

theorem fourth_loss : (law d b).real (fourthBody M)ᶜ ≤ 1/100 := by
  have hm : MeasurableSet (fourthBody M)ᶜ := (fourth_body M).closed.measurableSet.compl
  rw [← (assemble_preserving d b).measureReal_preimage hm.nullMeasurableSet]
  apply le_trans _ (fourth_tail M)
  refine measureReal_mono ?_
  intro x hx
  simpa [fourthBody] using hx

theorem fourth_scaled {v : Blocks d b} (hv : v ∈ signingConstant • fourthBody M) :
    fourthNorm (M *ᵥ (assemble d b).symm v) ≤ 300*signingConstant^4*fourthSum M := by
  obtain ⟨x,hx,rfl⟩ := Set.mem_smul_set.mp hv
  rw [map_smul,mulVec_smul]
  simp only [fourthNorm,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (show fourthNorm (M *ᵥ (assemble d b).symm x) ≤ 300*fourthSum M from hx)
    (by positivity : (0:ℝ) ≤ signingConstant^4)).trans_eq (by ring)

end Body

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # Varying the cutoff in §8
Work with the logarithm of a row norm. Changing the included blocks at
their own heights makes each row comparison occur just once. On an omitted
row one uses the logarithmic estimate at insertion height. All other
rows use the Euclidean length of the change.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop.Cutoff
open Matrix Finset Real
variable {n d k : ℕ} {s : ℝ}

def H (Y : Rows k d) (s : ℝ) := ∑ j, log (1 + s^2 * normSq (Y.row j))

theorem H_nn (Y : Rows k d) (s : ℝ) : 0 ≤ H Y s :=
  sum_nonneg fun _ _ => log_nonneg (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (normSq_nn _)))

theorem H_zero (s : ℝ) : H (0 : Rows k d) s = 0 := by
  simp [H,normSq,Matrix.row,dotProduct]

theorem cross (x v : Fin d → ℝ) :
    x ⬝ᵥ v ≤ √(normSq x) * √(normSq v) := by
  have hc : (x ⬝ᵥ v)^2 ≤ normSq x * normSq v := by
    simpa only [dotProduct,normSq,pow_two] using sum_mul_sq_le_sq_mul_sq univ x v
  rw [← sqrt_mul (normSq_nn x)]
  exact le_sqrt_of_sq_le hc

theorem sq_add (x v : Fin d → ℝ) :
    normSq (x+v) = normSq x + 2*(x ⬝ᵥ v) + normSq v := by
  rw [normSq,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm v x]
  unfold normSq
  ring

theorem log_diff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : c ≤ a + 2*√a*√b + b) :
    log (1+c) ≤ log (1+a) + 2 * √b := by
  have hh : 2*√a ≤ 1+a := by nlinarith only [sq_nonneg (√a-1),sq_sqrt ha]
  have h' : 1+c ≤ (1+a)*(1+√b)^2 := by
    nlinarith only [h,mul_le_mul_of_nonneg_right hh (sqrt_nonneg b),sq_sqrt hb,
      mul_nonneg ha (sqrt_nonneg b), mul_nonneg ha (sq_nonneg (√b)),sqrt_nonneg b]
  have he := log_le_log (by positivity : 0 < 1+c) h'
  rw [log_mul (by positivity) (by positivity),log_pow] at he
  norm_num at he
  linarith only [he,log_le_sub_one_of_pos (by positivity : 0 < 1+√b)]

theorem log_change (x v : Fin d → ℝ) (hs : 0 ≤ s) :
    log (1+s^2*normSq (x+v)) ≤ log (1+s^2*normSq x) + 2*s*√(normSq v) := by
  have hn := normSq_nn x
  have hv := normSq_nn v
  rw [mul_assoc (2:ℝ),← sqrt_sq hs,← sqrt_mul (sq_nonneg s),sqrt_sq hs]
  refine log_diff (by positivity) (by positivity) (mul_nonneg (sq_nonneg _) (normSq_nn _)) ?_
  rw [sq_add, sqrt_mul (sq_nonneg s),sqrt_mul (sq_nonneg s),sqrt_sq hs]
  linarith only [mul_le_mul_of_nonneg_left (cross x v) (sq_nonneg s)]

theorem log_omit (x v : Fin d → ℝ) (hs : 0 < s) :
    log (1+(max 1 s)^2*normSq (x+v)) ≤
      log (1+(max 1 s)^2*normSq x) +
        (max 1 s)/s * (3+log (1+s^2*normSq v)) := by
  let z := max 1 s
  have hz : 0 < z := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht : 1 ≤ z/s := (one_le_div hs).mpr (le_max_right _ _)
  have hn := normSq_nn x
  have hv := normSq_nn v
  have hb : 1+z^2*normSq (x+v) ≤ (1+z^2*normSq x)*(2*(z/s)^2*(1+s^2*normSq v)) := by
    have hs' : 1+z^2*normSq v ≤ (z/s)^2*(1+s^2*normSq v) := by
      rw [mul_add,mul_one,← mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
      rw [← div_pow]
      exact add_le_add_left (one_le_pow₀ ht) _
    have hx := normSq_cross x v
    rw [sq_add]
    nlinarith only [mul_le_mul_of_nonneg_left hs' (show 0 ≤ 1+z^2*normSq x by positivity),
      mul_le_mul_of_nonneg_left hx (sq_nonneg z), mul_nonneg (show 0 ≤ z^2 * normSq x by positivity)
        (show 0 ≤ z^2 * normSq v by positivity)]
  have hv' := normSq_nn (x+v)
  have he := log_le_log (show 0 < 1+z^2*normSq (x+v) by positivity) hb
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow] at he
  norm_num at he
  have h₁ := log_le_sub_one_of_pos (by positivity : 0 < z/s)
  have h₂ := log_nonneg (show 1 ≤ 1+s^2*normSq v by
    exact le_add_of_nonneg_right (by positivity))
  unfold z at *
  linarith only [he,ht,h₁,h₂,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    le_mul_of_one_le_left h₂ ht]

def lengths (Y : Rows k d) (I : Finset (Fin k)) :=
  ∑ j ∈ univ \ I, √(normSq (Y.row j))

def scaled (Y : Rows k d) (s : ℝ) := H Y (max 1 s) / max 1 s

def fee (Y : Rows k d) (s : ℝ) (O : Finset (Fin k)) :=
  (3*O.card + H Y s)/s + 2*lengths Y O

theorem change (X Y : Rows k d) (I : Finset (Fin k)) (hs : 0 < s) :
    scaled (X+Y) s ≤ scaled X s + fee Y s I := by
  let r := max 1 s
  have hr : 0 < r := hs.trans_le (le_max_right _ _)
  let g (j : Fin k) :=
    log (1+r^2*normSq ((X+Y).row j)) - log (1+r^2*normSq (X.row j))
  have h₁ : (∑ j ∈ I, g j) ≤ (r/s) * (3*I.card+H Y s) := by
    have hp (j : Fin k) : 0 ≤ log (1+s^2*normSq (Y.row j)) :=
      log_nonneg (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (normSq_nn _)))
    have hh (j : Fin k) (_ : j ∈ I) :
        g j ≤ r/s * (3 + log (1+s^2*normSq (Y.row j))) :=
      sub_le_iff_le_add'.mpr (log_omit (X.row j) (Y.row j) hs)
    refine (sum_le_sum hh).trans ?_
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (I.card:ℝ)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) fun j _ _ => hp j)) (by positivity)
  have h₂ : (∑ j ∈ univ \ I, g j) ≤ 2*r*lengths Y I := by
    rw [lengths,mul_sum]
    exact sum_le_sum fun j _ =>
      sub_le_iff_le_add'.mpr (log_change (X.row j) (Y.row j) hr.le)
  have h₃ := add_le_add h₁ h₂
  rw [add_comm (∑ j ∈ I, g j),sum_sdiff (subset_univ I)] at h₃
  unfold g at h₃
  rw [sum_sub_distrib] at h₃
  change H (X+Y) r - H X r ≤ _ at h₃
  change H (X+Y) r / r ≤ H X r / r + _
  rw [fee,div_le_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne']
  linarith only [h₃,show ((3*(I.card:ℝ)+H Y s)/s+2*lengths Y I)*r =
      r/s * (3*(I.card:ℝ)+H Y s) + 2*r*lengths Y I by ring]

theorem reduce46 (Y : Rows k d) (I : Finset (Fin k))
    {f D b α : ℝ} (hα : α ≤ 1/2)
    (h45 : f ≤ b + α * H Y s)
    (hdown : H Y s ≤ f + D * I.card + b) :
    H Y s ≤ 4*b + 2*D*I.card := by
  linarith only [h45,hdown,mul_le_mul_of_nonneg_right hα (H_nn Y s)]

theorem fee_le (Y : Rows k d) (I : Finset (Fin k)) (hs : 0 < s)
    {D b c : ℝ} (h46 : H Y s ≤ D * I.card + s^2*b)
    (h48 : lengths Y I ≤ c) :
    fee Y s I ≤ (3+D)*I.card/s + s*b + 2*c := by
  rw [fee]
  refine add_le_add ?_ (by linarith only [h48])
  rw [div_le_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne']
  linarith only [h46]

end Slicing.Manuscript.MatrixDrop.Cutoff
end
end

@[expose] public section

/-! # Summing the successive block charges in §8
Only successive heights of the accum logarithm are compared. This
avoids estimating the integral in (47) over all future changes.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop.Cutoff
open Matrix Finset Real Insertions
variable {n d k l : ℕ}

theorem weighted_telescope (q f a : ℕ → ℝ) (hq : q 0 = 0) (hf : ∀ i < l, 0 ≤ f i)
    (ha : ∀ i < l, 0 ≤ a i)
    (hs : ∀ i < l, q (i+1) ≤ (1+a i)*(q i+f i)) :
    q l ≤ exp (∑ i ∈ range l, a i) * ∑ i ∈ range l, f i := by
  induction l with
  | zero => simp [hq]
  | succ l ih =>
    have h := ih (fun i hi => hf i (by omega)) (fun i hi => ha i (by omega))
      (fun i hi => hs i (by omega))
    have he := one_le_exp (sum_nonneg (s := range l) fun i hi =>
      ha i ((mem_range.mp hi).trans (Nat.lt_succ_self l)))
    have hn := hf l (Nat.lt_succ_self l)
    rw [sum_range_succ,sum_range_succ,exp_add,mul_comm (exp _) (exp (a l)),mul_assoc,
      mul_add (exp (∑ i ∈ range l, a i))]
    refine (hs l (Nat.lt_succ_self l)).trans ?_
    have hu := mul_le_mul_of_nonneg_left (add_le_add h (le_mul_of_one_le_left hn he))
      (add_nonneg zero_le_one (ha l (Nat.lt_succ_self l)))
    refine hu.trans (mul_le_mul_of_nonneg_right (by rw [add_comm]; exact add_one_le_exp _) ?_)
    have hp : 0 ≤ ∑ i ∈ range l, f i :=
      sum_nonneg fun i hi => hf i ((mem_range.mp hi).trans (Nat.lt_succ_self l))
    exact add_nonneg (by positivity) (by positivity)

theorem fee_nn (Y : Rows k d) (I : Finset (Fin k)) {s : ℝ} (hs : 0 < s) :
    0 ≤ fee Y s I := by
  have hh := H_nn Y s
  have hl : 0 ≤ lengths Y I := sum_nonneg fun _ _ => sqrt_nonneg _
  unfold fee
  positivity

def accum (Y : ℕ → Rows k d) (j : ℕ) := ∑ i ∈ range j, Y i

theorem accum_zero (Y : ℕ → Rows k d) : accum Y 0 = 0 := by simp [accum]

theorem accum_next (Y : ℕ → Rows k d) (j : ℕ) :
    accum Y (j+1) = accum Y j + Y j := sum_range_succ _ _

theorem cutoff_sum (Y : ℕ → Rows k d) (O : ℕ → Finset (Fin k))
    (m a e : ℕ → ℝ) (hm : ∀ j < l, 0 < m j) (ht : m l ≤ 1)
    (ha : ∀ j < l, 0 ≤ a j) (he : ∀ j < l, 0 ≤ e j)
    (hstep : ∀ j < l, scaled (accum Y (j+1)) (m (j+1)) ≤
      (1+a j) * scaled (accum Y (j+1)) (m j) + e j) :
    H (accum Y l) 1 ≤ exp (∑ j ∈ range l, a j) *
      ∑ j ∈ range l, (fee (Y j) (m j) (O j) + e j) := by
  let q i := scaled (accum Y i) (m i)
  have hq : q 0 = 0 := by unfold q scaled; rw [accum_zero,H_zero,zero_div]
  have end_eq : q l = H (accum Y l) 1 := by unfold q scaled; rw [max_eq_left ht,div_one]
  rw [← end_eq]
  refine weighted_telescope q _ a hq
    (fun i hi => add_nonneg (fee_nn _ _ (hm i hi)) (he i hi)) ha ?_
  intro i hi
  have hc := change (accum Y i) (Y i) (O i) (hm i hi)
  rw [← accum_next] at hc
  have hu := mul_le_mul_of_nonneg_left hc (add_nonneg zero_le_one (ha i hi))
  apply (hstep i hi).trans
  change _ ≤ (1+a i)*(scaled (accum Y i) (m i) + _)
  linarith only [hu,mul_nonneg (ha i hi) (he i hi)]

theorem frob_nn (X : Rows n d) : 0 ≤ frobSq X :=
  sum_nonneg fun _ _ => normSq_nn _

theorem frob_next (X Y : Rows n d) :
    frobSq (X + Y) ≤ 5/4 * frobSq X + 5*frobSq Y := by
  rw [frobSq,frobSq,frobSq,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let x := X.col i
  let y := Y.col i
  change normSq (x+y) ≤ 5/4*normSq x+5*normSq y
  have h := normSq_cross x ((4:ℝ) • y)
  rw [dotProduct_smul,smul_eq_mul,normSq_smul] at h
  rw [sq_add]
  linarith only [h]

theorem quadratic_sum (Y : ℕ → Rows n d) (m u : ℕ → ℝ)
    (hm : ∀ j < l, 0 < m j) (hn : 0 ≤ u l)
    (hu : ∀ j < l, m j ≤ u j ∧ u j ≤ 8*m j ∧ u (j+1) ≤ 3/4*u j) :
    (∑ j ∈ range l, m j * frobSq (accum Y (j+1))) ≤
      640 * ∑ j ∈ range l, m j * frobSq (Y j) := by
  let F j := u j * frobSq (accum Y j)
  have h₀ : F 0 = 0 := by simp [F,accum_zero,frobSq,normSq,Matrix.col,dotProduct]
  have h₁ : 0 ≤ F l := mul_nonneg hn (frob_nn _)
  have h (j : ℕ) (hj : j ∈ range l) :
      m j * frobSq (accum Y (j+1)) ≤
        640*(m j*frobSq (Y j))+20*(F j - F (j+1)) := by
    obtain ⟨h₁,h₂,h₃⟩ := hu j (mem_range.mp hj)
    have hp := frob_nn (accum Y (j+1))
    have hf := frob_next (accum Y j) (Y j)
    rw [← accum_next] at hf
    unfold F
    linarith only [mul_le_mul_of_nonneg_right h₁ hp,mul_le_mul_of_nonneg_right h₂ (frob_nn (Y j)),
      mul_le_mul_of_nonneg_right h₃ hp,mul_le_mul_of_nonneg_left hf ((hm j (mem_range.mp hj)).le.trans h₁)]
  have hs := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_range_sub',h₀] at hs
  linarith only [hs,h₁]

end Slicing.Manuscript.MatrixDrop.Cutoff
end
end

@[expose] public section

/-! # Vertical blocks in the matrix test (43)
The same square test matrix acts on the full stack for both chains.
The unused terminal rows and the other chain only increase its norm.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop.TwoChains
open Matrix Finset Real Insertions Cutoff
variable {k n m l d : ℕ}
variable (c : Fin 2 → Insertions n m l) (D : Rows k n)
variable (X : Fin (size n k l) → Fin d → ℝ) (b : Fin 2)

def block (n k l : ℕ) {d : ℕ} (X : Fin (size n k l) → Fin d → ℝ)
    (b : Fin 2) (p : ℕ) : Rows n d :=
  Matrix.of fun i r =>
    if hp : p < l then X (pack n k l (b,Sum.inl (⟨p,hp⟩,i))) r else 0

def disp (p : ℕ) := (c b).factorL p * block n k l X b p

def imageBlock (p : ℕ) := D * disp c X b p

theorem accum_apply (j : Fin k) (r : Fin d) :
    accum (imageBlock c D X b) l j r =
    ∑ i, operator c D b j i * X i r := by
  rw [← Equiv.sum_comp (pack n k l),Fintype.sum_prod_type,sum_comm]
  simp only [operator_apply,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true]
  rw [Fintype.sum_sum_type]
  simp only [left,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero,
    Fintype.sum_prod_type]
  rw [accum,Matrix.sum_apply,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun p _ => ?_
  rw [imageBlock,disp,← Matrix.mul_assoc,Matrix.mul_apply]
  simp only [M,block,of_apply,dite_eq_left p.isLt]

theorem accum_log : Cutoff.H (accum (imageBlock c D X b) l) 1 =
    ∑ j, log (1+∑ r, (∑ i, operator c D b j i * X i r)^2) := by
  simp only [Cutoff.H,one_mul,normSq,dotProduct,Matrix.row,accum_apply,sq]

theorem block_total (n k l : ℕ) {d : ℕ} (X : Fin (size n k l) → Fin d → ℝ)
    (b : Fin 2) :
    ∑ p ∈ range l, frobSq (block n k l X b p) ≤ ∑ i, ∑ r, (X i r)^2 := by
  rw [← Equiv.sum_comp (pack n k l),Fintype.sum_prod_type]
  refine le_trans ?_ (single_le_sum (f := fun z : Fin 2 =>
    ∑ y : Slot n k l, ∑ r, (X (pack n k l (z,y)) r)^2)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (mem_univ b))
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_le_sum fun p _ => ?_
  rw [frobSq,sum_comm]
  simp only [normSq,dotProduct,Matrix.col,transpose_apply,block,of_apply,dite_eq_left p.isLt,sq]
  exact le_rfl

def inject (k l : ℕ) {n : ℕ} (b : Fin 2) (p : Fin l) (z : Fin n → ℝ)
    (i : Fin (size n k l)) :=
  let y := (pack n k l).symm i
  if y.1 = b then y.2.elim (fun pi => if pi.1 = p then z pi.2 else 0) (fun _ => 0) else 0

theorem inject_dot (k l : ℕ) {n : ℕ} (b : Fin 2) (p : Fin l) (z : Fin n → ℝ)
    (u : Fin (size n k l) → ℝ) :
    inject k l b p z ⬝ᵥ u = ∑ i, z i * u (pack n k l (b,Sum.inl (p,i))) := by
  rw [dotProduct,← Equiv.sum_comp (pack n k l),Fintype.sum_prod_type,sum_comm]
  simp only [inject,Equiv.symm_apply_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero,Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

theorem block_op (n k l : ℕ) {d : ℕ} (X : Fin (size n k l) → Fin d → ℝ)
    (b : Fin 2) {p : ℕ} (hp : p < l) {U : ℝ}
    (hX : ∀ v : Fin (size n k l) → ℝ,
      (∑ r, (∑ i, v i * X i r)^2) ≤ U * (v ⬝ᵥ v)) (z : Fin n → ℝ) :
    normSq ((block n k l X b p)ᵀ *ᵥ z) ≤ U * normSq z := by
  let v := inject k l b ⟨p,hp⟩ z
  have hv : v ⬝ᵥ v = normSq z := by
    rw [inject_dot]
    simp [v,inject,normSq,dotProduct]
  have he (r : Fin d) :
      ((block n k l X b p)ᵀ *ᵥ z) r = ∑ i, v i * X i r := by
    rw [← show v ⬝ᵥ (fun i => X i r) = ∑ i, v i * X i r from rfl,inject_dot]
    simp only [mulVec,dotProduct,transpose_apply,block,of_apply,dite_eq_left hp]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have h := hX v
  rw [hv] at h
  simpa only [normSq,dotProduct,sq,he] using h

end Slicing.Manuscript.MatrixDrop.TwoChains
end
end

@[expose] public section

/-! # Combining the local tests of §8
One logarithmic test at the height of each new block, one estimate for
the rows outside the omitted set, and a comparison at adjacent heights
suffice for the full simultaneous estimate.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop.Cutoff
open Matrix Finset Real Insertions
variable {n d k l : ℕ} {q C B : ℝ}

theorem lengths48 {u s b r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h : u^2 ≤ r*b) : 2*u ≤ r/s + s*b := by
  rw [← sub_le_iff_le_add,le_div_iff₀ hs]
  by_contra! hn
  have hbad : r+s^2*b < 2*s*u := by linarith only [hn]
  have hsq := pow_lt_pow_left₀ hbad (by positivity) (by decide : 2 ≠ 0)
  linarith only [hsq,sq_nonneg (r-s^2*b),mul_le_mul_of_nonneg_left h (sq_nonneg s)]

theorem insertion (Y : Rows k d) (O : Finset (Fin k)) {s b r : ℝ}
    (hs : 0 < s) (hr : (O.card:ℝ) ≤ r) (hb : 0 ≤ b)
    (h46 : H Y s ≤ C*(r+s^2*b))
    (h48 : (lengths Y O)^2 ≤ r*b) :
    fee Y s O + r/s ≤ (5+C)*(r/s) + (1+C)*(s*b) := by
  have h := lengths48 hs ((Nat.cast_nonneg _).trans hr) hb h48
  unfold fee
  have he : (3*(O.card:ℝ) + H Y s)/s ≤ (3+C)*(r/s)+C*(s*b) := by
    rw [div_le_iff₀ hs]
    simp only [add_mul,mul_assoc,div_mul_cancel₀ _ hs.ne']
    linarith only [h46,hr]
  linarith only [he,h]

/-- All row estimates involve just block j or a single partial sum.
Here b j is the squared quantity b_K² of §8. -/
structure Budget (Z : ℕ → Rows k d) (Y : ℕ → Rows n d) (s b : ℕ → ℝ)
    (l : ℕ) (q C B : ℝ) where
  omissions : ℕ → Finset (Fin k)
  a : ℕ → ℝ
  r : ℕ → ℝ
  u : ℕ → ℝ
  scale : ∀ j < l, s j ≤ u j ∧ u j ≤ 8*s j ∧ u (j+1) ≤ 3/4*u j
  endpoint : 0 ≤ u l
  a_nonneg : ∀ j < l, 0 ≤ a j
  a_total : ∑ j ∈ range l, a j ≤ C
  r_card : ∀ j < l, ((omissions j).card:ℝ) ≤ r j
  r_total : ∑ j ∈ range l, r j/s j ≤ C*B
  local46 : ∀ j < l, H (Z j) (s j) ≤ C*(r j+(s j)^2*b j)
  local48 : ∀ j < l, (lengths (Z j) (omissions j))^2 ≤ r j*b j
  descend : ∀ j < l, scaled (accum Z (j+1)) (s (j+1)) ≤
      (1+a j)*scaled (accum Z (j+1)) (s j) +
        (C*q*(s j*frobSq (accum Y (j+1))) + r j/s j)

def constant (C : ℝ) := exp C * ((5+C)*C + (1+C) + 640*C)

theorem constant_ge (hc : 0 ≤ C) : 1 ≤ constant C := by
  apply one_le_mul_of_one_le_of_one_le (one_le_exp hc)
  nlinarith only [hc,sq_nonneg C]

theorem Budget.control {Z : ℕ → Rows k d} {Y : ℕ → Rows n d} {s b : ℕ → ℝ}
    (g : Budget Z Y s b l q C B) {F : ℝ}
    (hq : 0 < q) (hc : 0 ≤ C) (hB : 0 ≤ B) (hf : 0 ≤ F)
    (hs : ∀ j < l, 0 < s j) (ht : s l ≤ 1)
    (hb : ∀ j < l, 0 ≤ b j) (h44 : ∑ j ∈ range l, s j*b j ≤ F)
    (hY : ∀ j < l, q*frobSq (Y j) ≤ b j) :
    H (accum Z l) 1 ≤ constant C * (B+F) := by
  let e := fun j => C*q*(s j*frobSq (accum Y (j+1))) + g.r j/s j
  have hr (j) (hj : j < l) := le_trans (Nat.cast_nonneg _) (g.r_card j hj)
  have he (j) (hj : j < l) : 0 ≤ e j := add_nonneg
    (mul_nonneg (mul_nonneg hc hq.le) (mul_nonneg (hs j hj).le (frob_nn _)))
    (div_nonneg (hr j hj) (hs j hj).le)
  have h := cutoff_sum Z g.omissions s g.a e hs ht g.a_nonneg he g.descend
  have h₀ : q*(∑ j ∈ range l, s j*frobSq (Y j)) ≤ F := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) h44
    intro j hj
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hY j (mem_range.mp hj)) (hs j (mem_range.mp hj)).le
  have hg : C*q*(∑ j ∈ range l, s j*frobSq (accum Y (j+1))) ≤ 640*C*F := by
    refine (mul_le_mul_of_nonneg_left (quadratic_sum Y s g.u hs g.endpoint g.scale)
      (mul_nonneg hc hq.le)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₀ hc]
  have hcost (j) (hj : j ∈ range l) :
      fee (Z j) (s j) (g.omissions j) + e j ≤
      (5+C)*(g.r j/s j) + (1+C)*(s j*b j) + C*q*(s j*frobSq (accum Y (j+1))) := by
    have hj' := mem_range.mp hj
    unfold e
    linarith only [insertion (Z j) (g.omissions j) (hs j hj') (g.r_card j hj')
      (hb j hj') (g.local46 j hj') (g.local48 j hj')]
  have hsum := sum_le_sum hcost
  simp only [sum_add_distrib,← mul_sum] at hsum
  unfold constant
  rw [mul_assoc]
  apply h.trans
  refine mul_le_mul (exp_le_exp.mpr g.a_total) ?_
    (sum_nonneg fun j hj => add_nonneg (fee_nn _ _ (hs j (mem_range.mp hj)))
      (he j (mem_range.mp hj))) (exp_nonneg _)
  have hr₁ := mul_le_mul_of_nonneg_left g.r_total (by positivity : 0 ≤ 5+C)
  have hβ := mul_le_mul_of_nonneg_left h44 (by positivity : 0 ≤ 1+C)
  rw [sum_add_distrib]
  linarith only [hsum,hg,hr₁,hβ,show 0 ≤ (5+C)*C*F by positivity,
    show 0 ≤ (1+C+640*C)*B by positivity]

end Slicing.Manuscript.MatrixDrop.Cutoff
end
end

@[expose] public section

/-! # The matrix test for the simultaneous chains

Apply the local comparisons to the concrete left factor of each
insertion. The Frobenius terms and the operator cap of every vertical
test block follow from the single matrix test in §8.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop.TwoChains
open Matrix Finset Real Insertions Cutoff
variable {k n m l d : ℕ} {q C A L δ : ℝ}
variable (c : Fin 2 → Insertions n m l) (D : Rows k n)
variable (X : Fin (size n k l) → Fin d → ℝ) (b : Fin 2)

def height (q δ : ℝ) (j : ℕ) :=
  if j < l then δ / (q*(c b).κ j) else 1

def square (q : ℝ) (j : ℕ) := q*(c b).κ j * frobSq (block n k l X b j)

theorem height_pos (hq : 0 < q) (hd : 0 < δ) (j : ℕ) (hj : j < l) :
    0 < height c b q δ j := by
  rw [height,ite_eq_left hj]
  exact div_pos hd (mul_pos hq ((c b).pos j hj))

theorem square_nonneg (hq : 0 < q) (j : ℕ) (hj : j < l) :
    0 ≤ square c X b q j :=
  mul_nonneg (mul_pos hq ((c b).pos j hj)).le (frob_nn _)

theorem square_disp (hq : 0 < q) (j : ℕ) (hj : j < l) :
    q*frobSq (disp c X b j) ≤ square c X b q j := by
  rw [square,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((c b).Y_bound j hj _) hq.le

theorem block44 (hq : 0 < q) (hd : 0 < δ) :
    ∑ j ∈ range l, height c b q δ j * square c X b q j ≤
    δ * (∑ i, ∑ r, (X i r)^2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (block_total n k l X b) hd.le)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hk := (c b).pos j (mem_range.mp hj)
  rw [height,ite_eq_left (mem_range.mp hj),square,← mul_assoc,div_mul_cancel₀ _ (mul_pos hq hk).ne']

/-- The local estimates suffice on the actual vertical blocks, each
of which satisfies the same operator bound. -/
def LocalTests (q L A C : ℝ) : Prop :=
  ∀ δ : ℝ, 1/L^3 ≤ δ → δ ≤ L^6 →
  ∀ X : Fin (size n k l) → Fin (size n k l) → ℝ,
    (∀ p < l, ∀ z : Fin n → ℝ, normSq ((block n k l X b p)ᵀ *ᵥ z) ≤
      (L^153)^2 * normSq z) →
    Nonempty (Budget (imageBlock c D X b) (disp c X b)
      (height c b q δ) (square c X b q) l q C (A/δ))

theorem estimate43 (hq : 0 < q) (hl : 0 < L) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (h : LocalTests c D b q L A C) :
    Fall.Estimate43 (operator c D b) L A (Cutoff.constant C) := by
  apply Fall.estimate43_of_matrix
  intro δ hδ hδ' X hX
  have hd := lt_of_lt_of_le (by positivity : 0 < 1/L^3) hδ
  obtain ⟨g⟩ := h δ hδ hδ' X (fun _ hp => block_op n k l X b hp hX)
  rw [← accum_log]
  exact g.control hq hc (div_nonneg ha hd.le)
    (mul_nonneg hd.le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    (height_pos c b hq hd) (by simp [height]) (square_nonneg c X b hq)
    (block44 c X b hq hd) (square_disp c X b hq)

end Slicing.Manuscript.MatrixDrop.TwoChains
end
end

@[expose] public section

/-! # Passing to selected rows
The actual stack has operator norm squared at most max κ times
the squared operator norm of D. Telescope the inverse differences
for the adjoint test. This gives the operator hypothesis of (52).
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop.TwoChains
open Matrix Finset Real Insertions Cutoff
variable {k n m l : ℕ} {q C a L V s U F : ℝ}
variable (c : Fin 2 → Insertions n m l) (D : Rows k n) (b : Fin 2)

theorem dual_to_primal (X : Rows k n) (hu : 0 < U)
    (h : ∀ y, normSq (Xᵀ *ᵥ y) ≤ U*normSq y) (x : Fin n → ℝ) :
    normSq (X *ᵥ x) ≤ U*normSq x := by
  let v := X *ᵥ x
  have h' := normSq_cross (U • x) (Xᵀ *ᵥ v)
  rw [normSq_smul,smul_dotProduct,smul_eq_mul,dotProduct_transpose_mulVec] at h'
  change 2*(U*normSq v) ≤ _ at h'
  change normSq v ≤ _
  apply le_of_mul_le_mul_left _ hu
  linarith only [h',h v]

theorem dual_operator (y : Fin k → ℝ) :
    normSq ((Matrix.of (operator c D b))ᵀ *ᵥ y) =
      ∑ p ∈ range l, normSq (((c b).factorL p)ᵀ *ᵥ Dᵀ *ᵥ y) := by
  rw [normSq,dotProduct,← Equiv.sum_comp (pack n k l),Fintype.sum_prod_type]
  let f (a : Fin 2) := ∑ z : Slot n k l,
    (((Matrix.of (operator c D b))ᵀ *ᵥ y) (pack n k l (a,z))) *
    (((Matrix.of (operator c D b))ᵀ *ᵥ y) (pack n k l (a,z)))
  change (∑ a, f a) = _
  rw [sum_eq_single b _ (by simp)]
  · unfold f
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
    simp only [mulVec,dotProduct,transpose_apply,of_apply,operator_apply,ite_true,left,
      Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero]
    refine sum_congr rfl fun p _ => ?_
    rw [mulVec_mulVec,← transpose_mul]
    rfl
  · intro a _ h
    simp [f,mulVec,dotProduct,operator_apply,h]

theorem dual_le (hu : 0 ≤ U) (hk : ∀ j < l, (c b).κ j ≤ U) (y : Fin k → ℝ) :
    normSq ((Matrix.of (operator c D b))ᵀ *ᵥ y) ≤ U*normSq (Dᵀ *ᵥ y) := by
  rw [dual_operator]
  let z := Dᵀ *ᵥ y
  let e (j : ℕ) := energy ((c b).base j) z
  have h (j : ℕ) (hj : j ∈ range l) :
      normSq (((c b).factorL j)ᵀ *ᵥ z) ≤ U*(e j-e (j+1)) := by
    have hp := mem_range.mp hj
    refine ((c b).factorL_transpose j hp z).trans ?_
    have hd : z ⬝ᵥ ((c b).stage j).difference *ᵥ z = e j-e (j+1) := by
      rw [Stage.difference,sub_mulVec,dotProduct_sub]
      rfl
    rw [← hd]
    exact mul_le_mul_of_nonneg_right (hk j hp) (psd_eval ((c b).stage j).diff_psd _)
  have hs := sum_le_sum h
  rw [← mul_sum,sum_range_sub'] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ (energy_nn ((c b).base_psd l) z)).trans
    (energy_le ((c b).base_psd 0) z)) hu)

theorem operator_le (hl : 0 < L) (hu : 0 ≤ U)
    (hk : ∀ j < l, (c b).κ j ≤ U) (hf : 0 < F)
    (hD : ∀ x, normSq (D *ᵥ x) ≤ F*normSq x) (ht : U*F ≤ L^6)
    (x : Fin (size n k l) → ℝ) (hx : x ⬝ᵥ x ≤ 1) :
    (∑ j, (operator c D b j ⬝ᵥ x)^2) ≤ L^6 := by
  have h (y : Fin k → ℝ) :
      normSq ((Matrix.of (operator c D b))ᵀ *ᵥ y) ≤ L^6 * normSq y := by
    have hv := dual_to_primal Dᵀ hf (by simpa using hD) y
    exact (dual_le c D b hu hk y).trans ((mul_le_mul_of_nonneg_left hv hu).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht (normSq_nn _)))
  have h' := (dual_to_primal _ (by positivity : 0 < L^6) h x).trans
    (mul_le_of_le_one_right (by positivity) hx)
  simp only [sq]
  exact h'

/-- The same set of rows supports (50), (52), and the signs of (54)
for every initial position on the face. Both chains use their actual
differences of inverse matrices and a single common stack. -/
theorem select {t : ℝ} (hq : 0 < q) (hc : 0 ≤ C)
    (hl : 4*Cutoff.constant C ≤ L) (ht : 1 ≤ log L)
    (ha : 0 < a) (hv : 0 < V) (hk : (k:ℝ) ≤ V) (hva : V/L^2 ≤ a^2)
    (hs : 1 ≤ s) (hs' : s ≤ L^2) (has : a^2*s^2 ≤ L^12*V)
    (hu : 0 ≤ U) (hκ : ∀ j < l, (c 0).κ j ≤ U) (hf : 0 < F)
    (hD : ∀ x, normSq (D *ᵥ x) ≤ F*normSq x) (hUF : U*F ≤ L^6)
    (ht' : 0 < t) (hcharge : ∀ i, (∑ b, charge c D t b i) ≤ 1)
    (h : ∀ b, LocalTests c D b q L (a^2) C) :
    let K := Cutoff.constant C
    ∃ S : Finset (Fin k), ((univ \ S).card:ℝ) ≤ (32*K^2+4*K)*a^2*s ∧
      Fall.Selected (operator c D 0) S L a K s ∧ Fall.Selected (operator c D 1) S L a K s ∧
      (∃ G₀ G₁, G₀ + G₁ = trajectory c D 0 S 0 - trajectory c D 0 S l ∧
        Fall.Columns G₀ G₁ L a K V s) ∧
      ∀ θ : ℝ, 0 < θ → ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ 1) →
      ∃ w : Vertex n, let ξ := point w - x
        let z := fun b => trajectory c D b S 0 *ᵥ ξ
        (∀ i, |(stack c D t *ᵥ ξ) i| ≤ 5184) ∧ -(∑ j ∈ S, z 1 j) ≤ 0 ∧
        (∑ j ∈ S, z 0 j ^ 2) + (∑ j ∈ S, z 1 j ^ 2) ≤
          4*5184^2*((1+80*K^2)*Real.log L*a^2) + 4*S.card*(t*5184)^2 ∧
        (((Fall.big S (z 0) θ).card:ℝ) + (Fall.big S (z 1) θ).card)*θ^4 ≤
          6*5184^4*((1+96*K^2)*a^2) + 2*θ^2*S.card*(t*5184)^2 := by
  have hc' := constant_ge hc
  have hl' : 0 < L := by linarith only [hc',hl]
  have h43 (b) := estimate43 c D b hq hl' (sq_nonneg a) hc (h b)
  obtain ⟨S,hS,h₀,h₁,hG⟩ := (h43 0).pair (h43 1) hc' hl ht ha hv hk hva hs hs' has
    (operator_le c D 0 hl' hu hκ hf hD hUF)
  have hH (i) : (∑ j, (stack c D t j i)^2) ≤ 1 :=
    (stack_column c D t i).trans_le (hcharge i)
  obtain ⟨G₀,G₁,he,hcols⟩ := hG (stack c D t) (fun i => by
    simpa only [sq,dotProduct,Matrix.col,transpose_apply] using hH i)
  rw [← difference_identity,sum_range_sub'] at he
  exact ⟨S,hS,h₀,h₁,⟨G₀,G₁,he,hcols⟩,
    fun θ hθ x hx => h₀.sign54 h₁ ha ht hθ (chain c D t ht' 0 S) (chain c D t ht' 1 S) x hx hH⟩

end Slicing.Manuscript.MatrixDrop.TwoChains
end
end

@[expose] public section

/-! # An alternative continuous comparison for (43)

For u = s² ‖z‖², the expression log(1+u) − 2u/(1+u)
is the negative derivative of log(1+s² ‖z‖²)/s times s².
Subtracting a small multiple of log²/(1 + 4γ log) from the
potential absorbs the large logarithms in the penalty (8).
-/

noncomputable section
namespace Slicing.Manuscript.MatrixDrop.Cutoff.Tilt
open Finset Real
variable {γ x y a u v s : ℝ}

def loss (γ x : ℝ) := γ*x^2/(1+4*γ*x)
def P (γ x : ℝ) := x - loss γ x
def slope (γ x : ℝ) := 1 - (2*γ*x + 4*γ^2*x^2)/(1+4*γ*x)^2
def h (a s : ℝ) := log (1+s^2*a)
def frac (u : ℝ) := 2*u/(1+u)
def residual (γ a s : ℝ) := P γ (h a s) - frac (s^2*a) - γ*h a s

theorem P_lower (hg : 0 ≤ γ) (hx : 0 ≤ x) : x ≤ 2*P γ x := by
  have h : loss γ x ≤ x/2 := by
    rw [loss,div_le_iff₀ (by positivity)]
    linarith only [hx,mul_nonneg hg (sq_nonneg x)]
  unfold P
  linarith only [h]

theorem P_nn (hg : 0 ≤ γ) (hx : 0 ≤ x) : 0 ≤ P γ x := by
  linarith only [P_lower hg hx,hx]

theorem P_incr (hg : 0 ≤ γ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
    P γ x ≤ P γ y ∧ P γ y - P γ x ≤ y-x := by
  have h₁ : loss γ x ≤ loss γ y := by
    rw [loss,loss,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 ≤ γ*(y-x)*(x+y+4*γ*x*y) from
      mul_nonneg (mul_nonneg hg (sub_nonneg.mpr hxy)) (by positivity)]
  have h₂ : loss γ y ≤ loss γ x + (y-x) := by
    unfold loss
    rw [div_le_iff₀ (by positivity),add_mul]
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    linarith only [show 0 ≤ (y-x)*(1+3*γ*(x+y)+12*γ^2*x*y) from
      mul_nonneg (sub_nonneg.mpr hxy) (by positivity)]
  unfold P
  constructor <;> linarith only [h₁,h₂]

theorem P_le (hg : 0 ≤ γ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hxy : x ≤ y+u) : P γ x - P γ y ≤ u := by
  rcases le_total x y with hh|hh
  · exact (sub_nonpos.mpr (P_incr hg hx hy hh).1).trans hu
  · exact (P_incr hg hy hx hh).2.trans (sub_le_iff_le_add'.mpr hxy)

theorem P_deriv (hg : 0 ≤ γ) (hx : 0 ≤ x) :
    HasDerivAt (P γ) (slope γ x) x := by
  have h := hasDerivAt_id' x
  have hq := ((h.fun_pow 2).const_mul γ).fun_div
    ((h.const_mul (4*γ)).const_add 1) (by positivity)
  convert h.fun_sub hq using 1
  · rfl
  unfold slope
  ring

theorem h_nn (ha : 0 ≤ a) (s : ℝ) : 0 ≤ h a s :=
  log_nonneg (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ha))

theorem frac_nn (hu : 0 ≤ u) : 0 ≤ frac u := by unfold frac; positivity

theorem frac_le (hu : 0 ≤ u) : frac u ≤ 2 ∧ frac u ≤ 2*u := by
  unfold frac
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · exact div_le_self (by positivity) (le_add_of_nonneg_right hu)

theorem slope_le (hg : 0 ≤ γ) (hx : 0 ≤ x) : 1-slope γ x ≤ 2*γ*x := by
  unfold slope
  rw [sub_sub_cancel,div_le_iff₀ (by positivity)]
  linarith only [show 0 ≤ 12*γ^2*x^2+32*γ^3*x^3 by positivity]

theorem slope_residual (hg : 0 ≤ γ) (ha : 0 ≤ a) (s : ℝ) :
    P γ (h a s) - slope γ (h a s)*frac (s^2*a) ≤
      residual γ a s + 10*γ*P γ (h a s) := by
  have hx := h_nn ha s
  have hu := mul_nonneg (sq_nonneg s) ha
  have hl := (mul_le_mul_of_nonneg_right (slope_le hg hx) (frac_nn hu)).trans
    (mul_le_mul_of_nonneg_left (frac_le hu).1 (by positivity))
  unfold residual
  linarith only [hl,mul_le_mul_of_nonneg_left (P_lower hg hx) hg]

theorem value_deriv (hg : 0 ≤ γ) (ha : 0 ≤ a) (hs : 0 < s) :
    HasDerivAt (fun t => P γ (h a t))
      (slope γ (h a s) * frac (s^2*a) / s) s := by
  have hx := h_nn ha s
  have he := ((((hasDerivAt_id' s).fun_pow 2).mul_const a).const_add 1).log (by positivity)
  convert (P_deriv hg hx).comp s he using 1
  · rfl
  unfold frac
  simp only [Nat.cast_ofNat,Nat.add_one_sub_one,pow_one,mul_one]
  field_simp

end Slicing.Manuscript.MatrixDrop.Cutoff.Tilt
end
end

@[expose] public section

/-! # Descent between adjacent heights
The integrating factor is fixed by the coefficient of the linear
penalty. Its product over the whole chain telescopes.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop.Cutoff.Tilt
open Finset Real
variable {γ A E α s t : ℝ} {k d : ℕ}

theorem descent (Q G : ℝ → ℝ) (ht : 0 < t) (hs : t ≤ s)
    (ha : 0 ≤ α) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hd : ∀ r, 0 < r → HasDerivAt Q (G r) r)
    (hres : ∀ r ∈ Set.Icc t s, Q r - r*G r ≤ α*Q r + A*r^2 + E) :
    exp (α*log t) * (Q t/t) ≤ exp (α*log s) * (Q s/s + A*s + E/t) := by
  let W (r : ℝ) := exp (α*log r)
  let f (r : ℝ) := W r * (Q r/r) + W s*(A*r-E/r)
  let f' (r : ℝ) := W r*(α*Q r+r*G r-Q r)/r^2 + W s*(A*r^2+E)/r^2
  have hf (r : ℝ) (hr : 0 < r) : HasDerivAt f (f' r) r := by
    have hi := hasDerivAt_id' r
    have hw := ((hi.log hr.ne').const_mul α).exp
    have hq := (hd r hr).fun_div hi hr.ne'
    have he := ((hi.const_mul A).fun_sub ((hasDerivAt_const r E).fun_div hi hr.ne')).const_mul (W s)
    convert (hw.fun_mul hq).fun_add he using 1
    · unfold f' W
      field_simp
      ring
  have hm : MonotoneOn f (Set.Icc t s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc t s)
      (fun r hr => (hf _ (ht.trans_le hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => (hf _ (ht.trans_le (interior_subset hr).1)).hasDerivWithinAt) ?_
    intro r h
    have hr := interior_subset h
    have hw : W r ≤ W s := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (log_le_log (ht.trans_le hr.1) hr.2) ha)
    have hpos : 0 ≤ W r := exp_nonneg _
    unfold f'
    rw [← add_div]
    refine div_nonneg ?_ (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left (hres r hr) hpos,
      mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ A*r^2+E)]
  have h := hm (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
  unfold f W at h
  have hs' := ht.trans_le hs
  linarith only [h,show 0 ≤ exp (α*log s)*(A*t + E/s) by positivity]

def value (γ : ℝ) (w : Fin k → ℝ) (Z : Rows k d) (r : ℝ) :=
  ∑ j, w j * P γ (h (normSq (Z.row j)) r)

def test (γ : ℝ) (w : Fin k → ℝ) (Z : Rows k d) (r : ℝ) :=
  ∑ j, w j * residual γ (normSq (Z.row j)) r

variable {w : Fin k → ℝ}

theorem H_le (Z : Rows k d) (hg : 0 ≤ γ) (hw : ∀ j, 1 ≤ w j) (s : ℝ) :
    H Z s ≤ 2*value γ w Z s := by
  rw [value,mul_sum]
  exact sum_le_sum fun j _ => (P_lower hg (h_nn (normSq_nn _) s)).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (P_nn hg (h_nn (normSq_nn _) s))
      (hw j)) (by norm_num))

theorem step (Z : Rows k d) (hg : 0 ≤ γ) (hw : ∀ j, 1 ≤ w j)
    (ht : 0 < t) (hs : t ≤ s) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hres : ∀ r ∈ Set.Icc t s, test γ w Z r ≤ A*r^2 + E) :
    exp (10*γ*log t) * (value γ w Z t/t) ≤
    exp (10*γ*log s) * (value γ w Z s/s + A*s + E/t) := by
  let a j := normSq (Z.row j)
  let g (j : Fin k) (r : ℝ) := slope γ (h (a j) r)*frac (r^2*a j)/r
  let G (r : ℝ) := ∑ j, w j*g j r
  refine descent _ G ht hs (by positivity) hA hE ?_ ?_
  · intro r hr
    exact HasDerivAt.fun_sum fun j _ => (value_deriv hg (normSq_nn _) hr).const_mul (w j)
  intro r hr
  have hr' := ht.trans_le hr.1
  have h (j : Fin k) (_ : j ∈ univ) : w j*P γ (h (a j) r) - r*(w j*g j r) ≤
      w j*residual γ (a j) r + 10*γ*(w j*P γ (h (a j) r)) := by
    have hw' := zero_le_one.trans (hw j)
    have hh := mul_le_mul_of_nonneg_left (slope_residual hg (normSq_nn (Z.row j)) r) hw'
    unfold g
    rw [mul_left_comm r,mul_div_cancel₀ _ hr'.ne']
    unfold a
    linarith only [hh]
  have hu := sum_le_sum h
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,← mul_sum] at hu
  change value γ w Z r - r*G r ≤ test γ w Z r + 10*γ*value γ w Z r at hu
  linarith only [hu,hres r hr]

end Slicing.Manuscript.MatrixDrop.Cutoff.Tilt
end
end

@[expose] public section

/-! # From the residual test to the one-block logarithmic estimate
Only the omitted indices need the upper bound frac(u) ≤ 2.
On remaining indices use frac(u) ≤ 2u.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop.Cutoff.Tilt
open Finset Real
variable {γ s C b r : ℝ} {k d : ℕ} {w : Fin k → ℝ}

theorem one_block (Z : Rows k d) (O : Finset (Fin k))
    (hg : 0 ≤ γ) (hg' : γ ≤ 1/8) (hw : ∀ j, 1 ≤ w j ∧ w j ≤ 2)
    (hr : (O.card:ℝ) ≤ r)
    (htest : test γ w Z s ≤ C*(r+s^2*b))
    (hrem : (∑ j ∈ univ \ O, normSq (Z.row j)) ≤ C*b)
    (hc : 0 ≤ C) (hb : 0 ≤ b) :
    H Z s ≤ (20+20*C)*(r+s^2*b) := by
  let x j := normSq (Z.row j)
  let f j := w j * frac (s^2*x j)
  have hw' (j) := zero_le_one.trans (hw j).1
  have hr' := (Nat.cast_nonneg _).trans hr
  have h₁ : ∑ j ∈ O, f j ≤ 4*r := by
    have h (j) (_ : j ∈ O) : f j ≤ 4 :=
      (mul_le_mul (hw j).2 (frac_le (mul_nonneg (sq_nonneg _) (normSq_nn _))).1
        (frac_nn (mul_nonneg (sq_nonneg _) (normSq_nn _))) (by norm_num)).trans_eq (by norm_num)
    have hu := sum_le_sum h
    rw [sum_const,nsmul_eq_mul] at hu
    linarith only [hu,hr]
  have h₂ : ∑ j ∈ univ \ O, f j ≤ 4*s^2*(C*b) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hrem (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    unfold f x
    have h := mul_nonneg (sq_nonneg s) (normSq_nn (Z.row j))
    apply (mul_le_mul (hw j).2 (frac_le h).2 (frac_nn h) (by norm_num)).trans_eq
    ring
  have hs := add_le_add h₂ h₁
  rw [sum_sdiff (subset_univ _)] at hs
  have hi (j) (_ : j ∈ univ) : w j * h (x j) s / 4 ≤
      w j * residual γ (x j) s + f j := by
    unfold residual f
    have hz := h_nn (normSq_nn (Z.row j)) s
    have h' := mul_le_mul_of_nonneg_right hg' hz
    unfold x
    linarith only [mul_le_mul_of_nonneg_left h' (hw' j),
      mul_le_mul_of_nonneg_left (P_lower hg hz) (hw' j),mul_nonneg (hw' j) hz]
  have hsum := sum_le_sum hi
  rw [← sum_div,sum_add_distrib] at hsum
  change (∑ j, w j * h (x j) s)/4 ≤ test γ w Z s + ∑ j, f j at hsum
  have hh : H Z s ≤ ∑ j, w j * h (x j) s := sum_le_sum fun j _ =>
    le_mul_of_one_le_left (h_nn (normSq_nn _) _) (hw j).1
  linarith only [hh,hsum,hs,htest,hr',mul_nonneg hc hr',mul_nonneg (sq_nonneg s) hb]

theorem change (X Y : Rows k d) (I : Finset (Fin k)) (hs : 0 < s)
    (hg : 0 ≤ γ) (hw : ∀ j, 1 ≤ w j ∧ w j ≤ 2) :
    value γ w (X+Y) (max 1 s)/(max 1 s) ≤
      value γ w X (max 1 s)/(max 1 s) + 2*fee Y s I := by
  let r := max 1 s
  have hr : 0 < r := hs.trans_le (le_max_right _ _)
  let g (j : Fin k) :=
    w j*P γ (h (normSq ((X+Y).row j)) r) - w j*P γ (h (normSq (X.row j)) r)
  have shift (j : Fin k) (u : ℝ) (hu : 0 ≤ u)
      (hxy : h (normSq ((X+Y).row j)) r ≤ h (normSq (X.row j)) r + u) :
      g j ≤ 2*u := by
    unfold g
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (P_le hg (h_nn (normSq_nn _) _)
      (h_nn (normSq_nn _) _) hu hxy) (zero_le_one.trans (hw j).1)).trans
      (mul_le_mul_of_nonneg_right (hw j).2 hu)
  have h₁ : (∑ j ∈ I, g j) ≤ (2*(r/s)) * (3*I.card+H Y s) := by
    have hp (j : Fin k) := h_nn (normSq_nn (Y.row j)) s
    have hh (j : Fin k) (_ : j ∈ I) :
        g j ≤ (2*(r/s)) * (3 + log (1+s^2*normSq (Y.row j))) := by
      rw [mul_assoc]
      exact shift j _ (mul_nonneg (div_nonneg hr.le hs.le)
        (add_nonneg (by norm_num) (hp j))) (log_omit (X.row j) (Y.row j) hs)
    refine (sum_le_sum hh).trans ?_
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (I.card:ℝ)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) fun j _ _ => hp j)) (by positivity)
  have h₂ : (∑ j ∈ univ \ I, g j) ≤ 2*(2*r)*lengths Y I := by
    rw [lengths,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    exact shift j _ (by positivity) (log_change (X.row j) (Y.row j) hr.le)
  have h₃ := add_le_add h₁ h₂
  rw [add_comm (∑ j ∈ I, g j),sum_sdiff (subset_univ I)] at h₃
  unfold g at h₃
  rw [sum_sub_distrib] at h₃
  change value γ w (X+Y) r - value γ w X r ≤ _ at h₃
  change value γ w (X+Y) r / r ≤ value γ w X r / r + _
  rw [fee,div_le_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne']
  linarith only [h₃,show 2*((3*(I.card:ℝ)+H Y s)/s+2*lengths Y I)*r =
      2*(r/s) * (3*(I.card:ℝ)+H Y s) + 2*(2*r)*lengths Y I by ring]

end Slicing.Manuscript.MatrixDrop.Cutoff.Tilt
end
end

@[expose] public section

/-! # Summing the residual tests

The same scalar integrand is used once at the block height and throughout
the interval between two successive heights. No estimate of the full
matrix logarithm occurs among the hypotheses.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop.Cutoff.Tilt
open Matrix Finset Real Insertions
variable {n d e k l : ℕ} {q C B : ℝ}
variable {Z : ℕ → Rows k d} {Y : ℕ → Rows n e} {s b : ℕ → ℝ}

structure Tests (Z : ℕ → Rows k d) (Y : ℕ → Rows n e) (s b : ℕ → ℝ)
    (l : ℕ) (q C B : ℝ) where
  O : ℕ → Finset (Fin k)
  r : ℕ → ℝ
  u : ℕ → ℝ
  γ : ℝ
  w : Fin k → ℝ
  scale : ∀ j < l, s j ≤ u j ∧ u j ≤ 8*s j ∧ u (j+1) ≤ 3/4*u j
  endpoint : 0 ≤ u l
  heights : ∀ j < l, max 1 (s (j+1)) ≤ max 1 (s j)
  gamma : 0 ≤ γ ∧ γ ≤ 1/8
  weights : ∀ j, 1 ≤ w j ∧ w j ≤ 2
  maxlog : ∀ j < l, 10*γ*log (max 1 (s j)) ≤ C
  card : ∀ j < l, ((O j).card:ℝ) ≤ r j
  total : ∑ j ∈ range l, r j/s j ≤ C*B
  squares : ∀ j < l, (∑ i ∈ univ \ O j, normSq ((Z j).row i)) ≤ C*b j
  lengths_sq : ∀ j < l, (lengths (Z j) (O j))^2 ≤ r j*b j
  block_test : ∀ j < l, test γ w (Z j) (s j) ≤ C*(r j+(s j)^2*b j)
  interval_test : ∀ j < l, ∀ v ∈ Set.Icc (max 1 (s (j+1))) (max 1 (s j)),
      test γ w (accum Z (j+1)) v ≤
        C*q*frobSq (accum Y (j+1))*v^2 + r j/s j*max 1 (s (j+1))

def V (g : Tests Z Y s b l q C B) (j : ℕ) :=
  exp (10*g.γ*log (max 1 (s j))) * (value g.γ g.w (accum Z j) (max 1 (s j))/max 1 (s j))

theorem charge (g : Tests Z Y s b l q C B)
    (hq : 0 < q) (hc : 0 ≤ C) (j : ℕ) (hj : j < l) (hs : 0 < s j) (hb : 0 ≤ b j) :
    V g (j+1) - V g j ≤ exp C *
      (2*((5+(20+20*C))*(g.r j/s j) + (1+(20+20*C))*(s j*b j)) +
        C*q*(s j*frobSq (accum Y (j+1)))) := by
  let t := max 1 (s (j+1))
  let a := max 1 (s j)
  let W := exp (10*g.γ*log a)
  let A := C*q*frobSq (accum Y (j+1))
  let F := fee (Z j) (s j) (g.O j)
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have hw : 0 ≤ W := exp_nonneg _
  have hr : 0 ≤ g.r j/s j := div_nonneg ((Nat.cast_nonneg _).trans (g.card j hj)) hs.le
  have ha : 0 ≤ A := mul_nonneg (mul_nonneg hc hq.le) (frob_nn _)
  have hf : 0 ≤ F := fee_nn _ _ hs
  have hg : V g (j+1) - V g j ≤ W*(2*(F+g.r j/s j)+A*s j) := by
    have hinc := change (accum Z j) (Z j) (g.O j) hs g.gamma.1 g.weights
    rw [← accum_next] at hinc
    change value g.γ g.w (accum Z (j+1)) a / a ≤ value g.γ g.w (accum Z j) a / a + 2*F at hinc
    by_cases hh : 1 ≤ s j
    · have h := step (accum Z (j+1)) g.gamma.1 (fun i => (g.weights i).1)
        ht (g.heights j hj) ha (mul_nonneg hr ht.le) (g.interval_test j hj)
      rw [mul_div_cancel_right₀ _ ht.ne'] at h
      change V g (j+1) ≤ W*(value g.γ g.w (accum Z (j+1)) a/a + A*a + g.r j/s j) at h
      have he : A*a = A*s j := by rw [show a = s j from max_eq_right hh]
      rw [he] at h
      change V g (j+1) - W*(value g.γ g.w (accum Z j) a/a) ≤ _
      linarith only [h,mul_le_mul_of_nonneg_left hinc hw,mul_nonneg hw hr]
    · have he : t = a := le_antisymm (g.heights j hj)
        ((max_eq_left (le_of_not_ge hh)).trans_le (le_max_left _ _))
      have h : V g (j+1) = W*(value g.γ g.w (accum Z (j+1)) a/a) := by
        unfold V
        rw [show max 1 (s (j+1)) = a from he]
      rw [h]
      change _ - W*(value g.γ g.w (accum Z j) a/a) ≤ _
      linarith only [mul_le_mul_of_nonneg_left hinc hw,mul_nonneg hw hr,
        mul_nonneg hw (mul_nonneg ha hs.le)]
  apply hg.trans
  have h46 := one_block _ _ g.gamma.1 g.gamma.2 g.weights (g.card j hj)
    (g.block_test j hj) (g.squares j hj) hc hb
  have hl := insertion _ _ hs (g.card j hj) hb h46 (g.lengths_sq j hj)
  refine mul_le_mul (exp_le_exp.mpr (g.maxlog j hj)) ?_ (by positivity) (exp_nonneg _)
  unfold A F
  linarith only [hl]

def result (C : ℝ) :=
  2*exp C * (2*((5+(20+20*C))*C + (1+(20+20*C))) + 640*C)

theorem control (g : Tests Z Y s b l q C B) {F : ℝ}
    (hq : 0 < q) (hc : 0 ≤ C) (hB : 0 ≤ B) (hf : 0 ≤ F)
    (hs : ∀ j < l, 0 < s j) (ht : s l ≤ 1)
    (hb : ∀ j < l, 0 ≤ b j) (h44 : ∑ j ∈ range l, s j*b j ≤ F)
    (hY : ∀ j < l, q*frobSq (Y j) ≤ b j) :
    H (accum Z l) 1 ≤ result C * (B+F) := by
  have h₀ : q*(∑ j ∈ range l, s j*frobSq (Y j)) ≤ F := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) h44
    intro j hj
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hY j (mem_range.mp hj)) (hs j (mem_range.mp hj)).le
  have hg : C*q*(∑ j ∈ range l, s j*frobSq (accum Y (j+1))) ≤ 640*C*F := by
    refine (mul_le_mul_of_nonneg_left (quadratic_sum Y s g.u hs g.endpoint g.scale)
      (mul_nonneg hc hq.le)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₀ hc]
  have vz : V g 0 = 0 := by
    simp [V,accum_zero,value,P,loss,h,normSq,dotProduct,Matrix.row]
  have hsum := sum_le_sum (s := range l) fun j hj => charge g hq hc j (mem_range.mp hj)
    (hs j (mem_range.mp hj)) (hb j (mem_range.mp hj))
  rw [sum_range_sub,vz,sub_zero,← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum] at hsum
  have ve : value g.γ g.w (accum Z l) 1 = V g l := by simp [V,max_eq_left ht]
  have h := H_le (accum Z l) g.gamma.1 (fun j => (g.weights j).1) 1
  rw [ve] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [result,← mul_assoc,mul_assoc (2*exp C)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hr₁ := mul_le_mul_of_nonneg_left g.total (by positivity : 0 ≤ 5+(20+20*C))
  have hβ := mul_le_mul_of_nonneg_left h44 (by positivity : 0 ≤ 1+(20+20*C))
  linarith only [hg,hr₁,hβ,show 0 ≤ (5+(20+20*C))*C*F by positivity,
    show 0 ≤ (2*(1+(20+20*C))+640*C)*B by positivity]

end Slicing.Manuscript.MatrixDrop.Cutoff.Tilt
end
end

@[expose] public section

/-! # The residual comparison implies (43)
The test may include extra rows, and use regularized denominators.
D is the final matrix containing just the unmarked ordinary falls.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop.TwoChains
open Matrix Finset Real Insertions Cutoff
variable {k k' n m l d : ℕ} {q C A L δ : ℝ}
variable (c : Fin 2 → Insertions n m l) (D : Rows k n) (E : Rows k' n)
variable (X : Fin (size n k l) → Fin d → ℝ) (b : Fin 2)

structure Restriction (D : Rows k n) (E : Rows k' n) where
  keep : Fin k ↪ Fin k'
  weight : Fin k → ℝ
  coeff : ∀ i, (weight i)^2 ≤ 2
  rows : ∀ i j, D i j = weight i * E (keep i) j

theorem Restriction.log (h : Restriction D E) (Y : Rows n d) :
    Cutoff.H (D*Y) 1 ≤ 2*Cutoff.H (E*Y) 1 := by
  let f (j : Fin k') := Real.log (1+normSq ((E*Y).row j))
  have hrow (i : Fin k) :
      (D*Y).row i = h.weight i • (E*Y).row (h.keep i) := by
    funext z
    simp only [Matrix.row,mul_apply,h.rows,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
  have hu (i : Fin k) (_ : i ∈ univ) :
      Real.log (1+normSq ((D*Y).row i)) ≤ 2*f (h.keep i) := by
    rw [hrow,normSq_smul]
    let x := normSq ((E*Y).row (h.keep i))
    have hx := normSq_nn ((E*Y).row (h.keep i))
    have hh : 1+(h.weight i)^2*x ≤ (1+x)^2 := by
      linarith only [mul_le_mul_of_nonneg_right (h.coeff i) hx,sq_nonneg x]
    have hx' : 0 ≤ x := hx
    have hl := log_le_log (by positivity : 0 < 1+(h.weight i)^2*x) hh
    rw [log_pow,Nat.cast_ofNat] at hl
    exact hl
  have hs : ∑ i, f (h.keep i) ≤ ∑ j, f j := by
    rw [← sum_map]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
      log_nonneg (le_add_of_nonneg_right (normSq_nn _))
  have hsum := sum_le_sum hu
  rw [← mul_sum] at hsum
  simp only [Cutoff.H,one_pow,one_mul]
  exact hsum.trans (mul_le_mul_of_nonneg_left hs (by norm_num))

/-- The partial-sum bound in (45) may use (∑ b_K)², even when
the different displacement blocks cancel. -/
def majorant (B : ℕ → ℝ) (i : ℕ) : Rows 1 1 := Matrix.of fun _ _ => √(B i)

theorem majorant_sq (B : ℕ → ℝ) (i : ℕ) (h : 0 ≤ B i) :
    frobSq (majorant B i) ≤ B i := by
  simp [majorant,frobSq,Matrix.col,normSq,dotProduct,Real.mul_self_sqrt h]

theorem majorant_accum (B : ℕ → ℝ) (j : ℕ) :
    frobSq (accum (majorant B) j) = (∑ i ∈ range j, √(B i))^2 := by
  simp [accum,majorant,frobSq,Matrix.col,normSq,dotProduct,Matrix.sum_apply,sq]

def ResidualTests (q L A C : ℝ) : Prop :=
  ∀ δ : ℝ, 1/L^3 ≤ δ → δ ≤ L^6 →
  ∀ X : Fin (size n k l) → Fin (size n k l) → ℝ,
    (∀ p < l, ∀ z : Fin n → ℝ, normSq ((block n k l X b p)ᵀ *ᵥ z) ≤
      (L^153)^2 * normSq z) →
    ∃ k' : ℕ, ∃ E : Rows k' n, Nonempty (Restriction D E) ∧
    Nonempty (Tilt.Tests (fun j => E * disp c X b j) (majorant (square c X b q))
      (height c b q δ) (square c X b q) l 1 C (A/δ))

theorem estimate43_residual (hq : 0 < q) (hl : 0 < L) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (h : ResidualTests c D b q L A C) :
    Fall.Estimate43 (operator c D b) L A (2*Tilt.result C) := by
  apply Fall.estimate43_of_matrix
  intro δ hδ hδ' X hX
  have hd := lt_of_lt_of_le (by positivity : 0 < 1/L^3) hδ
  obtain ⟨k',E,⟨he⟩,⟨g⟩⟩ := h δ hδ hδ' X (fun _ hp => block_op n k l X b hp hX)
  have hu := Tilt.control g zero_lt_one hc (div_nonneg ha hd.le)
    (mul_nonneg hd.le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    (height_pos c b hq hd) (by simp [height]) (square_nonneg c X b hq)
    (block44 c X b hq hd) (fun i hi => by
      rw [one_mul]
      exact majorant_sq _ _ (square_nonneg c X b hq i hi))
  have hh := Restriction.log D E he (accum (disp c X b) l)
  rw [accum,Matrix.mul_sum,Matrix.mul_sum] at hh
  rw [← accum_log,mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

end Slicing.Manuscript.MatrixDrop.TwoChains
end
end

@[expose] public section

/-! # Three collections in (43)
The two initial differences may use their own omitted row lists.
Only subsequent differences need the simultaneous residual comparison.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop.TwoChains
open Matrix Finset Real Insertions Cutoff
variable {k n m l d : ℕ} {q C A L δ : ℝ}

theorem h_add (X Y : Rows k d) :
    Cutoff.H (X+Y) 1 ≤ 2*(Cutoff.H X 1 + Cutoff.H Y 1) := by
  simp only [Cutoff.H,one_pow,one_mul,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  let x := X.row i
  let y := Y.row i
  have hx := normSq_nn x
  have hy := normSq_nn y
  have hs : normSq (x+y) ≤ 2*(normSq x + normSq y) := by
    rw [sq_add]
    linarith only [normSq_cross x y]
  have hm : 1+normSq (x+y) ≤ ((1+normSq x)*(1+normSq y))^2 := by
    have he : 1+normSq x + normSq y ≤ (1+normSq x)*(1+normSq y) := by
      linarith only [mul_nonneg hx hy]
    linarith only [hs,sq_nonneg ((1+normSq x)*(1+normSq y)-1),he]
  have h := log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (normSq_nn _)) hm
  rw [log_pow,log_mul (by positivity) (by positivity),Nat.cast_ofNat] at h
  exact h

theorem h_triple (X : Fin 3 → Rows k d) {A : ℝ} (h : ∀ i, Cutoff.H (X i) 1 ≤ A) :
    Cutoff.H (∑ i, X i) 1 ≤ 10*A := by
  rw [Fin.sum_univ_three]
  linarith only [h 0,h 1,h 2,h_add (X 0+X 1) (X 2),h_add (X 0) (X 1)]

variable (c : Fin 2 → Insertions n m l) (D : Rows k n) (b : Fin 2)

def slice (G : ℕ → Rows n d) (p : ℕ) := (c b).factorL p * G p

def sqBudget (G : ℕ → Rows n d) (q : ℝ) (p : ℕ) := q*(c b).κ p*frobSq (G p)

/-- Each colour admits its own auxiliary row set I and omissions. -/
def Collection (tag : ℕ → Fin 3) (i : Fin 3) (q L A C : ℝ) : Prop :=
  ∀ δ : ℝ, 1/L^3 ≤ δ → δ ≤ L^6 →
  ∀ G : ℕ → Rows n (size n k l), (∀ j, tag j ≠ i → G j = 0) →
    (∀ p < l, ∀ z, normSq ((G p)ᵀ *ᵥ z) ≤ (L^153)^2 * normSq z) →
    ∃ k' : ℕ, ∃ E : Rows k' n, Nonempty (Restriction D E) ∧
    Nonempty (Tilt.Tests (fun j => E * slice c b G j) (majorant (sqBudget c b G q))
      (height c b q δ) (sqBudget c b G q) l 1 C (A/δ))

theorem collection_estimate {tag : ℕ → Fin 3} {i : Fin 3}
    (hq : 0 < q) (hl : 0 < L) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (h : Collection c D b tag i q L A C)
    (hδ : 1/L^3 ≤ δ) (hδ' : δ ≤ L^6)
    (G : ℕ → Rows n (size n k l)) (hG : ∀ j, tag j ≠ i → G j = 0)
    (hop : ∀ p < l, ∀ z, normSq ((G p)ᵀ *ᵥ z) ≤ (L^153)^2 * normSq z) :
    Cutoff.H (D*accum (slice c b G) l) 1 ≤
      2*Tilt.result C*(A/δ + δ * ∑ p ∈ range l, frobSq (G p)) := by
  have hd := lt_of_lt_of_le (by positivity : 0 < 1/L^3) hδ
  obtain ⟨k',E,⟨he⟩,⟨g⟩⟩ := h δ hδ hδ' G hG hop
  have hb (j) (hj : j < l) : 0 ≤ sqBudget c b G q j :=
    mul_nonneg (mul_pos hq ((c b).pos j hj)).le (frob_nn _)
  have h44 : ∑ j ∈ range l, height c b q δ j*sqBudget c b G q j ≤
      δ * ∑ j ∈ range l, frobSq (G j) := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hk := (c b).pos j (mem_range.mp hj)
    rw [height,ite_eq_left (mem_range.mp hj),sqBudget,← mul_assoc,div_mul_cancel₀ _ (mul_pos hq hk).ne']
  have hu := Tilt.control g zero_lt_one hc (div_nonneg ha hd.le)
    (mul_nonneg hd.le (sum_nonneg fun _ _ => frob_nn _))
    (height_pos c b hq hd) (by simp [height]) hb h44 (fun i hi => by
      rw [one_mul]
      exact majorant_sq _ _ (hb i hi))
  have hh := Restriction.log D E he (accum (slice c b G) l)
  rw [accum,← Matrix.mul_sum] at hu
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

theorem estimate43_partition (tag : ℕ → Fin 3) (hq : 0 < q) (hl : 0 < L)
    (ha : 0 ≤ A) (hc : 0 ≤ C)
    (h : ∀ i, Collection c D b tag i q L A C) :
    Fall.Estimate43 (operator c D b) L A (10*(2*Tilt.result C)) := by
  apply Fall.estimate43_of_matrix
  intro δ hδ hδ' X hX
  have hd := lt_of_lt_of_le (by positivity : 0 < 1/L^3) hδ
  let G (i : Fin 3) (j : ℕ) := if tag j = i then block n k l X b j else 0
  have he : accum (imageBlock c D X b) l = ∑ i, D*accum (slice c b (G i)) l := by
    simp only [accum,Matrix.mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_eq_single (tag p) _ (by simp)]
    · simp [slice,G,imageBlock,disp]
    · intro i _ hne
      simp [slice,G,Ne.symm hne]
  rw [← accum_log,he,mul_assoc]
  refine h_triple _ fun i => ?_
  have hG (j) (hji : tag j ≠ i) : G i j = 0 := by simp [G,hji]
  have hop (p) (hp : p < l) (z) :
      normSq ((G i p)ᵀ *ᵥ z) ≤ (L^153)^2 * normSq z := by
    unfold G
    split
    · exact block_op n k l X b hp hX z
    · simpa [normSq,dotProduct] using mul_nonneg (sq_nonneg (L^153)) (normSq_nn z)
  have hf : ∑ p ∈ range l, frobSq (G i p) ≤ ∑ j, ∑ r, (X j r)^2 := by
    apply le_trans _ (block_total n k l X b)
    refine sum_le_sum fun p _ => ?_
    unfold G
    split
    · exact le_rfl
    · simpa [frobSq,normSq,dotProduct,Matrix.col] using frob_nn (block n k l X b p)
  have hC : 0 ≤ Tilt.result C := by unfold Tilt.result; positivity
  exact (collection_estimate c D b hq hl ha hc (h i) hδ hδ' (G i) hG hop).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf hd.le))
      (by positivity))

end Slicing.Manuscript.MatrixDrop.TwoChains
end
end

@[expose] public section

/-! # The row groups in (48)
For each group only a quadratic form bound is needed, independent
of X. The groups may overlap.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop.Cutoff
open Matrix Finset Real Insertions
variable {n d k N : ℕ} {U C r : ℝ} {I : Finset (Fin k)}

structure Groups (A : Rows k n) (I : Finset (Fin k)) (U C r : ℝ) (N : ℕ) where
  G : Fin N → Finset (Fin k)
  F : Fin N → ℝ
  nonneg : ∀ j, 0 ≤ F j
  cover : ∀ i ∈ I, ∃ j, i ∈ G j
  bound : ∀ j, ∀ z, (∑ i ∈ G j, ((A *ᵥ z) i)^2) ≤ F j * U * normSq z
  total : ∑ j, F j ≤ C
  coefficient : (∑ j, √((G j).card*F j))^2 ≤ r

variable {A : Rows k n} (g : Groups A I U C r N)
include g

theorem Groups.sum (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ I, f i ≤ ∑ j, ∑ i ∈ g.G j, f i := by
  let h (i : Fin k) (j : Fin N) := if i ∈ g.G j then f i else 0
  have hn (i j) : 0 ≤ h i j := by unfold h; split; exact hf i; exact le_rfl
  have hs (i : Fin k) (hi : i ∈ I) : f i ≤ ∑ j, h i j := by
    obtain ⟨j,hj⟩ := g.cover i hi
    exact le_trans (by simp [h,hj] : f i ≤ h i j) (single_le_sum (fun z _ => hn i z) (mem_univ j))
  refine (sum_le_sum hs).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have h' := sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ => hn i j)
  refine h'.trans_eq ?_
  simp [h]

theorem Groups.test (X : Rows n d) (j : Fin N) :
    ∑ i ∈ g.G j, normSq ((A*X).row i) ≤ g.F j * (U * frobSq X) := by
  have hh := sum_le_sum (s := univ) fun a _ => g.bound j (X.col a)
  rw [← mul_sum,mul_assoc,sum_comm] at hh
  simp only [normSq,dotProduct,Matrix.row,mul_apply]
  simp only [sq] at hh
  exact hh

theorem Groups.squares (X : Rows n d) (hU : 0 ≤ U) :
    ∑ i ∈ I, normSq ((A*X).row i) ≤ C * (U * frobSq X) := by
  have hh := sum_le_sum (s := univ) fun j _ => g.test X j
  rw [← sum_mul] at hh
  exact (g.sum _ fun _ => normSq_nn _).trans
    (hh.trans (mul_le_mul_of_nonneg_right g.total (mul_nonneg hU (frob_nn _))))

theorem Groups.lengths (X : Rows n d) (hU : 0 ≤ U) :
    (∑ i ∈ I, √(normSq ((A*X).row i)))^2 ≤ r * (U * frobSq X) := by
  let B := U * frobSq X
  have hB : 0 ≤ B := mul_nonneg hU (frob_nn _)
  have h (j : Fin N) (_ : j ∈ univ) :
      (∑ i ∈ g.G j, √(normSq ((A*X).row i))) ≤ √((g.G j).card*g.F j)*√B := by
    have h' := sum_mul_sq_le_sq_mul_sq (g.G j) (fun _ => (1:ℝ))
      (fun i => √(normSq ((A*X).row i)))
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_sqrt (normSq_nn _)] at h'
    rw [← sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (g.nonneg j)),mul_assoc]
    exact le_sqrt_of_sq_le (h'.trans (mul_le_mul_of_nonneg_left (g.test X j) (Nat.cast_nonneg _)))
  have hs := (g.sum (fun i => √(normSq ((A*X).row i))) (fun _ => sqrt_nonneg _)).trans
    (sum_le_sum h)
  rw [← sum_mul] at hs
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => sqrt_nonneg _) hs 2).trans ?_
  rw [mul_pow,sq_sqrt hB]
  exact mul_le_mul_of_nonneg_right g.coefficient hB

end Slicing.Manuscript.MatrixDrop.Cutoff

namespace Slicing.Manuscript.MatrixDrop.Cutoff
variable {l : ℕ}

def envelope (l : ℕ) (s : ℕ → ℝ) (j : ℕ) :=
  if j < l then if j = 0 then 2*s j else if j+1 = l then s j else 3/2*s j else 0

/-- The initial and terminal height may be repeated. -/
theorem envelope_spacing (s : ℕ → ℝ) (hs : ∀ j < l, 0 < s j)
    (hm : ∀ j, j+1 < l → s (j+1) ≤ s j)
    (hd : ∀ j, 0 < j → j+2 < l → 2*s (j+1) ≤ s j)
    (j : ℕ) (hj : j < l) :
    s j ≤ envelope l s j ∧ envelope l s j ≤ 8*s j ∧
    envelope l s (j+1) ≤ 3/4*envelope l s j := by
  have h := hs j hj
  by_cases h' : j+1 < l
  · have h₀ := hm j h'
    have h₁ := hs (j+1) h'
    by_cases h₂ : j = 0
    · simp only [envelope,ite_eq_left hj,ite_eq_left h',ite_eq_left h₂,
        ite_eq_right (Nat.succ_ne_zero j)]
      split <;> constructor <;> try constructor
      all_goals linarith
    by_cases h₃ : j+2 < l
    · have h₄ := hd j (by omega) h₃
      simp only [envelope,ite_eq_left hj,ite_eq_left h',ite_eq_right h₂,
        ite_eq_right (Nat.succ_ne_zero j),ite_eq_right h'.ne,ite_eq_right h₃.ne]
      constructor <;> try constructor
      all_goals linarith
    · simp only [envelope,ite_eq_left hj,ite_eq_left h',ite_eq_right h₂,
        ite_eq_right (Nat.succ_ne_zero j),ite_eq_right h'.ne,ite_eq_left (show j+1+1=l by omega)]
      constructor <;> try constructor
      all_goals linarith
  · simp only [envelope,ite_eq_left hj,ite_eq_right h',ite_eq_left (show j+1=l by omega)]
    split <;> constructor <;> try constructor
    all_goals linarith

end Slicing.Manuscript.MatrixDrop.Cutoff
end
end

@[expose] public section

/-! # The static data and the scalar comparison for (43)

The row groups, omissions and the weights of (8) may be chosen
independently of the matrix X. The comparison for X uses just
the scalar residual on one new block or one partial sum.
-/
noncomputable section
namespace Slicing.Manuscript.MatrixDrop.TwoChains
open Matrix Finset Real Insertions Cutoff
variable {k k' n m l N : ℕ} {q C A L δ : ℝ}
variable (c : Fin 2 → Insertions n m l) (D : Rows k n) (b : Fin 2)

structure Static (E : Rows k' n) (tag : ℕ → Fin 3) (i : Fin 3)
    (q C A δ : ℝ) (N : ℕ) where
  sub : Restriction D E
  O : ℕ → Finset (Fin k')
  r : ℕ → ℝ
  γ : ℝ
  w : Fin k' → ℝ
  gamma : 0 ≤ γ ∧ γ ≤ 1/8
  weights : ∀ j, 1 ≤ w j ∧ w j ≤ 2
  maxlog : ∀ j < l, 10*γ*log (max 1 (height c b q δ j)) ≤ C
  card : ∀ j < l, ((O j).card:ℝ) ≤ r j
  total : ∑ j ∈ range l, r j/height c b q δ j ≤ C*(A/δ)
  groups : ∀ j < l, tag j = i →
    Groups (E * (c b).factorL j) (univ \ O j) (q*(c b).κ j) C (r j) N

variable {c D b} {E : Rows k' n} {tag : ℕ → Fin 3} {i : Fin 3}

def Comparison (g : Static c D b E tag i q C A δ N) (L : ℝ) : Prop :=
  ∀ G : ℕ → Rows n (size n k l), (∀ j, tag j ≠ i → G j = 0) →
  (∀ p < l, ∀ z, normSq ((G p)ᵀ *ᵥ z) ≤ (L^153)^2 * normSq z) →
  let f := Tilt.test g.γ g.w
  let s := height c b q δ
  let B := sqBudget c b G q
  let Z := fun j => E * slice c b G j
  ∀ j < l,
    f (Z j) (s j) ≤ C*(g.r j + (s j)^2*B j) ∧
    ∀ v ∈ Set.Icc (max 1 (s (j+1))) (max 1 (s j)),
      f (accum Z (j+1)) v ≤ C*(∑ p ∈ range (j+1), √(B p))^2*v^2 +
        g.r j/s j*max 1 (s (j+1))

theorem Static.tests (g : Static c D b E tag i q C A δ N)
    (hq : 0 < q) (hd : 0 < δ)
    (hκ : ∀ j, j+1 < l → (c b).κ j ≤ (c b).κ (j+1))
    (hκ' : ∀ j, 0 < j → j+2 < l → 2*(c b).κ j ≤ (c b).κ (j+1))
    (hcmp : Comparison g L) (G : ℕ → Rows n (size n k l))
    (hG : ∀ j, tag j ≠ i → G j = 0)
    (hop : ∀ p < l, ∀ z, normSq ((G p)ᵀ *ᵥ z) ≤ (L^153)^2 * normSq z) :
    Nonempty (Tilt.Tests (fun j => E * slice c b G j) (majorant (sqBudget c b G q))
      (height c b q δ) (sqBudget c b G q) l 1 C (A/δ)) := by
  let s := height c b q δ
  have hs := height_pos c b hq hd
  have hm (j) (hj : j+1 < l) : s (j+1) ≤ s j := by
    unfold s
    have h : j < l := by omega
    rw [height,height,ite_eq_left hj,ite_eq_left h]
    exact div_le_div_of_nonneg_left hd.le (mul_pos hq ((c b).pos j h))
      (mul_le_mul_of_nonneg_left (hκ j hj) hq.le)
  have hmul (j) (hj : 0 < j) (hj' : j+2 < l) : 2*s (j+1) ≤ s j := by
    have h : j < l := by omega
    have h' : j+1 < l := by omega
    have hk := (c b).pos j h
    have hk' := (c b).pos (j+1) h'
    unfold s
    rw [height,height,ite_eq_left h',ite_eq_left h]
    field_simp
    exact hκ' j hj hj'
  have ht := hcmp G hG hop
  refine ⟨⟨g.O,g.r,envelope l s,g.γ,g.w,envelope_spacing s hs hm hmul,by simp [envelope],
    ?_,g.gamma,g.weights,g.maxlog,g.card,g.total,?_,?_,fun j hj => (ht j hj).1,?_⟩⟩
  · intro j hj
    by_cases hn : j+1 < l
    · exact max_le_max le_rfl (hm j hn)
    · rw [height,ite_eq_right hn,max_self]
      exact le_max_left _ _
  · intro j hj
    by_cases hi : tag j = i
    · rw [slice,← Matrix.mul_assoc,sqBudget]
      have h := (g.groups j hj hi).squares (G j) (mul_pos hq ((c b).pos j hj)).le
      exact h
    · simp [slice,hG j hi,normSq,dotProduct,Matrix.row,sqBudget,frobSq,Matrix.col]
  · intro j hj
    by_cases hi : tag j = i
    · rw [slice,← Matrix.mul_assoc,sqBudget]
      exact (g.groups j hj hi).lengths (G j) (mul_pos hq ((c b).pos j hj)).le
    · simp [slice,hG j hi,lengths,normSq,dotProduct,Matrix.row,sqBudget,frobSq,Matrix.col]
  · intro j hj v hv
    rw [majorant_accum,mul_one]
    exact (ht j hj).2 v hv

theorem logarithmic_estimate
    (hq : 0 < q) (hl : 0 < L) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hκ : ∀ j, j+1 < l → (c b).κ j ≤ (c b).κ (j+1))
    (hκ' : ∀ j, 0 < j → j+2 < l → 2*(c b).κ j ≤ (c b).κ (j+1))
    (h : ∀ i : Fin 3, ∀ δ : ℝ, 1/L^3 ≤ δ → δ ≤ L^6 →
      ∃ k' N : ℕ, ∃ E : Rows k' n, ∃ g : Static c D b E tag i q C A δ N, Comparison g L) :
    Fall.Estimate43 (operator c D b) L A (10*(2*Tilt.result C)) := by
  apply estimate43_partition _ _ _ tag hq hl ha hc
  intro i δ hδ hδ' G hG hop
  obtain ⟨k',N,E,g,hcmp⟩ := h i δ hδ hδ'
  have hd := lt_of_lt_of_le (by positivity : 0 < 1/L^3) hδ
  exact ⟨k',E,⟨g.sub⟩,g.tests hq hd hκ hκ' hcmp G hG hop⟩

def comparisonConstant (C : ℝ) := 10*(2*Tilt.result C)

theorem comparisonConstant_ge (hc : 0 ≤ C) : 1 ≤ comparisonConstant C := by
  have he := one_le_exp hc
  have hx := zero_le_one.trans he
  unfold comparisonConstant Tilt.result
  linarith only [he,show 0 ≤ exp C * (C * (730+40*C)) by positivity]

variable {a V s U F : ℝ}

/-- The same set of rows supports (50), (52), and the signs of (54)
for every initial position on the face. Both chains use their actual
differences of inverse matrices and a single common stack. -/
theorem select_of_comparison {t : ℝ} (hq : 0 < q) (hc : 0 ≤ C)
    (hl : 4*comparisonConstant C ≤ L) (ht : 1 ≤ log L)
    (ha : 0 < a) (hv : 0 < V) (hk : (k:ℝ) ≤ V) (hva : V/L^2 ≤ a^2)
    (hs : 1 ≤ s) (hs' : s ≤ L^2) (has : a^2*s^2 ≤ L^12*V)
    (hu : 0 ≤ U) (hκ : ∀ j < l, (c 0).κ j ≤ U) (hf : 0 < F)
    (hD : ∀ x, normSq (D *ᵥ x) ≤ F*normSq x) (hUF : U*F ≤ L^6)
    (ht' : 0 < t) (hcharge : ∀ i, (∑ b, charge c D t b i) ≤ 1)
    (hmono : ∀ b j, j+1 < l → (c b).κ j ≤ (c b).κ (j+1))
    (hdbl : ∀ b j, 0 < j → j+2 < l → 2*(c b).κ j ≤ (c b).κ (j+1))
    (h : ∀ b : Fin 2, ∀ i : Fin 3, ∀ δ : ℝ, 1/L^3 ≤ δ → δ ≤ L^6 →
      ∃ k' N : ℕ, ∃ E : Rows k' n, ∃ g : Static c D b E tag i q C (a^2) δ N, Comparison g L) :
    let K := comparisonConstant C
    ∃ S : Finset (Fin k), ((univ \ S).card:ℝ) ≤ (32*K^2+4*K)*a^2*s ∧
      Fall.Selected (operator c D 0) S L a K s ∧ Fall.Selected (operator c D 1) S L a K s ∧
      (∃ G₀ G₁, G₀ + G₁ = trajectory c D 0 S 0 - trajectory c D 0 S l ∧
        Fall.Columns G₀ G₁ L a K V s) ∧
      ∀ θ : ℝ, 0 < θ → ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ 1) →
      ∃ w : Vertex n, let ξ := point w - x
        let z := fun b => trajectory c D b S 0 *ᵥ ξ
        (∀ i, |(stack c D t *ᵥ ξ) i| ≤ 5184) ∧ -(∑ j ∈ S, z 1 j) ≤ 0 ∧
        (∑ j ∈ S, z 0 j ^ 2) + (∑ j ∈ S, z 1 j ^ 2) ≤
          4*5184^2*((1+80*K^2)*Real.log L*a^2) + 4*S.card*(t*5184)^2 ∧
        (((Fall.big S (z 0) θ).card:ℝ) + (Fall.big S (z 1) θ).card)*θ^4 ≤
          6*5184^4*((1+96*K^2)*a^2) + 2*θ^2*S.card*(t*5184)^2 := by
  have hc' := comparisonConstant_ge hc
  have hl' : 0 < L := by linarith only [hc',hl]
  have h43 (b) := logarithmic_estimate hq hl' (sq_nonneg a) hc (hmono b) (hdbl b) (h b)
  obtain ⟨S,hS,h₀,h₁,hG⟩ := (h43 0).pair (h43 1) hc' hl ht ha hv hk hva hs hs' has
    (operator_le c D 0 hl' hu hκ hf hD hUF)
  have hH (i) : (∑ j, (stack c D t j i)^2) ≤ 1 :=
    (stack_column c D t i).trans_le (hcharge i)
  obtain ⟨G₀,G₁,he,hcols⟩ := hG (stack c D t) (fun i => by
    simpa only [sq,dotProduct,Matrix.col,transpose_apply] using hH i)
  rw [← difference_identity,sum_range_sub'] at he
  exact ⟨S,hS,h₀,h₁,⟨G₀,G₁,he,hcols⟩,
    fun θ hθ x hx => h₀.sign54 h₁ ha ht hθ (chain c D t ht' 0 S) (chain c D t ht' 1 S) x hx hH⟩

end Slicing.Manuscript.MatrixDrop.TwoChains
end
end

@[expose] public section

/-! # §8. Equations (49) and (50) on the common set of falling rows

All matrices have k rows, with zeros outside the initial set D. Only
D is counted in the estimate below L⁻². Extra removals in (51) do
not change the moment bounds. -/
noncomputable section
namespace Slicing.Paper.LateSign
open Matrix Finset Slicing.Manuscript Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions (frobSq)

structure InitialPair (N k d : ℕ) where
  u : Rows k d
  v : Rows k d
  D : Finset (Fin k)
  C : ℝ
  a : ℝ
  s : ℝ
  hu : Fall.Estimate43 u (L N) (a^2) C
  hv : Fall.Estimate43 v (L N) (a^2) C
  hc : 1 ≤ C
  hl : 4*C ≤ L N
  ht : 1 ≤ T N
  hD : (D.card:ℝ)/(L N)^2 ≤ a^2
  hs : 1 ≤ s
  hs' : s ≤ L N^2

namespace InitialPair
variable {N k d : ℕ} (p : InitialPair N k d)

def survive := p.D \ (Fall.tall p.u p.s ∪ Fall.tall p.v p.s)

theorem marked : ((p.D \ p.survive).card:ℝ) ≤ 32*p.C^2*p.a^2*p.s := by
  have h : p.D \ p.survive ⊆ Fall.tall p.u p.s ∪ Fall.tall p.v p.s := by
    intro j hj
    obtain ⟨hj,h'⟩ := mem_sdiff.mp hj
    exact by_contra fun hn => h' (mem_sdiff.mpr ⟨hj,hn⟩)
  have hc : ((p.D \ p.survive).card:ℝ) ≤
      ((Fall.tall p.u p.s).card:ℝ) + (Fall.tall p.v p.s).card := by
    exact_mod_cast (card_le_card h).trans (card_union_le _ _)
  linarith only [hc,p.hu.tall_card p.hc p.hl p.hs p.hs',p.hv.tall_card p.hc p.hl p.hs p.hs']

theorem selected {S : Finset (Fin k)} (hS : S ⊆ p.survive) :
    Fall.Selected p.u S (L N) p.a p.C p.s ∧ Fall.Selected p.v S (L N) p.a p.C p.s := by
  have hs := zero_lt_one.trans_le p.hs
  have hd := (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (hS.trans sdiff_subset))) (sq_nonneg _)).trans p.hD
  have h {w : Rows k d} (h43 : Fall.Estimate43 w (L N) (p.a^2) p.C)
      (hh : ∀ j ∈ S, j ∉ Fall.tall w p.s) : Fall.Selected w S (L N) p.a p.C p.s := by
    have hm (j) (hj : j ∈ S) : w j ⬝ᵥ w j ≤ 1/p.s :=
      le_of_not_gt fun ht => hh j hj (mem_filter.mpr ⟨mem_univ _,ht⟩)
    have he := h43.moments50 p.hc p.hl p.ht S hd
      (fun j hj => (hm j hj).trans ((div_le_one hs).mpr p.hs))
    exact ⟨hm,he.1,he.2⟩
  exact ⟨h p.hu (fun j hj ht => (mem_sdiff.mp (hS hj)).2 (mem_union_left _ ht)),
    h p.hv (fun j hj ht => (mem_sdiff.mp (hS hj)).2 (mem_union_right _ ht))⟩

end InitialPair
end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §8–9. The common survivors, the column split and the reserved law -/
noncomputable section
namespace Slicing.Paper.LateSign.InitialPair
open Matrix Finset Slicing.Manuscript.Fall Slicing.Frame
variable {N k d n : ℕ} (p : InitialPair N k d) {V : ℝ}

/-- The projection and the removed rows are fixed before any stack
of admissible columns is applied. -/
structure Split (V : ℝ) where
  S : Finset (Fin k)
  sub : S ⊆ p.survive
  removed : ((p.D \ S).card:ℝ) ≤ (32*p.C^2+4*p.C)*p.a^2*p.s
  first : Selected p.u S (L N) p.a p.C p.s
  second : Selected p.v S (L N) p.a p.C p.s
  Q : Cov d
  proj : Projector Q
  rank : (Q.rank:ℝ) ≤ V/L N^290
  columns : ∀ {m : ℕ} (H : Matrix (Fin d) (Fin m) ℝ), (∀ i, H.col i ⬝ᵥ H.col i ≤ 1) →
    Columns (rows p.u S * (1-Q) * H) (rows p.u S * Q * H) (L N) p.a p.C V p.s

theorem split52 (ha : 0 ≤ p.a) (hv : 0 ≤ V)
    (has : p.a^2*p.s^2 ≤ L N^12*V) (hsize : (p.D.card:ℝ) ≤ L N*V)
    (hop : ∀ x : Fin d → ℝ, x ⬝ᵥ x ≤ 1 → (∑ j ∈ p.survive, (p.u j ⬝ᵥ x)^2) ≤ L N^6) :
    Nonempty (p.Split V) := by
  have hl : 2 ≤ L N := by linarith only [p.hc,p.hl]
  have hh : (p.survive.card:ℝ) ≤ p.D.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have hs := p.hs'.trans (pow_le_pow_right₀ (by linarith only [hl] : 1 ≤ L N)
    (by decide : (2:ℕ) ≤ 3))
  obtain ⟨I,Q,_,hI,hQ,hr,hc⟩ := split_columns p.hu p.hc hl p.ht ha hv p.hs hs has
    p.survive (hh.trans hsize) ((div_le_div_of_nonneg_right hh (sq_nonneg _)).trans p.hD) hop
  let S := p.survive \ I
  have hS : S ⊆ p.survive := sdiff_subset
  obtain ⟨hu,hv⟩ := p.selected hS
  refine ⟨⟨S,hS,?_,hu,hv,Q,hQ,hr,fun {m} H hH => ?_⟩⟩
  · have hsub : p.D \ S ⊆ (p.D \ p.survive) ∪ I := by
      intro j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      by_cases h : j ∈ p.survive
      · exact mem_union_right _ (of_not_not fun he => hn (mem_sdiff.mpr ⟨h,he⟩))
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,h⟩)
    have hcount : ((p.D \ S).card:ℝ) ≤ ((p.D \ p.survive).card:ℝ) + I.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith only [hcount,p.marked,hI]
  · obtain ⟨_,hG,hj⟩ := hc H hH
    exact ⟨hG,fun i => (hj i).1,fun i => (hj i).2.1,fun i => (hj i).2.2.1,
      fun h i => (hj i).2.2.2 h⟩

namespace Split
variable {p} (t : p.Split V) (H : Matrix (Fin d) (Fin n) ℝ)

def G₀ := rows p.u t.S * (1-t.Q) * H
def G₁ := rows p.u t.S * t.Q * H

theorem combined : t.G₀ H + t.G₁ H = rows p.u t.S * H := by
  rw [G₀,G₁,← Matrix.add_mul,← Matrix.mul_add,sub_add_cancel,Matrix.mul_one]

theorem zero_off {j} (hj : j ∉ t.S) : (t.G₀ H).row j = 0 ∧ (t.G₁ H).row j = 0 := by
  constructor <;> funext i <;> simp [G₀,G₁,Matrix.row,Matrix.mul_apply,rows,hj]

theorem add_row {j} (hj : j ∈ t.S) :
    (t.G₀ H).row j + (t.G₁ H).row j = p.u j ᵥ* H := by
  funext i
  change (t.G₀ H + t.G₁ H) j i = _
  rw [t.combined]
  simp [Matrix.mul_apply,rows,hj,vecMul,dotProduct]

theorem normalized_row {j} (hj : j ∈ t.S) (v Z : Fin n → ℝ) (g b h : ℝ)
    (he : p.u j ᵥ* H = g⁻¹ • v - ((b/g)*h) • Z) :
    g⁻¹ • v = (t.G₀ H).row j + (t.G₁ H).row j + ((b/g)*h) • Z := by
  rw [t.add_row H hj,he,sub_add_cancel]

theorem law (hH : ∀ i, H.col i ⬝ᵥ H.col i ≤ 1) (hn : Real.log ((n:ℝ)+1) ≤ 2*L N)
    {R : Finset (Fin n)} {x : Fin n → ℝ} (hx : ∀ i ∈ R, |x i| ≤ 1/2) :
    Nonempty (Reserved.Law R (t.G₁ H) x (L N) V) :=
  Reserved.law_of_columns (t.columns H hH) (by linarith only [p.hc,p.hl]) hn hx

end Split
end Slicing.Paper.LateSign.InitialPair
end
end

@[expose] public section

/-! # §8. The two horizontal operators in (43)

Horizontal coordinates are packed using the very same slots as their
column stack. The tests only use the estimates on single differences
and partial sums. -/
noncomputable section
namespace Slicing.Paper.LateSign
open Matrix Finset Slicing.Manuscript Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions (frobSq)
open Slicing.Manuscript.MatrixDrop.TwoChains

variable {N k n m l d : ℕ} {a C s : ℝ} {S : Finset (Fin k)}

theorem masked_moments {u : Fin k → Fin d → ℝ} (h : Fall.Selected u S (L N) a C s) :
    frobSq (Fall.rows u S) ≤ (1+80*C^2)*T N*a^2 ∧
      fourthSum (Fall.rows u S) ≤ (1+96*C^2)*a^2 := by
  have hr (j : Fin k) : normSq (Fall.rows u S j) = if j ∈ S then u j ⬝ᵥ u j else 0 := by
    by_cases hj : j ∈ S <;> simp [Fall.rows,hj,normSq,dotProduct]
  have hf : frobSq (Fall.rows u S) = ∑ j, normSq (Fall.rows u S j) := by
    simp only [frob_rows,normSq,dotProduct,sq]
  rw [hf,fourthSum]
  simp only [hr,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),← sum_filter,filter_mem_eq_inter,
    univ_inter]
  exact ⟨h.frob,h.fourth⟩

structure InsertionTest (N n k m l : ℕ) where
  c : Fin 2 → Insertions n m l
  D : Finset (Fin k)
  Df : Rows k n
  q : ℝ
  a : ℝ
  s : ℝ
  C : ℝ
  tag : ℕ → Fin 3
  hq : 0 < q
  hc : 0 ≤ C
  hl : 4*comparisonConstant C ≤ L N
  ht : 1 ≤ T N
  hD : (D.card:ℝ)/(L N)^2 ≤ a^2
  hs : 1 ≤ s
  hs' : s ≤ L N^2
  mono : ∀ b j, j+1 < l → (c b).κ j ≤ (c b).κ (j+1)
  double : ∀ b j, 0 < j → j+2 < l → 2*(c b).κ j ≤ (c b).κ (j+1)
  tests : ∀ b : Fin 2, ∀ i : Fin 3, ∀ δ : ℝ, 1/(L N)^3 ≤ δ → δ ≤ (L N)^6 →
    ∃ k' r : ℕ, ∃ E : Rows k' n, ∃ g : Static c Df b E tag i q C (a^2) δ r, Comparison g (L N)

namespace InsertionTest
variable (x : InsertionTest N n k m l)

include x in
theorem lp : 0 < L N := by
  linarith only [comparisonConstant_ge x.hc,x.hl]

theorem eq43 (b : Fin 2) :
    Fall.Estimate43 (operator x.c x.Df b) (L N) (x.a^2) (comparisonConstant x.C) :=
  logarithmic_estimate x.hq x.lp (sq_nonneg _) x.hc (x.mono b) (x.double b) (x.tests b)

def pair : InitialPair N k (size n k l) where
  u := Matrix.of (operator x.c x.Df 0)
  v := Matrix.of (operator x.c x.Df 1)
  D := x.D
  C := comparisonConstant x.C
  a := x.a
  s := x.s
  hu := x.eq43 0
  hv := x.eq43 1
  hc := comparisonConstant_ge x.hc
  hl := x.hl
  ht := x.ht
  hD := x.hD
  hs := x.hs
  hs' := x.hs'

theorem operator_bound {F U : ℝ} (hu : 0 ≤ U) (hk : ∀ j < l, (x.c 0).κ j ≤ U)
    (hf : 0 < F) (hd : ∀ v, normSq (x.Df *ᵥ v) ≤ F*normSq v) (hm : U*F ≤ L N^6)
    (v : Fin (size n k l) → ℝ) (hv : v ⬝ᵥ v ≤ 1) :
    (∑ j ∈ x.pair.survive, (x.pair.u j ⬝ᵥ v)^2) ≤ L N^6 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
    (operator_le x.c x.Df 0 x.lp hu hk hf hd hm v hv)

theorem selected (b : Fin 2) (hS : S ⊆ x.pair.survive) :
    Fall.Selected (operator x.c x.Df b) S (L N) x.a (comparisonConstant x.C) x.s := by
  fin_cases b
  · exact (x.pair.selected hS).1
  · exact (x.pair.selected hS).2

end InsertionTest
end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §8. Packing the horizontal operators into the signing space

Distinct slots contain the two chains, with zero columns on the other
components. Packing is isometric on each row. The horizontal operator
has zero columns on terminal slots, whose bounds come from the first
space instead. -/
noncomputable section
namespace Slicing.Paper.LateSign
open Matrix Finset Slicing.Manuscript Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions (frobSq)
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N k n m l d b : ℕ} (e : Fin d ↪ Fin b)

def padRows (M : Rows k d) : Rows k b :=
  Matrix.of fun j => Function.extend e (M j) 0

theorem padRows_apply (M : Rows k d) (j : Fin k) (i : Fin d) :
    padRows e M j (e i) = M j i := e.injective.extend_apply _ _ _

theorem padRows_other (M : Rows k d) (j : Fin k) {i : Fin b} (hi : i ∉ univ.map e) :
    padRows e M j i = 0 := by
  exact Function.extend_apply' (M j) (0 : Fin b → ℝ) i (by
    rintro ⟨a,ha⟩
    exact hi (mem_map.mpr ⟨a,mem_univ _,ha⟩))

theorem padRows_mul (M : Rows k d) (v : Fin b → ℝ) :
    padRows e M *ᵥ v = M *ᵥ (v ∘ e) := by
  funext j
  simp only [mulVec,dotProduct]
  rw [← sum_subset (subset_univ (univ.map e)) (fun i _ hi => by
    rw [padRows_other e M j hi,zero_mul]),sum_map]
  simp only [padRows_apply,Function.comp_apply]

theorem padRows_norm (M : Rows k d) (j : Fin k) :
    normSq (padRows e M j) = normSq (M j) := by
  simp only [normSq,dotProduct]
  rw [← sum_subset (subset_univ (univ.map e)) (fun i _ hi => by
    rw [padRows_other e M j hi,zero_mul]),sum_map]
  simp only [padRows_apply]

theorem padRows_frob (M : Rows k d) : frobSq (padRows e M) = frobSq M := by
  have h {w : ℕ} (A : Rows k w) : frobSq A = ∑ j, normSq (A j) := by
    simp only [frob_rows,normSq,dotProduct,sq]
  simp only [h,padRows_norm]

theorem padRows_fourth (M : Rows k d) : fourthSum (padRows e M) = fourthSum M := by
  simp only [fourthSum,padRows_norm]

namespace InsertionTest
variable (x : InsertionTest N n k m l) (e : Fin (size n k l) ↪ Fin b)

def padded (S : Finset (Fin k)) (a : Fin 2) :=
  padRows e (Fall.rows (operator x.c x.Df a) S)

theorem moments (a : Fin 2) {S : Finset (Fin k)} (hS : S ⊆ x.pair.survive) :
    frobSq (x.padded e S a) ≤ (1+80*(comparisonConstant x.C)^2)*T N*x.a^2 ∧
    fourthSum (x.padded e S a) ≤ (1+96*(comparisonConstant x.C)^2)*x.a^2 := by
  rw [padded,padRows_frob,padRows_fourth]
  exact masked_moments (x.selected a hS)

theorem telescope {S : Finset (Fin k)} (a : Fin 2) (v : Fin b → ℝ) (ξ : Fin n → ℝ)
    (h : v ∘ e = stack x.c x.Df 0 *ᵥ ξ)
    (j : Fin k) (hj : j ∈ S) :
    (path x.c x.Df a 0 *ᵥ ξ) j = (x.padded e S a *ᵥ v) j + (path x.c x.Df a l *ᵥ ξ) j := by
  rw [padded,padRows_mul,h,mulVec_mulVec,← difference_identity,sum_range_sub',sub_mulVec]
  have he (i : ℕ) : (trajectory x.c x.Df a S i *ᵥ ξ) j = (path x.c x.Df a i *ᵥ ξ) j := by
    simp only [mulVec,dotProduct,trajectory_apply,ite_eq_left hj]
  rw [Pi.sub_apply,he,he,sub_add_cancel]

end InsertionTest
end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §9.1. The two nonreserved chains in (54)

The extra condition in each second space uses the fourth moment
from (50). The same two signings work for both starting matrices.
The terminal contribution is controlled separately by its square. -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix MeasureTheory Lift Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions (frobSq)
open Slicing.Body (signingConstant)
open scoped Pointwise
variable {b d k : ℕ} (M : Rows k (d*b))

def chainBody := matrixBody M ∩ fourthBody M

theorem chain_body : Lift.Body (chainBody M) := (matrix_body M).inter (fourth_body M)

theorem chain_loss : (law d b).real (chainBody M)ᶜ ≤ 2/100 := by
  rw [chainBody,Set.compl_inter]
  exact (measureReal_union_le _ _).trans ((add_le_add (matrix_loss _) (fourth_loss _)).trans
    (by norm_num))

theorem chain_mean {A : Set (Blocks d b)} (h : Lift.Body A)
    {x y : Blocks d b} (hx : x ∈ signingConstant • A) (hy : y ∈ signingConstant • A)
    (hs : A ⊆ chainBody M) :
    (1/2:ℝ) • (x+y) ∈ signingConstant • chainBody M := by
  obtain ⟨x',hx',rfl⟩ := Set.mem_smul_set.mp hx
  obtain ⟨y',hy',rfl⟩ := Set.mem_smul_set.mp hy
  refine Set.mem_smul_set.mpr ⟨_,hs (h.convex hx' hy'
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)),?_⟩
  rw [← smul_add,smul_comm,smul_add signingConstant]

def chainSq (F E : ℝ) := 800*signingConstant^2*F + 2*E
def chainHigh (Q E : ℝ) := 4000^4*(300*signingConstant^4*Q) + 2000^2*E

private theorem high_row {x y : ℝ} (h : 1/1000 < |2*x+y|) :
    1 ≤ 4000^4*x^4 + 2000^2*y^2 := by
  by_cases hx : 1/4000 < |x|
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4000) hx.le 4
    rw [Even.pow_abs (by decide : Even (4:ℕ))] at ha
    linarith only [ha]
  · apply le_add_of_nonneg_of_le (by positivity)
    have hi := h.trans_le (abs_add_le _ _)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hi
    have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2000)
      (by linarith only [hi,not_lt.mp hx] : 1/2000 ≤ |y|) 2
    rw [sq_abs] at ha
    linarith only [ha]

theorem chain_bounds {v : Blocks d b} (hv : (1/2:ℝ) • v ∈ signingConstant • chainBody M)
    (I : Finset (Fin k)) (z t : Fin k → ℝ)
    (he : ∀ j ∈ I, z j = (M *ᵥ (assemble d b).symm v) j + t j)
    {F Q E : ℝ} (hF : frobSq M ≤ F) (hQ : fourthSum M ≤ Q) (hE : (∑ j ∈ I, t j^2) ≤ E) :
    (∑ j ∈ I, z j^2) ≤ chainSq F E ∧
    ((I.filter fun j => 1/1000 < |z j|).card:ℝ) ≤ chainHigh Q E := by
  let a := M *ᵥ (assemble d b).symm ((1/2:ℝ) • v)
  have hz (j) (hj : j ∈ I) : z j = 2*a j + t j := by
    rw [he _ hj]
    simp only [a,map_smul,mulVec_smul,Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨w,⟨hw,hw'⟩,heq⟩ := Set.mem_smul_set.mp hv
  have ha : (∑ j ∈ I, a j^2) ≤ 100*signingConstant^2*F := by
    have h₀ := matrix_scaled M (Set.mem_smul_set.mpr ⟨w,hw,heq⟩)
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun _ _ _ => sq_nonneg _)).trans
    have h₁ : (∑ j, a j^2) = normSq a := by simp only [normSq,dotProduct,sq]
    exact h₁.trans_le (h₀.trans (mul_le_mul_of_nonneg_left hF (by positivity)))
  have hb : fourthNorm a ≤ 300*signingConstant^4*Q :=
    (fourth_scaled M (Set.mem_smul_set.mpr ⟨w,hw',heq⟩)).trans
      (mul_le_mul_of_nonneg_left hQ (by positivity))
  constructor
  · have hh (j) (hj : j ∈ I) : z j^2 ≤ 8*a j^2 + 2*t j^2 := by
      rw [hz _ hj]
      linarith only [sq_nonneg (2*a j - t j)]
    have hs := sum_le_sum hh
    rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
    unfold chainSq
    linarith only [ha,hE,hs]
  · let B := I.filter fun j => 1/1000 < |z j|
    have hh (j) (hj : j ∈ B) : 1 ≤ 4000^4*a j^4 + 2000^2*t j^2 := by
      obtain ⟨hj,h⟩ := mem_filter.mp hj
      rw [hz _ hj] at h
      exact high_row h
    have hs := sum_le_sum hh
    rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum,← mul_sum] at hs
    refine hs.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    · exact (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity)).trans hb
    · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans hE

end Slicing.Paper.LateSign

namespace Slicing.Paper.Reserved.Data.Choice
open Matrix Finset Lift LateSign Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions (frobSq)
open Slicing.Body (signingConstant)
open scoped Pointwise Classical
variable {N n k b : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows} {p : Data q r} (c : p.Choice)

/-- Flatten the second-space columns on the two signed subsets. -/
def chainInput := ∑ i, c.ξ i • q.u i

theorem chain_input :
    c.chainInput = errorVec q.u (fill (p.first c.t c.R) w.z c.α) c.α +
      errorVec q.u (fill (c.t.J₂ p.κ) (w.z+c.G) c.β) c.β := by
  simp only [chainInput,ξ,Pi.add_apply,add_smul,sum_add_distrib]
  rfl

/-- The two row sums in (50) and the terminal residual for one
chain on the unmarked falls. The equation is the telescoping identity
for that chain on the chosen signing. -/
structure FallChain (Y : Fin n → ℝ) (F Q E : ℝ) where
  M : Rows k ((o.scales.card+1)*b)
  terminal : Fin k → ℝ
  body : q.A ⊆ chainBody M
  frob : frobSq M ≤ F
  fourth : fourthSum M ≤ Q
  residual : (∑ j ∈ c.signing.falls, terminal j^2) ≤ E
  telescope : ∀ j ∈ c.signing.falls, c.signing.fallRatio Y j =
    (M *ᵥ (assemble _ _).symm c.chainInput) j + terminal j

theorem chain_estimates {Y : Fin n → ℝ} {F Q E : ℝ} (h : c.FallChain Y F Q E) :
    (∑ j ∈ c.signing.falls, (c.signing.fallRatio Y j)^2) ≤ chainSq F E ∧
    ((c.signing.falls.filter fun j => 1/1000 < |c.signing.fallRatio Y j|).card:ℝ) ≤
      chainHigh Q E := by
  have hv : (1/2:ℝ) • c.chainInput ∈ signingConstant • chainBody h.M := by
    rw [chain_input]
    exact chain_mean h.M q.hA c.hα.body c.hβ.body h.body
  exact chain_bounds h.M hv _ _ _ h.telescope h.frob h.fourth h.residual

theorem eq54 {endξ : Fin n → ℝ} {F Q E A : ℝ}
    (h₀ : c.FallChain c.ξ F Q E) (h₁ : c.FallChain endξ F Q E)
    (hF : 2*chainSq F E ≤ A*(s.W w o/(T N^2*T N^(varsigma N p.D))))
    (hQ : 2*chainHigh Q E ≤ A*(s.W w o/(T N^3*T N^(varsigma N p.D)))) :
    (∑ j ∈ c.signing.falls, (c.signing.fallRatio c.ξ j)^2) +
      (∑ j ∈ c.signing.falls, (c.signing.fallRatio endξ j)^2) ≤
        A*(s.W w o/(T N^2*T N^(varsigma N p.D))) ∧
    ((c.parts endξ).outliers.card:ℝ) ≤ A*(s.W w o/(T N^3*T N^(varsigma N p.D))) := by
  obtain ⟨hx,hu⟩ := c.chain_estimates h₀
  obtain ⟨hy,hv⟩ := c.chain_estimates h₁
  refine ⟨(add_le_add hx hy).trans (by rwa [← two_mul]),?_⟩
  rw [Signing.FallParts.outliers,filter_or]
  refine le_trans ?_ ((add_le_add hu hv).trans (by rwa [← two_mul]))
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (card_union_le _ _)

end Slicing.Paper.Reserved.Data.Choice
end
end

@[expose] public section

/-! # §9.1. From (50) and the terminal rows to (54)

The terminal rows are normalized by η/L² and the corresponding target
scores. The first-space estimate on both signings gives the same scale
as the fourth moments. -/
noncomputable section
namespace Slicing.Paper.LateSign
open Slicing.Body (signingConstant)

def chainCoeff (B : ℝ) := max (2*chainSq B B) (2*chainHigh B B)

theorem chain_scales {t s W B A : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) (hw : 0 ≤ W)
    (hb : 0 ≤ B) (ha : chainCoeff B ≤ A) :
    let e := B*(W/(t^3*s^2))
    2*chainSq (t*e) e ≤ A*(W/(t^2*s)) ∧
      2*chainHigh e e ≤ A*(W/(t^3*s)) := by
  have hp := zero_lt_one.trans_le ht
  have hq := zero_lt_one.trans_le hs
  have he : 0 ≤ B*(W/(t^3*s^2)) := by positivity
  have hl : t*(W/(t^3*s^2)) ≤ W/(t^2*s) := by
    rw [show t*(W/(t^3*s^2)) = W/(t^2*s^2) by field_simp]
    exact div_le_div_of_nonneg_left hw (by positivity)
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hs (by decide)) (sq_nonneg _))
  have hr : W/(t^3*s^2) ≤ W/(t^3*s) :=
    div_le_div_of_nonneg_left hw (by positivity)
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hs (by decide)) (by positivity))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ha
  have hf : 0 ≤ chainSq B B := by unfold chainSq; positivity
  have hg : 0 ≤ chainHigh B B := by unfold chainHigh; positivity
  dsimp only
  constructor
  · refine le_trans ?_ (mul_le_mul h₁ hl (by positivity)
      (by linarith only [h₁,hf] : 0 ≤ A))
    have hk := le_mul_of_one_le_left he ht
    unfold chainSq
    linarith only [hk]
  · exact le_trans (le_of_eq (by unfold chainHigh; ring))
      (mul_le_mul h₂ hr (by positivity) (by linarith only [h₂,hg] : 0 ≤ A))

end Slicing.Paper.LateSign

namespace Slicing.Paper.Reserved.Data.Choice
open Matrix Finset Lift LateSign Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant)
variable {N n k b : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows} {p : Data q r} (c : p.Choice)
  {B A M : ℝ}

private theorem terminal_scale (g : Groups N k ι) {D : ℝ} (hD : 1 < D)
    {V W : ℝ} (hv : 0 ≤ V) (hw : T N^2*(1/L N*V) ≤ W) :
    (eta N D/L N^2)^2*(g.mStar*V) ≤ g.M*(W/(T N^3*(T N^(varsigma N D))^2)) := by
  have ht := g.tp
  have hl := zero_lt_one.trans_le g.hl
  have hm := zero_le_one.trans g.hm
  have ht₁ : 1 < T N := by linarith only [g.ht]
  have hs := zero_lt_one.trans (slack_gt_one ht₁ hD)
  rw [rpow_varsigma ht₁ hD]
  have hstar : g.mStar ≤ g.M*L N*T N := by
    rw [Groups.mStar]
    split
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g.hcube hm) ht.le).trans'
        (by rw [mul_assoc,← pow_succ])
    exact le_rfl
  have h : T N ≤ L N^2 := by
    exact (le_self_pow₀ ht₁.le (by decide : (3:ℕ) ≠ 0)).trans
      (g.hcube.trans (le_self_pow₀ g.hl (by decide)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstar hv) (sq_nonneg _)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw
      (by positivity)) hm))
  rw [eta,div_pow,div_pow,mul_pow,Real.sq_sqrt ht.le]
  field_simp
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hm) hv

theorem terminal_squares (hD : 1 < p.D) (hv : 0 ≤ w.V)
    (hw : T N^2*(1/L N*w.V) ≤ s.W w o) (hM : 0 ≤ M)
    (hB : (4*signingConstant)^2*M*s.q.M ≤ B)
    (h35 : (∑ j ∈ c.signing.falls, (s.target j / w.g j)^2) ≤ M*(s.q.mStar*w.V))
    (a : Fin k → Fin p.rows) (z : Fin k → ℝ)
    (hz : ∀ j ∈ c.signing.falls,
      z j = (s.target j / w.g j)*((eta N p.D/L N^2)*(p.B (a j) ⬝ᵥ c.ξ))) :
    (∑ j ∈ c.signing.falls, z j^2) ≤ B*(s.W w o/(T N^3*(T N^(varsigma N p.D))^2)) := by
  have hp := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have hW := (show 0 ≤ T N^2*(1/L N*w.V) by positivity).trans hw
  have h (j) (hj : j ∈ c.signing.falls) : z j^2 ≤
      (4*signingConstant)^2*(eta N p.D/L N^2)^2*(s.target j/w.g j)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (c.auxiliary (a j)) 2
    rw [sq_abs] at hh
    rw [hz j hj,mul_pow,mul_pow]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
      (sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring)
  have hh := sum_le_sum h
  rw [← mul_sum] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left h35 (by positivity)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (by positivity))
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left (terminal_scale s.q hD hv hw)
      (by positivity : 0 ≤ (4*signingConstant)^2*M)).trans_eq (by ring))


/-- The matrix part of one chain, with its terminal list already
among the first-space rows of this signing. -/
structure From50 (Y : Fin n → ℝ) (B : ℝ) where
  matrix : Rows k ((o.scales.card+1)*b)
  row : Fin k → Fin p.rows
  included : q.A ⊆ chainBody matrix
  frob : Slicing.Manuscript.MatrixDrop.Insertions.frobSq matrix ≤
    T N*(B*(s.W w o/(T N^3*(T N^(varsigma N p.D))^2)))
  fourth : fourthSum matrix ≤ B*(s.W w o/(T N^3*(T N^(varsigma N p.D))^2))
  identity : ∀ j ∈ c.signing.falls, c.signing.fallRatio Y j =
    (matrix *ᵥ (assemble _ _).symm c.chainInput) j +
      (s.target j / w.g j)*((eta N p.D/L N^2)*(p.B (row j) ⬝ᵥ c.ξ))

theorem eq54_of_eq50 {endξ : Fin n → ℝ}
    (hl : s.late = true) (hc : 0 ≤ s.cp) (ha : o.a = s.d.a)
    (hD : 1 < p.D) (hM : 0 ≤ M) (hB : (4*signingConstant)^2*M*s.q.M ≤ B)
    (hA : chainCoeff B ≤ A)
    (h35 : (∑ j ∈ c.signing.falls, (s.target j / w.g j)^2) ≤ M*(s.q.mStar*w.V))
    (h₀ : c.From50 c.ξ B) (h₁ : c.From50 endξ B) :
    (∑ j ∈ c.signing.falls, (c.signing.fallRatio c.ξ j)^2) +
      (∑ j ∈ c.signing.falls, (c.signing.fallRatio endξ j)^2) ≤
        A*(s.W w o/(T N^2*T N^(varsigma N p.D))) ∧
    ((c.parts endξ).outliers.card:ℝ) ≤ A*(s.W w o/(T N^3*T N^(varsigma N p.D))) := by
  have hv := MaxInput.V_nonneg_lift w (ha ▸ o.ap.le)
  have hw : T N^2*(1/L N*w.V) ≤ s.W w o := by
    have h := MaxInput.W_lower w o hl hc ha (le_refl (0:ℝ))
    rw [add_zero,mul_assoc] at h
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q.ha' hv)
      (sq_nonneg _)).trans ((le_add_of_nonneg_right (mul_nonneg s.q.tp.le o.Q_nn)).trans h)
  let e := B*(s.W w o/(T N^3*(T N^(varsigma N p.D))^2))
  have h {Y : Fin n → ℝ} (z : c.From50 Y B) : Nonempty (c.FallChain Y (T N*e) e e) :=
    ⟨⟨z.matrix,_,z.included,z.frob,z.fourth,
      c.terminal_squares hD hv hw hM hB h35 z.row _ (fun _ _ => rfl),z.identity⟩⟩
  obtain ⟨z₀⟩ := h h₀
  obtain ⟨z₁⟩ := h h₁
  have ht : 1 < T N := by linarith only [s.q.ht]
  have hs : 1 ≤ T N^varsigma N p.D := by rw [rpow_varsigma ht hD]; exact (slack_gt_one ht hD).le
  have hp := zero_lt_one.trans_le s.q.hl
  have hm := zero_le_one.trans s.q.hm
  have hsc := chain_scales ht.le hs ((show 0 ≤ T N^2*(1/L N*w.V) by positivity).trans hw)
    ((show 0 ≤ (4*signingConstant)^2*M*s.q.M by positivity).trans hB) hA
  exact c.eq54 z₀ z₁ hsc.1 hsc.2

end Slicing.Paper.Reserved.Data.Choice
end
end

@[expose] public section

/-! # §8. The columns and endpoint identities of the two fall chains

The left factor uses the signed denominator g, the terminal list the
target denominator. Their ratio is retained in each exact identity.
The zero terminal slots of H separate the first-space terminal lists
from the second-space inputs. -/
noncomputable section
namespace Slicing.Paper.LateSign.InsertionTest
open Matrix Finset Slicing.Manuscript Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N n k m l : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  (x : InsertionTest N n k m l) {w : Move s.data}

def beginAt (a : Fin 2) := R ((x.c a).base 0)
def endAt (a : Fin 2) := R ((x.c a).base l)
def vertical := stack x.c x.Df 0

structure Realizes (x : InsertionTest N n k m l) (w : Move s.data) : Prop where
  first : (x.c 0).start = 0
  denom : ∀ j ∈ x.D, x.Df.row j = (w.g j)⁻¹ • s.d.v j
  target : ∀ j ∈ x.D, s.target j ≠ 0
  caps : ∀ i, (∑ a, charge x.c x.Df 0 a i) ≤ 1

variable {x} (h : x.Realizes w)
include h

theorem Realizes.first_eq : x.beginAt 0 = 1 := by
  simp [beginAt,R,Insertions.base,h.first]

theorem Realizes.stack_bound (i : Fin n) :
    x.vertical.col i ⬝ᵥ x.vertical.col i ≤ 1 := by
  have he := (stack_column x.c x.Df 0 i).trans_le (h.caps i)
  simpa only [vertical,sq,dotProduct,Matrix.col,transpose_apply] using he

theorem Realizes.columns (t : x.pair.Split w.V) :
    Fall.Columns (t.G₀ x.vertical) (t.G₁ x.vertical) (L N) x.a (comparisonConstant x.C)
      w.V x.s :=
  t.columns _ h.stack_bound

theorem Realizes.path_initial {j : Fin k} (hj : j ∈ x.D) (a : Fin 2) (ξ : Fin n → ℝ) :
    (path x.c x.Df a 0 *ᵥ ξ) j = (s.d.v j ⬝ᵥ (x.beginAt a *ᵥ ξ))/w.g j := by
  rw [path,← mulVec_mulVec]
  change x.Df.row j ⬝ᵥ _ = _
  rw [h.denom _ hj,smul_dotProduct,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem Realizes.path_terminal {j : Fin k} (hj : j ∈ x.D) (a : Fin 2) :
    (path x.c x.Df a l).row j = (s.target j/w.g j) • (s.rows.c j ᵥ* x.endAt a) := by
  have hh : x.Df.row j = (s.target j/w.g j) • s.rows.c j := by
    rw [h.denom _ hj]
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RowData.c,MaxInput.rows]
    rw [div_eq_inv_mul (s.target j),mul_assoc,mul_div_cancel₀ _ (h.target _ hj)]
  change x.Df.row j ᵥ* x.endAt a = _
  rw [hh,smul_vecMul]

theorem Realizes.path_finish {j : Fin k} (hj : j ∈ x.D) (a : Fin 2)
    {U : Fin n → ℝ} {d : ℝ} (hu : s.rows.c j ᵥ* x.endAt a = d • U) (ξ : Fin n → ℝ) :
    (path x.c x.Df a l *ᵥ ξ) j = (s.target j/w.g j)*(d*(U ⬝ᵥ ξ)) := by
  change (path x.c x.Df a l).row j ⬝ᵥ ξ = _
  rw [h.path_terminal hj a,hu,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]

theorem Realizes.split {j : Fin k} (t : x.pair.Split w.V) (hj : j ∈ t.S)
    {Z : Fin n → ℝ} {d : ℝ} (hz : s.rows.c j ᵥ* x.endAt 0 = d • Z) :
    (w.g j)⁻¹ • s.d.v j = (t.G₀ x.vertical).row j + (t.G₁ x.vertical).row j +
      ((s.target j / w.g j)*d) • Z := by
  have hd : j ∈ x.D := (mem_sdiff.mp (t.sub hj)).1
  apply t.normalized_row _ hj
  have hh : x.pair.u j ᵥ* x.vertical =
      (path x.c x.Df 0 0).row j - (path x.c x.Df 0 l).row j := by
    funext i
    have hp := project x.c x.Df 0 0 j i
    have ha := congrArg (fun A : Rows k n => A j i)
      (sum_range_sub' (path x.c x.Df 0) l)
    simp only [Matrix.sum_apply,Matrix.sub_apply] at ha
    exact hp.trans ha
  rw [hh,h.path_terminal hd 0,hz,smul_smul]
  change x.Df.row j ᵥ* x.beginAt 0 - _ = _
  rw [h.first_eq,vecMul_one,h.denom _ hd]

end Slicing.Paper.LateSign.InsertionTest
end
end

@[expose] public section

/-! # §9.1. The two actual signing estimates from the insertion operators

The positions of the stacked H columns and terminal lists are specified
before any sign is chosen. The surviving set can be reduced further as
in (51). -/
noncomputable section
namespace Slicing.Paper.Reserved.Data
open Matrix Finset Lift LateSign
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N n k b m l : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows} (p : Data q r)

structure Packing (x : InsertionTest N n k m l) where
  e : Fin (size n k l) ↪ Fin ((o.scales.card+1)*b)
  row : Fin 2 → Fin k → Fin p.rows
  survive : p.falls ⊆ x.pair.survive
  columns : ∀ i ∈ J, ∀ z, (assemble _ _).symm (q.u i) (e z) = x.vertical z i
  included : ∀ a, q.A ⊆ chainBody (x.padded e p.falls a)
  terminal : ∀ a, ∀ j ∈ p.falls, s.rows.c j ᵥ* x.endAt a =
    (eta N p.D/L N^2) • p.B (row a j)

namespace Choice
variable {p} {x : InsertionTest N n k m l} (c : p.Choice)

theorem ξ_off {i : Fin n} (hi : i ∉ J) : c.ξ i = 0 := by
  have h₁ : i ∉ p.first c.t c.R := fun h => hi (c.t.sub_J₁ p.κ (mem_sdiff.mp h).1)
  have h₂ : i ∉ c.t.J₂ p.κ := fun h => hi (mem_sdiff.mp h).1
  simp only [ξ,ξ₁,ξ₂,Pi.add_apply,displacement_apply,ite_eq_right h₁,ite_eq_right h₂,add_zero]

theorem chain_project (h : p.Packing x) :
    (assemble _ _).symm c.chainInput ∘ h.e = x.vertical *ᵥ c.ξ := by
  funext z
  simp only [Function.comp_apply,chainInput,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,mulVec,dotProduct]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J
  · rw [h.columns _ hi,mul_comm]
  · rw [c.ξ_off hi,zero_mul,mul_zero]

variable {F : ℝ}

def from50 (g : x.Realizes w) (h : p.Packing x)
    (ha : x.a^2 ≤ s.W w o/(T N^3*(T N^(varsigma N p.D))^2))
    (hF : 1 + 96*(comparisonConstant x.C)^2 ≤ F)
    (a : Fin 2) : c.From50 (x.beginAt a *ᵥ c.ξ) F where
  matrix := x.padded h.e p.falls a
  row := h.row a
  included := h.included _
  frob := by
    have hn : 1+80*(comparisonConstant x.C)^2 ≤ F := by
      linarith only [hF,sq_nonneg (comparisonConstant x.C)]
    have hf : 0 ≤ F := by linarith only [hn,sq_nonneg (comparisonConstant x.C)]
    refine (x.moments h.e a h.survive).1.trans ?_
    rw [mul_comm _ (T N),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hn ha (sq_nonneg _) hf) s.q.tp.le
  fourth := by
    have hf : 0 ≤ F := by linarith only [hF,sq_nonneg (comparisonConstant x.C)]
    exact (x.moments h.e a h.survive).2.trans (mul_le_mul hF ha (sq_nonneg _) hf)
  identity := by
    intro j hj
    have hd : j ∈ x.D := (mem_sdiff.mp (h.survive hj)).1
    have he := x.telescope h.e a _ c.ξ (c.chain_project h) j (show j ∈ p.falls from hj)
    rw [g.path_initial hd,g.path_finish hd _ (h.terminal a j hj)] at he
    exact he

def from50_first (g : x.Realizes w) (h : p.Packing x)
    (ha : x.a^2 ≤ s.W w o/(T N^3*(T N^(varsigma N p.D))^2))
    (hF : 1 + 96*(comparisonConstant x.C)^2 ≤ F) :
    c.From50 c.ξ F := by
  have h₀ := c.from50 g h ha hF 0
  rw [g.first_eq,one_mulVec] at h₀
  exact h₀

def from50_second (g : x.Realizes w) (h : p.Packing x)
    (ha : x.a^2 ≤ s.W w o/(T N^3*(T N^(varsigma N p.D))^2))
    (hF : 1 + 96*(comparisonConstant x.C)^2 ≤ F) :
    c.From50 (x.beginAt 1 *ᵥ c.ξ) F :=
  c.from50 g h ha hF 1

end Choice
end Slicing.Paper.Reserved.Data
end
end

@[expose] public section

/-! # §9.1. Placing both chains in the unused coordinates of the grouped space

Each (matrix, column) coordinate has one distinguished component. All
other components at this coordinate are available for the additional
chain inputs. Their images under the correction and the fixed
projection are zero. -/
noncomputable section
namespace Slicing.Paper.LateSign
open Matrix Finset Lift
variable {N n k m J d : ℕ} {o : OrderData N n k} {g : ℕ → o.Component}

structure Slots (g : ℕ → o.Component) (J d : ℕ) where
  e : Fin d ↪ Fin ((o.scales.card+1)*Width n k J)
  free : ∀ z c i, e z = finProdFinEquiv (c,i) →
    g ((finProdFinEquiv (m:=J+1) (n:=n+k)).symm i).1 ≠ c

namespace Slots

def place (g : ℕ → o.Component) (h : d ≤ o.scales.card*Width n k J) : Slots g J d := by
  let u := fun j : Fin (Width n k J) =>
    g ((finProdFinEquiv (m:=J+1) (n:=n+k)).symm j).1
  let z := fun i : Fin d => (finProdFinEquiv (m:=o.scales.card) (n:=Width n k J)).symm
    (Fin.castLE h i)
  let f := fun i => finProdFinEquiv ((u (z i).2).succAbove (z i).1,(z i).2)
  have hf : Function.Injective f := by
    intro i j he
    obtain ⟨hc,hr⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
    rw [hr] at hc
    have hz : z i = z j := Prod.ext (Fin.succAbove_right_inj.mp hc) hr
    exact Fin.ext (congrArg (Fin.val (n:=o.scales.card*Width n k J)) (finProdFinEquiv.symm.injective hz))
  refine ⟨⟨f,hf⟩,?_⟩
  intro i c j he
  obtain ⟨hc,hr⟩ := Prod.mk.inj (finProdFinEquiv.injective (show f i = _ from he))
  rw [← hc,← hr]
  exact Fin.ne_succAbove _ _

variable (h : Slots g J d)

def extra (x : Fin d → ℝ) :=
  assemble (o.scales.card+1) (Width n k J) (Function.extend h.e x 0)

theorem extra_active (x : Fin d → ℝ) (i : Fin (Width n k J)) (c : o.Component)
    (hc : g ((finProdFinEquiv (m:=J+1) (n:=n+k)).symm i).1 = c) :
    h.extra x c i = 0 := by
  exact Function.extend_apply' x (0 : Fin ((o.scales.card+1)*Width n k J) → ℝ)
    (finProdFinEquiv (c,i)) (by
      rintro ⟨z,hz⟩
      exact h.free z _ _ hz hc)

theorem signed_zero (f : Correction.Frozen k m n J) (i : Fin n) (z : Fin d) :
    (assemble _ _).symm (signedColumns o f g i) (h.e z) = 0 := by
  obtain ⟨⟨c,j⟩,he⟩ := finProdFinEquiv.surjective (h.e z)
  obtain ⟨⟨r,u⟩,hu⟩ := (finProdFinEquiv (m:=J+1) (n:=n+k)).surjective j
  have hn := h.free z c j he.symm
  rw [← hu] at hn
  rw [Equiv.symm_apply_apply] at hn
  rw [← he,assemble_symm_apply,← hu]
  simp only [signedColumns,WithLp.ofLp_toLp,assemble_symm_apply,ite_eq_right hn]
  rfl

theorem extra_read (x : Fin d → ℝ) (z : Fin d) :
    (assemble _ _).symm (h.extra x) (h.e z) = x z := by
  rw [extra,LinearEquiv.symm_apply_apply,h.e.injective.extend_apply]


theorem combined_energy (f : Correction.Frozen k m n J) (i : Fin n) (x : Fin d → ℝ) :
    (∑ c, ‖(signedColumns o f g i + h.extra x) c‖^2) =
      (∑ c, ‖signedColumns o f g i c‖^2) + ∑ z, x z^2 := by
  let y := (assemble _ _).symm (signedColumns o f g i)
  let u := (assemble _ _).symm (h.extra x)
  have hn (z) (hz : z ∉ univ.map h.e) : u z = 0 := by
    unfold u extra
    rw [LinearEquiv.symm_apply_apply]
    exact Function.extend_apply' x (0 : Fin ((o.scales.card+1)*Width n k J) → ℝ) z (by
      rintro ⟨j,hj⟩
      exact hz (mem_map.mpr ⟨j,mem_univ _,hj⟩))
  have hp (z) : (y z+u z)^2 = y z^2 + u z^2 := by
    by_cases hz : z ∈ univ.map h.e
    · obtain ⟨j,_,rfl⟩ := mem_map.mp hz
      simp [y,h.signed_zero]
    · simp [hn z hz]
  have hx : (∑ z, u z^2) = ∑ j, x j^2 := by
    rw [← sum_subset (subset_univ (univ.map h.e))
      (fun z _ hz => by rw [hn z hz,zero_pow (by decide : (2:ℕ) ≠ 0)]),sum_map]
    simp only [u,extra_read]
  rw [← assemble_norm,← assemble_norm,map_add]
  simp only [Pi.add_apply]
  exact (sum_congr rfl (fun z _ => hp z)).trans (by rw [sum_add_distrib,hx])

theorem unused_block (x : Fin d → ℝ) (j : Fin (J+1)) :
    unpack (J+1) (n+k) (h.extra x (g j)) j = 0 := by
  ext l
  exact h.extra_active x (finProdFinEquiv (j,l)) (g j) (by rw [Equiv.symm_apply_apply])

theorem projected_zero (p : ℕ → Submodule ℝ (X (n+k))) (x : Fin d → ℝ) :
    proj (groupedSpace o g p J) (h.extra x) = 0 := by
  funext c
  apply (unpack (J+1) (n+k)).injective
  funext j
  rw [Pi.zero_apply,map_zero,Pi.zero_apply]
  change unpack (J+1) (n+k) ((groupedSpace o g p J c).starProjection (h.extra x c)) j = _
  rw [groupedSpace,product_project]
  by_cases he : g j = c
  · rw [← he,unused_block,map_zero]
  · rw [ite_eq_right he]
    exact Submodule.mem_bot ℝ |>.mp ((⊥ : Submodule ℝ (X (n+k))).starProjection_apply_mem _)

theorem extracted_eq (v : o.Component → X (Width n k J)) (x : Fin d → ℝ) :
    extracted o g (v + h.extra x) = extracted o g v := by
  funext i
  by_cases hi : i < J+1
  · simp only [extracted,dite_eq_left hi,Pi.add_apply,WithLp.ofLp_add,map_add]
    have h₀ := h.unused_block x ⟨i,hi⟩
    change assemble (J+1) (n+k) (h.extra x (g i)).ofLp ⟨i,hi⟩ = 0 at h₀
    rw [h₀,WithLp.ofLp_zero,add_zero]
  · simp [extracted,hi]

end Slots
end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # §9.1. The enlarged second space and its two chain tests -/
noncomputable section
namespace Slicing.Paper.LateSign.Slots
open Matrix Finset Lift Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise
variable {N n k m J d r : ℕ} {o : OrderData N n k} {g : ℕ → o.Component}
  (h : Slots g J d) (f : Correction.Frozen k m n J)
  (p : ℕ → Submodule ℝ (X (n+k))) (H : Rows d n)

def augmented (i : Fin n) := signedColumns o f g i + h.extra (H.col i)

theorem read (i : Fin n) (z : Fin d) :
    (assemble _ _).symm (h.augmented f H i) (h.e z) = H z i := by
  rw [augmented,map_add,Pi.add_apply,signed_zero,zero_add,extra_read]
  rfl

theorem energy (i : Fin n) :
    (∑ c, ‖h.augmented f H i c‖^2) =
      (∑ j ∈ range (J+1), normSq ((f.columns j).col i)) + normSq (H.col i) := by
  rw [augmented,combined_energy,column_energy]
  simp only [normSq,dotProduct,sq]

theorem project (v : o.Component → X (Width n k J)) (x : Fin d → ℝ) :
    proj (groupedSpace o g p J) (v+h.extra x) = proj (groupedSpace o g p J) v := by
  change projCLM (groupedSpace o g p J) (v+h.extra x) = _
  rw [map_add,show projCLM (groupedSpace o g p J) (h.extra x) = 0 from h.projected_zero p x,
    add_zero]
  rfl

theorem extra_smul (a : ℝ) (x : Fin d → ℝ) : a • h.extra x = h.extra (a • x) := by
  rw [extra,extra,← map_smul]
  congr 1
  funext i
  by_cases hi : i ∈ Set.range h.e
  · obtain ⟨z,rfl⟩ := hi
    rw [Pi.smul_apply,h.e.injective.extend_apply,h.e.injective.extend_apply]
    rfl
  · rw [Pi.smul_apply,Function.extend_apply' _ _ _ hi,Function.extend_apply' _ _ _ hi,
      Pi.zero_apply,smul_zero]

theorem error_shift (x : Fin n → ℝ) (ε : Vertex n) :
    errorVec (h.augmented f H) x ε =
      errorVec (signedColumns o f g) x ε + h.extra (H *ᵥ (point ε - x)) := by
  simp only [errorVec,augmented,smul_add,sum_add_distrib]
  congr 1
  apply (assemble (o.scales.card+1) (Width n k J)).symm.injective
  simp only [extra,map_sum,map_smul,LinearEquiv.symm_apply_apply]
  funext i
  by_cases hi : i ∈ Set.range h.e
  · obtain ⟨z,rfl⟩ := hi
    simp only [Finset.sum_apply,Pi.smul_apply,h.e.injective.extend_apply,smul_eq_mul,
      mulVec,dotProduct,Pi.sub_apply,Matrix.col,transpose_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · rw [Function.extend_apply' _ _ _ hi,Pi.zero_apply,Finset.sum_apply]
    exact sum_eq_zero fun j _ => by
      rw [Pi.smul_apply,Function.extend_apply' _ _ _ hi,Pi.zero_apply,smul_zero]

theorem fixed_eq (x : Fin n → ℝ) (ε : Vertex n) :
    fixed (groupedSpace o g p J) (h.augmented f H) x ε =
      fixed (groupedSpace o g p J) (signedColumns o f g) x ε := by
  unfold fixed
  rw [h.error_shift,h.project]

theorem raw_eq (x : Fin n → ℝ) (ε : Vertex n) :
    raw (grouped o f g) (h.augmented f H) x ε =
      raw (grouped o f g) (signedColumns o f g) x ε := by
  funext c
  unfold raw
  rw [grouped_eval,grouped_eval,h.error_shift,h.extracted_eq]

end Slicing.Paper.LateSign.Slots
end
end

@[expose] public section

/-! # §9.1. Compatibility of the chain tests with the original signing body -/
noncomputable section
namespace Slicing.Paper.LateSign.Slots
open Matrix Finset Lift Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise
variable {N n k m J d r : ℕ} {o : OrderData N n k} {g : ℕ → o.Component}
  (h : Slots g J d) (f : Correction.Frozen k m n J)
  (p : ℕ → Submodule ℝ (X (n+k))) (A : Fin r → Fin n → ℝ) (B : ℝ)
  (M : Fin 2 → Rows k d)

def both :=
  chainBody (d:=o.scales.card+1) (b:=Width n k J) (padRows h.e (M 0)) ∩
  chainBody (d:=o.scales.card+1) (b:=Width n k J) (padRows h.e (M 1))

theorem both_body : Lift.Body (h.both M) := (chain_body _).inter (chain_body _)

theorem both_loss : (law (o.scales.card+1) (Width n k J)).real (h.both M)ᶜ ≤ 1/20 := by
  rw [both,Set.compl_inter]
  exact (MeasureTheory.measureReal_union_le _ _).trans
    ((add_le_add (chain_loss _) (chain_loss _)).trans (by norm_num))

theorem both_of_zero {v : o.Component → X (Width n k J)}
    (hz : (assemble _ _).symm v ∘ h.e = 0) : v ∈ h.both M := by
  have hm (j) : v ∈ chainBody (padRows h.e (M j)) := by
    simp only [chainBody,matrixBody,fourthBody,Set.mem_inter_iff,Set.mem_ofPred_eq,
      padRows_mul,hz,mulVec_zero]
    constructor
    · simpa [normSq] using mul_nonneg (by norm_num : (0:ℝ) ≤ 100)
        (frob_matrix_nn (padRows h.e (M j)))
    · simpa [fourthNorm] using mul_nonneg (by norm_num : (0:ℝ) ≤ 300)
        (fourthSum_nn (padRows h.e (M j)))
  exact ⟨hm _,hm _⟩

variable {v : o.Component → X (Width n k J)} {x : Fin d → ℝ}

theorem frob_erase (hv : v + h.extra x ∈ frobBody o f g p) : v ∈ frobBody o f g p := by
  simp only [frobBody,matrixBody,Set.mem_inter_iff,Set.mem_ofPred_eq,flatten_eval,
    h.extracted_eq] at hv ⊢
  exact hv

theorem signed_erase (hv : v + h.extra x ∈ signedBody f g A p B) :
    v ∈ signedBody f g A p B := by
  refine ⟨?_,?_⟩
  · have h₁ := (mem_constraints _ (forms f g A)).mp hv.1
    refine (mem_constraints _ (forms f g A)).mpr ⟨fun i => Fin.elim0 i,?_⟩
    intro l
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective l
    have hh := h₁.2 (finProdFinEquiv (i,j))
    rw [form_apply,h.extracted_eq] at hh
    rw [form_apply]
    exact hh
  · have hm := hv.2
    rw [Set.mem_preimage,h.project] at hm
    exact hm

theorem read_error (y : Fin n → ℝ) (ε : Vertex n) :
    (assemble _ _).symm (signingConstant⁻¹ • errorVec (signedColumns o f g) y ε) ∘ h.e = 0 := by
  funext j
  simp only [Function.comp_apply,errorVec,map_smul,map_sum,Pi.smul_apply,Finset.sum_apply,
    signed_zero,smul_zero,sum_const_zero,Pi.zero_apply]

theorem body_erase (H : Rows d n) (y : Fin n → ℝ) (ε : Vertex n)
    (hv : errorVec (h.augmented f H) y ε ∈ signingConstant •
      ((h.both M ∩ signedBody f g A p B) ∩ frobBody o f g p)) :
    errorVec (signedColumns o f g) y ε ∈ signingConstant •
      ((h.both M ∩ signedBody f g A p B) ∩ frobBody o f g p) := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ signingConstant_pos.ne',h.error_shift,smul_add,
    h.extra_smul] at hv
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ signingConstant_pos.ne']
  exact ⟨⟨h.both_of_zero M (h.read_error f y ε),h.signed_erase f p A B hv.1.2⟩,
    h.frob_erase f p hv.2⟩

end Slicing.Paper.LateSign.Slots
end
end
