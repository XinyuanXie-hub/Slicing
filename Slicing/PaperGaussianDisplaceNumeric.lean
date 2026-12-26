module

public import Slicing.PaperSignedFallBody
public import Slicing.PaperCorrectionMapDelta

@[expose] public section

/-! # §6. The dyadic summation in (35)

On a set where 1/2 ≤ Z ≤ m, (32) at 1 gives the count, halving the
truncation level gives the first moment, and (32) at m gives the second.
-/
noncomputable section
namespace Slicing.Paper.FallMoments
open Finset
variable {k : ℕ} {z : Fin k → ℝ} {S : Finset (Fin k)} {m A : ℝ}

def Tail (z : Fin k → ℝ) (m A : ℝ) :=
  ∀ u : ℝ, 1 ≤ u → u ≤ m →
    (∑ j, Real.log (1+(z j)^2/u^2)) ≤ A/u

theorem Tail.restrict (h : Tail z m A) (S : Finset (Fin k)) {u : ℝ}
    (hu : 1 ≤ u) (hu' : u ≤ m) :
    (∑ j ∈ S, Real.log (1+(z j)^2/u^2)) ≤ A/u :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ =>
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))).trans (h u hu hu')

theorem Tail.count (h : Tail z m A) (hm : 1 ≤ m)
    (hz : ∀ j ∈ S, 1/2 ≤ z j) : (S.card:ℝ) ≤ 5*A := by
  have hh := h.restrict S le_rfl hm
  rw [div_one] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 5))
  rw [mul_sum]
  calc
    _ = ∑ _j ∈ S, (1:ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      have hp := pow_le_pow_left₀ (by norm_num) (hz j hj) 2
      have he := Real.log_le_log (by norm_num : (0:ℝ) < 5/4)
        (show 5/4 ≤ 1+(z j)^2/(1:ℝ)^2 by norm_num; linarith)
      linarith only [he,Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 5/4)]

private theorem halve (x : ℝ) {u : ℝ} (hu : 0 < u) :
    min x (2*u) ≤ min x u + 2*u*Real.log (1+x^2/u^2) := by
  rcases le_total x u with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))))
  rw [min_eq_right h]
  have he : 1/2 ≤ Real.log (1+x^2/u^2) :=
    (by linarith only [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by
        linarith only [(one_le_div (sq_pos_of_pos hu)).mpr (pow_le_pow_left₀ hu.le h 2)]))
  exact (min_le_right _ _).trans (by linarith only [mul_le_mul_of_nonneg_left he hu.le])


theorem Tail.truncated (h : Tail z m A) (hm : 1 ≤ m) (ha : 0 ≤ A)
    (hz : ∀ j ∈ S, 1/2 ≤ z j) (l : ℕ) (u : ℝ) (hu : u ≤ m)
    (hl : u ≤ 2^l) :
    (∑ j ∈ S, min (z j) u) ≤ (10+2*l)*A := by
  have hbase (v : ℝ) (hv : v ≤ 2) :
      (∑ j ∈ S, min (z j) v) ≤ 10*A := by
    have ht := sum_le_sum (s:=S) fun j _ => (min_le_right (z j) v).trans hv
    rw [sum_const,nsmul_eq_mul] at ht
    linarith only [ht,h.count hm hz]
  induction l generalizing u with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,add_zero]
    exact hbase u (by simpa using hl.trans (show (2:ℝ)^0 ≤ 2 by norm_num))
  | succ l ih =>
    rcases le_total u 2 with h₂|h₂
    · exact (hbase u h₂).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (by positivity)) ha)
    let v := u/2
    have hv : 1 ≤ v := by unfold v; linarith only [h₂]
    have hp := zero_lt_one.trans_le hv
    have hv' : v ≤ m := by unfold v; linarith only [hu,h₂]
    have hv₀ : v ≤ 2^l := by unfold v; rw [pow_succ] at hl; linarith only [hl]
    have hs := sum_le_sum (s:=S) fun j _ => halve (z j) hp
    rw [show 2*v = u by unfold v; ring,sum_add_distrib,← mul_sum] at hs
    refine hs.trans ((add_le_add (ih v hv' hv₀)
      (mul_le_mul_of_nonneg_left (h.restrict S hv hv') (by linarith only [h₂] : 0 ≤ u))).trans_eq ?_)
    rw [show u*(A/v) = 2*A by rw [show u = 2*v by unfold v; ring]; field_simp]
    push_cast
    ring

theorem Tail.second (h : Tail z m A) (hm : 1 ≤ m)
    (hz : ∀ j ∈ S, 1/2 ≤ z j) (hz' : ∀ j ∈ S, z j ≤ m) :
    (∑ j ∈ S, (z j)^2) ≤ 2*m*A := by
  have hp := zero_lt_one.trans_le hm
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h.restrict S hm le_rfl)
    (by positivity : 0 ≤ 2*m^2)).trans_eq (by field_simp))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  let x := (z j)^2/m^2
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := (div_le_one (sq_pos_of_pos hp)).mpr
    (pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 1/2).trans (hz j hj)) (hz' j hj) 2)
  have he : x/2 ≤ Real.log (1+x) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hx' hx]
  exact le_trans (le_of_eq (by unfold x; field_simp))
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*m^2))


variable {N : ℕ} {ι : Type*}

theorem Tail.first {q : Groups N k ι} (h : Tail z q.mStar A) (ha : 0 ≤ A)
    (hz : ∀ j ∈ S, 1/2 ≤ z j) (hz' : ∀ j ∈ S, z j ≤ q.mStar) :
    (∑ j ∈ S, z j) ≤ 13*T N*A := by
  let l := ⌈6*T N⌉₊
  have ht := q.tp
  have hl : 6*T N ≤ (l:ℝ) := Nat.le_ceil _
  have hl' : (l:ℝ) < 6*T N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm : q.mStar ≤ (2:ℝ)^l := by
    refine q.star_le.trans ?_
    have hp := zero_lt_one.trans_le q.hl
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    change ((2:ℕ):ℝ)*T N ≤ _
    push_cast
    have hlog : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg l),hl,ht]
  calc
    _ = ∑ j ∈ S, min (z j) q.mStar :=
      sum_congr rfl fun j hj => (min_eq_left (hz' j hj)).symm
    _ ≤ _ := (h.truncated q.star_ge ha hz l _ le_rfl hm).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hl',q.ht]) ha)

end Slicing.Paper.FallMoments
end
end

@[expose] public section

/-! # §8. The two post-(42) sets of marks and their contribution to (61) -/
noncomputable section
namespace Slicing.Paper.LateSign.InitialPair.Split
open Matrix Finset
open scoped Classical
variable {N n k d b : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : Reserved.System w o J C μ b} {r : Proposal s.q s.rows}
  {p : InitialPair N k d} {V : ℝ} (t : p.Split V)

/-- X₀ includes all marks through (42). -/
def marks (X₀ : Finset (Fin k)) := X₀ ∪ (p.D \ t.S)

theorem sub_D : t.S ⊆ p.D := t.sub.trans sdiff_subset

theorem falls_after (y : Reserved.Data q r) (X₀ : Finset (Fin k))
    (hD : p.D = (s.q.ordinary \ X₀).filter fun j => w.fall s.q.ordinary j)
    (hX : r.X = t.marks X₀) :
    y.falls = t.S := by
  ext j
  rw [Reserved.Data.falls,mem_filter,mem_sdiff,hX,marks,mem_union,mem_sdiff]
  have he : j ∈ p.D ↔ (j ∈ s.q.ordinary ∧ j ∉ X₀) ∧ w.fall s.q.ordinary j := by
    rw [hD,mem_filter,mem_sdiff]
  have hh : j ∈ t.S → j ∈ p.D := fun h => t.sub_D h
  tauto

theorem mark_count (X₀ Z : Finset (Fin k)) :
    ((t.marks X₀ \ Z).card:ℝ) ≤ ((X₀ \ Z).card:ℝ) + (32*p.C^2+4*p.C)*p.a^2*p.s := by
  have hs : t.marks X₀ \ Z ⊆ (X₀ \ Z) ∪ (p.D \ t.S) := by
    intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    rcases mem_union.mp hj with h|h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hn⟩)
    · exact mem_union_right _ h
  refine le_trans ?_ (add_le_add le_rfl t.removed)
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

theorem bound42 (y : Reserved.Data q r) (X₀ : Finset (Fin k)) {K G A : ℝ}
    (hX : r.X = t.marks X₀) (hl : s.late = true) (hs : p.s = T N^(varsigma N y.D))
    (ha : p.a^2 = s.W w o/(T N^3*(T N^(varsigma N y.D))^2))
    (hG : G + (32*p.C^2+4*p.C) ≤ K*(65*A))
    (hbase : ((X₀ \ y.incoming.deferred).card:ℝ) ≤
      K*(s.d.a*w.V/(s.q.M*T N)) + s.dFail w o y.D G) :
    ((r.X \ y.incoming.deferred).card:ℝ) ≤
      K*(s.d.a*w.V/(s.q.M*T N) + s.dFail w o y.D (65*A)) := by
  have ht := s.q.tp
  have hsp := Real.rpow_pos_of_pos ht (varsigma N y.D)
  have he : s.W w o/(T N^3*T N^(varsigma N y.D)) = p.a^2*p.s := by
    rw [ha,hs]
    field_simp
  have hu (Z) : s.dFail w o y.D Z = Z*(p.a^2*p.s) := by
    rw [s.failure_scale w o y.D Z hl,mul_div_assoc,he]
  rw [hX,mul_add,hu]
  rw [hu] at hbase
  have hp : 0 ≤ p.a^2*p.s := mul_nonneg (sq_nonneg _) (zero_le_one.trans p.hs)
  exact (t.mark_count _ _).trans ((add_le_add hbase le_rfl).trans
    (by linarith only [mul_le_mul_of_nonneg_right hG hp]))

/-- The two nonzero rows of the split equal the prescribed normalized
fall row minus the terminal contribution. -/
theorem layout_rows (y : Reserved.Data q r) (H : Matrix (Fin d) (Fin n) ℝ)
    (hS : y.falls = t.S) (h₀ : y.G₀ = t.G₀ H) (h₁ : y.G₁ = t.G₁ H)
    (ht : ∀ j ∈ t.S, p.u j ᵥ* H = (w.g j)⁻¹ • s.d.v j -
      ((s.target j/w.g j)*(eta N y.D/L N^2)) • y.Z 3 j) :
    (∀ j ∉ y.falls, y.G₀.row j = 0) ∧
    (∀ j ∈ y.falls, (w.g j)⁻¹ • s.d.v j = y.G₀.row j + y.G₁.row j +
      ((s.target j/w.g j)*(eta N y.D/L N^2)) • y.Z 3 j) := by
  rw [hS,h₀,h₁]
  exact ⟨fun _ hj => (t.zero_off H hj).1,fun j hj =>
    t.normalized_row H hj _ _ _ _ _ (ht j hj)⟩

end Slicing.Paper.LateSign.InitialPair.Split
end
end

@[expose] public section

/-! # §8. From the two insertion tests to the concrete split used in §9 -/
noncomputable section
namespace Slicing.Paper.LateSign.InsertionTest
open Matrix Finset Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N n k m l : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {U F M D : ℝ} (x : InsertionTest N n k m l)

/-- The cardinal hypothesis on InitialPair follows from (35), (11) and
the lower bound on W. M may grow up to T. -/
theorem card_scale (S : Finset (Fin k)) (hD : 1 < D) (hl : s.late = true)
    (hc : 0 ≤ s.cp) (ha : o.a = s.d.a) (hmin : 1/L N ≤ o.a)
    (hM : M ≤ T N) (hS : (S.card:ℝ) ≤ M*w.V) :
    (S.card:ℝ)/L N^2 ≤ s.W w o/(T N^3*(T N^(varsigma N D))^2) := by
  have hv := MaxInput.V_nonneg_lift w (ha ▸ o.ap.le)
  have ht : 1 < T N := by linarith only [s.q.ht]
  have ht' := zero_lt_one.trans ht
  have hs : T N^(varsigma N D) ≤ T N := (Real.rpow_le_rpow_of_exponent_le ht.le
    ((varsigma_bounds ht hD).2.trans (by norm_num : (1:ℝ)/8 ≤ 1))).trans_eq (Real.rpow_one _)
  have hL := zero_lt_one.trans_le s.q.hl
  have hw := MaxInput.W_lower w o hl hc ha (le_refl (0:ℝ))
  rw [add_zero,mul_assoc] at hw
  have hw' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmin hv)
    (sq_nonneg _)).trans ((le_add_of_nonneg_right (mul_nonneg ht'.le o.Q_nn)).trans hw)
  have hu : T N^4 ≤ L N := (pow_le_pow_right₀ ht.le
    (by decide : (4:ℕ) ≤ 7)).trans (SignedFall.seventh s.q.ht s.q.hl)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (T N*w.V)*(T N^3*T N^2) := mul_le_mul
      (hS.trans (mul_le_mul_of_nonneg_right hM hv))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (by positivity))
      (by positivity) (by positivity)
    _ = T N^2*w.V*T N^4 := by ring
    _ ≤ T N^2*w.V*L N := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = T N^2*(1/L N*w.V)*L N^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hw' (sq_nonneg _)

theorem split_at (hv : 0 ≤ w.V) (ha : 0 ≤ x.a)
    (hW : s.W w o ≤ L N^10*w.V) (he : x.a^2 = s.W w o/(T N^3*x.s^2))
    (hM : M ≤ L N) (hsize : (x.D.card:ℝ) ≤ M*w.V)
    (hu : 0 ≤ U) (hk : ∀ j < l, (x.c 0).κ j ≤ U)
    (hf : 0 < F) (hd : ∀ v, normSq (x.Df *ᵥ v) ≤ F*normSq v) (hm : U*F ≤ L N^6) :
    Nonempty (x.pair.Split w.V) := by
  have hL : 1 ≤ L N := s.q.hl
  have ht := s.q.tp
  have hp := zero_lt_one.trans_le x.hs
  have hA : x.a^2*x.s^2 ≤ L N^12 * w.V := by
    have hh : x.a^2*x.s^2 = s.W w o/T N^3 := by rw [he]; field_simp
    rw [hh]
    refine (div_le_div_of_nonneg_right hW (by positivity)).trans ?_
    exact (div_le_self (by positivity) (one_le_pow₀ x.ht)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by decide)) hv)
  exact x.pair.split52 ha hv hA (hsize.trans (mul_le_mul_of_nonneg_right hM hv))
    (x.operator_bound hu hk hf hd hm)

end Slicing.Paper.LateSign.InsertionTest
end
end

@[expose] public section

/-! # §8–9. Identifying the actual rows of the signing lists -/
noncomputable section
namespace Slicing.Paper.LateSign.InsertionTest
open Matrix Finset Slicing.Manuscript.MatrixDrop
open scoped Classical
open Slicing.Body (signingConstant)
variable {N n k m l b : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ δ : ℝ} {J : Finset (Fin n)}
  {q : Reserved.System w o J C μ b} {r : Proposal s.q s.rows}
  {p : Reserved.Data q r} {x : InsertionTest N n k m l}
  {t : x.pair.Split w.V} {X₀ : Finset (Fin k)}

/-- X₀ precedes the last two sets of marks. The row decompositions are
required only on the final surviving set. -/
structure Aligned (p : Reserved.Data q r) (x : InsertionTest N n k m l)
    (t : x.pair.Split w.V) (X₀ : Finset (Fin k)) (δ : ℝ) : Prop where
  initial : x.D = (s.q.ordinary \ X₀).filter fun j => w.fall s.q.ordinary j
  marks : r.X = t.marks X₀
  a : p.a = x.a
  scale : x.a^2 = s.W w o/(T N^3*(T N^(varsigma N p.D))^2)
  power : x.s = T N^(varsigma N p.D)
  low : p.G₀ = t.G₀ x.vertical
  high : p.G₁ = t.G₁ x.vertical
  terminalR : ∀ j ∈ t.S, ∃ i, s.rows.c j ᵥ* x.beginAt 1 = (eta N p.D/L N^2) • p.B i
  orientation : q.c = -(∑ j ∈ t.S, (w.g j)⁻¹ • (s.d.v j ᵥ* x.beginAt 1))
  terminal : ∀ j ∈ t.S, s.rows.c j ᵥ* x.endAt 0 = (eta N p.D/L N^2) • p.Z 3 j
  threshold : |eta N p.D/L N^2| * (4*signingConstant) ≤ δ
  gaussian : ∀ j ∈ t.S, ∃ a, s.rows.c j = (a:ℝ) • p.U j ∧ |a| ≤ 6*δ
  ordinary : ∀ j ∈ s.q.ordinary \ r.X, j ∉ t.S → ∃ i l a z u,
    s.rows.c j = (a:ℝ) • p.B i ∧ s.rows.c j = (z:ℝ) • p.Z l j ∧
    s.rows.c j = (u:ℝ) • p.U j ∧ |a| *(4*signingConstant) + |z| *p.K + |u|/6 ≤ r.c₁/8
  exception : ∀ j ∈ s.q.exceptional \ r.X, ∃ a,
    s.d.v j = (a:ℝ) • p.E j ∧ |a| ≤ |w.g j|/4

theorem Aligned.falls (h : Aligned p x t X₀ δ) : p.falls = t.S :=
  t.falls_after p X₀ h.initial h.marks

theorem Aligned.layout (h : Aligned p x t X₀ δ) (hr : x.Realizes w)
    : p.Layout (x.beginAt 1) δ := by
  refine ⟨?_,?_,?_,?_,?_,?_,h.exception⟩
  · rw [h.falls]
    exact h.orientation
  · rw [h.falls,h.low]
    exact fun _ hj => (t.zero_off x.vertical hj).1
  · rw [h.falls,h.low,h.high]
    exact fun j hj => hr.split t hj (h.terminal j hj)
  · rw [h.falls]
    intro j hj
    obtain ⟨i,hi⟩ := h.terminalR _ hj
    exact ⟨i,_,hi,h.threshold⟩
  · rw [h.falls]
    exact h.gaussian
  · rw [h.falls]
    exact h.ordinary

end Slicing.Paper.LateSign.InsertionTest
end
end

@[expose] public section

/-! # §9.1. Late signing from the two chain bounds through (61)

The same signs enter the failure lists, the prepared lifts and the signed
fall comparison. The two chains use (50) with a common constant F.
The estimate (54) follows from the chain computation and the row tests. -/
noncomputable section
namespace Slicing.Paper.Reserved.Data.Choice
open Matrix Finset LateSign
open Slicing.Body (signingConstant)
variable {N n k b : ℕ} {ι β : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows} {p : Data q r} (c : p.Choice)
  {E : Matrix (Fin n) (Fin n) ℝ} {M A δ ε ε₁ K F : ℝ}
  {Y : Fin n → ℝ} {I : Finset β}

theorem estimates (P : Height.Params s.data) (z : RowWidths N) (hz : z.D = p.D)
    (hl : s.late = true) (hDr : P.drad = 1) (hcp : 0 ≤ s.cp) (hoa : o.a = s.d.a)
    (hM : 0 ≤ M) (hA : 9*reserveCoeff p.reserveFactor C p.K M s.q.M ≤ A)
    (hα : P.α⁻¹ ≤ A) (hδ : 0 ≤ δ) (hδ' : δ ≤ T N*L N^(-9/5:ℝ))
    (he : s.d.ε = 1/(N:ℝ)^10) (hs : p.steep ⊆ r.X) (hc : 4/r.c₁ ≤ T N)
    (hcount : (p.falls.card:ℝ) ≤ M*w.V)
    (h₁ : (∑ j ∈ p.falls, |s.target j/w.g j|) ≤ M*(T N*w.V))
    (h₂ : (∑ j ∈ p.falls, (s.target j / w.g j)^2) ≤ M*(s.q.mStar*w.V))
    (ha : p.a^2 ≤ s.W w o/(T N^3*(T N^(varsigma N p.D))^2))
    (h : p.Layout E δ)
    (h₀c : c.From50 c.ξ F) (h₁c : c.From50 (E *ᵥ c.ξ) F)
    (hF : (4*signingConstant)^2*M*s.q.M ≤ F) (hQ : chainCoeff F ≤ A)
    (B : (c.parts (E *ᵥ c.ξ)).Blocks Y I ε) (hI : 3*I.card*ε ≤ δ)
    (hsmall : ε₁ ≤ 1) (hk : r.C ≤ K)
    (hrate : totalRate p.l₀ p.δ p.κ p.cw p.K (L N) ≤ ε₁/2)
    (hε : (65*A)/T N^(varsigma N p.D) ≤ ε₁/2)
    (h42 : ((r.X \ p.incoming.deferred).card:ℝ) ≤
      K*(s.d.a*w.V/(s.q.M*T N) + s.dFail w o p.D (65*A))) :
    c.signing.FallInput (c.parts (E *ᵥ c.ξ)) o p.D A P.θ δ ∧
    c.signing.Estimates o z ε₁ K (65*A) ∧
    c.signing.edNext ≤ ε₁*c.signing.X + s.dFail w o p.D (65*A) ∧
    c.signing.eNext ≤ 2*c.signing.X + s.dFail w o p.D (65*A) := by
  have hD := z.hd.trans_eq hz
  have hB : 0 ≤ p.reserveFactor := by unfold reserveFactor; positivity
  have hmiss := c.earlier_small hrate
  have hearly : (c.signing.earlier.card:ℝ) ≤ c.signing.X := by
    apply (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
    exact hmiss.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [hsmall]))
  have ho (j) (hj : j ∉ c.signing.falls) : (p.G₀ *ᵥ c.ζ) j = 0 := by
    change p.G₀.row j ⬝ᵥ c.ζ = 0
    rw [h.zero_off _ hj,zero_dotProduct]
  obtain ⟨h54,hout⟩ := c.eq54_of_eq50 hl hcp hoa hD hM hF hQ h₂ h₀c h₁c
  have hf : c.signing.FallInput (c.parts (E *ᵥ c.ξ)) o p.D A P.θ δ :=
    c.bounds.fall_input P hl hDr hcp hoa q.ha' hD hB q.hp.pos.le hM hA hα hδ hδ'
      he hs hc hcount h₁ h₂ c.reserve_count ha rfl rfl ho (c.reserve_split h)
      c.not_flagged (c.fall_orientation h) h54 hout hearly (c.last_eq _ (c.relative_nonfall h))
      (fun j hj => c.gaussian_units h j (mem_sdiff.mp hj).1) (c.terminal h)
  exact ⟨hf,c.late_counts z hz hf B hI hl hsmall hk hrate hε h42⟩

end Slicing.Paper.Reserved.Data.Choice
end
end

@[expose] public section

/-! # §8–9. Late failure counts for the signs on the actual insertion operators

The estimates on the initial fall list apply before the two sets of marks.
The same split determines the auxiliary operators, fall list, and orientation. -/
noncomputable section
namespace Slicing.Paper.Reserved.Data.Choice
open Matrix Finset LateSign Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
open Slicing.Body (signingConstant)
variable {N n k b m l : ℕ} {ι β : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows} {p : Data q r} (c : p.Choice)
  {x : InsertionTest N n k m l} {t : x.pair.Split w.V} {X₀ : Finset (Fin k)} {G : ℝ} {M A δ ε ε₁ K F : ℝ}
  {Y : Fin n → ℝ} {I : Finset β}

theorem actual_estimates (hr : x.Realizes w) (hp : p.Packing x)
    (h : InsertionTest.Aligned p x t X₀ δ)
    (P : Height.Params s.data) (z : RowWidths N) (hz : z.D = p.D)
    (hl : s.late = true) (hDr : P.drad = 1) (hcp : 0 ≤ s.cp) (hoa : o.a = s.d.a)
    (hM : 0 ≤ M) (hA : 9*reserveCoeff p.reserveFactor C p.K M s.q.M ≤ A)
    (hα : P.α⁻¹ ≤ A) (hδ : 0 ≤ δ) (hδ' : δ ≤ T N*L N^(-9/5:ℝ))
    (he : s.d.ε = 1/(N:ℝ)^10) (hs : p.steep ⊆ r.X) (hc : 4/r.c₁ ≤ T N)
    (hcount : (x.D.card:ℝ) ≤ M*w.V)
    (h₁ : (∑ j ∈ x.D, |s.target j/w.g j|) ≤ M*(T N*w.V))
    (h₂ : (∑ j ∈ x.D, (s.target j / w.g j)^2) ≤ M*(s.q.mStar*w.V))
    (hchain : 1 + 96*(comparisonConstant x.C)^2 ≤ F)
    (hF : (4*signingConstant)^2*M*s.q.M ≤ F) (hQ : chainCoeff F ≤ A)
    (B : (c.parts (x.beginAt 1 *ᵥ c.ξ)).Blocks Y I ε) (hI : 3*I.card*ε ≤ δ)
    (hsmall : ε₁ ≤ 1) (hk : r.C ≤ K)
    (hrate : totalRate p.l₀ p.δ p.κ p.cw p.K (L N) ≤ ε₁/2)
    (hε : (65*A)/T N^(varsigma N p.D) ≤ ε₁/2)
    (hG : G + (32*x.pair.C^2+4*x.pair.C) ≤ K*(65*A))
    (hbase : ((X₀ \ p.incoming.deferred).card:ℝ) ≤
      K*(s.d.a*w.V/(s.q.M*T N)) + s.dFail w o p.D G) :
    c.signing.FallInput (c.parts (x.beginAt 1 *ᵥ c.ξ)) o p.D A P.θ δ ∧
    c.signing.Estimates o z ε₁ K (65*A) ∧
    c.signing.edNext ≤ ε₁*c.signing.X + s.dFail w o p.D (65*A) ∧
    c.signing.eNext ≤ 2*c.signing.X + s.dFail w o p.D (65*A) := by
  have h42 := t.bound42 p X₀ h.marks hl h.power h.scale hG hbase
  have ha := ((congrArg (fun z : ℝ => z^2) h.a).trans h.scale).le
  have hsub : p.falls ⊆ x.D := by rw [h.falls]; exact t.sub_D
  refine c.estimates P z hz hl hDr hcp hoa hM hA hα hδ hδ' he hs hc
    ?_ ?_ ?_ ha (h.layout hr)
    (c.from50_first hr hp h.scale.le hchain) (c.from50_second hr hp h.scale.le hchain)
    hF hQ B hI hsmall hk hrate hε h42
  · exact (Nat.cast_le.mpr (card_le_card hsub)).trans hcount
  · exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans h₁
  · exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans h₂

end Slicing.Paper.Reserved.Data.Choice
end
end

@[expose] public section

/-! # §9.1. Failure bounds independent of the outgoing test -/
noncomputable section
namespace Slicing.Paper.Signing.FallParts
open Matrix Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {r : Proposal s.q s.rows} {u v : Signing s w r}
  {p : u.FallParts} {p' : v.FallParts} {z : RowWidths N} {A θ δ ε₁ K : ℝ}

def Ready (p : u.FallParts) (o : OrderData N n k) (z : RowWidths N) (A θ δ ε₁ K : ℝ) : Prop :=
  ∀ {Y : Fin n → ℝ} {I : Finset ℕ} {ε : ℝ}, p.Blocks Y I ε → 3*I.card*ε ≤ δ →
    u.FallInput p o z.D A θ δ ∧
    u.Estimates o z ε₁ K (65*A) ∧
    u.edNext ≤ ε₁*u.X + s.dFail w o z.D (65*A) ∧
    u.eNext ≤ 2*u.X + s.dFail w o z.D (65*A)

/-- Forgetting unused slots in the correction preserves all the estimates. -/
theorem Ready.transfer (h : p.Ready o z A θ δ ε₁ K)
    (hu : u = v) (hp : HEq p p') : p'.Ready o z A θ δ ε₁ K := by
  subst v
  rwa [← eq_of_heq hp]

end Slicing.Paper.Signing.FallParts

namespace Slicing.Paper.Reserved.Data.Choice
open Matrix Finset LateSign Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
open Slicing.Body (signingConstant)
variable {N n k b m l : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows} {p : Data q r} (c : p.Choice)
  {x : InsertionTest N n k m l} {t : x.pair.Split w.V} {X₀ : Finset (Fin k)} {G : ℝ} {M A δ ε₁ K F : ℝ}


theorem actual_ready (hr : x.Realizes w) (hp : p.Packing x)
    (h : InsertionTest.Aligned p x t X₀ δ)
    (P : Height.Params s.data) (z : RowWidths N) (hz : z.D = p.D)
    (hl : s.late = true) (hDr : P.drad = 1) (hcp : 0 ≤ s.cp) (hoa : o.a = s.d.a)
    (hM : 0 ≤ M) (hA : 9*reserveCoeff p.reserveFactor C p.K M s.q.M ≤ A)
    (hα : P.α⁻¹ ≤ A) (hδ : 0 ≤ δ) (hδ' : δ ≤ T N*L N^(-9/5:ℝ))
    (he : s.d.ε = 1/(N:ℝ)^10) (hs : p.steep ⊆ r.X) (hc : 4/r.c₁ ≤ T N)
    (hcount : (x.D.card:ℝ) ≤ M*w.V)
    (h₁ : (∑ j ∈ x.D, |s.target j/w.g j|) ≤ M*(T N*w.V))
    (h₂ : (∑ j ∈ x.D, (s.target j / w.g j)^2) ≤ M*(s.q.mStar*w.V))
    (hchain : 1 + 96*(comparisonConstant x.C)^2 ≤ F)
    (hF : (4*signingConstant)^2*M*s.q.M ≤ F) (hQ : chainCoeff F ≤ A)
    (hsmall : ε₁ ≤ 1) (hk : r.C ≤ K)
    (hrate : totalRate p.l₀ p.δ p.κ p.cw p.K (L N) ≤ ε₁/2)
    (hε : (65*A)/T N^(varsigma N p.D) ≤ ε₁/2)
    (hG : G + (32*x.pair.C^2+4*x.pair.C) ≤ K*(65*A))
    (hbase : ((X₀ \ p.incoming.deferred).card:ℝ) ≤
      K*(s.d.a*w.V/(s.q.M*T N)) + s.dFail w o p.D G) :
    (c.parts (x.beginAt 1 *ᵥ c.ξ)).Ready o z A P.θ δ ε₁ K := by
  intro Y I ε B hI
  rw [hz]
  exact c.actual_estimates hr hp h P z hz hl hDr hcp hoa hM hA hα hδ hδ' he hs hc hcount h₁ h₂
    hchain hF hQ B hI hsmall hk hrate hε hG hbase

end Slicing.Paper.Reserved.Data.Choice
end
end

@[expose] public section

/-! # §6, (35) before the two extra sets of marks in §8

The endpoint case of (31) gives the score floor already on the initial
unmarked set. This avoids using the final score floor for a row that can
still be marked by either of the two lists assembled later.
-/
noncomputable section
namespace Slicing.Paper.FallMoments
open Finset Matrix LateSign
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {j : Fin k}

theorem row_bound (hd : r.Dstar = w.Dstar) (hphase : r.phaseOne = false)
    (he : s.d.ε = 1/(N:ℝ)^10) (hj : j ∉ r.I s.q.mStar) :
    (∑ i ∈ r.F₁, (s.d.v j i)^2) ≤
      r.C*s.q.p*s.q.mStar*((w.g j)^2+s.d.ε^2) := by
  let A := ∑ i ∈ r.F₁, (s.d.v j i)^2
  let z := fun i => if i ∈ r.F₁ then s.d.v j i else (0:ℝ)
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hz : ∀ i ∉ r.F₁, z i = 0 := by intro i hi; simp [z,hi]
  have hzz : (∑ i, z i^2) = A := by
    rw [← sum_subset (subset_univ r.F₁) (fun i _ hi => by simp [hz i hi])]
    exact sum_congr rfl fun i hi => by simp [z,hi]
  have hvz : (∑ i, s.rows.v j i*z i) = A := by
    rw [← sum_subset (subset_univ r.F₁) (fun i _ hi => by simp [hz i hi])]
    exact sum_congr rfl fun i hi => by simp [z,hi,MaxInput.rows,sq]
  have h0 := r.eq31 _ (RealMove.endpoint_mem _) z hz
  have h1 := (single_le_sum (f:=fun l => (∑ i, s.rows.v l i*z i)^2 /
    ((s.rows.g r.Dstar l)^2+(1/(N:ℝ)^10)^2))
    (fun _ _ => by positivity) (mem_sdiff.mpr ⟨mem_univ _,hj⟩)).trans h0
  have hg : s.rows.g r.Dstar j = w.g j := by rw [hd,w.g_eq]; rfl
  rw [hg,hvz,hzz,← he,levelFactor,hphase,ite_eq_right (by decide),mul_one] at h1
  have hp := s.d.eps_pos
  have h2 := (div_le_iff₀ (by positivity : 0 < (w.g j)^2+s.d.ε^2)).mp h1
  rcases hA.eq_or_lt with hA|hA
  · change A ≤ _
    rw [← hA]
    have hC := r.rows.constants.2
    have hp' := s.q.pp
    have hm := s.q.star_ge
    positivity
  · refine le_of_mul_le_mul_left ?_ hA
    change A*A ≤ _
    exact (show A*A = A^2 by ring).trans_le (h2.trans_eq (by ring))

theorem floor (hd : r.Dstar = w.Dstar) (hphase : r.phaseOne = false)
    (he : s.d.ε = 1/(N:ℝ)^10) (hj : j ∉ r.I s.q.mStar)
    (hs : 1/4 ≤ ∑ i ∈ r.F₁, (s.d.v j i)^2)
    (hp : 8*(r.C*s.q.p*s.q.mStar) ≤ (N:ℝ)^6) :
    s.d.ε ≤ 1/(N:ℝ)^3 ∧ 1/(N:ℝ)^3 ≤ |w.g j| := by
  have hN : 1 ≤ (N:ℝ) := by
    have hN : N ≠ 0 := by
      intro e
      have h := s.q.hl
      norm_num [e,L] at h
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hn := zero_lt_one.trans_le hN
  have he' : s.d.ε ≤ 1/(N:ℝ)^3 := by
    rw [he]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hN (by decide))
  refine ⟨he',?_⟩
  have h := hs.trans (row_bound hd hphase he hj)
  have h₂ := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ (w.g j)^2+s.d.ε^2 by positivity)
  have h₃ : 2*(1/(N:ℝ)^3)^2 ≤ (w.g j)^2+s.d.ε^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hn 6)
    rw [show (N:ℝ)^6*(2*(1/(N:ℝ)^3)^2) = 2 by field_simp]
    linarith only [h₂,h]
  rw [← sq_le_sq₀ (by positivity) (by positivity),sq_abs]
  linarith only [h₃,pow_le_pow_left₀ s.d.eps_pos.le he' 2]


theorem ratio_of_target {c : ℝ} (hc : 0 < c) (hf : |w.g j| < |s.d.ell j|/2)
    (htarget : 0 < s.target j ∧ c*s.target j ≤ |s.d.ell j|)
    (he : s.d.ε ≤ |w.g j|) :
    1/2 ≤ w.Z j ∧ |s.target j / w.g j| ≤ 4/c*w.Z j := by
  obtain ⟨ht,hh⟩ := htarget
  have hscore : w.g j = s.d.ell j + s.d.v j ⬝ᵥ w.Dstar := w.g_eq j
  have hfall : |w.g j| < |s.d.ell j|/2 := hf
  have hu := abs_add_le (w.g j) (-(s.d.v j ⬝ᵥ w.Dstar))
  rw [hscore,add_neg_cancel_right,abs_neg,← hscore] at hu
  have hep := s.d.eps_pos
  have hg := hep.trans_le he
  have hroot : Real.sqrt ((w.g j)^2+s.d.ε^2) ≤ 2*|w.g j| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_abs]
    have hh' := pow_le_pow_left₀ hep.le he 2
    rw [sq_abs] at hh'
    linarith only [hh',sq_nonneg (w.g j)]
  have hZ : |s.d.v j ⬝ᵥ w.Dstar| ≤ w.Z j * (2*|w.g j|) := by
    change _ ≤ |s.d.v j ⬝ᵥ w.Dstar| / Real.sqrt ((w.g j)^2+s.d.ε^2) * _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hroot (by positivity))
    rw [div_mul_cancel₀ _ (by positivity)]
  constructor
  · exact le_of_mul_le_mul_right (by linarith only [hu,hfall,hZ]) hg
  rw [abs_div,abs_of_pos ht,div_le_iff₀ hg,div_mul_eq_mul_div,
    div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [hh,hfall,hu,hZ]

theorem ratio (r : Proposal s.q s.rows) (hj : w.fall s.q.ordinary j)
    (he : s.d.ε ≤ |w.g j|) :
    1/2 ≤ w.Z j ∧ |s.target j / w.g j| ≤ 4/r.c₁*w.Z j := by
  exact ratio_of_target r.rows.constants.1 hj.2 (r.rows.ordinary_target hj.1) he

def coefficient (C c₁ : ℝ) := max (5*C) (max (13*(4/c₁)*C) (2*(4/c₁)^2*C))

theorem moments_of_target {c : ℝ} {S : Finset (Fin k)} {C M : ℝ} (hV : 0 ≤ w.V)
    (hC : 0 ≤ C) (hp : 0 < c) (hM : coefficient C c ≤ M)
    (h32 : Tail w.Z (L N^3) (C*w.V))
    (hf : ∀ j ∈ S, |w.g j| < |s.d.ell j|/2)
    (htarget : ∀ j ∈ S, 0 < s.target j ∧ c*s.target j ≤ |s.d.ell j|)
    (he : ∀ j ∈ S, s.d.ε ≤ |w.g j|)
    (hz : ∀ j ∈ S, w.Z j ≤ s.q.mStar) :
    (S.card:ℝ) ≤ M*w.V ∧
      (∑ j ∈ S, |s.target j/w.g j|) ≤ M*(T N*w.V) ∧
      (∑ j ∈ S, (s.target j / w.g j)^2) ≤ M*(s.q.mStar*w.V) := by
  have h : Tail w.Z s.q.mStar (C*w.V) :=
    fun u hu hu' => h32 u hu (hu'.trans (s.q.star_le.trans (pow_le_pow_right₀ s.q.hl (by decide))))
  have hZ := fun j hj => ratio_of_target hp (hf j hj) (htarget j hj) (he j hj)
  have h₀ := fun j hj => (hZ j hj).1
  have ht := s.q.tp
  have hm := zero_lt_one.trans_le s.q.star_ge
  rw [coefficient,max_le_iff,max_le_iff] at hM
  refine ⟨?_,?_,?_⟩
  · exact (h.count s.q.star_ge h₀).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hM.1 hV)
  · refine (sum_le_sum fun j hj => (hZ j hj).2).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (h.first (mul_nonneg hC hV) h₀ hz)
      (by positivity : 0 ≤ 4/c)).trans ?_
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right hM.2.1 (by positivity : 0 ≤ T N*w.V))
  · have hsq (j) (hj : j ∈ S) : (s.target j/w.g j)^2 ≤ (4/c)^2*(w.Z j)^2 := by
      rw [← mul_pow,← sq_abs]
      exact pow_le_pow_left₀ (by positivity) (hZ j hj).2 2
    refine (sum_le_sum hsq).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (h.second s.q.star_ge h₀ hz)
      (sq_nonneg (4/c))).trans ?_
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right hM.2.2 (by positivity : 0 ≤ s.q.mStar*w.V))


theorem moments {S : Finset (Fin k)} {C M : ℝ} (hV : 0 ≤ w.V)
    (hC : 0 ≤ C) (hM : coefficient C r.c₁ ≤ M)
    (h32 : Tail w.Z (L N^3) (C*w.V))
    (hf : ∀ j ∈ S, w.fall s.q.ordinary j)
    (he : ∀ j ∈ S, s.d.ε ≤ |w.g j|)
    (hz : ∀ j ∈ S, w.Z j ≤ s.q.mStar) :
    (S.card:ℝ) ≤ M*w.V ∧
      (∑ j ∈ S, |s.target j/w.g j|) ≤ M*(T N*w.V) ∧
      (∑ j ∈ S, (s.target j / w.g j)^2) ≤ M*(s.q.mStar*w.V) := by
  exact moments_of_target hV hC r.rows.constants.1 hM h32
    (fun j hj => (hf j hj).2) (fun j hj => r.rows.ordinary_target (hf j hj).1) he hz

theorem eq35 {X₀ H S : Finset (Fin k)} {C M : ℝ}
    (ha : 0 < s.d.a) (hd : r.Dstar = w.Dstar) (hphase : r.phaseOne = false)
    (he : s.d.ε = 1/(N:ℝ)^10) (hp : 8*(r.C*s.q.p*s.q.mStar) ≤ (N:ℝ)^6)
    (hC : 0 ≤ C) (hM : coefficient C r.c₁ ≤ M)
    (h32 : Tail w.Z (L N^3) (C*w.V))
    (hS : S = (s.q.ordinary \ X₀).filter fun j => w.fall s.q.ordinary j)
    (hI : r.I s.q.mStar ⊆ X₀)
    (hn : ∀ j ∈ s.q.ordinary \ X₀, 1/4 ≤ ∑ i ∈ r.F₁, (s.d.v j i)^2)
    (hs : ((s.q.ordinary ∪ H).filter fun j =>
      w.fall (s.q.ordinary ∪ H) j ∧ s.q.mStar ≤ w.Z j) ⊆ X₀) :
    (S.card:ℝ) ≤ M*w.V ∧
      (∑ j ∈ S, |s.target j/w.g j|) ≤ M*(T N*w.V) ∧
      (∑ j ∈ S, (s.target j / w.g j)^2) ≤ M*(s.q.mStar*w.V) := by
  have hv : 0 ≤ w.V := (add_nonneg s.q.bn
    (mul_nonneg s.q.pp.le (sum_nonneg fun _ _ => sq_nonneg _))).trans
    (MaxInput.V_lower w r hd ha)
  subst S
  refine moments hv hC hM h32 (fun j hj => (mem_filter.mp hj).2) ?_ ?_
  · intro j hj
    have hu := (mem_filter.mp hj).1
    have hf := floor hd hphase he (fun hm => (mem_sdiff.mp hu).2 (hI hm)) (hn j hu) hp
    exact hf.1.trans hf.2
  · intro j hj
    obtain ⟨h₀,hfall⟩ := mem_filter.mp hj
    obtain ⟨ho,hx⟩ := mem_sdiff.mp h₀
    exact le_of_not_gt (fun hz => hx (hs (mem_filter.mpr
      ⟨mem_union_left _ ho,⟨mem_union_left _ ho,hfall.2⟩,hz.le⟩)))

end Slicing.Paper.FallMoments
end
end

@[expose] public section

/-! # §9.1. The simultaneous signing with the chain columns -/
noncomputable section
namespace Slicing.Paper.LateSign.Slots
open Matrix Finset Lift Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant)
open scoped Pointwise
variable {N n k m J d r : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {g : ℕ → o.Component}
  {I : Finset (Fin n)} {C μ : ℝ} {f : Correction.Frozen k m n J}
  {p : ℕ → Submodule ℝ (X (n+k))} (z : Slots g J d)
  (q : Setup f g p w I C μ) (H : Rows d n)
  (ht : ∀ i ∈ I, f.test i + normSq (H.col i) ≤ 1)

def system : Reserved.System w o I C μ (Width n k J) :=
  { LateSign.system q with
    u := z.augmented f H
    hu := fun i hi => by
      rw [z.energy]
      have h := (le_add_of_nonneg_left (normSq_nn _)).trans (f.column_test i)
      exact (add_le_add_left h _).trans (ht i hi) }

structure Compatible : Prop where
  body : ∃ (M : Fin 2 → Rows k d) (r : ℕ) (A : Fin r → Fin n → ℝ) (B : ℝ),
    q.A = z.both M ∩ signedBody f g A p B

theorem transfer (hc : z.Compatible q) {S : Finset (Fin n)} {x : Fin n → ℝ} {ε : Vertex n}
    (hs : (z.system q H ht).Signed S x ε) : (LateSign.system q).Signed S x ε := by
  refine ⟨hs.orient,?_,?_,?_⟩
  · obtain ⟨M,r,A,B,he⟩ := hc.body
    have hx : errorVec (z.augmented f H) (Reserved.fill S x ε) ε ∈
        signingConstant • (q.A ∩ frobBody o f g p) := hs.body
    change errorVec (signedColumns o f g) (Reserved.fill S x ε) ε ∈
        signingConstant • (q.A ∩ frobBody o f g p)
    rw [he] at hx ⊢
    exact z.body_erase f p A B M H _ _ hx
  · change (∑ j, ‖fixed (groupedSpace o g p J) (signedColumns o f g)
        (Reserved.fill S x ε) ε j‖^2) ≤ _
    rw [← z.fixed_eq f p H]
    exact hs.length
  · intro d t
    obtain ⟨y,hy,hm⟩ := hs.lifts d t
    refine ⟨y,hy,hm.kernel,?_,hm.length,hm.total⟩
    intro a j hj h
    change s.rows.c j ⬝ᵥ (grouped o f g a *ᵥ
      (fixed (groupedSpace o g p J) (signedColumns o f g) (Reserved.fill S x ε) ε a + y a).ofLp) =
      s.rows.c j ⬝ᵥ raw (grouped o f g) (signedColumns o f g) (Reserved.fill S x ε) ε a
    rw [← z.fixed_eq f p H,← z.raw_eq f H]
    exact hm.large a j hj h

end Slicing.Paper.LateSign.Slots
end
end

@[expose] public section

/-! # §9.1. Instantiation with the two insertion chains -/
noncomputable section
namespace Slicing.Paper.LateSign.Slots
open Matrix Finset Lift Slicing.Manuscript Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N n k m J d a l : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {g : ℕ → o.Component}
  {I : Finset (Fin n)} {C μ : ℝ} {f : Correction.Frozen k m n J}
  {p : ℕ → Submodule ℝ (X (n+k))} (z : Slots g J (size n k l))
  (x : InsertionTest N n k a l)
  (q : Setup f g p w I C μ)
  (ht : ∀ i ∈ I, f.test i + normSq (x.vertical.col i) ≤ 1)

def pairBody (S : Finset (Fin k)) :=
  z.both (fun b => Fall.rows (operator x.c x.Df b) S)

theorem pair_body (S : Finset (Fin k)) : Lift.Body (z.pairBody x S) := z.both_body _

theorem pair_loss (S : Finset (Fin k)) :
    (law (o.scales.card+1) (Width n k J)).real (z.pairBody x S)ᶜ ≤ 1/20 := z.both_loss _

theorem pair_mem {S : Finset (Fin k)} {v : o.Component → X (Width n k J)}
    (hv : v ∈ z.pairBody x S) (b : Fin 2) :
    v ∈ chainBody (x.padded z.e S b) := by
  fin_cases b
  · exact hv.1
  · exact hv.2

variable {r : Proposal s.q s.rows} {R : ℕ} {A : Fin R → Fin n → ℝ} {B : ℝ}

theorem compatible {S : Finset (Fin k)}
    (hq : q.A = z.pairBody x S ∩ signedBody f g A p B) : z.Compatible q :=
  ⟨_,_,A,B,hq⟩

def packing (u : Reserved.Data (z.system q x.vertical ht) r)
    (hq : q.A = z.pairBody x u.falls ∩ signedBody f g A p B)
    (hS : u.falls ⊆ x.pair.survive)
    (row : Fin 2 → Fin k → Fin u.rows)
    (hr : ∀ b, ∀ j ∈ u.falls, s.rows.c j ᵥ* x.endAt b =
       (eta N u.D/L N^2) • u.B (row b j)) : u.Packing x where
  e := z.e
  row := row
  survive := hS
  columns i _ := z.read f x.vertical i
  included b := by
    intro v hv
    have hm : v ∈ q.A := hv.1
    rw [hq] at hm
    exact z.pair_mem x hm.1 b
  terminal := hr

end Slicing.Paper.LateSign.Slots
end
end

@[expose] public section

/-! # §9.1. Reusing the fixed and variable corrections on the same two signings -/
noncomputable section
namespace Slicing.Paper.Reserved.Data
open Matrix Finset Lift LateSign Slicing.Manuscript.MatrixDrop
variable {N n k m J d r : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {g : ℕ → o.Component}
  {I : Finset (Fin n)} {C μ : ℝ} {f : Correction.Frozen k m n J}
  {p : ℕ → Submodule ℝ (X (n+k))} {z : Slots g J d}
  {q : Setup f g p w I C μ} {H : Rows d n}
  {ht : ∀ i ∈ I, f.test i + normSq (H.col i) ≤ 1}
  {r : Proposal s.q s.rows} (u : Data (z.system q H ht) r)

def base : Data (LateSign.system q) r where
  hd := u.hd
  incoming := u.incoming
  matchesIn := u.matchesIn
  marked := u.marked
  H := u.H
  sub := u.sub
  d := u.d
  l₀ := u.l₀
  δ := u.δ
  σ := u.σ
  κ := u.κ
  cw := u.cw
  K := u.K
  a := u.a
  D := u.D
  G₀ := u.G₀
  G₁ := u.G₁
  U := u.U
  E := u.E
  Z := u.Z
  rows := u.rows
  B := u.B
  columns := u.columns
  hL := u.hL
  hn := u.hn
  hx := u.hx
  hl := u.hl
  hδ := u.hδ
  hδ' := u.hδ'
  hκ := u.hκ
  hs := u.hs
  hσ := u.hσ
  hK := u.hK
  hcw := u.hcw
  hcw' := u.hcw'
  positive := u.positive
  blocks := u.blocks
  hm := u.hm
  hU := u.hU
  hZ := u.hZ
  hE := u.hE
  hEU := u.hEU
  hB := u.hB

namespace Choice
variable {u} (c : u.Choice) (hc : z.Compatible q)

def base : u.base.Choice where
  t := c.t
  R := c.R
  sub := c.sub
  sup := c.sup
  card := c.card
  α := c.α
  g := c.g
  β := c.β
  u := c.u
  hα := z.transfer q H ht hc c.hα
  hαB := c.hαB
  hαE := c.hαE
  hg := c.hg
  hβ := z.transfer q H ht hc c.hβ
  hβB := c.hβB
  hβE := c.hβE
  bounds := c.bounds
  failures := c.failures

theorem base_fixed : (c.base hc).Yb = c.Yb := by
  unfold Yb
  apply sum_congr rfl
  intro a _
  change grouped o f g a *ᵥ
    (fixed (groupedSpace o g p J) (signedColumns o f g) (fill (u.first c.t c.R) w.z c.α) c.α a +
    fixed (groupedSpace o g p J) (signedColumns o f g) (fill (c.t.J₂ u.κ) (w.z+c.G) c.β) c.β a).ofLp = _
  rw [← z.fixed_eq f p H,← z.fixed_eq f p H]
  rfl

theorem base_last : (c.base hc).last = c.last := by
  unfold last
  rw [c.base_fixed hc]
  rfl

private theorem signing_eq (a b : Signing s w r)
    (h₀ : a.incoming = b.incoming) (h₁ : a.J = b.J) (h₂ : a.ε = b.ε)
    (h₃ : a.stopped = b.stopped) (h₄ : a.reserve = b.reserve)
    (h₅ : a.earlier = b.earlier) (h₆ : a.last = b.last) : a = b := by
  cases a
  cases b
  rw [Signing.mk.injEq]
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩

theorem base_signing : (c.base hc).signing = c.signing :=
  signing_eq _ _ rfl rfl rfl rfl rfl rfl (c.base_last hc)

end Choice
end Slicing.Paper.Reserved.Data
end
end

@[expose] public section

/-! # §§7–9. The two fall chains fit in the dyadic correction space -/
noncomputable section
namespace Slicing.Paper.LateSign.Slots
open Matrix Finset Lift Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N n k m J r a l : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {g : ℕ → o.Component}
  {I : Finset (Fin n)} {C μ : ℝ}

theorem scales_two (o : OrderData N n k) : 2 ≤ o.scales.card := by
  have ht : T N ≤ L N := (Real.log_le_sub_one_of_pos o.lp).trans (sub_le_self _ zero_le_one)
  have hl : 2 ≤ L N := by linarith only [o.ht,ht]
  have h : 1 ∈ o.scales := o.mem_scales.mpr (o.fend_le.trans
    ((one_div_le_one_div_of_le (by norm_num) hl).trans_eq (by norm_num [OrderData.F])))
  rw [OrderData.scales,mem_range] at h
  rw [OrderData.scales,card_range]
  exact h

theorem room (u : Correction.Dyadic o) (hl : l ≤ o.scales.card + 1) :
    size n k l ≤ o.scales.card * Width n k u.last := by
  have h : l*n+k ≤ Width n k u.last := by
    have hu : l ≤ u.last+1 := by unfold Correction.Dyadic.last; omega
    rw [Width,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right n hu) (Nat.le_mul_of_pos_left _ (by omega))
  have hs : size n k l = 2*(l*n+k) := by
    simp [size,Pair,Slot,Fintype.card_sum,Fintype.card_prod]
  rw [hs]
  exact Nat.mul_le_mul (scales_two _) h

def dyadic (u : Correction.Dyadic o) (hl : l ≤ o.scales.card+1) :
    Slots u.group u.last (size n k l) := place u.group (room u hl)

variable (z : Slots g J (size n k l)) (x : InsertionTest N n k a l)
  (S : Finset (Fin k)) (f : Correction.Frozen k m n J)
  (p : ℕ → Submodule ℝ (X (n+k))) (w : Move s.data)
  (c : Fin n → ℝ) (A : Fin r → Fin n → ℝ) (B : ℝ)
  (hb : 0 ≤ B) (hc : (((J+1)*r:ℕ):ℝ) ≤ Real.exp (B*L N))
  (hp : o.Prepared C) (ha : o.a ≤ 1/T N) (hC : C*T N ≤ L N)
  {face : Finset (Fin n)} (hJ : o.Agrees face s) (hr : s.q.Rows s.rows s.c₁ C μ)
  (hm : o.M ≤ T N) (ha' : 1/L N ≤ o.a)
  (hf : ∀ j ∈ o.recent, 1/L N^80 ≤ o.f j)
  (ht : ∀ i ∈ I, f.test i + normSq (x.vertical.col i) ≤ 1)

/-- Both chain bodies use total Gaussian loss 4/100, which fits in
the available 1/20. All input columns use the single combined cap. -/
def setup : Setup f g p w I C μ :=
  scalarSetup f g p w c A B hb hc hp ha hC hJ hr hm ha' hf
    (fun i hi => (le_add_of_nonneg_right (normSq_nn _)).trans (ht i hi))
    (z.pair_body x S) (z.pair_loss x S)

theorem setup_compatible : z.Compatible
    (z.setup x S f p w c A B hb hc hp ha hC hJ hr hm ha' hf ht) :=
  z.compatible x _ (S:=S) (A:=A) (B:=B) rfl

end Slicing.Paper.LateSign.Slots
end
end

@[expose] public section

/-! # §7. Transferring the combined test to the original coordinates

The column sum uses the same deletion certificate for both the
correction and the two falling-score chains. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix Slicing.Manuscript.MatrixDrop OrderData ColumnTest
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N n k l : ℕ} {o : OrderData N n k} {D : ℝ}
  (d : Dyadic o) (hD : 1 < D) (K : Finset (Fin n)) (final : Bool)
  (F₁ : Finset (Fin n)) (e : Fin l ↪ Fin F₁.card)

theorem combined_at (old : Finset (Fin k))
    (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace hD F₁).face e).tests (eta N D/L N^2) i +
      (d.more hD F₁ final old).score e i ≤ 1) (i : Fin n) :
    ((d.paddedChain hD K).freeze D).test i +
      (pair (d.ambient hD K final) (terminal o K) (eta N D/L N^2)).score
        (Function.Embedding.refl _) i ≤ 1 := by
  let v := e.trans (F₁.orderEmbOfFin rfl).toEmbedding
  let f := (d.paddedChain hD K).freeze D
  let u := eta N D/L N^2
  have hK (i) : i ∈ K ↔ i ∈ Set.range v := by
    simp only [hk,mem_map,mem_univ,true_and,Set.mem_range,v]
  have hz (i) (hi : i ∉ Set.range v) : f.absent i :=
    d.padded_absent hD K i (mt (hK i).mp hi)
  have ha := d.ambient_support hD K final u v hk
  by_cases hi : i ∈ Set.range v
  · obtain ⟨j,rfl⟩ := hi
    rw [f.face_test v hz j,d.padded_face hD v K (fun i => (hK _).mpr ⟨i,rfl⟩),
      ha.on j,pair_stack,show (fun b => subchain (d.ambient hD K final b) v) =
      (fun b => subchain (d.chains hD F₁ final b) e) from
        funext (d.ambient_subchain hD K final F₁ e hk),terminal_submatrix K F₁ e o hk,← pair_stack]
    have hh := hall j
    rw [beforeFace,Frozen.face_face] at hh
    refine (add_le_add (Frozen.test_le _ _ _) ?_).trans hh
    exact le_add_of_nonneg_right ((other o D F₁ old).nn e j)
  rw [f.absent_test i (hz i hi),ha.off i hi,add_zero]
  exact zero_le_one

theorem combined_test (old : Finset (Fin k))
    (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace hD F₁).face e).tests (eta N D/L N^2) i +
      (d.more hD F₁ final old).score e i ≤ 1) (Df : Rows k n) (i : Fin n) :
    ((d.paddedChain hD K).freeze D).test i +
      normSq ((stack (d.ambient hD K final) Df 0).col i) ≤ 1 := by
  have hv : normSq ((stack (d.ambient hD K final) Df 0).col i) =
      ∑ a, charge (d.ambient hD K final) Df 0 a i := by
    rw [← stack_column]
    simp only [normSq,dotProduct,Matrix.col,transpose_apply,sq]
  rw [hv]
  exact (add_le_add le_rfl (vertical_le (d.ambient hD K final)
      (Function.Embedding.refl _) (terminal o K) (eta N D/L N^2) i Df)).trans
    (d.combined_at hD K final F₁ e old hk hall i)

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The logarithmic test for the halted matrices of §7

Tag 0 and 1 are the two differences with u = 1. Tag 2 is the remaining
geometric family. The row comparison and omitted-row estimates refer
directly to these matrices. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset LateSign Slicing.Manuscript Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
variable {N n k t : ℕ} {ι : Type*} {o : OrderData N n k} {D : ℝ}
  (d : Dyadic o) (hD : 1 < D) (K : Finset (Fin n)) (final : Bool)
  {s : MaxInput N n k ι} (w : Move s.data) (S : Finset (Fin k))

def blockTag : ℕ → Fin 3
  | 0 => 0
  | 1 => 1
  | _+2 => 2

def fallRows : Rows k n := Fall.rows (fun j => (w.g j)⁻¹ • s.d.v j) S

def fallSize (o : OrderData N n k) (D : ℝ) :=
  s.W w o/(T N^3*(T N^(varsigma N D))^2)

structure Tests where
  C : ℝ
  hc : 0 ≤ C
  large : 4*comparisonConstant C ≤ L N
  late : s.late = true
  cp : 0 ≤ s.cp
  price : o.a = s.d.a
  min : 1/L N ≤ o.a
  count : (S.card:ℝ) ≤ T N*w.V
  target : ∀ j ∈ S, s.target j ≠ 0
  uniform : ∀ b : Fin 2, ∀ i : Fin 3, ∀ δ : ℝ, 1/(L N)^3 ≤ δ → δ ≤ (L N)^6 →
    ∃ k' r : ℕ, ∃ E : Rows k' n,
      ∃ g : Static (d.ambient hD K final) (fallRows w S) b E blockTag i (o.a*o.p)
        C (fallSize w o D) δ r, Comparison g (L N)

namespace Tests
variable {d hD K final w S} (h : d.Tests hD K final w S)

include h
theorem count_scale : (S.card:ℝ)/L N^2 ≤ fallSize w o D :=
  InsertionTest.card_scale S hD h.late h.cp h.price h.min le_rfl h.count

theorem size_nn : 0 ≤ fallSize w o D :=
  le_trans (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) h.count_scale

omit h in
theorem slack_bounds (o : OrderData N n k) (hD : 1 < D) : 1 ≤ T N^varsigma N D ∧ T N^varsigma N D ≤ L N^2 := by
  have ht : 1 < T N := by linarith only [o.ht]
  rw [rpow_varsigma ht hD]
  have h₁ : T N ≤ L N := (Real.log_le_sub_one_of_pos o.lp).trans (sub_le_self _ zero_le_one)
  exact ⟨(slack_gt_one ht hD).le,(min_le_right _ _).trans
    ((Real.rpow_le_self_of_one_le o.tg (by norm_num)).trans
      (h₁.trans (le_self_pow₀ o.hl (by decide))))⟩

def test : InsertionTest N n k (k+(k+k)) (o.terminalStage+1) where
  c := d.ambient hD K final
  D := S
  Df := fallRows w S
  q := o.a*o.p
  a := Real.sqrt (fallSize w o D)
  s := T N^varsigma N D
  C := h.C
  tag := blockTag
  hq := mul_pos o.ap o.pp
  hc := h.hc
  hl := h.large
  ht := o.tg
  hD := h.count_scale.trans_eq (Real.sq_sqrt h.size_nn).symm
  hs := (slack_bounds o hD).1
  hs' := (slack_bounds o hD).2
  mono := fun b j _ => d.ambient_mono hD K final b j
  double := fun b j hj _ => d.ambient_double hD K final b j hj
  tests := by
    rw [Real.sq_sqrt h.size_nn]
    exact h.uniform

theorem test_size : h.test.a^2 = s.W w o/(T N^3*h.test.s^2) :=
  Real.sq_sqrt h.size_nn

theorem end_eq :
    h.test.beginAt 1 = R (((d.paddedChain hD K).freeze D).base d.last) := by
  change R ((d.ambient hD K final 1).base 0) = _
  rw [Insertions.base,d.ambient_second]

variable (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card) (old : Finset (Fin k))
  (hk : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
  (hall : ∀ i, ((d.beforeFace hD F₁).face e).tests (eta N D/L N^2) i +
      (d.more hD F₁ final old).score e i ≤ 1)
include hk hall

theorem joint_test (i : Fin n) :
    ((d.paddedChain hD K).freeze D).test i + normSq (h.test.vertical.col i) ≤ 1 :=
  d.combined_test hD K final F₁ e old hk hall (fallRows w S) i

theorem realizes : h.test.Realizes w := by
  refine ⟨d.ambient_first hD K final,?_,h.target,?_⟩
  · intro j hj
    change j ∈ S at hj
    change (fallRows w S).row j = _
    funext i
    simp [fallRows,Fall.rows,Matrix.row,hj]
  · intro i
    have hh := d.combined_at hD K final F₁ e old hk hall i
    have hn : 0 ≤ ((d.paddedChain hD K).freeze D).test i := by
      have hm := ((d.paddedChain hD K).freeze D).column_test i
      exact le_trans (add_nonneg (normSq_nn _) (sum_nonneg (fun _ _ => normSq_nn _))) hm
    exact (ColumnTest.vertical_le (d.ambient hD K final) (Function.Embedding.refl _)
      (terminal o K) (eta N D/L N^2) i (fallRows w S)).trans
        ((le_add_of_nonneg_left hn).trans hh)

end Tests

def slots (d : Dyadic o) := Slots.dyadic d (l:=o.terminalStage+1)
  (by simp [OrderData.terminalStage,OrderData.scales])

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §9.1. The alphabet bound from the age cutoff

Within the last hundred T steps the price doubles at each step, with
no restart. The one-sided price hypothesis in Groups allows arbitrary
restarts, so the within-run condition is recorded explicitly here.
-/
noncomputable section
namespace Slicing.Paper
open Finset
open scoped Classical
variable {n m k : ℕ} {ι : Type*}

namespace Groups
variable (q : Groups n k ι)

def RecentDoubling : Prop :=
  ∀ i < q.now, q.now ≤ i + oldAge n → q.pAt (i+1) = 2*q.pAt i

theorem recent_price (hd : q.RecentDoubling) (i r : ℕ)
    (hi : q.now ≤ i+oldAge n) (hr : i+r ≤ q.now) :
    q.pAt (i+r) = q.pAt i * 2^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc,hd (i+r) (by omega) (by omega),ih (by omega),pow_succ]
    ring

theorem recent_ratio (hd : q.RecentDoubling) (i : ι) (hi : i ∈ q.I) (hy : ¬(q.G i).old n) :
    1/L n^80 ≤ q.w i / q.p := by
  have hage : (q.G i).age < oldAge n := lt_of_not_ge hy
  have ha : ((q.G i).age:ℝ) < 100*T n := Nat.lt_ceil.mp hage
  have ht := q.tp
  have hl : 0 < L n := zero_lt_one.trans_le q.hl
  have hcap : (2:ℝ)^(q.G i).age ≤ L n^80 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    change ((q.G i).age:ℝ)*Real.log 2 ≤ (↑(80:ℕ):ℝ)*T n
    norm_num
    linarith only [ht,ha,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α := ℝ) (q.G i).age)]
  have hb := q.born i hi
  have he : q.p = 2*(q.G i).birth.p*2^(q.G i).age := by
    have h := q.recent_price hd (q.G i).birth.step ((q.G i).age+1) (by omega) (by omega)
    rw [show (q.G i).birth.step + ((q.G i).age+1) = q.now by omega,pow_succ] at h
    rw [p,h,q.prices i hi]
    ring
  have hp : 0 < (q.G i).birth.p := by
    rw [q.prices i hi]
    exact q.price_pos _ (by omega)
  have hh : 1 ≤ (q.G i).birth.h := (q.level_bounds i hi).1
  have hf : 1 ≤ (q.G i).birth.factor n := by
    unfold Birth.factor
    split
    · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow q.tg (by norm_num))
        (Real.one_le_rpow hh (by norm_num))
    · exact hh
  rw [div_le_div_iff₀ (by positivity) q.pp,one_mul,he,w,
    Group.recent_weight _ _ _ hy,Birth.weight]
  exact mul_le_mul (le_mul_of_one_le_right (by positivity) hf) hcap (by positivity)
    (by have := zero_lt_one.trans_le hf; positivity)

end Groups

namespace Proposal
variable {q : Groups n k ι} {x : RowData m k} (r : Proposal q x)

theorem recent_doubling (hph : r.phaseOne = false) (hd : q.RecentDoubling) :
    (r.proposed hph).RecentDoubling := by
  intro i hi hage
  change i < q.now+1 at hi
  change q.now+1 ≤ i+oldAge n at hage
  change Function.update q.pAt (q.now+1) (2*q.p) (i+1) =
    2*Function.update q.pAt (q.now+1) (2*q.p) i
  rw [Function.update_of_ne hi.ne]
  by_cases hei : i = q.now
  · rw [hei,Function.update_self]; rfl
  rw [Function.update_of_ne (by omega : i+1 ≠ q.now+1)]
  exact hd _ (by omega) (by omega)

theorem order_recent_ratio (hph : r.phaseOne = false) (a : ℝ) (ha : 0 < a) (plateau : Bool)
    (hd : q.RecentDoubling) (j : Fin k) (hj : j ∈ (r.order hph a ha plateau).recent) :
    1/L n^80 ≤ (r.order hph a ha plateau).f j := by
  have h := (r.proposed hph).recent_ratio (r.recent_doubling hph hd)
    (r.labelOf j) (r.label_recent hj).1 (mem_filter.mp hj).2
  rw [r.proposed_price hph] at h
  exact h

end Proposal
end Slicing.Paper
end
end

@[expose] public section

/-! # §9.1. Constructing the block signing system before choosing the signs -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset LateSign OrderData Correction
variable {N n k m : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ D : ℝ} {I : Finset (Fin n)}
  {r : Proposal s.q s.rows} {q₀ : Groups N k κ} {x₀ : RowData n k}

theorem stacked_count (l : Dyadic o) (ha : o.a ≤ 1/T N) (hm : o.M ≤ T N)
    (hs : 4*((n:ℝ)+k) ≤ Real.exp (2*L N)) :
    (((l.last+1)*(k+(n+k)):ℕ):ℝ) ≤ Real.exp (4*L N) := by
  rw [show 4*L N = 2*L N + 2*L N by ring,Real.exp_add,Nat.cast_mul]
  refine mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · refine (l.count (ha.trans (div_le_self zero_le_one o.tg)) hm).trans ?_
    have hh := o.ht.trans (T_le_L o)
    have hp := o.lp
    refine (mul_le_mul_of_nonneg_left (T_le_L o) (by norm_num : (0:ℝ) ≤ 11)).trans ?_
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (2*L N) (by positivity) 2)
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hh hp.le,hp]
  · push_cast
    linarith only [hs,Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) k]

theorem size_bound (o : OrderData N n k) (hn : n ≤ N) (hk : k ≤ N) :
    4*((n:ℝ)+k) ≤ Real.exp (2*L N) := by
  have hl := o.ht.trans (T_le_L o)
  have hlog : L N ≤ N := (Real.log_le_sub_one_of_pos
    (show 0 < (N:ℝ) from by
      by_contra! h
      have he : (N:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
      norm_num [L,he] at hl)).trans (by linarith)
  have hN : 100 ≤ (N:ℝ) := hl.trans hlog
  rw [two_mul,Real.exp_add,L,Real.exp_log (by linarith only [hN])]
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ N := by exact_mod_cast hk
  linarith only [hn',hk',mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α:=ℝ) N),hN]

set_option maxHeartbeats 900000 in
theorem setup_exists (w : Move s.data) (r : Proposal s.q s.rows) (l : Dyadic o)
    (hD : 1 < D) (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)
    (hn : n ≤ N) (hk : k ≤ N)
    (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (ha : 0 < s.d.a) (pl : Bool)
    (ho : o = prev.order hph s.d.a ha pl) (hd : q₀.RecentDoubling)
    (haL : 1/L N ≤ o.a) (haT : o.a ≤ 1/T N) (hC : prev.C*T N ≤ L N)
    {face : Finset (Fin n)} (hJ : o.Agrees face s) (hr : s.q.Rows s.rows s.c₁ prev.C μ)
    (ht : ∀ i ∈ I, ((l.chain hD incl A₀).freeze D).test i ≤ 1)
    (c : Fin n → ℝ) {G : Set (o.Component → Lift.X (Width n k l.last))}
    (hG : Lift.Body G)
    (hl : (Lift.law (o.scales.card+1) (Width n k l.last)).real Gᶜ ≤ 1/20) :
    ∃ q : Setup ((l.chain hD incl A₀).freeze D) l.group
      ((l.chain hD incl A₀).fixed D (falling w r)) w I prev.C μ,
      Stacked q 4 ∧ q.c = c ∧ q.A ⊆ G := by
  have hm : o.M ≤ T N := by rw [ho]; exact q₀.hm'
  have hp : o.Prepared prev.C := by rw [ho]; exact prev.order_prepared hph hl₀ _ ha pl
  have hf : ∀ j ∈ o.recent, 1/L N^80 ≤ o.f j := by
    rw [ho]
    exact prev.order_recent_ratio hph _ ha pl hd
  let b := l.chain hD incl A₀
  let q := scalarSetup (b.freeze D) l.group (b.fixed D (falling w r)) w c
    (stacked b.A s.rows.c) 4 (by norm_num) (stacked_count l haT hm (size_bound o hn hk))
    hp haT hC hJ hr hm haL hf ht hG hl
  exact ⟨q,⟨fun _ hz => hz.2,fun _ hz => hz⟩,rfl,fun _ hz => hz.1⟩

end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # §§8–9. One signing system for the halted matrices and the two chains -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Matrix Finset LateSign LiftEnergy Slicing.Manuscript.MatrixDrop
variable {N n k t : ℕ} {ι κ : Type*} {o : OrderData N n k} {D μ : ℝ}
    {d : Dyadic o} {hD : 1 < D} {K I : Finset (Fin n)} {final : Bool}
    {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
    (h : d.Tests hD K final w S) {q₀ : Groups N k κ} {x₀ : RowData n k}

set_option maxHeartbeats 900000 in
theorem setup_for_signing (r : Proposal s.q s.rows) (v : h.test.pair.Split w.V)
    (hn : n ≤ N) (hk : k ≤ N)
    (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (ha : 0 < s.d.a) (pl : Bool)
    (ho : o = prev.order hph s.d.a ha pl) (hd : q₀.RecentDoubling)
    (haT : o.a ≤ 1/T N) (hC : prev.C*T N ≤ L N)
    {face : Finset (Fin n)} (hJ : o.Agrees face s) (hr : s.q.Rows s.rows s.c₁ prev.C μ)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card) (old : Finset (Fin k))
    (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace hD F₁).face e).tests (eta N D/L N^2) i +
      (d.more hD F₁ final old).score e i ≤ 1) :
    let b := d.paddedChain hD K
    let c := -(∑ j ∈ v.S, (w.g j)⁻¹ • (s.d.v j ᵥ* h.test.beginAt 1))
    ∃ ht : ∀ i ∈ I, (b.freeze D).test i + normSq (h.test.vertical.col i) ≤ 1,
    ∃ q : Setup (b.freeze D) d.group (b.fixed D (falling w r)) w I prev.C μ,
      Stacked q 4 ∧ q.c = c ∧ d.slots.Compatible q ∧
      ∀ u : Reserved.Data (d.slots.system q h.test.vertical ht) r,
        u.falls = v.S →
        ∀ row : Fin 2 → Fin k → Fin u.rows,
        (∀ a, ∀ j ∈ u.falls, s.rows.c j ᵥ* h.test.endAt a =
          (eta N u.D/L N^2) • u.B (row a j)) → Nonempty (u.Packing h.test) := by
  intro b c
  have hm : o.M ≤ T N := by rw [ho]; exact q₀.hm'
  have hp : o.Prepared prev.C := by rw [ho]; exact prev.order_prepared hph hl₀ _ ha pl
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

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §6 (29) for a deterministic line, with both score penalties.

Subtract the harmonic quadratic Q(s²−y²) to allow radial curvature.
The subharmonic correction for Π removes its entire bottom variation.
The upper bound on the paired planes needs no bound on their linear parts. -/
noncomputable section
namespace Slicing.Paper.Radial
open Finset Slicing.RealMove Slicing.StopLog Slicing.Strip
variable {n k : ℕ} {x : LogTest n k} {D v : Fin n → ℝ} {T m Q A δ : ℝ}
    {W b : Fin k → ℝ}

theorem eq29 (ha : 0 ≤ x.ap) (hm : 1 ≤ m) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hδ : 0 ≤ δ) (hb : ∀ j, 0 ≤ b j) (hsmall : δ*waveFactor m ≤ 1/2)
    (hbottom : ∀ r s : ℝ, |s*r| ≤ m →
      piPlane x D T W b (r • v) s 0 + piPlane x D T W b ((-r) • v) s 0 ≤
      Q*(s*r)^2 + 2*δ*Hline x D v (s*r))
    (hbox : ∀ r s y : ℝ, 0 ≤ y → |s*r| ≤ m → |y*r| ≤ m →
      piPlane x D T W b (r • v) s y + piPlane x D T W b ((-r) • v) s y ≤ A) :
    Hline x D v 1 ≤ 4*(A+Q*m^2)/m := by
  obtain ⟨r,hr,hr',h1,hg⟩ := Hline_max x D v hm
  have hr₀ := zero_lt_one.trans_le hr
  have hm₀ := zero_lt_one.trans_le hm
  have hm' := (one_le_div hr₀).mpr hr'
  have hn := Hline_nonneg x D v r
  let F (s y : ℝ) := piPlane x D T W b (r • v) s y +
    piPlane x D T W b ((-r) • v) s y - (Q*r^2)*(s^2-y^2)
  have hmul (s : ℝ) (hs : |s| ≤ m/r) : |s*r| ≤ m := by
    rw [abs_mul,abs_of_pos hr₀]
    exact (le_div_iff₀ hr₀).mp hs
  have h : F 0 1 ≤ 2*δ*Hline x D v r * waveFactor (m/r) + 4*(A+Q*m^2)/(m/r) := by
    apply estimate_wave F hm' (by positivity) (by positivity)
      (((piPlane_cont _ _ _ _ _ _).add (piPlane_cont _ _ _ _ _ _)).sub (by fun_prop))
    · intro z y _ hy _
      obtain ⟨L,hL,hL'⟩ := piPlane_trace (x := x) (D := D) (W := W) (T := T)
        (v := r • v) hb z hy
      obtain ⟨N,hN,hN'⟩ := piPlane_trace (x := x) (D := D) (W := W) (T := T)
        (v := (-r) • v) hb z hy
      exact ⟨_,(hL.add hN).sub (((Trace.coord_sq 0).sub Trace.height_sq).mul (Q*r^2)),
        by simpa [line] using (add_nonneg hL' hN')⟩
    · intro s hs
      have hw := mul_le_mul_of_nonneg_left (hg s hs) (by positivity : 0 ≤ 2*δ)
      unfold F
      linarith only [hw,hbottom r s (hmul s hs)]
    · intro s y hs hy hy'
      have hy'' := hmul y (by rwa [abs_of_nonneg hy])
      have hh := pow_le_pow_left₀ (abs_nonneg _) hy'' 2
      rw [sq_abs] at hh
      unfold F
      linarith only [hbox r s y hy (hmul s hs) hy'',
        mul_le_mul_of_nonneg_left hh hQ,mul_nonneg hQ (sq_nonneg (s*r))]
  have hpair : 2*Hline x D v r ≤ F 0 1 := by
    have hp := (pair_lower x D v r ha).trans
      (add_le_add (piPlane_center (T:=T) (W:=W) hb) (piPlane_center (T:=T) (W:=W) hb))
    unfold F
    linarith only [hp,mul_nonneg hQ (sq_nonneg r)]
  have hstep := hpair.trans h
  have hfac := (mul_le_mul_of_nonneg_left
    (waveFactor_mono (zero_lt_one.trans_le hm') (div_le_self hm₀.le hr)) hδ).trans hsmall
  rw [div_div_eq_mul_div] at hstep
  apply h1.trans
  rw [div_le_iff₀ hr₀,div_mul_eq_mul_div]
  linarith only [hstep,mul_le_mul_of_nonneg_right hfac hn]


private theorem logs_pair {g z s t m ε : ℝ} (he : 0 < ε) (hs : |s| ≤ m) (ht : |t| ≤ m) :
    Real.log ((g+s*z)^2+t^2*z^2+ε^2) + Real.log ((g-s*z)^2+t^2*z^2+ε^2) ≤
      2*Real.log (g^2+ε^2) + 4*Real.log (1+(m*z)^2/(g^2+ε^2)) := by
  let G := g^2+ε^2
  let A := (g+s*z)^2+t^2*z^2+ε^2
  let B := (g-s*z)^2+t^2*z^2+ε^2
  have hp : 0 < G := by unfold G; positivity
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hh : (A+B)/2 ≤ G + 2*(m*z)^2 := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hs 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at h₁ h₂
    unfold A B G
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg z),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg z)]
  let c := 1+(m*z)^2/G
  have hc : 0 < c := by unfold c; positivity
  have heq : G*c^2 = G + 2*(m*z)^2 + (m*z)^4/G := by unfold c; field_simp; ring
  have hu : A*B ≤ (G*c^2)^2 := by
    refine (show A*B ≤ ((A+B)/2)^2 by linarith only [sq_nonneg (A-B)]).trans
      (pow_le_pow_left₀ (by positivity) (hh.trans ?_) 2)
    rw [heq]
    exact le_add_of_nonneg_right (by positivity)
  have hl := Real.log_le_log (mul_pos ha hb) hu
  rw [Real.log_mul ha.ne' hb.ne',Real.log_pow,Real.log_mul hp.ne' (by positivity),
    Real.log_pow] at hl
  push_cast at hl
  change Real.log A + Real.log B ≤ 2*Real.log G + 4*Real.log c
  linarith only [hl]


theorem pair_upper (ha : 0 ≤ x.ap) {r s y : ℝ} (hs : |s*r| ≤ m) (hy : |y*r| ≤ m) :
    plane x D (r • v) s y + plane x D ((-r) • v) s y ≤
      4*Hline x D v m + 3*x.ap*m^2*sqLen v := by
  have h (j) := logs_pair (g:=eval x D j) (z:=response x v j) x.eps_pos hs hy
  have hsum := sum_le_sum (s:=univ) (fun j _ => h j)
  simp only [sum_add_distrib,← mul_sum] at hsum
  have hor (t) : oriented x D (t • v) = t*oriented x D v := by
    simp only [oriented,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hlen (t) : sqLen (t • v) = t^2*sqLen v := by simp [sqLen,mul_pow,mul_sum]
  have hq : r^2*(y^2-s^2) ≤ m^2 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at hu
    linarith only [hu,sq_nonneg (r*s)]
  simp only [plane,hor,hlen,resp_smul,neg_mul,mul_neg,neg_sq,← sub_eq_add_neg,
    show ∀ z : ℝ, y^2*(r*z)^2 = (y*r)^2*z^2 by intro z; ring,
    show ∀ z : ℝ, s*(r*z) = s*r*z by intro z; ring]
  unfold RealMove.logs Hline regular
  unfold eval at hsum ⊢
  linarith only [hsum,mul_le_mul_of_nonneg_right hq (mul_nonneg ha (sqLen_nonneg v))]

theorem corrected_upper (ha : 0 ≤ x.ap) (hb : ∀ j, 0 ≤ b j)
    {η r s y : ℝ} (hc : ∀ j, b j*(4*angularConstant) ≤ η) (hη : η ≤ 1)
    (hy : 0 ≤ y) (hs : |s*r| ≤ m) (hy' : |y*r| ≤ m) :
    piPlane x D T W b (r • v) s y + piPlane x D T W b ((-r) • v) s y ≤
      6*Hline x D v m + 3*x.ap*m^2*sqLen v + 2*piLoss x T W b D := by
  have h₁ := piPlane_upper (x:=x) (D:=D) (T:=T) (W:=W) (v:=v) hb hc hy hs hy'
  have h₂ := piPlane_upper (x:=x) (D:=D) (T:=T) (W:=W) (v:=v) (r:=-r)
    (s:=s) (m:=m) hb hc hy (by simpa using hs) (by simpa using hy')
  linarith only [h₁,h₂,pair_upper (D:=D) (v:=v) ha hs hy',
    mul_le_mul_of_nonneg_right hη (Hline_nonneg x D v m)]

end Slicing.Paper.Radial
end
end

@[expose] public section

/-! # §6 (29). Applying the strip estimate to the actual objective (9). -/
noncomputable section
namespace Slicing.Paper.Radial
open Finset Slicing.RealMove Slicing.Strip
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {C d m Q : ℝ} {v : Fin n → ℝ}

def W (s : MaxInput N n k ι) (j : Fin k) :=
  piW s.d.L s.d.T s.c₁ (s.target j) (s.q.rowRatio j)

def b (s : MaxInput N n k ι) (j : Fin k) :=
  if j ∈ piRows s.d.L s.d.T s.q.ordinary s.q.rowRatio s.finalRange
    then s.cp*piB s.d.L s.d.T s.d.a (s.q.rowRatio j) else 0

def angular (s : MaxInput N n k ι) := (s.cp/s.d.T)*(4*angularConstant)
def smallCoeff (s : MaxInput N n k ι) := 8*(phiConstant*s.τ)+angular s

theorem angular_nn (hcp : 0 ≤ s.cp) : 0 ≤ angular s :=
  mul_nonneg (div_nonneg hcp s.T_pos.le) (mul_nonneg (by norm_num) angular_pos.le)

theorem angular_le (s : MaxInput N n k ι) : angular s ≤ smallCoeff s :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (mul_nonneg phiConstant_pos.le s.ht))

theorem b_bounds (ha : 0 ≤ s.d.a) (hcp : 0 ≤ s.cp) (j : Fin k) :
    0 ≤ b s j ∧ b s j*(4*angularConstant) ≤ angular s := by
  have hL := zero_lt_one.trans_le s.d.L_ge
  have hT : 1 ≤ s.d.T := by rw [s.hT]; exact s.q.tg
  unfold b
  split
  next hj =>
    rw [piRows] at hj
    split at hj
    next hf =>
      have hf' : s.d.a ≤ s.d.T/s.d.L := by rw [s.hT,s.hL]; exact (s.final_iff.mp hf).2
      have ht := s.T_pos
      have hp := (by positivity : 0 < 1/(s.d.L*s.d.T)).trans_le (mem_filter.mp hj).2.1
      obtain ⟨hl,hu⟩ := piB_bounds hL hT ha hf' hp
      refine ⟨mul_nonneg hcp hl, mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (by norm_num) angular_pos.le)⟩
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hu hcp
    exact (notMem_empty _ hj).elim
  rw [zero_mul]
  exact ⟨le_rfl,angular_nn hcp⟩

theorem loss (h : s.q.Rows s.rows s.c₁ C d) (Y : Fin n → ℝ) :
    s.Pi (s.x+Y) = piLoss s.d.test s.d.T (W s) (b s) Y := by
  rw [s.Pi_move]
  exact piPenalty_eq_piLoss (zero_lt_one.trans_le s.d.L_ge) (by rw [s.hT]; exact s.q.tg)
    h.constants.1 s.q.ordinary s.target s.q.rowRatio s.finalRange
    (fun _ hj => (h.ordinary_target hj).1) s.d.test Y

theorem phi_pair (s : MaxInput N n k ι) (D v : Fin n → ℝ) (t : ℝ) :
    s.Phi (s.x+(D+t • v)) + s.Phi (s.x+(D-t • v)) - 2*s.Phi (s.x+D) ≤
      16*(phiConstant*s.τ)*Hline s.d.test D v t := by
  have hφ := mul_nonneg phiConstant_pos.le s.ht
  have hL := zero_lt_one.trans_le s.d.L_ge
  rw [s.Phi_move,s.Phi_move,s.Phi_move]
  simp only [LogData.phiPenalty]
  split
  next =>
    let F (j) := Real.log (1+(t*response s.d.test v j)^2/regular s.d.test D j)
    have hsub : (∑ j ∈ s.d.frozenI, F j) ≤ Hline s.d.test D v t :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
        Real.log_nonneg (le_add_of_nonneg_right
          (div_nonneg (sq_nonneg _) (reg_pos _ _ _).le))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsub (by positivity))
    change (∑ j ∈ s.d.frozenI, phiSummand s.d.L s.d.p s.d.ε s.τ
        (eval s.d.test (D+t • v) j)) +
      (∑ j ∈ s.d.frozenI, phiSummand s.d.L s.d.p s.d.ε s.τ
        (eval s.d.test (D-t • v) j)) -
      2*(∑ j ∈ s.d.frozenI, phiSummand s.d.L s.d.p s.d.ε s.τ
        (eval s.d.test D j)) ≤ _
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [show D-t • v = D+(-t) • v by rw [neg_smul,sub_eq_add_neg],shift_eval,shift_eval,
      neg_mul,← sub_eq_add_neg]
    have h₁ := phi_central hL s.d.p_pos s.d.eps_pos s.ht (eval s.d.test D j)
      (t*response s.d.test v j)
    have h₂ := min_le_log_twice (div_nonneg (sq_nonneg (t*response s.d.test v j))
      (reg_pos s.d.test D j).le)
    unfold F regular at *
    exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hφ)).trans_eq (by ring))
  next =>
    simp only [mul_zero,add_zero,sub_zero]
    exact mul_nonneg (by positivity) (Hline_nonneg _ _ _ _)


theorem one_side (h : s.q.Rows s.rows s.c₁ C d) (ha : 0 ≤ s.d.a) (hcp : 0 ≤ s.cp)
    (v : Fin n → ℝ) (t : ℝ) (hf : ‖w.Dstar+t • v‖ ≤ s.d.r) :
    piPlane s.d.test w.Dstar s.d.T (W s) (b s) v t 0 ≤
      s.data.P (w.Dstar+t • v) - s.data.P w.Dstar +
      (s.Phi (s.x+(w.Dstar+t • v)) - s.Phi (s.x+w.Dstar)) +
      angular s*Hline s.d.test w.Dstar v t := by
  have h₁ := w.optimum.line_zero v (s:=t) ((s.data.box_iff _).mp hf)
  change plane s.d.test w.Dstar v t 0 ≤ s.data.P (w.Dstar+t • v) +
    s.Phi (s.x+(w.Dstar+t • v)) + s.Pi (s.x+(w.Dstar+t • v)) -
    (s.data.P w.Dstar + s.Phi (s.x+w.Dstar) + s.Pi (s.x+w.Dstar)) at h₁
  rw [loss h,loss h] at h₁
  refine (piPlane_bottom (fun j => (b_bounds ha hcp j).1) (fun j => (b_bounds ha hcp j).2)).trans ?_
  linarith only [h₁]

theorem bottom (h : s.q.Rows s.rows s.c₁ C d) (ha : 0 ≤ s.d.a) (hcp : 0 ≤ s.cp)
    (hf : ∀ t : ℝ, |t| ≤ m → ‖w.Dstar+t • v‖ ≤ s.d.r)
    (hP : ∀ t : ℝ, |t| ≤ m →
      s.data.P (w.Dstar+t • v) + s.data.P (w.Dstar-t • v) -
        2*s.data.P w.Dstar ≤ Q*t^2) (r u : ℝ) (hu : |u*r| ≤ m) :
    piPlane s.d.test w.Dstar s.d.T (W s) (b s) (r • v) u 0 +
    piPlane s.d.test w.Dstar s.d.T (W s) (b s) ((-r) • v) u 0 ≤
      Q*(u*r)^2 + 2*smallCoeff s*Hline s.d.test w.Dstar v (u*r) := by
  have h₁ := one_side h ha hcp (r • v) u (w:=w) (by rw [smul_smul]; exact hf _ hu)
  have h₂ := one_side h ha hcp ((-r) • v) u (w:=w)
    (by rw [smul_smul]; exact hf _ (by simpa using hu))
  have h₃ := phi_pair s w.Dstar v (u*r)
  have heq (r : ℝ) : Hline s.d.test w.Dstar (r • v) u =
      Hline s.d.test w.Dstar v (u*r) := by simp only [Hline,resp_smul,mul_assoc]
  rw [heq,smul_smul] at h₁
  rw [heq,smul_smul,mul_neg,neg_smul (u*r),← sub_eq_add_neg,show Hline s.d.test w.Dstar v (-(u*r)) =
    Hline s.d.test w.Dstar v (u*r) by simp [Hline]] at h₂
  unfold smallCoeff
  linarith only [h₁,h₂,h₃,hP _ hu]

theorem wave (s : MaxInput N n k ι) (hcp : 0 ≤ s.cp)
    (hsmall : smallCoeff s*T N ≤ 1/(2*(1+8*Real.pi))) (hm : 1 ≤ m) (hm' : m ≤ L N^3) :
    smallCoeff s*waveFactor m ≤ 1/2 ∧ angular s ≤ 1 := by
  have hl := Real.log_le_log (zero_lt_one.trans_le hm) hm'
  rw [Real.log_pow] at hl
  push_cast at hl
  change Real.log m ≤ 3*T N at hl
  have ht := s.q.tg
  have hδ := (angular_nn hcp).trans (angular_le s)
  have hw : waveFactor m ≤ T N * (1+8*Real.pi) := by
    unfold waveFactor
    linarith only [ht,mul_le_mul_of_nonneg_right
      (show 2*Real.log m+2 ≤ 8*T N by linarith only [ht,hl]) Real.pi_pos.le]
  have hu := (le_div_iff₀ (by positivity : 0 < 2*(1+8*Real.pi))).mp hsmall
  refine ⟨(mul_le_mul_of_nonneg_left hw hδ).trans (by linarith only [hu]),?_⟩
  exact (angular_le s).trans ((le_mul_of_one_le_right hδ ht).trans
    (hsmall.trans (by rw [div_le_iff₀ (by positivity)]; linarith only [Real.pi_pos])))


theorem actual (h : s.q.Rows s.rows s.c₁ C d) (ha : 0 ≤ s.d.a) (hcp : 0 ≤ s.cp)
    (hsmall : smallCoeff s*T N ≤ 1/(2*(1+8*Real.pi))) (hm : 1 ≤ m) (hm' : m ≤ L N^3)
    (hf : ∀ t : ℝ, |t| ≤ m → ‖w.Dstar+t • v‖ ≤ s.d.r) (hQ : 0 ≤ Q)
    (hP : ∀ t : ℝ, |t| ≤ m →
      s.data.P (w.Dstar+t • v) + s.data.P (w.Dstar-t • v) -
        2*s.data.P w.Dstar ≤ Q*t^2) :
    Hline s.d.test w.Dstar v 1 ≤
      4*(6*Hline s.d.test w.Dstar v m + 3*s.d.test.ap*m^2*sqLen v +
        2*s.Pi (s.x+w.Dstar) + Q*m^2)/m := by
  have hb (j) := (b_bounds ha hcp j).1
  have he (j) := (b_bounds ha hcp j).2
  have hδ := (angular_nn hcp).trans (angular_le s)
  have ha' : 0 ≤ s.d.test.ap := mul_nonneg ha s.d.p_pos.le
  obtain ⟨hw,hη⟩ := wave s hcp hsmall hm hm'
  rw [loss h]
  have h₁ := Hline_nonneg s.d.test w.Dstar v m
  have h₂ := piLoss_nonneg (x:=s.d.test) (D:=w.Dstar) (T:=s.d.T) (W:=W s) hb
  have h₃ := sqLen_nonneg v
  exact eq29 ha' hm (by positivity) hQ hδ hb hw (bottom h ha hcp hf hP)
    (fun _ _ _ hy hs hy' => corrected_upper ha' hb he hη hy hs hy')

end Slicing.Paper.Radial
end
end

@[expose] public section

/-! # §9.1. Simultaneous readiness from (31), (32) and the initial marking rule. -/
noncomputable section
namespace Slicing.Paper.FallMoments
open Finset
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows}

def Survival (w : Move s.data) (X₀ : Finset (Fin k)) :=
  ∀ j ∈ s.q.ordinary \ X₀, w.fall s.q.ordinary j → s.d.ε ≤ |w.g j|

theorem eq35_of_survival {X₀ H S : Finset (Fin k)} {C M : ℝ}
    (ha : 0 < s.d.a) (hd : r.Dstar = w.Dstar) (_hphase : r.phaseOne = false)
    (_he : s.d.ε = 1/(N:ℝ)^10) (_hp : 8*(r.C*s.q.p*s.q.mStar) ≤ (N:ℝ)^6)
    (hC : 0 ≤ C) (hM : coefficient C r.c₁ ≤ M)
    (h32 : Tail w.Z (L N^3) (C*w.V))
    (hS : S = (s.q.ordinary \ X₀).filter fun j => w.fall s.q.ordinary j)
    (_hI : r.I s.q.mStar ⊆ X₀)
    (hn : FallMoments.Survival w X₀)
    (hs : ((s.q.ordinary ∪ H).filter fun j =>
      w.fall (s.q.ordinary ∪ H) j ∧ s.q.mStar ≤ w.Z j) ⊆ X₀) :
    (S.card:ℝ) ≤ M*w.V ∧
      (∑ j ∈ S, |s.target j/w.g j|) ≤ M*(T N*w.V) ∧
      (∑ j ∈ S, (s.target j / w.g j)^2) ≤ M*(s.q.mStar*w.V) := by
  have hv : 0 ≤ w.V := (add_nonneg s.q.bn
    (mul_nonneg s.q.pp.le (sum_nonneg fun _ _ => sq_nonneg _))).trans
    (MaxInput.V_lower w r hd ha)
  subst S
  refine moments hv hC hM h32 (fun j hj => (mem_filter.mp hj).2) ?_ ?_
  · intro j hj
    exact hn j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  · intro j hj
    obtain ⟨h₀,hfall⟩ := mem_filter.mp hj
    obtain ⟨ho,hx⟩ := mem_sdiff.mp h₀
    exact le_of_not_gt (fun hz => hx (hs (mem_filter.mpr
      ⟨mem_union_left _ ho,⟨mem_union_left _ ho,hfall.2⟩,hz.le⟩)))

end Slicing.Paper.FallMoments


namespace Slicing.Paper.Reserved.Data.Choice
open Matrix Finset LateSign Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
open Slicing.Body (signingConstant)
variable {N n k b m l : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows} {p : Data q r} (c : p.Choice)
  {x : InsertionTest N n k m l} {t : x.pair.Split w.V} {X₀ : Finset (Fin k)} {G : ℝ} {M A δ ε₁ K F : ℝ}


theorem actual_ready_of_survival {C₃₂ : ℝ} (hr : x.Realizes w) (hp : p.Packing x)
    (h : InsertionTest.Aligned p x t X₀ δ)
    (P : Height.Params s.data) (z : RowWidths N) (hz : z.D = p.D)
    (hl : s.late = true) (hDr : P.drad = 1) (hcp : 0 ≤ s.cp) (hoa : o.a = s.d.a)
    (hC : 0 ≤ C₃₂) (hM : FallMoments.coefficient C₃₂ r.c₁ ≤ M)
    (hA : 9*reserveCoeff p.reserveFactor C p.K M s.q.M ≤ A)
    (hα : P.α⁻¹ ≤ A) (hδ : 0 ≤ δ) (hδ' : δ ≤ T N*L N^(-9/5:ℝ))
    (he : s.d.ε = 1/(N:ℝ)^10) (hc : 4/r.c₁ ≤ T N)
    (hphase : r.phaseOne = false) (hprice : 8*(r.C*s.q.p*s.q.mStar) ≤ (N:ℝ)^6)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V))
    (hI : r.I s.q.mStar ⊆ X₀) (hs : p.steep ⊆ X₀)
    (hn : FallMoments.Survival w X₀)
    (hchain : 1 + 96*(comparisonConstant x.C)^2 ≤ F)
    (hF : (4*signingConstant)^2*M*s.q.M ≤ F) (hQ : chainCoeff F ≤ A)
    (hsmall : ε₁ ≤ 1) (hk : r.C ≤ K)
    (hrate : totalRate p.l₀ p.δ p.κ p.cw p.K (L N) ≤ ε₁/2)
    (hε : (65*A)/T N^(varsigma N p.D) ≤ ε₁/2)
    (hG : G + (32*x.pair.C^2+4*x.pair.C) ≤ K*(65*A))
    (hbase : ((X₀ \ p.incoming.deferred).card:ℝ) ≤
      K*(s.d.a*w.V/(s.q.M*T N)) + s.dFail w o p.D G) :
    (c.parts (x.beginAt 1 *ᵥ c.ξ)).Ready o z A P.θ δ ε₁ K := by
  obtain ⟨hcount,h₁,h₂⟩ := FallMoments.eq35_of_survival (H:=p.incoming.prot)
    P.ha p.hd hphase he hprice hC hM h32 h.initial hI hn hs
  have hs' : p.steep ⊆ r.X := by
    rw [h.marks]
    exact hs.trans subset_union_left
  have hM' : 0 ≤ M := le_trans (le_trans (by positivity : 0 ≤ 5*C₃₂) (le_max_left _ _)) hM
  intro Y I ε B hB
  exact c.actual_ready hr hp h P z hz hl hDr hcp hoa hM' hA hα hδ hδ' he hs' hc hcount h₁ h₂
    hchain hF hQ hsmall hk hrate hε hG hbase B hB

end Slicing.Paper.Reserved.Data.Choice
end
end

@[expose] public section

/-! # §8. The crude operator bounds for (43) and (51)

The sum of the group matrix inequalities in (1) uses (2) once.
Multiplication by the relative score on each fall gives the third
power of the last level. The maximal cap uses the last threshold. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset LateSign Slicing.Manuscript.MatrixDrop
variable {N n k : ℕ} {ι : Type*} {o : OrderData N n k} {D C μ B : ℝ}
  {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}

theorem late_frame (hr : s.q.Rows s.rows s.c₁ C μ) (hl : s.late = true)
    (v : Fin n → ℝ) :
    (∑ j ∈ s.q.ordinary, (s.rows.c j ⬝ᵥ v)^2) ≤
      C*(15*s.q.p*s.q.mStar)*normSq v := by
  have he : s.q.I ⊆ s.q.eligible := (s.q.eligible_late (s.late_iff.mp hl)).ge
  have hh (i) (hi : i ∈ s.q.I) :
      (∑ j ∈ (s.q.G i).rows, (s.rows.c j ⬝ᵥ v)^2) ≤ C*s.q.w i*normSq v := by
    simpa only [RowData.c,dotProduct,normSq,sq,Groups.w] using (hr.eq1 _ hi).matrix v
  rw [Groups.ordinary,sum_biUnion (fun i hi j hj h => hr.disjoint i hi j hj h)]
  refine (sum_le_sum hh).trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (s.q.total_weights he) hr.constants.2.le) (normSq_nn _)

theorem fall_matrix (hr : s.q.Rows s.rows s.c₁ C μ) (hl : s.late = true)
    (hs : S ⊆ s.q.ordinary) (hscore : ∀ j ∈ S, |s.target j/w.g j| ≤ B*s.q.mStar)
    (v : Fin n → ℝ) :
    normSq (fallRows w S *ᵥ v) ≤
      (B*s.q.mStar)^2*(C*(15*s.q.p*s.q.mStar))*normSq v := by
  have he : normSq (fallRows w S *ᵥ v) =
      ∑ j ∈ S, ((fallRows w S *ᵥ v) j)^2 := by
    rw [normSq,dotProduct,← sum_subset (subset_univ S) (fun j _ hj => by
      simp [fallRows,Slicing.Manuscript.Fall.rows,mulVec,dotProduct,hj])]
    simp only [sq]
  have hh (j) (hj : j ∈ S) :
      ((fallRows w S *ᵥ v) j)^2 ≤ (B*s.q.mStar)^2*(s.rows.c j ⬝ᵥ v)^2 := by
    have ht : 0 < s.target j := (hr.ordinary_target (hs hj)).1
    have hu : (fallRows w S).row j = (s.target j/w.g j) • s.rows.c j := by
      funext i
      simp only [fallRows,Slicing.Manuscript.Fall.rows,Matrix.row,of_apply,ite_eq_left hj,
        Pi.smul_apply,smul_eq_mul,RowData.c,MaxInput.rows]
      rw [div_eq_inv_mul (s.target j),mul_assoc,mul_div_cancel₀ _ ht.ne']
    change ((fallRows w S).row j ⬝ᵥ v)^2 ≤ _
    rw [hu,smul_dotProduct,smul_eq_mul,mul_pow]
    have hb := pow_le_pow_left₀ (abs_nonneg _) (hscore _ hj) 2
    rw [sq_abs] at hb
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  refine he.trans_le ((sum_le_sum hh).trans ?_)
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans (late_frame hr hl v))
    (sq_nonneg _)

theorem stageCap_upper (hD : 1 < D) (ha : 1/L N ≤ o.a) (hm : o.M ≤ T N)
    (j : ℕ) (hj : j < o.terminalStage+1) :
    stageCap o D j ≤ T N*L N/o.p := by
  have ht := o.tp
  have hp := o.pp
  have hh := o.ap
  have hu := o.lp
  have hw := o.mp
  have hf : 1/(o.M*L N*T N) ≤ OrderData.F (j-1) := by
    refine o.fend_lower.trans (o.mem_scales.mp ?_)
    rw [OrderData.scales,mem_range]
    rw [OrderData.terminalStage] at hj
    omega
  have hf' := OrderData.F_pos (j-1)
  have hη : eta N D^2 ≤ 1/T N := by
    rw [eta,div_pow,one_pow,mul_pow,Real.sq_sqrt ht.le]
    exact one_div_le_one_div_of_le ht (le_mul_of_one_le_right ht.le
      (one_le_pow₀ (slack_gt_one (by linarith only [o.ht]) hD).le))
  refine (div_le_div₀ (by positivity : 0 ≤ 1/T N) hη
    (by positivity : 0 < o.p*L N*(1/(o.M*L N*T N))*(1/L N))
    (mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ o.p*L N))
      ha (by positivity) (by positivity))).trans ?_
  rw [show (1/T N)/(o.p*L N*(1/(o.M*L N*T N))*(1/L N)) = o.M*L N/o.p by field_simp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hu.le) hp.le


private theorem star_bound (s : MaxInput N n k ι) : s.q.mStar ≤ L N*T N^2 := by
  have hp := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have h := mul_le_mul_of_nonneg_right s.q.hm' (by positivity : 0 ≤ L N*T N)
  rw [Groups.mStar]
  split
  · have hg := mul_le_mul_of_nonneg_left s.q.hcube hp.le
    refine (mul_le_mul_of_nonneg_right s.q.hm' (by positivity : 0 ≤ T N^4)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hg hp.le]
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

private theorem cap_product (s : MaxInput N n k ι) (hc : 0 < C)
    (hB : 15*C*B^2 ≤ L N) :
    T N*L N/s.q.p * ((B*s.q.mStar)^2*(C*(15*s.q.p*s.q.mStar))) ≤ L N^6 := by
  have hp := s.q.pp
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have hm := zero_le_one.trans s.q.star_ge
  calc
    _ = (15*C*B^2)*(T N*L N*s.q.mStar^3) := by field_simp
    _ ≤ L N*(T N*L N*(L N*T N^2)^3) := mul_le_mul hB
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm (star_bound s) _) (by positivity))
      (by positivity) hl.le
    _ = L N^5*T N^7 := by ring
    _ ≤ L N^5*L N := mul_le_mul_of_nonneg_left (SignedFall.seventh s.q.ht s.q.hl) (by positivity)
    _ = L N^6 := by ring

namespace Tests
variable {d : Dyadic o} {hD : 1 < D} {K : Finset (Fin n)} {final : Bool}
    (h : d.Tests hD K final w S)

theorem split (hr : s.q.Rows s.rows s.c₁ C μ) (hs : S ⊆ s.q.ordinary)
    (hscore : ∀ j ∈ S, |s.target j/w.g j| ≤ B*s.q.mStar)
    (hb : 0 < B) (hB : 15*C*B^2 ≤ L N)
    (hp : o.p = s.q.p) (hm : o.M ≤ T N) (hw : s.W w o ≤ L N^10*w.V) :
    Nonempty (h.test.pair.Split w.V) := by
  have hc := hr.constants.2
  have ht := o.tp
  have hl := o.lp
  have hp' := s.q.pp
  have hv := MaxInput.V_nonneg_lift w (h.price ▸ o.ap.le)
  have hT : T N ≤ L N := (Real.log_le_sub_one_of_pos hl).trans (sub_le_self _ zero_le_one)
  have hstar := zero_lt_one.trans_le s.q.star_ge
  refine h.test.split_at hv (Real.sqrt_nonneg _) hw h.test_size hT h.count
    (by positivity : 0 ≤ T N*L N/s.q.p) ?_ (by positivity) (fall_matrix hr h.late hs hscore)
    (cap_product s hc hB)
  intro j hj
  rw [← hp]
  exact stageCap_upper hD h.min hm j hj

end Tests
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. Splitting the actual set of falls left by the first marking rule. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Matrix Finset LateSign
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {o : OrderData N n k} {D C μ : ℝ}
  {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {hD : 1 < D} {K : Finset (Fin n)} {final : Bool}
  (h : d.Tests hD K final w S)

theorem split_initial {X₀ H : Finset (Fin k)} {r : Proposal s.q s.rows}
    (_hd : r.Dstar = w.Dstar) (_hphase : r.phaseOne = false)
    (_he : s.d.ε = 1/(N:ℝ)^10) (_hp' : 8*(r.C*s.q.p*s.q.mStar) ≤ (N:ℝ)^6)
    (hS : S = (s.q.ordinary \ X₀).filter fun j => w.fall s.q.ordinary j)
    (_hI : r.I s.q.mStar ⊆ X₀)
    (hn : FallMoments.Survival w X₀)
    (hs : ((s.q.ordinary ∪ H).filter fun j =>
      w.fall (s.q.ordinary ∪ H) j ∧ s.q.mStar ≤ w.Z j) ⊆ X₀)
    (hr : s.q.Rows s.rows s.c₁ C μ) (hB : 15*C*(4/r.c₁)^2 ≤ L N)
    (hp : o.p = s.q.p) (hm : o.M ≤ T N) (hw : s.W w o ≤ L N^10*w.V) :
    Nonempty (h.test.pair.Split w.V) := by
  have hc := r.rows.constants.1
  have hsub : S ⊆ s.q.ordinary := by rw [hS]; exact (filter_subset _ _).trans sdiff_subset
  refine h.split (B:=4/r.c₁) hr hsub ?_ (by positivity) hB hp hm hw
  intro j hj
  rw [hS] at hj
  obtain ⟨hu,hfall⟩ := mem_filter.mp hj
  have hf := hn j hu hfall
  have hz : w.Z j ≤ s.q.mStar := le_of_not_gt fun ht => (mem_sdiff.mp hu).2
    (hs (mem_filter.mpr ⟨mem_union_left _ hfall.1,⟨mem_union_left _ hfall.1,hfall.2⟩,ht.le⟩))
  exact (FallMoments.ratio r hfall hf).2.trans
    (mul_le_mul_of_nonneg_left hz (by positivity))

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §8. Regularized rows and the projection onto the unmarked falls.

All matrices use the ambient row index, with zero rows off the selected set.
The omitted row list and the coefficients in (48) do not increase under
this padding.
-/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset LateSign Slicing.Manuscript Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι} (w : Move s.data)
  (I : Finset (Fin k)) {S : Finset (Fin k)}

def root (j : Fin k) := Real.sqrt ((w.g j)^2+s.d.ε^2)
def regularRows : Rows k n := Fall.rows (fun j => (root w j)⁻¹ • s.d.v j) I

theorem root_pos (j : Fin k) : 0 < root w j := by
  have := s.d.eps_pos
  unfold root
  positivity

def restriction (hI : S ⊆ I) (hg : ∀ j ∈ S, s.d.ε ≤ |w.g j|) :
    Restriction (fallRows w S) (regularRows w I) where
  keep := Function.Embedding.refl _
  weight j := if j ∈ S then root w j/w.g j else 0
  coeff j := by
    split
    · rename_i hj
      have he := hg j hj
      have hh := pow_le_pow_left₀ s.d.eps_pos.le he 2
      rw [sq_abs] at hh
      have hp : w.g j ≠ 0 := abs_pos.mp (s.d.eps_pos.trans_le he)
      rw [div_pow,div_le_iff₀ (sq_pos_of_ne_zero hp),root,Real.sq_sqrt (by positivity)]
      linarith only [hh]
    · norm_num
  rows j i := by
    by_cases h : j ∈ S
    · have hr := root_pos w j
      have hp : w.g j ≠ 0 := abs_pos.mp (s.d.eps_pos.trans_le (hg j h))
      simp only [fallRows,regularRows,Fall.rows,of_apply,Function.Embedding.refl_apply,
        ite_eq_left h,ite_eq_left (hI h),Pi.smul_apply,smul_eq_mul]
      field_simp
    · simp [fallRows,Fall.rows,h]

theorem regular_mul (A : Rows n t) (j : Fin k) :
    (regularRows w I * A).row j =
      if j ∈ I then (root w j)⁻¹ • (s.d.v j ᵥ* A) else 0 := by
  funext i
  by_cases hj : j ∈ I
  · simp only [Matrix.row,regularRows,Fall.rows,mul_apply,of_apply,ite_eq_left hj,
      Pi.smul_apply,smul_eq_mul,vecMul,dotProduct,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · simp [Matrix.row,regularRows,Fall.rows,mul_apply,hj]

def groupPad {U C r : ℝ} {O : Finset (Fin k)} (A : Rows n n)
    (g : Cutoff.Groups (regularRows w I * A) (I \ O) U C r t) :
    Cutoff.Groups (regularRows w I * A) (univ \ O) U C r (t+1) where
  G := Fin.cons (univ \ I) g.G
  F := Fin.cons 0 g.F
  nonneg := by
    intro j
    cases j using Fin.cases with
    | zero => simp
    | succ j => simpa using g.nonneg j
  cover := by
    intro i hi
    by_cases he : i ∈ I
    · obtain ⟨j,hj⟩ := g.cover i (mem_sdiff.mpr ⟨he,(mem_sdiff.mp hi).2⟩)
      exact ⟨j.succ,by simpa using hj⟩
    · exact ⟨0,by simp [he]⟩
  bound := by
    intro j z
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero,zero_mul]
      refine le_of_eq (sum_eq_zero fun i hi => ?_)
      have h : (regularRows w I*A).row i = 0 := by
        rw [regular_mul,ite_eq_right (mem_sdiff.mp hi).2]
      change ((regularRows w I*A).row i ⬝ᵥ z)^2 = 0
      simp [h]
    | succ j => simpa using g.bound j z
  total := by simpa [Fin.sum_univ_succ] using g.total
  coefficient := by simpa [Fin.sum_univ_succ] using g.coefficient

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. Passing the scalar comparison to the exceptional and falling rows. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Real Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions Slicing.Manuscript.MatrixDrop.Cutoff
open scoped Classical
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι} (w : Move s.data)
    (I : Finset (Fin k)) {γ : ℝ} {a : Fin k → ℝ}

theorem residual_sum (γ : ℝ) (a : Fin k → ℝ) (Y : Rows n t) (y : ℝ) :
    Tilt.test γ a (regularRows w I * Y) y =
    ∑ j ∈ I, a j * Tilt.residual γ
      (normSq (s.d.v j ᵥ* Y)/((w.g j)^2+s.d.ε^2)) y := by
  rw [Tilt.test]
  have he : ∑ j, a j * Tilt.residual γ (normSq ((regularRows w I * Y).row j)) y =
    ∑ j ∈ I, a j * Tilt.residual γ (normSq ((regularRows w I * Y).row j)) y := by
    refine (sum_subset (subset_univ I) fun j _ hj => ?_).symm
    rw [regular_mul,ite_eq_right hj]
    simp [Tilt.residual,Tilt.P,Tilt.loss,Tilt.h,Tilt.frac,normSq]
  rw [he]
  apply sum_congr rfl
  intro j hj
  rw [regular_mul,ite_eq_left hj,normSq_smul,inv_pow,root,Real.sq_sqrt (by positivity),
    inv_mul_eq_div]

theorem test_restrict (hg : 0 ≤ γ) (hg' : γ ≤ 1/8) (ha : ∀ j, 1 ≤ a j ∧ a j ≤ 2)
    (Y : Rows n t) (y : ℝ) :
    Tilt.test γ a (regularRows w I * Y) y ≤
      Tilt.test γ a (regularRows w univ * Y) y +
        4*y^2*frobSq (regularRows w (univ \ I) * Y) := by
  have hr (v : ℝ) (hv : 0 ≤ v) : 0 ≤ Tilt.residual γ v y + 2*y^2*v := by
    unfold Tilt.residual
    have hh := Tilt.h_nn hv y
    linarith only [Tilt.P_lower hg hh,mul_le_mul_of_nonneg_right hg' hh,hh,
      (Tilt.frac_le (mul_nonneg (sq_nonneg y) hv)).2]
  have ht : frobSq (regularRows w (univ \ I) * Y) =
      ∑ j ∈ univ \ I, normSq ((regularRows w univ * Y).row j) := by
    rw [show ∀ X : Rows k t, frobSq X = ∑ j, normSq (X.row j) by
      intro X; simp only [frobSq,normSq,dotProduct,Matrix.col,Matrix.row,transpose_apply]; rw [sum_comm]]
    refine (sum_subset (subset_univ (univ \ I)) (f:=fun j =>
      normSq ((regularRows w (univ \ I) * Y).row j)) (fun j _ hj => ?_)).symm.trans ?_
    · rw [regular_mul,ite_eq_right hj]
      simp [normSq]
    · exact sum_congr rfl fun j hj => by rw [regular_mul,regular_mul,ite_eq_left hj,
        ite_eq_left (mem_univ _)]
  have hI : Tilt.test γ a (regularRows w I*Y) y =
      ∑ j ∈ I, a j*Tilt.residual γ (normSq ((regularRows w univ*Y).row j)) y := by
    rw [residual_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [regular_mul,ite_eq_left (mem_univ _),normSq_smul,inv_pow,root,
      Real.sq_sqrt (by positivity),inv_mul_eq_div]
  rw [hI,Tilt.test,← sum_sdiff (subset_univ I),ht,add_right_comm,
    le_add_iff_nonneg_left,mul_sum,← sum_add_distrib]
  refine sum_nonneg fun j _ => ?_
  have hv := normSq_nn ((regularRows w univ*Y).row j)
  linarith only [mul_nonneg (zero_le_one.trans (ha j).1) (hr _ hv),
    mul_le_mul_of_nonneg_right (ha j).2 (mul_nonneg (sq_nonneg y) hv)]

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. The Frobenius and coordinate estimates for partial sums in (45). -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Real Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions Slicing.Manuscript.MatrixDrop.Cutoff
open Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {n m t k l : ℕ}

private def flat (X : Rows n t) : EuclideanSpace ℝ (Fin t × Fin n) :=
  WithLp.toLp 2 (fun i => X i.2 i.1)

private theorem flat_norm (X : Rows n t) : ‖flat X‖^2 = frobSq X := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  simp [flat,frobSq,normSq,dotProduct,Matrix.col,sq]

theorem frob_accum (X : ℕ → Rows n t) (j : ℕ) {q r : ℝ} (b : ℕ → ℝ)
    (hq : 0 < q) (hr : 0 ≤ r) (hb : ∀ p < j, q*frobSq (X p) ≤ r*b p) :
    q*frobSq (accum X j) ≤ r*(∑ p ∈ range j, √(b p))^2 := by
  have he : flat (accum X j) = ∑ p ∈ range j, flat (X p) := by
    ext i
    simp [accum,flat,Matrix.sum_apply]
  have hi : √q * ‖flat (accum X j)‖ ≤ √r * (∑ p ∈ range j, √(b p)) := by
    rw [he]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sqrt_nonneg _)).trans ?_
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [← sqrt_sq (norm_nonneg _),flat_norm,← sqrt_mul hq.le,← sqrt_mul hr]
    exact sqrt_le_sqrt (hb p (mem_range.mp hp))
  have hh := pow_le_pow_left₀ (by positivity) hi 2
  rw [mul_pow,mul_pow,sq_sqrt hq.le,sq_sqrt hr,flat_norm] at hh
  exact hh

theorem row_accum (X : ℕ → Rows n t) (j : ℕ) (i : Fin n) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ p < j, normSq ((X p).row i) ≤ B^2) :
    normSq ((accum X j).row i) ≤ (j*B)^2 := by
  have he : WithLp.toLp 2 ((accum X j).row i) =
      ∑ p ∈ range j, WithLp.toLp 2 ((X p).row i) := by
    ext a
    simp [accum,Matrix.row,Matrix.sum_apply]
  rw [← sq_lp,he]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) _
  calc
    _ ≤ ∑ _ ∈ range j, B := by
      refine sum_le_sum fun p hp => ?_
      rw [← sqrt_sq (norm_nonneg _),sq_lp]
      exact sqrt_le_iff.mpr ⟨hB,hb p (mem_range.mp hp)⟩
    _ = _ := by simp

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8. Testing a partial sum or a single block by (45). -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Matrix Finset Real Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Insertions Slicing.Manuscript.MatrixDrop.Cutoff
open Slicing.Manuscript.MatrixDrop.TwoChains
open scoped Classical
variable {N n k t l m : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {I : Finset (Fin k)} {γ : ℝ} {a : Fin k → ℝ}
  {R q C E U : ℝ} {c : Fin 2 → Insertions n m l} {b : Fin 2}

structure ScalarBound (w : Move s.data) (a : Fin k → ℝ) (γ R U q C E : ℝ) : Prop where
  gamma : 0 ≤ γ ∧ γ ≤ 1/8
  weights : ∀ j, 1 ≤ a j ∧ a j ≤ 2
  pos : 0 < q
  cap : 0 ≤ U
  hc : 0 ≤ C
  ray : ∀ t, ∀ Y : Rows n t, (∀ i, normSq (Y.row i) ≤ U^2) → ∀ y, 0 ≤ y → y ≤ R →
    (∑ j, a j * Tilt.residual γ
        (normSq (s.d.v j ᵥ* Y)/((w.g j)^2+s.d.ε^2)) y)
      ≤ C*y^2*(q*frobSq Y)+E

namespace ScalarBound

variable (h : ScalarBound w a γ R U q C E)
include h

theorem restrict (Y : Rows n t) (hY : ∀ i, normSq (Y.row i) ≤ U^2)
    {B : ℝ} (hb : q*frobSq Y ≤ B)
    (ho : frobSq (regularRows w (univ \ I) * Y) ≤ C*B)
    {y : ℝ} (hy : 0 ≤ y) (hr : y ≤ R) :
    Tilt.test γ a (regularRows w I * Y) y ≤ 5*C*y^2*B+E := by
  have hv := test_restrict w I h.gamma.1 h.gamma.2 h.weights Y y
  rw [residual_sum w univ] at hv
  have hc := h.hc
  linarith only [hv,h.ray t Y hY y hy hr,
    mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C*y^2),
    mul_le_mul_of_nonneg_left ho (sq_nonneg y)]

variable {G : ℕ → Rows n t}
    (ho : ∀ j < l, G j ≠ 0 → ∀ z, normSq ((regularRows w (univ \ I) * (c b).factorL j) *ᵥ z) ≤
      C*(q*(c b).κ j)*normSq z)
include ho

omit h in
theorem outside (j : ℕ) (hj : j < l) :
    frobSq (regularRows w (univ \ I) * slice c b G j) ≤ C*sqBudget c b G q j := by
  by_cases hz : G j = 0
  · simp [TwoChains.slice,hz,sqBudget,frobSq,Matrix.col,normSq,dotProduct]
  rw [TwoChains.slice,← Matrix.mul_assoc,sqBudget,frobSq,frobSq,← mul_assoc C,mul_sum]
  exact sum_le_sum fun i _ => ho j hj hz ((G j).col i)

theorem single (j : ℕ) (hj : j < l)
    (hu : ∀ i, normSq ((slice c b G j).row i) ≤ U^2)
    {y : ℝ} (hy : 0 ≤ y) (hr : y ≤ R) :
    Tilt.test γ a (regularRows w I * slice c b G j) y ≤ 5*C*y^2*sqBudget c b G q j+E := by
  apply h.restrict _ hu _ (outside ho j hj) hy hr
  rw [sqBudget,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((c b).Y_bound j hj _) h.pos.le

theorem partial_sum (j : ℕ) (hj : j ≤ l)
    (hu : ∀ i, normSq ((accum (slice c b G) j).row i) ≤ U^2)
    {y : ℝ} (hy : 0 ≤ y) (hr : y ≤ R) :
    Tilt.test γ a (accum (fun p => regularRows w I * slice c b G p) j) y ≤
      5*C*(∑ p ∈ range j, √(sqBudget c b G q p))^2*y^2+E := by
  have hc := h.hc
  have hb : q*frobSq (accum (slice c b G) j) ≤
      1*(∑ p ∈ range j, √(sqBudget c b G q p))^2 := by
    apply frob_accum _ _ _ h.pos zero_le_one
    intro p hp
    rw [one_mul,sqBudget,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((c b).Y_bound p (hp.trans_le hj) _) h.pos.le
  rw [one_mul] at hb
  have ht : frobSq (regularRows w (univ \ I) * accum (slice c b G) j) ≤
      C*(∑ p ∈ range j, √(sqBudget c b G q p))^2 := by
    rw [accum,Matrix.mul_sum,← accum]
    rw [← one_mul (frobSq _)]
    apply frob_accum _ _ _ zero_lt_one hc
    intro p hp
    rw [one_mul]
    exact outside ho p (hp.trans_le hj)
  rw [accum,← Matrix.mul_sum,← accum]
  exact (h.restrict _ hu hb ht hy hr).trans_eq (by ring)

end ScalarBound
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (45). The univariate Gaussian change before averaging in the scale. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open MeasureTheory ProbabilityTheory Matrix Finset Real Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.Cutoff
open Slicing.Manuscript.MatrixDrop.Insertions Slicing.Manuscript.MatrixDrop.TwoChains

def gaussianChange (x ε v : ℝ) :=
  ∫ y : ℝ, log ((x+v*y)^2+ε^2) - log (x^2+ε^2) ∂gaussianReal 0 1

def pt (T h : ℝ) := h * min 1 ((1+h)/T)

variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}

structure GaussianBound (w : Move s.data) (a : Fin k → ℝ) (R U q C E τ cp : ℝ) : Prop where
  weights : ∀ j, 1 ≤ a j ∧ a j ≤ 2
  pos : 0 < q
  cap : 0 ≤ U
  hc : 0 ≤ C
  ray : ∀ t, ∀ Y : Rows n t, (∀ i, normSq (Y.row i) ≤ U^2) → ∀ y, 0 ≤ y → y ≤ R →
    (∑ j, a j * gaussianChange (w.g j) s.d.ε (y*√(normSq (s.d.v j ᵥ* Y)))) ≤
      C*y^2*(q*frobSq Y) +
      (∑ j, a j * (τ*Tilt.h (normSq (s.d.v j ᵥ* Y)/((w.g j)^2+s.d.ε^2)) y +
        cp * pt (T N) (Tilt.h (normSq (s.d.v j ᵥ* Y)/((w.g j)^2+s.d.ε^2)) y))) + E

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (45). Local radial estimate at radius r/L²⁴ -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix
namespace Move
open Outgoing
variable {n k : ℕ} {m : MoveData n k} (w : Move m) (Y : Fin n → ℝ)
  {v : ℝ}

theorem radial_change24 (hB : 0 ≤ m.B) (hr : 0 < m.d.r) (ht : 1 ≤ m.d.T)
    (hl : 160*m.d.T ≤ m.d.L^24) (hD : ‖w.Dstar‖ ≤ 7*m.d.r/8)
    (hY : ‖Y‖ ≤ m.d.r/m.d.L^24) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    m.P (w.Dstar-v • Y) - m.P w.Dstar ≤ 480*m.B*m.d.T/m.d.L^24 := by
  let x := 8*max (‖w.Dstar‖/m.d.r - 3/4) 0
  let y := 8*max (‖w.Dstar-v • Y‖/m.d.r - 3/4) 0
  let δ := 8/m.d.L^24
  have hL := zero_lt_one.trans_le m.d.L_ge
  have hT := zero_lt_one.trans_le ht
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hs : 20*m.d.T*δ ≤ 1 := by
    unfold δ
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hl]
  have hx' : x ≤ 1 := by
    have hh : ‖w.Dstar‖/m.d.r ≤ 7/8 :=
      (div_le_iff₀ hr).mpr (by linarith only [hD])
    have hh' : max (‖w.Dstar‖/m.d.r-3/4) 0 ≤ 1/8 :=
      max_le (by linarith only [hh]) (by norm_num)
    unfold x
    linarith only [hh']
  have hδ' : y-x ≤ δ := by
    have h₀ : ‖w.Dstar-v • Y‖ ≤ ‖w.Dstar‖+m.d.r/m.d.L^24 := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv]
      exact (mul_le_of_le_one_left (norm_nonneg _) hv').trans hY
    have h₁ := (div_le_div_of_nonneg_right h₀ hr.le)
    rw [add_div,div_right_comm m.d.r,div_self hr.ne'] at h₁
    have h₂ := le_max_left (‖w.Dstar‖/m.d.r-3/4) 0
    unfold y
    rcases max_choice (‖w.Dstar-v • Y‖/m.d.r -3/4) 0 with h|h
    · unfold x δ
      rw [h]
      simp only [div_eq_mul_inv] at h₁ h₂ ⊢
      linarith only [h₁,h₂]
    rw [h]
    linarith only [hx,hδ]
  rw [MoveData.P,MoveData.P]
  split
  · change m.B*y^(20*m.d.T) - m.B*x^(20*m.d.T) ≤ _
    rw [←mul_sub]
    exact (mul_le_mul_of_nonneg_left
      (rpow_change hx hx' hy hδ' hδ (by linarith only [ht]) hs) hB).trans_eq
        (by unfold δ; ring)
  · have hsmall : 2*δ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith only [ht] : (2:ℝ) ≤ 20*m.d.T) hδ).trans hs
    have h := rpow_change hx hx' hy hδ' hδ (by norm_num : (1:ℝ) ≤ 2) hsmall
    rw [Real.rpow_two,Real.rpow_two] at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*m.B by positivity)
    have h₀ : 0 ≤ m.B*δ := by positivity
    have hc : 4*m.B*(3*2*δ) ≤ 480*m.B*m.d.T/m.d.L^24 := by
      have h'' := mul_le_mul_of_nonneg_left ht h₀
      unfold δ at h₀ h'' ⊢
      simp only [div_eq_mul_inv] at h₀ h'' ⊢
      linarith only [h₀,h'']
    exact (le_of_eq (by unfold x y; ring)).trans (h'.trans hc)

end Move
end Slicing.Paper
end
end

@[expose] public section

/-! # §8 (45). Gaussian remainder of the weighted logarithmic comparison -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open MeasureTheory ProbabilityTheory Matrix Finset Real Slicing.Paper.Clip
open Slicing.Body (law)
variable {t : ℕ}

def change (s ε z : ℝ) := log ((s+z)^2+ε^2) - log (s^2+ε^2)
def rem (T h : ℝ) := min (h^2/T) |h|

theorem rem_nonneg {T : ℝ} (ht : 0 ≤ T) (h : ℝ) : 0 ≤ rem T h :=
  le_min (div_nonneg (sq_nonneg _) ht) (abs_nonneg _)

private theorem second_pt {A B V z D : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hv : 0 ≤ V) (hu : A ≤ 2*(B+z^2))
    (hd : log ((B+V)/16) - log A ≤ D) (_hd' : 0 ≤ D) :
    (log A-log B)^2 ≤ 2*log (1+V/B)^2 + 1024 + 4*D^2 + 16*(B+z^2)/(B+V) := by
  have hW := add_pos_of_pos_of_nonneg hb hv
  have hH : log (1+V/B) = log (B+V)-log B := by
    rw [← log_div hW.ne' hb.ne',add_div,div_self hb.ne']
  have h : (log A-log (B+V))^2 ≤ 512 + 2*D^2 + 8*(B+z^2)/(B+V) := by
    rcases le_total (log A) (log (B+V)) with h | h
    · rw [log_div hW.ne' (by norm_num)] at hd
      have hv' : 0 ≤ 8*(B+z^2)/(B+V) := by positivity
      have h16 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
      have h' := pow_le_pow_left₀ (sub_nonneg.mpr h)
        (show log (B+V)-log A ≤ 16+D by linarith only [hd,h16]) 2
      linarith only [h',sq_nonneg (16-D),hv']
    · have h₁ := log_le_sub_one_of_pos (sqrt_pos.mpr (div_pos ha hW))
      rw [log_sqrt (by positivity),log_div ha.ne' hW.ne'] at h₁
      have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr h)
        (show log A-log (B+V) ≤ 2*√(A/(B+V)) by linarith only [h₁]) 2
      rw [mul_pow,Real.sq_sqrt (by positivity)] at h₂
      have h₃ := div_le_div_of_nonneg_right hu hW.le
      simp only [div_eq_mul_inv] at h₂ h₃ ⊢
      linarith only [h₂,h₃,sq_nonneg D]
  rw [hH]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h,sq_nonneg ((log A-log (B+V))-(log (B+V)-log B))]

theorem change_second (s : ℝ) {ε : ℝ} (he : 0 < ε) (v : Fin t → ℝ) :
    let V := ∑ i, v i^2
    let B := s^2+ε^2
    let H := log (1+V/B)
    (∫ g, (change s ε (gaussian v g))^2 ∂law t) ≤ 2*H^2 + 100000 := by
  intro V B H
  let A := fun g => (s+gaussian v g)^2+ε^2
  have hb : 0 < B := by unfold B; positivity
  have hv : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have ha (g) : 0 < A g := by unfold A; positivity
  have hm : Measurable A := by unfold A gaussian; fun_prop
  obtain ⟨_,hi,_,hd⟩ := baseline_tail (law t) A hm ha (add_pos_of_pos_of_nonneg hb hv)
    (by norm_num : (0:ℝ) ≤ 192) (fun _ => baseline_small_total s he v)
  have hq : Integrable (fun g => 16*(B+(gaussian v g)^2)/(B+V)) (law t) :=
    (((integrable_const B).add (gaussian_sq_integrable v)).const_mul 16).div_const _
  have hc : Integrable (fun g => 2*H^2+1024 + 4*logDrop A (B+V) g^2) (law t) :=
    (integrable_const _).add (hi.const_mul _)
  have hm' := integral_mono (show Integrable (fun g => (change s ε (gaussian v g))^2)
      (law t) from (baseline_gaussian s v he).2.1) (hc.add hq)
    (fun g => second_pt (z := gaussian v g) (ha g) hb hv
      (by linarith only [sq_nonneg (s-gaussian v g),sq_nonneg ε])
      (le_max_left _ _) (logDrop_nonneg A (B+V) g))
  simp only [Pi.add_apply] at hm'
  rw [integral_add hc hq,integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul,integral_div,integral_const_mul,
    integral_add (integrable_const B) (gaussian_sq_integrable v),gaussian_sq_mean,
    integral_const,integral_const,probReal_univ,one_smul,one_smul,
    show 16*(B+∑ i, v i^2)/(B+V) = 16 from mul_div_cancel_right₀ _ (by positivity)] at hm'
  linarith only [hm',hd]

theorem change_rem (s : ℝ) {ε T : ℝ} (he : 0 < ε) (ht : 2 ≤ T) (v : Fin t → ℝ) :
    let V := ∑ i, v i^2
    let B := s^2+ε^2
    let H := log (1+V/B)
    Integrable (fun g => rem T (change s ε (gaussian v g))) (law t) ∧
    (∫ g, rem T (change s ε (gaussian v g)) ∂law t) ≤ 10000000*pt T H := by
  intro V B H
  have hb : 0 < B := by unfold B; positivity
  have hv : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 < T := by linarith only [ht]
  have hh : 0 ≤ H := log_nonneg (le_add_of_nonneg_right (div_nonneg hv hb.le))
  let f := fun g => change s ε (gaussian v g)
  have hi : Integrable (fun g => (f g)^2) (law t) := (baseline_gaussian s v he).2.1
  have hr : Integrable (fun g => rem T (f g)) (law t) := by
    refine (hi.div_const T).mono' (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun g => ?_)
    · unfold rem f change gaussian
      fun_prop
    rw [Real.norm_eq_abs,abs_of_nonneg (rem_nonneg hp.le _)]
    exact min_le_left _ _
  refine ⟨hr,?_⟩
  have h₁ := integral_mono hr (hi.div_const T) (fun _ => min_le_left _ _)
  rw [integral_div] at h₁
  have h₂ := RealMove.min_le_log_twice (div_nonneg hv hb.le)
  change min 1 (V/B) ≤ 2*H at h₂
  rcases le_total (V/B) 1 with h|h
  · rw [min_eq_right h] at h₂
    have hH : H ≤ 1 := (log_le_sub_one_of_pos (by positivity : 0 < 1+V/B)).trans
      (by linarith only [h])
    rw [pt,min_eq_right ((div_le_one hp).mpr (by linarith only [hH,ht]))]
    refine h₁.trans ((div_le_div_of_nonneg_right (baseline_gaussian s v he).2.2.2.2 hp.le).trans ?_)
    change 5000000*V/B/T ≤ _
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hp,mul_div_assoc]
    linarith only [h₂,sq_nonneg H]
  rw [min_eq_left h] at h₂
  have hH : 0 < H := by linarith only [h₂]
  have h₃ : (∫ g, (f g)^2 ∂law t) ≤ 2*H^2+100000 := change_second s he v
  rcases le_total ((1+H)/T) 1 with h'|h'
  · rw [pt,min_eq_right h']
    refine h₁.trans ?_
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hp]
    linarith only [h₂,h₃,sq_nonneg H]
  rw [pt,min_eq_left h',mul_one]
  have hu := integral_mono hr ((hi.div_const H).add (integrable_const H)) (fun g => by
    refine (min_le_right _ _).trans ?_
    change |f g| ≤ (f g)^2/H + H
    rw [← sub_le_iff_le_add,le_div_iff₀ hH]
    linarith only [sq_nonneg (|f g|-H),sq_abs (f g),sq_nonneg (f g),sq_nonneg H])
  simp only [Pi.add_apply] at hu
  rw [integral_add (hi.div_const H) (integrable_const _),integral_div,integral_const,
    probReal_univ,one_smul] at hu
  apply hu.trans
  rw [← le_sub_iff_add_le,div_le_iff₀ hH]
  linarith only [h₃,pow_le_pow_left₀ zero_le_one h₂ 2]

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §6 and §8. Frozen weights for the displacement at the maximizer -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Real Slicing.RealMove Slicing.Paper.Radial

def leftSlope (T q : ℝ) := if (max q 0)^2 ≤ 4*T^2 then max q 0 else 0

theorem slope_bounds {T : ℝ} (ht : 1 ≤ T) (q : ℝ) :
    0 ≤ leftSlope T q ∧ leftSlope T q ≤ 2*T := by
  have ht' := zero_lt_one.trans_le ht
  unfold leftSlope
  split
  next h => exact ⟨le_max_right _ _,le_of_sq_le_sq (by linarith only [h]) (by positivity)⟩
  exact ⟨le_rfl,by positivity⟩

private theorem tangent {T : ℝ} (ht : 1 ≤ T) (q h : ℝ) :
    psi T (q-h/2) - psi T q + leftSlope T q*h ≤ 4*T*rem T h := by
  have ht' := zero_lt_one.trans_le ht
  unfold rem
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · have e : 2*leftSlope T q = 2*q + psiSlope T q := by
      unfold leftSlope psiSlope
      split
      · linarith only [max_add_min q (0:ℝ)]
      ring
    have hh : 4*T*(h^2/T) = 4*h^2 := by field_simp
    rw [hh]
    linarith only [congrArg (fun z => z*h) e,psi_upper_tangent T q (q-h/2),sq_nonneg h]
  · have hp (y : ℝ) : 0 ≤ psi T y := le_min (sq_nonneg _) (by positivity)
    have hu (y : ℝ) : √(psi T y) ≤ 2*T := by rw [sqrt_psi ht]; exact min_le_right _ _
    have he := sqrt_psi_lipschitz ht (q-h/2) q
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    have he' := mul_le_mul (le_trans (le_abs_self _) he)
      (add_le_add (hu (q-h/2)) (hu q)) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (by positivity)
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt (hp _),Real.sq_sqrt (hp _)] at he'
    have hq := slope_bounds ht q
    linarith only [he',mul_le_mul_of_nonneg_left (le_abs_self h) hq.1,
      mul_le_mul_of_nonneg_right hq.2 (abs_nonneg h)]

variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} (w : Move s.data)

def correctionWeights (j : Fin k) :=
  1 + Radial.b s j * leftSlope s.d.T (log (W s j) - logRadius s.d.ε (w.g j))

theorem coeff_bound (ha : 0 ≤ s.d.a) (hcp : 0 ≤ s.cp) (j : Fin k) :
    0 ≤ Radial.b s j ∧ Radial.b s j*s.d.T ≤ s.cp := by
  obtain ⟨hl,hu⟩ := b_bounds ha hcp j
  have hp : 0 < 4*angularConstant := mul_pos (by norm_num) angular_pos
  exact ⟨hl,(le_div_iff₀ s.T_pos).mp ((mul_le_mul_iff_left₀ hp).mp hu)⟩

theorem weights_between (ha : 0 ≤ s.d.a) (hcp : 0 ≤ s.cp) (hc : s.cp ≤ 1/2) (j : Fin k) :
    1 ≤ correctionWeights w j ∧ correctionWeights w j ≤ 2 := by
  have hb := coeff_bound ha hcp j
  have h := slope_bounds (show 1 ≤ s.d.T by rw [s.hT]; exact s.q.tg)
    (log (W s j)-logRadius s.d.ε (w.g j))
  unfold correctionWeights
  exact ⟨le_add_of_nonneg_right (mul_nonneg hb.1 h.1),
    by linarith only [hc,hb.2,mul_le_mul_of_nonneg_left h.2 hb.1]⟩

theorem pi_single (ha : 0 ≤ s.d.a) (hcp : 0 ≤ s.cp) (j : Fin k) (z : ℝ) :
    let h := change (w.g j) s.d.ε z
    Radial.b s j * psi8 s.d.T s.d.ε (W s j) (w.g j+z)
      - Radial.b s j * psi8 s.d.T s.d.ε (W s j) (w.g j) + correctionWeights w j * h ≤
      h + 4*s.cp*rem s.d.T h := by
  intro h
  let q := log (W s j) - logRadius s.d.ε (w.g j)
  have he : psi8 s.d.T s.d.ε (W s j) (w.g j+z) = psi s.d.T (q-h/2) := by
    rw [show q-h/2 = log (W s j)-logRadius s.d.ε (w.g j+z) by
      unfold q h change logRadius; ring]
    rfl
  rw [he]
  change _ - Radial.b s j * psi s.d.T q + (1 + Radial.b s j * leftSlope s.d.T q)*h ≤ _
  have hb := coeff_bound ha hcp j
  have ht : 1 ≤ s.d.T := by rw [s.hT]; exact s.q.tg
  linarith only [mul_le_mul_of_nonneg_left (tangent ht q h) hb.1,
    mul_le_mul_of_nonneg_right hb.2 (rem_nonneg s.T_pos.le h)]

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (45). The weighted two-sided variation at the maximizer -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix MeasureTheory ProbabilityTheory Real Slicing.RealMove
open Slicing.Paper.Clip Slicing.Paper.Radial
open Slicing.Body (law)
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    (w : Move s.data) {C d : ℝ}

def logGain (Y : Fin n → ℝ) :=
  ∑ j, correctionWeights w j * change (w.g j) s.d.ε (s.d.v j ⬝ᵥ Y)

def logRemainder (Y : Fin n → ℝ) :=
  ∑ j, rem s.d.T (change (w.g j) s.d.ε (s.d.v j ⬝ᵥ Y))

def logSquare (Y : Fin n → ℝ) :=
  ∑ j, log (1+(s.d.v j ⬝ᵥ Y)^2/((w.g j)^2+s.d.ε^2))

def error45 (Y : Fin n → ℝ) :=
  8*(phiConstant*s.τ)*logSquare w Y + 4*s.cp*logRemainder w Y

theorem error45_nn (hcp : 0 ≤ s.cp) (Y : Fin n → ℝ) : 0 ≤ error45 w Y := by
  have h₁ : 0 ≤ logSquare w Y := sum_nonneg fun _ _ => log_nonneg
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity)))
  have h₂ : 0 ≤ logRemainder w Y := sum_nonneg fun _ _ => rem_nonneg s.T_pos.le _
  have := phiConstant_pos
  have := s.ht
  unfold error45
  positivity

theorem shifted_pi (hr : s.q.Rows s.rows s.c₁ C d) (ha : 0 ≤ s.d.a) (hcp : 0 ≤ s.cp)
    (Y : Fin n → ℝ) :
    s.Pi (s.x+(w.Dstar+Y)) - s.Pi (s.x+w.Dstar) + logGain w Y ≤
      (∑ j, change (w.g j) s.d.ε (s.d.v j ⬝ᵥ Y)) + 4*s.cp*logRemainder w Y := by
  have eg (j) : eval s.d.test w.Dstar j = w.g j := (w.g_eq j).symm
  have ey (j) : eval s.d.test (w.Dstar+Y) j = w.g j + s.d.v j ⬝ᵥ Y := by
    simpa only [one_smul,one_mul,eg,show response s.d.test Y j = s.d.v j ⬝ᵥ Y from rfl] using shift_eval s.d.test w.Dstar Y 1 j
  rw [Radial.loss hr,Radial.loss hr]
  simp only [piLoss,ey,eg,logGain,logRemainder,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_le_sum fun j _ => pi_single w ha hcp j _

theorem shifted_one (hr : s.q.Rows s.rows s.c₁ C d) (ha : 0 ≤ s.d.a) (hcp : 0 ≤ s.cp)
    (Y : Fin n → ℝ) (hy : ‖w.Dstar+Y‖ ≤ s.d.r) :
    logGain w Y ≤ oriented s.d.test w.Dstar Y + 3/2*(s.d.a*s.d.p)*sqLen Y +
      (s.data.P (w.Dstar+Y)-s.data.P w.Dstar) +
      (s.Phi (s.x+(w.Dstar+Y))-s.Phi (s.x+w.Dstar)) + 4*s.cp*logRemainder w Y := by
  have h := w.optimum.line_zero Y (s:=1)
    ((s.data.box_iff _).mp (by rw [one_smul]; exact hy))
  change plane s.d.test w.Dstar Y 1 0 ≤ s.data.P (w.Dstar+(1:ℝ) • Y) +
    s.Phi (s.x+(w.Dstar+(1:ℝ) • Y)) + s.Pi (s.x+(w.Dstar+(1:ℝ) • Y)) -
    (s.data.P w.Dstar + s.Phi (s.x+w.Dstar) + s.Pi (s.x+w.Dstar)) at h
  have eg (j) : eval s.d.test w.Dstar j = w.g j := (w.g_eq j).symm
  have eg' : logs s.d.test w.Dstar = ∑ j, log ((w.g j)^2+s.d.ε^2) := by
    simp only [Move.g_eq]
    rfl
  have er (j) : response s.d.test Y j = s.d.v j ⬝ᵥ Y := rfl
  simp only [plane,one_smul,one_mul,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,
    add_zero,sub_zero,mul_one,eg',eg,er,show s.d.test.eps = s.d.ε from rfl,
    show s.d.test.ap = s.d.a*s.d.p from rfl] at h
  have hp := shifted_pi w hr ha hcp Y
  simp only [change,sum_sub_distrib] at hp
  linarith only [hp,h]

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (45). Probability of leaving the small displacement box -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix MeasureTheory ProbabilityTheory Real Slicing.RealMove
open Slicing.Paper.Clip
open Slicing.Body (law)
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    (w : Move s.data) {C d : ℝ}

theorem bad_rare {N : ℕ} {r L : ℝ} (hN : 100 ≤ (N:ℝ)) (hn : n ≤ N)
    (hl : L = Real.log (N:ℝ)) (hl' : 100 ≤ L) (hr : 0 < r)
    (V : Rows n t) (hv : ∀ i, (∑ l, V i l^2) ≤ (r/L^27)^2) :
    (law t).real {g | trial (r/L^24) V g ≠ vector V g} ≤ 1/(N:ℝ)^30 := by
  have hL : 1 ≤ L := by linarith only [hl']
  have hp := zero_lt_one.trans_le hL
  have hN' : 0 < (N:ℝ) := by linarith only [hN]
  have h₁ : 1 ≤ √L := Real.one_le_sqrt.mpr hL
  have hs : (√L)^12 = L^6 := by rw [show (12:ℕ) = 2*6 from rfl,pow_mul,Real.sq_sqrt hp.le]
  have hx : -(√L)^12/128 ≤ -(32*L) := by
    have hx₀ := mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by norm_num) hl' 2).trans
        (pow_le_pow_right₀ hL (by decide : (2:ℕ) ≤ 5))) hp.le
    rw [←pow_succ] at hx₀
    norm_num at hx₀
    rw [hs]
    linarith only [hx₀,hp]
  have he : Real.exp (-(32*L)) = ((N:ℝ)^32)⁻¹ := by
    rw [hl,Real.exp_neg,show (32:ℝ) = ((32:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
      Real.exp_log hN']
  have hu (i) : (∑ l, V i l^2) ≤ (r/L^24)^2/(√L)^12 :=
    (hv i).trans_eq (by rw [hs]; field_simp)
  calc
    _ ≤ _ := trial_tail V (by positivity) h₁ hu
    _ ≤ 2*(N:ℝ)*Real.exp (-(32*L)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num))
        (Real.exp_le_exp.mpr hx) (Real.exp_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [he]
      field_simp
      linarith only [hN]

theorem log_clip_scale {M ε : ℝ} (hm : 100 ≤ M) (he : ε = 1/M^10) :
    log (2 + 2*M^30/ε^2) ≤ 51*M := by
  have h₀ : 0 < M := by linarith only [hm]
  have h₁ : 1 ≤ M := by linarith only [hm]
  have h : 2 + 2*M^30/ε^2 ≤ M^51 := by
    rw [he,show 2*M^30/(1/M^10)^2 = 2*M^50 by field_simp,pow_succ M 50]
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ M^50 by positivity),
      one_le_pow₀ h₁ (n:=50)]
  have hε : 0 < ε := by rw [he]; positivity
  refine (Real.log_le_log (by positivity) h).trans ?_
  rw [Real.log_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self h₀.le) (by norm_num)

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (45). Pairing opposite displacements before taking expectations -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix MeasureTheory ProbabilityTheory Real Slicing.RealMove
open Slicing.Paper.Clip Slicing.Paper.Radial
open Slicing.Body (law)
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    (w : Move s.data) {C d : ℝ}

structure Local45 (w : Move s.data) : Prop where
  rows : ∃ C d, s.q.Rows s.rows s.c₁ C d
  pos : 0 < s.d.a
  cp : 0 ≤ s.cp
  cp' : s.cp ≤ 1/2
  h22 : w.Eq22
  rad : 0 < s.d.r
  rad' : s.d.r ≤ 1
  hl : 100 ≤ s.d.L
  hn : n ≤ N
  hk : k ≤ N
  hN : 100 ≤ (N:ℝ)
  unit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1
  eps : s.d.ε = 1/(N:ℝ)^10
  budget : 1/(N:ℝ) ≤ s.q.B

namespace Local45
variable {w} (a : Local45 w)
include a

theorem T_le : s.d.T ≤ s.d.L := by
  rw [s.hT,s.hL]
  exact Real.log_le_self (by rw [← s.hL]; exact zero_le_one.trans s.d.L_ge)

theorem side (Y : Fin n → ℝ) (hy : ‖Y‖ ≤ s.d.r/s.d.L^24) :
    logGain w Y ≤ oriented s.d.test w.Dstar Y + 3/2*(s.d.a*s.d.p)*sqLen Y +
      480*s.q.B*s.d.T/s.d.L^24 +
      (s.Phi (s.x+(w.Dstar+Y))-s.Phi (s.x+w.Dstar)) + 4*s.cp*logRemainder w Y := by
  obtain ⟨C,d,h⟩ := a.rows
  have h22 : ‖w.Dstar‖ ≤ 7*s.d.r/8 := a.h22.2.2
  have ht : 1 ≤ s.d.T := by rw [s.hT]; exact s.q.tg
  have hl : 160*s.d.T ≤ s.d.L^24 := by
    have h₀ : 160 ≤ s.d.L^2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a.hl 2)
    have h₁ := mul_le_mul h₀ a.T_le s.T_pos.le (sq_nonneg _)
    rw [←pow_succ] at h₁
    exact h₁.trans (pow_le_pow_right₀ s.d.L_ge (by decide))
  have hy' : ‖w.Dstar+Y‖ ≤ s.d.r := by
    have hb := (div_le_div_of_nonneg_left s.d.r_nn (by norm_num : (0:ℝ)<160)
      (show 160 ≤ s.d.L^24 by linarith only [ht,hl]))
    exact (norm_add_le _ _).trans (by linarith only [hy,hb,h22,s.d.r_nn])
  have hP := w.radial_change24 (-Y) s.q.bn a.rad ht hl a.h22.2.2
    (by rw [norm_neg]; exact hy) (show (0:ℝ) ≤ 1 by norm_num) le_rfl
  rw [one_smul,sub_neg_eq_add] at hP
  change _ ≤ 480*s.q.B*s.d.T/s.d.L^24 at hP
  exact (shifted_one w h a.pos.le a.cp Y hy').trans
    (add_le_add (add_le_add (add_le_add le_rfl hP) le_rfl) le_rfl)

theorem pair (Y : Fin n → ℝ) (hy : ‖Y‖ ≤ s.d.r/s.d.L^24) :
    logGain w Y + logGain w (-Y) ≤ 3*(s.d.a*s.d.p)*sqLen Y +
      960*s.q.B*s.d.T/s.d.L^24 + error45 w Y + error45 w (-Y) := by
  have h₁ := a.side Y hy
  have h₂ := a.side (-Y) (by rw [norm_neg]; exact hy)
  have h₃ := Radial.phi_pair s w.Dstar Y 1
  have he : oriented s.d.test w.Dstar (-Y) = -oriented s.d.test w.Dstar Y := by
    simp [oriented,mul_neg,sum_neg_distrib]
  have hf : sqLen (-Y) = sqLen Y := by simp [sqLen]
  have eg : logSquare w (-Y) = logSquare w Y := by simp [logSquare,dotProduct_neg]
  have hh : Hline s.d.test w.Dstar Y 1 = logSquare w Y := by
    simp only [Hline,one_mul,logSquare,Move.g_eq]
    rfl
  rw [he,hf,← sub_eq_add_neg] at h₂
  rw [hh,one_smul] at h₃
  unfold error45
  rw [eg]
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem all_gain (Y : Fin n → ℝ) :
    logGain w Y ≤ 2*k*(51*N + sqLen Y/(N:ℝ)^30) := by
  have hp : 0 < (N:ℝ) := by linarith only [a.hN]
  have ht : 0 < (N:ℝ)^30 := by positivity
  calc
    _ ≤ ∑ _j : Fin k, 2*(51*N + sqLen Y/(N:ℝ)^30) := by
      refine sum_le_sum fun j _ => ?_
      have h := weights_between w a.pos.le a.cp a.cp' j
      have hc : (s.d.v j ⬝ᵥ Y)^2 ≤ sqLen Y :=
        (sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_of_le_one_left (sqLen_nonneg _) (a.unit j))
      refine (mul_le_mul_of_nonneg_left (le_abs_self _) (zero_le_one.trans h.1)).trans
        ((mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
      exact (log_shift_tangent _ _ s.d.eps_pos ht).trans
        (add_le_add (log_clip_scale a.hN a.eps) (div_le_div_of_nonneg_right hc ht.le))
    _ = _ := by simp; ring

end Local45
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §8 (45). Combining the deterministic radial and tail terms -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Matrix MeasureTheory ProbabilityTheory Real Slicing.RealMove
open Slicing.Paper.Clip Slicing.Paper.Radial
open Slicing.Body (law)
variable {N n k t : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    (w : Move s.data) {C d : ℝ}

namespace Local45
variable {w} (a : Local45 w)
include a

theorem absorb {p W : ℝ} (hp : p ≤ 1/(N:ℝ)^30) (hw : W ≤ N) :
    960*s.q.B*s.d.T/s.d.L^24 + p * (204*k*N) + 4*k*(W/(N:ℝ)^30) ≤
      2*(s.q.B/(L N)^20) := by
  have hℓ := s.d.L_ge
  have hL := zero_lt_one.trans_le hℓ
  have hm : 0 < (N:ℝ) := by linarith only [a.hN]
  have hM : 1 ≤ (N:ℝ) := by linarith only [a.hN]
  have hb := s.q.bn
  have h₀ : 960*s.d.T ≤ s.d.L^4 := by
    have h : 960 ≤ s.d.L^3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a.hl 3)
    exact (mul_le_mul h a.T_le s.T_pos.le (by positivity)).trans_eq (by ring)
  have h₁ : 960*s.q.B*s.d.T/s.d.L^24 ≤ s.q.B/s.d.L^20 := by
    rw [mul_right_comm,show s.d.L^24 = s.d.L^4*s.d.L^20 by ring]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hb)
      (by positivity : 0 ≤ s.d.L^4*s.d.L^20)).trans_eq (by field_simp)
  have h₂ : p * (204*k*N) + 4*k*(W/(N:ℝ)^30) ≤ 208/(N:ℝ)^28 := by
    have hk : (k:ℝ) ≤ N := Nat.cast_le.mpr a.hk
    have h₃ := mul_le_mul_of_nonneg_right hp (show 0 ≤ 204*(k:ℝ)*N by positivity)
    have h₄ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw
      (show 0 ≤ (N:ℝ)^30 by positivity)) (show 0 ≤ 4*(k:ℝ) by positivity)
    refine (add_le_add h₃ h₄).trans ?_
    field_simp
    linarith only [hk]
  have h₃ : 208/(N:ℝ)^28 ≤ s.q.B/s.d.L^20 := by
    have h₄ : 208 ≤ (N:ℝ)^7 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a.hN 7)
    have hLN : s.d.L ≤ (N:ℝ) := by rw [s.hL]; exact Real.log_le_self (by positivity)
    refine le_trans ?_ (div_le_div₀ hb a.budget (by positivity) (pow_le_pow_left₀ hL.le hLN 20))
    field_simp
    exact h₄
  rw [← s.hL]
  linarith only [h₂,h₃,h₁]

theorem trace_bound (V : Rows n t) (hv : ∀ i, (∑ l, V i l^2) ≤ (s.d.r/s.d.L^27)^2) :
    (cov V).trace ≤ (N:ℝ) := by
  have h₁ := one_le_pow₀ (n:=27) s.d.L_ge
  have h₂ : s.d.r/s.d.L^27 ≤ 1 := div_le_one_of_le₀
    (a.rad'.trans h₁) (zero_le_one.trans h₁)
  have h₃ : (s.d.r/s.d.L^27)^2 ≤ 1 :=
    pow_le_one₀ (div_nonneg a.rad.le (zero_le_one.trans h₁)) h₂
  calc
    _ ≤ ∑ _i : Fin n, (1:ℝ) := by
      rw [trace]
      refine sum_le_sum fun i _ => ?_
      simpa only [Matrix.diag_apply,cov,Matrix.of_apply,← sq] using (hv i).trans h₃
    _ = n := by simp
    _ ≤ (N:ℝ) := Nat.cast_le.mpr a.hn

end Local45
end Slicing.Paper.Correction.Dyadic
end
end
