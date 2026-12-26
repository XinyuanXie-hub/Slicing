module

public import Slicing.PaperLateSignJoint
public import Slicing.PaperEarlyNextFrame

@[expose] public section

/-! # §9.1. The threshold L^(-1.8) in the final failure tests -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {u : Signing s w r} {D A δ : ℝ}

namespace SignedFall

theorem seventh (ht : 100 ≤ T N) (hl : 1 ≤ L N) : T N^7 ≤ L N := by
  have hp : 0 < T N := by linarith only [ht]
  have hh : (Nat.factorial 12:ℝ) ≤ T N^5 :=
    (by norm_num [Nat.factorial] : (Nat.factorial 12:ℝ) ≤ 100^5).trans
      (pow_le_pow_left₀ (by norm_num) ht 5)
  have he := Real.pow_div_factorial_le_exp (T N) hp.le 12
  have hL : Real.exp (T N) = L N := Real.exp_log (zero_lt_one.trans_le hl)
  rw [hL] at he
  exact le_trans ((le_div_iff₀ (by positivity : 0 < (Nat.factorial 12:ℝ))).mpr
    ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ T N^7)).trans_eq (by ring))) he

theorem allowance (ht : 100 ≤ T N) (hl : 1 ≤ L N) :
    L N^(-9/5:ℝ)*T N^5*L N ≤ 1 := by
  have ht' : 1 ≤ T N := by linarith only [ht]
  have hL := zero_lt_one.trans_le hl
  have hc : T N^5 ≤ L N^((4:ℝ)/5) := by
    have hh := Real.rpow_le_rpow (by positivity) (seventh ht hl) (by norm_num : (0:ℝ) ≤ 4/5)
    rw [← Real.rpow_natCast_mul (zero_le_one.trans ht')] at hh
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le ht'
      (by norm_num : ((5:ℕ):ℝ) ≤ ↑(7:ℕ)*(4/5:ℝ))).trans hh
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity))
    hL.le).trans_eq ?_
  rw [← Real.rpow_add hL,show (-9/5:ℝ)+4/5 = -1 by norm_num,Real.rpow_neg_one,
    inv_mul_cancel₀ hL.ne']

theorem tolerance_late (ht : 100 ≤ T N) (hl : 1 ≤ L N) (hD : 1 < D)
    (hd : δ ≤ T N*L N^(-9/5:ℝ)) :
    δ*T N*T N^(varsigma N D)*L N ≤ 1 := by
  have ht' : 1 < T N := by linarith only [ht]
  have hp := zero_lt_one.trans ht'
  have hL := zero_lt_one.trans_le hl
  have hs : T N^(varsigma N D) ≤ T N := (Real.rpow_le_rpow_of_exponent_le ht'.le
    ((varsigma_bounds ht' hD).2.trans (by norm_num : (1:ℝ)/8 ≤ 1))).trans_eq (Real.rpow_one _)
  refine le_trans ?_ (allowance ht hl)
  apply mul_le_mul_of_nonneg_right _ hL.le
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hd hp.le) hs (by positivity) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht'.le (by decide : 3 ≤ 5)) (by positivity : 0 ≤ L N^(-9/5:ℝ)))

theorem theta_inv (P : Height.Params s.data) (hd : P.drad = 1)
    (ha : 1/L N ≤ s.d.a) (hA : P.α⁻¹ ≤ A) :
    P.θ⁻¹ ≤ A*L N*T N^2 := by
  have hl := zero_lt_one.trans_le s.q.hl
  have h := one_div_le_one_div_of_le (by positivity : 0 < 1/L N) ha
  rw [one_div_one_div,one_div] at h
  have hα := P.hα
  have hp := (by positivity : 0 < 1/L N).trans_le ha
  change (P.α*s.d.a/(s.d.T*P.drad)^2)⁻¹ ≤ _
  rw [s.hT,hd,mul_one,inv_div,mul_comm A,div_eq_inv_mul,_root_.mul_inv_rev]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h hA (by positivity) hl.le) (sq_nonneg _)

end SignedFall

namespace Signing

theorem fall_individual {j : Fin k} (hj : j ∈ u.falls)
    (he : s.d.ε = 1/(N:ℝ)^10) (hs : u.steep ⊆ r.X) :
    |s.target j/w.g j| ≤ 4/r.c₁*s.q.mStar := by
  obtain ⟨h₀,hfall⟩ := mem_filter.mp hj
  obtain ⟨ho,hx⟩ := mem_sdiff.mp h₀
  have hz : w.Z j < s.q.mStar := by
    refine lt_of_not_ge (fun h => hx (hs (mem_filter.mpr ?_)))
    exact ⟨mem_union_left _ ho,⟨mem_union_left _ ho,hfall.2⟩,h⟩
  have hh : r.c₁*s.target j ≤ |s.d.ell j| := (r.rows.ordinary_target ho).2
  have hscore : w.g j = s.d.ell j + s.d.v j ⬝ᵥ w.Dstar := w.g_eq j
  have hfall' : |w.g j| < |s.d.ell j|/2 := hfall.2
  have hu := abs_add_le (w.g j) (-(s.d.v j ⬝ᵥ w.Dstar))
  rw [hscore,add_neg_cancel_right,abs_neg,← hscore] at hu
  have hg := u.unmarked_pos hx
  have hN : 1 ≤ (N:ℝ) := by
    have hN : N ≠ 0 := by
      intro e
      have h := s.q.hl
      norm_num [e,L] at h
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hn := zero_lt_one.trans_le hN
  have he' : s.d.ε ≤ |w.g j| := by
    rw [he,← u.score_eq]
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hN (by decide : 3 ≤ 10))).trans (r.floor j hx)
  have hep := s.d.eps_pos
  have hroot : Real.sqrt ((w.g j)^2+s.d.ε^2) ≤ 2*|w.g j| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_abs]
    have hh' := pow_le_pow_left₀ hep.le he' 2
    rw [sq_abs] at hh'
    linarith only [hh',sq_nonneg (w.g j)]
  change |s.d.v j ⬝ᵥ w.Dstar| / Real.sqrt ((w.g j)^2+s.d.ε^2) < s.q.mStar at hz
  have hZ := ((div_lt_iff₀ (by positivity)).mp hz).le.trans
    (mul_le_mul_of_nonneg_left hroot (zero_le_one.trans s.q.star_ge))
  rw [abs_div,abs_of_pos (u.fall_target hj),div_le_iff₀ hg,div_mul_eq_mul_div,
    div_mul_eq_mul_div,le_div_iff₀ r.rows.constants.1]
  linarith only [hh,hfall',hu,hZ]

theorem fall_small (he : s.d.ε = 1/(N:ℝ)^10) (hs : u.steep ⊆ r.X)
    (hc : 4/r.c₁ ≤ T N) (hd : δ ≤ T N*L N^(-9/5:ℝ)) (j : Fin k) (hj : j ∈ u.falls) :
    δ*|s.target j/w.g j| ≤ 1/100 := by
  have hp := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have hm : s.q.mStar ≤ L N*T N^2 := by
    have h := mul_le_mul_of_nonneg_right s.q.hm' (by positivity : 0 ≤ L N*T N)
    rw [Groups.mStar]
    split
    · have hg := mul_le_mul_of_nonneg_left s.q.hcube hp.le
      refine (mul_le_mul_of_nonneg_right s.q.hm' (by positivity : 0 ≤ T N^4)).trans ?_
      linarith only [mul_le_mul_of_nonneg_left hg hp.le]
    exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))
  have he' := (fall_individual hj he hs).trans
    (mul_le_mul hc hm (zero_le_one.trans s.q.star_ge) hp.le)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100)]
  exact (mul_le_mul (mul_le_mul hd he' (abs_nonneg _) (by positivity))
    s.q.ht (by norm_num) (by positivity)).trans
    (le_trans (le_of_eq (by ring)) (SignedFall.allowance s.q.ht s.q.hl))

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §9, pages 21–22. Reserved signing conditional on the chosen coordinates

The finite coupling in Joint.lemma3 proves the two concentration bounds
and the image estimate with L^128. Its covariance bound is 20750 I,
where the Brownian construction in Lemma 3 gives 2 I. We keep 20750
explicit in each use below. The restriction to the reserved columns is
essential, since the second image term counts only reserved coordinates.
-/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset Slicing.Manuscript
variable {n k : ℕ} {G₀ G₁ : Matrix (Fin k) (Fin n) ℝ}
  {L V C a s : ℝ} {x : Fin n → ℝ}

def index (R : Finset (Fin n)) (j : Fin R.card) : Fin n := (R.equivFin.symm j).val

theorem index_mem (R : Finset (Fin n)) (j : Fin R.card) : index R j ∈ R :=
  (R.equivFin.symm j).property

theorem sum_index (R : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ j, f (index R j)) = ∑ i ∈ R, f i :=
  (Equiv.sum_comp R.equivFin.symm (fun i => f i.val)).trans (sum_coe_sort R f)

def restrict (R : Finset (Fin n)) (G : Matrix (Fin k) (Fin n) ℝ) :
    Matrix (Fin k) (Fin R.card) ℝ := G.submatrix id (index R)

def signs (R : Finset (Fin n)) (u : Vertex R.card) : Vertex n :=
  fun i => if hi : i ∈ R then u (R.equivFin ⟨i,hi⟩) else false

def error (R : Finset (Fin n)) (x : Fin n → ℝ) (u : Vertex R.card) : Fin n → ℝ :=
  fun i => if i ∈ R then point (signs R u) i - x i else 0

theorem signs_index (R : Finset (Fin n)) (u : Vertex R.card) (j : Fin R.card) :
    point (signs R u) (index R j) = point u j := by
  simp [point,signs,index]

theorem dot_error (R : Finset (Fin n)) (x v : Fin n → ℝ) (u : Vertex R.card) :
    v ⬝ᵥ error R x u = (v ∘ index R) ⬝ᵥ (point u - (x ∘ index R)) := by
  rw [dotProduct,← sum_subset (subset_univ R) (fun i _ hi => by simp [error,hi]),
    ← sum_index]
  exact sum_congr rfl fun i _ => by simp [error,index_mem,signs_index]

theorem mul_error (R : Finset (Fin n)) (G : Matrix (Fin k) (Fin n) ℝ)
    (x : Fin n → ℝ) (u : Vertex R.card) :
    G *ᵥ error R x u = restrict R G *ᵥ (point u - (x ∘ index R)) :=
  funext fun j => dot_error R x (G.row j) u

abbrev Law (R : Finset (Fin n)) (G : Matrix (Fin k) (Fin n) ℝ)
    (x : Fin n → ℝ) (L V : ℝ) :=
  Joint.Reserved (restrict R G) (x ∘ index R) (1/L^60) (1/L^20)
    (60000*V/L^162 + 4*R.card/L^14)

variable {R : Finset (Fin n)}

theorem law_exists (hL : 2 ≤ L) (hn : Real.log ((n:ℝ)+1) ≤ 2*L)
    (hx : ∀ i ∈ R, |x i| ≤ 1/2)
    (hr : (G₁.rank:ℝ) ≤ V/L^290) (hc : ∀ i ∈ R, (∑ j, (G₁ j i)^2) ≤ L^6) :
    Nonempty (Law R G₁ x L V) := by
  have hp : 0 < L := by linarith
  have hm : Real.log ((R.card:ℝ)+1) ≤ 2*L :=
    (Real.log_le_log (by positivity)
      (add_le_add (Nat.cast_le.mpr (by simpa using card_le_univ R)) le_rfl)).trans hn
  have hcol (i) : (∑ j, (restrict R G₁ j i)^2) ≤ (L^3)^2 :=
    (hc _ (index_mem R i)).trans_eq (by ring)
  obtain ⟨W⟩ := Joint.lemma3 (restrict R G₁) (x ∘ index R)
    (fun i => hx _ (index_mem R i)) hL hm hcol
  have hr' : ((restrict R G₁).rank:ℝ) ≤ V/L^290 :=
    (Nat.cast_le.mpr (rank_submatrix_le G₁ id (index R))).trans hr
  exact ⟨⟨W.law,W.pos,W.total,W.mean,W.var,W.image.trans
    (add_le_add ((mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ 60000*L^128)).trans_eq
      (by field_simp)) le_rfl),W.near,W.small⟩⟩

theorem law_of_columns (h : Fall.Columns G₀ G₁ L a C V s)
    (hL : 2 ≤ L) (hn : Real.log ((n:ℝ)+1) ≤ 2*L) (hx : ∀ i ∈ R, |x i| ≤ 1/2) :
    Nonempty (Law R G₁ x L V) :=
  law_exists hL hn hx h.rank (fun i _ => h.large i)

variable (W : Law R G₁ x L V)

theorem centered (i : Fin n) :
    (∑ u, W.law u * error R x u i) = 0 := by
  by_cases hi : i ∈ R
  · simpa [error,hi,point,signs,index] using W.mean (R.equivFin ⟨i,hi⟩)
  · simp [error,hi]

theorem variance (v : Fin n → ℝ) :
    (∑ u, W.law u * (v ⬝ᵥ error R x u)^2) ≤ 20750 * ∑ i ∈ R, (v i)^2 := by
  simp_rw [dot_error]
  exact (W.var (v ∘ index R)).trans_eq
    (congrArg (fun r : ℝ => 20750*r) (sum_index R (fun i => (v i)^2)))

theorem image :
    (∑ u, W.law u * ∑ j, (G₁ *ᵥ error R x u) j ^ 2) ≤
      60000*V/L^162 + 4*R.card/L^14 := by
  simp_rw [mul_error]
  exact W.image

theorem frame {ι : Type*} [Fintype ι] (T : ι → Fin n → ℝ) {b : ℝ}
    (hb : ∀ i ∈ R, (∑ j, (T j i)^2) ≤ b) :
    (∑ u, W.law u * ∑ j, (T j ⬝ᵥ error R x u)^2) ≤ 20750*R.card*b := by
  simp_rw [dot_error]
  exact Fall.frame_test W (fun j => T j ∘ index R) (fun i => hb _ (index_mem R i))

theorem small_image (h : Fall.Columns G₀ G₁ L a C V s) :
    (∑ u, W.law u * ∑ j, (G₀ *ᵥ error R x u) j ^ 2) ≤ 20750*R.card*(6*C/s) :=
  frame W G₀.row (fun i _ => h.small i)

theorem signed (h : Fall.Columns G₀ G₁ L a C V s) :
    (∑ u, W.law u * (∑ j, (G₀ *ᵥ error R x u) j)^2) ≤
      20750*R.card*((2+68*C)*Real.log L*a)^2 := by
  simp_rw [mul_error]
  exact Fall.signed_test W (restrict R G₀) (fun i => h.signed (index R i))

end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9.1. Moment and interval tests conditional on the reserved set -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset Slicing.Manuscript
variable {n k l : ℕ} {G₀ G₁ : Matrix (Fin k) (Fin n) ℝ}
  {L V C a s : ℝ} {x : Fin n → ℝ} {R : Finset (Fin n)}

def radiusBound (L H : ℝ) := 8*H + 6/L^10 + 1/L^20 + 83000/L^40

def mass (R : Finset (Fin n)) (a : Fin n → ℝ) (d : ℝ) :=
  ∑ i ∈ R, min (d^2) ((a i)^2)

theorem mass_nn (R : Finset (Fin n)) (a : Fin n → ℝ) (d : ℝ) : 0 ≤ mass R a d :=
  sum_nonneg fun _ _ => le_min (sq_nonneg _) (sq_nonneg _)

theorem mass_mono {S : Finset (Fin n)} (h : R ⊆ S) (a : Fin n → ℝ) (d : ℝ) :
    mass R a d ≤ mass S a d :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => le_min (sq_nonneg _) (sq_nonneg _))

variable (W : Law R G₁ x L V)

/-- The translate is unrestricted, so every value of the signs
on the complement can be treated separately. -/
theorem interval (hx : ∀ i ∈ R, |x i| ≤ 1/2) (hL : 2 ≤ L)
    (v : Fin n → ℝ) (b : ℝ) {d H : ℝ}
    (hd : 0 < d) (hH : 0 ≤ H) (hH' : H ≤ 1) (hmass : d^2 ≤ H^2 * mass R v d) :
    (∑ u, W.law u * (if |(∑ i ∈ R, v i * point (signs R u) i) - b| < d/L^40
      then (1:ℝ) else 0)) ≤ radiusBound L H := by
  have he : Joint.energy (v ∘ index R) d = mass R v d := by
    simp only [Joint.energy,Function.comp_apply,Joint.cap_sq hd]
    exact sum_index R (fun i => min (d^2) ((v i)^2))
  have hs (u) : (∑ i ∈ R, v i * point (signs R u) i) - b =
      score (v ∘ index R) b (point u) := by
    rw [← sum_index]
    simp only [score,Function.comp_apply,signs_index]
  simp_rw [hs]
  exact Joint.manuscript_interval W (fun i => hx _ (index_mem R i)) hL _ _ hd hH hH'
    (by rw [he]; exact hmass)

def missed (R : Finset (Fin n)) (L : ℝ) (F : Finset (Fin l))
    (v : Fin l → Fin n → ℝ) (b d : Fin l → ℝ) (u : Vertex R.card) :=
  F.filter (fun j => |(∑ i ∈ R, v j i * point (signs R u) i) - b j| < d j/L^40)

theorem missed_mean (hx : ∀ i ∈ R, |x i| ≤ 1/2) (hL : 2 ≤ L)
    (F : Finset (Fin l)) (v : Fin l → Fin n → ℝ) (b d : Fin l → ℝ)
    {H : ℝ} (hH : 0 ≤ H) (hH' : H ≤ 1) (hd : ∀ j ∈ F, 0 < d j)
    (hmass : ∀ j ∈ F, (d j)^2 ≤ H^2 * mass R (v j) (d j)) :
    (∑ u, W.law u * (missed R L F v b d u).card) ≤ F.card * radiusBound L H := by
  have hm := sum_le_sum fun j hj =>
    interval W hx hL (v j) (b j) (hd j hj) hH hH' (hmass j hj)
  rw [sum_const,nsmul_eq_mul,sum_comm] at hm
  apply le_trans _ hm
  exact sum_le_sum fun u _ => by rw [← mul_sum]; simp [missed]

/-- For (53), the four lists are c/u on recent rows, c/Wo on old rows,
c/(η√(1/L+d̄)) on B, and the terminal residuals divided by d* on D.
Rows missing from one of the lists have zero coefficients there. -/
def quad53 (R : Finset (Fin n)) (x : Fin n → ℝ) (T : Fin 4 → Fin l → Fin n → ℝ)
    (u : Vertex R.card) := ∑ r, ∑ j, (T r j ⬝ᵥ error R x u)^2

theorem eq53 (T : Fin 4 → Fin l → Fin n → ℝ)
    (hc : ∀ r, ∀ i ∈ R, (∑ j, (T r j i)^2) ≤ 1) :
    (∑ u, W.law u * quad53 R x T u) ≤ 83000*R.card := by
  have hh := sum_le_sum (s:=univ) fun r _ => frame W (T r) (hc r)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_comm] at hh
  simp only [← mul_sum] at hh
  exact hh.trans_eq (by push_cast; ring)

def bad (R : Finset (Fin n)) (x : Fin n → ℝ) (T : Fin l → Fin n → ℝ)
    (u : Vertex R.card) := univ.filter (fun j => 1/2 < |T j ⬝ᵥ error R x u|)

theorem bad_mean (T : Fin l → Fin n → ℝ) {w : ℝ}
    (hc : ∀ i ∈ R, (∑ j, (T j i)^2) ≤ w^2) :
    (∑ u, W.law u * (bad R x T u).card) ≤ 83000*R.card*w^2 := by
  have hb (u) : ((bad R x T u).card:ℝ) ≤ 4*∑ j, (T j ⬝ᵥ error R x u)^2 := by
    have hh (j) (hj : j ∈ bad R x T u) : (1:ℝ) ≤ 4*(T j ⬝ᵥ error R x u)^2 := by
      have ht := (mem_filter.mp hj).2
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) ht.le 2,
        sq_abs (T j ⬝ᵥ error R x u)]
    have he := (sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => by positivity))
    simpa only [sum_const,nsmul_eq_mul,mul_one,← mul_sum] using he
  apply (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hb u) (W.pos u)).trans
  simp_rw [mul_left_comm (W.law _) 4,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (frame W T hc) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9. The first l₀ entries and the division of the remaining coordinates -/
noncomputable section
namespace Slicing.Paper.Reserved
open Finset Slicing.Manuscript
variable {n k l₀ : ℕ} {J : Finset (Fin n)} {H : Finset (Fin k)}
  {v : Fin k → Fin n → ℝ} {d : Fin k → ℝ} {δ σ : ℝ}

/-- One of the disjoint blocks survives removal of fewer than l₀ coordinates. -/
theorem residual {a : Fin n → ℝ} {b κ : ℝ} (h : Marks.Blocks a J l₀ κ b)
    {S : Finset (Fin n)} (hs : S.card < l₀) :
    b^2 ≤ 4*κ^2 * ∑ i ∈ J \ S, (a i)^2 := by
  obtain ⟨U,s,hsub,hdis,hpos,hb,hdec,hlo,_⟩ := h
  have he : ∃ i < l₀, Disjoint (U i) S := by
    by_contra! ht
    choose r hr hr' using fun i : Fin l₀ => not_disjoint_iff.mp (ht i i.isLt)
    have hinj : Function.Injective r := by
      intro i j he
      by_contra hne
      have hd := hdis i i.isLt j j.isLt (fun hh => hne (Fin.ext hh))
      exact disjoint_left.mp hd (hr i) (he.symm ▸ hr j)
    have hcard := card_le_card (show univ.image r ⊆ S by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact hr' i)
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] at hcard
    exact hs.not_ge hcard
  obtain ⟨i,hi,hu⟩ := he
  have hlast : s (l₀-1) ≤ s i := by
    have hd := hdec i (l₀-1-i) (by omega)
    rw [show i+(l₀-1-i) = l₀-1 by omega] at hd
    exact hd.trans (div_le_self (hpos i hi).le (one_le_pow₀ (by norm_num)))
  have hu' : U i ⊆ J \ S := fun j hj =>
    mem_sdiff.mpr ⟨hsub i hi hj,disjoint_left.mp hu hj⟩
  have hsum : (∑ j ∈ U i, (a j)^2) ≤ ∑ j ∈ J \ S, (a j)^2 :=
    sum_le_sum_of_subset_of_nonneg hu' (fun _ _ _ => sq_nonneg _)
  have hm : (s (l₀-1))^2 ≤ 4 * ∑ j ∈ J \ S, (a j)^2 := by
    linarith only [hlo i hi,hsum,sq_nonneg (s i),
      pow_le_pow_left₀ (hpos (l₀-1) (by omega)).le hlast 2]
  rw [hb i hi,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg κ)]

structure First (J : Finset (Fin n)) (H : Finset (Fin k)) (v : Fin k → Fin n → ℝ)
    (d : Fin k → ℝ) (l₀ : ℕ) (δ σ : ℝ) where
  entries : Fin k → Finset (Fin n)
  positive : ∀ j ∈ H, 0 < d j
  sub : ∀ j ∈ H, entries j ⊆ J
  count : ∀ j ∈ H, (entries j).card ≤ l₀
  large : ∀ j ∈ H, ∀ i ∈ entries j, d j ≤ |v j i|
  small : ∀ j ∈ H, (entries j).card < l₀ → ∀ i ∈ J \ entries j, |v j i| < d j
  remaining : ∀ j ∈ H, (entries j).card < l₀ →
    (d j)^2 ≤ 4*(δ*σ)^2 * ∑ i ∈ J \ entries j, (v j i)^2

theorem first_exists (hd : ∀ j ∈ H, 0 < d j)
    (hb : ∀ j ∈ H, Marks.Blocks (v j) J l₀ (δ*σ) (d j)) :
    Nonempty (First J H v d l₀ δ σ) := by
  let L (j) := J.filter fun i => d j ≤ |v j i|
  choose R hR hc using fun j => exists_subset_card_eq (min_le_right l₀ (L j).card)
  refine ⟨⟨R,hd,fun j _ => (hR j).trans (filter_subset _ _),
    fun j _ => (hc j).trans_le (min_le_left _ _),
    fun j _ i hi => (mem_filter.mp (hR j hi)).2,?_,
    fun j hj hh => residual (hb j hj) hh⟩⟩
  intro j _ hh i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hlt : (L j).card < l₀ := by rw [hc] at hh; omega
  have he := eq_of_subset_of_card_le (hR j) ((hc j).trans (min_eq_right hlt.le)).symm.le
  exact lt_of_not_ge fun hz => hn (he.symm ▸ (mem_filter.mpr ⟨hi,hz⟩ : i ∈ L j))

namespace First
variable (t : First J H v d l₀ δ σ)

def R₀ := H.biUnion t.entries
def D₀ := H.filter fun j => (t.entries j).card < l₀
def m2 (j : Fin k) := ∑ i ∈ J \ t.entries j, (v j i)^2
def column (i : Fin n) := ∑ j ∈ t.D₀, (v j i)^2 / t.m2 j
def J₁ (κ : ℝ) := (J \ t.R₀).filter fun i => κ^2 * σ^2 < t.column i
def J₂ (κ : ℝ) := J \ (t.R₀ ∪ t.J₁ κ)

theorem sub_R₀ : t.R₀ ⊆ J := biUnion_subset.mpr t.sub

theorem card_R₀ : t.R₀.card ≤ H.card*l₀ := card_biUnion_le_card_mul H t.entries l₀ t.count

theorem pos_m2 {j} (hj : j ∈ t.D₀) : 0 < t.m2 j := by
  obtain ⟨h,h'⟩ := mem_filter.mp hj
  exact pos_of_mul_pos_right ((sq_pos_of_pos (t.positive j h)).trans_le (t.remaining j h h'))
    (by positivity)

theorem sub_J₁ (κ : ℝ) : t.J₁ κ ⊆ J := (filter_subset _ _).trans sdiff_subset

theorem small_J₂ {κ i} (hi : i ∈ t.J₂ κ) : t.column i ≤ κ^2 * σ^2 := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  exact le_of_not_gt fun h => hn (mem_union_right _ (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨hi,fun he => hn (mem_union_left _ he)⟩,h⟩))

theorem card_J₁ (κ : ℝ) : κ^2 * σ^2 * (t.J₁ κ).card ≤ (H.card:ℝ) := by
  have he (j) (hj : j ∈ t.D₀) : (∑ i ∈ t.J₁ κ, (v j i)^2 / t.m2 j) ≤ 1 := by
    have hs : t.J₁ κ ⊆ J \ t.entries j := by
      intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp (mem_filter.mp hi).1
      exact mem_sdiff.mpr ⟨hi,fun hh => hn (mem_biUnion.mpr
        ⟨j,(mem_filter.mp hj).1,hh⟩)⟩
    rw [← sum_div,div_le_one (t.pos_m2 hj)]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  have hm := sum_le_sum he
  rw [sum_comm,sum_const,nsmul_eq_mul,mul_one] at hm
  have hu := sum_le_sum (s:=t.J₁ κ) fun _ hi => (mem_filter.mp hi).2.le
  rw [sum_const,nsmul_eq_mul,mul_comm] at hu
  exact hu.trans (hm.trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))))

end First
end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9.1. One signing satisfying the bounds for the same excluded rows -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset Slicing.Manuscript

/-- A bound zero is allowed, e.g. when the reserved set is empty or
the columns of G₀ sum to zero. -/
theorem test_outcome {Ω ι : Type*} [Fintype Ω] [Fintype ι] (P : Ω → ℝ)
    (hP : ∀ w, 0 ≤ P w) (ht : ∑ w, P w = 1) (F : ι → Ω → ℝ) (b : ι → ℝ)
    (hn : ∀ i w, 0 ≤ F i w) (he : ∀ i, ∑ w, P w * F i w ≤ b i) :
    ∃ w, 0 < P w ∧ ∀ i, F i w ≤ (Fintype.card ι:ℝ)*b i := by
  let f (w) := ∑ i, F i w / b i
  have hb (i) : 0 ≤ b i := (sum_nonneg fun w _ => mul_nonneg (hP w) (hn i w)).trans (he i)
  have hf : ∑ w, P w * f w ≤ (Fintype.card ι:ℝ) := by
    simp only [f,mul_sum,← mul_div_assoc]
    rw [sum_comm]
    have hi (i) : (∑ w, P w * F i w / b i) ≤ 1 := by
      rw [← sum_div]
      rcases (hb i).eq_or_lt with h | h
      · simp [← h]
      · exact (div_le_one h).mpr (he i)
    simpa using sum_le_sum (s:=univ) fun i _ => hi i
  have hw : ∃ w, 0 < P w := by
    by_contra! h
    have hsum := sum_le_sum (s:=univ) fun w _ => h w
    rw [ht,sum_const_zero] at hsum
    norm_num at hsum
  have hv : ∃ w, 0 < P w ∧ f w ≤ Fintype.card ι := by
    by_contra! h
    obtain ⟨v,hv⟩ := hw
    have hh (w) (_ : w ∈ (univ : Finset Ω)) :
        P w * (Fintype.card ι:ℝ) ≤ P w * f w := by
      rcases (hP w).eq_or_lt with hz | hp
      · rw [← hz,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (h w hp).le hp.le
    have hl := sum_lt_sum hh ⟨v,mem_univ _,mul_lt_mul_of_pos_left (h v hv) hv⟩
    rw [← sum_mul,ht,one_mul] at hl
    exact hl.not_ge hf
  obtain ⟨v,hp,hv⟩ := hv
  refine ⟨v,hp,fun i => ?_⟩
  rcases (hb i).eq_or_lt with hz | h
  · rw [← hz,mul_zero]
    apply le_of_mul_le_mul_left _ hp
    rw [mul_zero]
    exact (single_le_sum (f:=fun w => P w * F i w)
      (fun w _ => mul_nonneg (hP w) (hn i w)) (mem_univ v)).trans ((he i).trans_eq hz.symm)
  · exact (div_le_iff₀ h).mp
      ((single_le_sum (f:=fun j => F j v/b j) (fun j _ => div_nonneg (hn j v) (hb j))
        (mem_univ i)).trans hv)

variable {n k l m : ℕ} {G₀ G₁ : Matrix (Fin k) (Fin n) ℝ}
  {L V C a s : ℝ} {x : Fin n → ℝ} {R : Finset (Fin n)}

structure Bounds (G₀ G₁ : Matrix (Fin k) (Fin n) ℝ) (R : Finset (Fin n))
    (x : Fin n → ℝ) (L a C V s : ℝ) (T : Fin 4 → Fin l → Fin n → ℝ)
    (u : Vertex R.card) : Prop where
  normalized : quad53 R x T u ≤ 5 * (83000*R.card)
  large : (∑ j, (G₁ *ᵥ error R x u) j ^ 2) ≤ 5 * (60000*V/L^162 + 4*R.card/L^14)
  small : (∑ j, (G₀ *ᵥ error R x u) j ^ 2) ≤ 5 * (20750*R.card*(6*C/s))
  signed : (∑ j, (G₀ *ᵥ error R x u) j)^2 ≤ 5 * (20750*R.card*((2+68*C)*Real.log L*a)^2)

theorem simultaneous (W : Law R G₁ x L V) (h : Fall.Columns G₀ G₁ L a C V s)
    (T : Fin 4 → Fin l → Fin n → ℝ) (hc : ∀ r, ∀ i ∈ R, (∑ j, (T r j i)^2) ≤ 1)
    (F : Vertex R.card → ℝ) {b : ℝ} (hn : ∀ u, 0 ≤ F u) (he : ∑ u, W.law u * F u ≤ b) :
    ∃ u, 0 < W.law u ∧ F u ≤ 5*b ∧ Bounds G₀ G₁ R x L a C V s T u := by
  let f : Fin 5 → Vertex R.card → ℝ := ![F, quad53 R x T,
    (fun u => ∑ j, (G₁ *ᵥ error R x u) j ^ 2),
    (fun u => ∑ j, (G₀ *ᵥ error R x u) j ^ 2),
    (fun u => (∑ j, (G₀ *ᵥ error R x u) j)^2)]
  let g : Fin 5 → ℝ := ![b, 83000*R.card, 60000*V/L^162 + 4*R.card/L^14,
    20750*R.card*(6*C/s), 20750*R.card*((2+68*C)*Real.log L*a)^2]
  have hnn (i) (u) : 0 ≤ f i u := by
    fin_cases i
    · exact hn u
    · change 0 ≤ ∑ r, ∑ j, (T r j ⬝ᵥ error R x u)^2
      positivity
    · change 0 ≤ ∑ j, (G₁ *ᵥ error R x u) j ^ 2
      positivity
    · change 0 ≤ ∑ j, (G₀ *ᵥ error R x u) j ^ 2
      positivity
    · exact sq_nonneg _
  have hle (i) : ∑ u, W.law u * f i u ≤ g i := by
    fin_cases i
    · exact he
    · exact eq53 W T hc
    · exact image W
    · exact small_image W h
    · exact signed W h
  obtain ⟨u,hp,hu⟩ := test_outcome W.law W.pos W.total f g hnn hle
  rw [Fintype.card_fin] at hu
  push_cast at hu
  exact ⟨u,hp,hu 0,hu 1,hu 2,hu 3,hu 4⟩

/-- The common choice controls the interval failures (stopped marks),
the failures for unmarked exceptions, (53), and both pieces of the fall matrix. -/
theorem late (h : Fall.Columns G₀ G₁ L a C V s) (hL : 2 ≤ L)
    (hn : Real.log ((n:ℝ)+1) ≤ 2*L) (hx : ∀ i ∈ R, |x i| ≤ 1/2)
    (T : Fin 4 → Fin l → Fin n → ℝ) (hc : ∀ r, ∀ i ∈ R, (∑ j, (T r j i)^2) ≤ 1)
    (F : Finset (Fin m)) (v : Fin m → Fin n → ℝ) (b d : Fin m → ℝ)
    {H : ℝ} (hH : 0 ≤ H) (hH' : H ≤ 1) (hd : ∀ j ∈ F, 0 < d j)
    (hmass : ∀ j ∈ F, (d j)^2 ≤ H^2 * mass R (v j) (d j))
    (E : Fin m → Fin n → ℝ) {w : ℝ} (hE : ∀ i ∈ R, (∑ j, (E j i)^2) ≤ w^2) :
    ∃ u, ((missed R L F v b d u).card:ℝ) + (bad R x E u).card ≤
        5 * (F.card * radiusBound L H + 83000*R.card*w^2) ∧
      Bounds G₀ G₁ R x L a C V s T u := by
  obtain ⟨W⟩ := law_of_columns h hL hn hx
  have he := add_le_add (missed_mean W hx hL F v b d hH hH' hd hmass) (bad_mean W E hE)
  rw [← sum_add_distrib] at he
  simp_rw [← mul_add] at he
  obtain ⟨u,_,hu,hb⟩ := simultaneous W h T hc
    (fun u => ((missed R L F v b d u).card:ℝ) + (bad R x E u).card)
    (fun _ => by positivity) he
  exact ⟨u,hu,hb⟩

end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9. Sampling the high columns and the stopped rows not assigned to the Gaussian -/
noncomputable section
namespace Slicing.Paper.Reserved
open Finset Slicing.Manuscript
variable {n k l₀ : ℕ} {J : Finset (Fin n)} {H : Finset (Fin k)}
  {v : Fin k → Fin n → ℝ} {d : Fin k → ℝ} {δ σ κ : ℝ}

def coeff (l₀ : ℕ) (δ : ℝ) := max (1 / Real.sqrt (l₀:ℝ)) (6*δ)

theorem coeff_nn (l₀ : ℕ) (δ : ℝ) : 0 ≤ coeff l₀ δ :=
  (show (0:ℝ) ≤ 1 / Real.sqrt (l₀:ℝ) by positivity).trans (le_max_left _ _)

theorem coeff_le (hl : 0 < l₀) (hδ : δ ≤ 1/6) : coeff l₀ δ ≤ 1 := by
  have hh : 1 ≤ (l₀:ℝ) := by exact_mod_cast hl
  exact max_le ((div_le_one (Real.sqrt_pos.mpr (zero_lt_one.trans_le hh))).mpr
    (Real.one_le_sqrt.mpr hh)) (by linarith)

namespace First
variable (t : First J H v d l₀ δ σ)

/-- The cases of D₀ with half or more of the remaining mass on J₂. -/
def gaussian (κ : ℝ) :=
  t.D₀.filter fun j => t.m2 j ≤ 2*(∑ i ∈ t.J₂ κ, (v j i)^2)

def thin (κ : ℝ) (R : Finset (Fin n)) :=
  (t.D₀ \ t.gaussian κ).filter fun j => 8*(2*δ)^2*mass R (v j) (d j) < (d j)^2

def good (κ : ℝ) (R : Finset (Fin n)) :=
  (H \ t.gaussian κ) \ t.thin κ R

theorem sub_good (κ : ℝ) (R : Finset (Fin n)) : t.good κ R ⊆ H :=
  sdiff_subset.trans sdiff_subset

theorem cover (κ : ℝ) (R : Finset (Fin n)) :
    H ⊆ t.good κ R ∪ t.thin κ R ∪ t.gaussian κ := by
  intro j hj
  simp only [good,mem_union,mem_sdiff]
  tauto

theorem mass_good (hl : 0 < l₀) (hδ : 0 < δ) {R : Finset (Fin n)} (hR : t.R₀ ⊆ R)
    {j : Fin k} (hj : j ∈ t.good κ R) :
    (d j)^2 ≤ (coeff l₀ δ)^2 * mass R (v j) (d j) := by
  obtain ⟨hj,ht⟩ := mem_sdiff.mp hj
  obtain ⟨hj,hg⟩ := mem_sdiff.mp hj
  by_cases h : (t.entries j).card < l₀
  · have ht' : (d j)^2 ≤ 8*(2*δ)^2*mass R (v j) (d j) := le_of_not_gt fun he =>
      ht (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj,h⟩,hg⟩,he⟩)
    refine ht'.trans (mul_le_mul_of_nonneg_right ?_ (mass_nn _ _ _))
    have hle : 6*δ ≤ coeff l₀ δ := le_max_right _ _
    linarith only [pow_le_pow_left₀ (by positivity) hle 2,sq_nonneg δ]
  · have hs : t.entries j ⊆ R := (subset_biUnion_of_mem t.entries hj).trans hR
    have he : (l₀:ℝ)*(d j)^2 ≤ mass R (v j) (d j) := by
      refine le_trans ?_ (mass_mono hs (v j) (d j))
      rw [← congrArg (Nat.cast : ℕ → ℝ) ((t.count j hj).antisymm (le_of_not_gt h))]
      calc
        _ = ∑ _i ∈ t.entries j, (d j)^2 := by simp
        _ ≤ _ := sum_le_sum fun i hi => le_min le_rfl
          (sq_le_sq.mpr ((abs_of_pos (t.positive j hj)).le.trans (t.large j hj i hi)))
    have hl' : 0 < (l₀:ℝ) := by exact_mod_cast hl
    calc
      _ = (1 / Real.sqrt (l₀:ℝ))^2 * ((l₀:ℝ)*(d j)^2) := by
        rw [div_pow,one_pow,Real.sq_sqrt hl'.le]; field_simp
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2)
        he (by positivity) (sq_nonneg _)

/-- The sampling is restricted to J₁. Including R₀ in the sample is immaterial. -/
def sample (κ : ℝ) (z : Vertex n) := extraReserve t.R₀ (t.J₁ κ) z

theorem sample_union (κ : ℝ) (z : Vertex n) :
    extraReserve t.R₀ (t.R₀ ∪ t.J₁ κ) z = t.sample κ z := by
  ext i
  simp only [sample,extraReserve,mem_union,mem_filter]
  tauto

theorem mean_card (hκ : 0 < κ) (hσ : σ^2 ≤ 1) :
    (∑ z, reserveLaw (σ^2) z * ((t.sample κ z).card:ℝ)) ≤
      ((l₀:ℝ) + 1/κ^2)*H.card := by
  have hr : (t.R₀.card:ℝ) ≤ (H.card:ℝ)*l₀ := by exact_mod_cast t.card_R₀
  have hh : σ^2 * (t.J₁ κ).card ≤ 1/κ^2 * H.card := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact (show σ^2 * (t.J₁ κ).card * κ^2 = κ^2 * σ^2 * (t.J₁ κ).card by ring).trans_le
      (t.card_J₁ κ)
  exact (reserve_card t.R₀ (t.J₁ κ) (sq_nonneg _) hσ).trans
    ((add_le_add hr hh).trans_eq (by ring))

theorem mass_remaining {j} (hj : j ∈ t.D₀ \ t.gaussian κ) :
    (d j)^2 ≤ 4*(2*δ)^2*σ^2 * mass (t.R₀ ∪ t.J₁ κ) (v j) (d j) := by
  obtain ⟨hD,hn⟩ := mem_sdiff.mp hj
  have hh : 2*(∑ i ∈ t.J₂ κ, (v j i)^2) < t.m2 j :=
    lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hD,h⟩)
  obtain ⟨hj,hl⟩ := mem_filter.mp hD
  have hs : t.J₂ κ ⊆ J \ t.entries j := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hi,fun he =>
      hn (mem_union_left _ (mem_biUnion.mpr ⟨j,hj,he⟩))⟩
  let K := (J \ t.entries j) \ t.J₂ κ
  have hk : K ⊆ t.R₀ ∪ t.J₁ κ := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact of_not_not fun h => hn (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  have hm : (∑ i ∈ K, (v j i)^2) ≤ mass (t.R₀ ∪ t.J₁ κ) (v j) (d j) := by
    refine le_trans ?_ (mass_mono hk _ _)
    exact sum_le_sum fun i hi => le_min (sq_le_sq.mpr
      ((t.small j hj hl i (mem_sdiff.mp hi).1).le.trans (le_abs_self _))) le_rfl
  have hpart : (∑ i ∈ K, (v j i)^2) + (∑ i ∈ t.J₂ κ, (v j i)^2) = t.m2 j :=
    sum_sdiff hs
  have hpos : 0 ≤ t.m2 j := (t.pos_m2 (mem_filter.mpr ⟨hj,hl⟩)).le
  have hp : t.m2 j ≤ 4*mass (t.R₀ ∪ t.J₁ κ) (v j) (d j) := by
    linarith only [hh,hm,hpart,hpos]
  exact (t.remaining j hj hl).trans
    ((mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4*(δ*σ)^2)).trans_eq (by ring))

theorem mean_thin (κ : ℝ) (hδ : 0 < δ) (hs : 0 < σ) (hσ : σ^2 ≤ 1) :
    (∑ z, reserveLaw (σ^2) z * ((t.thin κ (t.sample κ z)).card:ℝ)) ≤
      64*δ^2 * H.card := by
  have hh (j) (hj : j ∈ t.D₀ \ t.gaussian κ) :
      (∑ z, reserveLaw (σ^2) z * (if 8*(2*δ)^2*mass (t.sample κ z) (v j) (d j) < (d j)^2
        then (1:ℝ) else 0)) ≤ 16*(2*δ)^2 := by
    have he := reserve_tail t.R₀ (t.R₀ ∪ t.J₁ κ) (v j)
      (t.positive j (mem_filter.mp (mem_sdiff.mp hj).1).1)
      (sq_pos_of_pos hs) hσ (by positivity : 0 < 2*δ) (t.mass_remaining hj)
    simp_rw [t.sample_union] at he
    exact he
  have hm := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,sum_comm] at hm
  have hc : ((t.D₀ \ t.gaussian κ).card:ℝ) ≤ H.card :=
    Nat.cast_le.mpr (card_le_card (sdiff_subset.trans (filter_subset _ _)))
  apply le_trans _ (hm.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)))
  exact sum_le_sum fun z _ => by rw [← mul_sum]; simp [thin]

theorem select (hκ : 0 < κ) (hδ : 0 < δ) (hs : 0 < σ) (hσ : σ^2 ≤ 1) :
    ∃ R, t.R₀ ⊆ R ∧ R ⊆ t.R₀ ∪ t.J₁ κ ∧
      (R.card:ℝ) ≤ 2*(((l₀:ℝ)+1/κ^2)*H.card) ∧ (t.thin κ R).card ≤ 128*δ^2*H.card := by
  let f : Fin 2 → Vertex n → ℝ := ![(fun z => (t.sample κ z).card),
    (fun z => (t.thin κ (t.sample κ z)).card)]
  let b : Fin 2 → ℝ := ![((l₀:ℝ)+1/κ^2)*H.card,64*δ^2*H.card]
  have hn (i) (z) : 0 ≤ f i z := by fin_cases i <;> exact Nat.cast_nonneg _
  have he (i) : ∑ z, reserveLaw (σ^2) z * f i z ≤ b i := by
    fin_cases i
    · exact t.mean_card hκ hσ
    · exact t.mean_thin κ hδ hs hσ
  obtain ⟨z,_,hz⟩ := test_outcome (reserveLaw (σ^2))
    (reserveLaw_nonneg (sq_nonneg _) hσ) (reserveLaw_total _) f b hn he
  rw [Fintype.card_fin] at hz
  push_cast at hz
  refine ⟨t.sample κ z,subset_union_left,
    union_subset_union (Subset.refl _) (filter_subset _ _),hz 0,?_⟩
  exact (hz 1).trans_eq (by change (2:ℝ)*(64*δ^2*H.card) = _; ring)

end First
end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9. Gaussian selection on J₂

Enlarge the failure interval by the signing tolerance before taking
the Gaussian expectation. This allows the signing on J₂ to be chosen
after the Gaussian sample, with no measurability requirement on that choice. -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset MeasureTheory ProbabilityTheory
open Slicing.Body (law)
variable {n k l₀ : ℕ} {J : Finset (Fin n)} {H : Finset (Fin k)}
  {v : Fin k → Fin n → ℝ} {d : Fin k → ℝ} {δ σ κ : ℝ}

theorem gaussian_interval (w : Fin n → ℝ) (b : ℝ) {q r : ℝ}
    (he : ∑ i, (w i)^2 = q) (hq : 0 < q) (hr : 0 ≤ r) :
    (law n).real {g | |b + Clip.gaussian w g| ≤ r} ≤ 2*r/Real.sqrt q := by
  have hm : MeasurePreserving (Clip.gaussian w) (law n) (gaussianReal 0 q.toNNReal) := by
    refine ⟨(show Continuous (Clip.gaussian w) by unfold Clip.gaussian; fun_prop).measurable,?_⟩
    rw [Clip.gaussian_law,he]
  have hs : {g | |b + Clip.gaussian w g| ≤ r} =
      (Clip.gaussian w) ⁻¹' Set.Icc (-r-b) (r-b) := by
    ext g
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_Icc,abs_le]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hp : Real.sqrt q ≤ Real.sqrt (2*Real.pi*q) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left hq.le (by linarith only [Real.pi_gt_three]))
  have hpdf (x) : gaussianPDFReal 0 q.toNNReal x ≤ (Real.sqrt q)⁻¹ := by
    rw [gaussianPDFReal_def,Real.coe_toNNReal _ hq.le]
    refine (mul_le_of_le_one_right (by positivity) ?_).trans
      (inv_anti₀ (Real.sqrt_pos.mpr hq) hp)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [hs,hm.measureReal_preimage measurableSet_Icc.nullMeasurableSet,
    measureReal_def,gaussianReal_apply_eq_integral 0 (Real.toNNReal_pos.mpr hq).ne',
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine (integral_mono (integrable_gaussianPDFReal _ _).integrableOn
    (integrableOn_const measure_Icc_lt_top.ne) hpdf).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,
    show r-b-(-r-b) = 2*r by ring,max_eq_left (by positivity),div_eq_mul_inv]

namespace First
variable (t : First J H v d l₀ δ σ)

def shift (κ : ℝ) (g : Fin n → ℝ) (i : Fin n) :=
  if i ∈ t.J₂ κ then σ*g i else 0

def width (ρ : ℝ) (j : Fin k) := (2*δ+ρ)*σ*Real.sqrt (t.m2 j)

theorem small_ball {ρ : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < σ) (hδ : 0 < δ)
    {j} (hj : j ∈ t.gaussian κ) (b : ℝ) :
    (law n).real {g | |b + v j ⬝ᵥ t.shift κ g| ≤ t.width ρ j} ≤ 4*(2*δ+ρ) := by
  let w := fun i => if i ∈ t.J₂ κ then σ*v j i else 0
  let q := σ^2 * ∑ i ∈ t.J₂ κ, (v j i)^2
  have he : ∑ i, (w i)^2 = q := by
    unfold q w
    rw [mul_sum]
    rw [← sum_subset (subset_univ (t.J₂ κ)) (fun i _ hi => by simp [hi])]
    exact sum_congr rfl fun i hi => by simp [hi,mul_pow]
  have hu (g) : v j ⬝ᵥ t.shift κ g = Clip.gaussian w g := by
    exact sum_congr rfl fun i _ => by
      by_cases h : i ∈ t.J₂ κ <;> simp [shift,w,h]; ring
  have hm := (mem_filter.mp hj).2
  have hp := t.pos_m2 (mem_filter.mp hj).1
  have hq : 0 < q := mul_pos (sq_pos_of_pos hs) (by linarith only [hm,hp])
  have hle : σ*Real.sqrt (t.m2 j) ≤ 2*Real.sqrt q := by
    have hp' : 0 ≤ σ*Real.sqrt (t.m2 j) := by positivity
    have hv : 0 ≤ 2*Real.sqrt q := by positivity
    rw [← sq_le_sq₀ hp' hv,mul_pow,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]
    unfold q
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg σ),
      mul_nonneg (sq_nonneg σ) hp.le]
  simp_rw [hu]
  refine (gaussian_interval w b he hq (by unfold width; positivity)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  unfold width
  linarith only [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*(2*δ+ρ))]

theorem entry_small {j} (hj : j ∈ t.D₀) (hδ : 0 < δ) (hs : 0 < σ) :
    d j ≤ 2*δ*σ*Real.sqrt (t.m2 j) := by
  obtain ⟨h,h'⟩ := mem_filter.mp hj
  have hp := t.pos_m2 hj
  rw [← sq_le_sq₀ (t.positive j h).le (by positivity),mul_pow,Real.sq_sqrt hp.le]
  exact (t.remaining j h h').trans_eq (by unfold m2; ring)

def broad (κ ρ : ℝ) (b : Fin k → ℝ) (g : Fin n → ℝ) :=
  (t.gaussian κ).filter fun j => |b j + v j ⬝ᵥ t.shift κ g| ≤ t.width ρ j

theorem broad_mean (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < σ) (hδ : 0 < δ)
    (b : Fin k → ℝ) :
    Integrable (fun g => ((t.broad κ ρ b g).card:ℝ)) (law n) ∧
    (∫ g, ((t.broad κ ρ b g).card:ℝ) ∂law n) ≤ 4*(2*δ+ρ)*H.card := by
  let E := fun j => {g | |b j + v j ⬝ᵥ t.shift κ g| ≤ t.width ρ j}
  have hm (j) : MeasurableSet (E j) := by
    refine measurableSet_le ?_ measurable_const
    have hshift : Continuous (t.shift κ) := continuous_pi fun i => by
      by_cases hi : i ∈ t.J₂ κ <;> simp only [shift,hi,↓reduceIte] <;> fun_prop
    unfold dotProduct
    fun_prop
  have hi (j) (_ : j ∈ t.gaussian κ) :
      Integrable ((E j).indicator (1 : (Fin n → ℝ) → ℝ)) (law n) :=
    (integrable_const _).indicator (hm j)
  have he (g) : ((t.broad κ ρ b g).card:ℝ) =
      ∑ j ∈ t.gaussian κ, (E j).indicator (1 : (Fin n → ℝ) → ℝ) g := by
    classical
    simp [broad,E,Set.indicator]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  have hc : ((t.gaussian κ).card:ℝ) ≤ H.card :=
    Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (filter_subset _ _)))
  calc
    _ ≤ ∑ _j ∈ t.gaussian κ, 4*(2*δ+ρ) := by
      apply sum_le_sum
      intro j hj
      rw [integral_indicator_one (hm j)]
      exact t.small_ball hρ hs hδ hj (b j)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_comm]; gcongr

/-- All shifts b can depend on the reserved signs. A single Gaussian
sample works in expectation over that finite signing law. -/
theorem gaussian_select (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < σ) (hδ : 0 < δ)
    {Ω : Type} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ u, 0 ≤ P u) (ht : ∑ u, P u = 1)
    (b : Ω → Fin k → ℝ) {A : Set (Fin n → ℝ)} (hA : 1/2 ≤ (law n).real A) :
    ∃ g ∈ A, (∑ u, P u * ((t.broad κ ρ (b u) g).card:ℝ)) ≤ 8*(2*δ+ρ)*H.card := by
  let F (u : Ω) (g) := P u * ((t.broad κ ρ (b u) g).card:ℝ)
  have hi (u) (_ : u ∈ univ) : Integrable (F u) (law n) :=
    (t.broad_mean κ hρ hs hδ (b u)).1.const_mul _
  have hh := integrable_finsetSum _ hi
  have hn : 0 ≤ᵐ[law n] (fun g => ∑ u, F u g) :=
    ae_of_all _ fun g => sum_nonneg fun u _ => mul_nonneg (hP _) (Nat.cast_nonneg _)
  have hl : (∫ g, ∑ u, F u g ∂law n) ≤ 4*(2*δ+ρ)*H.card := by
    rw [integral_finsetSum _ hi]
    calc
      _ ≤ ∑ u, P u * (4*(2*δ+ρ)*H.card) := by
        apply sum_le_sum
        intro u _
        unfold F
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (t.broad_mean κ hρ hs hδ (b u)).2 (hP _)
      _ = _ := by rw [← sum_mul,ht,one_mul]
  have hp : 0 < (law n).real A := (by norm_num : (0:ℝ) < 1/2).trans_le hA
  obtain ⟨g,hg,he⟩ := exists_le_setAverage ((measureReal_ne_zero_iff (measure_ne_top _ _)).mp hp.ne')
    (measure_ne_top _ _) hh.integrableOn
  rw [setAverage_eq,smul_eq_mul,inv_mul_eq_div] at he
  refine ⟨g,hg,he.trans ((div_le_iff₀ hp).mpr ?_)⟩
  exact ((setIntegral_le_integral hh hn).trans hl).trans
    ((show 4*(2*δ+ρ)*H.card = 8*(2*δ+ρ)*H.card*(1/2) by ring).trans_le
      (mul_le_mul_of_nonneg_left hA (by positivity)))

theorem broad_mem {ρ L : ℝ} (hL : 1 ≤ L) (hs : 0 < σ) (hδ : 0 < δ)
    {j} (hj : j ∈ t.gaussian κ) {b : Fin k → ℝ} {g : Fin n → ℝ} {e : ℝ}
    (he : |e| ≤ ρ*σ*Real.sqrt (t.m2 j))
    (h : |b j + v j ⬝ᵥ t.shift κ g + e| < d j/L^40) :
    j ∈ t.broad κ ρ b g := by
  have hD := (mem_filter.mp hj).1
  have hlim := (div_le_self (t.positive _ (mem_filter.mp hD).1).le (one_le_pow₀ hL :
    1 ≤ L^40)).trans (t.entry_small hD hδ hs)
  have hh := abs_sub (b j + v j ⬝ᵥ t.shift κ g + e) e
  rw [add_sub_cancel_right] at hh
  refine mem_filter.mpr ⟨hj,?_⟩
  unfold width
  linarith only [h,he,hh,hlim]

end First
end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9. Conditioning the Gaussian shift on the coordinate and row bounds -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset MeasureTheory ProbabilityTheory Clip
open Slicing.Body (law)
variable {n k l₀ m : ℕ} {J : Finset (Fin n)} {H : Finset (Fin k)}
  {v : Fin k → Fin n → ℝ} {d : Fin k → ℝ} {δ σ κ L : ℝ}

private theorem one_tail (w : Fin n → ℝ) {r : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hw : (∑ i, (w i)^2) ≤ r^2/(4*L)) :
    (law n).real {g | r ≤ gaussian w g} ≤ Real.exp (-(2*L)) := by
  let a := 4*L/r
  have ha : 0 ≤ a := by unfold a; positivity
  refine (gaussian_tail w r ha).trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ -a*r + (r^2/(4*L))*a^2/2 :=
      add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hw (sq_nonneg _)) (by norm_num)) _
    _ = _ := by unfold a; field_simp; ring

private theorem abs_tail (w : Fin n → ℝ) {r : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hw : (∑ i, (w i)^2) ≤ r^2/(4*L)) :
    (law n).real {g | r ≤ |gaussian w g|} ≤ 2*Real.exp (-(2*L)) := by
  have hneg : (∑ i, (-w) i^2) ≤ r^2/(4*L) := by simpa using hw
  have hs : {g | r ≤ |gaussian w g|} ⊆
      {g | r ≤ gaussian w g} ∪ {g | r ≤ gaussian (-w) g} := by
    intro g hg
    have he : gaussian (-w) g = -gaussian w g := by
      simp [gaussian,neg_mul,sum_neg_distrib]
    simp only [Set.mem_ofPred_eq,Set.mem_union,he]
    exact le_abs.mp hg
  rw [two_mul]
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add (one_tail _ hr hL hw) (one_tail _ hr hL hneg)))

namespace First
variable (t : First J H v d l₀ δ σ)

def admissible (κ : ℝ) (U : Fin m → Fin n → ℝ) :=
  {g | (∀ i, |t.shift κ g i| ≤ 1/2) ∧ ∀ j, |U j ⬝ᵥ t.shift κ g| ≤ 1/6}

theorem shift_tail (κ : ℝ) (w : Fin n → ℝ) {r : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hw : σ^2 * (∑ i ∈ t.J₂ κ, (w i)^2) ≤ r^2/(4*L)) :
    (law n).real {g | r ≤ |w ⬝ᵥ t.shift κ g|} ≤ 2*Real.exp (-(2*L)) := by
  let a := fun i => if i ∈ t.J₂ κ then σ*w i else 0
  have he : ∑ i, (a i)^2 = σ^2 * (∑ i ∈ t.J₂ κ, (w i)^2) := by
    unfold a
    rw [mul_sum]
    rw [← sum_subset (subset_univ (t.J₂ κ)) (fun i _ hi => by simp [hi])]
    exact sum_congr rfl fun i hi => by simp [hi,mul_pow]
  have hu (g) : w ⬝ᵥ t.shift κ g = Clip.gaussian a g := by
    exact sum_congr rfl fun i _ => by
      by_cases h : i ∈ t.J₂ κ <;> simp [shift,a,h]; ring
  simp_rw [hu]
  exact abs_tail a hr hL (he.trans_le hw)

theorem admissible_mass (κ : ℝ) (U : Fin m → Fin n → ℝ)
    (hL : 0 < L) (hn : 4*((n:ℝ) + m) ≤ Real.exp (2*L)) (hs : σ^2 ≤ 1/(16*L))
    (hU : ∀ j, σ^2 * (∑ i ∈ t.J₂ κ, (U j i)^2) ≤ 1/(144*L)) :
    1/2 ≤ (law n).real (t.admissible κ U) := by
  let E := fun i => {g | 1/2 ≤ |t.shift κ g i|}
  let F := fun j => {g | 1/6 ≤ |U j ⬝ᵥ t.shift κ g|}
  have hc (i) : (law n).real (E i) ≤ 2*Real.exp (-(2*L)) := by
    have hlim : (∑ j ∈ t.J₂ κ, ((Pi.single i 1 : Fin n → ℝ) j)^2) ≤ 1 := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
      simp [Pi.single_apply]
    have h := t.shift_tail κ (Pi.single i 1) (by norm_num : (0:ℝ) < 1/2) hL
      ((mul_le_of_le_one_right (sq_nonneg _) hlim).trans (hs.trans_eq (by field_simp; ring)))
    simpa [E,dotProduct,Pi.single_apply] using h
  have hr (j) : (law n).real (F j) ≤ 2*Real.exp (-(2*L)) :=
    t.shift_tail κ (U j) (by norm_num) hL ((hU j).trans_eq (by field_simp; ring))
  have hsub : Set.univ ⊆ t.admissible κ U ∪ ((⋃ i ∈ univ, E i) ∪ ⋃ j ∈ univ, F j) := by
    intro g _
    refine or_iff_not_imp_left.mpr fun he => ?_
    simp only [admissible,Set.mem_ofPred_eq] at he
    push Not at he
    by_cases h : ∀ i, |t.shift κ g i| ≤ 1/2
    · obtain ⟨j,hj⟩ := he h
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,mem_univ _,hj.le⟩)
    · push Not at h
      obtain ⟨i,hi⟩ := h
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨i,mem_univ _,hi.le⟩)
  have hc' := (measureReal_biUnion_finset_le (μ:=law n) univ E).trans
    (sum_le_sum fun i _ => hc i)
  have hr' := (measureReal_biUnion_finset_le (μ:=law n) univ F).trans
    (sum_le_sum fun j _ => hr j)
  have h := (measureReal_mono (μ:=law n) hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add hc' hr'))))
  rw [probReal_univ,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Real.exp_neg] at h
  have hh := (mul_inv_le_iff₀ (Real.exp_pos (2*L))).mpr (show
    4*((n:ℝ)+m) ≤ 1*Real.exp (2*L) by simpa using hn)
  linarith only [h,hh]

end First
end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9.1. The late reservation and the choice of signs in dependency order -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset Slicing.Manuscript
variable {n k l₀ m : ℕ} {J : Finset (Fin n)} {H : Finset (Fin k)}
  {v : Fin k → Fin n → ℝ} {d : Fin k → ℝ} {δ σ κ L ρ : ℝ}
  {G₀ G₁ : Matrix (Fin k) (Fin n) ℝ} {V C a s w : ℝ} {x : Fin n → ℝ}
  {R : Finset (Fin n)}

def failed (H : Finset (Fin k)) (v : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (R : Finset (Fin n)) (x : Fin n → ℝ) (L : ℝ) (b : Fin k → ℝ)
    (G : Fin n → ℝ) (e : Fin k → ℝ) (u : Vertex R.card) :=
  H.filter fun j => |b j + v j ⬝ᵥ error R x u + v j ⬝ᵥ G + e j| < d j / L^40

theorem dot_error_eq (v : Fin n → ℝ) (u : Vertex R.card) :
    v ⬝ᵥ error R x u = (∑ i ∈ R, v i * point (signs R u) i) - ∑ i ∈ R, v i * x i := by
  rw [dotProduct,← sum_subset (subset_univ R) (fun i _ hi => by simp [error,hi]),
    ← sum_sub_distrib]
  exact sum_congr rfl fun i hi => by simp [error,hi,mul_sub]

def flagged (R : Finset (Fin n)) (x : Fin n → ℝ) (T : Fin 4 → Fin k → Fin n → ℝ)
    (K : ℝ) (u : Vertex R.card) :=
  univ.filter fun j => ∃ r, K < |T r j ⬝ᵥ error R x u|

theorem flagged_count {T : Fin 4 → Fin k → Fin n → ℝ} {u : Vertex R.card}
    (h : Bounds G₀ G₁ R x L a C V s T u) {K : ℝ} (hK : 0 < K) :
    ((flagged R x T K u).card:ℝ) ≤ 5*(83000*R.card)/K^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hK)]
  refine le_trans ?_ h.normalized
  unfold quad53
  rw [sum_comm]
  calc
    _ = ∑ _j ∈ flagged R x T K u, K^2 := by simp
    _ ≤ ∑ j ∈ flagged R x T K u, ∑ r, (T r j ⬝ᵥ error R x u)^2 := by
      apply sum_le_sum
      intro j hj
      obtain ⟨r,hr⟩ := (mem_filter.mp hj).2
      have hh := pow_le_pow_left₀ hK.le hr.le 2
      rw [sq_abs] at hh
      exact hh.trans (single_le_sum (f:=fun r => (T r j ⬝ᵥ error R x u)^2)
        (fun _ _ => sq_nonneg _) (mem_univ r))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)

namespace First
variable (t : First J H v d l₀ δ σ)

theorem failure_count (hL : 2 ≤ L) (hs : 0 < σ) (hδ : 0 < δ) (b : Fin k → ℝ)
    (g : Fin n → ℝ) (e : Fin k → ℝ)
    (he : ∀ j ∈ t.gaussian κ, |e j| ≤ ρ*σ*Real.sqrt (t.m2 j)) (u : Vertex R.card) :
    ((failed H v d R x L b (t.shift κ g) e u).card:ℝ) ≤
      ((missed R L (t.good κ R) v
        (fun j => (∑ i ∈ R, v j i*x i) - b j - v j ⬝ᵥ t.shift κ g - e j) d u).card:ℝ)
      + (t.broad κ ρ (fun j => b j + v j ⬝ᵥ error R x u) g).card + (t.thin κ R).card := by
  let S := missed R L (t.good κ R) v
    (fun j => (∑ i ∈ R, v j i*x i) - b j - v j ⬝ᵥ t.shift κ g - e j) d u
  let B := t.broad κ ρ (fun j => b j + v j ⬝ᵥ error R x u) g
  have hsub : failed H v d R x L b (t.shift κ g) e u ⊆ S ∪ B ∪ t.thin κ R := by
    intro j hj
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    rcases mem_union.mp (t.cover κ R hj) with h|h
    · rcases mem_union.mp h with h|h
      · refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,?_⟩))
        rw [dot_error_eq] at hf
        convert hf using 2
        ring
      · exact mem_union_right _ h
    · exact mem_union_left _ (mem_union_right _
        (t.broad_mem (by linarith : 1 ≤ L) hs hδ h (b:=fun j => b j + v j ⬝ᵥ error R x u)
          (g:=g) (he j h) hf))
  exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

def rate (l₀ : ℕ) (δ κ ρ L w : ℝ) :=
  5*(radiusBound L (coeff l₀ δ) + 8*(2*δ+ρ) + 83000*2*((l₀:ℝ)+1/κ^2)*w^2) + 128*δ^2

/-- After selecting R the first unreserved signing contributes the arbitrary
offset b. Then g is chosen, then any second signing contributes e within
its tolerance on the Gaussian list. Only then are the reserved signs chosen. -/
theorem late_selection (h : Fall.Columns G₀ G₁ L a C V s)
    (hL : 2 ≤ L) (hn : Real.log ((n:ℝ)+1) ≤ 2*L) (hx : ∀ i ∈ J, |x i| ≤ 1/2)
    (hl : 0 < l₀) (hδ : 0 < δ) (hd' : δ ≤ 1/6) (hκ : 0 < κ)
    (hs : 0 < σ) (hσ : σ^2 ≤ 1/(16*L)) (hρ : 0 ≤ ρ)
    (U : Fin m → Fin n → ℝ) (hm : 4*((n:ℝ)+m) ≤ Real.exp (2*L))
    (hU : ∀ j, σ^2*(∑ i ∈ t.J₂ κ, (U j i)^2) ≤ 1/(144*L))
    (T : Fin 4 → Fin k → Fin n → ℝ) (hc : ∀ r, ∀ i ∈ J, (∑ j, (T r j i)^2) ≤ 1)
    (E : Fin k → Fin n → ℝ) (hE : ∀ i ∈ J, (∑ j, (E j i)^2) ≤ w^2) :
    ∃ R : Finset (Fin n), t.R₀ ⊆ R ∧ R ⊆ t.R₀ ∪ t.J₁ κ ∧
      (R.card:ℝ) ≤ 2*(((l₀:ℝ)+1/κ^2)*H.card) ∧
      ∀ b : Fin k → ℝ, ∃ g ∈ t.admissible κ U, ∀ e : Fin k → ℝ,
        (∀ j ∈ t.gaussian κ, |e j| ≤ ρ*σ*Real.sqrt (t.m2 j)) →
        ∃ u, ((failed H v d R x L b (t.shift κ g) e u).card:ℝ) + (bad R x E u).card ≤
          rate l₀ δ κ ρ L w*H.card ∧ Bounds G₀ G₁ R x L a C V s T u := by
  have hp : 0 < L := by linarith
  have hs' : σ^2 ≤ 1 := hσ.trans ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨R,hR,hR',hcard,hthin⟩ := t.select hκ hδ hs hs'
  have hsub : R ⊆ J := hR'.trans (union_subset t.sub_R₀ (t.sub_J₁ κ))
  have hxr (i) (hi : i ∈ R) := hx i (hsub hi)
  obtain ⟨W⟩ := law_of_columns h hL hn hxr
  refine ⟨R,hR,hR',hcard,fun b => ?_⟩
  let B (u : Vertex R.card) (j : Fin k) := b j + v j ⬝ᵥ error R x u
  obtain ⟨g,hg,hb⟩ := t.gaussian_select κ hρ hs hδ W.law W.pos W.total B
    (t.admissible_mass κ U hp hm hσ hU)
  refine ⟨g,hg,fun e he => ?_⟩
  let b' (j) := (∑ i ∈ R, v j i*x i) - b j - v j ⬝ᵥ t.shift κ g - e j
  have hi := missed_mean W hxr hL (t.good κ R) v b' d (coeff_nn l₀ δ)
    (coeff_le hl hd') (fun j hj => t.positive _ (t.sub_good κ R hj))
    (fun _ hj => t.mass_good hl hδ hR hj)
  have hu := bad_mean W E (fun i hi => hE i (hsub hi))
  have htot := add_le_add (add_le_add hi hb) hu
  rw [← sum_add_distrib,← sum_add_distrib] at htot
  simp_rw [← mul_add] at htot
  let F (u) := ((missed R L (t.good κ R) v b' d u).card:ℝ) +
    (t.broad κ ρ (B u) g).card + (bad R x E u).card
  obtain ⟨u,_,hf,ht⟩ := simultaneous W h T (fun r i hi => hc r i (hsub hi)) F
    (fun _ => by unfold F; positivity) htot
  refine ⟨u,?_,ht⟩
  have hmiss := t.failure_count (x:=x) hL hs hδ b g e he u
  have hcard' : ((t.good κ R).card:ℝ) ≤ H.card := Nat.cast_le.mpr (card_le_card (t.sub_good κ R))
  have hrad : 0 ≤ radiusBound L (coeff l₀ δ) := by
    have := coeff_nn l₀ δ
    unfold radiusBound
    positivity
  have hlim := mul_le_mul_of_nonneg_right hcard' hrad
  have he' := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ w^2)
  unfold F B b' at hf
  unfold rate
  linarith only [hf,hmiss,hthin,hlim,he']

end First
end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9.1. The row lists for the two signings off the reserve -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset
open Slicing.Body (signingConstant signingConstant_pos)
variable {N n k b r l₀ : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ cw : ℝ} {J : Finset (Fin n)}
  {H : Finset (Fin k)} {v : Fin k → Fin n → ℝ} {d : Fin k → ℝ} {δ σ κ : ℝ}

theorem System.sign_lists (q : System w o J C μ b) {S : Finset (Fin n)}
    (hS : S ⊆ J) (x : Fin n → ℝ) (hx : ∀ i ∈ S, |x i| ≤ 1)
    (B : Fin r → Fin n → ℝ) (hB : ∀ i ∈ S, ∑ j, (B j i)^2 ≤ 1)
    (E : Fin k → Fin n → ℝ) (hE : ∀ i ∈ S, ∑ j, (E j i)^2 ≤ cw^2)
    (hcw : 0 ≤ cw) (hcw' : 12*signingConstant*cw ≤ 1)
    (M : Fin k → Fin n → ℝ) (hM : ∀ i ∈ S, ∑ j, (M j i)^2 ≤ 1) :
    ∃ ε, q.Signed S x ε ∧
      (∀ j, |B j ⬝ᵥ displacement S x ε| ≤ 2*signingConstant) ∧
      (∀ j, |E j ⬝ᵥ displacement S x ε| ≤ 1/6) ∧
      (∀ j, |M j ⬝ᵥ displacement S x ε| ≤ 2*signingConstant) := by
  let c := signingConstant
  have hc : 0 < c := signingConstant_pos
  let D : Fin (r+(k+k)) → Fin n → ℝ :=
    Fin.append (fun j => (1/2:ℝ) • B j) (Fin.append (fun j => (6*c) • E j)
      (fun j => (1/2:ℝ) • M j))
  have hD (i) (hi : i ∈ S) : ∑ j, (D j i)^2 ≤ 1 := by
    simp only [D,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.smul_apply,smul_eq_mul,
      mul_pow,← mul_sum]
    have hx := pow_le_pow_left₀ (by positivity : 0 ≤ 12*c*cw) hcw' 2
    linarith only [hB i hi,hM i hi,hx,mul_le_mul_of_nonneg_left (hE i hi) (sq_nonneg c)]
  obtain ⟨ε,hε,hd⟩ := q.sign hS x hx D hD
  refine ⟨ε,hε,fun j => ?_,fun j => ?_,fun j => ?_⟩
  · have h := hd (Fin.castAdd (k+k) j)
    simp only [D,Fin.append_left,smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos
      (by norm_num : (0:ℝ) < 1/2)] at h
    linarith only [h]
  · have h := hd (Fin.natAdd r (Fin.castAdd k j))
    simp only [D,Fin.append_right,Fin.append_left,smul_dotProduct,smul_eq_mul,
      abs_mul,abs_of_pos hc,abs_of_pos (by norm_num : (0:ℝ) < 6)] at h
    apply le_of_mul_le_mul_left _ hc
    change 6*c*|E j ⬝ᵥ displacement S x ε| ≤ c at h
    linarith only [h]
  · have h := hd (Fin.natAdd r (Fin.natAdd k j))
    simp only [D,Fin.append_right,smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos
      (by norm_num : (0:ℝ) < 1/2)] at h
    linarith only [h]

namespace First
variable (t : First J H v d l₀ δ σ)

def markTest (κ : ℝ) (j : Fin k) (i : Fin n) :=
  if j ∈ t.D₀ then v j i / (κ*σ*Real.sqrt (t.m2 j)) else 0

theorem mark_column (hκ : 0 < κ) (hs : 0 < σ) {i} (hi : i ∈ t.J₂ κ) :
    ∑ j, (t.markTest κ j i)^2 ≤ 1 := by
  rw [← sum_subset (subset_univ t.D₀) (fun j _ hj => by simp [markTest,hj])]
  refine le_trans ?_ ((div_le_one (by positivity : 0 < κ^2*σ^2)).mpr (t.small_J₂ hi))
  rw [column,sum_div]
  refine sum_le_sum fun j hj => le_of_eq ?_
  rw [markTest,ite_eq_left hj,div_pow,mul_pow,mul_pow,Real.sq_sqrt (t.pos_m2 hj).le]
  ring

theorem mark_error (hκ : 0 < κ) (hs : 0 < σ) {ξ : Fin n → ℝ}
    (h : ∀ j, |t.markTest κ j ⬝ᵥ ξ| ≤ 2*signingConstant) {j} (hj : j ∈ t.gaussian κ) :
    |v j ⬝ᵥ ξ| ≤ (2*signingConstant*κ)*σ*Real.sqrt (t.m2 j) := by
  have hj' := (mem_filter.mp hj).1
  have hp := t.pos_m2 hj'
  have hu := h j
  have he : t.markTest κ j ⬝ᵥ ξ = (v j ⬝ᵥ ξ)/(κ*σ*Real.sqrt (t.m2 j)) := by
    simp only [markTest,ite_eq_left hj',dotProduct,sum_div,div_mul_eq_mul_div]
  rw [he,abs_div,abs_of_pos (by positivity : 0 < κ*σ*Real.sqrt (t.m2 j)),
    div_le_iff₀ (by positivity)] at hu
  exact hu.trans_eq (by ring)

end First
end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9.1. The two final failure tests on previously passing falls -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix SignedFall
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {u : Signing s w r} (p : u.FallParts)
  {o : OrderData N n k} {D A δ : ℝ}

theorem target_to_ratio {j : Fin k} (hj : j ∈ u.falls) {x : ℝ}
    (hx : |x / s.target j| ≤ δ) : |x / w.g j| ≤ δ*|s.target j/w.g j| := by
  have he := mul_le_mul_of_nonneg_right hx (abs_nonneg (s.target j/w.g j))
  rwa [← abs_mul,div_mul_div_cancel₀ (u.fall_target hj).ne'] at he

namespace FallParts

def lastList := (u.falls \ u.earlier).filter fun j =>
  1/32 < |u.fallRatio p.Yb j| ∨ 1/4 < |u.delta j/w.g j|

def outliers := u.falls.filter fun j =>
  1/1000 < |u.fallRatio p.ξ j| ∨ 1/1000 < |u.fallRatio p.endξ j|

def highReserved := (u.falls \ u.earlier).filter fun j => 1/8 < |u.fallRatio p.ζ j|

theorem highReserved_count :
    (p.highReserved.card:ℝ) ≤ 64*∑ j ∈ u.falls \ u.earlier, (u.fallRatio p.ζ j)^2 := by
  have h (j) (hj : j ∈ p.highReserved) : 1 ≤ 64*(u.fallRatio p.ζ j)^2 := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) (mem_filter.mp hj).2.le 2
    rw [sq_abs] at he
    linarith only [he]
  have hs := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (show p.highReserved ⊆ u.falls \ u.earlier from filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)) (by norm_num))

theorem fixed (hcheck : u.last = p.lastList)
    {j : Fin k} (hj : j ∈ u.passingFalls) : |u.fallRatio p.Yb j| ≤ 1/32 := by
  obtain ⟨hd,hk⟩ := mem_inter.mp hj
  have hs := (u.mem_ordinary.mp hk).2
  refine le_of_not_gt fun h => hs.2 ?_
  rw [hcheck]
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hd,hs.1⟩,Or.inl h⟩

/-- Before the final tests, sufficiently small raw and terminal
coordinates give a passing fixed correction by the matching estimate.
Only the principal and terminal reserved terms can still spoil the score. -/
theorem last_subset
    (hsmall : ∀ j ∈ u.falls, δ*|s.target j/w.g j| ≤ 1/100)
    (hg : ∀ j ∈ u.falls \ u.earlier, |s.d.v j ⬝ᵥ p.G / s.target j| ≤ δ)
    (hm : ∀ j ∈ u.falls \ u.earlier, |p.mismatch p.Yb j / s.target j| ≤ δ) :
    p.lastList ⊆ p.outliers ∪ p.highReserved := by
  intro j hj
  obtain ⟨hs,hbad⟩ := mem_filter.mp hj
  have hd := (mem_sdiff.mp hs).1
  by_contra h
  have he := not_or.mp (mt mem_union.mpr h)
  have hn : |u.fallRatio p.ξ j| ≤ 1/1000 ∧ |u.fallRatio p.endξ j| ≤ 1/1000 :=
    ⟨le_of_not_gt fun hx => he.1 (mem_filter.mpr ⟨hd,Or.inl hx⟩),
     le_of_not_gt fun hx => he.1 (mem_filter.mpr ⟨hd,Or.inr hx⟩)⟩
  have hz : |u.fallRatio p.ζ j| ≤ 1/8 :=
    le_of_not_gt fun hx => he.2 (mem_filter.mpr ⟨hs,hx⟩)
  have hG : |u.fallRatio p.G j| ≤ 1/100 := (target_to_ratio hd (hg j hs)).trans (hsmall j hd)
  have hM := (target_to_ratio hd (hm j hs)).trans (hsmall j hd)
  rcases hbad with hy|hr
  · rw [p.Y_split p.Yb j] at hy
    have h₁ := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hn.1 hn.2)) hM)
    exact hy.not_ge (h₁.trans (by norm_num))
  · have hsplit : u.delta j / w.g j =
        u.fallRatio p.ξ j + u.fallRatio p.ζ j + u.fallRatio p.G j := by
      rw [p.split _ hd,add_div,add_div]; rfl
    rw [hsplit] at hr
    exact hr.not_ge ((abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add hn.1 hz)) hG).trans (by norm_num)))

/-- The constant in the last list count can be used in (61) by
increasing the common comparison constant from A to 65 A. -/
theorem last_count (hcheck : u.last = p.lastList)
    (hsmall : ∀ j ∈ u.falls, δ*|s.target j/w.g j| ≤ 1/100)
    (hg : ∀ j ∈ u.falls \ u.earlier, |s.d.v j ⬝ᵥ p.G / s.target j| ≤ δ)
    (hm : ∀ j ∈ u.falls \ u.earlier, |p.mismatch p.Yb j / s.target j| ≤ δ)
    (h₁ : (p.outliers.card:ℝ) ≤ A*(s.W w o/(T N^3*T N^(varsigma N D))))
    (h₂ : (∑ j ∈ u.falls \ u.earlier, (u.fallRatio p.ζ j)^2) ≤
      A*(u.X/T N^(varsigma N D)+s.W w o/(T N^3*T N^(varsigma N D))))
    (hA : 0 ≤ A) :
    (u.last.card:ℝ) ≤ 65*A*(u.X/T N^(varsigma N D)+s.W w o/(T N^3*T N^(varsigma N D))) := by
  have hc : (p.lastList.card:ℝ) ≤ (p.outliers.card:ℝ) + p.highReserved.card := by
    exact_mod_cast (card_le_card (p.last_subset hsmall hg hm)).trans (card_union_le _ _)
  have hx : 0 ≤ u.X := Nat.cast_nonneg _
  have ht := s.q.tp
  rw [hcheck]
  linarith only [hc,h₁,h₂,p.highReserved_count,show 0 ≤ A*(u.X/T N^(varsigma N D)) by positivity]

end FallParts
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §9. A common preparation for the three signings -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset Slicing.Manuscript
open Slicing.Body (signingConstant signingConstant_pos)
variable {N n k b : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows}

/-- B includes the ordinary and residual lists in the first space.
U normalizes the Gaussian tolerances, E is the unmarked exceptional
part of U, and Z is the four normalized lists of (53). -/
structure Data (q : System w o J C μ b) (r : Proposal s.q s.rows) where
  hd : r.Dstar = w.Dstar
  incoming : s.q.Exceptions s.rows
  matchesIn : incoming.Matches s.d
  marked : incoming.deferred ⊆ r.X
  H : Finset (Fin k)
  sub : H ⊆ r.X
  d : Fin k → ℝ
  l₀ : ℕ
  δ : ℝ
  σ : ℝ
  κ : ℝ
  cw : ℝ
  K : ℝ
  a : ℝ
  D : ℝ
  G₀ : Matrix (Fin k) (Fin n) ℝ
  G₁ : Matrix (Fin k) (Fin n) ℝ
  U : Fin k → Fin n → ℝ
  E : Fin k → Fin n → ℝ
  Z : Fin 4 → Fin k → Fin n → ℝ
  rows : ℕ
  B : Fin rows → Fin n → ℝ
  columns : Fall.Columns G₀ G₁ (L N) a C w.V (T N^(varsigma N D))
  hL : 2 ≤ L N
  hn : Real.log ((n:ℝ)+1) ≤ 2*L N
  hx : ∀ i ∈ J, |w.z i| ≤ 1/2
  hl : 0 < l₀
  hδ : 0 < δ
  hδ' : δ ≤ 1/6
  hκ : 0 < κ
  hs : 0 < σ
  hσ : σ^2 ≤ 1/(16*L N)
  hK : 0 < K
  hcw : 0 ≤ cw
  hcw' : 12*signingConstant*cw ≤ 1
  positive : ∀ j ∈ H, 0 < d j
  blocks : ∀ j ∈ H, Marks.Blocks (s.d.v j) J l₀ (δ*σ) (d j)
  hm : 4*((n:ℝ)+k) ≤ Real.exp (2*L N)
  hU : ∀ j, σ^2*(∑ i ∈ J, (U j i)^2) ≤ 1/(144*L N)
  hZ : ∀ r, ∀ i ∈ J, (∑ j, (Z r j i)^2) ≤ 1
  hE : ∀ i ∈ J, (∑ j, (E j i)^2) ≤ cw^2
  hEU : ∀ j, E j = U j ∨ E j = 0
  hB : ∀ i ∈ J, (∑ j, (B j i)^2) ≤ 1

namespace Data
variable (p : Data q r)

def rate := First.rate p.l₀ p.δ p.κ (2*signingConstant*p.κ) (L N) p.cw

def first (t : First J p.H s.d.v p.d p.l₀ p.δ p.σ) (R : Finset (Fin n)) :=
  t.J₁ p.κ \ R

/-- Both lifts and the reserved moment estimates are retained for these
specific choices. The first nonreserved signing precedes the shift. -/
structure Choice where
  t : First J p.H s.d.v p.d p.l₀ p.δ p.σ
  R : Finset (Fin n)
  sub : t.R₀ ⊆ R
  sup : R ⊆ t.R₀ ∪ t.J₁ p.κ
  card : (R.card:ℝ) ≤ 2*(((p.l₀:ℝ)+1/p.κ^2)*p.H.card)
  α : Vertex n
  g : Fin n → ℝ
  β : Vertex n
  u : Vertex R.card
  hα : q.Signed (p.first t R) w.z α
  hαB : ∀ j, |p.B j ⬝ᵥ displacement (p.first t R) w.z α| ≤ 2*signingConstant
  hαE : ∀ j, |p.E j ⬝ᵥ displacement (p.first t R) w.z α| ≤ 1/6
  hg : g ∈ t.admissible p.κ p.U
  hβ : q.Signed (t.J₂ p.κ) (w.z + t.shift p.κ g) β
  hβB : ∀ j, |p.B j ⬝ᵥ displacement (t.J₂ p.κ) (w.z + t.shift p.κ g) β| ≤ 2*signingConstant
  hβE : ∀ j, |p.E j ⬝ᵥ displacement (t.J₂ p.κ) (w.z + t.shift p.κ g) β| ≤ 1/6
  bounds : Bounds p.G₀ p.G₁ R w.z (L N) p.a C w.V (T N^(varsigma N p.D)) p.Z u
  failures :
    ((failed p.H s.d.v p.d R w.z (L N)
      (fun j => w.g j + s.d.v j ⬝ᵥ displacement (p.first t R) w.z α)
      (t.shift p.κ g)
      (fun j => s.d.v j ⬝ᵥ displacement (t.J₂ p.κ) (w.z + t.shift p.κ g) β) u).card:ℝ) +
      (bad R w.z p.E u).card ≤ p.rate*p.H.card

theorem choose : Nonempty p.Choice := by
  obtain ⟨t⟩ := first_exists p.positive p.blocks
  have h₂ : t.J₂ p.κ ⊆ J := sdiff_subset
  have hU (j) : p.σ^2 * (∑ i ∈ t.J₂ p.κ, (p.U j i)^2) ≤ 1/(144*L N) :=
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg h₂
      (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)).trans (p.hU j)
  have hρ : 0 ≤ 2*signingConstant*p.κ :=
    mul_nonneg (mul_nonneg (by norm_num) signingConstant_pos.le) p.hκ.le
  obtain ⟨R,hR,hR',hc,hchoose⟩ := t.late_selection p.columns p.hL p.hn p.hx p.hl p.hδ
    p.hδ' p.hκ p.hs p.hσ hρ p.U p.hm hU p.Z p.hZ p.E p.hE
  have h₁ : p.first t R ⊆ J := sdiff_subset.trans (t.sub_J₁ _)
  obtain ⟨α,hα,hB,hE,_⟩ := q.sign_lists h₁ w.z
    (fun i hi => (p.hx _ (h₁ hi)).trans (by norm_num))
    p.B (fun i hi => p.hB _ (h₁ hi)) p.E (fun i hi => p.hE _ (h₁ hi))
    p.hcw p.hcw' 0 (by simp)
  obtain ⟨g,hg,hu⟩ := hchoose (fun j => w.g j + s.d.v j ⬝ᵥ displacement (p.first t R) w.z α)
  have hx (i) (hi : i ∈ t.J₂ p.κ) : |(w.z + t.shift p.κ g) i| ≤ 1 :=
    (abs_add_le _ _).trans ((add_le_add (p.hx i (h₂ hi)) (hg.1 i)).trans_eq (by norm_num))
  obtain ⟨β,hβ,hB',hE',hm⟩ := q.sign_lists h₂ _ hx
    p.B (fun i hi => p.hB _ (h₂ hi)) p.E (fun i hi => p.hE _ (h₂ hi))
    p.hcw p.hcw' (t.markTest p.κ) (fun _ hi => t.mark_column p.hκ p.hs hi)
  obtain ⟨u,hf,hb⟩ := hu
    (fun j => s.d.v j ⬝ᵥ displacement (t.J₂ p.κ) (w.z + t.shift p.κ g) β)
    (fun _ hj => t.mark_error p.hκ p.hs hm hj)
  exact ⟨⟨t,R,hR,hR',hc,α,g,β,u,hα,hB,hE,hg,hβ,hB',hE',hb,hf⟩⟩

end Data
end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9.1. Assembly of the signing, its two failure lists and the fall decomposition -/
noncomputable section
namespace Slicing.Paper.Reserved.Data.Choice
open Matrix Finset
open scoped Classical
open Slicing.Body (signingConstant)
variable {N n k b : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows} {p : Data q r} (c : p.Choice)

def G := c.t.shift p.κ c.g
def ξ₁ := displacement (p.first c.t c.R) w.z c.α
def ξ₂ := displacement (c.t.J₂ p.κ) (w.z + c.G) c.β
def ξ := c.ξ₁ + c.ξ₂
def ζ := error c.R w.z c.u

def ε (i : Fin n) :=
  if i ∈ c.R then point (signs c.R c.u) i
  else if i ∈ c.t.J₂ p.κ then point c.β i else point c.α i

theorem eps_abs (i : Fin n) : |c.ε i| = 1 := by
  have h (v : Vertex n) : |point v i| = 1 := by unfold point; split <;> norm_num
  unfold ε
  split_ifs <;> exact h _

theorem split (i : Fin n) :
    (if i ∈ J then c.ε i - w.z i else 0) = c.ξ i + c.ζ i + c.G i := by
  have hr : c.R ⊆ J := c.sup.trans (union_subset c.t.sub_R₀ (c.t.sub_J₁ p.κ))
  simp only [ξ,ξ₁,ξ₂,G,ζ,ε,displacement_apply,Pi.add_apply,error,First.shift,first,mem_sdiff]
  by_cases hR : i ∈ c.R
  · have hn : i ∉ c.t.J₂ p.κ := fun h => (mem_sdiff.mp h).2 (c.sup hR)
    simp [hR,hn,hr hR]
  by_cases h₂ : i ∈ c.t.J₂ p.κ
  · obtain ⟨hj,hn⟩ := mem_sdiff.mp h₂
    have h₁ : i ∉ c.t.J₁ p.κ := fun h => hn (mem_union_right _ h)
    simp [hR,h₂,h₁,hj]
    ring
  by_cases hj : i ∈ J
  · have he : i ∈ c.t.R₀ ∪ c.t.J₁ p.κ := of_not_not fun h => h₂ (mem_sdiff.mpr ⟨hj,h⟩)
    have h₁ := (mem_union.mp he).resolve_left (fun h => hR (c.sub h))
    simp [hR,h₂,hj,h₁]
  · have h₁ : i ∉ c.t.J₁ p.κ := fun h => hj (c.t.sub_J₁ p.κ h)
    simp [hR,h₂,hj,h₁]

theorem delta (j : Fin k) : s.rows.delta J w.z c.ε j =
    s.d.v j ⬝ᵥ c.ξ + s.d.v j ⬝ᵥ c.ζ + s.d.v j ⬝ᵥ c.G := by
  simp only [dotProduct,← sum_add_distrib,← mul_add,← c.split]
  simp [MaxInput.rows,RowData.delta]

def Yb := ∑ g, q.U g *ᵥ
  (LateSign.fixed q.p q.u (fill (p.first c.t c.R) w.z c.α) c.α g +
   LateSign.fixed q.p q.u (fill (c.t.J₂ p.κ) (w.z+c.G) c.β) c.β g).ofLp

def earlier := (univ \ r.X) ∩ (bad c.R w.z p.E c.u ∪ flagged c.R w.z p.Z p.K c.u)

def last := ((univ \ r.X) \ c.earlier).filter fun j =>
  (j ∈ s.q.ordinary ∧ w.fall s.q.ordinary j ∧ 1/32 < |s.d.v j ⬝ᵥ c.Yb / w.g j|) ∨
  1/4 < |s.rows.delta J w.z c.ε j / w.g j|

def signing : Signing s w r where
  hd := p.hd
  incoming := p.incoming
  matchesIn := p.matchesIn
  marked := p.marked
  J := J
  ε := c.ε
  signs := fun i _ => c.eps_abs i
  stopped := p.H
  stopped_sub := p.sub
  reserve := fun j => p.d j/(L N)^40
  reserve_pos := fun j hj => div_pos (p.positive j hj) (pow_pos (by linarith only [p.hL]) _)
  earlier := c.earlier
  last := c.last
  earlier_sub := inter_subset_left
  last_sub := filter_subset _ _
  check := fun _ hj h => mem_filter.mpr ⟨hj,Or.inr h⟩

def parts (endξ : Fin n → ℝ) : c.signing.FallParts where
  ξ := c.ξ
  ζ := c.ζ
  G := c.G
  endξ := endξ
  G₀ζ := p.G₀ *ᵥ c.ζ
  Yb := c.Yb
  split := fun j _ => c.delta j

theorem last_eq (endξ : Fin n → ℝ)
    (h : ∀ j ∈ (univ \ r.X) \ c.earlier, j ∉ c.signing.falls →
      |c.signing.delta j / w.g j| ≤ 1/4) :
    c.signing.last = (c.parts endξ).lastList := by
  ext j
  have hh : j ∈ (univ \ r.X) \ c.earlier → 1/4 < |c.signing.delta j/w.g j| →
      j ∈ c.signing.falls := fun hj hh => by_contra fun hn => hh.not_ge (h j hj hn)
  change j ∈ c.last ↔ j ∈ _
  rw [Signing.FallParts.lastList,mem_filter,mem_sdiff,Signing.falls,mem_filter,mem_sdiff]
  simp only [Signing.falls,Signing.fallRatio,Signing.delta,parts,
    signing,last,mem_filter,mem_sdiff,mem_univ,true_and] at hh ⊢
  tauto

end Slicing.Paper.Reserved.Data.Choice
end
end

@[expose] public section

/-! # §9.1. The first failure count and the errors of the successful rows -/
noncomputable section
namespace Slicing.Paper.Reserved.Data
open Matrix Finset
open scoped Classical
open Slicing.Body (signingConstant signingConstant_pos)
variable {N n k b : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows} (p : Data q r)

def reserveFactor := 2*((p.l₀:ℝ)+1/p.κ^2)
def fullRate := p.rate + 5*83000*p.reserveFactor/p.K^2

theorem rate_nn : 0 ≤ p.rate := by
  have hδ := p.hδ
  have hκ := p.hκ
  have hc := signingConstant_pos
  have hl := zero_lt_one.trans_le (show 1 ≤ L N by linarith only [p.hL])
  have hh := coeff_nn p.l₀ p.δ
  unfold rate First.rate radiusBound
  positivity

theorem fullRate_nn : 0 ≤ p.fullRate := by
  have hr := p.rate_nn
  unfold fullRate reserveFactor
  positivity

namespace Choice
variable {p} (c : p.Choice)

theorem reserve_count : (c.R.card:ℝ) ≤ p.reserveFactor*c.signing.X := by
  have h : (p.H.card:ℝ) ≤ c.signing.X := Nat.cast_le.mpr (card_le_card p.sub)
  rw [reserveFactor,mul_assoc]
  exact c.card.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num))

theorem missed_eq : c.signing.missed =
    failed p.H s.d.v p.d c.R w.z (L N)
      (fun j => w.g j + s.d.v j ⬝ᵥ c.ξ₁) c.G (fun j => s.d.v j ⬝ᵥ c.ξ₂) c.u := by
  apply filter_congr
  intro j _
  change |w.g j + s.rows.delta J w.z c.ε j| < p.d j / (L N)^40 ↔
    |w.g j + s.d.v j ⬝ᵥ c.ξ₁ + s.d.v j ⬝ᵥ c.ζ + s.d.v j ⬝ᵥ c.G + s.d.v j ⬝ᵥ c.ξ₂|
      < p.d j / (L N)^40
  rw [c.delta,ξ,dotProduct_add]
  ring_nf

theorem earlier_count :
    (c.signing.missed.card:ℝ) + c.signing.earlier.card ≤ p.fullRate*c.signing.X := by
  have he : (c.signing.earlier.card:ℝ) ≤ ((bad c.R w.z p.E c.u).card:ℝ) +
      (flagged c.R w.z p.Z p.K c.u).card := by
    exact_mod_cast (card_le_card (show c.signing.earlier ⊆
      bad c.R w.z p.E c.u ∪ flagged c.R w.z p.Z p.K c.u from inter_subset_right)).trans
      (card_union_le _ _)
  have hf := flagged_count c.bounds p.hK
  have hu : (p.H.card:ℝ) ≤ c.signing.X := Nat.cast_le.mpr (card_le_card p.sub)
  have hm : (c.signing.missed.card:ℝ) + (bad c.R w.z p.E c.u).card ≤ p.rate*c.signing.X := by
    rw [c.missed_eq]
    exact c.failures.trans (mul_le_mul_of_nonneg_left hu p.rate_nn)
  rw [fullRate,add_mul]
  refine (add_le_add le_rfl he).trans ?_
  rw [← add_assoc]
  refine add_le_add hm (hf.trans ?_)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left c.reserve_count (by norm_num))
    (by norm_num)) (sq_nonneg _)).trans_eq (by ring)

theorem not_flagged (j : Fin k) (hj : j ∈ c.signing.falls \ c.signing.earlier) :
    j ∉ flagged c.R w.z p.Z p.K c.u := by
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hj
  exact fun h => hn (mem_inter.mpr ⟨mem_sdiff.mpr
    ⟨mem_univ _,(mem_sdiff.mp (mem_filter.mp hd).1).2⟩,mem_union_right _ h⟩)

theorem normalized_le {j} (hj : j ∈ (univ \ r.X) \ c.signing.earlier) (i : Fin 4) :
    |p.Z i j ⬝ᵥ c.ζ| ≤ p.K := by
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  exact le_of_not_gt fun he => hn (mem_inter.mpr ⟨hj,mem_union_right _
    (mem_filter.mpr ⟨mem_univ _,i,he⟩)⟩)

theorem auxiliary (j : Fin p.rows) : |p.B j ⬝ᵥ c.ξ| ≤ 4*signingConstant := by
  rw [ξ,dotProduct_add]
  exact (abs_add_le _ _).trans ((add_le_add (c.hαB j) (c.hβB j)).trans_eq (by ring))

theorem orientation : q.c ⬝ᵥ c.ξ ≤ 0 := by
  rw [ξ,dotProduct_add]
  exact add_nonpos c.hα.orient c.hβ.orient

theorem gaussian (j) : |p.U j ⬝ᵥ c.G| ≤ 1/6 := c.hg.2 j

theorem exceptional {j} (hj : j ∈ (univ \ r.X) \ c.signing.earlier) :
    |p.E j ⬝ᵥ (c.ξ + c.ζ + c.G)| ≤ 1 := by
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  have hz : |p.E j ⬝ᵥ c.ζ| ≤ 1/2 :=
    le_of_not_gt fun he => hn (mem_inter.mpr ⟨hj,mem_union_left _
      (mem_filter.mpr ⟨mem_univ _,he⟩)⟩)
  have hg : |p.E j ⬝ᵥ c.G| ≤ 1/6 := by
    rcases p.hEU j with h|h
    · rw [h]; exact c.gaussian j
    · rw [h,zero_dotProduct,abs_zero]; norm_num
  rw [ξ,dotProduct_add,dotProduct_add,dotProduct_add]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (c.hαE j) (c.hβE j))) hz)) hg).trans (by norm_num))

end Choice
end Slicing.Paper.Reserved.Data
end
end

@[expose] public section

/-! # §9.1. Uniformly small first failure rate

The absolute constants from the covariance and discrepancy theorems
are absorbed in the cap and cutoff choices. All choices are independent
of the price and of the number of rows. -/
noncomputable section
namespace Slicing.Paper.Reserved
open Slicing.Body (signingConstant signingConstant_pos)
variable {l₀ : ℕ} {δ κ cw K L η ε : ℝ}

def totalRate (l₀ : ℕ) (δ κ cw K L : ℝ) :=
  First.rate l₀ δ κ (2*signingConstant*κ) L cw +
    5*83000*(2*((l₀:ℝ)+1/κ^2))/K^2

theorem totalRate_le (hη : 0 < η) (hη' : η ≤ 1) (hε : 2000000*η ≤ ε)
    (hl : (1/η)^2 ≤ (l₀:ℝ)) (hδ : 0 < δ) (hδ' : 6*δ ≤ η)
    (hκ : 2*signingConstant*κ ≤ η) (hL : 1/η ≤ L)
    (hcw : 2*((l₀:ℝ)+1/κ^2)*cw^2 ≤ η) (hK : (2*((l₀:ℝ)+1/κ^2))/K^2 ≤ η) :
    totalRate l₀ δ κ cw K L ≤ ε := by
  have hL1 : 1 ≤ L := ((one_le_div hη).mpr hη').trans hL
  have h₁ : 1/Real.sqrt (l₀:ℝ) ≤ η := by
    have h := Real.le_sqrt_of_sq_le hl
    exact (one_div_le_one_div_of_le (by positivity) h).trans_eq (one_div_one_div _)
  have hc : coeff l₀ δ ≤ η := max_le h₁ hδ'
  have hp (m : ℕ) (hm : m ≠ 0) : 1/L^m ≤ η := by
    exact (one_div_le_one_div_of_le (by positivity)
      (hL.trans (le_self_pow₀ hL1 hm))).trans_eq (one_div_one_div _)
  have hd : δ^2 ≤ η := by
    have hh := pow_le_pow_left₀ hδ.le (by linarith only [hδ,hδ'] : δ ≤ η) 2
    exact hh.trans (by rw [sq]; exact mul_le_of_le_one_right hη.le hη')
  unfold totalRate First.rate radiusBound
  have h10 := hp 10 (by decide)
  have h20 := hp 20 (by decide)
  have h40 := hp 40 (by decide)
  simp only [div_eq_mul_inv] at h10 h20 h40 hcw hK ⊢
  linarith only [h10,h20,h40,hδ',hκ,hcw,hK,hc,hd,hε,hη]

theorem exists_tuning (hε : 0 < ε) :
    ∃ (l₀ : ℕ) (δ κ cw₀ K₀ L₀ : ℝ),
      0 < l₀ ∧ 0 < δ ∧ δ ≤ 1/6 ∧ 0 < κ ∧ 0 < cw₀ ∧ 12*signingConstant*cw₀ ≤ 1 ∧
      0 < K₀ ∧ 2 ≤ L₀ ∧ ∀ {cw K L : ℝ}, 0 ≤ cw → cw ≤ cw₀ → K₀ ≤ K → L₀ ≤ L →
        totalRate l₀ δ κ cw K L ≤ ε := by
  let t := min 1 (ε/2000000)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have htε : 2000000*t ≤ ε := by
    have h : t ≤ ε/2000000 := min_le_right _ _
    linarith only [h]
  obtain ⟨l,hl⟩ := exists_nat_gt ((1/t)^2)
  have hl' : 0 < l := by exact_mod_cast (sq_nonneg _).trans_lt hl
  have hc := signingConstant_pos
  let k := t/(2*signingConstant)
  have hk : 0 < k := by unfold k; positivity
  have he : 2*signingConstant*k ≤ t := (mul_div_cancel₀ t (by positivity :
    2*signingConstant ≠ 0)).le
  let F := 2*((l:ℝ)+1/k^2)
  have hF : 0 < F := by unfold F; positivity
  let W := min (1/(12*signingConstant)) (Real.sqrt (t/F))
  have hW : 0 < W := by unfold W; positivity
  have hW' : 12*signingConstant*W ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity :
      0 ≤ 12*signingConstant)).trans_eq (mul_div_cancel₀ _ (by positivity))
  refine ⟨l,t/6,k,W,Real.sqrt (F/t),max 2 (1/t),hl',by positivity,
    by linarith only [ht'],hk,hW,hW',by positivity,le_max_left _ _,?_⟩
  intro cw K L hcw hcw' hK hL
  apply totalRate_le ht ht' htε hl.le (by positivity) (by linarith) he
    ((le_max_right _ _).trans hL)
  · have hbound : cw^2 ≤ t/F :=
      (Real.le_sqrt hcw (by positivity)).mp (hcw'.trans (min_le_right _ _))
    rw [mul_comm]
    exact (le_div_iff₀ hF).mp hbound
  · have hpos : 0 < K := (Real.sqrt_pos.mpr (div_pos hF ht)).trans_le hK
    have hbound : F/t ≤ K^2 := (Real.sqrt_le_iff.mp hK).2
    rw [div_le_iff₀ (sq_pos_of_pos hpos),mul_comm t]
    exact (div_le_iff₀ ht).mp hbound

namespace Data
variable {N n k b : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows} {p : Data q r}

theorem Choice.earlier_small (c : p.Choice)
    (h : totalRate p.l₀ p.δ p.κ p.cw p.K (Slicing.L N) ≤ ε) :
    (c.signing.missed.card:ℝ) + c.signing.earlier.card ≤ ε*c.signing.X :=
  c.earlier_count.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

end Data
end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9.1, page 22. The reserved terminal and G₁ errors

Use the energy of G₁ζ with the adjustable Cauchy inequality at L².
The terminal absolute sum is controlled by its separate estimate in
(53). No absolute first moment of G₀ζ is required. -/
noncomputable section
namespace Slicing.Paper.SignedFall
open Finset
variable {L t s A X W V a : ℝ} {k : ℕ} {K : Finset (Fin k)}

private theorem abs_young (hl : 0 < L) (x : ℝ) :
    |x| ≤ 1/L^2 + L^2*x^2 := by
  have h := sq_nonneg (1-L^2*|x|)
  rw [sub_sq,mul_pow,sq_abs] at h
  field_simp
  linarith only [h,mul_nonneg (sq_nonneg L) (abs_nonneg x)]

private theorem g1_term (ht : 1 ≤ t) (hst : s ≤ t) (hs : 1 ≤ s) (hL : t^3 ≤ L)
    (hV : 0 ≤ V) (hX : 0 ≤ X) :
    L^2*(V/L^110 + X/L^14) ≤ V/L^2 + X/s := by
  have hl1 := (one_le_pow₀ ht (n:=3)).trans hL
  have hl := zero_lt_one.trans_le hl1
  have hsl := hst.trans ((le_self_pow₀ ht (by decide : 3 ≠ 0)).trans hL)
  rw [mul_add]
  apply add_le_add
  · calc
      _ ≤ L^2*(V/L^4) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hV (by positivity) (pow_le_pow_right₀ hl1 (by decide)))
        (sq_nonneg _)
      _ = _ := by field_simp
  · calc
      _ ≤ L^2*(X/L^3) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hX (by positivity) (pow_le_pow_right₀ hl1 (by decide)))
        (sq_nonneg _)
      _ = X/L := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hX (zero_lt_one.trans_le hs) hsl

theorem reserve_estimates (v z G b : Fin k → ℝ)
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hst : s ≤ t) (hL : t^3 ≤ L)
    (ha : 1/L ≤ a) (hV : 0 ≤ V) (hX : 0 ≤ X) (hA : 0 ≤ A)
    (hW : t^2*(a*V) ≤ W) (hk : (K.card:ℝ) ≤ A*V)
    (he : ∀ j ∈ K, v j - z j = G j + b j)
    (hz : (∑ j ∈ K, (z j)^2) ≤ A*(X/s))
    (hG : (∑ j ∈ K, (G j)^2) ≤ A*(V/L^110 + X/L^14))
    (hb : (∑ j ∈ K, (b j)^2) ≤ A*(V/L^3))
    (hb' : (∑ j ∈ K, |b j|)^2 ≤ A^2*(V/L^3)*X) :
    (∑ j ∈ K, |v j - z j|) ≤ 3*A*scale t s X W ∧
    (∑ j ∈ K, (v j)^2) ≤ 9*A*(X/s+W/(t^3*s)) := by
  have hl1 := (one_le_pow₀ ht (n:=3)).trans hL
  have hl := zero_lt_one.trans_le hl1
  have htp := zero_lt_one.trans_le ht
  have hsp := zero_lt_one.trans_le hs
  have hw : 0 ≤ W := (mul_nonneg (sq_nonneg _)
    (mul_nonneg ((by positivity : 0 ≤ 1/L).trans ha) hV)).trans hW
  have hts : t*s ≤ L := (mul_le_mul_of_nonneg_left hst htp.le).trans
    ((sq t).symm.le.trans ((pow_le_pow_right₀ ht (by decide : 2 ≤ 3)).trans hL))
  have h₁ : V/L^2 ≤ W/(t^3*s) := by
    apply (le_div_iff₀ (by positivity : 0 < t^3*s)).mpr
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ha hV) (sq_nonneg t)).trans hW)
    calc
      _ = t^2*(1/L*(V*(t*s/L))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hV ((div_le_one hl).mpr hts)) (by positivity)) (sq_nonneg _)
  let Q := X/s+W/(t^3*s)
  have hq : 0 ≤ Q := by unfold Q; positivity
  have hv : V/L^2 ≤ Q := h₁.trans (le_add_of_nonneg_left (by positivity))
  have hv' : V/L^3 ≤ Q :=
    (div_le_div_of_nonneg_left hV (by positivity) (pow_le_pow_right₀ hl1 (by decide))).trans hv
  have he' := (small_terms ht hs hst hX hw).1
  have hx : X ≤ scale t s X W := (le_add_of_nonneg_right (by positivity)).trans he'
  have hqs : Q ≤ scale t s X W := (add_le_add (div_le_self hX hs) le_rfl).trans he'
  have hG' : L^2*(∑ j ∈ K, (G j)^2) ≤ A*Q := by
    refine (mul_le_mul_of_nonneg_left hG (sq_nonneg L)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((g1_term ht hst hs hL hV hX).trans
      (by unfold Q; rw [add_comm]; exact add_le_add le_rfl h₁)) hA
  constructor
  · have hg : (∑ j ∈ K, |G j|) ≤ 2*A*Q := by
      have hh := sum_le_sum (s:=K) (fun j _ => abs_young hl (G j))
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hh
      have h₀ : K.card*(1/L^2) ≤ A*Q := calc
        _ ≤ A*V*(1/L^2) := mul_le_mul_of_nonneg_right hk (by positivity)
        _ = A*(V/L^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hv hA
      linarith only [hh,hG',h₀]
    have hx' : (∑ j ∈ K, |b j|) ≤ A*scale t s X W := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hA (hX.trans hx))
      rw [mul_pow,sq (scale _ _ _ _),← mul_assoc]
      exact hb'.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hv'.trans hqs)
        (sq_nonneg A)) hx hX (mul_nonneg (sq_nonneg _) (hX.trans hx)))
    have hsum := sum_le_sum (s:=K) fun j hj =>
      (congrArg abs (he j hj)).trans_le (abs_add_le _ _)
    rw [sum_add_distrib] at hsum
    linarith only [hsum,hx',hg,mul_le_mul_of_nonneg_left hqs hA]
  · have hu : (∑ j ∈ K, (G j)^2) ≤ A*Q :=
      (le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _)
        (one_le_pow₀ hl1 (n:=2))).trans hG'
    have hz' := hz.trans (mul_le_mul_of_nonneg_left
      (show X/s ≤ Q from le_add_of_nonneg_right (by positivity)) hA)
    have hb₀ := hb.trans (mul_le_mul_of_nonneg_left hv' hA)
    have hj (j) (hj : j ∈ K) :
        (v j)^2 ≤ 3*((z j)^2+(G j)^2+(b j)^2) := by
      rw [sub_eq_iff_eq_add.mp (he j hj)]
      linarith only [sq_nonneg (z j-G j),sq_nonneg (z j-b j),sq_nonneg (G j-b j)]
    have hsum := sum_le_sum hj
    rw [← mul_sum,sum_add_distrib,sum_add_distrib] at hsum
    change _ ≤ 9*A*Q
    linarith only [hsum,hu,hz',hb₀]

end Slicing.Paper.SignedFall
end
end

@[expose] public section

/-! # §9.1. The terminal contribution of the fourth normalized list in (53) -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset
variable {N n k : ℕ} {ι : Type*} {D : ℝ}

theorem terminal_d (q : Groups N k ι) (hD : 1 < D) :
    (eta N D/L N^2)^2*q.mStar ≤ q.M/L N^3 := by
  have ht := q.tp
  have hl := zero_lt_one.trans_le q.hl
  have hm := zero_le_one.trans q.hm
  have hs := slack_gt_one (by linarith only [q.ht] : 1 < T N) hD
  have hstar : q.mStar ≤ q.M*L N*T N := by
    rw [Groups.mStar]
    split
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q.hcube hm) ht.le).trans'
        (by rw [mul_assoc,← pow_succ])
    exact le_rfl
  refine (mul_le_mul_of_nonneg_left hstar (sq_nonneg _)).trans ?_
  rw [eta,div_pow,div_pow,mul_pow,Real.sq_sqrt ht.le]
  have hs' := zero_lt_one.trans hs
  apply le_trans (b:=q.M/L N^3/(slack N D)^2)
  · exact le_of_eq (by field_simp)
  exact div_le_self (by positivity) (one_le_pow₀ hs.le)

/-- Uniform absolute constants for the four reserved estimates. -/
def reserveCoeff (B C K M M₀ : ℝ) :=
  300000 + 20*B + M + M*M₀*K^2 + 415000*B*M*M₀ +
    622500*B*C + 103750*B*(2+68*C)^2

theorem coeff_bounds {B C K M M₀ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (h₀ : 0 ≤ M₀) :
    300000 ≤ reserveCoeff B C K M M₀ ∧ 20*B ≤ reserveCoeff B C K M M₀ ∧
    M ≤ reserveCoeff B C K M M₀ ∧ M*M₀*K^2 ≤ reserveCoeff B C K M M₀ ∧
    415000*B*M*M₀ ≤ (reserveCoeff B C K M M₀)^2 ∧
    622500*B*C ≤ reserveCoeff B C K M M₀ ∧
    103750*B*(2+68*C)^2 ≤ (reserveCoeff B C K M M₀)^2 := by
  have h1 : 0 ≤ 20*B := by positivity
  have h2 : 0 ≤ M*M₀*K^2 := by positivity
  have h3 : 0 ≤ 415000*B*M*M₀ := by positivity
  have h4 : 0 ≤ 622500*B*C := by positivity
  have h5 : 0 ≤ 103750*B*(2+68*C)^2 := by positivity
  have hs : 1 ≤ reserveCoeff B C K M M₀ := by unfold reserveCoeff; linarith
  have hq := le_self_pow₀ hs (by decide : (2:ℕ) ≠ 0)
  unfold reserveCoeff at *
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

variable {G₀ G₁ : Matrix (Fin k) (Fin n) ℝ} {R : Finset (Fin n)}
    {x : Fin n → ℝ} {Z : Fin 4 → Fin k → Fin n → ℝ} {v : Vertex R.card}
    {s : MaxInput N n k ι} {w : Move s.data} {r : Proposal s.q s.rows}
    {u : Signing s w r} {B C K M a d : ℝ}

def terminalRow (_u : Signing s w r) (R : Finset (Fin n)) (x : Fin n → ℝ)
    (Z : Fin 4 → Fin k → Fin n → ℝ) (v : Vertex R.card) (d : ℝ) (j : Fin k) :=
  (s.target j / w.g j)*(d*(Z 3 j ⬝ᵥ error R x v))

theorem Bounds.terminal (h : Bounds G₀ G₁ R x (L N) a C w.V (T N^(varsigma N D)) Z v)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M) (hv : 0 ≤ w.V)
    (hR : (R.card:ℝ) ≤ B*u.X) (hd : d^2*s.q.mStar ≤ s.q.M/L N^3)
    (hflag : ∀ j ∈ u.falls \ u.earlier, j ∉ flagged R x Z K v)
    (h₃₅ : (∑ j ∈ u.falls, (s.target j / w.g j)^2) ≤ M*(s.q.mStar*w.V)) :
    (∑ j ∈ u.falls \ u.earlier, (terminalRow u R x Z v d j)^2) ≤
        reserveCoeff B C K M s.q.M*(w.V/L N^3) ∧
    (∑ j ∈ u.falls \ u.earlier, |terminalRow u R x Z v d j|)^2 ≤
        (reserveCoeff B C K M s.q.M)^2*(w.V/L N^3)*u.X := by
  let I := u.falls \ u.earlier
  let b (j) := s.target j / w.g j
  let z (j) := Z 3 j ⬝ᵥ error R x v
  have hm := zero_le_one.trans s.q.hm
  have hl := zero_lt_one.trans_le s.q.hl
  have hx : 0 ≤ u.X := Nat.cast_nonneg _
  obtain ⟨_,_,_,hc,hc',_⟩ := coeff_bounds (K:=K) hB hC hM hm
  have ht : d^2*(∑ j ∈ I, b j^2) ≤ M*s.q.M*(w.V/L N^3) := by
    have hb : (∑ j ∈ I, b j^2) ≤ M*(s.q.mStar*w.V) :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)).trans h₃₅
    calc
      _ ≤ d^2*(M*(s.q.mStar*w.V)) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = (d^2*s.q.mStar)*(M*w.V) := by ring
      _ ≤ (s.q.M/L N^3)*(M*w.V) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by ring
  constructor
  · have he (j) (hj : j ∈ I) :
        (terminalRow u R x Z v d j)^2 ≤ K^2*(d^2*b j^2) := by
      have hz : |z j| ≤ K := le_of_not_gt fun h =>
        hflag j hj (mem_filter.mpr ⟨mem_univ _,3,h⟩)
      have hz' := pow_le_pow_left₀ (abs_nonneg _) hz 2
      rw [sq_abs] at hz'
      change (b j*(d*z j))^2 ≤ _
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hz' (by positivity))
    refine (sum_le_sum he).trans ?_
    rw [← mul_sum,← mul_sum]
    refine (mul_le_mul_of_nonneg_left ht (sq_nonneg K)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hc (by positivity))
  · have hz : (∑ j ∈ I, (z j)^2) ≤ 415000*B*u.X := by
      have hsum : (∑ j ∈ I, (z j)^2) ≤ quad53 R x Z v := by
        refine (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun _ _ _ => sq_nonneg _)).trans ?_
        exact single_le_sum (f:=fun l => ∑ j, (Z l j ⬝ᵥ error R x v)^2)
          (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ (3:Fin 4))
      linarith only [hsum,h.normalized,hR]
    have hcs := sum_mul_sq_le_sq_mul_sq I (fun j => |d*b j|) (fun j => |z j|)
    simp only [sq_abs,mul_pow,← mul_sum] at hcs
    have he (j) : |terminalRow u R x Z v d j| = |d*b j| * |z j| := by
      rw [← abs_mul]
      exact congrArg abs (show b j*(d*z j) = _ by ring)
    simp_rw [he]
    refine hcs.trans ((mul_le_mul ht hz (by positivity) (by positivity)).trans ?_)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ w.V/L N^3)) hx)

end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9.1. From the common reserved outcome to the four signed tests -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset SignedFall
variable {N n k : ℕ} {ι : Type*} {D : ℝ}
  {G₀ G₁ : Matrix (Fin k) (Fin n) ℝ} {R : Finset (Fin n)}
  {x : Fin n → ℝ} {Z : Fin 4 → Fin k → Fin n → ℝ} {v : Vertex R.card}
  {s : MaxInput N n k ι} {w : Move s.data} {r : Proposal s.q s.rows}
  {u : Signing s w r} {p : u.FallParts} {o : OrderData N n k}
  {B C K M a d A : ℝ}

namespace Bounds
variable (h : Bounds G₀ G₁ R x (L N) a C w.V (T N^(varsigma N D)) Z v)
include h

theorem matrix_estimates (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hv : 0 ≤ w.V) (hR : (R.card:ℝ) ≤ B*u.X)
    (ha : a^2 ≤ s.W w o/(T N^3*(T N^(varsigma N D))^2))
    (h₀ : p.G₀ζ = G₀ *ᵥ error R x v)
    (ho : ∀ j ∉ u.falls, (G₀ *ᵥ error R x v) j = 0) :
    (∑ j ∈ u.falls, (p.G₀ζ j)^2) ≤ reserveCoeff B C K M s.q.M*(u.X/T N^(varsigma N D)) ∧
    (∑ j ∈ u.falls, p.G₀ζ j)^2 ≤
      (reserveCoeff B C K M s.q.M)^2*(s.W w o*u.X/(T N*(T N^(varsigma N D))^2)) ∧
    (∑ j ∈ u.falls \ u.earlier, (G₁ *ᵥ error R x v) j ^ 2) ≤
      reserveCoeff B C K M s.q.M*(w.V/L N^110 + u.X/L N^14) := by
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have hs := Real.rpow_pos_of_pos ht (varsigma N D)
  have hx : 0 ≤ u.X := Nat.cast_nonneg _
  have hw : 0 ≤ s.W w o := by
    have hn := (sq_nonneg a).trans ha
    simpa only [zero_mul] using (le_div_iff₀ (by positivity)).mp hn
  obtain ⟨hc₁,hc₂,_,_,_,hc₃,hc₄⟩ := coeff_bounds (K:=K) hB hC hM (zero_le_one.trans s.q.hm)
  rw [h₀]
  refine ⟨?_,?_,?_⟩
  · refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (h.small.trans ?_)
    have he := mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ C/T N^(varsigma N D))
    have hf := mul_le_mul_of_nonneg_right hc₃ (by positivity : 0 ≤ u.X/T N^(varsigma N D))
    simp only [div_eq_mul_inv] at he hf ⊢
    linarith only [he,hf]
  · rw [sum_subset (subset_univ _) (fun j _ hj => ho j hj)]
    refine h.signed.trans ?_
    change 5*(20750*R.card*((2+68*C)*T N*a)^2) ≤ _
    calc
      _ ≤ 5*(20750*(B*u.X)*((2+68*C)*T N*a)^2) := by gcongr
      _ = (103750*B*(2+68*C)^2)*(T N^2*u.X)*a^2 := by ring
      _ ≤ (103750*B*(2+68*C)^2)*(T N^2*u.X)*
          (s.W w o/(T N^3*(T N^(varsigma N D))^2)) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      _ = (103750*B*(2+68*C)^2)*(s.W w o*u.X/(T N*(T N^(varsigma N D))^2)) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc₄ (by positivity)
  · refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (h.large.trans ?_)
    have he := div_le_div_of_nonneg_left hv (by positivity : 0 < L N^110)
      (pow_le_pow_right₀ s.q.hl (by decide : 110 ≤ 162))
    have hr := div_le_div_of_nonneg_right hR (by positivity : 0 ≤ L N^14)
    have h₁ := mul_le_mul_of_nonneg_right hc₁ (by positivity : 0 ≤ w.V/L N^110)
    have h₂ := mul_le_mul_of_nonneg_right hc₂ (by positivity : 0 ≤ u.X/L N^14)
    simp only [div_eq_mul_inv] at he hr h₁ h₂ ⊢
    linarith only [he,hr,h₁,h₂]

/-- G₀ and G₁ have one row for each original row, with zeros outside D.
The fourth list in (53) is indexed by 3. -/
theorem fall_estimates (hD : 1 < D) (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hv : 0 ≤ w.V) (hR : (R.card:ℝ) ≤ B*u.X)
    (hA : 9*reserveCoeff B C K M s.q.M ≤ A)
    (hmin : 1/L N ≤ s.d.a) (hW : T N^2*(s.d.a*w.V) ≤ s.W w o)
    (ha : a^2 ≤ s.W w o/(T N^3*(T N^(varsigma N D))^2))
    (h₀ : p.G₀ζ = G₀ *ᵥ error R x v)
    (ho : ∀ j ∉ u.falls, (G₀ *ᵥ error R x v) j = 0)
    (hsplit : ∀ j ∈ u.falls, p.tail j = (G₁ *ᵥ error R x v) j +
      (s.target j/w.g j)*(d*(Z 3 j ⬝ᵥ error R x v)))
    (hd : d^2*s.q.mStar ≤ s.q.M/L N^3)
    (hflag : ∀ j ∈ u.falls \ u.earlier, j ∉ flagged R x Z K v)
    (hcount : (u.falls.card:ℝ) ≤ M*w.V)
    (h₃₅ : (∑ j ∈ u.falls, (s.target j / w.g j)^2) ≤ M*(s.q.mStar*w.V)) :
    (∑ j ∈ u.falls, (p.G₀ζ j)^2) ≤ A*(u.X/T N^(varsigma N D)) ∧
    (∑ j ∈ u.falls, p.G₀ζ j)^2 ≤ A^2*(s.W w o*u.X/(T N*(T N^(varsigma N D))^2)) ∧
    (∑ j ∈ u.falls \ u.earlier, |p.tail j|) ≤
      A*scale (T N) (T N^(varsigma N D)) u.X (s.W w o) ∧
    (∑ j ∈ u.falls \ u.earlier, (u.fallRatio p.ζ j)^2) ≤
      A*(u.X/T N^(varsigma N D)+s.W w o/(T N^3*T N^(varsigma N D))) := by
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have hs := Real.rpow_pos_of_pos ht (varsigma N D)
  have hx : 0 ≤ u.X := Nat.cast_nonneg _
  have hw := (mul_nonneg (sq_nonneg _) (mul_nonneg
    ((by positivity : 0 ≤ 1/L N).trans hmin) hv)).trans hW
  have hm := (coeff_bounds (K:=K) hB hC hM (zero_le_one.trans s.q.hm)).2.2.1
  have hc := hM.trans hm
  have hc' : reserveCoeff B C K M s.q.M ≤ A := by linarith only [hA,hc]
  have hT : 1 < T N := by linarith only [s.q.ht]
  have hσ : 1 ≤ T N^(varsigma N D) := Real.one_le_rpow s.q.tg (varsigma_bounds hT hD).1.le
  have hσ' : T N^(varsigma N D) ≤ T N := (Real.rpow_le_rpow_of_exponent_le s.q.tg
    ((varsigma_bounds hT hD).2.trans (by norm_num : (1:ℝ)/8 ≤ 1))).trans_eq (Real.rpow_one _)
  obtain ⟨h₁,h₂,h₃⟩ := h.matrix_estimates (K:=K) hB hC hM hv hR ha h₀ ho
  obtain ⟨h₄,h₅⟩ := h.terminal hB hC hM hv hR hd hflag h₃₅
  have h₆ := reserve_estimates (K:=u.falls \ u.earlier)
    (u.fallRatio p.ζ) p.G₀ζ (G₁ *ᵥ error R x v) (terminalRow u R x Z v d)
    s.q.tg hσ hσ' s.q.hcube hmin hv hx hc hW
    ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans
      (hcount.trans (mul_le_mul_of_nonneg_right hm hv)))
    (fun j hj => hsplit j (mem_sdiff.mp hj).1)
    ((sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)).trans h₁)
    h₃ h₄ h₅
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hc' (by positivity)),
    h₂.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hc' 2) (by positivity)),
    h₆.1.trans (mul_le_mul_of_nonneg_right (by linarith only [hA,hc])
      (by unfold scale; positivity)),h₆.2.trans (mul_le_mul_of_nonneg_right hA (by positivity))⟩

end Bounds
end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9.1, page 24. Equations (59) and (60) on successful unmarked falls -/
noncomputable section
namespace Slicing.Paper.Signing.FallBounds
open Finset Matrix SignedFall
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {u : Signing s w r} {p : u.FallParts}
  {o : OrderData N n k} {D A θ δ : ℝ} {Y : Fin n → ℝ}
  (h : u.FallBounds p o D A θ δ Y)
include h

private theorem sigma : 1 ≤ T N^(varsigma N D) ∧ T N^(varsigma N D) ≤ T N := by
  have ht : 1 < T N := by linarith only [s.q.ht]
  obtain ⟨hl,hu⟩ := varsigma_bounds ht h.hD
  refine ⟨Real.one_le_rpow s.q.tg hl.le,?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le s.q.tg
    (show varsigma N D ≤ 1 by linarith only [hu])).trans_eq (Real.rpow_one _)

private theorem nonneg : 0 ≤ s.W w o := by
  have hl : 0 < L N := by linarith only [s.q.hl]
  exact (mul_nonneg (sq_nonneg _) (mul_nonneg
    ((by positivity : 0 ≤ 1/L N).trans h.ha) h.hV)).trans h.hW

theorem y_small {j : Fin k} (hj : j ∈ u.passingFalls) : |u.fallRatio Y j| ≤ 1/16 := by
  have he : u.fallRatio Y j = u.fallRatio p.Yb j + u.fallRatio (Y-p.Yb) j := by
    unfold fallRatio
    rw [dotProduct_sub]
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add (h.fixed j hj)
    (h.variable_part j hj)).trans_eq (by norm_num))

theorem omitted :
    ((u.falls \ u.passingFalls).card:ℝ) ≤
      2*A*scale (T N) (T N^(varsigma N D)) u.X (s.W w o) := by
  have hx : 0 ≤ u.X := Nat.cast_nonneg _
  have ht := s.q.tp
  have hs := h.sigma
  have hp := zero_lt_one.trans_le hs.1
  have hw := h.nonneg
  have hA := zero_le_one.trans h.hA
  have he := (small_terms s.q.tg hs.1 hs.2 hx hw).1
  have h₁ : u.X ≤ scale (T N) (T N^(varsigma N D)) u.X (s.W w o) :=
    (le_add_of_nonneg_right (by positivity)).trans he
  have h₂ := h.last.trans (mul_le_mul_of_nonneg_left
    ((add_le_add (div_le_self hx hs.1) le_rfl).trans he) hA)
  have h₃ := h.earlier.trans ((le_mul_of_one_le_left hx h.hA).trans
    (mul_le_mul_of_nonneg_left h₁ hA))
  exact u.fall_omitted.trans ((add_le_add h₃ h₂).trans_eq (by ring))

private theorem energy :
    (∑ j ∈ u.falls, ((u.fallRatio p.ξ j)^2+(u.fallRatio p.endξ j)^2+(p.G₀ζ j)^2)) ≤
      A*scale (T N) (T N^(varsigma N D)) u.X (s.W w o) := by
  have hs := h.sigma
  have he := (small_terms s.q.tg hs.1 hs.2 (show 0 ≤ u.X from Nat.cast_nonneg _) h.nonneg).2
  rw [sum_add_distrib,sum_add_distrib]
  refine (add_le_add h.eq54 h.reserve_sq).trans ?_
  rw [← mul_add,add_comm (s.W w o / _)]
  exact mul_le_mul_of_nonneg_left he (zero_le_one.trans h.hA)

theorem linear (f : Fin k → ℝ) (hf : ∀ j ∈ u.passingFalls, |f j / s.target j| ≤ δ) :
    (∑ j ∈ u.passingFalls, |f j/w.g j|) ≤
      A*scale (T N) (T N^(varsigma N D)) u.X (s.W w o) := by
  have he (j) (hj : j ∈ u.passingFalls) :
      |f j/w.g j| ≤ δ*|s.target j/w.g j| := by
    have he := mul_le_mul_of_nonneg_right (hf j hj) (abs_nonneg (s.target j/w.g j))
    rwa [← abs_mul,div_mul_div_cancel₀ (u.fall_target (u.passing_sub hj)).ne'] at he
  have hc := (sum_le_sum_of_subset_of_nonneg u.passing_sub
    (fun j _ _ => abs_nonneg (s.target j/w.g j))).trans h.eq35
  have hs := small_linear s.q.tp (zero_lt_one.trans_le h.sigma.1)
    (by linarith only [s.q.hl] : 0 < L N)
    (show 0 ≤ u.X from Nat.cast_nonneg _) h.hV h.ha h.hW h.tolerance
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hc h.hd).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs (zero_le_one.trans h.hA)

/-- The coefficient C is arbitrary and nonnegative. Constants depend
linearly on C and on the common constant A in the input estimates. -/
theorem eq59 {C : ℝ} (hC : 0 ≤ C) :
    (∑ j ∈ u.passingFalls, (-2*(u.delta j/w.g j - u.fallRatio Y j) +
      C*((u.delta j/w.g j)^2+(u.fallRatio Y j)^2))) ≤
    (13+11*C)*A*(T N^(1-varsigma N D)*u.X + T N^(-2-varsigma N D)*s.W w o) := by
  have he := signed_sum (fun j => u.delta j/w.g j) (u.fallRatio Y)
    (u.fallRatio p.ξ) (u.fallRatio p.endξ) p.G₀ζ p.tail (u.fallRatio p.G)
    (fun j => p.mismatch Y j / w.g j) hC u.passing_sub
    (fun _ hj => p.delta_split (u.passing_sub hj)) (fun j _ => p.Y_split Y j)
    (fun _ hj => u.success_rel (mem_inter.mp hj).2) (fun _ hj => h.y_small hj) h.orient
  refine he.trans ?_
  rw [sum_add_distrib (s:=u.passingFalls),sum_add_distrib (s:=u.passingFalls),
    ← scale_eq s.q.tp]
  have hG : (∑ j ∈ u.passingFalls, |u.fallRatio p.G j|) ≤
      A*scale (T N) (T N^(varsigma N D)) u.X (s.W w o) :=
    h.linear (fun j => s.d.v j ⬝ᵥ p.G) h.gaussian
  have hM := h.linear _ h.matching
  refine (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h.omitted (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left h.reserve_sum (by norm_num : (0:ℝ) ≤ 2)))
    (mul_le_mul_of_nonneg_left h.energy (by positivity : 0 ≤ 1+8*C)))
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h.reserve_tail hG) hM)
      (by positivity : 0 ≤ 2+C))).trans_eq ?_
  ring

theorem residual_small {j : Fin k} (hj : j ∈ u.passingFalls) :
    |u.fallResidual p.ζ Y j| ≤ 3*δ := by
  rw [p.residual_split Y (u.passing_sub hj)]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (h.terminal j hj) (h.gaussian j hj))) (h.matching j hj)).trans_eq (by ring))

theorem eq60 :
    (∑ j ∈ u.passingFalls, (u.fallResidual p.ζ Y j)^2/θ) ≤
      9*A^2*T N^(-2*varsigma N D)*s.d.a*w.V := by
  have hA := zero_le_one.trans h.hA
  have hθ := h.hθ
  have he := small_quadratic s.q.tp (zero_lt_one.trans_le h.sigma.1)
    (by linarith only [s.q.hl] : 0 < L N) h.ha hA h.invθ h.hd h.tolerance
  have hc : (u.passingFalls.card:ℝ) ≤ A*w.V :=
    (Nat.cast_le.mpr (card_le_card u.passing_sub)).trans h.count
  refine (residual_sum _ hθ (K:=u.passingFalls) (fun j hj => h.residual_small hj)).trans ?_
  rw [mul_div_assoc]
  refine (mul_le_mul hc he (by positivity) (mul_nonneg hA h.hV)).trans_eq ?_
  rw [show -2*varsigma N D = -(varsigma N D*(2:ℕ)) by push_cast; ring,
    Real.rpow_neg s.q.tp.le, Real.rpow_mul_natCast s.q.tp.le]
  ring

end Slicing.Paper.Signing.FallBounds
end
end

@[expose] public section

/-! # §9.1. Matching on falls across the two signings and all blocks

For a given row the fixed part matches exactly before insertion,
and the variable part vanishes. The later blocks contribute their
three separate coordinate estimates from (56). -/
noncomputable section
namespace Slicing.Paper.Signing.FallParts
open Finset Matrix
variable {N n k : ℕ} {ι β : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {u : Signing s w r} {p : u.FallParts}
  {Y : Fin n → ℝ} {δ ε : ℝ}

/-- The block index may include both signings and the initial direct sum.
The exact case is the fixed projection identity on its prescribed span. -/
structure Blocks (p : u.FallParts) (Y : Fin n → ℝ) (I : Finset β) (ε : ℝ) where
  raw : β → Fin n → ℝ
  fixed : β → Fin n → ℝ
  lift : β → Fin n → ℝ
  raw_eq : ∑ i ∈ I, raw i = p.ξ - p.endξ
  fixed_eq : ∑ i ∈ I, fixed i = p.Yb
  lift_eq : ∑ i ∈ I, lift i = Y-p.Yb
  nonneg : 0 ≤ ε
  row : ∀ j ∈ u.falls \ u.earlier, ∀ i ∈ I,
    (s.rows.c j ⬝ᵥ fixed i = s.rows.c j ⬝ᵥ raw i ∧ s.rows.c j ⬝ᵥ lift i = 0) ∨
    (|s.rows.c j ⬝ᵥ raw i| ≤ ε ∧ |s.rows.c j ⬝ᵥ fixed i| ≤ ε ∧ |s.rows.c j ⬝ᵥ lift i| ≤ ε)

namespace Blocks
variable {I : Finset β} (B : Blocks p Y I ε)

private theorem target_units (s : MaxInput N n k ι) (j : Fin k) (v : Fin n → ℝ) :
    s.rows.c j ⬝ᵥ v = (s.d.v j ⬝ᵥ v) / s.target j := by
  simp only [RowData.c,MaxInput.rows,dotProduct,div_mul_eq_mul_div,← sum_div]

include B in
theorem fixed_target {j : Fin k} (hj : j ∈ u.falls \ u.earlier) :
    |p.mismatch p.Yb j / s.target j| ≤ 2*I.card*ε := by
  have h (i) (hi : i ∈ I) :
      |s.rows.c j ⬝ᵥ B.fixed i - s.rows.c j ⬝ᵥ B.raw i| ≤ 2*ε := by
    rcases B.row j hj i hi with h|h
    · rw [h.1,sub_self,abs_zero]
      exact mul_nonneg (by norm_num) B.nonneg
    exact (abs_sub _ _).trans ((add_le_add h.2.1 h.1).trans_eq (two_mul _).symm)
  have ht := (abs_sum_le_sum_abs _ I).trans (sum_le_sum h)
  rw [sum_sub_distrib,← dotProduct_sum,← dotProduct_sum,B.fixed_eq,B.raw_eq,
    dotProduct_sub, target_units,target_units,target_units,sum_const,nsmul_eq_mul] at ht
  rw [mismatch,add_div,sub_div]
  rw [sub_sub_eq_add_sub,add_sub_right_comm] at ht
  exact ht.trans_eq (by ring)

include B in
theorem lift_target {j : Fin k} (hj : j ∈ u.falls \ u.earlier) :
    |s.d.v j ⬝ᵥ (Y-p.Yb) / s.target j| ≤ I.card*ε := by
  have h (i) (hi : i ∈ I) : |s.rows.c j ⬝ᵥ B.lift i| ≤ ε := by
    rcases B.row j hj i hi with h|h
    · rw [h.2,abs_zero]
      exact B.nonneg
    exact h.2.2
  have ht := (abs_sum_le_sum_abs _ I).trans (sum_le_sum h)
  rw [← dotProduct_sum,B.lift_eq,target_units,sum_const,nsmul_eq_mul] at ht
  exact ht

include B in
theorem mismatch_target {j : Fin k} (hj : j ∈ u.falls \ u.earlier) :
    |p.mismatch Y j / s.target j| ≤ 3*I.card*ε := by
  have he : p.mismatch Y j / s.target j =
      p.mismatch p.Yb j / s.target j + s.d.v j ⬝ᵥ (Y-p.Yb) / s.target j := by
    unfold mismatch
    rw [dotProduct_sub]
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add (B.fixed_target hj)
    (B.lift_target hj)).trans_eq (by ring))

include B in
theorem matched (hd : 3*I.card*ε ≤ δ) (hsmall : ∀ j ∈ u.falls, δ*|s.target j/w.g j| ≤ 1/100) :
    (∀ j ∈ u.falls \ u.earlier, |p.mismatch p.Yb j / s.target j| ≤ δ) ∧
    (∀ j ∈ u.passingFalls, |u.fallRatio (Y-p.Yb) j| ≤ 1/32) ∧
    (∀ j ∈ u.passingFalls, |p.mismatch Y j / s.target j| ≤ δ) := by
  have hsub : u.passingFalls ⊆ u.falls \ u.earlier := by
    intro j hj
    obtain ⟨hf,hk⟩ := mem_inter.mp hj
    exact mem_sdiff.mpr ⟨hf,(u.mem_ordinary.mp hk).2.1⟩
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) I.card) B.nonneg
  refine ⟨fun j hj => (B.fixed_target hj).trans (by linarith only [hd,hn]),?_,
    fun j hj => (B.mismatch_target (hsub hj)).trans hd⟩
  intro j hj
  have hl := (B.lift_target (hsub hj)).trans (by linarith only [hd,hn] : (I.card:ℝ)*ε ≤ δ)
  exact (target_to_ratio (u.passing_sub hj) hl).trans
    ((hsmall j (u.passing_sub hj)).trans (by norm_num))

end Blocks
end Slicing.Paper.Signing.FallParts
end
end

@[expose] public section

/-! # §9.1, page 24. The test-independent signing and test-dependent correction

The two chains and the reserved signs are fixed in advance. For each
outgoing test only the blocks of the lift and their error bounds need
to be supplied. The resulting estimate uses the same signing throughout.
-/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix SignedFall
variable {N n k : ℕ} {ι β : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {u : Signing s w r} {p : u.FallParts}
  {o : OrderData N n k} {D A θ δ ε : ℝ} {Y : Fin n → ℝ} {I : Finset β}

/-- Bounds on the outcome before a test is chosen. -/
structure FallInput (u : Signing s w r) (p : u.FallParts) (o : OrderData N n k)
    (D A θ δ : ℝ) : Prop where
  hD : 1 < D
  hA : 1 ≤ A
  ha : 1/L N ≤ s.d.a
  hcp : 0 ≤ s.cp
  hθ : 0 < θ
  invθ : θ⁻¹ ≤ A*L N*T N^2
  hd : 0 ≤ δ
  tolerance : δ*T N*T N^(varsigma N D)*L N ≤ 1
  small : ∀ j ∈ u.falls, δ*|s.target j/w.g j| ≤ 1/100
  count : (u.falls.card:ℝ) ≤ A*w.V
  eq35 : (∑ j ∈ u.falls, |s.target j/w.g j|) ≤ A*(T N*w.V)
  orient : -(∑ j ∈ u.falls, u.fallRatio p.endξ j) ≤ 0
  eq54 : (∑ j ∈ u.falls, (u.fallRatio p.ξ j)^2) +
      (∑ j ∈ u.falls, (u.fallRatio p.endξ j)^2) ≤ A*(s.W w o/(T N^2*T N^(varsigma N D)))
  outliers : (p.outliers.card:ℝ) ≤ A*(s.W w o/(T N^3*T N^(varsigma N D)))
  reserve_sq : (∑ j ∈ u.falls, (p.G₀ζ j)^2) ≤ A*(u.X/T N^(varsigma N D))
  reserve_sum : (∑ j ∈ u.falls, p.G₀ζ j)^2 ≤
      A^2*(s.W w o*u.X/(T N*(T N^(varsigma N D))^2))
  reserve_tail : (∑ j ∈ u.falls \ u.earlier, |p.tail j|) ≤
      A*scale (T N) (T N^(varsigma N D)) u.X (s.W w o)
  reserved : (∑ j ∈ u.falls \ u.earlier, (u.fallRatio p.ζ j)^2) ≤
      A*(u.X/T N^(varsigma N D)+s.W w o/(T N^3*T N^(varsigma N D)))
  earlier : (u.earlier.card:ℝ) ≤ u.X
  check : u.last = p.lastList
  gaussian : ∀ j ∈ u.falls \ u.earlier, |s.d.v j ⬝ᵥ p.G / s.target j| ≤ δ
  terminal : ∀ j ∈ u.falls, |s.d.v j ⬝ᵥ p.endξ / s.target j| ≤ δ

namespace FallInput
variable (h : u.FallInput p o D A θ δ)
include h

private theorem V_nn : 0 ≤ w.V := by
  have hl := zero_lt_one.trans_le s.q.hl
  exact (add_nonneg s.q.bn (mul_nonneg s.q.pp.le (sum_nonneg fun _ _ => sq_nonneg _))).trans
    (MaxInput.V_lower w r u.hd ((by positivity : 0 < 1/L N).trans_le h.ha))

theorem W_lower : T N^2*(s.d.a*w.V) ≤ s.W w o := by
  have hl := zero_lt_one.trans_le s.q.hl
  have ht := s.q.tp
  have ha := (by positivity : 0 < 1/L N).trans_le h.ha
  have hpi : 0 ≤ s.Pi w.z := s.Pi_nonneg ha.le h.hcp w.Dstar
  have hq : 0 ≤ s.Qs o := by unfold MaxInput.Qs; split; exact o.Q_nn; exact le_rfl
  have hh : 0 ≤ s.Hs o := by
    unfold MaxInput.Hs
    split
    · exact sum_nonneg fun _ _ => le_max_of_le_left zero_le_one
    exact le_rfl
  unfold MaxInput.W
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right hpi)
      (by positivity)) (by positivity)) (sq_nonneg _)) (by positivity)

private theorem W_nn : 0 ≤ s.W w o := by
  have hl := zero_lt_one.trans_le s.q.hl
  exact (mul_nonneg (sq_nonneg _) (mul_nonneg
    ((by positivity : 0 ≤ 1/L N).trans h.ha) h.V_nn)).trans h.W_lower

theorem principal :
    |∑ j ∈ u.falls, p.G₀ζ j| ≤ A*scale (T N) (T N^(varsigma N D)) u.X (s.W w o) := by
  have ht := s.q.tp
  have hs := Real.rpow_pos_of_pos ht (varsigma N D)
  have ha := zero_le_one.trans h.hA
  have hx : 0 ≤ u.X := Nat.cast_nonneg _
  have hw := h.W_nn
  apply le_of_sq_le_sq _ (by unfold scale; positivity)
  rw [sq_abs,mul_pow]
  refine h.reserve_sum.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  let X := T N*u.X/T N^(varsigma N D)
  let Z := s.W w o/(T N^2*T N^(varsigma N D))
  have he : s.W w o*u.X/(T N*(T N^(varsigma N D))^2) = X*Z := by
    unfold X Z
    field_simp
  rw [he]
  change X*Z ≤ (X+Z)^2
  linarith only [sq_nonneg X,sq_nonneg Z,sq_nonneg (X+Z)]

theorem bounds (B : p.Blocks Y I ε) (hI : 3*I.card*ε ≤ δ) :
    u.FallBounds p o D (65*A) θ δ Y := by
  obtain ⟨hb,hc,hm⟩ := B.matched hI h.small
  have hA := zero_le_one.trans h.hA
  have hA' : A ≤ 65*A := by linarith only [hA]
  have hl := zero_lt_one.trans_le s.q.hl
  have ht := s.q.tp
  have hs := Real.rpow_pos_of_pos ht (varsigma N D)
  have hx : 0 ≤ u.X := Nat.cast_nonneg _
  have hw := h.W_nn
  have hv := h.V_nn
  have hh : 0 ≤ scale (T N) (T N^(varsigma N D)) u.X (s.W w o) := by
    unfold scale
    positivity
  have hsub : u.passingFalls ⊆ u.falls \ u.earlier := by
    intro j hj
    obtain ⟨hf,hk⟩ := mem_inter.mp hj
    exact mem_sdiff.mpr ⟨hf,(u.mem_ordinary.mp hk).2.1⟩
  exact {
    hD := h.hD
    hA := h.hA.trans hA'
    hθ := h.hθ
    invθ := h.invθ.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA' hl.le) (sq_nonneg _))
    hd := h.hd
    tolerance := h.tolerance
    ha := h.ha
    hV := hv
    hW := h.W_lower
    count := h.count.trans (mul_le_mul_of_nonneg_right hA' hv)
    eq35 := h.eq35.trans (mul_le_mul_of_nonneg_right hA' (by positivity))
    orient := h.orient
    eq54 := h.eq54.trans (mul_le_mul_of_nonneg_right hA' (by positivity))
    reserve_sq := h.reserve_sq.trans (mul_le_mul_of_nonneg_right hA' (by positivity))
    reserve_sum := h.principal.trans (mul_le_mul_of_nonneg_right hA' hh)
    reserve_tail := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
      (h.reserve_tail.trans (mul_le_mul_of_nonneg_right hA' hh))
    earlier := h.earlier
    last := p.last_count h.check h.small h.gaussian hb h.outliers h.reserved hA
    fixed := fun _ hj => p.fixed h.check hj
    variable_part := hc
    gaussian := fun j hj => h.gaussian j (hsub hj)
    terminal := fun j hj => h.terminal j (u.passing_sub hj)
    matching := hm }

theorem signed_falls {C : ℝ} (hC : 0 ≤ C) (B : p.Blocks Y I ε) (hI : 3*I.card*ε ≤ δ) :
    (∀ j ∈ u.passingFalls, |u.fallRatio Y j| ≤ 1/16) ∧
    (∑ j ∈ u.passingFalls, (-2*(u.delta j/w.g j - u.fallRatio Y j) +
      C*((u.delta j/w.g j)^2+(u.fallRatio Y j)^2))) ≤
      (13+11*C)*(65*A)*(T N^(1-varsigma N D)*u.X + T N^(-2-varsigma N D)*s.W w o) ∧
    (∑ j ∈ u.passingFalls, (u.fallResidual p.ζ Y j)^2/θ) ≤
      9*(65*A)^2*T N^(-2*varsigma N D)*s.d.a*w.V := by
  have hb := h.bounds B hI
  exact ⟨fun _ hj => hb.y_small hj,hb.eq59 hC,hb.eq60⟩

end FallInput
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §9.1. The final late failure count in (61) -/
noncomputable section
namespace Slicing.Paper.Signing.FallInput
open Finset Matrix SignedFall
variable {N n k : ℕ} {ι β : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {u : Signing s w r} {p : u.FallParts}
  {o : OrderData N n k} {D A θ δ ε ε₁ : ℝ} {Y : Fin n → ℝ} {I : Finset β}
  (h : u.FallInput p o D A θ δ)
include h

theorem last_late (B : p.Blocks Y I ε) (hI : 3*I.card*ε ≤ δ) (hl : s.late = true) :
    (u.last.card:ℝ) ≤ (65*A)/T N^(varsigma N D)*u.X + s.dFail w o D (65*A) := by
  rw [s.failure_scale w o D (65*A) hl]
  exact (h.bounds B hI).last.trans_eq (by ring)

theorem eq61 (B : p.Blocks Y I ε) (hI : 3*I.card*ε ≤ δ) (hl : s.late = true)
    (he : ε₁ ≤ 1) (h₀ : (u.missed.card:ℝ)+u.earlier.card ≤ ε₁/2*u.X)
    (hε : (65*A)/T N^(varsigma N D) ≤ ε₁/2) :
    u.edNext ≤ ε₁*u.X + s.dFail w o D (65*A) ∧
      u.eNext ≤ 2*u.X + s.dFail w o D (65*A) :=
  u.eq61 he h₀ ((h.last_late B hI hl).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)) _))

end Slicing.Paper.Signing.FallInput
end
end

@[expose] public section

/-! # The signed denominator comparison on falls, pages 24 and 27

Divide both positive log arguments by g². The upper logarithm uses
log x ≤ x−1. The lower logarithm retains the linear term in Δ/g,
even when the outgoing floor is zero. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix

namespace SignedFall

private theorem log_unit {r y e f : ℝ} (hr : |r| ≤ 1/4) (hy : |y| ≤ 1/16) :
    Real.log ((1+y)^2+e^2) - Real.log ((1+r)^2+f^2) ≤
      -2*(r-y)+4*(r^2+y^2)+e^2 := by
  have hp : 0 < 1+r := by linarith only [(abs_le.mp hr).1]
  have hq : 0 < 1+y := by linarith only [(abs_le.mp hy).1]
  have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+y)^2+e^2)
  have hl : 2*r - 4*r^2 ≤ Real.log ((1+r)^2+f^2) := by
    have h : r - 2*r^2 ≤ 1-(1+r)⁻¹ := by
      rw [le_sub_comm,inv_le_iff_one_le_mul₀ hp]
      linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hr).1 (sq_nonneg r),sq_nonneg r]
    refine le_trans ?_ (Real.log_le_log (sq_pos_of_pos hp) (le_add_of_nonneg_right (sq_nonneg f)))
    rw [Real.log_pow,Nat.cast_ofNat]
    exact (by linarith only [h,Real.one_sub_inv_le_log_of_pos hp])
  linarith only [hu,hl,sq_nonneg y]

theorem log_row {g y Δ : ℝ} (e f : ℝ) (hg : g ≠ 0)
    (hr : |Δ/g| ≤ 1/4) (hy : |y/g| ≤ 1/16) :
    Real.log ((g+y)^2+e^2) - Real.log ((g+Δ)^2+f^2) ≤
      -2*(Δ/g-y/g)+4*((Δ/g)^2+(y/g)^2)+(e/g)^2 := by
  have hu : g+y ≠ 0 := by
    intro hh
    rw [eq_neg_of_add_eq_zero_right hh,neg_div,div_self hg,abs_neg,abs_one] at hy
    norm_num at hy
  have hv : g+Δ ≠ 0 := by
    intro hh
    rw [eq_neg_of_add_eq_zero_right hh,neg_div,div_self hg,abs_neg,abs_one] at hr
    norm_num at hr
  have he (x z : ℝ) (hx : g+x ≠ 0) :
      Real.log ((1+x/g)^2+(z/g)^2) =
        Real.log ((g+x)^2+z^2)-Real.log (g^2) := by
    rw [show 1+x/g = (g+x)/g by rw [add_div,div_self hg],div_pow,div_pow,
      ← add_div,Real.log_div (by positivity) (by positivity)]
  have h := log_unit (e:=e/g) (f:=f/g) hr hy
  rwa [he _ _ hu,he _ _ hv,sub_sub_sub_cancel_right] at h

end SignedFall
namespace Signing.FallBounds
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {u : Signing s w r} {p : u.FallParts}
  {o : OrderData N n k} {D A θ δ : ℝ} {Y : Fin n → ℝ}
  (h : u.FallBounds p o D A θ δ Y)
include h

theorem log_denominator (f : Fin k → ℝ) (he : s.d.ε = 1/(N:ℝ)^10) :
    (∑ j ∈ u.passingFalls, (Real.log ((w.g j + s.d.v j ⬝ᵥ Y)^2+s.d.ε^2) -
      Real.log ((u.after j)^2+(f j)^2))) ≤
    57*A*(T N^(1-varsigma N D)*u.X + T N^(-2-varsigma N D)*s.W w o) +
      u.passingFalls.card*(1/(N:ℝ)^14) := by
  have hn : 0 < (N:ℝ) := by
    have hN : N ≠ 0 := by
      intro e
      have h := s.q.hl
      norm_num [e,L] at h
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hv (j) (hj : j ∈ u.passingFalls) :
      Real.log ((w.g j + s.d.v j ⬝ᵥ Y)^2+s.d.ε^2) - Real.log ((u.after j)^2+(f j)^2) ≤
      (-2*(u.delta j/w.g j-u.fallRatio Y j) +
        4*((u.delta j/w.g j)^2+(u.fallRatio Y j)^2)) + 1/(N:ℝ)^14 := by
    have ho := (mem_inter.mp hj).2
    have hx := (u.mem_ordinary.mp ho).1
    have hg := abs_pos.mp (u.unmarked_pos hx)
    refine (SignedFall.log_row s.d.ε (f j) hg (u.success_rel ho)
      (show |(s.d.v j ⬝ᵥ Y)/w.g j| ≤ 1/16 from h.y_small hj)).trans ?_
    apply add_le_add le_rfl
    have hl : 1/(N:ℝ)^3 ≤ |w.g j| := by rw [← u.score_eq]; exact r.floor _ hx
    rw [← sq_abs,abs_div,abs_of_pos s.d.eps_pos,he]
    refine (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hl) 2).trans_eq ?_
    field_simp
  have hb := h.eq59 (by norm_num : (0:ℝ) ≤ 4)
  rw [show (13+11*4:ℝ) = 57 by norm_num] at hb
  refine (sum_le_sum hv).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add hb le_rfl

end Signing.FallBounds
end Slicing.Paper
end
end

@[expose] public section

/-! # §9.1. Assembling the signing estimates for the same outcome

The reserved data are the four tests (53), together with the row
decomposition and the list of flagged rows. The two nonreserved
signings supply (54) and the final residual. The same assumptions
apply at all outgoing tests. -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset
variable {N n k : ℕ} {ι : Type*} {D : ℝ}
  {G₀ G₁ : Matrix (Fin k) (Fin n) ℝ} {R : Finset (Fin n)}
  {x : Fin n → ℝ} {Z : Fin 4 → Fin k → Fin n → ℝ} {v : Vertex R.card}
  {s : MaxInput N n k ι} {w : Move s.data} {r : Proposal s.q s.rows}
  {u : Signing s w r} {p : u.FallParts} {o : OrderData N n k}
  {B C K M a A δ : ℝ}

/-- The orientation vector for the two signings in (54). -/
def fallOrientation (u : Signing s w r) (E : Matrix (Fin n) (Fin n) ℝ) :=
  -(∑ j ∈ u.falls, (w.g j)⁻¹ • (s.d.v j ᵥ* E))

theorem fall_orientation (E : Matrix (Fin n) (Fin n) ℝ)
    {ξ₁ ξ₂ : Fin n → ℝ} (hξ : p.ξ = ξ₁ + ξ₂) (he : p.endξ = E *ᵥ p.ξ)
    (h₁ : fallOrientation u E ⬝ᵥ ξ₁ ≤ 0) (h₂ : fallOrientation u E ⬝ᵥ ξ₂ ≤ 0) :
    -(∑ j ∈ u.falls, u.fallRatio p.endξ j) ≤ 0 := by
  have h : fallOrientation u E ⬝ᵥ p.ξ ≤ 0 := by
    rw [hξ,dotProduct_add]
    exact add_nonpos h₁ h₂
  rw [fallOrientation,neg_dotProduct,sum_dotProduct] at h
  simp only [Signing.fallRatio,he,dotProduct_mulVec,div_eq_inv_mul,
    smul_dotProduct,smul_eq_mul] at h ⊢
  exact h

theorem Bounds.fall_input
    (h : Bounds G₀ G₁ R x (L N) a C w.V (T N^(varsigma N D)) Z v)
    (P : Height.Params s.data) (hl : s.late = true) (hDr : P.drad = 1)
    (hcp : 0 ≤ s.cp) (hoa : o.a = s.d.a) (hmin : 1/L N ≤ o.a)
    (hD : 1 < D) (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hA : 9*reserveCoeff B C K M s.q.M ≤ A) (hα : P.α⁻¹ ≤ A)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ T N*L N^(-9/5:ℝ))
    (he : s.d.ε = 1/(N:ℝ)^10) (hs : u.steep ⊆ r.X) (hc : 4/r.c₁ ≤ T N)
    (hcount : (u.falls.card:ℝ) ≤ M*w.V)
    (h₁ : (∑ j ∈ u.falls, |s.target j/w.g j|) ≤ M*(T N*w.V))
    (h₂ : (∑ j ∈ u.falls, (s.target j / w.g j)^2) ≤ M*(s.q.mStar*w.V))
    (hR : (R.card:ℝ) ≤ B*u.X)
    (ha : a^2 ≤ s.W w o/(T N^3*(T N^(varsigma N D))^2))
    (hζ : p.ζ = error R x v) (h₀ : p.G₀ζ = G₀ *ᵥ p.ζ)
    (ho : ∀ j ∉ u.falls, (G₀ *ᵥ p.ζ) j = 0)
    (hsplit : ∀ j ∈ u.falls, u.fallRatio p.ζ j = (G₀ *ᵥ p.ζ) j + (G₁ *ᵥ p.ζ) j +
      (s.target j/w.g j)*((eta N D/L N^2)*(Z 3 j ⬝ᵥ p.ζ)))
    (hflag : ∀ j ∈ u.falls \ u.earlier, j ∉ flagged R x Z K v)
    (horient : -(∑ j ∈ u.falls, u.fallRatio p.endξ j) ≤ 0)
    (h54 : (∑ j ∈ u.falls, (u.fallRatio p.ξ j)^2) +
      (∑ j ∈ u.falls, (u.fallRatio p.endξ j)^2) ≤ A*(s.W w o/(T N^2*T N^(varsigma N D))))
    (hout : (p.outliers.card:ℝ) ≤ A*(s.W w o/(T N^3*T N^(varsigma N D))))
    (hearly : (u.earlier.card:ℝ) ≤ u.X)
    (hcheck : u.last = p.lastList)
    (hg : ∀ j ∈ u.falls \ u.earlier, |s.d.v j ⬝ᵥ p.G / s.target j| ≤ δ)
    (ht : ∀ j ∈ u.falls, |s.d.v j ⬝ᵥ p.endξ / s.target j| ≤ δ) :
    u.FallInput p o D A P.θ δ := by
  have hv := MaxInput.V_nonneg_lift w (hoa ▸ o.ap.le)
  have hw : T N^2*(s.d.a*w.V) ≤ s.W w o := by
    have hh := MaxInput.W_lower w o hl hcp hoa (le_refl (0:ℝ))
    rw [add_zero,hoa,mul_assoc] at hh
    exact (le_add_of_nonneg_right (mul_nonneg s.q.tp.le o.Q_nn)).trans hh
  have hh (j) (hj : j ∈ u.falls) :
      p.tail j = (G₁ *ᵥ error R x v) j +
        (s.target j/w.g j)*((eta N D/L N^2)*(Z 3 j ⬝ᵥ error R x v)) := by
    rw [Signing.FallParts.tail,hsplit j hj,h₀,← hζ]
    ring
  have ha' := hmin.trans_eq hoa
  obtain ⟨hr₁,hr₂,hr₃,hr₄⟩ := h.fall_estimates hD hB hC hM hv hR hA ha' hw ha
    (h₀.trans (congrArg (G₀ *ᵥ ·) hζ)) (by rw [← hζ]; exact ho)
    hh (terminal_d s.q hD) hflag hcount h₂
  have hn := coeff_bounds (K:=K) hB hC hM (zero_le_one.trans s.q.hm)
  have hMA : M ≤ A := by linarith only [hn.1,hn.2.2.1,hA]
  exact {
    hD := hD
    hA := by linarith only [hn.1,hA]
    ha := ha'
    hcp := hcp
    hθ := P.theta_pos
    invθ := SignedFall.theta_inv P hDr ha' hα
    hd := hδ
    tolerance := SignedFall.tolerance_late s.q.ht s.q.hl hD hδ'
    small := Signing.fall_small he hs hc hδ'
    count := hcount.trans (mul_le_mul_of_nonneg_right hMA hv)
    eq35 := h₁.trans (mul_le_mul_of_nonneg_right hMA (mul_nonneg s.q.tp.le hv))
    orient := horient
    eq54 := h54
    outliers := hout
    reserve_sq := hr₁
    reserve_sum := hr₂
    reserve_tail := hr₃
    reserved := hr₄
    earlier := hearly
    check := hcheck
    gaussian := hg
    terminal := ht }

end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9.1. Combining the two lists for the actual signing in (61) -/
noncomputable section
namespace Slicing.Paper.Reserved.Data.Choice
open Matrix Finset
open Slicing.Body (signingConstant)
variable {N n k b : ℕ} {ι β : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows} {p : Data q r} (c : p.Choice)
  {A θ δ ε ε₁ K : ℝ} {endξ Y : Fin n → ℝ} {I : Finset β}

/-- Only the bound on the already marked set (42) enters as a count
hypothesis. Both failure lists concern the signs chosen by Data.choose. -/
theorem late_counts (z : RowWidths N) (hz : z.D = p.D)
    (h : c.signing.FallInput (c.parts endξ) o p.D A θ δ)
    (B : (c.parts endξ).Blocks Y I ε) (hI : 3*I.card*ε ≤ δ)
    (hl : s.late = true) (he : ε₁ ≤ 1) (hk : r.C ≤ K)
    (hrate : totalRate p.l₀ p.δ p.κ p.cw p.K (L N) ≤ ε₁/2)
    (hε : (65*A)/T N^(varsigma N p.D) ≤ ε₁/2)
    (h42 : ((r.X \ p.incoming.deferred).card:ℝ) ≤
      K*(s.d.a*w.V/(s.q.M*T N) + s.dFail w o p.D (65*A))) :
    c.signing.Estimates o z ε₁ K (65*A) ∧
    c.signing.edNext ≤ ε₁*c.signing.X + s.dFail w o p.D (65*A) ∧
    c.signing.eNext ≤ 2*c.signing.X + s.dFail w o p.D (65*A) := by
  have hp := zero_lt_one.trans_le s.q.hl
  have h₀ := c.earlier_small hrate
  have h1 := h.last_late B hI hl
  have hf (e : s.late = false) : False := by simp [hl] at e
  refine ⟨?_,h.eq61 B hI hl he h₀ hε⟩
  exact {
    ha := (by positivity : 0 < 1/L N).trans_le h.ha
    bound := hk
    small := he
    steep := fun h => (hf h).elim
    phaseOne := fun h => (hf h).elim
    earlyTwo := fun h => (hf h).elim
    late := fun _ => by rw [hz]; exact h42
    first := h₀
    lastEarly := fun h => (hf h).elim
    lastLate := fun _ => by rw [hz]; exact h1
    absorb := fun _ => by rw [hz]; exact hε }

end Slicing.Paper.Reserved.Data.Choice
end
end

@[expose] public section

/-! # §9.1. Rows surviving the first failure list

The identities below specify which normalized rows were put in the
signing lists. All hypotheses in Layout are independent of the signs. -/
noncomputable section
namespace Slicing.Paper.Reserved.Data
open Matrix Finset
open scoped Classical
open Slicing.Body (signingConstant)
variable {N n k b : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows} (p : Data q r)
  {E : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}

def falls (_p : Data q r) := (s.q.ordinary \ r.X).filter fun j => w.fall s.q.ordinary j

def steep := (s.q.ordinary ∪ p.incoming.prot).filter fun j =>
  w.fall (s.q.ordinary ∪ p.incoming.prot) j ∧ s.q.mStar ≤ w.Z j

structure Layout (E : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) : Prop where
  orient : q.c = -(∑ j ∈ p.falls, (w.g j)⁻¹ • (s.d.v j ᵥ* E))
  zero_off : ∀ j ∉ p.falls, p.G₀.row j = 0
  split : ∀ j ∈ p.falls, (w.g j)⁻¹ • s.d.v j = p.G₀.row j + p.G₁.row j +
    ((s.target j/w.g j)*(eta N p.D/L N^2)) • p.Z 3 j
  terminal : ∀ j ∈ p.falls, ∃ i a, s.rows.c j ᵥ* E = (a:ℝ) • p.B i ∧
    |a| *(4*signingConstant) ≤ δ
  gaussian : ∀ j ∈ p.falls, ∃ a, s.rows.c j = (a:ℝ) • p.U j ∧ |a| ≤ 6*δ
  ordinary : ∀ j ∈ s.q.ordinary \ r.X, j ∉ p.falls → ∃ i l a z u,
    s.rows.c j = (a:ℝ) • p.B i ∧ s.rows.c j = (z:ℝ) • p.Z l j ∧
    s.rows.c j = (u:ℝ) • p.U j ∧ |a| *(4*signingConstant) + |z| *p.K + |u|/6 ≤ r.c₁/8
  exception : ∀ j ∈ s.q.exceptional \ r.X, ∃ a,
    s.d.v j = (a:ℝ) • p.E j ∧ |a| ≤ |w.g j|/4

namespace Choice
variable {p} (c : p.Choice)

private theorem units (j : Fin k) (v : Fin n → ℝ) :
    s.rows.c j ⬝ᵥ v = s.d.v j ⬝ᵥ v / s.target j := by
  simp only [RowData.c,MaxInput.rows,dotProduct,div_mul_eq_mul_div,← sum_div]

theorem terminal (h : p.Layout E δ) (j) (hj : j ∈ c.signing.falls) :
    |s.d.v j ⬝ᵥ (E *ᵥ c.ξ) / s.target j| ≤ δ := by
  obtain ⟨i,a,he,ha⟩ := h.terminal _ hj
  rw [← units,dotProduct_mulVec,he,smul_dotProduct,smul_eq_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (c.auxiliary i) (abs_nonneg a)).trans ha

theorem gaussian_units (h : p.Layout E δ) (j) (hj : j ∈ c.signing.falls) :
    |s.d.v j ⬝ᵥ c.G / s.target j| ≤ δ := by
  obtain ⟨a,he,ha⟩ := h.gaussian _ hj
  rw [← units,he,smul_dotProduct,smul_eq_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (c.gaussian j) (abs_nonneg a)).trans (by linarith only [ha])

theorem relative_nonfall (h : p.Layout E δ) (j)
    (hj : j ∈ (univ \ r.X) \ c.signing.earlier) (hn : j ∉ c.signing.falls) :
    |c.signing.delta j/w.g j| ≤ 1/4 := by
  have hx := (mem_sdiff.mp (mem_sdiff.mp hj).1).2
  have hg := c.signing.unmarked_pos hx
  have hd : c.signing.delta j = s.d.v j ⬝ᵥ (c.ξ+c.ζ+c.G) := by
    rw [dotProduct_add,dotProduct_add]; exact c.delta j
  rw [abs_div,div_le_iff₀ hg,hd]
  by_cases ho : j ∈ s.q.ordinary
  · obtain ⟨i,l,a,z,u,hb,hz,hu,he⟩ := h.ordinary j (mem_sdiff.mpr ⟨ho,hx⟩) hn
    have ht : 0 < s.target j := (r.rows.ordinary_target ho).1
    have h₁ : r.c₁*s.target j ≤ |s.d.ell j| := (r.rows.ordinary_target ho).2
    have h₂ : |s.d.ell j|/2 ≤ |w.g j| := le_of_not_gt fun hfall =>
      hn (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ho,hx⟩,ho,hfall⟩)
    have lim : |s.rows.c j ⬝ᵥ (c.ξ+c.ζ+c.G)| ≤ r.c₁/8 := by
      rw [dotProduct_add,dotProduct_add]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
        (add_le_add ?_ ?_)) ?_).trans he)
      · rw [hb,smul_dotProduct,smul_eq_mul,abs_mul]
        exact mul_le_mul_of_nonneg_left (c.auxiliary i) (abs_nonneg _)
      · rw [hz,smul_dotProduct,smul_eq_mul,abs_mul]
        exact mul_le_mul_of_nonneg_left (c.normalized_le hj l) (abs_nonneg _)
      · rw [hu,smul_dotProduct,smul_eq_mul,abs_mul,div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (c.gaussian j) (abs_nonneg _)
    rw [units,abs_div,abs_of_pos ht,div_le_iff₀ ht] at lim
    linarith only [h₁,h₂,lim]
  · obtain ⟨a,he,ha⟩ := h.exception j (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,ho⟩,hx⟩)
    rw [he,smul_dotProduct,smul_eq_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (c.exceptional hj)).trans
      (ha.trans_eq (by ring))

theorem reserve_split (h : p.Layout E δ) (j) (hj : j ∈ c.signing.falls) :
    c.signing.fallRatio c.ζ j = (p.G₀ *ᵥ c.ζ) j + (p.G₁ *ᵥ c.ζ) j +
      (s.target j/w.g j)*((eta N p.D/L N^2)*(p.Z 3 j ⬝ᵥ c.ζ)) := by
  have hh := congrArg (fun v => v ⬝ᵥ c.ζ) (h.split j hj)
  simp only [smul_dotProduct,smul_eq_mul,add_dotProduct] at hh
  rw [Signing.fallRatio,div_eq_inv_mul,hh,mul_assoc]
  rfl

theorem fall_orientation (h : p.Layout E δ) :
    -(∑ j ∈ c.signing.falls, c.signing.fallRatio (E *ᵥ c.ξ) j) ≤ 0 := by
  have he : q.c = Reserved.fallOrientation c.signing E := h.orient
  exact Reserved.fall_orientation (p:=c.parts (E *ᵥ c.ξ)) E
    (ξ₁:=c.ξ₁) (ξ₂:=c.ξ₂) rfl rfl (he ▸ c.hα.orient) (he ▸ c.hβ.orient)

end Choice
end Slicing.Paper.Reserved.Data
end
end
