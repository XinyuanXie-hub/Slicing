module

public import Slicing.Linear
public import Slicing.Komlos.Main
public import Mathlib.Order.Filter.Finite
public import Slicing.Dimension
public import Slicing.Perturb

@[expose] public section

namespace Slicing

/-- Specialize the finite matrix result of Dahia to our Boolean encoding. -/
theorem signs36 : Signs36 := by
  intro n k a ha
  obtain ⟨z, hz, h⟩ := Komlos.discrepancy_le_iff.mp
    (Komlos.discrepancy_le_of_forall_sum_sq_le_one_fin (Matrix.of a) ha)
  obtain ⟨v, rfl⟩ := Komlos.exists_ofBool_eq hz
  exact ⟨v, (Komlos.colouringDiscrepancy_le_iff (by norm_num)).mp h⟩

theorem linear73 : LinearDiscrepancy 73 :=
  linearDiscrepancy_of_signs36 signs36

end Slicing
end

@[expose] public section

/-!
# Oriented rounding on the cube

The first-space conclusion of Lemma 1, including its prescribed linear
functional. Each signing in the dyadic recursion can be reversed without
affecting the error bounds. Finiteness of the possible vertices removes
the terminal error, so the constant is exactly twice the signing constant.
-/

noncomputable section
namespace Slicing
open Filter Finset
variable {n k : ℕ}

private theorem signed_oriented (signs : Signs36) (a : Fin k → Fin n → ℝ)
    (c : Fin n → ℝ) (ha : ∀ i, ∑ j, (a j i)^2 ≤ 1) :
    ∃ v : Vertex n, (∀ j, |∑ i, a j i * point v i| ≤ 36) ∧ ∑ i, c i * point v i ≤ 0 := by
  obtain ⟨v,hv⟩ := signs a ha
  rcases le_total (∑ i, c i * point v i) 0 with h | h
  · exact ⟨v,hv,h⟩
  let w : Vertex n := fun i => !(v i)
  have hw (i) : point w i = -point v i := by
    cases hvi : v i <;> simp [w, point, hvi]
  refine ⟨w, fun j => ?_, ?_⟩
  · simpa only [hw, mul_neg, sum_neg_distrib, abs_neg] using
      (show |∑ i, a j i * point v i| ≤ 36 from hv j)
  · simp only [hw, mul_neg, sum_neg_distrib, neg_nonpos]
    exact h

private theorem oriented_iterate (signs : Signs36) (a : Fin k → Fin n → ℝ)
    (c : Fin n → ℝ) (ha : ∀ i, ∑ j, (a j i)^2 ≤ 1)
    (m : ℕ) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ∃ v : Vertex n, (∀ j, |∑ i, a j i * (point v i - x i)| ≤ 72 + 2 * n / 2^m) ∧
      ∑ i, c i * (point v i - x i) ≤ 0 := by
  induction m generalizing x with
  | zero =>
    let u : Vertex n := fun i => decide (c i ≤ 0)
    refine ⟨u, ?_, ?_⟩
    · intro j
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _i : Fin n, (2 : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          have hs : (a j i)^2 ≤ 1 :=
            (single_le_sum (f := fun l => (a l i)^2)
              (fun _ _ => sq_nonneg _) (mem_univ j)).trans (ha i)
          have hb : |a j i| ≤ 1 := abs_le_of_sq_le_sq (by simpa using hs) zero_le_one
          have hu : |point u i| = 1 := by unfold point; cases u i <;> simp
          rw [abs_mul]
          apply (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans
          rw [one_mul]
          exact (abs_sub _ _).trans (by linarith only [hu, hx i])
        _ ≤ _ := by simp; linarith
    · refine sum_nonpos fun i _ => ?_
      obtain ⟨hl,hr⟩ := abs_le.mp (hx i)
      by_cases hc : c i ≤ 0
      · simpa [u, point, hc] using mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr hr)
      · simpa [u, point, hc] using
          mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge hc) (sub_nonpos.mpr hl)
  | succ m ih =>
    let s : Vertex n := fun i => decide (0 ≤ x i)
    let y (i : Fin n) := 2 * x i - point s i
    have hy : ∀ i, |y i| ≤ 1 := by
      intro i
      obtain ⟨hl, hr⟩ := abs_le.mp (hx i)
      rw [abs_le]
      by_cases hi : 0 ≤ x i <;> constructor <;> simp [y, point, s, hi] <;> linarith
    obtain ⟨u, hu, hcu⟩ := ih y hy
    let mask (b : Fin n → ℝ) (i : Fin n) := if s i = u i then 0 else b i
    have hB : ∀ i, ∑ j, (mask (a j) i)^2 ≤ 1 := by
      intro i
      by_cases hi : s i = u i
      · simp [mask, hi]
      · simpa [mask, hi] using ha i
    obtain ⟨v, hv, hcv⟩ := signed_oriented signs (fun j => mask (a j)) (mask c) hB
    let w : Vertex n := fun i => if s i = u i then s i else v i
    have he (b : Fin n → ℝ) :
        (∑ i, b i * (point w i - x i)) =
        (∑ i, mask b i * point v i) + (∑ i, b i * (point u i - y i)) / 2 := by
      rw [sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases Bool.eq_false_or_eq_true (s i) with hs | hs <;>
        rcases Bool.eq_false_or_eq_true (u i) with hu' | hu' <;>
        simp [w, y, mask, point, hs, hu', mul_sub] <;> ring
    refine ⟨w, fun j => ?_, ?_⟩
    · rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      calc
        _ ≤ 36 + (72 + 2 * (n : ℝ) / 2^m) / 2 :=
          add_le_add (hv j) (div_le_div_of_nonneg_right (hu j) (by norm_num))
        _ = 72 + 2 * (n : ℝ) / 2^(m + 1) := by rw [pow_succ]; ring
    · rw [he]
      exact add_nonpos hcv (div_nonpos_of_nonpos_of_nonneg hcu (by norm_num))

/-- Lemma 1 for cube constraints, with a common linear orientation. -/
theorem oriented72 (a : Fin k → Fin n → ℝ) (x c : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (ha : ∀ i, ∑ j, (a j i)^2 ≤ 1) :
    ∃ v : Vertex n, (∀ j, |∑ i, a j i * (point v i - x i)| ≤ 72) ∧
      ∑ i, c i * (point v i - x i) ≤ 0 := by
  have h : ∃ᶠ m : ℕ in atTop, ∃ v : Vertex n,
      (∀ j, |∑ i, a j i * (point v i - x i)| ≤ 72 + 2 * n / 2^m) ∧
      ∑ i, c i * (point v i - x i) ≤ 0 :=
    (Eventually.of_forall fun m => oriented_iterate signs36 a c ha m x hx).frequently
  obtain ⟨v,hv⟩ := frequently_exists.mp h
  refine ⟨v, fun j => ?_, hv.exists.choose_spec.2⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2 * (n : ℝ) / δ) (by norm_num : (1:ℝ) < 2)
  obtain ⟨r,hr,hmr⟩ := (hv.and_eventually (eventually_ge_atTop m)).exists
  apply (hr.1 j).trans
  gcongr
  rw [div_le_iff₀ (by positivity), mul_comm δ]
  exact ((div_lt_iff₀ hδ).mp hm).le.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmr) hδ.le)

/-- Removing the orientation gives the sharp constant from dyadic rounding. -/
theorem linear72 : LinearDiscrepancy 72 := by
  intro n k a x hx ha
  obtain ⟨v,hv,_⟩ := oriented72 a x 0 hx ha
  exact ⟨v,hv⟩

end Slicing
end
end

@[expose] public section

/-!
# Terminal rounding of an arbitrary list of rows

Use the current absolute scores as targets. The error from rounding and
one flip together is at most 74/100 of each nonzero score on the list.
-/
namespace Slicing
open Finset

theorem partial_round {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ}
    {x : Fin n → ℝ} {fixed : Finset (Fin n)} {R : Finset (Fin k)}
    (hx : ∀ i, |x i| ≤ 1) (hf : ∀ i ∈ fixed, |x i| = 1)
    (hsep : ∀ j ∈ R, 0 < |score (a j) (b j) x|)
    (hcol : ∀ i ∉ fixed, ∑ j ∈ R, (a j i)^2 / (score (a j) (b j) x)^2 ≤ (1/100 : ℝ)^2) :
    ∃ v : Vertex n, (∀ i ∈ fixed, point v i = x i) ∧
      ∀ i ∉ fixed, ∀ j ∈ R, 0 ≤ score (a j) (b j) (point v) *
        score (a j) (b j) (point (flipAt v i)) := by
  let A (j : Fin k) := if j ∈ R then a j else 0
  let t (j : Fin k) := if j ∈ R then |score (a j) (b j) x| else 1
  have ht (j) : 0 < t j := by
    by_cases hj : j ∈ R
    · simpa [t, hj] using hsep j hj
    · simp [t, hj]
  have hA (i) (hi : i ∉ fixed) : ∑ j, (A j i / t j)^2 ≤ (1/100 : ℝ)^2 := by
    have eq : ∑ j ∈ R, (A j i / t j)^2 = ∑ j, (A j i / t j)^2 := by
      apply sum_subset (subset_univ R)
      intro j _ hj
      simp [A, hj]
    rw [← eq]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (hcol i hi)
    intro j hj
    simp [A, t, hj, div_pow, sq_abs]
  obtain ⟨v,hv,hw⟩ := exists_rounding_on_face (b := b) ht (by norm_num) hA linear72 hx hf
  refine ⟨v,hv,?_⟩
  intro i hi j hj
  have hround := hw j
  have hs := (single_le_sum (f := fun l => (A l i / t l)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans (hA i hi)
  have ha := abs_le_of_sq_le_sq hs (by norm_num : (0:ℝ) ≤ 1/100)
  rw [abs_div, abs_of_pos (ht j), div_le_iff₀ (ht j)] at ha
  simp only [A,t,ite_eq_left hj] at ha hround
  have hflip : |score (a j) (b j) (point (flipAt v i)) - score (a j) (b j) (point v)| ≤
      2 * (1/100) * |score (a j) (b j) x| := by
    have hvi : |point v i| = 1 := by unfold point; cases v i <;> simp
    rw [score_flip, sub_right_comm, sub_self, zero_sub, abs_neg,
      abs_mul, hvi, mul_one, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [ha]
  have he := abs_sub_abs_le_abs_sub (score (a j) (b j) x) (score (a j) (b j) (point v))
  rw [abs_sub_comm (score (a j) (b j) x)] at he
  have hgap : |score (a j) (b j) (point (flipAt v i)) - score (a j) (b j) (point v)| <
      |score (a j) (b j) (point v)| := by
    linarith only [hsep j hj, hround, hflip, he]
  rcases le_total (score (a j) (b j) (point v)) 0 with hy | hy
  · rw [abs_of_nonpos hy] at hgap
    exact mul_nonneg_of_nonpos_of_nonpos hy (by linarith only [(abs_lt.mp hgap).2])
  · rw [abs_of_nonneg hy] at hgap
    exact mul_nonneg hy (by linarith only [(abs_lt.mp hgap).1])

end Slicing
end

@[expose] public section

/-!
# The asymptotic argument of sections 1 and 15

The manuscript only needs the quantity T^ς. Taking its defining minimum
directly avoids introducing a sequence of exponents and taking logarithms
of the auxiliary parameters.
-/

noncomputable section
namespace Slicing.Manuscript
open Filter Finset

/-- Exactly T^ς from the opening of the proof of Theorem 1. -/
def slack (n k : ℕ) :=
  min (Real.sqrt (deficit n k)) ((T n) ^ (1/8 : ℝ))

/-- Starting price λ = 1 / (√L T^(1+ς)). -/
def lam (n k : ℕ) := 1 / (H n * slack n k)

variable {n k : ℕ} {C : ℝ}

theorem slack_grows {d u : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hD : Tendsto (fun i => deficit (d i) (u i)) atTop atTop) :
    Tendsto (fun i => slack (d i) (u i)) atTop atTop := by
  have hs := Real.tendsto_sqrt_atTop.comp hD
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp (tendsto_T.comp hd)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hs.eventually (eventually_ge_atTop b),
    ht.eventually (eventually_ge_atTop b)] with i hi hj
  exact le_min hi hj

theorem slack_eight (ht : 0 ≤ T n) : slack n k ^ 8 ≤ T n := by
  have hn : 0 ≤ slack n k := le_min (Real.sqrt_nonneg _) (Real.rpow_nonneg ht _)
  have h := pow_le_pow_left₀ hn (show slack n k ≤ T n ^ (1/8 : ℝ) from min_le_right _ _) 8
  rwa [← Real.rpow_mul_natCast ht, show (1/8 : ℝ) * ((8 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one] at h

theorem slack_sq (hh : 0 < H n) : slack n k ^ 2 ≤ deficit n k := by
  have ht : 0 < T n := pos_of_mul_pos_right hh (Real.sqrt_nonneg _)
  have hn : 0 ≤ slack n k := le_min (Real.sqrt_nonneg _) (Real.rpow_nonneg ht.le _)
  have hD : 0 ≤ deficit n k :=
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hh.le)
  exact (pow_le_pow_left₀ hn (min_le_left _ _) 2).trans_eq (Real.sq_sqrt hD)

/-- The estimate k/λ ≤ n/(T^ς) is uniform even before taking a limit. -/
theorem deletion_bound (hk : 0 < k) (hh : 0 < H n) (hs : 0 < slack n k) :
    (k:ℝ) / lam n k ≤ (n:ℝ) / slack n k := by
  have h := (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hk) hh)).mp (slack_sq (k := k) hh)
  rw [le_div_iff₀ hs, lam, one_div, div_inv_eq_mul]
  exact (show (k:ℝ)*(H n*slack n k)*slack n k = slack n k ^ 2 * (k*H n) by ring).trans_le h

/-- The last free coordinate cannot be deleted once the slack exceeds
the constant in the count. -/
theorem budget_lt_dimension (hn : 0 < n) (hk : 0 < k) (hh : 0 < H n)
    (hc : 0 < C) (hsl : C < slack n k) :
    C * (k:ℝ) / lam n k < n := by
  have hs := hc.trans hsl
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (deletion_bound hk hh hs) hc.le).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ hs, mul_comm C]
  exact mul_lt_mul_of_pos_left hsl (Nat.cast_pos.mpr hn)

/-- Data needed after preparing the last face. The scores are measured
in the original coordinates. All signs chosen in the preceding steps
are recorded in the fixed coordinates of x. -/
def TerminalFace (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (C : ℝ) : Prop :=
  ∃ (F : Finset (Fin n)) (x : Fin n → ℝ),
    (F.card : ℝ) ≤ C * (k:ℝ) / lam n k ∧
    (∀ i, |x i| ≤ 1) ∧ (∀ i ∈ F, |x i| = 1) ∧
    (∀ j, score (a j) (b j) x ≠ 0) ∧
    ∀ i ∉ F, ∑ j, (a j i)^2 / (score (a j) (b j) x)^2 ≤ (1/100:ℝ)^2

/-- The geometric statement remaining in the manuscript's contradiction
argument. The constant is uniform in the dimensions of the sequence. -/
def TerminalConstruction : Prop :=
  ∀ d : ℕ → ℕ, Tendsto d atTop atTop →
    Tendsto (fun i => deficit (d i) (S (d i))) atTop atTop →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      ∀ (a : Fin (S (d i)) → Fin (d i) → ℝ) (b : Fin (S (d i)) → ℝ),
        Covers a b → (∀ j r, a j r ≠ 0) →
        (∀ j x, score (a j) (b j) (point x) ≠ 0) → TerminalFace a b C

/-- Rounding leaves every free direction unsliced at a common vertex.
Thus a cover forces the terminal face to be a vertex. -/
theorem TerminalFace.cover_count {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ}
    (hf : TerminalFace a b C) (hcov : Covers a b) :
    (n : ℝ) ≤ C * (k:ℝ) / lam n k := by
  obtain ⟨F,x,hF,hx,hs,hne,hcol⟩ := hf
  obtain ⟨v,_,h⟩ := partial_round (a := a) (b := b) (R := univ) hx hs
    (fun j _ => abs_pos.mpr (hne j)) hcol
  have hfixed : F = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra hi
    obtain ⟨j,hj⟩ := hcov v i
    exact hj.not_ge (h i hi j (mem_univ _))
  simpa only [hfixed,card_univ,Fintype.card_fin] using hF

/-- The complete passage from the terminal face construction to the
specific asymptotic statement in Challenge.lean. -/
theorem bound_of_terminal (construct : TerminalConstruction) : StrongBound := by
  by_contra h
  obtain ⟨d,hd,hD⟩ := countersequence h
  obtain ⟨C,hC,hface⟩ := construct d hd hD
  have hsl := slack_grows (u := fun i => S (d i)) hd hD
  obtain ⟨i,hi,hn,hl,ht,hslack⟩ := (hface.and
    ((hd.eventually (eventually_gt_atTop 0)).and
      (((tendsto_L.comp hd).eventually (eventually_gt_atTop 0)).and
        (((tendsto_T.comp hd).eventually (eventually_gt_atTop 0)).and
          (hsl.eventually (eventually_gt_atTop C)))))).exists
  obtain ⟨a,b,hcov⟩ := S_spec (d i)
  obtain ⟨a',b',hc,hcoef,hscore⟩ := perturb hcov
  have upper := (hi a' b' hc hcoef hscore).cover_count hc
  exact (budget_lt_dimension hn (S_pos hn) (H_pos hl ht) hC hslack).not_ge upper

end Slicing.Manuscript
end
end

@[expose] public section

/-! # §1. Induction on faces, page 1

D is the minimum sliced degree divided by kH(n). The exponent below
depends on both n and D. Its defining minimum gives estimates independent
of the rate at which D tends to infinity.
-/
noncomputable section
namespace Slicing.Paper
open Filter Asymptotics Topology

def U (n : ℕ) := Real.log (T n)

def slack (n : ℕ) (D : ℝ) := min (Real.sqrt D) (T n ^ (1/8 : ℝ))

def varsigma (n : ℕ) (D : ℝ) := Real.log (slack n D) / U n

def eta (n : ℕ) (D : ℝ) := 1 / (Real.sqrt (T n) * slack n D)
def tau (n : ℕ) (cτ : ℝ) := cτ / T n
def price (n : ℕ) (D : ℝ) := 1 / (H n * slack n D)
def width (n : ℕ) (D : ℝ) := eta n D / Real.sqrt (L n)
def oldWidth (n : ℕ) := 1 / Real.sqrt (L n)

variable {n : ℕ} {D : ℝ}

theorem slack_deficit (n k : ℕ) : slack n (deficit n k) = Manuscript.slack n k := rfl
theorem price_deficit (n k : ℕ) : price n (deficit n k) = Manuscript.lam n k := rfl

theorem slack_gt_one (ht : 1 < T n) (hD : 1 < D) : 1 < slack n D := by
  rw [slack, Real.sqrt_eq_rpow]
  exact lt_min (Real.one_lt_rpow hD (by norm_num)) (Real.one_lt_rpow ht (by norm_num))

theorem rpow_varsigma (ht : 1 < T n) (hD : 1 < D) :
    T n ^ varsigma n D = slack n D := by
  have hs := zero_lt_one.trans (slack_gt_one ht hD)
  rw [varsigma,U,Real.rpow_def_of_pos (zero_lt_one.trans ht),
    mul_div_cancel₀ _ (Real.log_pos ht).ne',Real.exp_log hs]

theorem varsigma_bounds (ht : 1 < T n) (hD : 1 < D) :
    0 < varsigma n D ∧ varsigma n D ≤ 1/8 := by
  have hs := slack_gt_one ht hD
  have hu := Real.log_pos ht
  refine ⟨div_pos (Real.log_pos hs) hu, (div_le_iff₀ hu).mpr ?_⟩
  rw [← Real.log_rpow (zero_lt_one.trans ht)]
  exact Real.log_le_log (zero_lt_one.trans hs) (min_le_right _ _)

theorem rpow_neg_varsigma (ht : 1 < T n) (hD : 1 < D) :
    T n ^ (-varsigma n D) = 1 / slack n D := by
  rw [Real.rpow_neg (zero_le_one.trans ht.le),rpow_varsigma ht hD,one_div]

theorem eta_eq (ht : 1 < T n) (hD : 1 < D) :
    eta n D = 1 / T n ^ ((1/2:ℝ) + varsigma n D) := by
  rw [eta,Real.rpow_add (zero_lt_one.trans ht),rpow_varsigma ht hD,Real.sqrt_eq_rpow]

theorem price_eq (ht : 1 < T n) (hD : 1 < D) :
    price n D = 1 / (Real.sqrt (L n) * T n ^ ((1:ℝ) + varsigma n D)) := by
  rw [price,H,Real.rpow_add (zero_lt_one.trans ht),Real.rpow_one,rpow_varsigma ht hD,mul_assoc]

theorem width_eq (ht : 1 < T n) (hD : 1 < D) :
    width n D = (1 / T n ^ ((1/2:ℝ) + varsigma n D)) / Real.sqrt (L n) := by
  rw [width,eta_eq ht hD]

theorem price_bounds (hl : 1 ≤ L n) (ht : 1 < T n) (hD : 1 < D) :
    1 / L n^3 ≤ price n D ∧ price n D ≤ 1 := by
  have hp := zero_lt_one.trans_le hl
  have ht₀ := zero_lt_one.trans ht
  have hs := slack_gt_one ht hD
  have htL : T n ≤ L n := (Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)
  have hsl : slack n D ≤ L n := (min_le_right _ _).trans
    ((Real.rpow_le_self_of_one_le ht.le (by norm_num)).trans htL)
  have hsqrt : Real.sqrt (L n) ≤ L n :=
    Real.sqrt_le_iff.mpr ⟨hp.le,le_self_pow₀ hl (by decide)⟩
  have hh : 1 ≤ H n := one_le_mul_of_one_le_of_one_le
    (by simpa using Real.sqrt_le_sqrt hl) ht.le
  have hmul := one_le_mul_of_one_le_of_one_le hh hs.le
  refine ⟨one_div_le_one_div_of_le (zero_lt_one.trans_le hmul) ?_,
    div_le_self zero_le_one hmul⟩
  exact (mul_le_mul (mul_le_mul hsqrt htL ht₀.le hp.le) hsl
    (zero_le_one.trans hs.le) (by positivity)).trans_eq (by ring)

theorem eta_pos (ht : 1 < T n) (hD : 1 < D) : 0 < eta n D :=
  one_div_pos.mpr (mul_pos (Real.sqrt_pos.mpr (zero_lt_one.trans ht))
    (zero_lt_one.trans (slack_gt_one ht hD)))

theorem tau_pos (ht : 0 < T n) {cτ : ℝ} (hc : 0 < cτ) : 0 < tau n cτ := div_pos hc ht

theorem price_pos (hl : 0 < L n) (ht : 1 < T n) (hD : 1 < D) : 0 < price n D :=
  one_div_pos.mpr (mul_pos (H_pos hl (zero_lt_one.trans ht))
    (zero_lt_one.trans (slack_gt_one ht hD)))

theorem width_pos (hl : 0 < L n) (ht : 1 < T n) (hD : 1 < D) : 0 < width n D :=
  div_pos (eta_pos ht hD) (Real.sqrt_pos.mpr hl)

theorem oldWidth_pos (hl : 0 < L n) : 0 < oldWidth n :=
  one_div_pos.mpr (Real.sqrt_pos.mpr hl)

/-! All subsequent limits are along an arbitrary family of dimensions
and normalized minimum degrees tending to infinity. -/

theorem tendsto_U : Tendsto U atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_T

theorem tendsto_H : Tendsto H atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp tendsto_L).atTop_mul_atTop₀ tendsto_T

variable {ι : Type*} {F : Filter ι} {d : ι → ℕ} {R : ι → ℝ}

theorem slack_grows (hd : Tendsto d F atTop) (hD : Tendsto R F atTop) :
    Tendsto (fun i => slack (d i) (R i)) F atTop := by
  have hs := Real.tendsto_sqrt_atTop.comp hD
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp (tendsto_T.comp hd)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hs.eventually (eventually_ge_atTop b),
    ht.eventually (eventually_ge_atTop b)] with i hi hj
  exact le_min hi hj

theorem eventually_varsigma (hd : Tendsto d F atTop) (hD : Tendsto R F atTop) :
    ∀ᶠ i in F, 0 < varsigma (d i) (R i) ∧ varsigma (d i) (R i) ≤ 1/8 := by
  filter_upwards [(tendsto_T.comp hd).eventually (eventually_gt_atTop 1),
    hD.eventually (eventually_gt_atTop 1)] with i hi hj
  exact varsigma_bounds hi hj

theorem eventually_price (hd : Tendsto d F atTop) (hD : Tendsto R F atTop) :
    ∀ᶠ i in F, 1 / L (d i)^3 ≤ price (d i) (R i) ∧ price (d i) (R i) ≤ 1 := by
  filter_upwards [(tendsto_L.comp hd).eventually (eventually_ge_atTop 1),
    (tendsto_T.comp hd).eventually (eventually_gt_atTop 1),
    hD.eventually (eventually_gt_atTop 1)] with i hl ht hR
  exact price_bounds hl ht hR

theorem rpow_varsigma_grows (hd : Tendsto d F atTop) (hD : Tendsto R F atTop) :
    Tendsto (fun i => T (d i) ^ varsigma (d i) (R i)) F atTop := by
  apply (slack_grows hd hD).congr'
  filter_upwards [(tendsto_T.comp hd).eventually (eventually_gt_atTop 1),
    hD.eventually (eventually_gt_atTop 1)] with i ht hR
  exact (rpow_varsigma ht hR).symm

theorem neg_varsigma_littleO (hd : Tendsto d F atTop) (hD : Tendsto R F atTop) :
    (fun i => T (d i) ^ (-varsigma (d i) (R i))) =o[F] (fun _ => (1:ℝ)) := by
  apply (isLittleO_one_iff ℝ).mpr
  apply ((slack_grows hd hD).const_div_atTop 1).congr'
  filter_upwards [(tendsto_T.comp hd).eventually (eventually_gt_atTop 1),
    hD.eventually (eventually_gt_atTop 1)] with i ht hR
  exact (rpow_neg_varsigma ht hR).symm

theorem slack_littleO (hd : Tendsto d F atTop) (hD : Tendsto R F atTop) :
    (fun i => slack (d i) (R i)) =o[F] R := by
  have hpos := hD.eventually (eventually_gt_atTop 0)
  apply (isLittleO_iff_tendsto' (hpos.mono fun i hi he => (hi.ne' he).elim)).mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((Real.tendsto_sqrt_atTop.comp hD).const_div_atTop 1)
  · filter_upwards [(tendsto_T.comp hd).eventually (eventually_gt_atTop 1),
      hD.eventually (eventually_gt_atTop 1)] with i ht hR
    exact div_nonneg (zero_le_one.trans (slack_gt_one ht hR).le) (zero_le_one.trans hR.le)
  · filter_upwards [hpos] with i hi
    change slack (d i) (R i) / R i ≤ 1 / Real.sqrt (R i)
    rw [div_le_div_iff₀ hi (Real.sqrt_pos.mpr hi),one_mul]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans_eq
      (by rw [← sq,Real.sq_sqrt hi.le])

theorem varsigma_littleO (hd : Tendsto d F atTop) (hD : Tendsto R F atTop) :
    (fun i => T (d i) ^ varsigma (d i) (R i)) =o[F] R := by
  apply (slack_littleO hd hD).congr' _ EventuallyEq.rfl
  filter_upwards [(tendsto_T.comp hd).eventually (eventually_gt_atTop 1),
    hD.eventually (eventually_gt_atTop 1)] with i ht hR
  exact (rpow_varsigma ht hR).symm

theorem tendsto_eta (hd : Tendsto d F atTop) (hD : Tendsto R F atTop) :
    Tendsto (fun i => eta (d i) (R i)) F (𝓝 0) :=
  ((Real.tendsto_sqrt_atTop.comp (tendsto_T.comp hd)).atTop_mul_atTop₀
    (slack_grows hd hD)).const_div_atTop 1

theorem tendsto_tau (hd : Tendsto d F atTop) (cτ : ℝ) :
    Tendsto (fun i => tau (d i) cτ) F (𝓝 0) :=
  (tendsto_T.comp hd).const_div_atTop cτ

theorem tendsto_price (hd : Tendsto d F atTop) (hD : Tendsto R F atTop) :
    Tendsto (fun i => price (d i) (R i)) F (𝓝 0) :=
  ((tendsto_H.comp hd).atTop_mul_atTop₀ (slack_grows hd hD)).const_div_atTop 1

theorem tendsto_width (hd : Tendsto d F atTop) (hD : Tendsto R F atTop) :
    Tendsto (fun i => width (d i) (R i)) F (𝓝 0) :=
  (tendsto_eta hd hD).div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_L.comp hd))

theorem tendsto_oldWidth : Tendsto oldWidth atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_L).const_div_atTop 1

end Slicing.Paper
end
end

@[expose] public section

/-! # Theorem 1, page 1
Each direction is counted once even if several hyperplanes cut its edge.
-/
noncomputable section
namespace Slicing.Paper
open Finset Filter
variable {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ}

def incident (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (x : Vertex n) :=
  univ.filter fun i => ∃ j, score (a j) (b j) (point x) *
    score (a j) (b j) (point (flipAt x i)) < 0

def VertexBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (k : ℕ) (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ),
      ∃ x, ((incident a b x).card : ℝ) ≤ C*k*H n

theorem incident_full (h : Covers a b) (x : Vertex n) :
    incident a b x = univ := eq_univ_of_forall fun i => mem_filter.mpr ⟨mem_univ _,h x i⟩

theorem VertexBound.lower_bound (h : VertexBound) : StrongBound := by
  obtain ⟨C,hC,hv⟩ := h
  refine ⟨1/C,one_div_pos.mpr hC,?_⟩
  filter_upwards [hv,tendsto_L.eventually (eventually_gt_atTop 0),
    tendsto_T.eventually (eventually_gt_atTop 0)] with n hn hl ht
  obtain ⟨a,b,h⟩ := S_spec n
  obtain ⟨x,hx⟩ := hn _ a b
  rw [incident_full h,card_univ,Fintype.card_fin] at hx
  change 1/C*n/H n ≤ _
  rw [div_le_iff₀ (H_pos hl ht),one_div,inv_mul_le_iff₀ hC,← mul_assoc]
  exact hx

/-- The reduction. Targets are in the original units of each row. -/
theorem vertex_of_face {x : Fin n → ℝ} {J : Finset (Fin n)} {t : Fin k → ℝ} {c₁ : ℝ}
    (hc : 0 < c₁) (ht : ∀ j, 0 < t j) (hx : ∀ i, |x i| ≤ 1)
    (hj : ∀ i ∈ J, |x i| = 1) (hg : ∀ j, c₁*t j ≤ |score (a j) (b j) x|)
    (hcol : ∀ i ∉ J, ∑ j, (a j i / t j)^2 ≤ (c₁/100)^2) :
    ∃ v : Vertex n, (∀ i ∈ J, point v i = x i) ∧ incident a b v ⊆ J := by
  have hn j := (mul_pos hc (ht j)).trans_le (hg j)
  have hs (i) (hi : i ∉ J) :
      ∑ j, (a j i)^2/(score (a j) (b j) x)^2 ≤ (1/100:ℝ)^2 := by
    calc
      _ ≤ ∑ j, (a j i/t j)^2/c₁^2 := by
        apply sum_le_sum
        intro j _
        have hh := pow_le_pow_left₀ (mul_pos hc (ht j)).le (hg j) 2
        rw [sq_abs,mul_pow,mul_comm] at hh
        rw [div_pow,← div_mul_eq_div_div]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (sq_pos_of_pos (ht j)) (sq_pos_of_pos hc)) hh
      _ ≤ _ := by
        rw [← sum_div,div_le_iff₀ (sq_pos_of_pos hc)]
        exact (hcol i hi).trans_eq (by ring)
  obtain ⟨v,hv,hflip⟩ := partial_round hx hj (R:=univ) (fun j _ => hn j) hs
  refine ⟨v,hv,fun i hi => ?_⟩
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  by_contra h
  exact hj.not_ge (hflip i h j (mem_univ _))

end Slicing.Paper
end
end

@[expose] public section

/-! The perturbation preserves each strict slice at every vertex. -/
noncomputable section
namespace Slicing.Paper
open Finset

theorem perturb_family {n k : ℕ} (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    ∃ (a' : Fin k → Fin n → ℝ) (b' : Fin k → ℝ), (∀ x, incident a b x ⊆ incident a' b' x) ∧
      (∀ j i, a' j i ≠ 0) ∧ (∀ j x, score (a' j) (b' j) (point x) ≠ 0) := by
  let d (x : Vertex n) := (n : ℝ) + 1 - ∑ i, point x i
  have hd (x : Vertex n) : 0 < d x := by
    have hsum : (∑ i, point x i) ≤ (n : ℝ) := by
      calc
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          cases hi : x i <;> simp [point, hi]
        _ = _ := by simp
    unfold d
    linarith
  obtain ⟨u, hu, ha⟩ := small_step (fun p : Fin k × Fin n => -a p.1 p.2)
  obtain ⟨v, hv, hs⟩ := small_step (fun p : Fin k × Vertex n =>
    score (a p.1) (b p.1) (point p.2) / d p.2)
  let t := min u v
  have ht : 0 < t := lt_min hu hv
  let a' (j : Fin k) (i : Fin n) := a j i + t
  let b' (j : Fin k) := b j + ((n : ℝ) + 1) * t
  have shift (j : Fin k) (x : Vertex n) :
      score (a' j) (b' j) (point x) = score (a j) (b j) (point x) - t * d x := by
    simp only [score, a', b', d, add_mul, sum_add_distrib, ← mul_sum]
    ring
  have pos (j : Fin k) (x : Vertex n) (hx : 0 < score (a j) (b j) (point x)) :
      0 < score (a' j) (b' j) (point x) := by
    rw [shift, sub_pos, ← lt_div_iff₀ (hd x)]
    exact lt_of_le_of_lt (min_le_right u v) (hs (j, x) (div_pos hx (hd x)))
  have neg (j : Fin k) (x : Vertex n) (hx : score (a j) (b j) (point x) ≤ 0) :
      score (a' j) (b' j) (point x) < 0 := by
    rw [shift, sub_neg]
    exact hx.trans_lt (mul_pos ht (hd x))
  refine ⟨a', b', ?_, ?_, ?_⟩
  · intro x i hi
    obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,j, mul_neg_iff.mpr ?_⟩
    rcases mul_neg_iff.mp hj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨pos j _ hx, neg j _ hy.le⟩
    · exact Or.inr ⟨neg j _ hx.le, pos j _ hy⟩
  · intro j i
    change a j i + t ≠ 0
    rcases lt_or_ge (a j i) 0 with hi | hi
    · have hlt : t < -a j i := lt_of_le_of_lt (min_le_left u v) (ha (j, i) (neg_pos.mpr hi))
      exact ne_of_lt (by linarith)
    · exact ne_of_gt (add_pos_of_nonneg_of_pos hi ht)
  · intro j x
    rcases lt_or_ge 0 (score (a j) (b j) (point x)) with hx | hx
    · exact ne_of_gt (pos j x hx)
    · exact ne_of_lt (neg j x hx)

end Slicing.Paper
end
end

@[expose] public section

/-! # Section 1. The contradiction sequence for the vertex statement -/
noncomputable section
namespace Slicing.Paper
open Finset Filter

structure Family where
  n : ℕ
  k : ℕ
  a : Fin k → Fin n → ℝ
  b : Fin k → ℝ
  pos : 0 < k
  le : k ≤ n
  normal : ∀ j i, a j i ≠ 0
  score_ne : ∀ j x, score (a j) (b j) (point x) ≠ 0
  large : 1 ≤ L n
  logs : 100 ≤ T n

namespace Family
variable (f : Family)

def minimum := univ.inf' univ_nonempty (fun x => (incident f.a f.b x).card)
def D := (f.minimum:ℝ)/(f.k*H f.n)

theorem H_ge : 1 ≤ H f.n :=
  one_le_mul_of_one_le_of_one_le (by simpa using Real.sqrt_le_sqrt f.large)
    (by linarith only [f.logs])

theorem attained : ∃ x, f.minimum = (incident f.a f.b x).card := by
  obtain ⟨x,_,hx⟩ := exists_mem_eq_inf' univ_nonempty (fun x => (incident f.a f.b x).card)
  exact ⟨x,hx⟩

theorem le_card (x) : f.minimum ≤ (incident f.a f.b x).card :=
  inf'_le _ (mem_univ x)

theorem minimum_eq : (f.minimum:ℝ) = f.D*f.k*H f.n := by
  have hp : 0 < H f.n := zero_lt_one.trans_le f.H_ge
  have hk : 0 < (f.k:ℝ) := Nat.cast_pos.mpr f.pos
  unfold D
  field_simp

theorem minimum_le : f.minimum ≤ f.n := by
  obtain ⟨x,hx⟩ := f.attained
  rw [hx]
  simpa using card_le_univ (incident f.a f.b x)

theorem D_le : f.D ≤ deficit f.n f.k :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr f.minimum_le)
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans f.H_ge))

end Family

theorem bad_family (h : ¬ VertexBound) (m : ℕ) :
    ∃ f : Family, m ≤ f.n ∧ (m:ℝ) < f.D := by
  let C := (m:ℝ)+1
  have hC : 1 ≤ C := by simp [C]
  have hbad : ∃ᶠ n : ℕ in atTop, ∃ (k : ℕ) (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ),
      ∀ x, C*k*H n < ((incident a b x).card:ℝ) := by
    by_contra he
    apply h
    refine ⟨C,zero_lt_one.trans_le hC,?_⟩
    simpa only [not_frequently,not_exists,not_forall,not_lt] using he
  obtain ⟨n,⟨k,a,b,hb⟩,hn,hl,ht⟩ := (hbad.and_eventually
    ((eventually_ge_atTop m).and ((tendsto_L.eventually (eventually_ge_atTop 1)).and
      (tendsto_T.eventually (eventually_ge_atTop 100))))).exists
  have hk : 0 < k := by
    by_contra! hk
    have h0 := hb (fun _ => false)
    have hzero : incident a b (fun _ => false) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨j,_⟩ := (mem_filter.mp hi).2
      exact ((Nat.zero_le j.val).trans_lt j.isLt).not_ge hk
    simp [hzero,Nat.eq_zero_of_le_zero hk] at h0
  have hh : 1 ≤ H n := one_le_mul_of_one_le_of_one_le
    (by simpa using Real.sqrt_le_sqrt hl) (by linarith only [ht])
  have hk' : k ≤ n := by
    have h0 := hb (fun _ => false)
    have h1 : (k:ℝ) ≤ C*k := le_mul_of_one_le_left (Nat.cast_nonneg _) hC
    have h2 : (k:ℝ) ≤ C*k*H n := h1.trans (le_mul_of_one_le_right
      ((Nat.cast_nonneg _).trans h1) hh)
    exact le_trans (Nat.cast_le.mp (h2.trans h0.le)) (by simpa using card_le_univ (incident a b (fun _ => false)))
  obtain ⟨a',b',hs,ha,hb'⟩ := perturb_family a b
  let f : Family := ⟨n,k,a',b',hk,hk',ha,hb',hl,ht⟩
  refine ⟨f,hn,?_⟩
  obtain ⟨x,hx⟩ := f.attained
  have he : C*k*H n < (f.minimum:ℝ) := by
    rw [hx]
    exact (hb x).trans_le (Nat.cast_le.mpr (card_le_card (hs x)))
  have hp := mul_pos (Nat.cast_pos.mpr hk : 0 < (k:ℝ)) (zero_lt_one.trans_le hh)
  exact (show (m:ℝ) < C by unfold C; linarith).trans
    ((lt_div_iff₀ hp).mpr (by rwa [← mul_assoc]))

theorem countersequence (h : ¬ VertexBound) :
    ∃ f : ℕ → Family, Tendsto (fun i => (f i).n) atTop atTop ∧
      Tendsto (fun i => (f i).D) atTop atTop := by
  choose f hn hD using bad_family h
  exact ⟨f,tendsto_atTop_mono hn tendsto_id,
    tendsto_atTop_mono (fun i => (hD i).le) tendsto_natCast_atTop_atTop⟩

end Slicing.Paper
end
end

@[expose] public section

/-! # Applying the opening reduction along the sequence in Section 1 -/
noncomputable section
namespace Slicing.Paper
open Finset Filter
variable {C c₁ : ℝ}

namespace Family
variable (f : Family)

def TargetFace (C c₁ : ℝ) : Prop :=
  ∃ (J : Finset (Fin f.n)) (x : Fin f.n → ℝ) (t : Fin f.k → ℝ),
    (J.card:ℝ) ≤ C*f.k/price f.n f.D ∧
    (∀ i, |x i| ≤ 1) ∧ (∀ i ∈ J, |x i| = 1) ∧
    (∀ j, 0 < t j) ∧ (∀ j, c₁*t j ≤ |score (f.a j) (f.b j) x|) ∧
    (∀ i ∉ J, ∑ j, (f.a j i / t j)^2 ≤ (c₁/100)^2)

theorem degree_bound (hc : 0 < c₁) (h : f.TargetFace C c₁) :
    f.D ≤ C * slack f.n f.D := by
  obtain ⟨J,x,t,hn,hx,hj,ht,hg,hcol⟩ := h
  obtain ⟨v,_,hv⟩ := vertex_of_face hc ht hx hj hg hcol
  have hh := (Nat.cast_le.mpr ((f.le_card v).trans (card_le_card hv))).trans hn
  rw [f.minimum_eq,price,one_div,div_inv_eq_mul] at hh
  have hk : 0 < (f.k:ℝ) := Nat.cast_pos.mpr f.pos
  apply le_of_mul_le_mul_right _ (mul_pos hk (zero_lt_one.trans_le f.H_ge))
  linarith only [hh]

theorem no_target (hc : 0 < c₁) (hC : 0 < C) (hD : C^2 < f.D) : ¬f.TargetFace C c₁ := by
  intro hf
  have hp := (sq_nonneg C).trans_lt hD
  have hh := (f.degree_bound hc hf).trans (mul_le_mul_of_nonneg_left
    (min_le_left _ _) hC.le)
  have ht : C < Real.sqrt f.D := (Real.lt_sqrt hC.le).mpr hD
  exact hh.not_gt ((mul_lt_mul_of_pos_right ht (Real.sqrt_pos.mpr hp)).trans_eq
    (by rw [← sq,Real.sq_sqrt hp.le]))

end Family

def Construction : Prop :=
  ∀ f : ℕ → Family, Tendsto (fun i => (f i).n) atTop atTop →
    Tendsto (fun i => (f i).D) atTop atTop →
    ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ᶠ i in atTop, (f i).TargetFace C c₁

theorem vertex_of_construction (h : Construction) : VertexBound := by
  by_contra hn
  obtain ⟨f,hf,hD⟩ := countersequence hn
  obtain ⟨C,c₁,hC,hc,hg⟩ := h f hf hD
  obtain ⟨i,hi,ht⟩ := (hg.and (hD.eventually (eventually_gt_atTop (C^2)))).exists
  exact (f i).no_target hc hC ht hi

theorem lower_bound_of_construction (h : Construction) : StrongBound :=
  (vertex_of_construction h).lower_bound

end Slicing.Paper
end
end
