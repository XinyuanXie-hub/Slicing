module

public import Slicing.PaperReduction
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Pi.Bounds
public import Slicing.PaperCovariance

@[expose] public section

/-!
# Signing with a prescribed seminorm

A finite variant of Lemma 1. Use the product law in Komlos.Cube, remove
outcomes with large seminorm and check that the shift comparison survives.
The extra hypothesis is just a first moment over signs. Coordinate bounds
and additional constraints can be combined by taking the maximum seminorm.
-/
noncomputable section
namespace Slicing.Body
open Finset Filter Komlos
variable {n d N : ℕ}

/-- H has Rademacher mean at most one. -/
def Small (H : Seminorm ℝ (Fin d → ℝ)) : Prop :=
  ∑ v : Vertex d, H (point v) ≤ (Fintype.card (Vertex d) : ℝ)

/-- Contraction of the sum over all signs by arbitrary multipliers in a box. -/
theorem contraction (H : Seminorm ℝ (Fin d → ℝ)) (h : Small H)
    (x : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) (hx : ∀ i, |x i| ≤ r) :
    ∑ v : Vertex d, H (point v * x) ≤ r * (Fintype.card (Vertex d) : ℝ) := by
  let B : Set (Fin d → ℝ) := {y | ∑ v : Vertex d, H (point v * y) ≤
    r * (Fintype.card (Vertex d) : ℝ)}
  have hc : Convex ℝ B := by
    intro u hu v hv a b ha hb hab
    change ∑ s : Vertex d, H (point s * (a • u + b • v)) ≤ _
    calc
      _ ≤ ∑ s : Vertex d, (a * H (point s * u) + b * H (point s * v)) := by
        refine sum_le_sum fun s _ => ?_
        rw [mul_add, mul_smul_comm, mul_smul_comm]
        exact H.convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
          (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  have hh : (Set.univ.pi (fun _ : Fin d => ({-r,r} : Set ℝ))) ⊆ B := by
    intro y hy
    let w : Vertex d := fun i => decide (y i = r)
    have hw (i) : y i = if w i then r else -r := by
      have hi : y i = -r ∨ y i = r := hy i (Set.mem_univ _)
      by_cases he : y i = r
      · simp [w,he]
      · simp [w,hi.resolve_right he]
    let f : Vertex d → Vertex d := fun v i => if w i then v i else !(v i)
    have hf : Function.Involutive f := by
      intro v
      funext i
      cases hwi : w i <;> simp [f,hwi]
    have he (v : Vertex d) : point v * y = r • point (f v) := by
      funext i
      rw [Pi.mul_apply, hw]
      cases hwi : w i <;> cases hvi : v i <;> simp [point, f, hwi, hvi]
    change ∑ v : Vertex d, H (point v * y) ≤ _
    simp only [he, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hr, ← mul_sum]
    rw [Fintype.sum_bijective f hf.bijective _ (fun v => H (point v)) (fun _ => rfl)]
    exact mul_le_mul_of_nonneg_left h hr
  refine convexHull_min hh hc (mem_convexHull_pi ?_ : x ∈ convexHull ℝ _)
  intro i _
  rw [convexHull_pair, segment_eq_Icc (neg_le_self hr)]
  exact abs_le.mp (hx i)

private theorem grid_avg (H : Seminorm ℝ (Fin d → ℝ)) (h : Small H) (hN : 0 < N) :
    ∑ x ∈ (cubeP d N).support, cubeP d N x * H (gridEmb d N x) ≤ 6 := by
  let P := cubeP d N
  let emb := gridEmb d N
  have hp : IsDist P := cubeP_isDist hN
  have hi (v : Vertex d) :
      (∑ x ∈ P.support, P x * H (point v * emb x)) =
      ∑ x ∈ P.support, P x * H (emb x) := by
    let f (x : Fin d → ℤ) (i : Fin d) := if v i then x i else -x i
    have hf (x) : f (f x) = x := by
      funext i
      cases he : v i <;> simp [f,he]
    have hw (x) : P (f x) = P x := by
      simp only [P, cubeP_apply, cubeF]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      cases he : v i <;> simp [f,he]
    have hm (x) (hx : x ∈ P.support) : f x ∈ P.support :=
      Finsupp.mem_support_iff.mpr (by rw [hw]; exact Finsupp.mem_support_iff.mp hx)
    refine sum_bij' (fun x _ => f x) (fun x _ => f x) hm hm
      (fun x _ => hf x) (fun x _ => hf x) ?_
    intro x _
    rw [hw]
    have he : point v * emb x = emb (f x) := by
      funext i
      cases hei : v i <;> simp [point, emb, f, hei, neg_div]
    rw [he]
  have hbox (x) (hx : x ∈ P.support) (i) : |emb x i| ≤ 6 := by
    rw [show emb = gridEmb d N from rfl, gridEmb_apply, abs_div, Nat.abs_cast,
      div_le_iff₀ (by positivity), abs_le, ← cast_gridM]
    exact_mod_cast mem_Icc.1
      (Fintype.mem_piFinset.1 (support_cubeP_subset (support_gridF_subset N) hx) i)
  have hh : (∑ v : Vertex d, ∑ x ∈ P.support, P x * H (point v * emb x)) ≤
      6 * (Fintype.card (Vertex d) : ℝ) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ x ∈ P.support, P x * (6 * (Fintype.card (Vertex d) : ℝ)) := by
        refine sum_le_sum fun x hx => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (contraction H h _ (by norm_num) (hbox x hx))
          (hp.nonneg x)
      _ = _ := by rw [← sum_mul, ← mass_eq_sum (Subset.refl _), hp.mass_eq, one_mul]
  simp only [hi, sum_const, card_univ, nsmul_eq_mul] at hh
  rw [mul_comm (6:ℝ)] at hh
  exact le_of_mul_le_mul_left hh (Nat.cast_pos.mpr Fintype.card_pos)

/-- Restricting the original law to a good event of mass at least 11/12
retains the overlap required in the finite signed sums theorem. -/
private theorem trim {E : Type*} [AddCommGroup E] {P Q : E →₀ ℝ}
    (hp : IsDist P) (hq : 0 ≤ Q) (hle : Q ≤ P) (hm : 11/12 ≤ mass Q) :
    IsDist ((mass Q)⁻¹ • Q) ∧ ∀ g, shiftDist P g ≤ 1/6 →
      shiftDist ((mass Q)⁻¹ • Q) g ≤ 3⁻¹ := by
  have hm' := (mass_mono hle).trans_eq hp.mass_eq
  have hq' : 0 < mass Q := by linarith
  let R := (mass Q)⁻¹ • Q
  have hr : IsDist R := by
    constructor
    · intro x
      exact mul_nonneg (inv_nonneg.mpr hq'.le) (Finsupp.le_def.mp hq x)
    · rw [show R = _ from rfl, mass_smul, inv_mul_cancel₀ hq'.ne']
  have hqr (x) : Q x ≤ R x :=
    le_mul_of_one_le_left (Finsupp.le_def.mp hq x) ((one_le_inv₀ hq').mpr hm')
  refine ⟨hr, fun g h => ?_⟩
  have hslack : (P ⊓ tr g P) + Q + tr g Q ≤ (R ⊓ tr g R) + P + tr g P := by
    refine Finsupp.le_def.mpr fun x => ?_
    simp only [Finsupp.add_apply, Finsupp.inf_apply, tr_apply]
    have h₁ := Finsupp.le_def.mp hle x
    have h₂ := Finsupp.le_def.mp hle (x - g)
    have h₃ := hqr x
    have h₄ := hqr (x-g)
    grind
  have ht := mass_mono hslack
  simp only [mass_add, mass_tr, hp.mass_eq] at ht
  rw [shiftDist_eq_one_sub_overlap hp] at h
  rw [shiftDist_eq_one_sub_overlap hr]
  unfold overlap at h ⊢
  linarith

/-- The event that the prescribed seminorm is at most 72 carries all
but 1/12 of the product grid mass. -/
private theorem trim_grid (H : Seminorm ℝ (Fin d → ℝ)) (h : Small H) (hN : 0 < N) :
    ∃ Q : (Fin d → ℤ) →₀ ℝ, IsDist Q ∧ (∀ x, Q (-x) = Q x) ∧
    (∀ x ∈ Q.support, H (gridEmb d N x) ≤ 72) ∧
    ∀ g : Fin d → ℤ, (∑ i, ((g i : ℝ) / N)^2) ≤ 1/4 → shiftDist Q g ≤ 3⁻¹ := by
  let P := cubeP d N
  have hp : IsDist P := cubeP_isDist hN
  let good (x : Fin d → ℤ) := H (gridEmb d N x) ≤ 72
  classical
  let Q := P.filter good
  have hq (x) : Q x = if H (gridEmb d N x) ≤ 72 then P x else 0 := by
    unfold Q good
    rw [Finsupp.filter_apply]
  have hq0 : 0 ≤ Q := by
    refine Finsupp.le_def.mpr fun x => ?_
    rw [hq, Finsupp.zero_apply]
    split
    · exact hp.nonneg _
    · exact le_rfl
  have hqp : Q ≤ P := by
    refine Finsupp.le_def.mpr fun x => ?_
    rw [hq]
    split
    · exact le_rfl
    · exact hp.nonneg _
  have hs : Q.support ⊆ P.support := by
    intro x hx
    rw [Finsupp.mem_support_iff, hq] at hx
    split at hx
    · exact Finsupp.mem_support_iff.mpr hx
    · contradiction
  have hm : 11/12 ≤ mass Q := by
    have hsum : 72 * (mass P - mass Q) ≤
        ∑ x ∈ P.support, P x * H (gridEmb d N x) := by
      rw [mass_eq_sum (P := P) (Subset.refl _), mass_eq_sum hs, ← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [hq]
      split
      · rw [sub_self, mul_zero]
        exact mul_nonneg (hp.nonneg _) (apply_nonneg _ _)
      next hh =>
        rw [sub_zero, mul_comm]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge hh) (hp.nonneg _)
    have hu := hsum.trans (grid_avg H h hN)
    rw [hp.mass_eq] at hu
    linarith
  obtain ⟨hr,hshift⟩ := trim hp hq0 hqp hm
  refine ⟨_,hr,?_,?_,?_⟩
  · intro x
    simp only [Finsupp.smul_apply, hq, map_neg, map_neg_eq_map, P, cubeP_neg]
  · intro x hx
    rw [Finsupp.mem_support_iff, Finsupp.smul_apply, hq] at hx
    by_contra he
    simp [he] at hx
  · intro g hg
    refine hshift _ (le_of_sq_le_sq ?_ (by norm_num))
    exact (shiftDist_cubeP_sq_le hN g).trans (by linarith)

/-- Grid form of the seminorm signing bound. -/
theorem grid_sign (H : Seminorm ℝ (Fin d → ℝ)) (h : Small H) (hN : 0 < N)
    (g : Fin n → Fin d → ℤ) (hg : ∀ i, ∑ j, ((g i j : ℝ) / N)^2 ≤ 1/4) :
    ∃ v : Vertex n, H (∑ i, point v i • gridEmb d N (g i)) ≤ 432 := by
  obtain ⟨Q, hQ, hs, hb, ht⟩ := trim_grid H h hN
  let P := Komlos.push (gridEmb d N) (gridEmb_injective hN) Q
  have hmean : mean P = 0 := by
    unfold P
    rw [mean_push]
    exact sum_smul_eq_zero_of_neg _ hs
  have hshift (i : Fin n) :
      shiftDist P ((6 : ℝ) • (6 : ℝ)⁻¹ • gridEmb d N (g i)) ≤ 3⁻¹ := by
    rw [smul_smul, mul_inv_cancel₀ (by norm_num : (6:ℝ) ≠ 0), one_smul]
    exact (shiftDist_push (e := gridEmb d N) (g i) Q).trans_le (ht _ (hg i))
  obtain ⟨ε, hε, hmem⟩ := exists_isColouring_mean_add_sum_mem_convexHull n P hQ.push
    (fun i => (6 : ℝ)⁻¹ • gridEmb d N (g i)) hshift
  rw [hmean, zero_add] at hmem
  have hsupp : (P.support : Set (Fin d → ℝ)) ⊆ H.closedBall 0 72 := by
    intro x hx
    unfold P at hx
    rw [support_push, mem_coe, Finset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact H.mem_closedBall_zero.mpr (hb y hy)
  have he := H.mem_closedBall_zero.mp (convexHull_min hsupp (H.convex_closedBall 0 72) hmem)
  obtain ⟨v,rfl⟩ := Komlos.exists_ofBool_eq hε
  refine ⟨v, ?_⟩
  change H (∑ i, point v i • (6 : ℝ)⁻¹ • gridEmb d N (g i)) ≤ 72 at he
  simp_rw [smul_comm (point v _) (6 : ℝ)⁻¹, ← Finset.smul_sum,
    map_smul_eq_mul, norm_inv, Real.norm_ofNat] at he
  linarith

theorem box_bound (H : Seminorm ℝ (Fin d → ℝ)) (h : Small H) (x : Fin d → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hx : ∀ i, |x i| ≤ r) :
    H x ≤ r * (Fintype.card (Vertex d) : ℝ) := by
  have he : point (fun _ : Fin d => true) * x = x := by ext; simp [point]
  have hs := (single_le_sum (f := fun v : Vertex d => H (point v * x))
    (fun _ _ => apply_nonneg H _) (mem_univ (fun _ : Fin d => true))).trans
    (contraction H h x hr hx)
  rwa [he] at hs

private theorem sign_half (H : Seminorm ℝ (Fin d → ℝ)) (h : Small H)
    (a : Fin n → Fin d → ℝ) (ha : ∀ i, ∑ j, (a i j)^2 ≤ 1/4) :
    ∃ v : Vertex n, H (∑ i, point v i • a i) ≤ 432 := by
  let C : ℝ := Fintype.card (Vertex d)
  have hc : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
  let U (v : Vertex n) := H (∑ i, point v i • a i)
  obtain ⟨v,_,hv⟩ := exists_min_image univ U univ_nonempty
  refine ⟨v, le_of_forall_pos_le_add (fun δ hδ => ?_)⟩
  let η := δ / ((n + 1 : ℝ) * C)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,g,hN,hle,herr⟩ := exists_grid_approx a hη
  have hg (i) : ∑ j, ((g i j : ℝ) / N)^2 ≤ 1/4 :=
    (sum_le_sum fun j _ => sq_le_sq.mpr (hle i j)).trans (ha i)
  obtain ⟨w, hw⟩ := grid_sign H h hN g hg
  refine (hv w (mem_univ w)).trans ?_
  let x := ∑ i, point w i • a i
  let y := ∑ i, point w i • gridEmb d N (g i)
  have hxy : H (x-y) ≤ δ := by
    have hb (j) : |(x-y) j| ≤ (n+1 : ℝ) * η := by
      unfold x y
      rw [← sum_sub_distrib, Finset.sum_apply]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin n, η := by
          refine sum_le_sum fun i _ => ?_
          have hu : |point w i| = 1 := by unfold point; cases w i <;> simp
          rw [← smul_sub, Pi.smul_apply, smul_eq_mul, abs_mul, hu, one_mul]
          exact herr i j
        _ ≤ _ := by simp; linarith
    exact (box_bound H h _ (by positivity) hb).trans_eq (by change _ * C = δ; unfold η; field_simp)
  have hu := (map_add_le_add H y (x-y)).trans (add_le_add hw hxy)
  rw [add_sub_cancel] at hu
  exact hu

/-- A dimension-free signing for every seminorm with small Rademacher mean. -/
theorem sign (H : Seminorm ℝ (Fin d → ℝ)) (h : Small H)
    (a : Fin n → Fin d → ℝ) (ha : ∀ i, ∑ j, (a i j)^2 ≤ 1) :
    ∃ v : Vertex n, H (∑ i, point v i • a i) ≤ 864 := by
  have hs (i) : ∑ j, ((2:ℝ)⁻¹ • a i) j ^ 2 ≤ 1/4 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    linarith only [ha i]
  obtain ⟨v,hv⟩ := sign_half H h (fun i => (2:ℝ)⁻¹ • a i) hs
  refine ⟨v,?_⟩
  simp_rw [smul_comm (point v _) (2 : ℝ)⁻¹, ← Finset.smul_sum,
    map_smul_eq_mul, norm_inv, Real.norm_ofNat] at hv
  linarith

private theorem sign_oriented (H : Seminorm ℝ (Fin d → ℝ)) (h : Small H)
    (a : Fin n → Fin d → ℝ) (c : Fin n → ℝ)
    (ha : ∀ i, ∑ j, (a i j)^2 ≤ 1) :
    ∃ v : Vertex n, H (∑ i, point v i • a i) ≤ 864 ∧ ∑ i, c i * point v i ≤ 0 := by
  obtain ⟨v,hv⟩ := sign H h a ha
  rcases le_total (∑ i, c i * point v i) 0 with hh | hh
  · exact ⟨v,hv,hh⟩
  let w : Vertex n := fun i => !(v i)
  have hw (i) : point w i = -point v i := by
    cases hvi : v i <;> simp [w, point, hvi]
  refine ⟨w, ?_, ?_⟩
  · simp only [hw, neg_smul, sum_neg_distrib, map_neg_eq_map]
    exact hv
  · simp only [hw, mul_neg, sum_neg_distrib, neg_nonpos]
    exact hh

private theorem round_steps (H : Seminorm ℝ (Fin d → ℝ)) (h : Small H)
    (a : Fin n → Fin d → ℝ) (c : Fin n → ℝ)
    (ha : ∀ i, ∑ j, (a i j)^2 ≤ 1)
    (m : ℕ) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ∃ v : Vertex n, H (∑ i, (point v i - x i) • a i) ≤
      1728 + 2 * n * Fintype.card (Vertex d) / 2^m ∧
      ∑ i, c i * (point v i - x i) ≤ 0 := by
  induction m generalizing x with
  | zero =>
    let u : Vertex n := fun i => decide (c i ≤ 0)
    refine ⟨u, ?_, ?_⟩
    · have hb (j) : |(∑ i, (point u i - x i) • a i) j| ≤ 2 * (n : ℝ) := by
        rw [Finset.sum_apply]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _i : Fin n, (2 : ℝ) := by
            refine sum_le_sum fun i _ => ?_
            have hs : (a i j)^2 ≤ 1 :=
              (single_le_sum (f := fun l => (a i l)^2)
                (fun _ _ => sq_nonneg _) (mem_univ j)).trans (ha i)
            have hb : |a i j| ≤ 1 := abs_le_of_sq_le_sq (by simpa using hs) zero_le_one
            have hu : |point u i| = 1 := by unfold point; cases u i <;> simp
            rw [Pi.smul_apply, smul_eq_mul, abs_mul]
            apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
            rw [mul_one]
            exact (abs_sub _ _).trans (by linarith only [hu, hx i])
          _ = _ := by simp [mul_comm]
      exact (box_bound H h _ (by positivity) hb).trans (by simp)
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
    let B (i : Fin n) := if s i = u i then 0 else a i
    let z (i : Fin n) := if s i = u i then 0 else c i
    have hB (i) : ∑ j, (B i j)^2 ≤ 1 := by
      by_cases hi : s i = u i
      · simp [B, hi]
      · simpa [B, hi] using ha i
    obtain ⟨v, hv, hcv⟩ := sign_oriented H h B z hB
    let w : Vertex n := fun i => if s i = u i then s i else v i
    refine ⟨w, ?_, ?_⟩
    · have he :
          (∑ i, (point w i - x i) • a i) =
          (∑ i, point v i • B i) + (2:ℝ)⁻¹ • ∑ i, (point u i - y i) • a i := by
        rw [Finset.smul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        funext j
        rcases Bool.eq_false_or_eq_true (s i) with hs | hs <;>
          rcases Bool.eq_false_or_eq_true (u i) with hu' | hu' <;>
          cases hvi : v i <;> simp [w, y, B, point, hs, hu', hvi] <;> ring
      rw [he]
      refine (map_add_le_add _ _ _).trans ?_
      rw [map_smul_eq_mul, norm_inv, Real.norm_ofNat, pow_succ]
      apply (add_le_add hv (mul_le_mul_of_nonneg_left hu (by norm_num))).trans_eq
      ring
    · have he :
          (∑ i, c i * (point w i - x i)) =
          (∑ i, z i * point v i) + (∑ i, c i * (point u i - y i)) / 2 := by
        rw [sum_div, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rcases Bool.eq_false_or_eq_true (s i) with hs | hs <;>
          rcases Bool.eq_false_or_eq_true (u i) with hu' | hu' <;>
          simp [w, y, z, point, hs, hu', mul_sub] <;> ring
      rw [he]
      exact add_nonpos hcv (div_nonpos_of_nonpos_of_nonneg hcu (by norm_num))

/-- Oriented rounding for a joint seminorm with Rademacher mean ≤ 1.
The seminorm may include supremum norm constraints and extra tests
simultaneously. The sign vector is independent of the evaluation of H. -/
theorem round (H : Seminorm ℝ (Fin d → ℝ)) (h : Small H)
    (a : Fin n → Fin d → ℝ) (x c : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (ha : ∀ i, ∑ j, (a i j)^2 ≤ 1) :
    ∃ v : Vertex n, H (∑ i, (point v i - x i) • a i) ≤ 1728 ∧
      ∑ i, c i * (point v i - x i) ≤ 0 := by
  let C : ℝ := 2 * n * Fintype.card (Vertex d)
  have hu : ∃ᶠ m : ℕ in atTop, ∃ v : Vertex n,
      H (∑ i, (point v i - x i) • a i) ≤ 1728 + C / 2^m ∧
      ∑ i, c i * (point v i - x i) ≤ 0 :=
    (Eventually.of_forall fun m => round_steps H h a c ha m x hx).frequently
  obtain ⟨v,hv⟩ := frequently_exists.mp hu
  refine ⟨v, ?_, hv.exists.choose_spec.2⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (C / δ) (by norm_num : (1:ℝ) < 2)
  obtain ⟨r,hr,hmr⟩ := (hv.and_eventually (eventually_ge_atTop m)).exists
  apply hr.1.trans
  gcongr
  rw [div_le_iff₀ (by positivity), mul_comm δ]
  exact ((div_lt_iff₀ hδ).mp hm).le.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmr) hδ.le)
end Slicing.Body
end
end

@[expose] public section

/-!
# Simultaneous signing for a Gaussian body and coordinate constraints

The coordinate Gaussian law is the product of standard one-dimensional
Gaussians. The gauge of the body is denoted by H. A single rotation bounds
its Gaussian mean. Jensen's inequality compares this mean to the average
over vertices needed in the finite signed-sums construction.
-/
noncomputable section
namespace Slicing.Body
open Finset MeasureTheory ProbabilityTheory Real Filter
variable {n k d : ℕ}

/-- Standard Gaussian in coordinates. -/
abbrev law (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => gaussianReal 0 1

private theorem gaussian_law (d : ℕ) : IsGaussian (law d) := by
  apply (isGaussian_map_equiv_iff
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm).mp
  change IsGaussian ((law d).map (WithLp.toLp 2))
  unfold law
  rw [map_pi_eq_stdGaussian]
  infer_instance

private theorem centered_law (d : ℕ) : ∫ x, id x ∂law d = 0 := by
  have := gaussian_law d
  funext i
  rw [eval_integral (integrable_pi_iff.mp IsGaussian.integrable_id)]
  have hm := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
  have hh := integral_map (μ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)) hm.measurable.aemeasurable
    (f := fun x : ℝ => x) (by fun_prop)
  rw [hm.map_eq, integral_id_gaussianReal] at hh
  exact hh.symm

private theorem int_gauge (H : Seminorm ℝ (Fin d → ℝ)) (hc : Continuous H) :
    Integrable H (law d) := by
  have := gaussian_law d
  obtain ⟨C,_,hC⟩ := Seminorm.bound_of_continuous_normedSpace H hc
  refine ((IsGaussian.integrable_id (μ := law d)).norm.const_mul C).mono'
    hc.aestronglyMeasurable (ae_of_all _ (fun x => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg H x)]
  exact hC x

private theorem rotation_compare (H : Seminorm ℝ (Fin d → ℝ)) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    let K := {x | H x ≤ 1}
    let w := ContinuousLinearMap.rotation (π/4) z
    H z.1 * K.indicator 1 z.2 ≤ 3 + 2 * (H w.1 * Kᶜ.indicator 1 w.2) := by
  intro K w
  have hi : 0 ≤ Kᶜ.indicator (1 : (Fin d → ℝ) → ℝ) w.2 := by
    simp only [Set.indicator]
    split <;> simp
  by_cases hz : z.2 ∈ K
  · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
    change H z.2 ≤ 1 at hz
    have hd (x : Fin d → ℝ) : H x ≤ 2 * H ((√2 / 2) • x) := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right one_lt_sqrt_two.le (apply_nonneg H x)]
    by_cases hw : w.2 ∈ K
    · have he : w.2 = (√2 / 2) • (z.2 - z.1) := by
        simp [w, ContinuousLinearMap.rotation_apply, sin_pi_div_four, cos_pi_div_four,
          sub_eq_add_neg, add_comm]
      change H w.2 ≤ 1 at hw
      rw [he] at hw
      have ht := map_sub_le_add H z.2 (z.2 - z.1)
      rw [sub_sub_cancel] at ht
      linarith only [ht, hz, hd (z.2-z.1), hw, mul_nonneg (apply_nonneg H w.1) hi]
    · rw [Set.indicator_of_mem (Set.mem_compl hw), Pi.one_apply, mul_one]
      have he : w.1 = (√2 / 2) • (z.1 + z.2) := by
        simp [w, ContinuousLinearMap.rotation_apply, sin_pi_div_four, cos_pi_div_four, smul_add]
      rw [he]
      have ht := map_sub_le_add H (z.1 + z.2) z.2
      rw [add_sub_cancel_right] at ht
      linarith only [ht, hz, hd (z.1+z.2)]
  · rw [Set.indicator_of_notMem hz, mul_zero]
    linarith only [mul_nonneg (apply_nonneg H w.1) hi]

/-- A one-step form of the Gaussian rotation argument. On H(y) ≤ 1,
H(x) ≤ 1 + √2 min(H((x+y)/√2), H((y-x)/√2)). The rotated components
are independent, which absorbs their upper-tail contribution. -/
theorem gaussian_mean_le (H : Seminorm ℝ (Fin d → ℝ)) (hc : Continuous H)
    (hm : 9/10 ≤ (law d).real {x | H x ≤ 1}) : ∫ x, H x ∂law d ≤ 5 := by
  have := gaussian_law d
  let K := {x | H x ≤ 1}
  let μ := law d
  let ν := μ.prod μ
  let R := ContinuousLinearMap.rotation (E := Fin d → ℝ) (π/4)
  have hR : MeasurePreserving R ν ν :=
    ⟨R.continuous.measurable, IsGaussian.map_rotation_eq_self (centered_law d) _⟩
  have hK : MeasurableSet K := measurableSet_le hc.measurable measurable_const
  have h1 : Integrable (1 : (Fin d → ℝ) → ℝ) μ := integrable_const _
  have hI := int_gauge H hc
  have hL := hI.mul_prod (h1.indicator hK)
  have hU := hI.mul_prod (h1.indicator hK.compl)
  let F := fun z : (Fin d → ℝ) × (Fin d → ℝ) => 3 + 2 * (H z.1 * Kᶜ.indicator 1 z.2)
  have hF : Integrable F ν := (integrable_const _).add (hU.const_mul 2)
  have ht := integral_mono hL (hR.integrable_comp_of_integrable hF) (fun z => rotation_compare H z)
  have eq : (∫ x, (F ∘ R) x ∂ν) = ∫ y, F y ∂ν := by
    have hi := integral_map hR.measurable.aemeasurable
      (f := F) (by rw [hR.map_eq]; exact hF.aestronglyMeasurable)
    rw [hR.map_eq] at hi
    exact hi.symm
  change (∫ x, H x.1 * K.indicator 1 x.2 ∂ν) ≤ ∫ x, (F ∘ R) x ∂ν at ht
  rw [eq] at ht
  unfold F ν at ht
  rw [integral_add (integrable_const _) (hU.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul, integral_prod_mul, integral_prod_mul,
      integral_indicator_one hK, integral_indicator_one hK.compl, measureReal_compl hK,
      probReal_univ] at ht
  have hnn : 0 ≤ ∫ x, H x ∂μ := integral_nonneg (fun x => apply_nonneg H x)
  change 9/10 ≤ μ.real K at hm
  linarith only [ht, mul_le_mul_of_nonneg_left hm hnn]

/-- Absolute first moment of one standard Gaussian. -/
def meanAbs : ℝ := ∫ t : ℝ, |t| ∂gaussianReal 0 1

theorem meanAbs_pos : 0 < meanAbs := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hint : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := IsGaussian.integrable_id.abs
  rw [meanAbs, integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) hint]
  have hs : Function.support (fun x : ℝ => |x|) = ({0} : Set ℝ)ᶜ := by
    ext x
    simp [Function.mem_support]
  rw [hs, measure_compl (measurableSet_singleton _) (by simp)]
  simp

private theorem sign_law (v : Vertex d) :
    MeasurePreserving (fun x : Fin d → ℝ => point v * x) (law d) (law d) := by
  let f (i : Fin d) := fun t : ℝ => point v i * t
  have he (i) : (gaussianReal 0 1).map (f i) = gaussianReal 0 1 := by
    cases hvi : v i
    · simp [f, point, hvi, gaussianReal_map_neg]
    · simp [f, point, hvi]
  have hisf (i : Fin d) : SigmaFinite ((gaussianReal 0 1).map (f i)) := by rw [he]; infer_instance
  refine ⟨by fun_prop, ?_⟩
  change (law d).map (fun x i => f i (x i)) = law d
  unfold law
  rw [Measure.pi_map_pi (f := f) (fun i => by unfold f; fun_prop)]
  simp_rw [he]

private def folded (v : Vertex d) (x : Fin d → ℝ) (i : Fin d) :=
  point v i * |x i|

private theorem int_folded (v : Vertex d) : Integrable (folded v) (law d) := by
  have := gaussian_law d
  refine integrable_pi_iff.mpr (fun i => ?_)
  exact (integrable_pi_iff.mp (IsGaussian.integrable_id (μ := law d)) i).abs.const_mul _

private theorem fold_mean (v : Vertex d) :
    ∫ x, folded v x ∂law d = meanAbs • point v := by
  funext i
  rw [eval_integral (integrable_pi_iff.mp (int_folded v))]
  simp only [folded, integral_const_mul, Pi.smul_apply, smul_eq_mul]
  have hm := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
  have hh := integral_map (μ := Measure.pi (fun _ : Fin d => gaussianReal 0 1))
    hm.measurable.aemeasurable (f := fun t : ℝ => |t|) (by fun_prop)
  rw [hm.map_eq] at hh
  rw [mul_comm]
  exact congrArg (· * point v i) hh.symm

private theorem int_fold_gauge (H : Seminorm ℝ (Fin d → ℝ)) (hc : Continuous H)
    (v : Vertex d) : Integrable (H ∘ folded v) (law d) := by
  obtain ⟨C,_,hC⟩ := Seminorm.bound_of_continuous_normedSpace H hc
  refine ((int_folded v).norm.const_mul C).mono'
    (hc.comp_aestronglyMeasurable (int_folded v).aestronglyMeasurable)
    (ae_of_all _ (fun x => ?_))
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (apply_nonneg H _)]
  exact hC _

private theorem sum_fold_gauge (H : Seminorm ℝ (Fin d → ℝ)) (x : Fin d → ℝ) :
    ∑ v : Vertex d, H (folded v x) = ∑ v : Vertex d, H (point v * x) := by
  let f : Vertex d → Vertex d := fun v i => if 0 ≤ x i then v i else !(v i)
  have hf : Function.Involutive f := by
    intro v
    funext i
    by_cases hi : 0 ≤ x i <;> simp [f,hi]
  refine Fintype.sum_bijective f hf.bijective _ _ (fun v => congrArg H ?_)
  funext i
  by_cases hi : 0 ≤ x i
  · simp [folded, f, point, hi, abs_of_nonneg hi]
  · cases hvi : v i <;> simp [folded, f, point, hi, abs_of_neg (lt_of_not_ge hi), hvi]

/-- Jensen's comparison on every orthant, summed over all signs. -/
theorem rademacher_le_gaussian (H : Seminorm ℝ (Fin d → ℝ)) (hc : Continuous H) :
    meanAbs * ∑ v : Vertex d, H (point v) ≤
      (Fintype.card (Vertex d) : ℝ) * ∫ x, H x ∂law d := by
  have hj (v : Vertex d) : meanAbs * H (point v) ≤ ∫ x, H (folded v x) ∂law d := by
    have hu := H.convexOn.map_integral_le hc.continuousOn isClosed_univ
      (ae_of_all _ (fun _ => Set.mem_univ _)) (int_folded v) (int_fold_gauge H hc v)
    rwa [fold_mean, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos meanAbs_pos] at hu
  have hi (v : Vertex d) : Integrable (fun x => H (point v * x)) (law d) :=
    (sign_law v).integrable_comp_of_integrable (int_gauge H hc)
  have he (v : Vertex d) :
      (∫ x, H (point v * x) ∂law d) = ∫ x, H x ∂law d := by
    have hu := integral_map (μ := law d) (sign_law v).measurable.aemeasurable
      (f := H) hc.aestronglyMeasurable
    rw [(sign_law v).map_eq] at hu
    exact hu.symm
  calc
    _ ≤ ∑ v : Vertex d, ∫ x, H (folded v x) ∂law d := by
      rw [mul_sum]
      exact sum_le_sum (fun v _ => hj v)
    _ = _ := by
      rw [← integral_finsetSum (f := fun v x => H (folded v x)) _ (fun v _ => int_fold_gauge H hc v)]
      simp only [sum_fold_gauge]
      rw [integral_finsetSum _ (fun v _ => hi v)]
      simp only [he, sum_const, card_univ, nsmul_eq_mul]

/-- Universal factor in the joint sign average. -/
def jointFactor : ℝ := 1 + 5 / meanAbs

theorem jointFactor_pos : 0 < jointFactor := by
  have := meanAbs_pos
  unfold jointFactor
  positivity

/-- Stack the two lists of rows. The first coordinate space has the sup
norm and the second has the prescribed seminorm. -/
def joint (k : ℕ) (H : Seminorm ℝ (Fin d → ℝ)) : Seminorm ℝ (Fin (k+d) → ℝ) :=
  normSeminorm ℝ _ ⊔ H.comp (LinearMap.funLeft ℝ ℝ (Fin.natAdd k))

theorem joint_le (k : ℕ) (H : Seminorm ℝ (Fin d → ℝ)) (hc : Continuous H)
    (hm : 9/10 ≤ (law d).real {x | H x ≤ 1}) :
    ∑ v : Vertex (k+d), joint k H (point v) ≤
      jointFactor * (Fintype.card (Vertex (k+d)) : ℝ) := by
  let e := Fin.appendEquiv (α := Bool) k d
  have he (u : Vertex k) (v : Vertex d) :
      joint k H (point (e (u,v))) ≤ 1 + H (point v) := by
    have hnorm : ‖point (e (u,v))‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
      unfold point
      split <;> simp
    have hproj :
        LinearMap.funLeft ℝ ℝ (Fin.natAdd k) (point (e (u,v))) = point v := by
      funext j
      simp [e, LinearMap.funLeft_apply, point]
    rw [joint, Seminorm.sup_apply, Seminorm.comp_apply, hproj]
    exact max_le (hnorm.trans (le_add_of_nonneg_right (apply_nonneg _ _)))
      (le_add_of_nonneg_left zero_le_one)
  have hsum : ∑ v : Vertex d, H (point v) ≤
      5/meanAbs * (Fintype.card (Vertex d) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ meanAbs_pos, mul_comm _ meanAbs, mul_comm (5:ℝ)]
    exact (rademacher_le_gaussian H hc).trans
      (mul_le_mul_of_nonneg_left (gaussian_mean_le H hc hm) (by positivity))
  rw [← Equiv.sum_comp e (fun v => joint k H (point v)),
    ← Fintype.card_congr e, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  calc
    _ ≤ ∑ _u : Vertex k, ∑ v : Vertex d, (1 + H (point v)) :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => he u v
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
      unfold jointFactor
      linarith only [mul_le_mul_of_nonneg_left hsum
        (Nat.cast_nonneg (α := ℝ) (Fintype.card (Vertex k)))]

theorem joint_small (k : ℕ) (H : Seminorm ℝ (Fin d → ℝ)) (hc : Continuous H)
    (hm : 9/10 ≤ (law d).real {x | H x ≤ 1}) :
    Small ((jointFactor⁻¹).toNNReal • joint k H) := by
  have hp := jointFactor_pos
  unfold Small
  simp only [smul_apply, NNReal.smul_def, coe_toNNReal _ (inv_nonneg.mpr hp.le),
    smul_eq_mul, ← mul_sum]
  exact (inv_mul_le_iff₀ hp).mpr (joint_le k H hc hm)

/-- Dimension-independent absolute constant in Lemma 1. -/
def signingConstant : ℝ := 3456 * jointFactor

theorem signingConstant_pos : 0 < signingConstant :=
  mul_pos (by norm_num) jointFactor_pos

/-- Lemma 1 in gauge form with its common orientation. -/
theorem gaussian_round (H : Seminorm ℝ (Fin d → ℝ)) (hc : Continuous H)
    (hm : 9/10 ≤ (law d).real {x | H x ≤ 1}) (b : Fin n → Fin k → ℝ)
    (u : Fin n → Fin d → ℝ) (x c : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hb : ∀ i, ∑ j, (b i j)^2 ≤ 1)
    (hu : ∀ i, ∑ j, (u i j)^2 ≤ 1) :
    ∃ v : Vertex n, (∀ j, |∑ i, (point v i - x i) * b i j| ≤ signingConstant) ∧
      H (∑ i, (point v i - x i) • u i) ≤ signingConstant ∧
      ∑ i, c i * (point v i - x i) ≤ 0 := by
  let a (i) := Fin.append (b i) (u i)
  have ha (i) : ∑ j, ((2:ℝ)⁻¹ • a i) j ^ 2 ≤ 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    rw [Fin.sum_univ_add]
    simp only [a, Fin.append_left, Fin.append_right]
    linarith only [hb i, hu i]
  obtain ⟨v,hv,hor⟩ := round _ (joint_small k H hc hm) _ x c hx ha
  let y := ∑ i, (point v i - x i) • a i
  have hj : joint k H y ≤ signingConstant := by
    have hp := jointFactor_pos
    simp_rw [smul_comm (point v _ - x _) (2 : ℝ)⁻¹, ← Finset.smul_sum,
      smul_apply, NNReal.smul_def, coe_toNNReal _ (inv_nonneg.mpr hp.le),
      smul_eq_mul, map_smul_eq_mul, norm_inv, Real.norm_ofNat] at hv
    rw [inv_mul_le_iff₀ hp] at hv
    unfold signingConstant y
    linarith only [hv]
  rw [joint, Seminorm.sup_apply, Seminorm.comp_apply, max_le_iff] at hj
  refine ⟨v,fun j => ?_,?_,hor⟩
  · have hnorm : ‖y‖ ≤ signingConstant := hj.1
    have hj' := (pi_norm_le_iff_of_nonneg signingConstant_pos.le).mp hnorm (Fin.castAdd d j)
    simpa [y, a, Finset.sum_apply] using hj'
  · have he : LinearMap.funLeft ℝ ℝ (Fin.natAdd k) y =
        ∑ i, (point v i - x i) • u i := by
      funext j
      simp [y, a, Finset.sum_apply, LinearMap.funLeft_apply]
    rw [← he]
    exact hj.2

open scoped Topology Pointwise

/-- Simultaneous signing for the sup norm in the first space, an arbitrary
closed symmetric convex Gaussian body in the second space, and a prescribed
orientation on the rounding errors. A neighbourhood of zero suffices. -/
theorem lemma_one (K : Set (Fin d → ℝ))
    (hclosed : IsClosed K) (hsym : ∀ x ∈ K, -x ∈ K) (hconv : Convex ℝ K)
    (hzero : K ∈ 𝓝 0) (hm : 9/10 ≤ (law d).real K) (b : Fin n → Fin k → ℝ)
    (u : Fin n → Fin d → ℝ) (x c : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hb : ∀ i, ∑ j, (b i j)^2 ≤ 1)
    (hu : ∀ i, ∑ j, (u i j)^2 ≤ 1) :
    ∃ v : Vertex n, (∀ j, |∑ i, (point v i - x i) * b i j| ≤ signingConstant) ∧
      (∑ i, (point v i - x i) • u i) ∈ signingConstant • K ∧
      ∑ i, c i * (point v i - x i) ≤ 0 := by
  let H := gaugeSeminorm ((balanced_iff_neg_mem hconv).mpr (fun {y} => hsym y))
    hconv (absorbent_nhds_zero hzero)
  have he (y) : H y ≤ 1 ↔ y ∈ K := by
    change gauge K y ≤ 1 ↔ y ∈ K
    rw [gauge_le_one_iff_mem_closure hconv hzero, hclosed.closure_eq]
  have hμ : 9/10 ≤ (law d).real {y | H y ≤ 1} := by simpa only [he, Set.ofPred_mem_eq] using hm
  obtain ⟨v,hv,hg,hor⟩ := gaussian_round H (continuous_gauge hconv hzero) hμ b u x c hx hb hu
  let y := ∑ i, (point v i - x i) • u i
  have hp := signingConstant_pos
  refine ⟨v,hv,?_,hor⟩
  refine ⟨signingConstant⁻¹ • y,(he _).mp ?_, smul_inv_smul₀ hp.ne' y⟩
  rw [map_smul_eq_mul, norm_inv, Real.norm_eq_abs, abs_of_pos hp,
      inv_mul_le_iff₀ hp, mul_one]
  exact hg

end Slicing.Body
end
end

@[expose] public section

/-! # §4, page 8. Two independent finite Gaussian processes -/
noncomputable section
namespace Slicing.Paper.Gauss
open MeasureTheory ProbabilityTheory
variable {k m : ℕ}

abbrev Samples (m : ℕ) := (Fin m → ℝ) × (Fin m → ℝ)
abbrev jointLaw (m : ℕ) := (Body.law m).prod (Body.law m)

def process (A : Fin k → Fin m → ℝ) (x : Fin m → ℝ) (i : Fin k) := ∑ j, A i j * x j

def mix (A B : Fin k → Fin m → ℝ) (t : ℝ) (z : Samples m) (i : Fin k) :=
  Real.sqrt t * process A z.1 i + Real.sqrt (1-t) * process B z.2 i

def velocity (A B : Fin k → Fin m → ℝ) (t : ℝ) (z : Samples m) (i : Fin k) :=
  1/(2*Real.sqrt t) * process A z.1 i - 1/(2*Real.sqrt (1-t)) * process B z.2 i

variable (A B : Fin k → Fin m → ℝ)

theorem continuous_process : Continuous (process A) := by
  unfold process
  fun_prop

theorem continuous_mix (t : ℝ) : Continuous (mix A B t) := by
  unfold mix process
  fun_prop

theorem continuous_velocity (t : ℝ) : Continuous (velocity A B t) := by
  unfold velocity process
  fun_prop

@[simp] theorem mix_zero (z : Samples m) : mix A B 0 z = process B z.2 := by
  funext i
  simp [mix]

@[simp] theorem mix_one (z : Samples m) : mix A B 1 z = process A z.1 := by
  funext i
  simp [mix]

theorem integrable_sample_coord (i : Fin m) : Integrable (fun x => x i) (Body.law m) := by
  have hm := measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) i
  have hi : Integrable id (gaussianReal 0 1) := IsGaussian.integrable_id
  exact (hm.integrable_comp hi.aestronglyMeasurable).mpr hi

theorem integrable_process (i : Fin k) :
    Integrable (fun x => process A x i) (Body.law m) :=
  integrable_finsetSum _ fun j _ => (integrable_sample_coord j).const_mul (A i j)

theorem integrable_process_fst (i : Fin k) :
    Integrable (fun z => process A z.1 i) (jointLaw m) :=
  (integrable_process A i).comp_fst _

theorem integrable_process_snd (i : Fin k) :
    Integrable (fun z => process A z.2 i) (jointLaw m) :=
  (integrable_process A i).comp_snd _

theorem integrable_mix (t : ℝ) (i : Fin k) :
    Integrable (fun z => mix A B t z i) (jointLaw m) :=
  ((integrable_process_fst A i).const_mul _).add ((integrable_process_snd B i).const_mul _)

theorem integrable_velocity (t : ℝ) (i : Fin k) :
    Integrable (fun z => velocity A B t z i) (jointLaw m) :=
  ((integrable_process_fst A i).const_mul _).sub ((integrable_process_snd B i).const_mul _)

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # §4. Normalizing the tests in (19)
The factor U is unrestricted. Every positive semidefinite S is UUᵀ. -/
noncomputable section
namespace Slicing.Paper.Gauss
open Finset Slicing.Frame Matrix
variable {k m n : ℕ}

def length (v : Fin m → ℝ) := Real.sqrt (∑ i, v i ^ 2)
theorem length_nn (v : Fin m → ℝ) : 0 ≤ length v := Real.sqrt_nonneg _
theorem length_sq (v : Fin m → ℝ) : length v ^ 2 = ∑ i, v i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

def B1 (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) :=
  ∑ j, σ j ^ 2 * length (v j) ^ 2

theorem B1_nonneg (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ) : 0 ≤ B1 v σ :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- A test of size 1 in the factor coordinates. -/
structure UnitTest (m : ℕ) where
  D : Fin m → ℝ
  U : Fin m → Fin m → ℝ
  size : (∑ i, D i^2) + (∑ i, ∑ h, U i h ^ 2) = 1

namespace UnitTest
variable (u : UnitTest m)

def z (v : Fin m → ℝ) := (v ⬝ᵥ u.D, Real.sqrt (quad (gram u.U) v))

theorem z_nn (v : Fin m → ℝ) : 0 ≤ (u.z v).2 := Real.sqrt_nonneg _

theorem z_le (v : Fin m → ℝ) :
    (u.z v).1 ^ 2 + (u.z v).2 ^ 2 ≤ length v ^ 2 := by
  simp only [z,length_sq,dotProduct]
  rw [Real.sq_sqrt (quad_nn (gram_psd _) _),gram_quad]
  have h := sum_le_sum (s := univ) fun h _ =>
    sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m)) v (fun i => u.U i h)
  rw [← mul_sum,sum_comm (f := fun h i => u.U i h ^ 2)] at h
  refine (add_le_add (sum_mul_sq_le_sq_mul_sq _ v u.D) h).trans_eq ?_
  rw [← mul_add,u.size,mul_one]

theorem D_norm : (∑ i, u.D i^2) ≤ 1 :=
  (le_add_of_nonneg_right (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))).trans_eq
    u.size

theorem U_norm : (∑ i, ∑ h, u.U i h^2) ≤ 1 :=
  (le_add_of_nonneg_left (sum_nonneg (fun _ _ => sq_nonneg _))).trans_eq u.size

end UnitTest

theorem normalize (D : Fin m → ℝ) {S : Cov m} (hs : S.PosSemidef)
    (hn : 0 < (∑ i, D i^2) + S.trace) :
    ∃ u : UnitTest m, ∀ v : Fin m → ℝ,
      (v ⬝ᵥ D, Real.sqrt (quad S v)) = Real.sqrt ((∑ i, D i^2) + S.trace) • u.z v := by
  obtain ⟨U,rfl⟩ := factor hs
  let r := Real.sqrt ((∑ i, D i^2) + (gram U).trace)
  have hr : 0 < r := Real.sqrt_pos.mpr hn
  have hsq : r^2 = (∑ i, D i^2) + ∑ i, ∑ h, U i h ^ 2 := by
    rw [show r^2 = _ from Real.sq_sqrt hn.le,gram_trace]
  have hu : (∑ i, (D i/r)^2) + (∑ i, ∑ h, (U i h/r)^2) = 1 := by
    simp only [div_pow,← sum_div,← add_div,← hsq,div_self (by positivity : r^2 ≠ 0)]
  refine ⟨⟨fun i => D i/r,fun i h => U i h/r,hu⟩,fun v => ?_⟩
  change _ = r • _
  apply Prod.ext
  · simp only [UnitTest.z,Prod.smul_fst,smul_eq_mul,dotProduct,← mul_div_assoc,← sum_div]
    rw [mul_div_assoc,mul_div_cancel₀ _ hr.ne']
  · simp only [UnitTest.z,Prod.smul_snd,smul_eq_mul,gram_quad,← mul_div_assoc,← sum_div,div_pow]
    rw [Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sqrt_sq hr.le,mul_div_cancel₀ _ hr.ne']

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # §5, Lemma 2. The clipping map in Gaussian coordinates -/
noncomputable section
namespace Slicing.Paper.Clip
open Finset Matrix MeasureTheory Slicing.Frame
open Slicing.Body (law)
variable {n m : ℕ}

abbrev Rows (n m : ℕ) := Fin n → Fin m → ℝ

def gaussian (v : Fin m → ℝ) (g : Fin m → ℝ) := ∑ j, v j*g j
def cap (s : ℝ) := 8*Real.sqrt s
def clip (s x : ℝ) := max (-cap s) (min (cap s) x)
def excess (s x : ℝ) := x - clip s x
def err (s : ℝ) (v : Fin m → ℝ) (g : Fin m → ℝ) := excess s (gaussian v g)
def cov (V : Rows n m) : Cov n := Matrix.of fun i j => ∑ a, V i a*V j a
def noise (S : Cov n) (V : Rows n m) (i : Fin n) := err (S i i) (V i)
def mapCov (S : Cov n) (V : Rows n m) : Cov n :=
  Matrix.of fun i j => S i j + 10^4 * ∫ g, noise S V i g * noise S V j g ∂law m
def bounded (S : Cov n) (V : Rows n m) := ∀ i, (∑ l, V i l^2) ≤ 2*S i i
def distance (V W : Rows n m) := ∑ i, ∑ l, (V i l - W i l)^2

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # Section 5, Lemma 2. Continuity of the clipped covariance

The product of two errors is locally dominated by a constant times the
sum of squares of the Gaussian coordinates. The admissible pairs of
matrix factors then form a closed subset of a compact product. -/
noncomputable section
namespace Slicing.Paper.Clip
open Finset Matrix MeasureTheory ProbabilityTheory Slicing.Frame
open Slicing.Body (law)
open scoped Topology
variable {n m : ℕ}

private theorem sample_sq_integrable (m : ℕ) :
    Integrable (fun g : Fin m → ℝ => ∑ l, g l ^ 2) (law m) := by
  refine integrable_finsetSum _ fun l _ => ?_
  have h := (IsGaussian.memLp_id (gaussianReal 0 1) 2 (by simp)).integrable_sq
  have hp := measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) l
  exact (hp.integrable_comp h.aestronglyMeasurable).mpr h

private theorem excess_sq_le (s x : ℝ) : excess s x ^ 2 ≤ x^2 := by
  have hc : 0 ≤ cap s := by unfold cap; positivity
  unfold excess clip
  rcases le_total x (-cap s) with h|h
  · rw [min_eq_right (by linarith), max_eq_left h]
    nlinarith
  rcases le_total x (cap s) with h'|h'
  · rw [min_eq_right h', max_eq_right h]
    simpa using sq_nonneg x
  · rw [min_eq_left h', max_eq_right (by linarith)]
    nlinarith

private theorem noise_sq_bound (S : Cov n) (V : Rows n m) (i : Fin n) (g : Fin m → ℝ) :
    noise S V i g ^ 2 ≤ (∑ l, V i l^2) * ∑ l, g l^2 :=
  (excess_sq_le (S i i) (gaussian (V i) g)).trans (sum_mul_sq_le_sq_mul_sq _ (V i) g)

private theorem noise_dom (S : Cov n) (V W : Rows n m) (i j : Fin n) (g : Fin m → ℝ) :
    ‖noise S V i g * noise S W j g‖ ≤
      ((∑ l, V i l^2) + (∑ l, W j l^2)) * ∑ l, g l^2 := by
  rw [Real.norm_eq_abs,add_mul]
  refine le_trans ?_ (add_le_add (noise_sq_bound S V i g) (noise_sq_bound S W j g))
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (noise S V i g + noise S W j g),
    sq_nonneg (noise S V i g - noise S W j g)]

private theorem continuous_sample (S : Cov n) (V W : Rows n m) (i j : Fin n) :
    Continuous (fun g => noise S V i g * noise S W j g) := by
  unfold noise err excess clip gaussian
  fun_prop

theorem noise_mul_integrable (S : Cov n) (V W : Rows n m) (i j : Fin n) :
    Integrable (fun g => noise S V i g * noise S W j g) (law m) :=
  ((sample_sq_integrable m).const_mul _).mono'
    (continuous_sample S V W i j).aestronglyMeasurable
    (ae_of_all _ (noise_dom S V W i j))

theorem noise_cov_continuous (S : Cov n) (i j : Fin n) :
    Continuous (fun V : Rows n m => ∫ g, noise S V i g * noise S V j g ∂law m) := by
  let A (V : Rows n m) := (∑ l, V i l^2) + (∑ l, V j l^2)
  have ha : Continuous A := by unfold A; fun_prop
  rw [continuous_iff_continuousAt]
  intro V
  have hnear : ∀ᶠ W in 𝓝 V, A W < A V + 1 :=
    ha.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  apply continuousAt_of_dominated
    (bound := fun g => (A V + 1) * ∑ l, g l^2)
  · exact Filter.Eventually.of_forall fun W => (continuous_sample S W W i j).aestronglyMeasurable
  · refine hnear.mono fun W hW => ae_of_all _ fun g => ?_
    exact (noise_dom S W W i j g).trans
      (mul_le_mul_of_nonneg_right hW.le (sum_nonneg fun _ _ => sq_nonneg _))
  · exact (sample_sq_integrable m).const_mul _
  · refine ae_of_all _ fun g => ?_
    unfold noise err excess clip gaussian
    fun_prop

theorem mapCov_continuous (S : Cov n) : Continuous (mapCov S (m := m)) := by
  apply continuous_matrix
  intro i j
  exact continuous_const.add (continuous_const.mul (noise_cov_continuous S i j))

theorem cov_continuous : Continuous (cov (n := n) (m := m)) := by
  apply continuous_matrix
  intro i j
  simp only [cov,Matrix.of_apply]
  fun_prop

theorem bounded_compact (S : Cov n) :
    IsCompact {V : Rows n m | bounded S V} := by
  let B (i : Fin n) := Metric.closedBall (0 : Fin m → ℝ) (Real.sqrt (2*S i i))
  have hB (i : Fin n) : IsCompact (B i) := isCompact_closedBall _ _
  refine (isCompact_pi_infinite hB).of_isClosed_subset ?_ ?_
  · have he : {V : Rows n m | bounded S V} =
        ⋂ i : Fin n, {V : Rows n m | (∑ l, V i l^2) ≤ 2*S i i} := by
      ext V
      simp only [bounded,Set.mem_ofPred_eq,Set.mem_iInter]
    rw [he]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · intro V hV i
    change V i ∈ Metric.closedBall (0 : Fin m → ℝ) (Real.sqrt (2*S i i))
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro l
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (single_le_sum (f := fun a => V i a ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ l)).trans (hV i)

theorem pair_compact (S : Cov n) : IsCompact
    {z : Rows n m × Rows n m | bounded S z.1 ∧ bounded S z.2 ∧ cov z.2 = mapCov S z.1} := by
  let A := {V : Rows n m | bounded S V}
  have he : {z : Rows n m × Rows n m | bounded S z.1 ∧ bounded S z.2 ∧ cov z.2 = mapCov S z.1} =
      (A ×ˢ A) ∩ {z | cov z.2 = mapCov S z.1} := by
    ext z
    simp [A,and_assoc]
  rw [he]
  exact ((bounded_compact S).prod (bounded_compact S)).inter_right
    (isClosed_eq (cov_continuous.comp continuous_snd)
      ((mapCov_continuous S).comp continuous_fst))

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, Lemma 2. Integrated Gram matrices and a common coupling

The common Gaussian component has covariance S in each of the four
blocks. Both clipping errors are integrated on the same probability
space. Factoring the full matrix keeps their cross-covariance. -/
noncomputable section
namespace Slicing.Paper.Clip
open Finset Matrix MeasureTheory Slicing.Frame
open Slicing.Body (law)
variable {n m : ℕ}

section Integrated
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Fin n → Ω → ℝ)

def intGram : Cov n := Matrix.of fun i j => ∫ g, X i g * X j g ∂μ

omit [MeasurableSpace Ω] in
private theorem expand_sq (v : Fin n → ℝ) (g : Ω) :
    (∑ i, v i * X i g)^2 = ∑ i, ∑ j, v i * ((X i g * X j g) * v j) := by
  rw [sq,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

variable (hX : ∀ i j, Integrable (fun g => X i g * X j g) μ)

include hX in
theorem intGram_integrable (v : Fin n → ℝ) :
    Integrable (fun g => (∑ i, v i * X i g)^2) μ := by
  simp_rw [expand_sq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hX i j).mul_const (v j)).const_mul (v i)

include hX in
theorem intGram_quad (v : Fin n → ℝ) :
    quad (intGram μ X) v = ∫ g, (∑ i, v i * X i g)^2 ∂μ := by
  have hi (i j : Fin n) : Integrable (fun g => v i * ((X i g * X j g) * v j)) μ :=
    ((hX i j).mul_const (v j)).const_mul (v i)
  simp_rw [expand_sq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp only [quad,mulVec,dotProduct,intGram,Matrix.of_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),mul_sum]
  exact sum_congr rfl fun j _ => by rw [integral_const_mul,integral_mul_const]

include hX in
theorem intGram_psd : (intGram μ X).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [conjTranspose_apply,star_trivial,intGram,Matrix.of_apply]
    exact integral_congr_ae (ae_of_all _ fun g => mul_comm _ _)
  intro v
  rw [star_trivial]
  change 0 ≤ quad (intGram μ X) v
  rw [intGram_quad μ X hX]
  exact integral_nonneg fun _ => sq_nonneg _

variable (Y : Fin n → Ω → ℝ)

private def doubleIndex : Fin (n+n) → Fin n :=
  Fin.append (fun i : Fin n => i) (fun i : Fin n => i)

private theorem append_integrable
    (hXX : ∀ i j, Integrable (fun g => X i g * X j g) μ)
    (hXY : ∀ i j, Integrable (fun g => X i g * Y j g) μ)
    (hYY : ∀ i j, Integrable (fun g => Y i g * Y j g) μ)
    (i j : Fin (n+n)) :
    Integrable (fun g => Fin.append X Y i g * Fin.append X Y j g) μ := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [Fin.append_left,Fin.append_right]
  · exact hXX _ _
  · exact hXY _ _
  · simpa only [mul_comm] using hXY _ _
  · exact hYY _ _

private theorem integral_diff_sq {x y : Ω → ℝ}
    (hxx : Integrable (fun g => x g * x g) μ)
    (hxy : Integrable (fun g => x g * y g) μ)
    (hyy : Integrable (fun g => y g * y g) μ) :
    (∫ g, (x g - y g)^2 ∂μ) =
      (∫ g, x g * x g ∂μ) - 2*(∫ g, x g * y g ∂μ) + ∫ g, y g * y g ∂μ := by
  have he (g : Ω) : (x g - y g)^2 = x g*x g - 2*(x g*y g) + y g*y g := by ring
  simp_rw [he]
  have hi : Integrable (fun g => x g*x g - 2*(x g*y g)) μ := hxx.sub (hxy.const_mul 2)
  rw [integral_add hi hyy, integral_sub hxx (hxy.const_mul 2),
    integral_const_mul]

private theorem joint_factor {S : Cov n} (hs : S.PosSemidef)
    (hXX : ∀ i j, Integrable (fun g => X i g * X j g) μ)
    (hXY : ∀ i j, Integrable (fun g => X i g * Y j g) μ)
    (hYY : ∀ i j, Integrable (fun g => Y i g * Y j g) μ) :
    ∃ V W : Rows n (n+n),
      cov V = S + (10^4:ℝ) • intGram μ X ∧ cov W = S + (10^4:ℝ) • intGram μ Y ∧
      distance V W = 10^4 * ∑ i, ∫ g, (X i g - Y i g)^2 ∂μ := by
  have hp := intGram_psd μ (Fin.append X Y) (append_integrable μ X Y hXX hXY hYY)
  obtain ⟨U,hU⟩ := factor ((hs.submatrix doubleIndex).add
    (hp.smul (by norm_num : (0:ℝ) ≤ 10^4)))
  let V := fun i : Fin n => U (Fin.castAdd n i)
  let W := fun i : Fin n => U (Fin.natAdd n i)
  have he (i j : Fin (n+n)) : (∑ l, U i l * U j l) =
      S (doubleIndex i) (doubleIndex j) +
        10^4 * ∫ g, Fin.append X Y i g * Fin.append X Y j g ∂μ := by
    have h := congrArg (fun A : Cov (n+n) => A i j) hU
    simpa only [Frame.gram,Matrix.mul_apply,transpose_apply,Matrix.of_apply,intGram,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,submatrix_apply] using h
  have hv (i j : Fin n) : (∑ l, V i l * V j l) =
      S i j + 10^4 * ∫ g, X i g * X j g ∂μ := by
    simpa only [V,doubleIndex,Fin.append_left] using he (Fin.castAdd n i) (Fin.castAdd n j)
  have hw (i j : Fin n) : (∑ l, W i l * W j l) =
      S i j + 10^4 * ∫ g, Y i g * Y j g ∂μ := by
    simpa only [W,doubleIndex,Fin.append_right] using he (Fin.natAdd n i) (Fin.natAdd n j)
  have hvw (i : Fin n) : (∑ l, V i l * W i l) =
      S i i + 10^4 * ∫ g, X i g * Y i g ∂μ := by
    simpa only [V,W,doubleIndex,Fin.append_left,Fin.append_right]
      using he (Fin.castAdd n i) (Fin.natAdd n i)
  refine ⟨V,W,?_,?_,?_⟩
  · ext i j
    exact hv i j
  · ext i j
    exact hw i j
  rw [distance,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h (l : Fin (n+n)) : (V i l-W i l)^2 =
      V i l*V i l-2*(V i l*W i l)+W i l*W i l := by ring
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hv,hw,hvw,
    integral_diff_sq μ (hXX i i) (hXY i i) (hYY i i)]
  ring

end Integrated

variable {S : Cov n}

theorem mapCov_decomp (S : Cov n) (V : Rows n m) :
    mapCov S V = S + (10^4:ℝ) • intGram (law m) (noise S V) := rfl

theorem noise_quad_integrable (S : Cov n) (V : Rows n m) (v : Fin n → ℝ) :
    Integrable (fun g => (∑ i, v i * noise S V i g)^2) (law m) :=
  intGram_integrable _ _ (noise_mul_integrable S V V) v

theorem mapCov_quad (S : Cov n) (V : Rows n m) (v : Fin n → ℝ) :
    quad (mapCov S V) v =
      quad S v + 10^4 * ∫ g, (∑ i, v i * noise S V i g)^2 ∂law m := by
  rw [mapCov_decomp,← intGram_quad (law m) _ (noise_mul_integrable S V V) v]
  simp only [quad,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]

theorem mapCov_psd (hs : S.PosSemidef) (V : Rows n m) : (mapCov S V).PosSemidef :=
  hs.add ((intGram_psd (law m) _ (noise_mul_integrable S V V)).smul
    (by norm_num : (0:ℝ) ≤ 10^4))

theorem mapCov_pair (hs : S.PosSemidef) (V W : Rows n m) :
    ∃ V' W' : Rows n (n+n), cov V' = mapCov S V ∧ cov W' = mapCov S W ∧
      distance V' W' = 10^4 * ∑ i, ∫ g, (noise S V i g - noise S W i g)^2 ∂law m :=
  joint_factor (law m) (noise S V) (noise S W) hs (noise_mul_integrable S V V)
    (noise_mul_integrable S V W) (noise_mul_integrable S W W)

/-- At the fixed point the mean squared error is at most 10⁻⁴ times
the variance of the input Gaussian in every direction. -/
theorem fixed_noise_bound (hs : S.PosSemidef) {V : Rows n m}
    (hfix : cov V = mapCov S V) (v : Fin n → ℝ) :
    (∫ g, (∑ i, v i * noise S V i g)^2 ∂law m) ≤ quad (cov V) v / 10^4 := by
  rw [hfix,mapCov_quad]
  linarith only [quad_nn hs v]

theorem fixed_quad_le {V : Rows n m} (hfix : cov V = mapCov S V) (v : Fin n → ℝ) :
    quad S v ≤ quad (cov V) v := by
  rw [hfix,mapCov_quad]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (integral_nonneg fun g => sq_nonneg _))

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, Lemma 2. The uniform coefficients of the dyadic series -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory Set
open scoped ENNReal

def unif : Measure ℝ :=
  (2:ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Icc (-1) 1)

instance : IsProbabilityMeasure unif where
  measure_univ := by
    rw [unif,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Icc,smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

def xi (x : ℝ) := max (-1) (min 1 x)

theorem xi_bound (x : ℝ) : |xi x| ≤ 1 := by
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem xi_neg (x : ℝ) : xi (-x) = -xi x := by
  simp only [xi,max_def,min_def]
  split_ifs <;> linarith

theorem xi_continuous : Continuous xi := by unfold xi; fun_prop

theorem xi_inside {x : ℝ} (hx : x ∈ Icc (-1) 1) : xi x = x := by
  rw [xi,min_eq_right hx.2,max_eq_right hx.1]

theorem unif_neg : MeasurePreserving (fun x : ℝ => -x) unif unif := by
  have hn : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    ⟨by fun_prop,Measure.map_neg_eq_self volume⟩
  have hset : (fun x : ℝ => -x) ⁻¹' Icc (-1) 1 = Icc (-1) 1 := by
    ext x
    simp only [mem_preimage,mem_Icc]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  have he := hn.restrict_preimage (measurableSet_Icc (a := -1) (b := 1))
  rw [hset] at he
  exact he.smul_measure _

theorem unif_interval (a b u : ℝ) (ha : 0 < |a|) (hu : 0 ≤ u) :
    unif.real {x | |a * xi x - b| ≤ u} ≤ u / |a| := by
  have h₀ := abs_pos.mp ha
  have hsub : {x | |a * xi x - b| ≤ u} ∩ Icc (-1) 1 ⊆
      Icc (b/a - u/|a|) (b/a + u/|a|) := by
    rintro x ⟨hx,hi⟩
    change |a * xi x - b| ≤ u at hx
    rw [xi_inside hi] at hx
    have he : |x - b/a| ≤ u/|a| := by
      rw [show x-b/a = (a*x-b)/a by field_simp,abs_div]
      exact div_le_div_of_nonneg_right hx ha.le
    obtain ⟨h₁,h₂⟩ := abs_le.mp he
    exact ⟨by linarith,by linarith⟩
  have hm := measureReal_mono (μ := volume) hsub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  rw [Real.volume_real_Icc,show b/a + u/|a| - (b/a - u/|a|) = 2*(u/|a|) by ring,
    max_eq_left (by positivity)] at hm
  rw [measureReal_def,unif,Measure.smul_apply,Measure.restrict_apply' measurableSet_Icc,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans_eq (by ring)

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, Lemma 2. The infinite sequence of independent copies

Separating the first coordinate from the tail gives the product
distribution used in the geometric series of clipped random vectors. -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def iid : Measure (ℕ → Ω) := Measure.infinitePi (fun _ : ℕ => μ)

instance : IsProbabilityMeasure (iid μ) := by unfold iid; infer_instance

theorem iid_eval (i : ℕ) :
    MeasurePreserving (fun z : ℕ → Ω => z i) (iid μ) μ :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i

theorem iid_map (f : Ω → Ω) (hf : MeasurePreserving f μ μ) :
    MeasurePreserving (fun z : ℕ → Ω => fun i => f (z i)) (iid μ) (iid μ) := by
  refine ⟨by have := hf.measurable; fun_prop,?_⟩
  rw [iid,Measure.infinitePi_map_pi _ (f := fun _ => f) (fun _ => hf.measurable)]
  simp only [hf.map_eq]

theorem iid_tail : MeasurePreserving (fun z : ℕ → Ω => fun i => z (i+1))
    (iid μ) (iid μ) := by
  exact ⟨by fun_prop,Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => μ) (f := Nat.succ) Nat.succ_injective⟩

theorem head_indep_tail :
    IndepFun (fun z : ℕ → Ω => z 0) (fun z : ℕ → Ω => fun i => z (i+1)) (iid μ) := by
  have hi : iIndepFun (fun (i : ℕ) (z : ℕ → Ω) => z i) (iid μ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ x => x) (fun _ => measurable_id)
  let s : Set ℕ := {0}
  have h := hi.indepFun_set s sᶜ disjoint_compl_right (fun _ => by fun_prop)
  exact h.comp
    (φ := fun x : s → Ω => x ⟨0,by simp [s]⟩)
    (ψ := fun x : ↥(sᶜ : Set ℕ) → Ω => fun i : ℕ => x ⟨i+1,by simp [s]⟩)
    (by fun_prop) (by fun_prop)

theorem head_tail :
    MeasurePreserving (fun z : ℕ → Ω => (z 0, fun i => z (i+1))) (iid μ) (μ.prod (iid μ)) := by
  refine ⟨by fun_prop,?_⟩
  rw [(head_indep_tail μ).map_prod_eq_prod_map_map
    (iid_eval μ 0).measurable.aemeasurable (iid_tail μ).measurable.aemeasurable,
    (iid_eval μ 0).map_eq,(iid_tail μ).map_eq]

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, Lemma 2. Fixed point for the covariance map

Minimize the squared distance between two jointly represented Gaussian
vectors whose covariances are successive iterates. The joint Gram matrix
has order 2n, so this one fixed factor dimension suffices. Coupling both
images by the same Gaussian strictly decreases any positive minimum. -/
noncomputable section
namespace Slicing.Paper.Clip
open Matrix Finset Slicing.Frame
variable {n m : ℕ} {S : Cov n} {V W : Rows n m}

theorem distance_nonnegative (V W : Rows n m) : 0 ≤ distance V W :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem distance_zero (h : distance V W ≤ 0) : V = W := by
  funext i j
  have hi : (∑ a, (V i a - W i a)^2) ≤ distance V W :=
    single_le_sum (f := fun l => ∑ a, (V l a - W l a)^2)
      (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ i)
  have hj := (single_le_sum (f := fun a => (V i a - W i a)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans (hi.trans h)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hj (sq_nonneg _)))

theorem diag_cov (V : Rows n m) (i : Fin n) :
    cov V i i = ∑ a, V i a ^ 2 := by simp only [cov,of_apply,sq]

theorem bounded_zero (hs : S.PosSemidef) : bounded S (0 : Rows n m) := by
  intro i
  simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hs.diag_nonneg (i := i))

def pairs (S : Cov n) (m : ℕ) :=
  {z : Rows n m × Rows n m | bounded S z.1 ∧ bounded S z.2 ∧ cov z.2 = mapCov S z.1}

theorem fixed_of_coupling
    (hc : IsCompact (pairs S m)) (he : (pairs S m).Nonempty)
    (hpair : ∀ z ∈ pairs S m, ∃ z' ∈ pairs S m, distance z'.1 z'.2 ≤ distance z.1 z.2/2) :
    ∃ V : Rows n m, bounded S V ∧ cov V = mapCov S V := by
  let d (z : Rows n m × Rows n m) := distance z.1 z.2
  have hd : Continuous d := by unfold d distance; fun_prop
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn he hd.continuousOn
  obtain ⟨u,hu,hsmall⟩ := hpair z hz
  have hh : d z ≤ d z/2 := (hmin hu).trans hsmall
  have h : z.1 = z.2 := distance_zero (by change d z ≤ 0; linarith only [hh])
  exact ⟨z.1,hz.1,(congrArg cov h).trans hz.2.2⟩

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # Section 4, page 8. The first coordinate in (19)

For one Gaussian sample the Euclidean length of the combined coefficient
vector controls every unit direction. Its second moment is exactly B₁. -/
noncomputable section
namespace Slicing.Paper.Gauss
open MeasureTheory ProbabilityTheory Finset Matrix
open Slicing.Body (law)
variable {k m n : ℕ}

theorem dot_second_moment (a : Fin k → ℝ) :
    Integrable (fun g => (a ⬝ᵥ g)^2) (law k) ∧ (∫ g, (a ⬝ᵥ g)^2 ∂law k) = ∑ i, a i ^ 2 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin k)) := innerSL ℝ (WithLp.toLp 2 a)
  let μ := stdGaussian (EuclideanSpace ℝ (Fin k))
  have hm : MeasurePreserving (WithLp.toLp 2) (law k) μ := ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have hlp := IsGaussian.memLp_dual μ L 2 (by simp)
  have he : (fun g => (a ⬝ᵥ g)^2) =
      (fun x => (L x)^2) ∘ (WithLp.toLp 2 : (Fin k → ℝ) → _) := by
    funext g
    simp only [Function.comp_apply,dotProduct,L,innerSL_apply_apply,PiLp.inner_apply,Real.inner_apply]
  rw [he]
  refine ⟨(hm.integrable_comp hlp.integrable_sq.aestronglyMeasurable).mpr hlp.integrable_sq,?_⟩
  have hv := variance_dual_stdGaussian L
  rw [variance_eq_sub hlp,integral_strongDual_stdGaussian] at hv
  simp only [Pi.pow_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] at hv
  calc
    _ = ∫ x, (L x)^2 ∂μ := by
      rw [← hm.map_eq,integral_map hm.measurable.aemeasurable (by fun_prop)]
      rfl
    _ = ‖L‖^2 := hv
    _ = _ := by
      rw [show L = innerSL ℝ (WithLp.toLp 2 a) from rfl,innerSL_apply_norm,PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]

theorem dot_le_length (a D : Fin m → ℝ) (hD : ∑ i, D i ^ 2 ≤ 1) :
    |a ⬝ᵥ D| ≤ length a := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (sum_mul_sq_le_sq_mul_sq _ a D).trans
    (mul_le_of_le_one_right (sum_nonneg (fun _ _ => sq_nonneg _)) hD)

variable (v : Fin k → Fin m → ℝ) (σ : Fin k → ℝ)

def linearEnvelope (g : Fin k → ℝ) := length (fun i => ∑ j, σ j*g j*v j i)

theorem linear_le (g : Fin k → ℝ) (D : Fin m → ℝ) (hD : ∑ i, D i ^ 2 ≤ 1) :
    |∑ j, σ j*g j*(v j ⬝ᵥ D)| ≤ linearEnvelope v σ g := by
  have he : (∑ j, σ j*g j*(v j ⬝ᵥ D)) = (fun i => ∑ j, σ j*g j*v j i) ⬝ᵥ D := by
    simp only [dotProduct,mul_sum,sum_mul,mul_assoc]
    exact sum_comm
  rw [he]
  exact dot_le_length _ D hD

theorem linearEnvelope_sq (g : Fin k → ℝ) :
    linearEnvelope v σ g ^ 2 = ∑ i, ((fun j => σ j*v j i) ⬝ᵥ g)^2 := by
  rw [linearEnvelope,length_sq]
  refine sum_congr rfl fun i _ => ?_
  unfold dotProduct
  congr 1
  exact sum_congr rfl fun j _ => by ring

theorem linearEnvelope_sq_mean :
    (∫ g, linearEnvelope v σ g ^ 2 ∂law k) = B1 v σ := by
  simp_rw [linearEnvelope_sq]
  rw [integral_finsetSum _ (fun i _ => (dot_second_moment _).1)]
  simp_rw [fun a => (dot_second_moment a).2,mul_pow]
  rw [sum_comm]
  simp only [B1,length_sq,mul_sum]

theorem linearEnvelope_memLp : MemLp (linearEnvelope v σ) 2 (law k) := by
  have hc : Continuous (linearEnvelope v σ) := by unfold linearEnvelope length; fun_prop
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  simp_rw [linearEnvelope_sq]
  exact integrable_finsetSum _ fun i _ => (dot_second_moment _).1

theorem linearEnvelope_integrable : Integrable (linearEnvelope v σ) (law k) :=
  (linearEnvelope_memLp v σ).integrable (by norm_num)

theorem linearEnvelope_mean :
    (∫ g, linearEnvelope v σ g ∂law k) ≤ Real.sqrt (B1 v σ) := by
  have hv := variance_nonneg (linearEnvelope v σ) (law k)
  rw [variance_eq_sub (linearEnvelope_memLp v σ)] at hv
  apply Real.le_sqrt_of_sq_le
  rw [← linearEnvelope_sq_mean]
  exact sub_nonneg.mp hv

end Slicing.Paper.Gauss
end
end

@[expose] public section

/-! # Section 5, Lemma 2. Laws of the Gaussian coordinates and the clipping map

Every linear projection of the vector of scores has its variance determined
by the covariance matrix. The joint law, and hence the matrix of second
moments after clipping, is independent of the chosen factor. -/
noncomputable section
namespace Slicing.Paper.Clip
open Finset Matrix MeasureTheory ProbabilityTheory Slicing.Frame
open Slicing.Body (law)
variable {n m m' : ℕ}

theorem gaussian_law (v : Fin m → ℝ) :
    (law m).map (gaussian v) = gaussianReal 0 (∑ i, v i^2).toNNReal := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) := innerSL ℝ (WithLp.toLp 2 v)
  have he : gaussian v = L ∘ (WithLp.toLp 2 : (Fin m → ℝ) → _) := by
    funext g
    simp only [gaussian,L,Function.comp_apply,innerSL_apply_apply,PiLp.inner_apply,Real.inner_apply]
  have hh : ‖L‖^2 = ∑ i, v i^2 := by
    rw [show L = innerSL ℝ (WithLp.toLp 2 v) from rfl,innerSL_apply_norm,
      PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  rw [he,← Measure.map_map L.continuous.measurable (by fun_prop),law,map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian,hh]

theorem gaussian_sq_integrable (v : Fin m → ℝ) :
    Integrable (fun g => (gaussian v g)^2) (law m) := (Gauss.dot_second_moment v).1

theorem gaussian_sq_mean (v : Fin m → ℝ) :
    (∫ g, (gaussian v g)^2 ∂law m) = ∑ i, v i^2 := (Gauss.dot_second_moment v).2

private theorem score_cont (v : Fin m → ℝ) : Continuous (gaussian v) := by
  unfold gaussian
  fun_prop

theorem gaussian_memLp (v : Fin m → ℝ) : MemLp (gaussian v) 2 (law m) :=
  (memLp_two_iff_integrable_sq (score_cont v).aestronglyMeasurable).mpr (gaussian_sq_integrable v)

theorem gaussian_mgf (v : Fin m → ℝ) (a : ℝ) :
    mgf (gaussian v) (law m) a = Real.exp ((∑ i, v i^2)*a^2/2) := by
  have h : HasLaw (gaussian v) (gaussianReal 0 (∑ i, v i^2).toNNReal) (law m) :=
    ⟨(score_cont v).aemeasurable,gaussian_law v⟩
  rw [mgf_gaussianReal h,Real.coe_toNNReal _ (sum_nonneg fun _ _ => sq_nonneg _),zero_mul,zero_add]

theorem gaussian_tail (v : Fin m → ℝ) (u : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (law m).real {g | u ≤ gaussian v g} ≤ Real.exp (-a*u + (∑ i, v i^2)*a^2/2) := by
  have h : 0 < mgf (gaussian v) (law m) a := by rw [gaussian_mgf]; exact Real.exp_pos _
  refine (measure_ge_le_exp_mul_mgf u ha (mgf_pos_iff.mp h)).trans_eq ?_
  rw [gaussian_mgf,Real.exp_add]

/-- The full unclipped Gaussian vector, with the common Gaussian sample g. -/
def vector (V : Rows n m) (g : Fin m → ℝ) (i : Fin n) := gaussian (V i) g

theorem vector_continuous (V : Rows n m) : Continuous (vector V) :=
  continuous_pi fun i => score_cont (V i)

private theorem functional (L : StrongDual ℝ (Fin n → ℝ)) (z : Fin n → ℝ) :
    L z = ∑ i, L (Pi.single i 1) * z i := by
  have he : ∑ i, z i • (Pi.single i 1 : Fin n → ℝ) = z := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    L z = L (∑ i, z i • (Pi.single i 1 : Fin n → ℝ)) := congrArg L he.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

private theorem projected_vector (V : Rows n m) (L : StrongDual ℝ (Fin n → ℝ)) :
    L ∘ vector V = gaussian (fun j => ∑ i, L (Pi.single i 1) * V i j) := by
  funext g
  rw [Function.comp_apply,functional]
  simp only [vector,gaussian,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

theorem vector_variance (V : Rows n m) (a : Fin n → ℝ) :
    (∑ j, (∑ i, a i * V i j)^2) = quad (cov V) a := by
  have he : cov V = Matrix.of V * (Matrix.of V)ᵀ := by
    ext i j
    simp [cov,Matrix.mul_apply]
  rw [he,quad,← mulVec_mulVec,mulVec_transpose,dotProduct_mulVec]
  simp only [dotProduct,vecMul,of_apply,sq]

theorem projection_law (V : Rows n m) (L : StrongDual ℝ (Fin n → ℝ)) :
    ((law m).map (vector V)).map L =
      gaussianReal 0 (quad (cov V) (fun i => L (Pi.single i 1))).toNNReal := by
  rw [Measure.map_map L.continuous.measurable (vector_continuous V).measurable,
    projected_vector,gaussian_law,vector_variance]

theorem vector_law_eq {V : Rows n m} {W : Rows n m'} (h : cov V = cov W) :
    (law m).map (vector V) = (law m').map (vector W) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,projection_law,
    projection_law,h]

theorem mapCov_eq (S : Cov n) {V : Rows n m} {W : Rows n m'} (h : cov V = cov W) :
    mapCov S V = mapCov S W := by
  ext i j
  let f (z : Fin n → ℝ) := excess (S i i) (z i) * excess (S j j) (z j)
  have hf : Continuous f := by unfold f excess clip; fun_prop
  have hh : (∫ g, f (vector V g) ∂law m) = ∫ g, f (vector W g) ∂law m' := by
    rw [← integral_map (vector_continuous V).aemeasurable hf.aestronglyMeasurable,
      ← integral_map (vector_continuous W).aemeasurable hf.aestronglyMeasurable,vector_law_eq h]
  change S i j + 10^4 * (∫ g, f (vector V g) ∂law m) =
    S i j + 10^4 * (∫ g, f (vector W g) ∂law m')
  rw [hh]

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, Lemma 2. Contraction of the clipping errors

Use the same Gaussian for the two vectors. Outside the two clipping
tails the error difference vanishes. Its square is bounded by the square
of the difference of the linear forms. A third exponential controls
large values of this difference. -/
noncomputable section
namespace Slicing.Paper.Clip
open Finset MeasureTheory ProbabilityTheory
open Slicing.Body (law)
variable {m : ℕ} {s x y : ℝ}

private theorem tail_constant : 384 * Real.exp (-16) ≤ 1/20000 := by
  have h : (27:ℝ)/10 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10) h 16
  rw [← Real.exp_nat_mul, mul_one, Nat.cast_ofNat] at hp
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith only [hp]

private def tail (s x : ℝ) :=
  Real.exp (-32) *
    (Real.exp (4/Real.sqrt s*x) + Real.exp (-(4/Real.sqrt s)*x))

private theorem tail_nn (s x : ℝ) : 0 ≤ tail s x := by unfold tail; positivity

private theorem tail_abs (hs : 0 < s) (x : ℝ) :
    Real.exp (4*(|x|/Real.sqrt s) - 32) ≤ tail s x := by
  have hp := Real.sqrt_pos.mpr hs
  unfold tail
  rw [sub_eq_neg_add,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,mul_div_assoc',div_mul_eq_mul_div]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h,neg_mul,div_mul_eq_mul_div,
      show 4*(-x/Real.sqrt s) = -(4*x/Real.sqrt s) by ring]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

private theorem tail_one (hs : 0 < s) (hx : cap s ≤ |x|) : 1 ≤ tail s x := by
  have h : 8 ≤ |x|/Real.sqrt s := (le_div_iff₀ (Real.sqrt_pos.mpr hs)).mpr hx
  exact (Real.one_le_exp (by linarith only [h] : 0 ≤ 4*(|x|/Real.sqrt s)-32)).trans
    (tail_abs hs x)

private theorem tail_square (hs : 0 < s) (hx : cap s ≤ |x|) :
    x^2 ≤ 64*s*tail s x := by
  have hp := Real.sqrt_pos.mpr hs
  let z := |x|/Real.sqrt s
  have h : 8 ≤ z := (le_div_iff₀ hp).mpr hx
  have he : z ≤ 8 * Real.exp (2*z-16) := by
    linarith only [h,Real.add_one_le_exp (2*z-16)]
  have h₂ := pow_le_pow_left₀ (by linarith only [h] : 0 ≤ z) he 2
  rw [mul_pow,← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(2*z-16) = 4*z-32 by norm_num; ring] at h₂
  have h₃ : z^2 ≤ 64*tail s x :=
    h₂.trans (by rw [show (8:ℝ)^2=64 by norm_num]; exact mul_le_mul_of_nonneg_left (tail_abs hs x) (by norm_num))
  unfold z at h₃
  rw [div_pow,sq_abs,Real.sq_sqrt hs.le,div_le_iff₀ hs] at h₃
  exact h₃.trans_eq (by ring)

private theorem vanish (h : |x| ≤ cap s) : excess s x = 0 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [excess,clip,min_eq_right h₂,max_eq_right h₁,sub_self]

private theorem excess_lip (s x y : ℝ) : (excess s x - excess s y)^2 ≤ (x-y)^2 := by
  have hp : 0 ≤ cap s := by unfold cap; positivity
  apply sq_le_sq.mpr
  unfold excess clip
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    apply abs_le.mpr
    constructor <;> simp only [max_def,min_def] <;> split_ifs <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply abs_le.mpr
    constructor <;> simp only [max_def,min_def] <;> split_ifs <;> linarith

private theorem tail_majorant (hs : 0 < s) {D : ℝ} (hD : 0 < D) (x y : ℝ) :
    (excess s x - excess s y)^2 ≤
      64*D*(tail s x + tail s y + tail D (x-y)) := by
  have hn := tail_nn s x
  have hn' := tail_nn s y
  have hd := tail_nn D (x-y)
  rcases le_total (cap D) |x-y| with h|h
  · refine (excess_lip s x y).trans ((tail_square hD h).trans ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg hn hn')) (by positivity)
  by_cases he : |x| ≤ cap s ∧ |y| ≤ cap s
  · rw [vanish he.1,vanish he.2,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  have he' : 1 ≤ tail s x + tail s y + tail D (x-y) := by
    apply le_add_of_le_of_nonneg _ hd
    by_cases hx : |x| ≤ cap s
    · exact le_add_of_nonneg_of_le hn (tail_one hs (le_of_not_ge (fun hy => he ⟨hx,hy⟩)))
    · exact le_add_of_le_of_nonneg (tail_one hs (le_of_not_ge hx)) hn'
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,cap,mul_pow,Real.sq_sqrt hD.le,show (8:ℝ)^2 = 64 by norm_num] at hsq
  exact (excess_lip s x y).trans (hsq.trans (le_mul_of_one_le_right (by positivity) he'))

private theorem tail_mean (s : ℝ) (v : Fin m → ℝ) (hs : 0 < s)
    (hv : (∑ i, v i^2) ≤ 2*s) :
    Integrable (fun g => tail s (gaussian v g)) (law m) ∧
    (∫ g, tail s (gaussian v g) ∂law m) ≤ 2*Real.exp (-16) := by
  let a := 4/Real.sqrt s
  have hi (b : ℝ) : Integrable (fun g => Real.exp (b * gaussian v g)) (law m) :=
    mgf_pos_iff.mp (by rw [gaussian_mgf]; exact Real.exp_pos _)
  refine ⟨((hi a).add (hi (-a))).const_mul _,?_⟩
  unfold tail
  rw [integral_const_mul,integral_add (hi a) (hi (-a))]
  change Real.exp (-32)*(mgf (gaussian v) (law m) a + mgf (gaussian v) (law m) (-a)) ≤ _
  rw [gaussian_mgf,gaussian_mgf,neg_sq,← two_mul,mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have h : (∑ i, v i ^ 2)*a^2 ≤ 32 := by
    refine (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans_eq ?_
    rw [show a^2 = 4^2/s by unfold a; rw [div_pow,Real.sq_sqrt hs.le]]
    field_simp
    norm_num
  linarith

theorem err_diff (s : ℝ) (v w : Fin m → ℝ) (hs : 0 ≤ s)
    (hv : (∑ i, v i^2) ≤ 2*s) (hw : (∑ i, w i^2) ≤ 2*s) :
    (∫ g, (err s v g - err s w g)^2 ∂law m) ≤
      1/20000 * ∑ i, (v i-w i)^2 := by
  let D := ∑ i, (v i-w i)^2
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  rcases hD.eq_or_lt with he|hd
  · have he' : v = w := by
      funext i
      have hi := (sum_eq_zero_iff_of_nonneg (s := univ)
        (f := fun i => (v i - w i)^2) (fun _ _ => sq_nonneg _)).mp he.symm i (mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    simp [he']
  have hs' : 0 < s := by
    refine lt_of_le_of_ne hs ?_
    intro hzero
    have he := sum_le_sum (s := univ) fun i _ =>
      (show (v i-w i)^2 ≤ 2*((v i)^2+(w i)^2) by linarith only [sq_nonneg (v i+w i)])
    rw [← mul_sum,sum_add_distrib] at he
    unfold D at hd
    linarith only [he,hd,hv,hw,hzero]
  have h₁ := tail_mean s v hs' hv
  have h₂ := tail_mean s w hs' hw
  have h₃ := tail_mean D (v-w) hd (show D ≤ 2*D by linarith only [hd])
  have he (g : Fin m → ℝ) : gaussian (v-w) g = gaussian v g - gaussian w g := by
    simp only [gaussian,Pi.sub_apply,sub_mul,sum_sub_distrib]
  refine (integral_mono_of_nonneg (ae_of_all _ (fun g => sq_nonneg _))
    (((h₁.1.add h₂.1).add h₃.1).const_mul (64*D)) (ae_of_all _ ?_)).trans ?_
  · intro g
    simp only [Pi.add_apply,he]
    exact tail_majorant hs' hd _ _
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add (f := fun g => tail s (gaussian v g) + tail s (gaussian w g)) (h₁.1.add h₂.1) h₃.1,integral_add h₁.1 h₂.1]
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁.2 h₂.2) h₃.2)
      (by positivity : 0 ≤ 64*D)).trans ?_
    change _ ≤ 1/20000 * D
    linarith only [mul_le_mul_of_nonneg_right tail_constant hD]

theorem err_sq (s : ℝ) (v : Fin m → ℝ) (hs : 0 ≤ s) (hv : (∑ i, v i^2) ≤ 2*s) :
    (∫ g, (err s v g)^2 ∂law m) ≤ 1/20000 * ∑ i, v i^2 := by
  have h₀ (g : Fin m → ℝ) : err s 0 g = 0 := by
    apply vanish
    simp [gaussian,cap]
  simpa only [h₀,sub_zero,Pi.zero_apply] using
    err_diff s v 0 hs hv (by simp; positivity)

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, Lemma 2. A fixed point for the clipping map -/
noncomputable section
namespace Slicing.Paper.Clip
open Matrix Finset Slicing.Frame MeasureTheory
open Slicing.Body (law)
variable {n m : ℕ} {S : Cov n}

theorem output_bounded (hs : S.PosSemidef) {V W : Rows n m}
    (hv : bounded S V) (he : cov W = mapCov S V) : bounded S W := by
  intro i
  rw [← diag_cov W i,he]
  change S i i + 10^4 * (∫ g, err (S i i) (V i) g * err (S i i) (V i) g ∂law m) ≤ _
  simp_rw [← sq]
  have hi := hs.diag_nonneg (i := i)
  linarith only [hi, hv i, err_sq _ _ hi (hv i)]

theorem fixed (hs : S.PosSemidef) :
    ∃ V : Rows n (n+n), bounded S V ∧ cov V = mapCov S V := by
  apply fixed_of_coupling (pair_compact S)
  · let V : Rows n (n+n) := 0
    obtain ⟨W,_,hw,_,_⟩ := mapCov_pair hs V V
    exact ⟨(V,W),bounded_zero hs,output_bounded hs (bounded_zero hs) hw,hw⟩
  · rintro ⟨V,W⟩ ⟨hv,hw,he⟩
    change bounded S V at hv
    change bounded S W at hw
    change cov W = mapCov S V at he
    obtain ⟨V',W',h₁,h₂,h₃⟩ := mapCov_pair hs V W
    refine ⟨(V',W'),⟨output_bounded hs hv h₁,output_bounded hs hw h₂,
      h₂.trans (mapCov_eq S (he.trans h₁.symm))⟩,?_⟩
    change distance V' W' ≤ distance V W / 2
    rw [h₃]
    have hd : (∑ i, ∫ g, (noise S V i g - noise S W i g)^2 ∂law (n+n)) ≤
        1/20000 * distance V W := by
      unfold distance
      rw [mul_sum]
      exact sum_le_sum fun i _ => err_diff _ _ _ hs.diag_nonneg (hv i) (hw i)
    linarith only [hd]

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, Lemma 2. Multiplication of the clipped sample by an independent uniform -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory Finset Slicing.Frame
open Slicing.Body (law)
variable {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}

def coef (y : Ω → Fin n → ℝ) (z : Ω × ℝ) (i : Fin n) := xi z.2 * y z.1 i

theorem coef_measurable {y : Ω → Fin n → ℝ} (h : Measurable y) :
    Measurable (coef y) := by
  have hx := xi_continuous.measurable
  unfold coef
  fun_prop

omit [MeasurableSpace Ω] in
theorem coef_bound {y : Ω → Fin n → ℝ} {c : Fin n → ℝ}
    (h : ∀ x i, |y x i| ≤ c i) (z : Ω × ℝ) (i : Fin n) : |coef y z i| ≤ c i := by
  rw [coef,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (xi_bound z.2)).trans (h z.1 i)

theorem bounded_sq_integrable {x : Ω → ℝ} {b : ℝ}
    (hx : Measurable x) (hb : ∀ t, |x t| ≤ b) (P : Measure Ω) [IsFiniteMeasure P] :
    Integrable (fun t => x t ^ 2) P := by
  refine .of_bound (by fun_prop) (b^2) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb t) _

theorem coef_moment {y : Ω → Fin n → ℝ} {c : Fin n → ℝ} (hy : Measurable y)
    (h : ∀ x i, |y x i| ≤ c i) (P : Measure Ω) [IsProbabilityMeasure P] (i : Fin n) :
    (∫ t, (coef y t i)^2 ∂P.prod unif) ≤ ∫ x, (y x i)^2 ∂P := by
  have hm := coef_measurable hy
  have hb := coef_bound h
  calc
    _ ≤ ∫ t : Ω × ℝ, (y t.1 i)^2 ∂P.prod unif := by
      refine integral_mono (bounded_sq_integrable (by fun_prop) (fun t => hb t i) _)
        (bounded_sq_integrable (by fun_prop) (fun t : Ω × ℝ => h t.1 i) _) fun t => ?_
      simp only [coef,mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (xi_bound t.2))
    _ = _ := by rw [integral_fun_fst (fun x => (y x i)^2)]; simp

theorem abs_clip_le (s x : ℝ) : |clip s x| ≤ cap s := by
  have h : 0 ≤ cap s := by unfold cap; positivity
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem abs_clip_le_abs (s x : ℝ) : |clip s x| ≤ |x| := by
  have h : 0 ≤ cap s := by unfold cap; positivity
  refine abs_le.mpr ⟨?_,max_le (by linarith [abs_nonneg x]) ((min_le_right _ _).trans (le_abs_self x))⟩
  exact le_max_of_le_right (le_min (by linarith [abs_nonneg x]) (neg_abs_le _))

theorem clip_moment {S : Cov n} {V : Rows n m} (hv : bounded S V) (i : Fin n) :
    (∫ g, (clip (S i i) (gaussian (V i) g))^2 ∂law m) ≤ 2*S i i := by
  have hi := bounded_sq_integrable (x := fun g => clip (S i i) (gaussian (V i) g))
    (by unfold clip gaussian; fun_prop) (fun _ => abs_clip_le _ _) (law m)
  refine (integral_mono hi (gaussian_sq_integrable (V i)) (fun g => ?_)).trans
    ((gaussian_sq_mean _).trans_le (hv i))
  exact sq_le_sq.mpr (abs_clip_le_abs _ _)

theorem iid_neg (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurePreserving (fun z : ℕ → Ω × ℝ => fun i => ((z i).1,-(z i).2))
      (iid (P.prod unif)) (iid (P.prod unif)) := by
  apply iid_map _ (Prod.map id (fun x : ℝ => -x))
  refine ⟨by fun_prop,?_⟩
  rw [← Measure.map_prod_map _ _ measurable_id unif_neg.measurable,
    Measure.map_id,unif_neg.map_eq]

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, page 9. The logarithmic conclusion of Lemma 2

Integrate the upper tail of the positive part of
(log s − log Y)/2. The small-ball bound gives an exponential tail,
and integrability of Y controls the other part of log Y. -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ} {s C M : ℝ}

/-- Layer cake, without an a priori integrability assumption on X. -/
theorem exp_tail_mean (hX : Measurable X) (h₀ : ∀ x, 0 ≤ X x) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → P.real {x | t < X x} ≤ C*Real.exp (-t)) :
    Integrable X P ∧ (∫ x, X x ∂P) ≤ C := by
  have hx : 0 ≤ᵐ[P] X := ae_of_all _ h₀
  have hi : Integrable (fun t : ℝ => C * Real.exp (-t)) (volume.restrict (Set.Ioi 0)) :=
    Integrable.const_mul (integrableOn_exp_neg_Ioi 0) C
  have hs : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] (fun t => C * Real.exp (-t)) :=
    ae_of_all _ fun t => mul_nonneg hC (Real.exp_pos _).le
  have hb : (∫⁻ x, ENNReal.ofReal (X x) ∂P) ≤ ENNReal.ofReal C := by
    rw [lintegral_eq_lintegral_meas_lt _ hx hX.aemeasurable]
    calc
      _ ≤ ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (C * Real.exp (-t)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
        simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
          ENNReal.ofReal_le_ofReal (h t ht)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi hs,integral_const_mul,
          integral_exp_neg_Ioi_zero,mul_one]
  refine ⟨⟨hX.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hx).mpr
    (hb.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hx hX.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hC)

/-- Y can include a nonnegative regularization of the squared score. -/
theorem small_log_of_tail (hY : Measurable Y) (hi : Integrable Y P) (hy : ∀ x, 0 ≤ Y x)
    (hs : 0 < s) (hC : 0 ≤ C)
    (h : ∀ u : ℝ, 0 < u → P.real {x | Y x ≤ u^2*s} ≤ C*u) :
    Integrable (fun x => Real.log (Y x)) P ∧
      Real.log s - 2*C ≤ ∫ x, Real.log (Y x) ∂P := by
  let Z := fun x => max ((Real.log s - Real.log (Y x))/2) 0
  have hm : Measurable Z := by unfold Z; fun_prop
  have ht (t : ℝ) (ht : 0 < t) : P.real {x | t < Z x} ≤ C*Real.exp (-t) := by
    refine le_trans (measureReal_mono ?_) (h _ (Real.exp_pos (-t)))
    intro x hx
    change Y x ≤ Real.exp (-t)^2*s
    rcases (hy x).eq_or_lt with he|hp
    · rw [← he]
      positivity
    have hh := (lt_max_iff.mp hx).resolve_right ht.not_gt
    calc
      Y x = Real.exp (Real.log (Y x)) := (Real.exp_log hp).symm
      _ ≤ Real.exp ((-t + -t) + Real.log s) :=
        Real.exp_le_exp.mpr (by linarith only [hh])
      _ = _ := by rw [Real.exp_add,Real.exp_add,Real.exp_log hs,sq]
  obtain ⟨hZ,hb⟩ := exp_tail_mean hm (fun _ => le_max_right _ _) hC ht
  have hl (x) : Real.log s - 2*Z x ≤ Real.log (Y x) := by
    have hx : (Real.log s - Real.log (Y x))/2 ≤ Z x := le_max_left _ _
    linarith only [hx]
  have hL : Integrable (fun x => Real.log (Y x)) P := by
    refine ((hi.add (integrable_const |Real.log s|)).add (hZ.const_mul 2)).mono'
      hY.log.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs,Pi.add_apply]
    have h₀ : 0 ≤ Z x := le_max_right _ _
    exact abs_le.mpr ⟨by linarith only [hl x,neg_le_abs (Real.log s),hy x],
      by linarith only [Real.log_le_self (hy x),abs_nonneg (Real.log s),h₀]⟩
  refine ⟨hL,?_⟩
  have ha := integral_mono ((integrable_const (Real.log s)).sub (hZ.const_mul 2)) hL hl
  simp only [Pi.sub_apply,integral_sub (integrable_const _) (hZ.const_mul _),
    integral_const_mul,integral_const] at ha
  simp at ha
  linarith only [ha,hb]

theorem small_log_sq (hX : Measurable X) (hi : Integrable (fun x => (X x)^2) P)
    (hs : 0 < s) (hC : 0 ≤ C)
    (h : ∀ u : ℝ, 0 < u → P.real {x | |X x| ≤ u*Real.sqrt s} ≤ C*u) :
    Integrable (fun x => Real.log ((X x)^2)) P ∧
      Real.log s - 2*C ≤ ∫ x, Real.log ((X x)^2) ∂P := by
  refine small_log_of_tail (hX.pow_const 2) hi (fun x => sq_nonneg _) hs hC ?_
  intro u hu
  refine le_trans (measureReal_mono ?_) (h u hu)
  intro x hx
  change |X x| ≤ u * Real.sqrt s
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ u*Real.sqrt s)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt hs.le]
  exact hx

/-- The asserted implication of Lemma 2 with small-ball constant 32. -/
theorem small_log (hX : Measurable X) (hm : ∀ x, |X x| ≤ M)
    (hs : 0 < s) (h : ∀ u : ℝ, 0 < u → P.real {x | |X x| ≤ u*Real.sqrt s} ≤ 32*u) :
    Integrable (fun x => Real.log ((X x)^2)) P ∧
      Real.log s - 64 ≤ ∫ x, Real.log ((X x)^2) ∂P := by
  have hi : Integrable (fun x => (X x)^2) P := by
    refine Integrable.of_bound (hX.pow_const 2).aestronglyMeasurable (M^2)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((hm x).trans (le_abs_self M))
  simpa only [show (2:ℝ)*32 = 64 by norm_num] using small_log_sq hX hi hs (by norm_num : (0:ℝ) ≤ 32) h

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # Section 5, page 9. The clipped Gaussian in Lemma 2

At the fixed covariance the variance of a linear form in the unclipped
Gaussian controls its clipping error. A density bound and Markov's
inequality give a uniform small-ball estimate. -/
noncomputable section
namespace Slicing.Paper.Clip
open Finset Matrix MeasureTheory ProbabilityTheory Slicing.Frame
open Slicing.Body (law)
variable {n m : ℕ}

def Y (S : Cov n) (V : Rows n m) (g : Fin m → ℝ) (i : Fin n) :=
  clip (S i i) (gaussian (V i) g)

private theorem gaussian_interval {q : ℝ} (hq : 0 < q) :
    (gaussianReal 0 q.toNNReal).real
      (Set.Ioo (-(Real.sqrt q/4)) (Real.sqrt q/4)) ≤ 2/9 := by
  have hp : (9:ℝ)/4 ≤ Real.sqrt (2*Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith only [Real.pi_gt_three])
  have hd (x : ℝ) : ‖gaussianPDFReal 0 q.toNNReal x‖ ≤ (Real.sqrt (2*Real.pi*q))⁻¹ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),gaussianPDFReal_def,
      Real.coe_toNNReal _ hq.le]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  rw [measureReal_def,gaussianReal_apply_eq_integral _ (Real.toNNReal_pos.mpr hq).ne',
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
  refine le_trans (Real.le_norm_self _) ?_
  refine (norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) (fun x _ => hd x)).trans ?_
  rw [Real.volume_real_Ioo,sub_neg_eq_add,max_eq_left (by positivity),
    Real.sqrt_mul (show 0 ≤ 2*Real.pi by positivity),inv_mul_eq_div,
    div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg q)]

theorem gaussian_small (a : Fin m → ℝ) {q : ℝ} (hq : 0 < q) (he : ∑ i, a i ^ 2 = q) :
    (law m).real {g | |gaussian a g| < Real.sqrt q/4} ≤ 2/9 := by
  have hm : MeasurePreserving (gaussian a) (law m) (gaussianReal 0 q.toNNReal) := by
    refine ⟨(show Continuous (gaussian a) by unfold gaussian; fun_prop).measurable,?_⟩
    rw [gaussian_law,he]
  refine le_trans (le_of_eq ?_) (gaussian_interval hq)
  rw [← hm.measureReal_preimage measurableSet_Ioo.nullMeasurableSet]
  apply congrArg (law m).real
  ext g
  change |gaussian a g| < Real.sqrt q/4 ↔ -(Real.sqrt q/4) < gaussian a g ∧ gaussian a g < Real.sqrt q/4
  exact abs_lt

theorem Y_decomp (S : Cov n) (V : Rows n m) (v : Fin n → ℝ) (g : Fin m → ℝ) :
    gaussian (fun j => ∑ i, v i * V i j) g =
      (∑ i, v i * Y S V g i) + ∑ i, v i * noise S V i g := by
  rw [← sum_add_distrib]
  simp only [Y,noise,err,excess,← mul_add,add_sub_cancel,gaussian,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

variable {S : Cov n} {V : Rows n m}

theorem fixed_noise_tail (hs : S.PosSemidef) (hf : cov V = mapCov S V)
    (v : Fin n → ℝ) (hv : 0 < quad S v) :
    (law m).real {g | quad (cov V) v / 64 ≤ (∑ i, v i * noise S V i g)^2} ≤ 64/10^4 := by
  have hq := hv.trans_le (fixed_quad_le hf v)
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => sq_nonneg _) (noise_quad_integrable S V v) (quad (cov V) v / 64)
  apply le_of_mul_le_mul_left _ (show 0 < quad (cov V) v / 64 by positivity)
  exact (h.trans (fixed_noise_bound hs hf v)).trans_eq (by ring)

theorem Y_small (hs : S.PosSemidef) (hf : cov V = mapCov S V) (v : Fin n → ℝ)
    (hv : 0 < quad S v) :
    (law m).real {g | |∑ i, v i * Y S V g i| < Real.sqrt (quad S v)/8} ≤ 1/4 := by
  let q := quad (cov V) v
  have hq : 0 < q := hv.trans_le (fixed_quad_le hf v)
  let a (j : Fin m) := ∑ i, v i * V i j
  have hx := gaussian_small a hq (vector_variance V v)
  have he := fixed_noise_tail hs hf v hv
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hx he).trans (by norm_num)))
  intro g hg
  apply or_iff_not_imp_right.mpr
  intro hn
  change |∑ i, v i * Y S V g i| < Real.sqrt (quad S v)/8 at hg
  change ¬ q / 64 ≤ (∑ i, v i * noise S V i g)^2 at hn
  have hm : |∑ i, v i * noise S V i g| < Real.sqrt q/8 := by
    have ht : (∑ i, v i * noise S V i g)^2 < (Real.sqrt q/8)^2 := by
      rw [div_pow,Real.sq_sqrt hq.le,show (8:ℝ)^2 = 64 by norm_num]
      exact lt_of_not_ge hn
    simpa only [abs_of_nonneg (show 0 ≤ Real.sqrt q/8 by positivity)] using sq_lt_sq.mp ht
  change |gaussian a g| < Real.sqrt q/4
  rw [Y_decomp S V v g]
  refine (abs_add_le _ _).trans_lt ?_
  have hh : Real.sqrt (quad S v) ≤ Real.sqrt q := Real.sqrt_le_sqrt (fixed_quad_le hf v)
  linarith only [hg,hm,hh]

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, Lemma 2. The first successful coefficient

At a successful index fix the tail and integrate the uniform coefficient.
At a failure fix the coefficient, double the radius and use the tail law.
After N indices the probability of no success is at most (1/4)^N.
-/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory Set Filter
open scoped ENNReal Topology

section Product
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set (X × Y)} {c : ℝ}

private theorem section_weight (hA : MeasurableSet A) (hc : 0 ≤ c) (S : Set X)
    (h : ∀ x ∈ S, ν.real (Prod.mk x ⁻¹' A) ≤ c) (hs : ∀ x ∉ S, Prod.mk x ⁻¹' A = ∅) :
    (μ.prod ν).real A ≤ c * μ.real S := by
  rw [Measure.real,Measure.prod_apply hA]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc measureReal_nonneg)
  rw [ENNReal.ofReal_mul hc,Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ S)]
  refine le_trans ?_ (lintegral_indicator_const_le S (ENNReal.ofReal c))
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top ν _) hc).mpr (h x hx)
  · simp [hx,hs x hx]

private theorem section_le (hA : MeasurableSet A) (hc : 0 ≤ c)
    (h : ∀ x, ν.real (Prod.mk x ⁻¹' A) ≤ c) : (μ.prod ν).real A ≤ c := by
  simpa using section_weight (μ := μ) hA hc Set.univ (fun x _ => h x)
    (fun x hx => False.elim (hx (Set.mem_univ x)))
end Product

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (P : Measure Ω) (Q : Measure Θ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private theorem split_bound {G : Set ((Ω × ℝ) × Θ)} {D : Set Ω} {a b : ℝ}
    (hg : MeasurableSet G) (hd : MeasurableSet D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (good : ∀ z y, y ∉ D → unif.real {x | ((y,x),z) ∈ G} ≤ a)
    (bad : ∀ y, y ∈ D → ∀ x, Q.real {z | ((y,x),z) ∈ G} ≤ b) :
    ((P.prod unif).prod Q).real G ≤ a + b*P.real D := by
  let U : Set (Ω × ℝ) := D ×ˢ Set.univ
  let E : Set ((Ω × ℝ) × Θ) := Prod.fst ⁻¹' U
  have he : MeasurableSet E := measurable_fst (hd.prod MeasurableSet.univ)
  have hs : G ⊆ (G \ E) ∪ (G ∩ E) := by
    intro t ht
    exact (em (t ∈ E)).elim (fun h => Or.inr ⟨ht,h⟩) (fun h => Or.inl ⟨ht,h⟩)
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [← Measure.prod_swap, map_measureReal_apply measurable_swap (hg.diff he)]
    have hm := measurable_swap (hg.diff he)
    refine section_le hm ha fun z => section_le
      ((measurable_const.prodMk measurable_id) hm) ha fun y => ?_
    by_cases hy : y ∈ D
    · have h0 : {x | ((y,x),z) ∈ G \ E} = ∅ := by
        exact Set.eq_empty_of_forall_notMem fun _ hx => hx.2 ⟨hy,Set.mem_univ _⟩
      change unif.real {x | ((y,x),z) ∈ G \ E} ≤ a
      rw [h0,measureReal_empty]
      exact ha
    · exact (measureReal_mono (fun _ hx => hx.1)).trans (good z y hy)
  · have hu : (P.prod unif).real U = P.real D := by simp [U]
    rw [← hu]
    refine section_weight (hg.inter he) hb U ?_ ?_
    · intro t ht
      exact (measureReal_mono (fun _ hx => hx.1)).trans (bad t.1 ht.1 t.2)
    · intro t ht
      exact Set.eq_empty_of_forall_notMem fun _ hx => ht hx.2


variable (Y : Ω → ℝ) (Z : Θ → ℝ)
    (hY : Measurable Y) (hZ : Measurable Z) (s : ℝ) (hs : 0 < s)
    (h : P.real {g | |Y g| < s/8} ≤ 1/4)
    (hlaw : Q.map Z = ((P.prod unif).prod Q).map
      (fun t => (xi t.1.2 * Y t.1.1 + Z t.2)/2))

include hY hZ hs h hlaw in
private theorem interval_step (b u C : ℝ) (hu : 0 < u) (hc : 0 ≤ C)
    (tail : ∀ c, Q.real {z | |Z z - c| ≤ (2*u)*s} ≤ C) :
    Q.real {z | |Z z - b| ≤ u*s} ≤ 16*u + C*(1/4) := by
  let f (t : (Ω × ℝ) × Θ) := (xi t.1.2 * Y t.1.1 + Z t.2)/2
  let I := {z : ℝ | |z - b| ≤ u*s}
  let D := {y | |Y y| < s/8}
  have hf : Measurable f := by
    have hm := xi_continuous.measurable
    unfold f
    fun_prop
  have hi : MeasurableSet I := measurableSet_le (by fun_prop) measurable_const
  have hd : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  change Q.real (Z ⁻¹' I) ≤ _
  rw [← map_measureReal_apply hZ hi,hlaw,map_measureReal_apply hf hi]
  refine (split_bound P Q (hf hi) hd (by positivity : 0 ≤ 16*u) hc ?_ ?_).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left h hc) _)
  · intro z y hy
    have hy' : s/8 ≤ |Y y| := le_of_not_gt hy
    have hp : 0 < |Y y| := (by positivity : 0 < s/8).trans_le hy'
    refine (measureReal_mono ?_).trans ((unif_interval (Y y) (2*b - Z z) (2*u*s) hp
      (by positivity)).trans ?_)
    · intro x hx
      change |(xi x * Y y + Z z)/2 - b| ≤ u*s at hx
      change |Y y * xi x - (2*b - Z z)| ≤ 2*u*s
      rw [show Y y * xi x - (2*b - Z z) = 2*((xi x*Y y+Z z)/2-b) by ring,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc 2 u s]
      exact mul_le_mul_of_nonneg_left hx (by norm_num)
    · apply (div_le_iff₀ hp).mpr
      linarith only [mul_le_mul_of_nonneg_left hy' hu.le]
  · intro y _ x
    refine (measureReal_mono ?_).trans (tail (2*b-xi x*Y y))
    intro z hz
    change |(xi x * Y y + Z z)/2 - b| ≤ u*s at hz
    change |Z z - (2*b - xi x*Y y)| ≤ 2*u*s
    rw [show Z z - (2*b - xi x*Y y) = 2*((xi x*Y y+Z z)/2-b) by ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc 2 u s]
    exact mul_le_mul_of_nonneg_left hz (by norm_num)

include hY hZ hs h hlaw in
theorem interval_partial (N : ℕ) (b u : ℝ) (hu : 0 < u) :
    Q.real {z | |Z z - b| ≤ u*s} ≤ 32*u + (1/4)^N := by
  induction N generalizing b u with
  | zero =>
    rw [pow_zero]
    exact measureReal_le_one.trans (le_add_of_nonneg_left (by positivity))
  | succ N ih =>
    refine (interval_step P Q Y Z hY hZ s hs h hlaw b u (32*(2*u)+(1/4)^N)
      hu (by positivity) (fun c => ih c (2*u) (by positivity))).trans_eq ?_
    rw [pow_succ]
    ring

include hY hZ hs h hlaw in
theorem interval_bound (b u : ℝ) (hu : 0 < u) :
    Q.real {z | |Z z - b| ≤ u*s} ≤ 32*u := by
  have hlim : Tendsto (fun N : ℕ => 32*u + (1/4:ℝ)^N) atTop (𝓝 (32*u)) := by
    simpa using (tendsto_const_nhds (x := 32*u)).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))
  exact ge_of_tendsto hlim (Eventually.of_forall fun N =>
    interval_partial P Q Y Z hY hZ s hs h hlaw N b u hu)

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # Section 5, Lemma 2. The geometric series of independent copies

The coordinate bounds imply absolute convergence for every sequence.
For the second moment, splitting off the first term and applying midpoint
convexity suffices, since the shifted sequence has the original law. -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory
variable {Ω : Type*} {n : ℕ}

def series (Y : Ω → Fin n → ℝ) (z : ℕ → Ω) (i : Fin n) :=
  ∑' l : ℕ, (1/2 : ℝ)^(l+1) * Y (z l) i

private theorem weights_sum : HasSum (fun l : ℕ => (1/2 : ℝ)^(l+1)) 1 := by
  have h := hasSum_geometric_two.mul_right (1/2 : ℝ)
  rw [show (2:ℝ)*(1/2) = 1 by norm_num] at h
  exact h.congr_fun fun l => pow_succ _ _

variable (Y : Ω → Fin n → ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (h : ∀ x i, |Y x i| ≤ c i)

include h in
private theorem term_norm_le (z : ℕ → Ω) (i : Fin n) (l : ℕ) :
    ‖(1/2 : ℝ)^(l+1) * Y (z l) i‖ ≤ (1/2 : ℝ)^(l+1) * c i := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^(l+1))]
  exact mul_le_mul_of_nonneg_left (h _ _) (by positivity)

include h in
theorem series_summable (z : ℕ → Ω) (i : Fin n) :
    Summable (fun l : ℕ => (1/2:ℝ)^(l+1) * Y (z l) i) :=
  Summable.of_norm_bounded (weights_sum.mul_right (c i)).summable
    (term_norm_le Y c h z i)

theorem series_bound (_hc : ∀ i, 0 ≤ c i) (h : ∀ x i, |Y x i| ≤ c i)
    (z : ℕ → Ω) (i : Fin n) : |series Y z i| ≤ c i := by
  have hs := (series_summable Y c h z i).norm
  have hw := weights_sum.mul_right (c i)
  rw [series,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (term_norm_le Y c h z i) hw.summable).trans_eq
      (hw.tsum_eq.trans (one_mul _)))

theorem series_step (_hc : ∀ i, 0 ≤ c i) (h : ∀ x i, |Y x i| ≤ c i)
    (z : ℕ → Ω) (i : Fin n) :
    series Y z i = (Y (z 0) i + series Y (fun l => z (l+1)) i)/2 := by
  rw [series,(series_summable Y c h z i).tsum_eq_zero_add]
  have ht : (∑' l : ℕ, (1/2:ℝ)^(l+1+1) * Y (z (l+1)) i) =
      1/2 * series Y (fun l => z (l+1)) i := by
    rw [series,← tsum_mul_left]
    exact tsum_congr fun l => by rw [pow_succ' _ (l+1), mul_assoc]
  rw [ht]
  ring

variable [MeasurableSpace Ω]

theorem series_measurable (_hc : ∀ i, 0 ≤ c i) (_h : ∀ x i, |Y x i| ≤ c i)
    (hm : Measurable Y) : Measurable (series Y) := by
  apply Measurable.of_eval
  intro i
  unfold series
  apply Measurable.tsum
  intro l
  exact measurable_const.mul
    ((measurable_pi_apply i).comp (hm.comp (measurable_pi_apply l)))

private theorem iid_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {g : α → β} (hg : MeasurePreserving g μ ν)
    {f : β → ℝ} (hf : Integrable f ν) :
    (∫ z, f (g z) ∂μ) = ∫ x, f x ∂ν := by
  have hm := hf.aestronglyMeasurable
  rw [← hg.map_eq] at hm ⊢
  exact (integral_map hg.measurable.aemeasurable hm).symm

private theorem bounded_square {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {a : ℝ} (ha : ∀ x, |f x| ≤ a) :
    Integrable (fun x => f x ^ 2) μ := by
  refine Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable
    (a^2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha x) _

include hc h in
theorem series_sq_integrable (hm : Measurable Y)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (i : Fin n) :
    Integrable (fun z => series Y z i ^ 2) (iid μ) :=
  bounded_square (iid μ) ((measurable_pi_apply i).comp (series_measurable Y c hc h hm))
    (fun z => series_bound Y c hc h z i)

include hc h in
/-- The head contributes half of the single-copy moment, and the tail
contributes half of the series moment. -/
theorem series_moment (hm : Measurable Y) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (i : Fin n) :
    (∫ z, (series Y z i)^2 ∂iid μ) ≤ ∫ x, (Y x i)^2 ∂μ := by
  have hy : Integrable (fun x => Y x i ^ 2) μ :=
    bounded_square μ ((measurable_pi_apply i).comp hm) (fun x => h x i)
  have hs := series_sq_integrable Y c hc h hm μ i
  have hh : Integrable (fun z => Y (z 0) i ^ 2) (iid μ) :=
    ((iid_eval μ 0).integrable_comp hy.aestronglyMeasurable).mpr hy
  have ht : Integrable (fun z => series Y (fun l => z (l+1)) i ^ 2) (iid μ) :=
    ((iid_tail μ).integrable_comp hs.aestronglyMeasurable).mpr hs
  have hj : (∫ z, (series Y z i)^2 ∂iid μ) ≤
      ∫ z, (Y (z 0) i ^ 2 + series Y (fun l => z (l+1)) i ^ 2)/2 ∂iid μ := by
    refine integral_mono hs ((hh.add ht).div_const 2) ?_
    intro z
    change (series Y z i)^2 ≤ (Y (z 0) i ^ 2 + series Y (fun l => z (l+1)) i ^ 2)/2
    rw [series_step Y c hc h z i]
    linarith only [sq_nonneg (Y (z 0) i - series Y (fun l => z (l+1)) i)]
  rw [integral_div,integral_add hh ht,iid_integral (iid_eval μ 0) hy,
    iid_integral (iid_tail μ) hs] at hj
  linarith only [hj]

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, Lemma 2. The law of the geometric series -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory Finset
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (y : Ω → Fin n → ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (h : ∀ x i, |y x i| ≤ c i) (hm : Measurable y)

def dyadic (y : Ω → Fin n → ℝ) := series (coef y)

include hc h hm

theorem dyadic_measurable : Measurable (dyadic y) :=
  series_measurable _ c hc (coef_bound h) (coef_measurable hm)

theorem dyadic_neg :
    (iid (P.prod unif)).map (fun z => -dyadic y z) =
      (iid (P.prod unif)).map (dyadic y) := by
  have he : (fun z => -dyadic y z) = dyadic y ∘
      (fun z : ℕ → Ω × ℝ => fun l => ((z l).1,-(z l).2)) := by
    funext z i
    simp only [dyadic,series,Pi.neg_apply,Function.comp_apply,coef,xi_neg,neg_mul,mul_neg,
      tsum_neg]
  rw [he,← Measure.map_map (dyadic_measurable y c hc h hm) (iid_neg P).measurable,
    (iid_neg P).map_eq]

theorem dyadic_moment (i : Fin n) :
    (∫ t, (dyadic y t i)^2 ∂iid (P.prod unif)) ≤ ∫ g, (y g i)^2 ∂P :=
  (series_moment _ c hc (coef_bound h) (coef_measurable hm) _ i).trans
    (coef_moment hm h P i)

theorem dyadic_interval (v : Fin n → ℝ) (s : ℝ) (hs : 0 < s)
    (hy : P.real {g | |∑ i, v i * y g i| < s/8} ≤ 1/4) (b u : ℝ) (hu : 0 < u) :
    (iid (P.prod unif)).real {z | |(∑ i, v i * dyadic y z i) - b| ≤ u*s} ≤ 32*u := by
  let Y (g : Ω) := ∑ i, v i * y g i
  let Z (z : ℕ → Ω × ℝ) := ∑ i, v i * dyadic y z i
  have hd := dyadic_measurable y c hc h hm
  have hY : Measurable Y := by unfold Y; fun_prop
  have hZ : Measurable Z := by unfold Z; fun_prop
  refine interval_bound P _ Y Z hY hZ s hs hy ?_ b u hu
  let f (t : (Ω × ℝ) × (ℕ → Ω × ℝ)) := (xi t.1.2 * Y t.1.1 + Z t.2)/2
  have hx := xi_continuous.measurable
  have hf : Measurable f := by unfold f; fun_prop
  have he : Z = f ∘ (fun z : ℕ → Ω × ℝ => (z 0, fun i => z (i+1))) := by
    funext z
    simp only [Z,Function.comp_apply,f,Y,mul_sum,← sum_add_distrib,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun i _ => by
      unfold dyadic
      rw [series_step (coef y) c hc (coef_bound h) z i,coef]
      ring
  exact (congrArg (fun q => (iid (P.prod unif)).map q) he).trans ((Measure.map_map hf (head_tail (P.prod unif)).measurable).symm.trans
    (congrArg (Measure.map f) (head_tail (P.prod unif)).map_eq))

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, page 9. Lemma 2 and its logarithmic consequence -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory Finset Matrix Slicing.Frame
open Slicing.Body (law)
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Fin n → ℝ} {S : Cov n}

structure Good (S : Cov n) (P : Measure Ω) (Z : Ω → Fin n → ℝ) : Prop where
  meas : Measurable Z
  symm : P.map (fun g => -Z g) = P.map Z
  bound : ∀ g i, |Z g i| ≤ 8 * Real.sqrt (S i i)
  moment : ∀ i, (∫ g, (Z g i)^2 ∂P) ≤ 2*S i i
  interval : ∀ v : Fin n → ℝ, 0 < quad S v → ∀ b u : ℝ, 0 < u →
    P.real {g | |(∑ i, v i * Z g i) - b| ≤ u * Real.sqrt (quad S v)} ≤ 32*u

theorem Good.log_lower (h : Good S P Z) (v : Fin n → ℝ) (hv : 0 < quad S v) :
    Integrable (fun g => Real.log ((v ⬝ᵥ Z g)^2)) P ∧
      Real.log (quad S v) - 64 ≤ ∫ g, Real.log ((v ⬝ᵥ Z g)^2) ∂P := by
  have hm := h.meas
  refine small_log (M := ∑ i, |v i| * (8 * Real.sqrt (S i i)))
    (by unfold dotProduct; fun_prop) ?_ hv ?_
  · intro g
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.bound g i) (abs_nonneg _)
  · intro u hu
    simpa only [dotProduct,sub_zero] using h.interval v hv 0 u hu

abbrev Samples (n : ℕ) := ℕ → (Fin (n+n) → ℝ) × ℝ

def samples (n : ℕ) : Measure (Samples n) := iid ((law (n+n)).prod unif)

instance (n : ℕ) : IsProbabilityMeasure (samples n) := by unfold samples; infer_instance

theorem lemma_two (hs : S.PosSemidef) :
    ∃ Z : Samples n → Fin n → ℝ, Good S (samples n) Z := by
  obtain ⟨V,hv,hf⟩ := fixed hs
  let c (i : Fin n) := cap (S i i)
  have hc (i : Fin n) : 0 ≤ c i := by unfold c cap; positivity
  have hb (g) (i) : |Y S V g i| ≤ c i := abs_clip_le _ _
  have hm : Measurable (Y S V) := by unfold Y clip gaussian; fun_prop
  refine ⟨dyadic (Y S V),dyadic_measurable _ c hc hb hm,
    dyadic_neg _ _ c hc hb hm,series_bound _ c hc (coef_bound hb),?_,?_⟩
  · intro i
    exact (dyadic_moment _ _ c hc hb hm i).trans (clip_moment hv i)
  · intro v hq b u hu
    exact dyadic_interval _ _ c hc hb hm v _ (Real.sqrt_pos.mpr hq) (Y_small hs hf v hq) b u hu

end Slicing.Paper.Clip
end
end

@[expose] public section

/-! # §5, page 10. The logarithmic comparison at initialization -/
noncomputable section
namespace Slicing.Paper.Clip
open MeasureTheory Finset Matrix Slicing.Frame

private theorem uniform_small (s z : ℝ) {ε : ℝ} (he : 0 < ε) (u : ℝ) (hu : 0 < u) :
    unif.real {t | (s + xi t*z)^2 + ε^2 ≤ u^2*(s^2+z^2+ε^2)} ≤ 4*u := by
  let B := s^2+z^2+ε^2
  have hB : 0 < B := by unfold B; positivity
  by_cases hul : 1/4 ≤ u
  · exact measureReal_le_one.trans (by linarith only [hul])
  by_cases hz : B ≤ 4*z^2
  · have hz' : 0 < |z| := abs_pos.mpr (by
      intro heq
      rw [heq] at hz
      linarith only [hz,hB])
    refine (measureReal_mono ?_).trans ((unif_interval z (-s) (2*u*|z|) hz'
      (by positivity)).trans ?_)
    · intro t ht
      change (s + xi t*z)^2 + ε^2 ≤ u^2*B at ht
      change |z*xi t - -s| ≤ 2*u*|z|
      rw [sub_neg_eq_add,mul_comm z,add_comm _ s]
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs,mul_pow,sq_abs]
      linarith only [ht,sq_nonneg ε,mul_le_mul_of_nonneg_left hz (sq_nonneg u)]
    · rw [mul_div_cancel_right₀ _ hz'.ne']
      linarith only [hu]
  have hempty : {t | (s + xi t*z)^2 + ε^2 ≤ u^2*B} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun t ht => hz ?_
    change (s + xi t*z)^2 + ε^2 ≤ u^2*B at ht
    have ht' := ht.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hu.le (le_of_not_ge hul) 2) hB.le)
    have hx : (xi t*z)^2 ≤ z^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (xi_bound t))
    unfold B at ht' ⊢
    linarith only [sq_nonneg (s+2*(xi t*z)),hx,ht',sq_nonneg ε,sq_nonneg z]
  change unif.real {t | (s + xi t*z)^2 + ε^2 ≤ u^2*B} ≤ 4*u
  rw [hempty,measureReal_empty]
  positivity

theorem uniform_initial_log (s z : ℝ) {ε : ℝ} (he : 0 < ε) :
    Real.log (s^2+z^2+ε^2) - 8 ≤
      ∫ t, Real.log ((s+xi t*z)^2+ε^2) ∂unif := by
  have hm := xi_continuous.measurable
  have hi : Integrable (fun t => (s+xi t*z)^2+ε^2) unif := by
    refine (bounded_sq_integrable (x := fun t => s+xi t*z)
      (b := |s|+|z|) (by fun_prop) ?_ unif).add (integrable_const _)
    intro t
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg z) (xi_bound t)
  simpa only [show (2:ℝ)*4 = 8 by norm_num] using
    (small_log_of_tail (by fun_prop) hi (fun _ => by positivity)
      (by positivity : 0 < s^2+z^2+ε^2) (by norm_num : (0:ℝ) ≤ 4)
      (uniform_small s z he)).2

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → Fin n → ℝ} {S : Cov n}

private theorem dot_sq_integrable {M : Fin n → ℝ} (hm : Measurable Z)
    (hb : ∀ x i, |Z x i| ≤ M i) (v : Fin n → ℝ) (s : ℝ) :
    Integrable (fun x => (s+v ⬝ᵥ Z x)^2) P := by
  refine bounded_sq_integrable (b := |s|+∑ i, |v i| * M i)
    (by unfold dotProduct; fun_prop) (fun x => ?_) _
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x i) (abs_nonneg _)

theorem Good.initial_log_integrable (h : Good S P Z) (v : Fin n → ℝ) (s : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    Integrable (fun t => Real.log ((s+v ⬝ᵥ coef Z t)^2+ε^2)) (P.prod unif) := by
  have hm := coef_measurable h.meas
  have hi : Integrable (fun t => (s+v ⬝ᵥ coef Z t)^2+ε^2) (P.prod unif) :=
    (dot_sq_integrable hm (coef_bound h.bound) v s).add (integrable_const _)
  refine (hi.add (integrable_const |Real.log (ε^2)|)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold dotProduct; fun_prop) (ae_of_all _ fun t => ?_)
  let Y := (s + v ⬝ᵥ coef Z t)^2+ε^2
  have hY : ε^2 ≤ Y := le_add_of_nonneg_left (sq_nonneg _)
  have hy := (sq_nonneg ε).trans hY
  change ‖Real.log Y‖ ≤ Y + |Real.log (ε^2)|
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨?_,(Real.log_le_self hy).trans (le_add_of_nonneg_right (abs_nonneg _))⟩
  linarith only [Real.log_le_log (sq_pos_of_pos he) hY,hy,neg_abs_le (Real.log (ε^2))]

private theorem Good.base_log (h : Good S P Z) (v : Fin n → ℝ) (s : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    Integrable (fun g => Real.log (s^2+(v ⬝ᵥ Z g)^2+ε^2)) P ∧
      Real.log (max (s^2+ε^2) (quad S v)) - 64 ≤
        ∫ g, Real.log (s^2+(v ⬝ᵥ Z g)^2+ε^2) ∂P := by
  have hm := h.meas
  have hi : Integrable (fun g => (v ⬝ᵥ Z g)^2) P := by
    simpa only [zero_add] using (dot_sq_integrable (P:=P) hm h.bound v 0)
  have hj : Integrable (fun g => s^2+(v ⬝ᵥ Z g)^2+ε^2) P :=
    ((integrable_const _).add hi).add (integrable_const _)
  have hp : 0 < s^2+ε^2 := by positivity
  rw [show (64:ℝ)=2*32 by norm_num]
  refine small_log_of_tail (by unfold dotProduct; fun_prop) hj
    (fun _ => by positivity) (hp.trans_le (le_max_left _ _)) (by norm_num) ?_
  intro u hu
  by_cases hu' : 1 ≤ u
  · exact measureReal_le_one.trans (by linarith only [hu'])
  rcases le_total (quad S v) (s^2+ε^2) with hq|hq
  · rw [max_eq_left hq]
    have hb := mul_lt_of_lt_one_left hp (pow_lt_one₀ hu.le (lt_of_not_ge hu')
      (by decide : 2 ≠ 0))
    have hempty : {g | s^2+(v ⬝ᵥ Z g)^2+ε^2 ≤ u^2*(s^2+ε^2)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun g hg => ?_
      change s^2+(v ⬝ᵥ Z g)^2+ε^2 ≤ _ at hg
      linarith only [hb,hg,sq_nonneg (v ⬝ᵥ Z g)]
    rw [hempty,measureReal_empty]
    positivity
  rw [max_eq_right hq]
  have hq' := hp.trans_le hq
  refine (measureReal_mono ?_).trans (h.interval v hq' 0 u hu)
  intro g hg
  change s^2+(v ⬝ᵥ Z g)^2+ε^2 ≤ u^2*quad S v at hg
  change |v ⬝ᵥ Z g - 0| ≤ u * Real.sqrt (quad S v)
  rw [sub_zero]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt hq'.le]
  linarith only [hg,sq_nonneg s,sq_nonneg ε]

theorem Good.initial_log_clamped (h : Good S P Z) (v : Fin n → ℝ) (s : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    Real.log (s^2+max (quad S v) 0+ε^2) - 73 ≤
      ∫ t, Real.log ((s+v ⬝ᵥ coef Z t)^2+ε^2) ∂P.prod unif := by
  obtain ⟨hi,hl⟩ := h.base_log v s he
  have hp := h.initial_log_integrable v s he
  have hed (g : Ω) (t : ℝ) : v ⬝ᵥ coef Z (g,t) = xi t * (v ⬝ᵥ Z g) := by
    simp only [dotProduct,coef,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [integral_prod _ hp]
  refine le_trans ?_ (integral_mono (hi.sub (integrable_const 8))
    hp.integral_prod_left (fun g => ?_))
  · simp only [Pi.sub_apply]
    rw [integral_sub hi (integrable_const 8),integral_const,probReal_univ,one_smul]
    let M := max (s^2+ε^2) (quad S v)
    have ha : s^2+ε^2 ≤ M := le_max_left _ _
    have hM : 0 < M := lt_of_lt_of_le (by positivity) ha
    have hb : max (quad S v) 0 ≤ M := max_le (le_max_right _ _) hM.le
    have hlog := Real.log_le_log (by positivity : 0 < s^2+max (quad S v) 0+ε^2)
      (by linarith only [ha,hb] : s^2+max (quad S v) 0+ε^2 ≤ 2*M)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hM.ne'] at hlog
    unfold M at hlog
    linarith only [hlog,hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · simp only [Pi.sub_apply,hed]
    exact uniform_initial_log s (v ⬝ᵥ Z g) he

theorem Good.initial_log (h : Good S P Z) (v : Fin n → ℝ) (s : ℝ)
    {ε : ℝ} (he : 0 < ε) (hv : 0 ≤ quad S v) :
    Real.log (s^2+quad S v+ε^2) - 73 ≤
      ∫ t, Real.log ((s+v ⬝ᵥ coef Z t)^2+ε^2) ∂P.prod unif := by
  simpa only [max_eq_left hv] using h.initial_log_clamped v s he

end Slicing.Paper.Clip
end
end
