module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Sion
public import Slicing.PaperEarlyColumnCharge

@[expose] public section

/-! # Independent signs with prescribed means
The product probabilities are explicit. A short exponential estimate suffices
for the correction along rows with small diagonal projector entries. -/

noncomputable section
namespace Slicing.Joint.Independent
open Finset
variable {n : ℕ}

def bit (b : Bool) : ℝ := if b then 1 else -1
def prob (x : ℝ) (b : Bool) := (1 + bit b * x) / 2
def mass (x : Fin n → ℝ) (v : Vertex n) := ∏ i, prob (x i) (v i)

theorem prob_nn {x : ℝ} (hx : |x| ≤ 1) (b : Bool) : 0 ≤ prob x b := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  cases b <;> simp only [prob, bit, Bool.false_eq_true, ↓reduceIte] <;> linarith

theorem nonneg {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) (v : Vertex n) : 0 ≤ mass x v :=
  prod_nonneg fun i _ => prob_nn (hx i) _

theorem total (x : Fin n → ℝ) : ∑ v, mass x v = 1 := by
  have hn (i) : ∑ b, prob (x i) b = 1 := by simp [prob, bit]; ring
  unfold mass
  rw [← Fintype.prod_sum (fun i b => prob (x i) b)]
  simp only [hn,prod_const_one]

theorem factor (x : Fin n → ℝ) (f : Fin n → Bool → ℝ) :
    ∑ v, mass x v * ∏ i, f i (v i) = ∏ i, ∑ b, prob (x i) b * f i b := by
  rw [Fintype.prod_sum]
  simp only [mass, prod_mul_distrib]

theorem coord (x : Fin n → ℝ) (i : Fin n) (f : Bool → ℝ) :
    ∑ v, mass x v * f (v i) = ∑ b, prob (x i) b * f b := by
  let g (j : Fin n) (b : Bool) := if j = i then f b else 1
  have h (v : Vertex n) : ∏ j, g j (v j) = f (v i) := by
    rw [prod_eq_single i] <;> simp +contextual [g]
  simp_rw [← h]
  rw [factor, prod_eq_single i]
  · simp [g]
  · intro j _ hj
    simp [g,hj,prob,bit]
    ring
  · simp

theorem mean (x : Fin n → ℝ) (i) :
    ∑ v, mass x v * (point v i - x i) = 0 := by
  erw [coord x i (fun b => bit b - x i)]
  simp [prob, bit]
  ring

theorem cross (x : Fin n → ℝ) (i j : Fin n) :
    ∑ v, mass x v * ((point v i - x i) * (point v j - x j)) =
      if i = j then 1 - (x i)^2 else 0 := by
  by_cases h : i = j
  · subst j
    erw [coord x i (fun b => (bit b - x i) * (bit b - x i))]
    simp [prob,bit]
    ring
  let g (l : Fin n) (b : Bool) := if l = i then bit b - x i else if l = j then bit b - x j else 1
  have eq (v : Vertex n) : (point v i - x i) * (point v j - x j) = ∏ l, g l (v l) := by
    rw [← mul_prod_erase _ _ (mem_univ i), prod_eq_single j]
    · simp only [g, ite_true, ite_false, Ne.symm h, bit, point]
    · intro l hl hj
      simp [g,(mem_erase.mp hl).1,hj]
    · simp [Ne.symm h]
  simp_rw [eq]
  rw [factor, ite_eq_right h, prod_eq_zero (mem_univ i)]
  simp [g,prob,bit]
  ring

theorem mean_dot (x a : Fin n → ℝ) :
    ∑ v, mass x v * (a ⬝ᵥ (point v - x)) = 0 := by
  simp only [dotProduct, Pi.sub_apply, mul_sum, mul_left_comm (mass x _) (a _)]
  rw [sum_comm]
  simp only [← mul_sum, mean, mul_zero, sum_const_zero]

theorem variance_exact (x a : Fin n → ℝ) :
    ∑ v, mass x v * (a ⬝ᵥ (point v - x))^2 = ∑ i, (a i)^2 * (1-(x i)^2) := by
  simp only [dotProduct, Pi.sub_apply, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have term (j : Fin n) :
      ∑ v, mass x v * (a j * (point v j - x j) * (a i * (point v i - x i))) =
        (a j * a i) * (if j = i then 1 - (x j)^2 else 0) := by
    rw [← cross, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    ring
  simp_rw [term]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, sq]

theorem variance (x a : Fin n → ℝ) :
    ∑ v, mass x v * (a ⬝ᵥ (point v - x))^2 ≤ ∑ i, (a i)^2 := by
  rw [variance_exact]
  exact sum_le_sum fun i _ =>
    mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))

private theorem one_mgf {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| ≤ 1/2) :
    ∑ b, prob x b * Real.exp (t * (bit b - x)) ≤ Real.exp (t^2) := by
  calc
    _ ≤ ∑ b, prob x b * (1 + t * (bit b - x) + (t * (bit b - x))^2) := by
      refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (prob_nn hx b)
      have h : |t * (bit b - x)| ≤ 1 := by
        rw [abs_mul]
        have hb : |bit b| = 1 := by cases b <;> simp [bit]
        have hh := abs_sub (bit b) x
        nlinarith [abs_nonneg t]
      linarith only [(le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h)]
    _ ≤ t^2 + 1 := by
      simp [prob, bit]
      linarith only [sq_nonneg (t*x)]
    _ ≤ _ := Real.add_one_le_exp _

theorem mgf {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) (a : Fin n → ℝ)
    (ha : ∀ i, |a i| ≤ 1/2) :
    ∑ v, mass x v * Real.exp (a ⬝ᵥ (point v - x)) ≤ Real.exp (∑ i, (a i)^2) := by
  simp only [dotProduct, Pi.sub_apply, Real.exp_sum]
  erw [factor x (fun i b => Real.exp (a i * (bit b - x i)))]
  exact Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun b _ =>
    mul_nonneg (prob_nn (hx i) b) (Real.exp_pos _).le) (fun i _ => one_mgf (hx i) (ha i))

end Slicing.Joint.Independent
end
end

@[expose] public section

/-! # An elementary interval estimate by one flip

Test the score against its monotone truncation at twice the interval
radius. Pairing opposite endpoints under the product measure gives a
lower bound on its covariance with the sum of the truncated increments.
One use of Cauchy–Schwarz gives both independent small-ball estimates
of §9, without a Fourier integral or a chain decomposition. -/

noncomputable section
namespace Slicing.Joint.Independent
open Finset
variable {n : ℕ}

def cap (d z : ℝ) := max (-d) (min d z)

theorem cap_le {d : ℝ} (hd : 0 ≤ d) (z : ℝ) : |cap d z| ≤ d := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem cap_neg {d : ℝ} (hd : 0 < d) (z : ℝ) : cap d (-z) = -cap d z := by
  unfold cap
  repeat first | rw [max_def] | rw [min_def]
  split_ifs <;> linarith

private theorem edge_aux {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (z : ℝ) :
    (cap d a)^2 * (if |z| < d then (1:ℝ) else 0) ≤
      cap d a * (cap (2*d) z - cap (2*d) (z - 2*a)) := by
  have hb : 0 ≤ cap d a := le_max_of_le_right (le_min hd.le ha)
  split
  next h =>
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    have hz : cap (2*d) z = z := by
      unfold cap
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have ht : cap d a ≤ a := max_le (by linarith) (min_le_right _ _)
    have hu : cap d a ≤ d := max_le (by linarith) (min_le_left _ _)
    have hv : cap (2*d) (z - 2*a) ≤ z - cap d a :=
      max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    rw [mul_one,sq,hz]
    exact mul_le_mul_of_nonneg_left (by linarith) hb
  next =>
    rw [mul_zero]
    exact mul_nonneg hb (sub_nonneg.mpr
      (max_le_max le_rfl (min_le_min le_rfl (by linarith))))

private theorem edge {d : ℝ} (hd : 0 < d) (a z : ℝ) :
    (cap d a)^2 * (if |z| < d then (1:ℝ) else 0) ≤
      cap d a * (cap (2*d) z - cap (2*d) (z - 2*a)) := by
  rcases le_total 0 a with ha | ha
  · exact edge_aux hd ha z
  · have h := edge_aux hd (neg_nonneg.mpr ha) (-z)
    rw [show -z - 2 * -a = -(z - 2*a) by ring, cap_neg hd, neg_sq, abs_neg,
      cap_neg (by positivity), cap_neg (by positivity)] at h
    linarith only [h]

theorem pair_cov (x : Fin n → ℝ) (i : Fin n) (f : Vertex n → ℝ) :
    ∑ v, mass x v * (point v i * (f v - f (flipAt v i))) * (1 - (x i)^2) =
      2 * ∑ v, mass x v * ((point v i - x i) * f v) := by
  let g (v : Vertex n) := mass x v * (point v i * (f v - f (flipAt v i))) * (1 - (x i)^2)
    - 2 * (mass x v * ((point v i - x i) * f v))
  have h (v : Vertex n) : g v + g (flipAt v i) = 0 := by
    let a (b : Bool) := prob (x i) b * ∏ j ∈ univ.erase i, prob (x j) (v j)
    have h1 : mass x v = a (v i) := (mul_prod_erase _ _ (mem_univ _)).symm
    have h2 : mass x (flipAt v i) = a (!v i) := by
      unfold mass a
      rw [← mul_prod_erase _ _ (mem_univ i)]
      simp only [flipAt,Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    have h3 : point (flipAt v i) i = -point v i := by
      simp only [point,flipAt,Function.update_self]
      cases v i <;> simp
    unfold g
    rw [h1,h2,h3,show flipAt (flipAt v i) i = v by simp [flipAt]]
    cases hvi : v i <;> simp [point,hvi,a,prob,bit] <;> ring
  have hp : ∑ v : Vertex n, g (flipAt v i) = ∑ v, g v :=
    Equiv.sum_comp (Function.Involutive.toPerm (fun v : Vertex n => flipAt v i)
      (by intro v; simp [flipAt])) g
  have ht := sum_congr (s₁ := univ) rfl (fun v _ => h v)
  rw [sum_add_distrib,hp,sum_const_zero] at ht
  unfold g at ht
  rw [sum_sub_distrib,← mul_sum] at ht
  linarith only [ht]

private theorem row_cov {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1)
    (a : Fin n → ℝ) (b : ℝ) {d : ℝ} (hd : 0 < d) (i : Fin n) :
    let F := fun v => score a b (point v)
    let f := fun v => cap (2*d) (F v)
    let P := ∑ v, mass x v * (if |F v| < d then (1:ℝ) else 0)
    (cap d (a i))^2 * (1 - (x i)^2) * P ≤
      2 * cap d (a i) * ∑ v, mass x v * ((point v i - x i) * f v) := by
  intro F f P
  have he (v : Vertex n) :
      (cap d (a i))^2 * (if |F v| < d then (1:ℝ) else 0) ≤
        cap d (a i) * (point v i * (f v - f (flipAt v i))) := by
    have h := edge hd (a i * point v i) (F v)
    unfold f F
    rw [score_flip]
    unfold F at h
    cases e : v i <;>
      simp only [point,e,Bool.false_eq_true,↓reduceIte,mul_neg,mul_one,cap_neg hd,neg_sq] at h ⊢ <;>
      linarith only [h]
  have hh : 0 ≤ 1 - (x i)^2 := sub_nonneg.mpr
    (by simpa using (sq_le_sq.mpr (show |x i| ≤ |(1:ℝ)| by simpa using hx i)))
  rw [mul_comm 2, mul_assoc (cap d (a i)) 2, ← pair_cov]
  unfold P
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun v _ => ?_
  have h := mul_le_mul_of_nonneg_left (he v) (mul_nonneg (nonneg hx v) hh)
  linarith only [h]

def probInterval (x a : Fin n → ℝ) (b d : ℝ) :=
  ∑ v, mass x v * (if |score a b (point v)| < d then (1:ℝ) else 0)

/-- An interval of radius d has probability at most 4d divided by
the standard deviation of the sum with all coefficients clipped to d. -/
theorem interval {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1)
    (a : Fin n → ℝ) (b : ℝ) {d : ℝ} (hd : 0 < d) :
    (probInterval x a b d)^2 * ∑ i, (cap d (a i))^2 * (1 - (x i)^2) ≤ 16*d^2 := by
  let c (i) := cap d (a i)
  let f (v) := cap (2*d) (score a b (point v))
  let P := probInterval x a b d
  let Z (v) := c ⬝ᵥ (point v - x)
  have hp : 0 ≤ P := sum_nonneg fun v _ => mul_nonneg (nonneg hx v)
    (by split <;> norm_num)
  have h1 := sum_le_sum (s := univ) fun i _ => row_cov hx a b hd i
  dsimp only at h1
  rw [← sum_mul] at h1
  have hh : ∑ i, 2 * c i * ∑ v, mass x v * ((point v i - x i) * f v) =
       2 * ∑ v, mass x v * (Z v * f v) := by
    simp only [Z,dotProduct,Pi.sub_apply,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by ring
  have h2 : (∑ i, (c i)^2 * (1 - (x i)^2)) * P ≤
      2 * ∑ v, mass x v * (Z v * f v) := h1.trans_eq hh
  have h3 (v) : 4 * P * (mass x v * (Z v * f v)) ≤
      P^2 * (mass x v * (Z v)^2) + 16*d^2 * mass x v := by
    have hsq : (f v)^2 ≤ (2*d)^2 := sq_le_sq.mpr
      ((cap_le (by positivity) _).trans (le_abs_self _))
    have h4 : 4 * P * (Z v * f v) ≤ P^2 * (Z v)^2 + 16*d^2 := by
      linarith only [sq_nonneg (P * Z v - 2 * f v), hsq]
    linarith only [mul_le_mul_of_nonneg_left h4 (nonneg hx v)]
  have h4 := sum_le_sum (s := univ) fun v _ => h3 v
  rw [sum_add_distrib, ← mul_sum,← mul_sum,← mul_sum,total, mul_one] at h4
  have eq : ∑ v, mass x v * (Z v)^2 = ∑ i, (c i)^2 * (1 - (x i)^2) :=
    variance_exact x c
  rw [eq] at h4
  change P^2 * ∑ i, (c i)^2 * (1 - (x i)^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h2 hp,h4]

end Slicing.Joint.Independent
end
end

@[expose] public section

/-! # An independent coordinate refresh

The new signs have independent coordinates conditionally on the old ones.
The independent product measure of means x is stationary. An observable
of a sublist has conditional expectation depending only on the same sublist. -/

noncomputable section
namespace Slicing.Joint.Independent
open Finset
variable {n : ℕ}

def shift (x : Fin n → ℝ) (ρ : ℝ) (v : Vertex n) (i : Fin n) :=
  (1-ρ)*point v i + ρ*x i

theorem update_bound {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1/2)
    {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (v : Vertex n) (i : Fin n) :
    |shift x ρ v i| ≤ 1 ∧ ρ/2 ≤ 1 - (shift x ρ v i)^2 ∧
      1 - (shift x ρ v i)^2 ≤ 4*ρ := by
  have hv : |point v i| = 1 := by cases h : v i <;> simp [point,h]
  have h1 : |shift x ρ v i| ≤ 1 - ρ/2 := by
    unfold shift
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, hv, abs_of_nonneg hr, abs_of_nonneg (sub_nonneg.mpr hr')]
    linarith only [mul_le_mul_of_nonneg_left (hx i) hr]
  have h2 : 1 - 2*ρ ≤ |shift x ρ v i| := by
    have h := abs_sub (shift x ρ v i) (ρ*x i)
    rw [show shift x ρ v i - ρ*x i = (1-ρ)*point v i by unfold shift; ring,
      abs_mul,hv,abs_of_nonneg (sub_nonneg.mpr hr'),abs_mul,abs_of_nonneg hr] at h
    linarith only [h,mul_le_mul_of_nonneg_left (hx i) hr,hr]
  have h3 : |shift x ρ v i| ≤ 1 := by linarith only [h1,hr]
  have h4 := mul_le_of_le_one_left (abs_nonneg (shift x ρ v i)) h3
  rw [← sq,sq_abs] at h4
  refine ⟨h3, by linarith only [h1,h4], ?_⟩
  have h5 := sq_nonneg (1 - |shift x ρ v i|)
  rw [sub_sq,sq_abs] at h5
  linarith only [h2,h5]

theorem stationary (x : Fin n → ℝ) (ρ : ℝ) (u : Vertex n) :
    ∑ v, mass x v * mass (shift x ρ v) u = mass x u := by
  let f (i : Fin n) (b : Bool) := prob ((1-ρ)*bit b + ρ*x i) (u i)
  have h (i) : ∑ b, prob (x i) b * f i b = prob (x i) (u i) := by
    cases hi : u i <;> simp [f,prob,bit,hi] <;> ring
  exact (factor x f).trans (prod_congr rfl fun i _ => h i)

theorem stationary_obs (x : Fin n → ℝ) (ρ : ℝ) (F : Vertex n → ℝ) :
    ∑ v, mass x v * ∑ u, mass (shift x ρ v) u * F u = ∑ u, mass x u * F u := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, stationary]

def Local (s : Finset (Fin n)) (F : Vertex n → ℝ) : Prop :=
  ∀ u v, (∀ i ∈ s, u i = v i) → F u = F v

theorem local_eq {s : Finset (Fin n)} {F : Vertex n → ℝ} (h : Local s F)
    (x y : Fin n → ℝ) (hxy : ∀ i ∈ s, x i = y i) :
    ∑ v, mass x v * F v = ∑ v, mass y v * F v := by
  let swap (u v : Vertex n) (i : Fin n) := if i ∈ s then v i else u i
  let p (z : Vertex n × Vertex n) := (swap z.1 z.2, swap z.2 z.1)
  have hp : Function.Involutive p := by
    rintro ⟨u,v⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ s <;> simp [p,swap,hi]
  have hm (u v : Vertex n) :
      mass x (swap u v) * mass y (swap v u) = mass x u * mass y v := by
    unfold mass
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s
    · simp [swap,hi,hxy i hi,mul_comm]
    · simp [swap,hi]
  have hf (u v : Vertex n) : F (swap u v) = F v := h _ _ (fun i hi => by simp [swap,hi])
  let f (z : Vertex n × Vertex n) := mass x z.1 * mass y z.2 * F z.1
  have hh := Equiv.sum_comp (Function.Involutive.toPerm p hp) f
  change ∑ z, f (p z) = ∑ z, f z at hh
  simp only [Fintype.sum_prod_type, f,p,hm,hf] at hh
  rw [sum_comm (s := univ) (t := univ)] at hh
  simp only [← sum_mul,← mul_sum,total,mul_one,one_mul] at hh
  exact hh.symm

theorem refreshed_mean (x : Fin n → ℝ) (ρ : ℝ) (v : Vertex n) (i) :
    ∑ u, mass (shift x ρ v) u * (point u i - x i) =
      (1-ρ) * (point v i - x i) := by
  have h := mean (shift x ρ v) i
  simp only [mul_sub,sum_sub_distrib,← sum_mul,total,one_mul] at h ⊢
  rw [sub_eq_zero.mp h]
  unfold shift
  ring

theorem refreshed_variance {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1/2)
    {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (v : Vertex n) (a : Fin n → ℝ) :
    ∑ u, mass (shift x ρ v) u * (a ⬝ᵥ (point u - x))^2 ≤
      (a ⬝ᵥ (point v - x))^2 + 4*ρ * ∑ i, (a i)^2 := by
  let y := shift x ρ v
  let b := (1-ρ) * (a ⬝ᵥ (point v - x))
  have hb : b^2 ≤ (a ⬝ᵥ (point v - x))^2 := by
    unfold b
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀
      (sub_nonneg.mpr hr') (sub_le_self _ hr))
  have he (u : Vertex n) : mass y u * (a ⬝ᵥ (point u - x))^2 =
      mass y u * b^2 + mass y u * (a ⬝ᵥ (point u - y))^2 +
        (mass y u * (a ⬝ᵥ (point u - y))) * (2*b) := by
    have h : y - x = (1-ρ) • (point v - x) := by
      ext i
      simp [y,shift]
      ring
    have hh : point u - x = point u - y + (y - x) := by abel
    rw [hh,h,dotProduct_add,dotProduct_smul,smul_eq_mul]
    unfold b
    ring
  change ∑ u, mass y u * (a ⬝ᵥ (point u - x))^2 ≤ _
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,total,one_mul,← sum_mul,mean_dot,zero_mul,
    add_zero, variance_exact,mul_sum]
  refine add_le_add hb (sum_le_sum fun i _ => ?_)
  rw [mul_comm (4*ρ)]
  exact mul_le_mul_of_nonneg_left (update_bound hx hr hr' v i).2.2 (sq_nonneg _)

end Slicing.Joint.Independent
end
end

@[expose] public section

/-! Orthogonal projection on the row space for the coupling in §9. -/

noncomputable section
namespace Slicing.Joint
open Matrix Finset
open scoped Classical
variable {n k : ℕ}

structure Projection (A : Matrix (Fin k) (Fin n) ℝ) where
  P : Matrix (Fin n) (Fin n) ℝ
  symm : Pᵀ = P
  idem : P * P = P
  fix : A * P = A
  small : P.trace ≤ (A.rank : ℝ)

theorem projection (A : Matrix (Fin k) (Fin n) ℝ) : Nonempty (Projection A) := by
  have hq : (Aᵀ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  let E := hq.isHermitian.eigenvectorUnitary
  let O : Matrix (Fin n) (Fin n) ℝ := E
  let t := hq.isHermitian.eigenvalues
  let b := fun j => if t j ≠ 0 then (1:ℝ) else 0
  let P := O * diagonal b * Oᵀ
  have ho : Oᵀ * O = 1 := by
    simpa only [O, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self E
  have hg : Aᵀ * A = O * diagonal t * Oᵀ := by
    simpa [O, E, t, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hq.isHermitian.spectral_theorem
  have mul (w : Fin n → ℝ) (hw : ∀ i, w i * b i = w i) :
      (O * diagonal w * Oᵀ) * P = O * diagonal w * Oᵀ := by
    have hh : diagonal w * diagonal b = diagonal w := by
      rw [diagonal_mul_diagonal, show (fun i => w i * b i) = w from funext hw]
    unfold P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Oᵀ O,
      ho, Matrix.mul_one, Matrix.mul_assoc O (diagonal w), hh]
  have hs : Pᵀ = P := by
    simp [P, transpose_mul, Matrix.mul_assoc]
  have hi : P * P = P := mul b fun i => by simp [b]
  have hfix : A * P = A := by
    have h := mul t fun i => by unfold b; by_cases h : t i = 0 <;> simp [h]
    rw [← hg] at h
    apply sub_eq_zero.mp
    rw [show A * P - A = A * (P - 1) by rw [Matrix.mul_sub, Matrix.mul_one], ← conjTranspose_mul_self_eq_zero,
      conjTranspose_eq_transpose_of_trivial, transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, Matrix.mul_sub, Matrix.mul_one, h,
      sub_self, Matrix.mul_zero]
  have htrace : P.trace ≤ (A.rank : ℝ) := by
    have h := rank_mul_le_right Aᵀ A
    rw [hq.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at h
    unfold P
    rw [trace_mul_cycle, ho, Matrix.one_mul, trace_diagonal]
    unfold b
    rw [sum_boole]
    exact_mod_cast h
  exact ⟨⟨P,hs,hi,hfix,htrace⟩⟩

namespace Projection
variable {A : Matrix (Fin k) (Fin n) ℝ} (p : Projection A)

theorem row (i) : ∑ j, (p.P i j)^2 = p.P i i := by
  have h : p.P * p.Pᵀ = p.P := by rw [p.symm, p.idem]
  simpa only [mul_apply, transpose_apply, sq] using
    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) h

theorem norm_le (v : Fin n → ℝ) : ∑ i, (p.P *ᵥ v) i ^ 2 ≤ ∑ i, v i ^ 2 := by
  have h : (p.P *ᵥ v) ⬝ᵥ (p.P *ᵥ v) = v ⬝ᵥ (p.P *ᵥ v) := by
    nth_rw 2 [← p.symm]
    rw [dotProduct_transpose_mulVec, mulVec_mulVec, p.idem]
  let u := p.P *ᵥ v
  have h0 : 0 ≤ (v-u) ⬝ᵥ (v-u) := sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm u v] at h0
  simp only [sq]
  change u ⬝ᵥ u ≤ v ⬝ᵥ v
  change u ⬝ᵥ u = v ⬝ᵥ u at h
  linarith

def heavy (δ : ℝ) := univ.filter (fun i => δ < p.P i i)

theorem count (δ : ℝ) : (p.heavy δ).card * δ ≤ (A.rank : ℝ) := by
  have h (i) : 0 ≤ p.P i i := by rw [← p.row]; exact sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ∑ _i ∈ p.heavy δ, δ := by simp
    _ ≤ ∑ i ∈ p.heavy δ, p.P i i := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
    _ ≤ ∑ i, p.P i i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => h i)
    _ ≤ _ := p.small

end Projection
end Slicing.Joint
end
end

@[expose] public section

/-! # Clipping a centered independent sum
Truncating one small row and subtracting its mean changes that row in
mean square by at most an exponentially small quantity. -/

noncomputable section
namespace Slicing.Joint.Independent
open Finset Real
variable {n : ℕ}

private lemma tail_aux (t u δ : ℝ) (ht : 2 ≤ t) (hu : δ ≤ |u|) :
    u^2 ≤ 4 * exp (-(t*δ/2)) * (exp (t*u) + exp (-(t*u))) := by
  have h1 : |u|/2 ≤ exp (|u|/2) := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [div_pow, sq_abs, sq (exp _), ← exp_add, add_halves] at h2
  have h3 : |u| ≤ -(t*δ/2) + t*|u| := by
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ t by linarith),
      mul_le_mul_of_nonneg_right ht (abs_nonneg u)]
  have h4 : exp (t*|u|) ≤ exp (t*u) + exp (-(t*u)) := by
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg]
      exact le_add_of_nonneg_left (exp_pos _).le
  have h5 := exp_le_exp.mpr h3
  rw [exp_add] at h5
  linarith only [h2, h5, mul_le_mul_of_nonneg_left h4 (exp_pos (-(t*δ/2))).le]

def trunc (δ u : ℝ) := if |u| ≤ δ then u else 0

theorem trunc_le {δ : ℝ} (h : 0 ≤ δ) (u : ℝ) : |trunc δ u| ≤ δ := by
  unfold trunc
  split
  · assumption
  · simpa

theorem scaled_mgf {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) (a : Fin n → ℝ)
    {t : ℝ} (ha : t^2 * ∑ i, (a i)^2 ≤ 1/4) :
    ∑ v, mass x v * exp (t * (a ⬝ᵥ (point v - x))) ≤ exp (1/4) := by
  have hs : ∑ i, (t * a i)^2 ≤ 1/4 := by simpa only [mul_pow, ← mul_sum] using ha
  have h (i) : |t * a i| ≤ 1/2 := by
    have hsq := (single_le_sum (f := fun j => (t * a j)^2) (fun j _ => sq_nonneg _)
      (mem_univ i)).trans hs
    exact abs_le_of_sq_le_sq (by linarith only [hsq]) (by norm_num)
  have hm := mgf hx (fun i => t * a i) h
  have eq (v : Vertex n) :
      (fun i => t * a i) ⬝ᵥ (point v - x) = t * (a ⬝ᵥ (point v - x)) := by
    simp only [dotProduct, mul_sum, mul_assoc]
  simp_rw [eq] at hm
  exact hm.trans (exp_le_exp.mpr hs)

theorem tail {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) (a : Fin n → ℝ)
    (δ : ℝ) {t : ℝ} (ht : 2 ≤ t) (ha : t^2 * ∑ i, (a i)^2 ≤ 1/4) :
    ∑ v, mass x v * (let u := a ⬝ᵥ (point v - x); (trunc δ u - u)^2)
      ≤ 8 * exp (1/4 - t*δ/2) := by
  let u (v : Vertex n) := a ⬝ᵥ (point v - x)
  have h (v) : (trunc δ (u v) - u v)^2 ≤
      4 * exp (-(t*δ/2)) * (exp (t*u v) + exp (-(t*u v))) := by
    unfold trunc
    split
    next => rw [sub_self, zero_pow (by norm_num : 2 ≠ 0)]; positivity
    next h =>
      rw [zero_sub, neg_sq]
      exact tail_aux t _ δ ht (le_of_not_ge h)
  have h1 := sum_le_sum (s := univ) fun v _ =>
    mul_le_mul_of_nonneg_left (h v) (nonneg hx v)
  rw [exp_sub]
  apply h1.trans
  simp only [mul_left_comm (mass x _) (4 * _), ← mul_sum, mul_add, sum_add_distrib]
  have h2 := scaled_mgf hx a ha
  have h3 := scaled_mgf hx a (t := -t) (by rwa [neg_sq])
  simp only [neg_mul] at h3
  unfold u
  rw [exp_neg, div_eq_mul_inv (exp (1/4)) (exp _)]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h2 h3) (inv_nonneg.mpr (exp_pos (t*δ/2)).le)]

theorem clip {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) (a : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) {t : ℝ} (ht : 2 ≤ t) (ha : t^2 * ∑ i, (a i)^2 ≤ 1/4) :
    ∃ r : Vertex n → ℝ, (∀ v, |r v| ≤ 2*δ) ∧
      (∑ v, mass x v * r v = 0) ∧
      ∑ v, mass x v * (r v - a ⬝ᵥ (point v - x))^2 ≤ 8 * exp (1/4 - t*δ/2) := by
  let u (v : Vertex n) := a ⬝ᵥ (point v - x)
  let f (v) := trunc δ (u v)
  let m := ∑ v, mass x v * f v
  have hm : |m| ≤ δ := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum (g := fun v => mass x v * δ) ?_).trans_eq ?_
    · intro v _
      rw [abs_mul,abs_of_nonneg (nonneg hx v)]
      exact mul_le_mul_of_nonneg_left (trunc_le hδ _) (nonneg hx v)
    · rw [← sum_mul, total, one_mul]
  refine ⟨fun v => f v - m, fun v => (abs_sub _ _).trans ?_, ?_, ?_⟩
  · rw [two_mul]
    exact add_le_add (trunc_le hδ _) hm
  · simp only [mul_sub, sum_sub_distrib, ← sum_mul, total, one_mul]
    exact sub_self _
  · have eq (v) : mass x v * (f v - m - u v)^2 =
        mass x v * (f v - u v)^2 - (mass x v * f v) * (2*m) +
        (mass x v * u v) * (2*m) + mass x v * m^2 := by ring
    change (∑ v, mass x v * (f v - m - u v)^2) ≤ _
    simp only [eq, sum_add_distrib, sum_sub_distrib, ← sum_mul, total, one_mul]
    have hzero : ∑ v, mass x v * u v = 0 := mean_dot x a
    have hh : ∑ v, mass x v * (f v - u v)^2 ≤ 8 * exp (1/4 - t*δ/2) := tail hx a δ ht ha
    rw [hzero, show ∑ v, mass x v * f v = m from rfl]
    linarith only [hh, sq_nonneg m]

end Slicing.Joint.Independent
end
end

@[expose] public section

/-! # Recentring independent signs along the row space

For an independent sample X with prescribed means x, construct new means
y close to X. Directions with large diagonal projector entries are left
uncorrected. All other adjustments are clipped and centred. For a row of
A the linear part of the new mean error has variance controlled by that
row's restriction to the high-diagonal coordinates.
-/

noncomputable section
namespace Slicing.Joint
open Matrix Finset Independent
variable {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℝ}

namespace Projection
variable (p : Projection A)

def low (δ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => if i ∈ p.heavy δ then 0 else p.P i j

def residual (δ : ℝ) (a : Fin n → ℝ) := a - a ᵥ* p.low δ

theorem low_sq {δ : ℝ} (hd : 0 ≤ δ) (i) : ∑ j, (p.low δ i j)^2 ≤ δ := by
  by_cases hi : i ∈ p.heavy δ
  · simpa [low,hi] using hd
  · simp only [low,of_apply,hi,ite_false,p.row]
    simpa [heavy] using hi

theorem shifted (δ : ℝ) (a : Fin n → ℝ) :
    a ᵥ* p.low δ = p.P *ᵥ (fun i => if i ∈ p.heavy δ then 0 else a i) := by
  rw [← p.symm, mulVec_transpose]
  funext j
  simp only [vecMul,dotProduct,low,of_apply,ite_mul,mul_ite,zero_mul,mul_zero]

theorem residual_bound (δ : ℝ) (a : Fin n → ℝ) :
    ∑ i, (p.residual δ a i)^2 ≤ 4 * ∑ i, (a i)^2 := by
  let u := fun i => if i ∈ p.heavy δ then 0 else a i
  have hu : ∑ i, (u i)^2 ≤ ∑ i, (a i)^2 := by
    refine sum_le_sum fun i _ => ?_
    unfold u
    split <;> simp [sq_nonneg]
  unfold residual
  rw [p.shifted]
  calc
    _ ≤ ∑ i, (2 * (a i)^2 + 2 * (p.P *ᵥ u) i ^ 2) := by
      refine sum_le_sum fun i _ => ?_
      change (a i - (p.P *ᵥ u) i)^2 ≤ _
      linarith only [sq_nonneg (a i + (p.P *ᵥ u) i)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith only [(p.norm_le u).trans hu]

theorem residual_row (δ : ℝ) (j : Fin k) :
    ∑ i, (p.residual δ (A.row j) i)^2 ≤ ∑ i ∈ p.heavy δ, (A j i)^2 := by
  let u := fun i => if i ∈ p.heavy δ then 0 else A.row j i
  have h : p.P *ᵥ A.row j = A.row j := by
    rw [← p.symm, mulVec_transpose]
    exact congrArg (fun M : Matrix (Fin k) (Fin n) ℝ => M.row j) p.fix
  have he : p.residual δ (A.row j) = p.P *ᵥ (A.row j - u) := by
    rw [residual, p.shifted, mulVec_sub, h]
  rw [he]
  apply (p.norm_le _).trans
  rw [← sum_filter_of_ne (s := univ) (p := fun i => i ∈ p.heavy δ)]
  · simp only [Finset.filter_mem_eq_inter,univ_inter]
    refine sum_le_sum fun i hi => ?_
    simp [u,hi]
  · intro i _ hi
    contrapose! hi
    simp [u,hi]

end Projection

def tailError (t η : ℝ) := 8 * Real.exp (1/4 - t * (η/4) / 2)

private theorem error_variance {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) (a : Fin n → ℝ)
    (e : Vertex n → Fin n → ℝ) {ε : ℝ}
    (he : ∀ i, ∑ v, mass x v * (e v i)^2 ≤ ε) :
    ∑ v, mass x v * (a ⬝ᵥ e v)^2 ≤ (∑ i, (a i)^2) * (n * ε) := by
  let B := ∑ i, (a i)^2
  calc
    _ ≤ ∑ v, B * (∑ i, mass x v * (e v i)^2) := by
      refine sum_le_sum fun v _ => ?_
      rw [← mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ a (e v)) (nonneg hx v)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _)
      simpa using sum_le_sum (s := univ) (fun i _ => he i)

private theorem two_terms {η b c : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) :
    ((1-η)*(b-c))^2 ≤ 2*b^2 + 2*c^2 := by
  rw [mul_pow]
  have h1 : (1-η)^2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hη') (sub_le_self _ hη)
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (b-c)),sq_nonneg (b+c)]

/-- An independent sample is rebased near itself, preserving all means.
The resulting law has an explicit variance estimate in each direction. -/
theorem corrected_means (p : Projection A) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1/2)
    {η t δ : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) (ht : 2 ≤ t)
    (hd : 0 ≤ δ) (htd : t^2 * δ ≤ 1/4) :
    ∃ y : Vertex n → Fin n → ℝ, (∀ v i, |y v i| ≤ 1) ∧
      (∀ v i, |y v i - point v i| ≤ 2*η) ∧
      (∀ i, ∑ v, mass x v * (y v i - x i) = 0) ∧
      ∀ a : Fin n → ℝ, ∑ v, mass x v * (a ⬝ᵥ (y v - x))^2 ≤
        2 * ∑ i, (p.residual δ a i)^2 + 2 * ((∑ i, (a i)^2) * (n * tailError t η)) := by
  have hx' (i) : |x i| ≤ 1 := (hx i).trans (by norm_num)
  have h (i) : t^2 * ∑ j, ((p.low δ).row i j)^2 ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (p.low_sq hd i) (sq_nonneg _)).trans htd
  choose r hr hmean hvar using fun i =>
    clip hx' ((p.low δ).row i) (div_nonneg hη (by norm_num : (0:ℝ) ≤ 4)) ht (h i)
  let R (v : Vertex n) i := r i v
  let e (v : Vertex n) := R v - p.low δ *ᵥ (point v - x)
  let y (v : Vertex n) (i : Fin n) := x i + (1-η) * (point v i - x i - R v i)
  have hpt (v : Vertex n) (i) : |point v i| = 1 := by cases h : v i <;> simp [point,h]
  have hr' (v : Vertex n) (i) : |(1-η) * R v i| ≤ η/2 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hη')]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hη)).trans
      ((hr i v).trans (by linarith))
  refine ⟨y,?_,?_,?_,?_⟩
  · intro v i
    rw [show y v i = η*x i + (1-η)*point v i - (1-η)*R v i by unfold y; ring]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) (hr' v i)).trans
    rw [abs_mul,abs_mul,hpt,abs_of_nonneg hη,abs_of_nonneg (sub_nonneg.mpr hη')]
    linarith only [mul_le_mul_of_nonneg_left (hx i) hη]
  · intro v i
    rw [show y v i - point v i = η*x i - η*point v i - (1-η)*R v i by unfold y; ring]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_sub _ _) (hr' v i)).trans
    rw [abs_mul,abs_mul,hpt,abs_of_nonneg hη]
    linarith only [mul_le_mul_of_nonneg_left (hx i) hη]
  · intro i
    simp only [y, add_sub_cancel_left, mul_left_comm (mass x _) (1 - η), ← mul_sum]
    have hi := mean x i
    simp only [mul_sub, sum_sub_distrib] at hi
    simp only [mul_sub, sum_sub_distrib, R, hmean, hi, sub_self, mul_zero]
  · intro a
    let b := p.residual δ a
    have eq (v) : a ⬝ᵥ (y v - x) =
        (1-η) * (b ⬝ᵥ (point v - x) - a ⬝ᵥ e v) := by
      have hv : y v - x = (1-η) • (point v - x - R v) := by
        funext i
        simp [y]
      rw [hv,dotProduct_smul,smul_eq_mul]
      unfold b Projection.residual e
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub a (R v) _, dotProduct_mulVec]
      ring
    have he (i) : ∑ v, mass x v * (e v i)^2 ≤ tailError t η := hvar i
    have hp (v) : mass x v * (a ⬝ᵥ (y v - x))^2 ≤
        2 * (mass x v * (b ⬝ᵥ (point v - x))^2) + 2 * (mass x v * (a ⬝ᵥ e v)^2) := by
      rw [eq, mul_left_comm 2, mul_left_comm 2 (mass x v), ← mul_add]
      exact mul_le_mul_of_nonneg_left (two_terms hη hη') (nonneg hx' v)
    apply (sum_le_sum (s := univ) fun v _ => hp v).trans
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (variance x b) (by norm_num))
      (mul_le_mul_of_nonneg_left (error_variance hx' a e he) (by norm_num))

end Slicing.Joint
end
end

@[expose] public section

/-! # Joint signing for Euclidean tests in §4

For a positive semidefinite test Q on the second space, write the second
columns in an orthonormal eigenbasis of Q and apply the ordinary oriented
signing result to both blocks at once. The ℓ∞ estimate in these coordinates
bounds the Q-energy by a constant times tr Q. No Gaussian comparison is
required for this part of the signing argument. -/

noncomputable section
namespace Slicing.Joint
open Finset Matrix

variable {n k d : ℕ}

def Good (B : Matrix (Fin k) (Fin n) ℝ) (x c : Fin n → ℝ) (v : Vertex n) :=
  (∀ j, |(B *ᵥ (point v - x)) j| ≤ 144) ∧ c ⬝ᵥ (point v - x) ≤ 0

theorem blocks
    (B : Matrix (Fin k) (Fin n) ℝ) (U : Matrix (Fin d) (Fin n) ℝ) (x c : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1)
    (hb : ∀ i, ∑ j, (B j i)^2 ≤ 1) (hu : ∀ i, ∑ j, (U j i)^2 ≤ 1) :
    ∃ v : Vertex n, Good B x c v ∧ (∀ j, |(U *ᵥ (point v - x)) j| ≤ 144) := by
  let e := Fintype.equivFin (Fin k ⊕ Fin d)
  let C : Fin k ⊕ Fin d → Fin n → ℝ := Sum.elim B U
  have hs (i) : ∑ j, (C (e.symm j) i / 2)^2 ≤ 1 := by
    rw [e.symm.sum_comp (fun j => (C j i / 2)^2), Fintype.sum_sum_type]
    change (∑ j, (B j i / 2)^2) + (∑ j, (U j i / 2)^2) ≤ 1
    simp only [div_pow, ← sum_div]
    linarith only [hb i, hu i]
  obtain ⟨v, hv, hcost⟩ := oriented72 (fun j i => C (e.symm j) i / 2) x c hx hs
  have ht (j) : |∑ i, C j i * (point v i - x i)| ≤ 144 := by
    have h := hv (e j)
    simp only [Equiv.symm_apply_apply, div_mul_eq_mul_div, ← sum_div, abs_div,
      abs_of_pos (two_pos : (0:ℝ) < 2)] at h
    linarith only [h]
  exact ⟨v, ⟨fun j => ht (.inl j), hcost⟩, fun j => ht (.inr j)⟩

lemma orthogonality (O : Matrix (Fin d) (Fin d) ℝ) (h : O * Oᵀ = 1)
    (y : Fin d → ℝ) : ∑ j, (Oᵀ *ᵥ y) j ^ 2 = ∑ j, y j ^ 2 := by
  simp only [sq]
  change (Oᵀ *ᵥ y) ⬝ᵥ (Oᵀ *ᵥ y) = y ⬝ᵥ y
  rw [dotProduct_transpose_mulVec, mulVec_mulVec, h, one_mulVec]

private lemma test_identity (O : Matrix (Fin d) (Fin d) ℝ) (s y : Fin d → ℝ) :
    y ⬝ᵥ ((O * diagonal s * Oᵀ) *ᵥ y) = ∑ j, s j * ((Oᵀ *ᵥ y) j)^2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  unfold dotProduct
  refine sum_congr rfl fun j _ => ?_
  rw [mulVec_diagonal]
  ring

/-- One signing controls all the rows of B and a prescribed positive
semidefinite quadratic form on the second block, with any orientation. -/
theorem quadratic
    (B : Matrix (Fin k) (Fin n) ℝ) (U : Matrix (Fin d) (Fin n) ℝ) (x c : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1)
    (hb : ∀ i, ∑ j, (B j i)^2 ≤ 1) (hu : ∀ i, ∑ j, (U j i)^2 ≤ 1)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hq : Q.PosSemidef) :
    ∃ v : Vertex n, Good B x c v ∧
      let y := U *ᵥ (point v - x)
      y ⬝ᵥ (Q *ᵥ y) ≤ 144^2 * Q.trace := by
  let E := hq.isHermitian.eigenvectorUnitary
  let O : Matrix (Fin d) (Fin d) ℝ := E
  let s := hq.isHermitian.eigenvalues
  have ho : O * Oᵀ = 1 := by
    simpa only [O, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self E
  have hc (i) : ∑ j, ((Oᵀ * U) j i)^2 ≤ 1 :=
    (orthogonality O ho (U.col i)).trans_le (hu i)
  obtain ⟨v, hv, h⟩ := blocks B (Oᵀ * U) x c hx hb hc
  let y := U *ᵥ (point v - x)
  have he : Q = O * diagonal s * Oᵀ := by
    simpa [O, E, s, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hq.isHermitian.spectral_theorem
  have ht : Q.trace = ∑ j, s j := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, s] using hq.isHermitian.trace_eq_sum_eigenvalues
  refine ⟨v, hv, ?_⟩
  change y ⬝ᵥ (Q *ᵥ y) ≤ 144^2 * Q.trace
  rw [ht, he, test_identity, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_comm ((144:ℝ)^2)]
  refine mul_le_mul_of_nonneg_left ?_ (hq.eigenvalues_nonneg j)
  rw [sq_le_sq, abs_of_pos (by norm_num : (0:ℝ) < 144)]
  simpa only [y, mulVec_mulVec] using h j

/-- The second-space Frobenius estimate in §4. -/
theorem frobenius
    (B : Matrix (Fin k) (Fin n) ℝ) (U : Matrix (Fin d) (Fin n) ℝ) (x c : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1)
    (hb : ∀ i, ∑ j, (B j i)^2 ≤ 1) (hu : ∀ i, ∑ j, (U j i)^2 ≤ 1)
    {ι : Type*} [Fintype ι] (M : Matrix ι (Fin d) ℝ) :
    ∃ v : Vertex n, Good B x c v ∧
      ∑ j, (M *ᵥ (U *ᵥ (point v - x))) j ^ 2 ≤ 144^2 * ∑ j, ∑ l, (M j l)^2 := by
  have hq : (Mᵀ * M).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  obtain ⟨v, hv, h⟩ := quadratic B U x c hx hb hu hq
  refine ⟨v, hv, ?_⟩
  dsimp only at h
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec] at h
  have ht : (Mᵀ * M).trace = ∑ j, ∑ l, (M j l)^2 := by
    simp only [trace, diag_apply, mul_apply, transpose_apply, sq]
    exact sum_comm
  rw [ht] at h
  simpa only [dotProduct, sq] using h

end Slicing.Joint
end
end

@[expose] public section

/-! # A common law for the quadratic tests

All signings in the support of the law obey the first block and the
orientation. The law is fixed before choosing any second-block test Q.
Use a finite intersection argument on the probability simplex and separate
a failed finite family by Sion's theorem. -/

noncomputable section
namespace Slicing.Joint
open Matrix Finset
open scoped Classical

variable {d n k : ℕ}

set_option linter.deprecated false in
theorem centered_quadratic {ι : Type*} [Fintype ι]
    (z : ι → Fin n → ℝ) (y : ι → Fin d → ℝ) (C : ℝ)
    (cert : ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosSemidef →
      ∀ c : Fin n → ℝ, ∃ i, y i ⬝ᵥ (Q *ᵥ y i) + c ⬝ᵥ z i ≤ C * Q.trace) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ j, ∑ i, w i * z i j = 0) ∧
      ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosSemidef →
        ∑ i, w i * (y i ⬝ᵥ (Q *ᵥ y i)) ≤ C * Q.trace := by
  let X := stdSimplex ℝ ι
  let Y := {Q : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) | Q.1.PosSemidef}
  let F (w : ι → ℝ) (Q : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ)) :=
    (∑ i, w i * (y i ⬝ᵥ (Q.1 *ᵥ y i) + Q.2 ⬝ᵥ z i)) - C * Q.1.trace
  obtain ⟨i₀,_⟩ := cert 0 PosSemidef.zero 0
  have nx : X.Nonempty := ⟨_, ite_eq_mem_stdSimplex ℝ i₀⟩
  have kx : IsCompact X := isCompact_stdSimplex ℝ ι
  have cx : Convex ℝ X := convex_stdSimplex ℝ ι
  have cy : Convex ℝ Y := by
    intro P hP Q hQ a b ha hb _
    exact (PosSemidef.smul hP ha).add (PosSemidef.smul hQ hb)
  have hL (Q) : Continuous (fun w => F w Q) :=
    (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul continuous_const).sub continuous_const
  have hR (w) : Continuous (F w) := by
    unfold F trace Matrix.mulVec dotProduct
    simp only [diag_apply]
    fun_prop
  have cv (Q) : ConvexOn ℝ X (fun w => F w Q) := by
    refine ⟨cx, ?_⟩
    intro u _ v _ a b _ _ h
    simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
      mul_assoc, ← mul_sum]
    apply le_of_eq
    linear_combination C * Q.1.trace * h
  have cc (w) : ConcaveOn ℝ Y (F w) := by
    refine ⟨cy, ?_⟩
    intro P _ Q _ a b _ _ _
    have fst (r : ℝ) (R : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ)) :
        (r • R).1 = r • R.1 := rfl
    have snd (r : ℝ) (R : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ)) :
        (r • R).2 = r • R.2 := rfl
    simp only [F, Prod.fst_add, fst, Prod.snd_add, snd, add_dotProduct, smul_dotProduct,
      add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, trace_add,
      trace_smul, smul_eq_mul, mul_sub, mul_add, mul_sum]
    simp only [sum_add_distrib, mul_left_comm (w _) a, mul_left_comm (w _) b, ← mul_sum]
    exact le_of_eq (by ring)
  let U (Q : Y) := {w | F w Q.val ≤ 0}
  have closed (Q : Y) : IsClosed (U Q) := isClosed_le (hL _) continuous_const
  have hne (s : Finset Y) : (X ∩ ⋂ Q ∈ s, U Q).Nonempty := by
    by_contra he
    let S := Subtype.val '' (s : Set Y)
    have hs : S.Finite := s.finite_toSet.image _
    have hy : S ⊆ Y := by rintro _ ⟨Q,_,rfl⟩; exact Q.property
    have hf (w) (hw : w ∈ X) : ∃ Q ∈ S, 0 < F w Q := by
      by_contra! hbad
      exact he ⟨w, hw, Set.mem_iInter₂.mpr (fun Q hQ => hbad Q.val ⟨Q, hQ, rfl⟩)⟩
    obtain ⟨Q,hQ,h⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite (f := F) nx kx
      (fun Q _ => (hL Q).continuousOn.lowerSemicontinuousOn)
      (fun Q _ => (cv Q).quasiconvexOn) cy
      (fun x _ => (hR x).continuousOn.upperSemicontinuousOn)
      (fun x _ => (cc x).quasiconcaveOn) cx hs hy hf
    obtain ⟨i,hi⟩ := cert Q.1 hQ Q.2
    have hp := h _ (ite_eq_mem_stdSimplex ℝ i)
    have neg : F (fun j => if j = i then 1 else 0) Q ≤ 0 := by
      simpa [F, ite_mul] using sub_nonpos.mpr hi
    exact hp.not_ge (by simpa [F, ite_mul, eq_comm] using neg)
  obtain ⟨w,hw,h⟩ := kx.inter_iInter_nonempty U closed hne
  have claim (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef) (c : Fin n → ℝ) :
      (∑ i, w i * (y i ⬝ᵥ (Q *ᵥ y i) + c ⬝ᵥ z i)) ≤ C * Q.trace :=
    sub_nonpos.mp (Set.mem_iInter.mp h ⟨(Q,c),hQ⟩ : F w (Q,c) ≤ 0)
  refine ⟨w,hw.1,hw.2,?_,fun Q hQ => ?_⟩
  · intro j
    have hpos := claim 0 PosSemidef.zero (Pi.single j 1)
    have hneg := claim 0 PosSemidef.zero (-Pi.single j 1)
    simp only [zero_mulVec, dotProduct_zero, zero_add, single_dotProduct, one_mul,
      neg_dotProduct, mul_neg, sum_neg_distrib, trace_zero, mul_zero] at hpos hneg
    exact le_antisymm hpos (neg_nonpos.mp hneg)
  · simpa using claim Q hQ 0

theorem common_quadratic {ι : Type*} [Fintype ι]
    (y : ι → Fin d → ℝ) (C : ℝ)
    (cert : ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosSemidef →
      ∃ i, y i ⬝ᵥ (Q *ᵥ y i) ≤ C * Q.trace) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosSemidef →
        ∑ i, w i * (y i ⬝ᵥ (Q *ᵥ y i)) ≤ C * Q.trace := by
  obtain ⟨w, hw, hw', _, h⟩ := centered_quadratic (fun _ => (0 : Fin 0 → ℝ)) y C
    (fun Q hQ _ => by simpa using cert Q hQ)
  exact ⟨w,hw,hw',h⟩

/-- One probability law on good oriented signings controls the second
moment in every direction of the second space simultaneously. -/
theorem law (B : Matrix (Fin k) (Fin n) ℝ) (U : Matrix (Fin d) (Fin n) ℝ)
    (x c : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (hb : ∀ i, ∑ j, (B j i)^2 ≤ 1) (hu : ∀ i, ∑ j, (U j i)^2 ≤ 1) :
    ∃ w : {v : Vertex n // Good B x c v} → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
      ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosSemidef →
        ∑ v, w v * (let y := U *ᵥ (point v.val - x); y ⬝ᵥ (Q *ᵥ y)) ≤ 144^2 * Q.trace := by
  refine common_quadratic (fun v : {v : Vertex n // Good B x c v} =>
    U *ᵥ (point v.val - x)) (144^2) ?_
  intro Q hQ
  obtain ⟨v,hv,h⟩ := quadratic B U x c hx hb hu hQ
  exact ⟨⟨v,hv⟩,h⟩

/-- Prescribed means and uniform second moment control. All first-block
discrepancies are bounded pointwise on the support. -/
theorem unbiased (B : Matrix (Fin k) (Fin n) ℝ) (U : Matrix (Fin d) (Fin n) ℝ)
    (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (hb : ∀ i, ∑ j, (B j i)^2 ≤ 1) (hu : ∀ i, ∑ j, (U j i)^2 ≤ 1) :
    ∃ w : {v : Vertex n // Good B x 0 v} → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
      (∀ i, ∑ v, w v * (point v.val i - x i) = 0) ∧
      ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosSemidef →
        ∑ v, w v * (let y := U *ᵥ (point v.val - x); y ⬝ᵥ (Q *ᵥ y)) ≤ 144^2 * Q.trace := by
  let z (v : {v : Vertex n // Good B x 0 v}) := point v.val - x
  refine centered_quadratic z (fun v => U *ᵥ z v) (144^2) ?_
  intro Q hQ c
  obtain ⟨v,hv,h⟩ := quadratic B U x c hx hb hu hQ
  refine ⟨⟨v,hv.1,by simp⟩, ?_⟩
  exact (add_le_of_nonpos_right hv.2).trans h

end Slicing.Joint
end
end

@[expose] public section

/-! # A direct proof of the quadratic conclusions needed in §9

Rotate the first block in the joint signing estimate into an eigenbasis
of its row Gram matrix. Exactly the rank many coordinates can be nonzero.
The cost in the image is controlled pointwise on the support of an unbiased
law, while one common law controls every second moment of its errors.
The small-interval conclusions of Lemma 3 need separate arguments.
-/

noncomputable section
namespace Slicing.Joint
open Matrix Finset
open scoped Classical
variable {n k : ℕ}

/-- An orthogonal row rotation produces a matrix with at most rank many
nonzero rows without changing the squared image of any vector. -/
theorem rotation (A : Matrix (Fin k) (Fin n) ℝ) :
    ∃ (B : Matrix (Fin k) (Fin n) ℝ) (s : Finset (Fin k)), s.card ≤ A.rank ∧
      (∀ i, ∑ j, (B j i)^2 = ∑ j, (A j i)^2) ∧
      ∀ x : Fin n → ℝ, ∑ j, (A *ᵥ x) j ^ 2 = ∑ j ∈ s, (B *ᵥ x) j ^ 2 := by
  have hq : (A * Aᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A
  let E := hq.isHermitian.eigenvectorUnitary
  let O : Matrix (Fin k) (Fin k) ℝ := E
  let t := hq.isHermitian.eigenvalues
  let B := Oᵀ * A
  let s := Finset.univ.filter fun j => t j ≠ 0
  have ho : O * Oᵀ = 1 := by
    simpa only [O, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self E
  have hd : Oᵀ * (A * Aᵀ) * O = diagonal t := by
    simpa [O,E,t,Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using
      hq.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hr : s.card ≤ A.rank := by
    have h : (diagonal t).rank ≤ A.rank := by
      rw [← hd]
      exact (rank_mul_le_left _ _).trans
        ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))
    rwa [rank_diagonal, Fintype.card_subtype] at h
  have hg : B * Bᵀ = diagonal t := by
    rw [← hd]
    simp only [B, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  refine ⟨B,s,hr,fun i => orthogonality O ho (A.col i),fun x => ?_⟩
  rw [← orthogonality O ho (A *ᵥ x), mulVec_mulVec]
  symm
  refine sum_subset (subset_univ _) fun j _ hj => ?_
  have hz : t j = 0 := by simpa [s] using hj
  have hsq : ∑ i, (B j i)^2 = 0 := by
    simpa only [mul_apply, transpose_apply, diagonal_apply_eq, hz, sq] using
      congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M j j) hg
  have h0 (i) : B j i = 0 := sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsq i (mem_univ _))
  change (B *ᵥ x) j ^ 2 = 0
  simp [mulVec, dotProduct, h0]

def Small (A : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ) (D : ℝ) (v : Vertex n) : Prop :=
  ∑ j, (A *ᵥ (point v - x)) j ^ 2 ≤ (144 * D)^2 * (A.rank : ℝ)

/-- A law on signs with prescribed means. Its image bound holds on every
sample, and the variance bound holds for every direction under a common law. -/
theorem rank_law (A : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1)
    {D : ℝ} (hd : 0 < D) (ha : ∀ i, ∑ j, (A j i)^2 ≤ D^2) :
    ∃ w : {v : Vertex n // Small A x D v} → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
      (∀ i, ∑ v, w v * (point v.val i - x i) = 0) ∧
      ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosSemidef →
        ∑ v, w v * (let y := point v.val - x; y ⬝ᵥ (Q *ᵥ y)) ≤ 144^2 * Q.trace := by
  obtain ⟨B,s,hr,hcol,hrot⟩ := rotation A
  let P := D⁻¹ • B
  have hp (i) : ∑ j, (P j i)^2 ≤ 1 := by
    simp only [P, Matrix.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, hcol,
      inv_pow, inv_mul_le_one₀ (sq_pos_of_pos hd)]
    exact ha i
  have hid (i) : ∑ j, ((1 : Matrix (Fin n) (Fin n) ℝ) j i)^2 ≤ 1 := by
    simp [Matrix.one_apply]
  let z (v : {v : Vertex n // Small A x D v}) := point v.val - x
  refine centered_quadratic z z (144^2) ?_
  intro Q hQ c
  obtain ⟨v,hv,h⟩ := quadratic P 1 x c hx hp hid hQ
  have sm : Small A x D v := by
    unfold Small
    rw [hrot]
    calc
      _ ≤ ∑ _j ∈ s, (144 * D)^2 := by
        refine sum_le_sum fun j _ => ?_
        have h1 := hv.1 j
        simp only [P, smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv,
          abs_of_pos hd] at h1
        rw [sq_le_sq, abs_of_pos (by positivity : 0 < 144 * D), mul_comm]
        exact (inv_mul_le_iff₀ hd).mp h1
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (sq_nonneg _)
  refine ⟨⟨v,sm⟩, (add_le_of_nonpos_right hv.2).trans ?_⟩
  simpa only [one_mulVec] using h

end Slicing.Joint
end
end

@[expose] public section

/-! # The conditional rounding law on the whole sign cube -/

noncomputable section
namespace Slicing.Joint
open Matrix Finset
open scoped Classical
variable {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℝ} {y : Fin n → ℝ} {D : ℝ}

structure Kernel (A : Matrix (Fin k) (Fin n) ℝ) (y : Fin n → ℝ) (D : ℝ) where
  w : Vertex n → ℝ
  pos : ∀ u, 0 ≤ w u
  total : ∑ u, w u = 1
  mean : ∀ i, ∑ u, w u * (point u i - y i) = 0
  var : ∀ a : Fin n → ℝ, ∑ u, w u * (a ⬝ᵥ (point u - y))^2 ≤ 144^2 * ∑ i, (a i)^2
  small : ∀ u, w u ≠ 0 → Small A y D u

theorem kernel (A : Matrix (Fin k) (Fin n) ℝ) (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ 1)
    {D : ℝ} (hd : 0 < D) (ha : ∀ i, ∑ j, (A j i)^2 ≤ D^2) :
    Nonempty (Kernel A y D) := by
  obtain ⟨w,hp,h1,hmean,hq⟩ := rank_law A y hy hd ha
  let w' := fun v => if h : Small A y D v then w ⟨v,h⟩ else 0
  have sum_eq (f : Vertex n → ℝ) :
      ∑ v, w' v * f v = ∑ v, w v * f v.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (Small A y D)]
    have hh : ∑ v : {v // ¬ Small A y D v}, w' v.val * f v.val = 0 :=
      sum_eq_zero fun v _ => by simp [w', v.property]
    rw [hh, add_zero]
    exact sum_congr rfl fun v _ => by simp [w',v.property]
  refine ⟨⟨w',?_,?_,?_,?_,?_⟩⟩
  · intro v
    unfold w'
    split
    · apply hp
    · exact le_rfl
  · simpa only [mul_one,h1] using sum_eq (fun _ => 1)
  · intro i
    exact (sum_eq (fun v => point v i - y i)).trans (hmean i)
  · intro a
    rw [sum_eq]
    have hm : (vecMulVec a a).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star a
    have he (v : Fin n → ℝ) : v ⬝ᵥ (vecMulVec a a *ᵥ v) = (a ⬝ᵥ v)^2 := by
      rw [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, dotProduct_comm v a,
        smul_eq_mul,sq]
    have hh := hq _ hm
    dsimp only at hh
    simp only [he,trace_vecMulVec] at hh
    simpa only [dotProduct,sq] using hh
  · intro v hv
    by_contra h
    exact hv (by simp [w',h])

namespace Kernel
variable (K : Kernel A y D)

theorem shifted (x : Fin n → ℝ) (i) :
    ∑ u, K.w u * (point u i - x i) = y i - x i := by
  have h := K.mean i
  simp only [mul_sub,sum_sub_distrib,← sum_mul,K.total,one_mul] at h ⊢
  rw [sub_eq_zero.mp h]

theorem mismatch (v : Vertex n) (i) :
    ∑ u, K.w u * (if u i = v i then (0:ℝ) else 1) ≤ |y i - point v i| / 2 := by
  have h (u : Vertex n) :
      K.w u * (if u i = v i then (0:ℝ) else 1) =
      (-point v i / 2) * (K.w u * (point u i - point v i)) := by
    cases e : v i <;> cases g : u i <;> simp [point,e,g] <;> ring
  simp_rw [h]
  rw [← mul_sum,K.shifted]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_div,abs_neg, show |point v i| = 1 by cases h : v i <;> simp [point,h]]
  norm_num
  exact le_of_eq (by ring)

theorem shifted_sq (x a : Fin n → ℝ) :
    ∑ u, K.w u * (a ⬝ᵥ (point u - x))^2 =
      ∑ u, K.w u * (a ⬝ᵥ (point u - y))^2 + (a ⬝ᵥ (y - x))^2 := by
  have h : ∑ u, K.w u * (a ⬝ᵥ (point u - y)) = 0 := by
    simp only [dotProduct, Pi.sub_apply, mul_sum, mul_left_comm (K.w _) (a _)]
    rw [sum_comm]
    simp only [← mul_sum, K.mean, mul_zero, sum_const_zero]
  have he (u) : K.w u * (a ⬝ᵥ (point u - x))^2 =
      K.w u * (a ⬝ᵥ (point u - y))^2 + K.w u * (a ⬝ᵥ (y - x))^2 +
      K.w u * (a ⬝ᵥ (point u - y)) * (2 * (a ⬝ᵥ (y-x))) := by
    simp only [dotProduct_sub]
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul, K.total, one_mul, ← sum_mul,
    h,zero_mul,add_zero]

theorem image : ∑ u, K.w u * ∑ j, (A *ᵥ (point u - y)) j ^ 2 ≤
    (144*D)^2 * (A.rank:ℝ) := by
  have h (u) : K.w u * ∑ j, (A *ᵥ (point u - y)) j ^ 2 ≤
      K.w u * ((144*D)^2 * (A.rank:ℝ)) := by
    by_cases hu : K.w u = 0
    · simp [hu]
    · exact mul_le_mul_of_nonneg_left (K.small u hu) (K.pos u)
  simpa only [← sum_mul, K.total, one_mul] using sum_le_sum (s := univ) (fun u _ => h u)

end Kernel
end Slicing.Joint
end
end

@[expose] public section

/-! # Coupling the reserved signs to independent signs

Start from independent signs of means x. Project the centred vector off
the row space, discarding only the corrections on high-leverage indices
and truncating and recentering the others. This gives new means y close
to the initial sample. Round y with the rank law. The resulting signs
have the prescribed original means, uniformly bounded covariance, small
image energy and a quantitative coupling on every small sublist.

The construction is finite and does not use a continuous-time process.
It yields the part of §9, Lemma 3 before the independent refresh step,
with an absolute constant in the covariance bound. -/

noncomputable section
namespace Slicing.Joint
open Matrix Finset Independent
variable {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℝ}

private theorem shifted_image (x y : Fin n → ℝ) (D : ℝ) (K : Kernel A y D) :
    ∑ u, K.w u * (∑ j, (A *ᵥ (point u - x)) j ^ 2) ≤
      (144*D)^2 * (A.rank:ℝ) + ∑ j, (A *ᵥ (y - x)) j ^ 2 := by
  simp only [mul_sum,mulVec_apply]
  rw [sum_comm]
  simp_rw [K.shifted_sq x]
  rw [sum_add_distrib, sum_comm]
  apply add_le_add_left
  simpa only [mul_sum,mulVec_apply] using K.image

private theorem image_of_means (A : Matrix (Fin k) (Fin n) ℝ) (p : Projection A)
    (x : Fin n → ℝ) (y : Vertex n → Fin n → ℝ)
    {δ D ε : ℝ} (hd : 0 < δ) (hε : 0 ≤ ε)
    (ha : ∀ i, ∑ j, (A j i)^2 ≤ D^2)
    (hv : ∀ a : Fin n → ℝ, ∑ v, mass x v * (a ⬝ᵥ (y v - x))^2 ≤
        2 * ∑ i, (p.residual δ a i)^2 + 2 * ((∑ i, (a i)^2) * (n * ε))) :
    ∑ v, mass x v * (∑ j, (A *ᵥ (y v - x)) j ^ 2) ≤
      2 * D^2 * ((A.rank : ℝ)/δ + n^2 * ε) := by
  have row (j : Fin k) :
      ∑ v, mass x v * (A.row j ⬝ᵥ (y v - x))^2 ≤
        2 * (∑ i ∈ p.heavy δ, (A j i)^2) + 2 * ((∑ i, (A j i)^2) * (n * ε)) :=
    (hv _).trans (add_le_add (mul_le_mul_of_nonneg_left (p.residual_row δ j)
      (by norm_num)) le_rfl)
  have hsum (s : Finset (Fin n)) : ∑ j, ∑ i ∈ s, (A j i)^2 ≤ (s.card:ℝ) * D^2 := by
    rw [sum_comm]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := s) fun i _ => ha i
  have hh := (hsum (p.heavy δ)).trans (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ hd).mpr (p.count δ)) (sq_nonneg D))
  have hm := mul_le_mul_of_nonneg_right (hsum univ) (show 0 ≤ (n:ℝ)*ε by positivity)
  rw [card_univ,Fintype.card_fin] at hm
  simp only [mul_sum,mulVec_apply]
  rw [sum_comm]
  apply (sum_le_sum (s := univ) (fun j _ => row j)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_mul]
  linarith only [hh,hm]

/-- w v u is the conditional law of the final signing u given the
independent sample v. The mismatch estimate holds conditionally on v. -/
structure Coupling (A : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ) (η R : ℝ) where
  w : Vertex n → Vertex n → ℝ
  pos : ∀ v u, 0 ≤ w v u
  total : ∀ v, ∑ u, w v u = 1
  mean : ∀ i, ∑ v, mass x v * ∑ u, w v u * (point u i - x i) = 0
  close : ∀ v i, ∑ u, w v u * (if u i = v i then (0:ℝ) else 1) ≤ η
  variance : ∀ a : Fin n → ℝ, ∑ v, mass x v * ∑ u, w v u * (a ⬝ᵥ (point u - x))^2 ≤
    (144^2 + 10) * ∑ i, (a i)^2
  image : ∑ v, mass x v * ∑ u, w v u * (∑ j, (A *ᵥ (point u - x)) j ^ 2) ≤ R

theorem couple (A : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1/2) {D : ℝ} (hD : 0 < D) (ha : ∀ i, ∑ j, (A j i)^2 ≤ D^2)
    {η t δ : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) (ht : 2 ≤ t)
    (hd : 0 < δ) (htd : t^2 * δ ≤ 1/4)
    (he : ((n:ℝ)+1)^2 * tailError t η ≤ 1) :
    Nonempty (Coupling A x η ((144*D)^2 * (A.rank:ℝ) +
      2*D^2 * ((A.rank:ℝ)/δ + n^2 * tailError t η))) := by
  obtain ⟨p⟩ := projection A
  obtain ⟨y,hy,hclose,hmean,hvar⟩ := corrected_means p x hx hη hη' ht hd.le htd
  let K (v : Vertex n) := Classical.choice (kernel A (y v) (hy v) hD ha)
  have hpos (v) := nonneg (fun i => (hx i).trans (by norm_num : (1:ℝ)/2 ≤ 1)) v
  have hε : 0 ≤ tailError t η := by unfold tailError; positivity
  refine ⟨⟨fun v => (K v).w, fun v => (K v).pos, fun v => (K v).total, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    simp_rw [Kernel.shifted]
    exact hmean i
  · intro v i
    exact ((K v).mismatch v i).trans (by linarith only [hclose v i])
  · intro a
    let B := ∑ i, (a i)^2
    have hn : (n:ℝ) * tailError t η ≤ 1 := by
      apply le_trans _ he
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hε
    have hv : ∑ v, mass x v * (a ⬝ᵥ (y v - x))^2 ≤ 10 * B := by
      have hB : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
      have hB' := mul_le_of_le_one_right hB hn
      unfold B at hB' ⊢
      linarith only [hvar a,p.residual_bound δ a,hB']
    have hh (v) : ∑ u, (K v).w u * (a ⬝ᵥ (point u - x))^2 ≤
        144^2 * B + (a ⬝ᵥ (y v - x))^2 := by
      rw [(K v).shifted_sq x a]
      exact add_le_add_left ((K v).var a) _
    apply (sum_le_sum (s := univ) fun v _ => mul_le_mul_of_nonneg_left (hh v) (hpos v)).trans
    rw [add_mul]
    simp only [mul_add,sum_add_distrib,← sum_mul,Independent.total,one_mul]
    exact add_le_add le_rfl hv
  · have hm := image_of_means A p x y hd hε ha hvar
    apply (sum_le_sum (s := univ) fun v _ =>
      mul_le_mul_of_nonneg_left (shifted_image x (y v) D (K v)) (hpos v)).trans
    simp only [mul_add,sum_add_distrib,← sum_mul,Independent.total,one_mul]
    rw [mul_add] at hm
    exact add_le_add le_rfl hm

open Real

/-- For any tolerance η in (0,1], the image bound is
O(D² (1 + rank(A) log²(n+2)/η²)). -/
theorem couple_any (A : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1/2) {D : ℝ} (hD : 0 < D) (ha : ∀ i, ∑ j, (A j i)^2 ≤ D^2)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    let t := 8 * (8 + 2 * log (n+1)) / η
    Nonempty (Coupling A x η ((144*D)^2 * (A.rank:ℝ) +
      2*D^2 * (4*t^2 * (A.rank:ℝ) + 1))) := by
  let t := 8 * (8 + 2 * log (n+1)) / η
  let δ := 1 / (4*t^2)
  have hn : 0 < (n:ℝ) + 1 := by positivity
  have ht : 2 ≤ t := by
    apply (le_div_iff₀ hη).mpr
    linarith only [log_nonneg (show 1 ≤ (n:ℝ)+1 by simp), hη']
  have ht' : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hd : 0 < δ := by unfold δ; positivity
  have htd : t^2 * δ ≤ 1/4 := by
    unfold δ
    field_simp
    norm_num
  have he : ((n:ℝ)+1)^2 * tailError t η ≤ 1 := by
    have eq : 1/4 - t * (η/4) / 2 = -(31/4) - 2 * log (n+1) := by
      unfold t
      field_simp
      ring
    have hh : 8 ≤ exp (31/4) := by linarith only [add_one_le_exp (31/4)]
    rw [tailError,eq,exp_sub,exp_neg,two_mul, exp_add, exp_log hn]
    field_simp
    exact hh
  obtain ⟨C⟩ := couple A x hx hD ha hη.le hη' ht hd htd he
  refine ⟨⟨C.w,C.pos,C.total,C.mean,C.close,C.variance,C.image.trans ?_⟩⟩
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*D^2)
  refine add_le_add (le_of_eq ?_) ?_
  · change (A.rank:ℝ) / δ = 4*t^2 * A.rank
    unfold δ
    rw [one_div, div_inv_eq_mul,mul_comm]
  · exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg n) (le_add_of_nonneg_right zero_le_one) 2)
      (by unfold tailError; positivity)).trans he

namespace Coupling
variable {x : Fin n → ℝ} {η R : ℝ} (K : Coupling A x η R)

/-- Agreement on a sublist holds conditionally, hence also for lists
chosen as a function of the independent sample. -/
theorem sublist (v : Vertex n) (s : Finset (Fin n)) :
    ∑ u, K.w v u * (if ∀ i ∈ s, u i = v i then (0:ℝ) else 1) ≤ s.card * η := by
  let f (u : Vertex n) (i) := if u i = v i then (0:ℝ) else 1
  have hp (u i) : 0 ≤ f u i := by unfold f; split <;> norm_num
  have h (u : Vertex n) :
      (if ∀ i ∈ s, u i = v i then (0:ℝ) else 1) ≤ ∑ i ∈ s, f u i := by
    split
    · exact sum_nonneg fun i _ => hp u i
    next he =>
      push Not at he
      obtain ⟨i,hi,hh⟩ := he
      exact (show 1 = f u i by simp [f,hh]).trans_le (single_le_sum
        (f := f u) (fun j _ => hp u j) hi)
  apply (sum_le_sum (s := univ) fun u _ => mul_le_mul_of_nonneg_left (h u) (K.pos v u)).trans
  simp only [mul_sum]
  rw [sum_comm]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := s) fun i _ => K.close v i

end Coupling
end Slicing.Joint
end
end

@[expose] public section

/-! # The refreshed law for the reserved signs in §9
Keep a single distribution across all subsequent interval tests.
The two properties used for concentration are its behaviour on sublists
and its conditional product structure after the refresh. -/

noncomputable section
namespace Slicing.Joint
open Finset Matrix Independent
variable {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℝ}
variable {x : Fin n → ℝ} {η R ρ : ℝ}

def energy (a : Fin n → ℝ) (d : ℝ) := ∑ i, (cap d (a i))^2

def hit (a : Fin n → ℝ) (b d : ℝ) (v : Vertex n) :=
  if |score a b (point v)| < d then (1:ℝ) else 0

structure Reserved (A : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ) (η ρ R : ℝ) where
  law : Vertex n → ℝ
  pos : ∀ u, 0 ≤ law u
  total : ∑ u, law u = 1
  mean : ∀ i, ∑ u, law u * (point u i - x i) = 0
  var : ∀ a : Fin n → ℝ, ∑ u, law u * (a ⬝ᵥ (point u - x))^2 ≤
    20750 * ∑ i, (a i)^2
  image : ∑ u, law u * (∑ j, (A *ᵥ (point u - x)) j ^ 2) ≤ R
  near : ∀ (s : Finset (Fin n)) (F : Vertex n → ℝ), Local s F → (∀ v, 0 ≤ F v ∧ F v ≤ 1) →
    ∑ u, law u * F u ≤ (∑ u, mass x u * F u) + (s.card:ℝ) * η
  small : ∀ (a : Fin n → ℝ) (b d : ℝ), 0 < d →
    (∑ u, law u * hit a b d u)^2 * (ρ * energy a d) ≤ 32 * d^2

namespace Coupling
variable (K : Coupling A x η R)

def refresh (ρ : ℝ) (w : Vertex n) :=
  ∑ v, mass x v * ∑ u, K.w v u * mass (shift x ρ u) w

def avg (F : Vertex n → ℝ) := ∑ v, mass x v * ∑ u, K.w v u * F u

theorem avg_mono (hx : ∀ i, |x i| ≤ 1/2) {F G : Vertex n → ℝ} (h : ∀ u, F u ≤ G u) :
    K.avg F ≤ K.avg G := by
  have hm := nonneg (fun i => (hx i).trans (by norm_num : (1:ℝ)/2 ≤ 1))
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (K.pos v u)) (hm v)

theorem avg_const (c : ℝ) : K.avg (fun _ => c) = c := by
  simp only [avg,← sum_mul,K.total,Independent.total,one_mul]

theorem avg_add (F G : Vertex n → ℝ) :
    K.avg (fun u => F u + G u) = K.avg F + K.avg G := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_scalar (c : ℝ) (F : Vertex n → ℝ) :
    K.avg (fun u => c * F u) = c * K.avg F := by
  simp only [avg,mul_left_comm (K.w _ _) c,mul_left_comm (mass x _) c,← mul_sum]

theorem refresh_eval (ρ : ℝ) (F : Vertex n → ℝ) :
    ∑ w, K.refresh ρ w * F w =
    K.avg (fun u => ∑ w, mass (shift x ρ u) w * F w) := by
  simp only [refresh,avg,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  exact sum_comm

theorem refresh_near (hx : ∀ i, |x i| ≤ 1/2) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (s : Finset (Fin n)) (F : Vertex n → ℝ) (hf : Local s F) (hb : ∀ u, 0 ≤ F u ∧ F u ≤ 1) :
    ∑ w, K.refresh ρ w * F w ≤ (∑ w, mass x w * F w) + (s.card:ℝ) * η := by
  let f (u) := ∑ w, mass (shift x ρ u) w * F w
  have hm := nonneg (fun i => (hx i).trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have h (u) := nonneg (fun i => (update_bound hx hr hr' u i).1)
  have hi (u v : Vertex n) : f u ≤ f v + (if ∀ i ∈ s, u i = v i then (0:ℝ) else 1) := by
    split
    next hh =>
      rw [add_zero]
      exact (local_eq hf _ _ (fun i h => by simp [shift,point,hh i h])).le
    next =>
      have hv : 0 ≤ f v := sum_nonneg fun w _ => mul_nonneg (h v w) (hb w).1
      have hu : f u ≤ 1 := (sum_le_sum (s := univ) fun w _ =>
        mul_le_of_le_one_right (h u w) (hb w).2).trans_eq (Independent.total _)
      exact hu.trans (le_add_of_nonneg_left hv)
  have hh (v) : ∑ u, K.w v u * f u ≤ f v + (s.card:ℝ) * η := by
    apply (sum_le_sum (s := univ) fun u _ => mul_le_mul_of_nonneg_left (hi u v) (K.pos v u)).trans
    rw [show ∑ u, K.w v u * (f v + (if ∀ i ∈ s, u i = v i then (0:ℝ) else 1)) =
      (∑ u, K.w v u) * f v + ∑ u, K.w v u * (if ∀ i ∈ s, u i = v i then (0:ℝ) else 1) by
        simp only [sum_mul,mul_add,sum_add_distrib],K.total,one_mul]
    exact add_le_add le_rfl (K.sublist v s)
  rw [K.refresh_eval]
  apply (sum_le_sum (s := univ) fun v _ => mul_le_mul_of_nonneg_left (hh v) (hm v)).trans
  simp only [mul_add,sum_add_distrib,← sum_mul,Independent.total,one_mul,f,stationary_obs]
  exact le_rfl

theorem refresh_small (hx : ∀ i, |x i| ≤ 1/2) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (a : Fin n → ℝ) (b d : ℝ) (hd : 0 < d) :
    (∑ w, K.refresh ρ w * hit a b d w)^2 * (ρ * energy a d) ≤ 32*d^2 := by
  let f (u) := probInterval (shift x ρ u) a b d
  have hpos (u) : 0 ≤ f u := sum_nonneg fun v _ =>
    mul_nonneg (nonneg (fun i => (update_bound hx hr hr' u i).1) v) (by split <;> norm_num)
  obtain ⟨v,_,hv⟩ := exists_max_image univ f univ_nonempty
  have hlow : 0 ≤ K.avg f := by
    rw [← K.avg_const 0]
    exact K.avg_mono hx hpos
  have hhi : K.avg f ≤ f v := (K.avg_mono hx (G := fun _ => f v)
    (fun u => hv u (mem_univ _))).trans_eq (K.avg_const _)
  have h := interval (fun i => (update_bound hx hr hr' v i).1) a b hd
  have he : ρ * energy a d ≤
      2 * ∑ i, (cap d (a i))^2 * (1-(shift x ρ v i)^2) := by
    unfold energy
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (update_bound hx hr hr' v i).2.1
      (sq_nonneg (cap d (a i)))]
  rw [K.refresh_eval]
  change (K.avg f)^2 * _ ≤ _
  have h0 : 0 ≤ ρ * energy a d := mul_nonneg hr (sum_nonneg fun _ _ => sq_nonneg _)
  apply (mul_le_mul (pow_le_pow_left₀ hlow hhi 2) he h0 (sq_nonneg _)).trans
  unfold f
  linarith only [h]

theorem reserved (hx : ∀ i, |x i| ≤ 1/2) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    {D : ℝ} (ha : ∀ i, ∑ j, (A j i)^2 ≤ D^2) (K : Coupling A x η R) :
    Nonempty (Reserved A x η ρ (R + 4*ρ*n*D^2)) := by
  have hm := nonneg (fun i => (hx i).trans (by norm_num : (1:ℝ)/2 ≤ 1))
  refine ⟨⟨K.refresh ρ,?_,?_,?_,?_,?_, K.refresh_near hx hr hr',K.refresh_small hx hr hr'⟩⟩
  · intro w
    exact sum_nonneg fun v _ => mul_nonneg (hm v) (sum_nonneg fun u _ =>
      mul_nonneg (K.pos v u) (nonneg (fun i => (update_bound hx hr hr' u i).1) w))
  · simpa only [mul_one,Independent.total,K.avg_const] using K.refresh_eval ρ (fun _ => 1)
  · intro i
    rw [K.refresh_eval]
    simp_rw [refreshed_mean]
    rw [K.avg_scalar]
    exact mul_eq_zero_of_right _ (K.mean i)
  · intro a
    rw [K.refresh_eval]
    apply (K.avg_mono hx (fun u => refreshed_variance hx hr hr' u a)).trans
    rw [K.avg_add,K.avg_const]
    have h : K.avg (fun u => (a ⬝ᵥ (point u - x))^2) ≤ (144^2+10) * ∑ i, (a i)^2 :=
      K.variance a
    linarith only [h,mul_le_mul_of_nonneg_right hr' (sum_nonneg (s := univ)
        (fun i _ => sq_nonneg (a i)))]
  · have hrow (u) : ∑ w, mass (shift x ρ u) w * (∑ j, (A *ᵥ (point w - x)) j ^ 2) ≤
        (∑ j, (A *ᵥ (point u - x)) j ^ 2) + 4*ρ*n*D^2 := by
      simp only [mul_sum,mulVec_apply]
      rw [sum_comm]
      apply (sum_le_sum (s := univ) fun j _ =>
        refreshed_variance hx hr hr' u (A.row j)).trans
      rw [sum_add_distrib,← mul_sum,sum_comm (f := fun j i => (A.row j i)^2),mul_assoc (4*ρ)]
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4*ρ)
      simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,row_apply] using
        sum_le_sum (s := univ) fun i _ => ha i
    rw [K.refresh_eval]
    apply (K.avg_mono hx hrow).trans
    rw [K.avg_add,K.avg_const]
    exact add_le_add K.image le_rfl

end Coupling
end Slicing.Joint
end
end

@[expose] public section

/-! # A single finite small-ball estimate for the law of §9, Lemma 3

The effective squared mass at scale d is the sum of min(d²,aᵢ²).
A sublist of ℓ large coefficients contributes at least ℓd². A sublist
of coefficients of absolute value at most d contributes its squared norm.
The same law works for every interval, every coefficient vector and every d.
-/

noncomputable section
namespace Slicing.Joint
open Matrix Finset Independent
variable {n k : ℕ} {A : Matrix (Fin k) (Fin n) ℝ}
variable {x : Fin n → ℝ} {η ρ R : ℝ}

theorem cap_sq {d : ℝ} (hd : 0 < d) (z : ℝ) :
    (cap d z)^2 = min (d^2) (z^2) := by
  by_cases h : |z| ≤ d
  · obtain ⟨h₁,h₂⟩ := abs_le.mp h
    rw [cap, min_eq_right h₂,max_eq_right h₁,min_eq_right]
    exact sq_le_sq.mpr (h.trans (le_abs_self _))
  rw [min_eq_left (sq_le_sq.mpr ((abs_of_pos hd).le.trans (le_of_not_ge h)))]
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz] at h
    rw [cap,min_eq_left (le_of_not_ge h),max_eq_right (by linarith)]
  · rw [abs_of_nonpos hz] at h
    rw [cap,min_eq_right (by linarith),max_eq_left (by linarith),neg_sq]

private theorem prod_sparse (hx : ∀ i, |x i| ≤ 1/2) (a : Fin n → ℝ) (b : ℝ)
    {d H : ℝ} (hd : 0 < d) (hH : 0 ≤ H) (h : d^2 ≤ 2*H^2 * energy a d) :
    probInterval x a b d ≤ 8*H := by
  have hv (i) : 1/2 ≤ 1 - (x i)^2 := by
    have he : (x i)^2 ≤ (1/2 : ℝ)^2 :=
      sq_le_sq.mpr ((hx i).trans (le_abs_self _))
    linarith
  have hu : energy a d ≤ 2 * ∑ i, (cap d (a i))^2 * (1 - (x i)^2) := by
    unfold energy
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      linarith only [mul_le_mul_of_nonneg_left (hv i) (sq_nonneg (cap d (a i)))]
  have hm := interval (fun i => (hx i).trans (by norm_num : (1:ℝ)/2 ≤ 1)) a b hd
  let p := probInterval x a b d
  have hh : p^2 * energy a d ≤ 32*d^2 := by
    unfold p
    linarith only [hm,mul_le_mul_of_nonneg_left hu (sq_nonneg (probInterval x a b d))]
  have h1 : p^2 * d^2 ≤ (8*H)^2 * d^2 := by
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg p),
      mul_le_mul_of_nonneg_left hh (sq_nonneg H)]
  have h2 := le_of_mul_le_mul_right h1 (sq_pos_of_pos hd)
  exact (le_abs_self p).trans (abs_le_of_sq_le_sq h2 (by positivity))

namespace Reserved
variable (W : Reserved A x η ρ R)

theorem sparse (hx : ∀ i, |x i| ≤ 1/2) (a : Fin n → ℝ) (b : ℝ)
    (s : Finset (Fin n)) (hs : ∀ i ∉ s, a i = 0)
    {d H : ℝ} (hd : 0 < d) (hH : 0 ≤ H) (h : d^2 ≤ 2*H^2 * energy a d) :
    ∑ v, W.law v * hit a b d v ≤ 8*H + (s.card:ℝ)*η := by
  have hf : Local s (hit a b d) := by
    intro u v huv
    have he : score a b (point u) = score a b (point v) := by
      unfold score
      refine congrArg (fun r => r - b) (sum_congr rfl fun i _ => ?_)
      by_cases hi : i ∈ s
      · simp [point,huv i hi]
      · simp [hs i hi]
    simp [hit,he]
  have hb (v) : 0 ≤ hit a b d v ∧ hit a b d v ≤ 1 := by
    unfold hit
    split <;> norm_num
  exact (W.near s _ hf hb).trans (add_le_add (prod_sparse hx a b hd hH h) le_rfl)

private theorem dense (a : Fin n → ℝ) (b : ℝ) {r q J : ℝ} (hr : 0 < r)
    (hρ : 0 ≤ ρ) (hJ : 0 ≤ J) (hjq : 1 ≤ J^2 * ρ * q)
    (h : q*r^2 ≤ energy a r) :
    ∑ v, W.law v * hit a b r v ≤ 6*J := by
  let p := ∑ v, W.law v * hit a b r v
  have hx : r^2 ≤ J^2 * (ρ * energy a r) := by
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg J) hρ),
      mul_le_mul_of_nonneg_right hjq (sq_nonneg r)]
  have hh : p^2 * r^2 ≤ (6*J)^2 * r^2 := by
    have hm : p^2 * (ρ * energy a r) ≤ 32*r^2 := W.small a b r hr
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg p),
      mul_le_mul_of_nonneg_left hm (sq_nonneg J),sq_nonneg (r*J)]
  exact (le_abs_self p).trans (abs_le_of_sq_le_sq
    (le_of_mul_le_mul_right hh (sq_pos_of_pos hr)) (by positivity))

/-- A finite interpolation between the estimate from the independent
refresh and the estimate from agreement on a short sublist. -/
theorem small_ball (hx : ∀ i, |x i| ≤ 1/2) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (a : Fin n → ℝ) (b : ℝ) {r d q H J θ : ℝ} (hr : 0 < r) (hrd : 2*r ≤ d)
    (hq : 0 ≤ q) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2) (hqd : q*r^2 ≤ θ*d^2)
    (hJ : 0 ≤ J) (hjq : 1 ≤ J^2 * ρ * q)
    (hH : 0 ≤ H) (hH' : H ≤ 1) (hHmass : d^2 ≤ H^2 * energy a d) :
    ∑ v, W.law v * hit a b r v ≤ 8*H + 6*J + q*η + 83000*θ := by
  have hd : 0 < d := by linarith
  rcases le_total (q*r^2) (energy a r) with big|little
  · apply (W.dense a b hr hρ hJ hjq big).trans
    linarith only [hH,hθ,mul_nonneg hq hη]
  let s := univ.filter fun i => r ≤ |a i|
  let c := fun i => if i ∈ s then a i else 0
  let z := a - c
  have hs : (s.card:ℝ) ≤ q := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    calc
      _ = ∑ _i ∈ s, r^2 := by simp
      _ ≤ ∑ i ∈ s, (cap r (a i))^2 := by
        refine sum_le_sum fun i hi => ?_
        rw [cap_sq hr]
        exact le_min le_rfl (sq_le_sq.mpr ((abs_of_pos hr).le.trans (mem_filter.mp hi).2))
      _ ≤ energy a r := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := little
  have hz : ∑ i, (z i)^2 ≤ θ*d^2 := by
    apply le_trans _ (little.trans hqd)
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ s
    · simp [z,c,hi,sq_nonneg]
    · have hu : |a i| < r := by simpa [s] using hi
      rw [cap_sq hr, min_eq_right (sq_le_sq.mpr (hu.le.trans (le_abs_self r)))]
      simp [z,c,hi]
  have hm : energy a d ≤ energy c d + ∑ i, (z i)^2 := by
    unfold energy
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ s
    · simp [c,z,hi]
    · simp only [cap_sq hd, z, c, Pi.sub_apply, hi, ite_false, sub_zero]
      exact le_add_of_nonneg_of_le (le_min (sq_nonneg _) (sq_nonneg _)) (min_le_right _ _)
  have hce : d^2 ≤ 2 * H^2 * energy c d := by
    have h1 := mul_le_mul_of_nonneg_left hz (sq_nonneg H)
    have h2 := mul_le_of_le_one_left (mul_nonneg hθ (sq_nonneg d)) (pow_le_one₀ (n := 2) hH hH')
    linarith only [hHmass,h1,h2,mul_le_mul_of_nonneg_right hθ' (sq_nonneg d),
      mul_le_mul_of_nonneg_left hm (sq_nonneg H)]
  let b' := b - z ⬝ᵥ x
  have hc := W.sparse hx c b' s (fun i hi => by simp [c,hi]) hd hH hce
  let T (v : Vertex n) := z ⬝ᵥ (point v - x)
  have hh (v) : d^2 * hit a b r v ≤ d^2 * hit c b' d v + 4 * (T v)^2 := by
    have he : score a b (point v) = score c b' (point v) + T v := by
      change a ⬝ᵥ point v - b = c ⬝ᵥ point v - (b - z ⬝ᵥ x) + z ⬝ᵥ (point v - x)
      unfold z
      rw [dotProduct_sub,sub_dotProduct,sub_dotProduct]
      ring
    unfold hit
    split
    next ha =>
      split
      · linarith only [sq_nonneg (T v)]
      next hb =>
        have hu := abs_sub (score a b (point v)) (T v)
        rw [show score a b (point v) - T v = score c b' (point v) by linarith only [he]] at hu
        have hl : d ≤ 2*|T v| := by linarith only [hu,ha,hb,hrd]
        have he' := pow_le_pow_left₀ hd.le hl 2
        rw [mul_pow,sq_abs] at he'
        linarith only [he']
    next => split <;> linarith only [sq_nonneg d,sq_nonneg (T v)]
  have he (v) : d^2 * (W.law v * hit a b r v) ≤
      d^2 * (W.law v * hit c b' d v) + 4 * (W.law v * (T v)^2) := by
    linarith only [mul_le_mul_of_nonneg_left (hh v) (W.pos v)]
  have hf := sum_le_sum (s := univ) fun v _ => he v
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hf
  have hv : ∑ v, W.law v * (T v)^2 ≤ 20750 * (θ*d^2) :=
    (W.var z).trans (mul_le_mul_of_nonneg_left hz (by norm_num))
  have hh' := hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs hη))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  linarith only [hf,hv,mul_le_mul_of_nonneg_left hh' (sq_nonneg d),
    mul_nonneg (sq_nonneg d) hJ]

end Reserved
end Slicing.Joint
end
end

@[expose] public section

/-! # Orthogonal projectors for §8

The high-dimensional packing step can be done by maximizing a linear
functional over orthogonal projectors. A one-dimensional extension changes
the trace by exactly one and preserves all earlier directions. -/
noncomputable section
namespace Slicing.Manuscript.Fall
open Finset Matrix Slicing.Frame

variable {n k : ℕ} {P : Cov n} {z : Fin n → ℝ}

structure Projector (P : Cov n) : Prop where
  symm : Pᵀ = P
  idem : P*P = P

theorem norm_nn (z : Fin n → ℝ) : 0 ≤ z ⬝ᵥ z := sum_nonneg fun _ _ => mul_self_nonneg _

theorem norm_pos (hz : z ≠ 0) : 0 < z ⬝ᵥ z := by
  have h : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i,hi⟩ := h
  exact (mul_self_pos.mpr hi).trans_le
    (single_le_sum (f:=fun j => z j * z j) (fun _ _ => mul_self_nonneg _) (mem_univ i))

namespace Projector

theorem zero : Projector (0 : Cov n) := ⟨by simp, by simp⟩

variable (h : Projector P)

include h

theorem psd : P.PosSemidef := by
  have hh := posSemidef_conjTranspose_mul_self P
  rwa [conjTranspose_eq_transpose_of_trivial,h.symm,h.idem] at hh

theorem complement : Projector (1-P) := by
  constructor
  · rw [transpose_sub,h.symm,transpose_one]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,h.idem,sub_self,sub_zero]

theorem quad_eq (z : Fin n → ℝ) : quad P z = (P *ᵥ z) ⬝ᵥ (P *ᵥ z) := by
  nth_rw 3 [← h.symm]
  rw [dotProduct_transpose_mulVec,mulVec_mulVec,h.idem]
  rfl

theorem quad_le (z : Fin n → ℝ) : quad P z ≤ z ⬝ᵥ z := by
  have hn := quad_nn h.complement.psd z
  rw [quad,sub_mulVec,one_mulVec,dotProduct_sub] at hn
  exact sub_nonneg.mp hn

theorem contraction (z : Fin n → ℝ) : (P *ᵥ z) ⬝ᵥ (P *ᵥ z) ≤ z ⬝ᵥ z :=
  (h.quad_eq z).symm.trans_le (h.quad_le _)

theorem diag (i : Fin n) : P i i ≤ 1 := by
  simpa [quad] using h.quad_le (Pi.single i 1)

theorem rank_eq : (P.rank:ℝ) = P.trace := by
  classical
  have hh := h.psd.isHermitian
  let E := hh.eigenvectorUnitary
  let O : Cov n := E
  let t := hh.eigenvalues
  have ho : Oᵀ * O = 1 := by
    simpa only [O,Unitary.coe_star,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self E
  have hg : P = O * diagonal t * Oᵀ := by
    simpa [O,E,t,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hh.spectral_theorem
  have he : diagonal t * diagonal t = diagonal t := by
    have ht : Oᵀ * P * O = diagonal t := by
      rw [hg,← Matrix.mul_assoc,← Matrix.mul_assoc,ho,Matrix.one_mul,Matrix.mul_assoc,ho,Matrix.mul_one]
    have hu : Oᵀ * (P * P) * O = diagonal t := by rw [h.idem,ht]
    have hpo : P * O = O * diagonal t := by
      rw [hg, Matrix.mul_assoc _ Oᵀ O,ho, Matrix.mul_one]
    rw [Matrix.mul_assoc,Matrix.mul_assoc P P O,hpo,← Matrix.mul_assoc P O,
      ← Matrix.mul_assoc Oᵀ,← Matrix.mul_assoc,ht] at hu
    exact hu
  have he' (i) : t i = if t i ≠ 0 then 1 else 0 := by
    have hi := congrArg (fun M : Cov n => M i i) he
    simp only [diagonal_mul_diagonal,diagonal_apply_eq] at hi
    by_cases hti : t i = 0
    · simp [hti]
    · rw [ite_eq_left hti]
      exact mul_left_cancel₀ hti (hi.trans (mul_one _).symm)
  rw [hh.rank_eq_card_non_zero_eigs,Fintype.card_subtype,hh.trace_eq_sum_eigenvalues]
  change ((univ.filter (fun i => t i ≠ 0)).card : ℝ) = ∑ i, t i
  rw [← sum_boole]
  exact sum_congr rfl fun i _ => (he' i).symm

theorem add_dir (hz : P *ᵥ z = 0) (h0 : z ≠ 0) :
    Projector (P + (z ⬝ᵥ z)⁻¹ • vecMulVec z z) := by
  have he : z ᵥ* P = 0 := by rw [← mulVec_transpose,h.symm,hz]
  have hp := norm_pos h0
  constructor
  · rw [transpose_add,transpose_smul,transpose_vecMulVec,h.symm]
  · rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,h.idem,Matrix.mul_smul,
      smul_mul_assoc,smul_mul_assoc,Matrix.mul_smul,
      mul_vecMulVec,hz,zero_vecMulVec,vecMulVec_mul,he,vecMulVec_zero,
      vecMulVec_mul_vecMulVec,vecMulVec_smul,smul_smul,smul_smul, mul_assoc,inv_mul_cancel₀ hp.ne',
      mul_one,smul_zero,add_zero,zero_add]

end Projector

theorem compact_projectors : IsCompact {P : Cov n | Projector P} := by
  have hclosed : IsClosed {P : Cov n | Projector P} := by
    have he : {P : Cov n | Projector P} =
        {P | Pᵀ = P} ∩ {P | P * P = P} := by
      ext P
      exact ⟨fun h => ⟨h.symm,h.idem⟩,fun h => ⟨h.1,h.2⟩⟩
    rw [he]
    exact (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
      (isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_id)
  exact (compact_feasible (fun _ => 1)).of_isClosed_subset hclosed
    (fun _ h => ⟨Projector.psd h,Projector.diag h⟩)

theorem scaled_projector (h : Projector P) {c : ℝ} (hc : 0 ≤ c) :
    (c • P).PosSemidef ∧ ∀ v, quad (c • P) v ≤ c * (v ⬝ᵥ v) := by
  refine ⟨h.psd.smul hc,fun v => ?_⟩
  simpa only [quad,smul_mulVec,dotProduct_smul,smul_eq_mul] using
    mul_le_mul_of_nonneg_left (h.quad_le v) hc

/-- A trace estimate against all projectors bounds the restricted frame
on the complement of a single low-rank projector. -/
theorem pack_projector (u : Fin k → Fin n → ℝ) (R : Finset (Fin k))
    {B ω l : ℝ} (hl : 0 < l)
    (hb : ∀ P : Cov n, Projector P → (∑ j ∈ R, quad P (u j)) ≤ B + ω * P.trace) :
    ∃ P : Cov n, Projector P ∧ (P.rank:ℝ) ≤ B/l ∧
      ∀ z : Fin n → ℝ, P *ᵥ z = 0 → (∑ j ∈ R, (u j ⬝ᵥ z)^2) ≤ (ω+l) * (z ⬝ᵥ z) := by
  let f (P : Cov n) := (∑ j ∈ R, quad P (u j)) - (ω+l)*P.trace
  have hf : Continuous f := by
    unfold f quad
    exact Continuous.sub (continuous_finsetSum _ fun _ _ =>
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
      (continuous_const.mul continuous_id.matrix_trace)
  obtain ⟨P,hP,hmax⟩ := compact_projectors.exists_isMaxOn ⟨0,Projector.zero⟩ hf.continuousOn
  change Projector P at hP
  refine ⟨P,hP,?_,fun z hz => ?_⟩
  · have h : f 0 ≤ f P := hmax Projector.zero
    simp only [f,quad,zero_mulVec,dotProduct_zero,sum_const_zero,trace_zero,mul_zero,sub_zero] at h
    rw [hP.rank_eq,le_div_iff₀ hl]
    unfold quad at hb
    linarith only [h,hb P hP]
  · by_cases h0 : z = 0
    · simp [h0]
    have hn := norm_pos h0
    have he : f (P + (z ⬝ᵥ z)⁻¹ • vecMulVec z z) ≤ f P := hmax (hP.add_dir hz h0)
    have hq (v : Fin n → ℝ) : quad (P + (z ⬝ᵥ z)⁻¹ • vecMulVec z z) v =
        quad P v + (z ⬝ᵥ z)⁻¹ * (v ⬝ᵥ z)^2 := by
      rw [← outer_quad]
      simp only [quad,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
    simp only [f,hq,sum_add_distrib,← mul_sum,trace_add,trace_smul,trace_vecMulVec,
      smul_eq_mul,inv_mul_cancel₀ hn.ne'] at he
    rw [mul_comm, ← inv_mul_le_iff₀ hn]
    linarith only [he]

end Slicing.Manuscript.Fall
end
end

@[expose] public section

/-! # Packing rows of falling scores, §8 (43) to (51)

Use a log optimizer on the operator interval. A second maximization, now
linear over orthogonal projectors, replaces the minimax and singular-value
steps. Both choices are independent of the eventual column to be tested. -/
noncomputable section
namespace Slicing.Manuscript.Fall
open Finset Matrix Slicing.Frame

variable {n k : ℕ} {u : Fin k → Fin n → ℝ} {B ω c : ℝ} {S T : Cov n}

def capped (c : ℝ) (S : Cov n) := S.PosSemidef ∧ ∀ z, quad S z ≤ c * (z ⬝ᵥ z)

/-- A single scale in (43), expressed using S = XXᵀ. -/
def Gain (u : Fin k → Fin n → ℝ) (c B ω : ℝ) :=
  ∀ S : Cov n, capped c S →
    (∑ j, Real.log (1 + quad S (u j))) ≤ B + ω * S.trace

theorem capped.zero (hc : 0 ≤ c) : capped c (0 : Cov n) := by
  refine ⟨PosSemidef.zero,fun z => ?_⟩
  simpa only [quad,zero_mulVec,dotProduct_zero] using mul_nonneg hc (norm_nn z)

theorem capped.seg (hs : capped c S) (ht : capped c T)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : capped c ((1-r) • S + r • T) := by
  refine ⟨(hs.1.smul (sub_nonneg.mpr hr')).add (ht.1.smul hr),fun z => ?_⟩
  simp only [quad,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hs.2 z) (sub_nonneg.mpr hr')
  have h2 := mul_le_mul_of_nonneg_left (ht.2 z) hr
  unfold quad at h1 h2
  linarith only [h1,h2]

theorem compact_capped (n : ℕ) (c : ℝ) : IsCompact {S : Cov n | capped c S} := by
  let d : Fin n → ℝ := fun _ => c
  have he : {S : Cov n | capped c S} = {S | feasible d S} ∩
      {S | ∀ z, quad S z ≤ c * (z ⬝ᵥ z)} := by
    ext S
    refine ⟨fun h => ⟨⟨h.1,fun i => ?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    simpa [quad,d] using h.2 (Pi.single i 1)
  rw [he,Set.ofPred_forall]
  apply (compact_feasible d).inter_right
  exact isClosed_iInter fun _ => isClosed_le
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)) continuous_const

theorem Gain.regularize (h : Gain u c B ω) (hc : 0 ≤ c) (hw : 0 ≤ ω) :
    ∃ S : Cov n, capped c S ∧ pairing u (fun _ => 1) S S ≤ 2*B ∧
      ∀ T : Cov n, capped c T → pairing u (fun _ => 1) S T ≤ B + 2*ω*T.trace := by
  let a : Fin k → ℝ := fun _ => 1
  have ha (j) : 0 < a j := zero_lt_one
  have hf : ContinuousOn (objective u a (2*ω)) {S : Cov n | capped c S} := by
    unfold objective
    refine ContinuousOn.sub (continuousOn_finsetSum _ fun j _ =>
      ContinuousOn.log (Continuous.continuousOn ?_) ?_)
      (Continuous.continuousOn (continuous_const.mul continuous_id.matrix_trace))
    · exact continuous_const.add (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
    · intro S hs
      exact (add_pos_of_pos_of_nonneg (ha j) (quad_nn hs.1 _)).ne'
  obtain ⟨S,hs,hmax⟩ := (compact_capped n c).exists_isMaxOn ⟨0,capped.zero hc⟩ hf
  change capped c S at hs
  have hgain : logGain u a S ≤ B + ω*S.trace := by
    simpa only [logGain,a,div_one] using h S hs
  have h₀ : 0 ≤ logGain u a S - 2*ω*S.trace := by
    rw [logGain_eq ha hs.1]
    exact sub_nonneg.mpr (hmax (capped.zero hc))
  have hp := pairing_le_logGain ha hs.1 u
  refine ⟨S,hs,by linarith only [hp,hgain,h₀],fun T ht => ?_⟩
  have hsupp := support_segment (u:=u) (ω:=2*ω) ha hs.1 (T:=T)
    (fun _ hr hr' => hmax (hs.seg ht hr hr'))
  change pairing u a S T ≤ _
  linarith only [hsupp,hp,hgain,mul_nonneg hw hs.1.trace_nonneg]

theorem Gain.pack (h : Gain u c B ω) (hc : 0 < c) (hw : 0 < ω) :
    ∃ (I : Finset (Fin k)) (P : Cov n), (I.card:ℝ) ≤ 4*B ∧ Projector P ∧
      (P.rank:ℝ) ≤ B/(c*ω) ∧ ∀ z : Fin n → ℝ, P *ᵥ z = 0 →
        (∑ j ∈ univ \ I, (u j ⬝ᵥ z)^2) ≤ 6*ω * (z ⬝ᵥ z) := by
  obtain ⟨S,hs,hp,hlin⟩ := h.regularize hc.le hw.le
  let I := univ.filter (fun j => 1 < quad S (u j))
  let r (j) := 1 + quad S (u j)
  have hr (j) : 0 < r j := add_pos_of_pos_of_nonneg zero_lt_one (quad_nn hs.1 _)
  have hI : (I.card:ℝ) ≤ 4*B := by
    calc
      _ = ∑ _j ∈ I, (1:ℝ) := by simp
      _ ≤ ∑ j ∈ I, 2 * (quad S (u j) / r j) := by
        apply sum_le_sum
        intro j hj
        rw [← mul_div_assoc, le_div_iff₀ (hr j)]
        unfold r
        linarith only [(mem_filter.mp hj).2]
      _ ≤ ∑ j, 2 * (quad S (u j) / r j) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
          mul_nonneg (by norm_num) (div_nonneg (quad_nn hs.1 _) (hr j).le)
      _ = 2 * pairing u (fun _ => 1) S S := by rw [pairing,mul_sum]
      _ ≤ 4*B := by linarith only [hp]
  have hq (P : Cov n) (hP : Projector P) :
      (∑ j ∈ univ \ I, quad P (u j)) ≤ 2*B/c + 4*ω*P.trace := by
    have htr := hlin (c • P) (scaled_projector hP hc.le)
    rw [pairing_smul,trace_smul,smul_eq_mul] at htr
    have hfull : (∑ j ∈ univ \ I, quad P (u j)) ≤ 2 * pairing u (fun _ => 1) S P := by
      rw [pairing,mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t:=I))
        (fun j _ _ => mul_nonneg (by norm_num) (div_nonneg (quad_nn hP.psd _) (hr j).le)))
      apply sum_le_sum
      intro j hj
      have he : quad S (u j) ≤ 1 := le_of_not_gt
        (fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
      rw [← mul_div_assoc, le_div_iff₀ (hr j)]
      linarith only [mul_le_mul_of_nonneg_left he (quad_nn hP.psd (u j))]
    apply hfull.trans
    rw [← sub_le_iff_le_add,le_div_iff₀ hc]
    linarith only [htr]
  obtain ⟨P,hP,hpr,hb⟩ := pack_projector u (univ \ I) (by positivity : 0 < 2*ω) hq
  exact ⟨I,P,hI,hP,hpr.trans_eq (by field_simp),fun z hz =>
    (hb z hz).trans_eq (by ring)⟩

end Slicing.Manuscript.Fall
end
end

@[expose] public section

/-! # Rows and column singular directions of the fall matrix -/
noncomputable section
namespace Slicing.Manuscript.Fall
open Finset Matrix Slicing.Frame
variable {n k : ℕ} {u : Fin k → Fin n → ℝ} {L A C V s z : ℝ}

def Estimate43 (u : Fin k → Fin n → ℝ) (L A C : ℝ) :=
  ∀ δ : ℝ, 1/L^3 ≤ δ → δ ≤ L^6 → Gain u (L^306) (C*A/δ) (C*δ)

theorem estimate43_of_matrix
    (h : ∀ δ : ℝ, 1/L^3 ≤ δ → δ ≤ L^6 → ∀ X : Fin n → Fin n → ℝ,
      (∀ v : Fin n → ℝ, (∑ r, (∑ i, v i * X i r)^2) ≤ (L^153)^2 * (v ⬝ᵥ v)) →
      (∑ j, Real.log (1 + ∑ r, (∑ i, u j i * X i r)^2)) ≤
        C * (A/δ + δ * (∑ i, ∑ r, (X i r)^2))) : Estimate43 u L A C := by
  intro δ hd hd' S hS
  obtain ⟨X,rfl⟩ := factor hS.1
  have hh := h δ hd hd' X (fun v => by
    rw [← gram_quad,← pow_mul]
    exact hS.2 v)
  simp_rw [gram_quad,gram_trace]
  exact hh.trans_eq (by ring)

theorem Gain.count (R : Finset (Fin k)) {ω c B : ℝ} {S : Cov n}
    (h : Gain u c B ω) (hs : capped c S)
    (hr : ∀ j ∈ R, 1 ≤ quad S (u j)) :
    (R.card:ℝ) ≤ 2 * (B + ω*S.trace) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (h S hs) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  calc
    _ = ∑ _j ∈ R, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ R, 2 * Real.log (1 + quad S (u j)) := by
      refine sum_le_sum fun j hj => ?_
      have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2)
        (show 2 ≤ 1 + quad S (u j) by linarith only [hr j hj])
      have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
      linarith only [hlog,h2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ R) fun j _ _ =>
      mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (quad_nn hs.1 _)))

/-- The projector onto the span of any indicated set of rows captures
all of their squared lengths. -/
theorem span_projector (u : Fin k → Fin n → ℝ) (R : Finset (Fin k)) :
    ∃ P : Cov n, Projector P ∧ P.trace ≤ (R.card:ℝ) ∧
      ∀ j ∈ R, quad P (u j) = u j ⬝ᵥ u j := by
  let M := Matrix.of (fun j i => if j ∈ R then u j i else 0)
  obtain ⟨Q⟩ := Joint.projection M
  have hr : M.rank ≤ R.card := rank_le_card_of_support_subset M R (by
    rw [Function.support_subset_iff']
    intro j hj
    funext i
    change j ∉ R at hj
    simp [M,hj])
  refine ⟨Q.P,⟨Q.symm,Q.idem⟩,Q.small.trans (Nat.cast_le.mpr hr),fun j hj => ?_⟩
  have hu : u j ᵥ* Q.P = u j := by
    funext i
    have he := congrArg (fun N : Matrix (Fin k) (Fin n) ℝ => N j i) Q.fix
    simpa only [M,mul_apply,of_apply,ite_eq_left hj,vecMul,dotProduct] using he
  rw [quad,dotProduct_mulVec,hu]

theorem Estimate43.rows49 (h : Estimate43 u L A C) (hc : 1 ≤ C)
    (hl : 4*C ≤ L) (hz : 1/L^2 ≤ z) (hz' : z ≤ 1) (R : Finset (Fin k))
    (hr : ∀ j ∈ R, z ≤ u j ⬝ᵥ u j) :
    (R.card:ℝ) * z ≤ 16*C^2*A := by
  have hc' := zero_lt_one.trans_le hc
  have hl' : 0 < L := by linarith
  have hl1 : 1 ≤ L := by linarith
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hlow : 1/L^3 ≤ z / (4*C) := by
    calc
      _ ≤ (1/L^2)/(4*C) := by field_simp; linarith
      _ ≤ _ := div_le_div_of_nonneg_right hz (by positivity)
  have hh : z/(4*C) ≤ L^6 := by
    exact (div_le_one (by positivity : 0 < 4*C)).mpr (by linarith) |>.trans (one_le_pow₀ hl1)
  obtain ⟨P,hP,hpt,hp⟩ := span_projector u R
  have hS : capped (L^306) ((1/z) • P) := by
    have hcS : 1/z ≤ L^306 := (one_div_le_one_div_of_le
      (by positivity : 0 < 1/L^2) hz).trans (by
        rw [one_div_one_div]
        exact pow_le_pow_right₀ hl1 (by decide))
    have hx := scaled_projector hP (by positivity : 0 ≤ 1/z)
    exact ⟨hx.1,fun v => (hx.2 v).trans (mul_le_mul_of_nonneg_right hcS (norm_nn v))⟩
  have hf (j) (hj : j ∈ R) : 1 ≤ quad ((1/z) • P) (u j) := by
    rw [quad,smul_mulVec,dotProduct_smul,smul_eq_mul,← quad,hp j hj,one_div,le_inv_mul_iff₀ hz0,mul_one]
    exact hr j hj
  have hcq := (h _ hlow hh).count R hS hf
  rw [trace_smul,smul_eq_mul] at hcq
  field_simp at hcq
  linarith only [hcq,mul_le_mul_of_nonneg_right hpt hz0.le]

theorem Estimate43.pack51 (h : Estimate43 u L A C) (hc : 0 < C)
    (hl : 1 ≤ L) (hs : 1 ≤ s) (hs' : s ≤ L^3) (ha : A*s^2 ≤ L^12 * V) :
    ∃ (I : Finset (Fin k)) (P : Cov n), (I.card:ℝ) ≤ 4*C*A*s ∧ Projector P ∧
      (P.rank:ℝ) ≤ V/L^294 ∧ ∀ z : Fin n → ℝ, P *ᵥ z = 0 →
        (∑ j ∈ univ \ I, (u j ⬝ᵥ z)^2) ≤ 6*C/s * (z ⬝ᵥ z) := by
  have hl' := zero_lt_one.trans_le hl
  have hs0 := zero_lt_one.trans_le hs
  have hs1 : 1/s ≤ L^6 := (div_le_one hs0).mpr hs |>.trans (one_le_pow₀ hl)
  have hb := h _ (one_div_le_one_div_of_le hs0 hs') hs1
  obtain ⟨I,P,hI,hP,hr,hq⟩ := hb.pack (by positivity) (by positivity)
  refine ⟨I,P,hI.trans_eq (by field_simp),hP,hr.trans ?_,fun z hz =>
    (hq z hz).trans_eq (by ring)⟩
  calc
    _ = A*s^2/L^306 := by field_simp
    _ ≤ L^12 * V / L^306 := div_le_div_of_nonneg_right ha (by positivity)
    _ = _ := by field_simp

end Slicing.Manuscript.Fall
end
end

@[expose] public section

/-! # The first two moments of the remaining row lengths, §8 (50) -/
noncomputable section
namespace Slicing.Manuscript.Fall
open Finset Matrix Slicing.Frame Marks

variable {n k : ℕ} {u : Fin k → Fin n → ℝ} {L A C V s z : ℝ}

/-- Finite dyadic summation. The first moment accumulates a factor for
each level and the second accumulates their geometric sum. -/
theorem levels {S : Finset (Fin k)} {v : Fin k → ℝ} {B d : ℝ}
    (hd : 0 < d) (hv : ∀ j ∈ S, 0 ≤ v j)
    (ht : ∀ t, d ≤ t → ((S.filter fun j => t ≤ v j).card:ℝ) * t ≤ B)
    (m : ℕ) :
    (∑ j ∈ S, min (v j) (d*2^m)) ≤ S.card*d + m*B ∧
    (∑ j ∈ S, (min (v j) (d*2^m))^2) ≤ S.card*d^2 + 3*B*d*(2^m-1) := by
  induction m with
  | zero =>
    simp only [pow_zero,mul_one,Nat.cast_zero,zero_mul,sub_self,mul_zero,add_zero]
    constructor
    · simpa using sum_le_sum (s:=S) (fun j _ => min_le_right (v j) d)
    · simpa using sum_le_sum (s:=S) (fun j hj =>
        pow_le_pow_left₀ (le_min (hv j hj) hd.le) (min_le_right (v j) d) 2)
  | succ m ih =>
    let t := d*2^m
    have ht0 : 0 < t := by unfold t; positivity
    have hc := ht t (le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num)))
    have hm (j : Fin k) :
        min (v j) (t*2) ≤ min (v j) t + (if t ≤ v j then (1:ℝ) else 0)*t ∧
        (min (v j) (t*2))^2 ≤ (min (v j) t)^2 + (if t ≤ v j then (1:ℝ) else 0)*t*(3*t) := by
      split
      next h =>
        rw [min_eq_right h,one_mul]
        have hh := pow_le_pow_left₀ (le_min (ht0.le.trans h) (by positivity))
          (min_le_right (v j) (t*2)) 2
        constructor
        · linarith only [min_le_right (v j) (t*2)]
        · linarith only [hh]
      next h =>
        rw [min_eq_left (le_of_not_ge h),min_eq_left (by linarith : v j ≤ t*2)]
        simp
    rw [pow_succ,← mul_assoc,Nat.cast_succ]
    constructor
    · have ha := sum_le_sum (s:=S) (fun j _ => (hm j).1)
      rw [sum_add_distrib,← sum_mul,sum_boole] at ha
      refine ha.trans ?_
      change (∑ j ∈ S, min (v j) t) + _ ≤ _
      apply (add_le_add ih.1 hc).trans_eq
      ring
    · have ha := sum_le_sum (s:=S) (fun j _ => (hm j).2)
      rw [sum_add_distrib,← sum_mul,← sum_mul,sum_boole] at ha
      refine ha.trans ?_
      apply (add_le_add ih.2 (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 3*t))).trans_eq
      unfold t
      ring

theorem tail_upper (hl : 1 ≤ L) (m : ℕ) : (2:ℝ)^tail L m ≤ 2*L^m := by
  have hl' := zero_lt_one.trans_le hl
  have hh := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m)
    (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hl))
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hh.le).trans_eq
    (by rw [add_comm,Real.rpow_add (by norm_num),Real.rpow_one,← Real.logb_pow,
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity)])

theorem Estimate43.moments50 (h : Estimate43 u L A C) (hc : 1 ≤ C)
    (hl : 4*C ≤ L) (ht : 1 ≤ Real.log L)
    (S : Finset (Fin k)) (hs : (S.card:ℝ)/L^2 ≤ A) (hr : ∀ j ∈ S, u j ⬝ᵥ u j ≤ 1) :
    (∑ j ∈ S, u j ⬝ᵥ u j) ≤ (1+80*C^2)*Real.log L*A ∧
    (∑ j ∈ S, (u j ⬝ᵥ u j)^2) ≤ (1+96*C^2)*A := by
  have hl1 : 1 ≤ L := by linarith
  have hl' := zero_lt_one.trans_le hl1
  have ha : 0 ≤ A := le_trans (by positivity) hs
  let d := 1/L^2
  let B := 16*C^2*A
  have hb : 0 ≤ B := by unfold B; positivity
  have hd : 0 < d := by unfold d; positivity
  have htail (t) (h₀ : d ≤ t) : ((S.filter fun j => t ≤ u j ⬝ᵥ u j).card:ℝ) * t ≤ B := by
    by_cases h₁ : t ≤ 1
    · exact h.rows49 hc hl h₀ h₁ _ (fun j hj => (mem_filter.mp hj).2)
    · have he : (S.filter fun j => t ≤ u j ⬝ᵥ u j) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun j hj => h₁ ?_
        exact (mem_filter.mp hj).2.trans (hr j (mem_filter.mp hj).1)
      simpa only [he,card_empty,Nat.cast_zero,zero_mul] using hb
  have hh := levels (v:=fun j => u j ⬝ᵥ u j) hd (fun j _ => norm_nn _) htail (tail L 2)
  have hu : 1 ≤ d*2^tail L 2 := by
    unfold d
    rw [one_div,le_inv_mul_iff₀ (by positivity : 0 < L^2),mul_one]
    exact tail_ge hl' 2
  have hu' : d*(2^tail L 2-1) ≤ 2 := by
    unfold d
    rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < L^2)]
    linarith only [tail_upper hl1 2]
  have hx : (S.card:ℝ)*d ≤ A := by simpa [d,div_eq_mul_inv] using hs
  have hx' : (S.card:ℝ)*d^2 ≤ A := by
    rw [pow_two,← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity : 0 < L^2)).mpr
      (one_le_pow₀ hl1))).trans hx
  have ht' := tail_le ht 2
  norm_num at ht'
  constructor
  · rw [← sum_congr (s₁:=S) (s₂:=S) (f:=fun j => min (u j ⬝ᵥ u j) (d*2^tail L 2))
        (g:=fun j => u j ⬝ᵥ u j) rfl (fun j hj => min_eq_left ((hr j hj).trans hu))]
    apply hh.1.trans
    refine (add_le_add (hx.trans (le_mul_of_one_le_left ha ht))
      (mul_le_mul_of_nonneg_right ht' hb)).trans_eq ?_
    unfold B
    ring
  · refine le_trans ?_ (hh.2.trans ?_)
    · exact le_of_eq (sum_congr rfl fun j hj => by rw [min_eq_left ((hr j hj).trans hu)])
    · refine (add_le_add hx' ((mul_assoc (3*B) d _).le.trans
        (mul_le_mul_of_nonneg_left hu' (by positivity)))).trans_eq ?_
      unfold B
      ring

end Slicing.Manuscript.Fall
end
end

@[expose] public section

/-! # Column sums on small sets of falling rows, §8 (52) -/
noncomputable section
namespace Slicing.Manuscript.Fall
open Finset Matrix Slicing.Frame Marks

variable {n k : ℕ} {u : Fin k → Fin n → ℝ} {x : Fin n → ℝ} {L a C V z : ℝ}

theorem ray_capped (hx : x ⬝ᵥ x ≤ 1) :
    capped 1 (vecMulVec x x) := by
  refine ⟨by simpa only [star_trivial] using posSemidef_vecMulVec_self_star x,fun v => ?_⟩
  rw [outer_quad,one_mul]
  have hcs : (v ⬝ᵥ x)^2 ≤ (v ⬝ᵥ v) * (x ⬝ᵥ x) := by
    simpa only [dotProduct,pow_two] using sum_mul_sq_le_sq_mul_sq univ v x
  exact hcs.trans (mul_le_of_le_one_right (norm_nn _) hx)

theorem Estimate43.ray_count (h : Estimate43 u L (a^2) C) (hc : 0 ≤ C)
    (hx : x ⬝ᵥ x ≤ 1) (ha : 0 < a) (hz : 0 < z)
    (hmin : 1/z^2 ≤ L^306) (hd : 1/L^3 ≤ z*a) (hd' : z*a ≤ L^6)
    (R : Finset (Fin k)) (hr : ∀ j ∈ R, z ≤ |u j ⬝ᵥ x|) :
    (R.card:ℝ)*z ≤ 4*C*a := by
  let S := (1/z^2) • vecMulVec x x
  have hq (v) : quad S v = (v ⬝ᵥ x)^2 / z^2 := by
    rw [← outer_quad,div_eq_inv_mul]
    simp only [S,quad,smul_mulVec,dotProduct_smul,smul_eq_mul,one_div]
  have hs : capped (L^306) S := by
    refine ⟨(ray_capped hx).1.smul (by positivity : 0 ≤ 1/z^2),fun v => ?_⟩
    have hv := (ray_capped hx).2 v
    rw [outer_quad,one_mul] at hv
    rw [hq,div_eq_mul_one_div,mul_comm]
    exact mul_le_mul hmin hv (sq_nonneg _) (by positivity)
  have htest (j) (hj : j ∈ R) : 1 ≤ quad S (u j) := by
    rw [hq,one_le_div (by positivity : 0 < z^2),← sq_abs (u j ⬝ᵥ x)]
    exact pow_le_pow_left₀ hz.le (hr j hj) _
  have hh := (h _ hd hd').count R hs htest
  rw [show S.trace = 1/z^2*(x ⬝ᵥ x) by unfold S; rw [trace_smul,
    trace_vecMulVec,smul_eq_mul]] at hh
  field_simp at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ C*a)]

theorem Estimate43.small_columns (h : Estimate43 u L (a^2) C)
    (hc : 1 ≤ C) (hl : 1 ≤ L) (ht : 1 ≤ Real.log L)
    (ha : 0 < a) (hv : 0 < V) (hv' : V ≤ L^292) (hva : V/L^2 ≤ a^2)
    (S : Finset (Fin k)) (hs : (S.card:ℝ) ≤ V)
    (hx : x ⬝ᵥ x ≤ 1) (hop : (∑ j ∈ S, (u j ⬝ᵥ x)^2) ≤ L^6) :
    (∑ j ∈ S, |u j ⬝ᵥ x|) ≤ (2+68*C)*Real.log L*a := by
  have hl' := zero_lt_one.trans_le hl
  have hc' := zero_lt_one.trans_le hc
  let d := a/V
  have hd : 0 < d := by unfold d; positivity
  have he : 1/L^2 ≤ d*a := by
    unfold d
    rw [div_mul_eq_mul_div,le_div_iff₀ hv]
    simpa [one_div,div_eq_inv_mul,pow_two] using hva
  have hll : 1/d^2 ≤ L^306 := by
    have hu : V ≤ L^2*a^2 := by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < L^2)).mp hva
    calc
      _ = V^2/a^2 := by unfold d; field_simp
      _ ≤ (L^292 * (L^2*a^2))/a^2 :=
        div_le_div_of_nonneg_right ((pow_two V).le.trans (mul_le_mul hv' hu hv.le (by positivity)))
          (sq_nonneg _)
      _ = L^294 := by field_simp
      _ ≤ _ := pow_le_pow_right₀ hl (by decide)
  have htail (t) (h₀ : d ≤ t) :
      ((S.filter fun j => t ≤ |u j ⬝ᵥ x|).card:ℝ) * t ≤ 4*C*a := by
    have ht0 := hd.trans_le h₀
    by_cases h₁ : t*a ≤ L^6
    · have hmin := (one_div_le_one_div_of_le (sq_pos_of_pos hd)
        (pow_le_pow_left₀ hd.le h₀ 2)).trans hll
      have hlow := (one_div_le_one_div_of_le (by positivity : 0 < L^2)
        (pow_le_pow_right₀ hl (by decide : (2:ℕ)≤3))).trans he
      exact h.ray_count hc'.le hx ha ht0 hmin
        (hlow.trans (mul_le_mul_of_nonneg_right h₀ ha.le)) h₁ _ (fun j hj => (mem_filter.mp hj).2)
    · let R := S.filter fun j => t ≤ |u j ⬝ᵥ x|
      have hsq : (R.card:ℝ)*t^2 ≤ L^6 := by
        calc
          _ = ∑ _j ∈ R, t^2 := by simp
          _ ≤ ∑ j ∈ R, (u j ⬝ᵥ x)^2 := by
            apply sum_le_sum
            intro j hj
            rw [← sq_abs (u j ⬝ᵥ x)]
            exact pow_le_pow_left₀ ht0.le (mem_filter.mp hj).2 2
          _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ S)
            fun j _ _ => sq_nonneg _).trans hop
      apply le_trans (b:=a)
      · apply le_of_mul_le_mul_right _ ht0
        change (R.card:ℝ)*t*t ≤ _
        linarith only [hsq,h₁]
      · linarith only [mul_le_mul_of_nonneg_right hc ha.le,ha]
  let Z := d*2^tail L 8
  have hZ : L^6 ≤ Z*a := by
    calc
      _ = (1/L^2)*L^8 := by field_simp
      _ ≤ d*a*2^tail L 8 := mul_le_mul he (tail_ge hl' 8) (by positivity) (by positivity)
      _ = _ := by unfold Z; ring
  have hh := (levels (v:=fun j => |u j ⬝ᵥ x|) hd (fun j _ => abs_nonneg _) htail (tail L 8)).1
  have hd' : (S.card:ℝ)*d ≤ a :=
    (mul_le_mul_of_nonneg_right hs hd.le).trans_eq (by unfold d; field_simp)
  have hm := tail_le ht 8
  norm_num at hm
  have hq (j) : |u j ⬝ᵥ x| ≤ min |u j ⬝ᵥ x| Z + (u j ⬝ᵥ x)^2*a/L^6 := by
    by_cases hle : |u j ⬝ᵥ x| ≤ Z
    · rw [min_eq_left hle]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right (le_of_not_ge hle)]
    have hZn : 0 ≤ Z := by unfold Z; positivity
    refine le_trans ?_ (le_add_of_nonneg_left hZn)
    rw [le_div_iff₀ (by positivity : 0 < L^6),← sq_abs (u j ⬝ᵥ x),pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hZ.trans (mul_le_mul_of_nonneg_right
      (le_of_not_ge hle) ha.le)) (abs_nonneg _)
  have hsum := sum_le_sum (s:=S) (fun j _ => hq j)
  rw [sum_add_distrib,← sum_div,← sum_mul] at hsum
  have hrest : (∑ j ∈ S, (u j ⬝ᵥ x)^2)*a/L^6 ≤ a := by
    rw [div_le_iff₀ (by positivity : 0 < L^6),mul_comm a]
    exact mul_le_mul_of_nonneg_right hop ha.le
  refine hsum.trans ((add_le_add hh hrest).trans ?_)
  linarith only [hd',mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 4*C*a),
    mul_le_mul_of_nonneg_right ht ha.le]

end Slicing.Manuscript.Fall
end
end

@[expose] public section

/-! # Low-rank and small-column components of a falling score matrix -/
noncomputable section
namespace Slicing.Manuscript.Fall
open Finset Matrix Slicing.Frame

variable {n k m : ℕ} {u : Fin k → Fin n → ℝ} {P : Cov n} {L a C V s : ℝ}

/-- Add one direction without weakening an estimate on the kernel. -/
theorem Projector.enlarge (h : Projector P) (w : Fin n → ℝ) :
    ∃ Q : Cov n, Projector Q ∧ (Q.rank:ℝ) ≤ P.rank + (1:ℝ) ∧ Q *ᵥ w = w ∧
      ∀ x, Q *ᵥ x = 0 → P *ᵥ x = 0 := by
  let z := w - P *ᵥ w
  by_cases h0 : z = 0
  · exact ⟨P,h,le_add_of_nonneg_right zero_le_one,(sub_eq_zero.mp h0).symm,fun _ hx => hx⟩
  have hz : P *ᵥ z = 0 := by rw [show z = w - P *ᵥ w from rfl,mulVec_sub,mulVec_mulVec,h.idem,sub_self]
  have hp := norm_pos h0
  let Q := P + (z ⬝ᵥ z)⁻¹ • vecMulVec z z
  have hQ : Projector Q := h.add_dir hz h0
  have he : P * Q = P := by
    unfold Q
    rw [Matrix.mul_add,h.idem,Matrix.mul_smul,mul_vecMulVec,hz,zero_vecMulVec,smul_zero,add_zero]
  refine ⟨Q,hQ,?_,?_,fun x hx => ?_⟩
  · rw [hQ.rank_eq,h.rank_eq]
    unfold Q
    rw [trace_add,trace_smul,smul_eq_mul,trace_vecMulVec,inv_mul_cancel₀ hp.ne']
  · have hzw : z ⬝ᵥ w = z ⬝ᵥ z := by
      nth_rw 3 [show z = w - P *ᵥ w from rfl]
      rw [dotProduct_sub,dotProduct_mulVec,← mulVec_transpose,h.symm,hz,zero_dotProduct,sub_zero]
    unfold Q
    rw [add_mulVec,smul_mulVec,vecMulVec_mulVec,hzw]
    rw [op_smul_eq_smul]
    rw [inv_smul_smul₀ hp.ne']
    exact add_sub_cancel _ _
  · rw [← he,← mulVec_mulVec,hx,mulVec_zero]

theorem Projector.center (h : Projector P) (hl : 2 ≤ L) (hv : 0 ≤ V)
    (hr : (P.rank:ℝ) ≤ V/L^294) (u : Fin k → Fin n → ℝ) (R : Finset (Fin k)) :
    ∃ Q : Cov n, Projector Q ∧ (Q.rank:ℝ) ≤ V/L^290 ∧
      (∀ x, Q *ᵥ x = 0 → P *ᵥ x = 0) ∧
      (L^292 ≤ V → ∀ x, Q *ᵥ x = 0 → ∑ j ∈ R, u j ⬝ᵥ x = 0) := by
  have hl1 : 1 ≤ L := by linarith
  have hl' := zero_lt_one.trans_le hl1
  by_cases hv' : L^292 ≤ V
  · obtain ⟨Q,hQ,hq,hw,hker⟩ := h.enlarge (∑ j ∈ R, u j)
    refine ⟨Q,hQ,hq.trans ?_,hker,fun _ x hx => ?_⟩
    · have hv1 : 1 ≤ V/L^292 := (one_le_div (by positivity : 0 < L^292)).mpr hv'
      have h2 : (P.rank:ℝ) ≤ V/L^292 := hr.trans
        (div_le_div_of_nonneg_left hv (by positivity) (pow_le_pow_right₀ hl1 (by decide)))
      refine (add_le_add h2 hv1).trans ?_
      rw [← two_mul,← mul_div_assoc]
      field_simp
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (hl.trans (le_self_pow₀ hl1 (by decide))) hv
    · rw [← sum_dotProduct,← hw,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,
        hQ.symm,hx,zero_dotProduct]
  · exact ⟨P,h,hr.trans (div_le_div_of_nonneg_left hv (by positivity)
      (pow_le_pow_right₀ hl1 (by decide))),fun _ hx => hx,fun hf => (hv' hf).elim⟩

def rows (u : Fin k → Fin n → ℝ) (R : Finset (Fin k)) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun j i => if j ∈ R then u j i else 0

theorem rows_sum (u : Fin k → Fin n → ℝ) (R : Finset (Fin k)) (Q : Cov n)
    (H : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ j, f ((rows u R * Q * H) j i)) = ∑ j ∈ R, f (u j ⬝ᵥ (Q *ᵥ H.col i)) := by
  rw [Matrix.mul_assoc]
  symm
  calc
    _ = ∑ j ∈ R, f ((rows u R * (Q * H)) j i) := by
      apply sum_congr rfl
      intro j hj
      have hr : (rows u R).row j = u j := by ext l; simp [Matrix.row,rows,hj]
      change f _ = f ((rows u R).row j ⬝ᵥ (Q *ᵥ H.col i))
      rw [hr]
    _ = _ := sum_subset (subset_univ _) fun j _ hj => by simp [rows,mul_apply,hj,hf]

/-- Here a = √A*, s = T^ς. The projection and removed rows work for
every stack of columns with length at most one. -/
theorem Estimate43.split52 (h : Estimate43 u L (a^2) C)
    (hc : 1 ≤ C) (hl : 2 ≤ L) (ht : 1 ≤ Real.log L)
    (ha : 0 < a) (hv : 0 < V) (hva : V/L^2 ≤ a^2)
    (hs : 1 ≤ s) (hs' : s ≤ L^3) (has : a^2*s^2 ≤ L^12 * V)
    (S : Finset (Fin k)) (hS : (S.card:ℝ) ≤ V)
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
  obtain ⟨Q,hQ,hQr,hker,hcenter⟩ := hP.center hl hv.le hr u R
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
      ?_,fun hlarge => hh.trans (hcenter hlarge x hk)⟩
    rw [hh]
    by_cases hlarge : L^292 ≤ V
    · rw [hcenter hlarge x hk,abs_zero]
      positivity
    · exact (abs_sum_le_sum_abs _ _).trans (h.small_columns hc hl1 ht ha hv
        (le_of_not_ge hlarge) hva R ((Nat.cast_le.mpr (card_le_card hR)).trans hS) hx (hsmall x hx))

end Slicing.Manuscript.Fall
end
end

@[expose] public section

/-! # Common set of surviving rows on both chains of §8 -/
noncomputable section
namespace Slicing.Manuscript.Fall
open Finset Matrix Slicing.Frame
variable {n k d m : ℕ} {u : Fin k → Fin n → ℝ} {v : Fin k → Fin d → ℝ}
    {L a C V s : ℝ}

structure Selected (u : Fin k → Fin n → ℝ) (S : Finset (Fin k)) (L a C s : ℝ) : Prop where
  max_row : ∀ j ∈ S, u j ⬝ᵥ u j ≤ 1/s
  frob : (∑ j ∈ S, u j ⬝ᵥ u j) ≤ (1+80*C^2)*Real.log L*a^2
  fourth : (∑ j ∈ S, (u j ⬝ᵥ u j)^2) ≤ (1+96*C^2)*a^2

structure Columns (G₀ G₁ : Matrix (Fin k) (Fin m) ℝ) (L a C V s : ℝ) : Prop where
  rank : (G₁.rank:ℝ) ≤ V/L^290
  large : ∀ i, (∑ j, (G₁ j i)^2) ≤ L^6
  small : ∀ i, (∑ j, (G₀ j i)^2) ≤ 6*C/s
  signed : ∀ i, |∑ j, G₀ j i| ≤ (2+68*C)*Real.log L*a
  centered : L^292 ≤ V → ∀ i, ∑ j, G₀ j i = 0

def tall (u : Fin k → Fin n → ℝ) (s : ℝ) :=
  univ.filter fun j => 1/s < u j ⬝ᵥ u j

theorem Estimate43.tall_card (h : Estimate43 u L (a^2) C)
    (hc : 1 ≤ C) (hl : 4*C ≤ L) (hs : 1 ≤ s) (hs' : s ≤ L^2) :
    ((tall u s).card:ℝ) ≤ 16*C^2*a^2*s := by
  have hs0 := zero_lt_one.trans_le hs
  have hh := h.rows49 hc hl (one_div_le_one_div_of_le hs0 hs') ((div_le_one hs0).mpr hs)
    (tall u s) (fun j hj => (mem_filter.mp hj).2.le)
  rwa [← mul_div_assoc,mul_one,div_le_iff₀ hs0] at hh

theorem Estimate43.selected (h : Estimate43 u L (a^2) C)
    (hc : 1 ≤ C) (hl : 4*C ≤ L) (ht : 1 ≤ Real.log L)
    (hk : (k:ℝ) ≤ V) (hva : V/L^2 ≤ a^2) (hs : 1 ≤ s)
    (S : Finset (Fin k)) (hS : ∀ j ∈ S, j ∉ tall u s) : Selected u S L a C s := by
  have hK : (S.card:ℝ) ≤ V := (Nat.cast_le.mpr (card_le_univ _)).trans
    (by simpa only [Fintype.card_fin] using hk)
  have hr (j) (hj : j ∈ S) : u j ⬝ᵥ u j ≤ 1/s :=
    le_of_not_gt fun ht => hS j hj (mem_filter.mpr ⟨mem_univ _,ht⟩)
  have hm := h.moments50 hc hl ht S ((div_le_div_of_nonneg_right hK (sq_nonneg _)).trans hva)
    (fun j hj => (hr j hj).trans ((div_le_one (zero_lt_one.trans_le hs)).mpr hs))
  exact ⟨hr,hm.1,hm.2⟩

/-- From (43) on both chains, remove at most (32 C² + 4 C) A* T^ς rows
altogether. The same set works for the four moment bounds and all
subsequent input columns. -/
theorem Estimate43.pair (h : Estimate43 u L (a^2) C) (h' : Estimate43 v L (a^2) C)
    (hc : 1 ≤ C) (hl : 4*C ≤ L) (ht : 1 ≤ Real.log L)
    (ha : 0 < a) (hv : 0 < V) (hk : (k:ℝ) ≤ V) (hva : V/L^2 ≤ a^2)
    (hs : 1 ≤ s) (hs' : s ≤ L^2) (has : a^2*s^2 ≤ L^12 * V)
    (hop : ∀ x : Fin n → ℝ, x ⬝ᵥ x ≤ 1 → (∑ j, (u j ⬝ᵥ x)^2) ≤ L^6) :
    ∃ S : Finset (Fin k), ((univ \ S).card:ℝ) ≤ (32*C^2+4*C)*a^2*s ∧
      Selected u S L a C s ∧ Selected v S L a C s ∧
      ∀ {m : ℕ} (H : Matrix (Fin n) (Fin m) ℝ), (∀ i, H.col i ⬝ᵥ H.col i ≤ 1) →
        ∃ G₀ G₁, G₀ + G₁ = rows u S * H ∧ Columns G₀ G₁ L a C V s := by
  let J := tall u s ∪ tall v s
  let R := univ \ J
  have hR : (R.card:ℝ) ≤ V := (Nat.cast_le.mpr (card_le_univ _)).trans
    (by simpa only [Fintype.card_fin] using hk)
  have hOp (x) (hx : x ⬝ᵥ x ≤ 1) : (∑ j ∈ R, (u j ⬝ᵥ x)^2) ≤ L^6 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans (hop x hx)
  obtain ⟨I,Q,_,hI,_,_,hd⟩ := h.split52 hc (by linarith) ht ha hv hva hs
    (hs'.trans (pow_le_pow_right₀ (by linarith) (by decide))) has R hR hOp
  let S := R \ I
  have hS (j) (hj : j ∈ S) : j ∉ J := (mem_sdiff.mp (mem_sdiff.mp hj).1).2
  refine ⟨S,?_,h.selected hc hl ht hk hva hs S (fun j hj ht => hS j hj (mem_union_left _ ht)),
    h'.selected hc hl ht hk hva hs S (fun j hj ht => hS j hj (mem_union_right _ ht)),
    fun {m} H hH => ?_⟩
  · have hsub : univ \ S ⊆ J ∪ I := by
      intro j hj
      by_cases hJ : j ∈ J
      · exact mem_union_left _ hJ
      apply mem_union_right
      exact by_contra fun hi => (mem_sdiff.mp hj).2
        (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hJ⟩,hi⟩)
    have hu : ((univ \ S).card:ℝ) ≤ ((tall u s).card:ℝ) + (tall v s).card + I.card := by
      exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    linarith only [hu,h.tall_card hc hl hs hs',h'.tall_card hc hl hs hs',hI]
  · obtain ⟨he,hr,ht⟩ := hd H hH
    exact ⟨_,_,he,hr,fun i => (ht i).1,fun i => (ht i).2.1,
      fun i => (ht i).2.2.1,fun hl i => (ht i).2.2.2 hl⟩

end Slicing.Manuscript.Fall
end
end

@[expose] public section

/-! # Reserved signing at the manuscript's scales

This version of §9, Lemma 3 uses absolute covariance constant 20750 in place
of 2. It improves the exponent 180 in the image estimate to 128. The same
finite law handles all coefficients and all open intervals at once.
-/

noncomputable section
namespace Slicing.Joint
open Matrix Finset Independent Real
variable {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℝ}
variable {x : Fin n → ℝ} {R L : ℝ}

theorem manuscript_interval (W : Reserved A x (1/L^60) (1/L^20) R)
    (hx : ∀ i, |x i| ≤ 1/2) (hl : 2 ≤ L)
    (a : Fin n → ℝ) (b : ℝ) {d H : ℝ} (hd : 0 < d)
    (hH : 0 ≤ H) (hH' : H ≤ 1) (hHmass : d^2 ≤ H^2 * energy a d) :
    ∑ v, W.law v * hit a b (d/L^40) v ≤
      8*H + 6/L^10 + 1/L^20 + 83000/L^40 := by
  have hl' : 0 < L := by linarith
  have hl2 : 2 ≤ L^40 := by
    have h := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 1 ≤ (40:ℕ))
    simpa only [pow_one] using hl.trans (by simpa using h)
  have hrd : 2 * (d/L^40) ≤ d := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl2 hd.le]
  have hθ : (1:ℝ)/L^40 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hl2
  have hqd : L^40 * (d/L^40)^2 ≤ 1/L^40 * d^2 := by
    field_simp
    exact le_rfl
  have hjq : (1:ℝ) ≤ (1/L^10)^2 * (1/L^20) * L^40 := by
    field_simp
    exact le_rfl
  have hs := W.small_ball hx (by positivity) (by positivity) a b
    (by positivity) hrd (by positivity) (by positivity) hθ hqd
    (by positivity) hjq hH hH' hHmass
  apply hs.trans_eq
  field_simp

private theorem image_scale (hl : 2 ≤ L) (hn : log ((n:ℝ)+1) ≤ 2*L)
    (hr : 1 ≤ (A.rank:ℝ)) :
    let t := 8 * (8 + 2 * log (n+1)) / (1/L^60)
    (144*L^3)^2 * (A.rank:ℝ) + 2*(L^3)^2 * (4*t^2 * (A.rank:ℝ) + 1)
      + 4*(1/L^20)*n*(L^3)^2 ≤ 60000*L^128*(A.rank:ℝ) + 4*n/L^14 := by
  intro t
  have hl' : 0 < L := by linarith
  have ht : t ≤ 64*L^61 := by
    change 8 * (8 + 2 * log (n+1)) / (1/L^60) ≤ _
    rw [one_div,div_inv_eq_mul,pow_succ L 60]
    linarith only [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ L^60),
      mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ L^60)]
  have ht0 : 0 ≤ t := by
    have : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by simp)
    unfold t
    positivity
  have hz : L^6 * (A.rank:ℝ) ≤ L^128 * (A.rank:ℝ) := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 6 ≤ (128:ℕ))) (Nat.cast_nonneg _)
  have ht2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 ht 2)
    (show 0 ≤ L^6 * (A.rank:ℝ) by positivity)
  rw [show 4*(1/L^20)*n*(L^3)^2 = 4*n/L^14 by field_simp]
  linarith only [hz,ht2,mul_le_mul_of_nonneg_left hr (show 0 ≤ L^6 by positivity),
    show 0 ≤ L^128 * (A.rank:ℝ) by positivity]

/-- Existence of one finite law for the reserved signs. Use
`manuscript_interval` for the two small-ball conclusions. -/
theorem lemma3 (A : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1/2) (hl : 2 ≤ L) (hn : log ((n:ℝ)+1) ≤ 2*L)
    (ha : ∀ i, ∑ j, (A j i)^2 ≤ (L^3)^2) :
    Nonempty (Reserved A x (1/L^60) (1/L^20)
      (60000*L^128*(A.rank:ℝ) + 4*n/L^14)) := by
  have hl' : 0 < L := by linarith
  have hsmall (m : ℕ) : 1/L^m ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))
  obtain ⟨C⟩ := couple_any A x hx (by positivity) ha (by positivity) (hsmall 60)
  obtain ⟨W⟩ := Coupling.reserved hx (by positivity) (hsmall 20) ha C
  refine ⟨⟨W.law,W.pos,W.total,W.mean,W.var,?_,W.near,W.small⟩⟩
  by_cases hr : A.rank = 0
  · obtain ⟨B,s,hs,_,he⟩ := rotation A
    have hs0 : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hs.trans_eq hr))
    have hzero (v : Vertex n) : ∑ j, (A *ᵥ (point v - x)) j ^ 2 = 0 := by
      rw [he,hs0,sum_empty]
    simp only [hzero,mul_zero,sum_const_zero]
    positivity
  · exact W.image.trans (image_scale hl hn (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr))

theorem many_large (W : Reserved A x (1/L^60) (1/L^20) R)
    (hx : ∀ i, |x i| ≤ 1/2) (hl : 2 ≤ L)
    (a : Fin n → ℝ) (b : ℝ) {d : ℝ} (hd : 0 < d)
    (s : Finset (Fin n)) (hs : s.Nonempty) (ha : ∀ i ∈ s, d ≤ |a i|) :
    ∑ v, W.law v * hit a b (d/L^40) v ≤
      8*(1/√(s.card:ℝ)) + 6/L^10 + 1/L^20 + 83000/L^40 := by
  have h1 : 1 ≤ (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hp : 0 < (s.card:ℝ) := zero_lt_one.trans_le h1
  apply manuscript_interval W hx hl a b hd (by positivity)
    ((div_le_one (by positivity)).mpr (one_le_sqrt.mpr h1))
  rw [div_pow,one_pow,sq_sqrt hp.le,one_div,inv_mul_eq_div, le_div_iff₀ hp]
  rw [mul_comm]
  calc
    _ = ∑ _i ∈ s, d^2 := by simp
    _ ≤ ∑ i ∈ s, (cap d (a i))^2 := by
      refine sum_le_sum fun i hi => ?_
      rw [cap_sq hd]
      exact le_min le_rfl (sq_le_sq.mpr ((abs_of_pos hd).le.trans (ha i hi)))
    _ ≤ energy a d := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem many_small (W : Reserved A x (1/L^60) (1/L^20) R)
    (hx : ∀ i, |x i| ≤ 1/2) (hl : 2 ≤ L)
    (a : Fin n → ℝ) (b : ℝ) {d : ℝ} (hd : 0 < d)
    (s : Finset (Fin n)) (ha : ∀ i ∈ s, |a i| ≤ d)
    {σ : ℝ} (hσ : 0 < σ) (he : ∑ i ∈ s, (a i)^2 = σ^2) :
    ∑ v, W.law v * hit a b (d/L^40) v ≤
      8*(d/σ) + 6/L^10 + 1/L^20 + 83000/L^40 := by
  have hl' : 0 < L := by linarith
  rcases le_total σ d with h|h
  · have hh : 1 ≤ d/σ := (one_le_div hσ).mpr h
    have hle : ∑ v, W.law v * hit a b (d/L^40) v ≤ 1 := by
      apply le_trans _ W.total.le
      exact sum_le_sum fun v _ => mul_le_of_le_one_right (W.pos v)
        (by unfold hit; split <;> norm_num)
    exact hle.trans (by linarith only [hh, show 0 < 6/L^10 by positivity,
      show 0 < 1/L^20 by positivity,show 0 < 83000/L^40 by positivity])
  apply manuscript_interval W hx hl a b hd (by positivity) ((div_le_one hσ).mpr h)
  have hv : σ^2 ≤ energy a d := by
    rw [← he]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (f := fun i => (cap d (a i))^2) (subset_univ s) (fun _ _ _ => sq_nonneg _))
    refine sum_le_sum fun i hi => ?_
    rw [cap_sq hd]
    exact le_min (sq_le_sq.mpr ((ha i hi).trans (le_abs_self d))) le_rfl
  exact le_trans (by rw [div_pow,div_mul_cancel₀ _ (sq_pos_of_pos hσ).ne'])
    (mul_le_mul_of_nonneg_left hv (sq_nonneg (d/σ)))

end Slicing.Joint
end
end

@[expose] public section

/-! # The reserved frame tests in §9 (53) -/
noncomputable section
namespace Slicing.Manuscript.Fall
open Finset Matrix Slicing.Frame Slicing.Joint

variable {k m : ℕ} {G₀ G₁ : Matrix (Fin k) (Fin m) ℝ}
    {L a C V s η ρ R : ℝ} {x : Fin m → ℝ}

/-- Summing the covariance inequality over a list of linear forms. For
(53), use the disjoint union of the four normalized lists. -/
theorem frame_test (W : Reserved G₁ x η ρ R) {ι : Type*} [Fintype ι]
    (T : ι → Fin m → ℝ) {b : ℝ} (hb : ∀ i, ∑ j, (T j i)^2 ≤ b) :
    (∑ v, W.law v * ∑ j, (T j ⬝ᵥ (point v - x))^2) ≤ 20750*m*b := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply le_trans (sum_le_sum fun j _ => W.var (T j))
  rw [← mul_sum,sum_comm]
  have he := sum_le_sum (s:=univ) (fun i _ => hb i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem signed_test (W : Reserved G₁ x η ρ R)
    (G : Matrix (Fin k) (Fin m) ℝ) {b : ℝ} (hb : ∀ i, |∑ j, G j i| ≤ b) :
    (∑ v, W.law v * (∑ j, (G *ᵥ (point v - x)) j)^2) ≤ 20750*m*b^2 := by
  let w := ∑ j, G.row j
  have he (v : Vertex m) : (∑ j, (G *ᵥ (point v - x)) j) = w ⬝ᵥ (point v - x) := by
    rw [show w = ∑ j, G.row j from rfl,sum_dotProduct]
    rfl
  simp_rw [he]
  apply (W.var w).trans
  have hh (i) : (w i)^2 ≤ b^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by unfold w; rw [Finset.sum_apply]; exact hb i) 2
  have hos := sum_le_sum (s:=univ) (fun i _ => hh i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hos
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hos (by norm_num)

/-- The law comes from Lemma 3 applied to G₁. It is independent of any
choice of the ordinary rows. Its covariance controls the two other
tests on G₀ and all normalized frame lists. -/
theorem Columns.tests53 (h : Columns G₀ G₁ L a C V s) (hx : ∀ i, |x i| ≤ 1/2)
    (hl : 2 ≤ L) (hm : Real.log ((m:ℝ)+1) ≤ 2*L) :
    ∃ W : Reserved G₁ x (1/L^60) (1/L^20) (60000*V/L^162 + 4*m/L^14),
      (∑ v, W.law v * ∑ j, (G₀ *ᵥ (point v - x)) j ^ 2) ≤ 20750*m*(6*C/s) ∧
      (∑ v, W.law v * (∑ j, (G₀ *ᵥ (point v - x)) j)^2) ≤
        20750*m*((2+68*C)*Real.log L*a)^2 ∧
      ∀ {ι : Type} [Fintype ι] (T : ι → Fin m → ℝ), (∀ i, ∑ j, (T j i)^2 ≤ 4) →
        (∑ v, W.law v * ∑ j, (T j ⬝ᵥ (point v - x))^2) ≤ 83000*m := by
  have hl' : 0 < L := by linarith
  obtain ⟨U⟩ := lemma3 G₁ x hx hl hm (fun i => (h.large i).trans_eq (by rw [← pow_mul]))
  have hbound : 60000*L^128*(G₁.rank:ℝ) + 4*m/L^14 ≤ 60000*V/L^162 + 4*m/L^14 := by
    exact add_le_add_left ((mul_le_mul_of_nonneg_left h.rank
      (by positivity : 0 ≤ 60000*L^128)).trans_eq (by field_simp)) _
  let W : Reserved G₁ x (1/L^60) (1/L^20) (60000*V/L^162 + 4*m/L^14) :=
    ⟨U.law,U.pos,U.total,U.mean,U.var,U.image.trans hbound,U.near,U.small⟩
  exact ⟨W,frame_test W G₀.row h.small,signed_test W G₀ h.signed,
    fun T hT => (frame_test W T hT).trans_eq (by ring)⟩

/-- Use the same outcome for any finite collection of nonnegative tests.
Other failure counts can be included as additional indices. -/
theorem outcome (W : Reserved G₁ x η ρ R) {ι : Type*} [Fintype ι]
    (F : ι → Vertex m → ℝ) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (hn : ∀ i v, 0 ≤ F i v)
    (he : ∀ i, ∑ v, W.law v * F i v ≤ b i) :
    ∃ v, 0 < W.law v ∧ ∀ i, F i v ≤ (Fintype.card ι:ℝ)*b i := by
  let f (v) := ∑ i, F i v/b i
  have hf : ∑ v, W.law v * f v ≤ (Fintype.card ι:ℝ) := by
    simp only [f,mul_sum,← mul_div_assoc]
    rw [sum_comm]
    have hi (i) : (∑ v, W.law v * F i v / b i) ≤ 1 := by
      rw [← sum_div,div_le_one (hb i)]
      exact he i
    simpa using sum_le_sum (s:=univ) fun i _ => hi i
  have hw : ∃ v, 0 < W.law v := by
    by_contra! h
    have hsum := sum_le_sum (s:=univ) fun v _ => h v
    rw [W.total,sum_const_zero] at hsum
    exact (by norm_num : ¬ (1:ℝ) ≤ 0) hsum
  have hv : ∃ v, 0 < W.law v ∧ f v ≤ Fintype.card ι := by
    by_contra! h
    obtain ⟨v,hv⟩ := hw
    have hh (w) (_ : w ∈ (univ : Finset (Vertex m))) :
        W.law w * (Fintype.card ι:ℝ) ≤ W.law w * f w := by
      rcases (W.pos w).eq_or_lt with hw | hw
      · rw [← hw,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (h w hw).le hw.le
    have hl := sum_lt_sum hh ⟨v,mem_univ _,mul_lt_mul_of_pos_left (h v hv) hv⟩
    rw [← sum_mul,W.total,one_mul] at hl
    exact hl.not_ge hf
  obtain ⟨v,hp,hv⟩ := hv
  exact ⟨v,hp,fun i => (div_le_iff₀ (hb i)).mp
    ((single_le_sum (f:=fun j => F j v/b j) (fun j _ => div_nonneg (hn j v) (hb j).le)
      (mem_univ i)).trans hv)⟩

end Slicing.Manuscript.Fall
end
end
