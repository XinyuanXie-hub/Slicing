module

public import Slicing.Basic
public import Mathlib.Tactic.NthRewrite

@[expose] public section

/-! The second and fourth moments of a sum of independent signs,
in counting measure. Pairing each vertex with its flip cancels the
odd terms, including when a coefficient is zero. -/

namespace Slicing.Rad
open Finset
open scoped BigOperators
variable {n : ℕ}

private theorem pair (s : Finset (Fin n)) (v : Fin n → ℝ) (i : Fin n) (hi : i ∉ s)
    (p : ℕ) :
    2 * (∑ x : Vertex n, (∑ j ∈ insert i s, v j * point x j)^p) =
    ∑ x : Vertex n, ((v i + (∑ j ∈ s, v j * point x j))^p +
      (-v i + (∑ j ∈ s, v j * point x j))^p) := by
  let f (x : Vertex n) := (∑ j ∈ insert i s, v j * point x j)^p
  have hperm : ∑ x : Vertex n, f (flipAt x i) = ∑ x, f x :=
    Equiv.sum_comp (Function.Involutive.toPerm (fun x : Vertex n => flipAt x i)
      (by intro x; simp [flipAt])) f
  change 2 * (∑ x, f x) = _
  rw [two_mul]
  nth_rw 2 [← hperm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have inv : (∑ j ∈ s, v j * point (flipAt x i) j) = ∑ j ∈ s, v j * point x j := by
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simp [point, flipAt, Function.update_of_ne hji]
  simp only [f, sum_insert hi, inv]
  have neg : point (flipAt x i) i = -point x i := by
    simp only [point, flipAt, Function.update_self]
    cases x i <;> simp
  rw [neg]
  cases h : x i <;> simp only [point, h] <;> simp [add_comm]

theorem moments (v : Fin n → ℝ) (s : Finset (Fin n)) :
    (∑ x : Vertex n, (∑ i ∈ s, v i * point x i)^2) =
      (Fintype.card (Vertex n) : ℝ) * (∑ i ∈ s, (v i)^2) ∧
    (∑ x : Vertex n, (∑ i ∈ s, v i * point x i)^4) =
      (Fintype.card (Vertex n) : ℝ) *
        (3 * (∑ i ∈ s, (v i)^2)^2 - 2 * ∑ i ∈ s, (v i)^4) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let z (x : Vertex n) := ∑ j ∈ s, v j * point x j
    have eq2 (x : Vertex n) : (v i + z x)^2 + (-v i + z x)^2 =
        2 * (v i)^2 + 2 * (z x)^2 := by ring
    have eq4 (x : Vertex n) : (v i + z x)^4 + (-v i + z x)^4 =
        2 * (v i)^4 + 12 * (v i)^2 * (z x)^2 + 2 * (z x)^4 := by ring
    have h2 := pair s v i hi 2
    have h4 := pair s v i hi 4
    unfold z at eq2 eq4
    simp_rw [eq2] at h2
    simp_rw [eq4] at h4
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ih.1, ih.2] at h2 h4
    constructor
    · rw [sum_insert hi (f := fun j => v j ^ 2)]
      linarith only [h2]
    · rw [sum_insert hi (f := fun j => v j ^ 2), sum_insert hi (f := fun j => v j ^ 4)]
      linarith only [h4]

theorem second (v : Fin n → ℝ) :
    (∑ x : Vertex n, (∑ i, v i * point x i)^2) =
      (Fintype.card (Vertex n) : ℝ) * (∑ i, (v i)^2) :=
  (moments v univ).1

theorem fourth (v : Fin n → ℝ) :
    (∑ x : Vertex n, (∑ i, v i * point x i)^4) ≤
      (Fintype.card (Vertex n) : ℝ) * (3 * (∑ i, (v i)^2)^2) := by
  rw [(moments v univ).2]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

end Slicing.Rad
