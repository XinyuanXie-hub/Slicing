module

public import Slicing.Move
public import Slicing.LogIntegral

@[expose] public section

/-! A single segment bounds all positive logarithmic changes on a box. -/
noncomputable section
namespace Slicing.RealMove
open Finset
variable {n k : ℕ}

def eval (x : LogTest n k) (y : Fin n → ℝ) (j : Fin k) :=
  x.value j + ∑ i, x.normal j i * y i

def regular (x : LogTest n k) (y : Fin n → ℝ) (j : Fin k) :=
  (eval x y j)^2 + x.eps^2

theorem reg_pos (x : LogTest n k) (y : Fin n → ℝ) (j) : 0 < regular x y j :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos x.eps_pos)

def gain (x : LogTest n k) (u y : Fin n → ℝ) (j : Fin k) :=
  Real.log (regular x u j + (eval x y j)^2) - Real.log (regular x u j)

theorem gain_nn (x : LogTest n k) (u y : Fin n → ℝ) (j) : 0 ≤ gain x u y j :=
  sub_nonneg.mpr (Real.log_le_log (reg_pos _ _ _) (le_add_of_nonneg_right (sq_nonneg _)))

private theorem segment_log {a b ε : ℝ} (he : 0 < ε) :
    Real.log (a^2 + ε^2 + b^2) ≤
      Real.log (((a+b)/2)^2+((b-a)/2)^2+ε^2) + 1 := by
  have h := Real.log_le_log (by positivity : 0 < a^2 + ε^2 + b^2)
    (show a^2 + ε^2 + b^2 ≤ (((a+b)/2)^2+((b-a)/2)^2+ε^2)*2 by
      linarith only [sq_nonneg ε])
  rw [Real.log_mul (by positivity) (by norm_num)] at h
  linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem box_gain (x : LogTest n k) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ∃ u : Fin n → ℝ, (∀ i, (u i)^2 ≤ d i) ∧
      ∀ y : Fin n → ℝ, (∀ i, (y i)^2 ≤ d i) → ∑ j, gain x u y j ≤ 31 * k := by
  let r := fun i => Real.sqrt (d i)
  let C := Set.Icc (-r) r
  have box (y : Fin n → ℝ) : y ∈ C ↔ ∀ i, (y i)^2 ≤ d i := by
    simp only [C, Set.mem_Icc, Pi.le_def, Pi.neg_apply, ← forall_and, ← abs_le, r]
    exact forall_congr' fun i => by rw [Real.le_sqrt (abs_nonneg _) (hd i), sq_abs]
  have hne : C.Nonempty := ⟨0, (box _).2 (by simpa using hd)⟩
  have hcont : Continuous (logs x) := by
    change Continuous (fun y => ∑ j, Real.log (regular x y j))
    exact continuous_finsetSum _ fun j _ => Continuous.log
      (by unfold regular eval; fun_prop) fun y => (reg_pos x y j).ne'
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  refine ⟨u, (box _).mp hu, fun y hy => ?_⟩
  let g := fun j => (eval x u j + eval x y j)/2
  let z := fun j => (eval x y j - eval x u j)/2
  obtain ⟨t,ht,ht'⟩ := exists_log_shift g z 0 x.eps_pos
  rw [zero_mul, sub_zero] at ht'
  let a := (1-t)/2
  let b := (1+t)/2
  have ha : 0 ≤ a := by unfold a; linarith only [(abs_le.mp ht).2]
  have hb : 0 ≤ b := by unfold b; linarith only [(abs_le.mp ht).1]
  have hab : a+b=1 := by unfold a b; ring
  let q := a • u + b • y
  have hq : q ∈ C :=
    (convex_Icc (-r) r) hu ((box y).2 hy) ha hb hab
  have eq (j) : g j + t * z j = eval x q j := by
    simp only [g, z, eval, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, mul_left_comm (x.normal j _) a, mul_left_comm (x.normal j _) b,
      sum_add_distrib, ← mul_sum]
    unfold a b
    ring
  simp_rw [eq] at ht'
  have ht'' : (∑ j, Real.log ((g j)^2+(z j)^2+x.eps^2)) - 30 * (k:ℝ) ≤ logs x u :=
    ht'.trans (hmax hq)
  have hsum : (∑ j, Real.log (regular x u j + (eval x y j)^2)) ≤
      ∑ j, (Real.log ((g j)^2+(z j)^2+x.eps^2) + 1) :=
    sum_le_sum fun j _ => segment_log x.eps_pos
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold gain
  rw [sum_sub_distrib]
  change _ - logs x u ≤ _
  linarith only [hsum, ht'']

end Slicing.RealMove
