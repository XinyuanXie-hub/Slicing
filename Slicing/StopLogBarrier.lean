module

public import Slicing.StopLog

@[expose] public section

/-!
# The horizontal boundary in the two-height comparison

Use a sum of positive superharmonic functions to absorb a possible excess
on the sides of the box. Each term decays exponentially in the distance
to its own side, measured in units of the corresponding standard deviation.
-/
noncomputable section
namespace Slicing.StopLog
open Finset

variable {n d : ℕ}

def cap (m y : ℝ) := m^2 + m*y - y^2

theorem cap_lower {m y : ℝ} (hy : 0 ≤ y) (hm : y ≤ m) : m^2 ≤ cap m y := by
  unfold cap
  nlinarith only [mul_le_mul_of_nonneg_right hm hy]

theorem cap_upper (m y : ℝ) : cap m y ≤ 2*m^2 := by
  unfold cap
  nlinarith only [sq_nonneg (m - y), sq_nonneg (m + y), sq_nonneg m, sq_nonneg y]

def wall (m a b : ℝ) (i : Fin n) (x : Space n) (y : ℝ) :=
  Real.exp (a * x i + b) * cap m y

def power (U : Factor n d) (i : Fin n) := ∑ l, (U i l)^2

theorem wall_trace (U : Factor n d) (m a b : ℝ) (i : Fin n) (x : Space n) (y : ℝ) :
    Trace U x y (wall m a b i)
      (Real.exp (a*x i+b) * (a^2 * power U i * cap m y - 2)) := by
  let f := Real.exp (a*x i+b)
  refine ⟨f * (-2), fun l => cap m y * (f * (a*U i l)^2), ?_, ?_, ?_⟩
  · have h : Second (fun t => cap m (y+t)) (-2) := by
      have h₁ : Second (fun t => y+t) 0 := by simpa using Second.affine y 1
      have h₂ : Second (fun t => (y+t)^2) 2 := by simpa using Second.square y 1
      simpa [cap] using ((Second.const (m^2)).add (h₁.mul m)).sub h₂
    exact h.mul f
  · intro l
    have e : (fun t => wall m a b i (dir U x l t) y) =
        (fun t => cap m y * Real.exp ((a*x i + b) + t * (a*U i l))) := by
      funext t
      unfold wall dir
      rw [show a*(x i+t*U i l)+b = a*x i+b+t*(a*U i l) by ring, mul_comm]
    rw [e]
    exact (Second.exp _ _).mul _
  · simp_rw [mul_pow, ← mul_sum]
    unfold power f
    ring

theorem wall_bound (U : Factor n d) (m a b : ℝ) (i : Fin n) (x : Space n) (y : ℝ)
    (ha : a^2 * power U i * m^2 ≤ 1) :
    ∃ L, Trace U x y (wall m a b i) L ∧ L ≤ 0 := by
  refine ⟨_,wall_trace U m a b i x y,mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_⟩
  have hp : 0 ≤ power U i := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [ha,mul_le_mul_of_nonneg_left (cap_upper m y)
    (mul_nonneg (sq_nonneg a) hp)]

theorem wall_nn (m a b : ℝ) (i : Fin n) (x : Space n) {y : ℝ}
    (hy : 0 ≤ y) (hm : y ≤ m) :
    0 ≤ wall m a b i x y := mul_nonneg (Real.exp_pos _).le ((sq_nonneg m).trans (cap_lower hy hm))

def walls (r a : Space n) (m : ℝ) (x : Space n) (y : ℝ) :=
  ∑ i, (wall m (a i) (-(a i * r i)) i x y + wall m (-a i) (-(a i * r i)) i x y)

theorem walls_trace (U : Factor n d) (m : ℝ) (r a : Space n) (x : Space n) (y : ℝ)
    (ha : ∀ i, (a i)^2 * power U i * m^2 ≤ 1) :
    ∃ L, Trace U x y (walls r a m) L ∧ L ≤ 0 := by
  choose c hc hc' using fun i => wall_bound U m (a i) (-(a i * r i)) i x y (ha i)
  choose e he he' using fun i => wall_bound U m (-a i) (-(a i * r i)) i x y (by simpa using ha i)
  exact ⟨∑ i, (c i + e i), Trace.sum
    (f := fun i z t => wall m (a i) (-(a i * r i)) i z t + wall m (-a i) (-(a i * r i)) i z t)
    (fun i => (hc i).add (he i)),sum_nonpos fun i _ => add_nonpos (hc' i) (he' i)⟩

theorem walls_nn (m : ℝ) (r a : Space n) (x : Space n) {y : ℝ} (hy : 0 ≤ y) (hm : y ≤ m) :
    0 ≤ walls r a m x y :=
  sum_nonneg fun _ _ => add_nonneg (wall_nn _ _ _ _ _ hy hm) (wall_nn _ _ _ _ _ hy hm)

theorem walls_side (m : ℝ) (r a : Space n) (x : Space n) {y : ℝ} (hy : 0 ≤ y) (hm : y ≤ m)
    (hs : ∃ i, |x i| = r i) :
    m^2 ≤ walls r a m x y := by
  obtain ⟨i,hi⟩ := hs
  have h : m^2 ≤ wall m (a i) (-(a i*r i)) i x y + wall m (-a i) (-(a i*r i)) i x y := by
    rcases le_total 0 (x i) with hp | hp
    · refine le_add_of_le_of_nonneg ?_ (wall_nn _ _ _ _ _ hy hm)
      rw [abs_of_nonneg hp] at hi
      simpa [wall,hi] using (show m^2 ≤ wall m (a i) (-(a i*r i)) i x y by
        simpa [wall,hi] using (cap_lower hy hm))
    · refine le_add_of_nonneg_of_le (wall_nn _ _ _ _ _ hy hm) ?_
      rw [abs_of_nonpos hp] at hi
      rw [wall, neg_mul, ← mul_neg, hi, add_neg_cancel, Real.exp_zero, one_mul]
      exact cap_lower hy hm
  exact h.trans (single_le_sum (f := fun j =>
      wall m (a j) (-(a j*r j)) j x y + wall m (-a j) (-(a j*r j)) j x y)
    (fun _ _ => add_nonneg (wall_nn _ _ _ _ _ hy hm) (wall_nn _ _ _ _ _ hy hm)) (mem_univ i))

theorem walls_at_zero (m : ℝ) (r a : Space n) (y : ℝ) :
    walls r a m 0 y ≤ 4*m^2 * ∑ i, Real.exp (-(a i*r i)) := by
  rw [mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  simp only [wall,Pi.zero_apply,mul_zero,zero_add]
  linarith only [mul_le_mul_of_nonneg_left (cap_upper m y) (Real.exp_pos (-(a i*r i))).le]

/-- Maximum principle with bounds at the two heights and exponential suppression
of the contribution of all horizontal boundaries. The rate aᵢ may be taken to be
the reciprocal of m times the standard deviation of coordinate i. -/
theorem two_heights (U : Factor n d) (r a : Space n) {m D : ℝ}
    (hm : 0 < m) (hd : 0 ≤ D) (hr : ∀ i, 0 ≤ r i)
    (ha : ∀ i, (a i)^2 * power U i * m^2 ≤ 1)
    (F : Space n → ℝ → ℝ)
    (hc : Continuous (fun p : Space n × ℝ => F p.1 p.2))
    (ht : ∀ x y, inside r x → 0 ≤ y → y ≤ m → ∃ L, Trace U x y F L ∧ 0 ≤ L)
    (h₀ : ∀ x, inside r x → F x 0 ≤ 0)
    (h₁ : ∀ x, inside r x → F x m ≤ 0)
    (hside : ∀ x y, inside r x → 0 ≤ y → y ≤ m → (∃ i, |x i| = r i) → F x y ≤ D)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ m) :
    F 0 s ≤ 4*D * ∑ i, Real.exp (-(a i*r i)) := by
  let q := D / m^2
  have hq : 0 ≤ q := by unfold q; positivity
  have he : q*m^2 = D := div_mul_cancel₀ _ (by positivity)
  have h : F 0 s - q * walls r a m 0 s ≤ 0 := by
    refine box_maximum U r m (fun x y => F x y - q * walls r a m x y)
      (hc.sub ?_) ?_ ?_ (z := 0) (s := s) (by intro i; simpa using hr i) hs hs'
    · unfold walls wall cap
      fun_prop
    · intro x y hx hy hy'
      obtain ⟨L,hL,hL'⟩ := ht x y hx hy hy'
      obtain ⟨W,hW,hW'⟩ := walls_trace U m r a x y ha
      exact ⟨_,hL.sub (hW.mul q),sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hq hW').trans hL')⟩
    · intro x y hx hy hy' h
      have hn := mul_nonneg hq (walls_nn m r a x hy hy')
      apply sub_nonpos.mpr
      rcases h with rfl | rfl | h
      · exact (h₀ x hx).trans hn
      · exact (h₁ x hx).trans hn
      · exact (hside x y hx hy hy' h).trans (he ▸
          (mul_le_mul_of_nonneg_left (walls_side m r a x hy hy' h) hq) :
          D ≤ q * walls r a m x y)
  refine (sub_nonpos.mp h).trans ((mul_le_mul_of_nonneg_left (walls_at_zero m r a s) hq).trans_eq ?_)
  rw [← he]
  ring

end Slicing.StopLog
