module

public import Slicing.StopLogBarrier

@[expose] public section

/-!
# The fixed covariance comparison at the two heights

A deterministic analogue of stopping at the first exit from (0,m) in §5.1.
The same bound applies to every finite number of affine forms, with one
linear form and one squared-norm penalty common to the two endpoint tests.
-/
noncomputable section
namespace Slicing.StopLog
open Finset
variable {n d k : ℕ}

def logs (U : Factor n d) (u : Fin k → Space n) (b : Fin k → ℝ) (ε : ℝ)
    (x : Space n) (y : ℝ) := ∑ j, row U (u j) (b j) ε x y

theorem logs_trace (U : Factor n d) (u : Fin k → Space n) (b : Fin k → ℝ)
    {ε : ℝ} (he : 0 < ε) (x : Space n) (y : ℝ) :
    ∃ L, Trace U x y (logs U u b ε) L ∧ 0 ≤ L := by
  refine ⟨_, Trace.sum (f := fun j => row U (u j) (b j) ε)
    (c := fun j => 4 * ε^2 * variance U (u j) / (scoreSq U (u j) (b j) ε x y)^2)
    (fun j => row_trace U (u j) (b j) he x y), sum_nonneg fun j _ => ?_⟩
  have hv := variance_nn U (u j)
  positivity

theorem score_pos (U : Factor n d) (u : Space n) (b : ℝ) {ε : ℝ}
    (he : 0 < ε) (x : Space n) (y : ℝ) :
    0 < scoreSq U u b ε x y := by
  have hv := variance_nn U u
  unfold scoreSq
  positivity

theorem logs_continuous (U : Factor n d) (u : Fin k → Space n) (b : Fin k → ℝ)
    {ε : ℝ} (he : 0 < ε) :
    Continuous (fun t : Space n × ℝ => logs U u b ε t.1 t.2) := by
  unfold logs row
  apply continuous_finsetSum
  intro j _
  apply Continuous.log
  · unfold scoreSq lin
    fun_prop
  exact fun _ => (score_pos U (u j) (b j) he _ _).ne'

theorem logs_mono (U : Factor n d) (u : Fin k → Space n) (b : Fin k → ℝ)
    {ε : ℝ} (he : 0 < ε) (x : Space n) {y m : ℝ} (hy : 0 ≤ y) (hm : y ≤ m) :
    logs U u b ε x y ≤ logs U u b ε x m := by
  refine sum_le_sum fun j _ => Real.log_le_log (score_pos U _ _ he _ _) ?_
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hm 2) (variance_nn U (u j))) le_rfl)

def total (U : Factor n d) := ∑ i, power U i

theorem total_nn (U : Factor n d) : 0 ≤ total U :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

def penalty (c : Space n) (p : ℝ) (x : Space n) :=
  lin c x + p * ∑ i, (x i)^2

def majorant (U : Factor n d) (c : Space n) (p m A B : ℝ)
    (x : Space n) (y : ℝ) :=
  penalty c p x + (A + B*y) + p*total U * (m*y - y^2)

theorem majorant_trace (U : Factor n d) (c : Space n) (p m A B : ℝ)
    (x : Space n) (y : ℝ) :
    Trace U x y (majorant U c p m A B) 0 := by
  have hlin : Trace U x y (fun z _ => lin c z) 0 := by
    simpa [lin] using (Trace.sum (U := U) (x := x) (y := y)
      (f := fun i z _ => c i * z i) (c := fun i => c i * 0)
      (fun i => (Trace.coord i).mul (c i)))
  have hsq : Trace U x y (fun z _ => ∑ i, (z i)^2) (2 * total U) := by
    simp only [total, power, mul_sum]
    exact Trace.sum (f := fun i z _ => (z i)^2) (fun i => by
      simpa only [mul_sum] using (Trace.coord_sq (U := U) (x := x) (y := y) i))
  have h1 : Trace U x y (fun _ t => t) 0 := Trace.height
  have h2 : Trace U x y (fun _ t => t^2) 2 := Trace.height_sq
  have h := ((hlin.add (hsq.mul p)).add ((Trace.const A).add (h1.mul B))).add
    (((h1.mul m).sub h2).mul (p * total U))
  convert h using 1
  · rfl
  · ring

/-- The two endpoint inequalities imply the interior comparison.
The extra term decays exponentially with the available horizontal radii.
No hypothesis is imposed on the vertical sides of the box. -/
theorem fixed_covariance (U : Factor n d) (u : Fin k → Space n) (b : Fin k → ℝ)
    (r a c : Space n) {p m ε : ℝ} (A B : ℝ)
    (he : 0 < ε) (hp : 0 ≤ p) (hm : 0 < m)
    (hr : ∀ i, 0 ≤ r i) (ha : ∀ i, (a i)^2 * power U i * m^2 ≤ 1)
    (hlo : ∀ x, inside r x → logs U u b ε x 0 ≤ penalty c p x + A)
    (hhi : ∀ x, inside r x → logs U u b ε x m ≤ penalty c p x + (A+B*m))
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ m) :
    logs U u b ε 0 s ≤ A + B*s + p*total U * (s*(m-s)) +
      4 * max 0 (B*m) * ∑ i, Real.exp (-(a i*r i)) := by
  let F := fun x y => logs U u b ε x y - majorant U c p m A B x y
  have h : F 0 s ≤ 4 * max 0 (B*m) * ∑ i, Real.exp (-(a i*r i)) := by
    refine two_heights U r a hm (le_max_left _ _) hr ha F
      ((logs_continuous U u b he).sub ?_) ?_ ?_ ?_ ?_ hs hs'
    · unfold majorant penalty lin
      fun_prop
    · intro x y _ _ _
      obtain ⟨L,h,hL⟩ := logs_trace U u b he x y
      exact ⟨_,h.sub (majorant_trace U c p m A B x y), by rwa [sub_zero]⟩
    · intro x hx
      apply sub_nonpos.mpr
      simpa [majorant] using hlo x hx
    · intro x hx
      apply sub_nonpos.mpr
      simpa [majorant,pow_two] using hhi x hx
    · intro x y hx hy hy' _
      have huv := (logs_mono U u b he x hy hy').trans (hhi x hx)
      have hcost : 0 ≤ p*total U * (m*y - y^2) :=
        mul_nonneg (mul_nonneg hp (total_nn U)) (sub_nonneg.mpr (by
          rw [sq]; exact mul_le_mul_of_nonneg_right hy' hy))
      have hslope : B*m - B*y ≤ max 0 (B*m) := by
        rcases le_total B 0 with hB | hB
        · exact (sub_nonpos.mpr (mul_le_mul_of_nonpos_left hy' hB)).trans (le_max_left _ _)
        · exact (sub_le_self _ (mul_nonneg hB hy)).trans (le_max_right _ _)
      unfold F majorant
      linarith only [huv,hcost,hslope]
  have hz : penalty c p 0 = 0 := by simp [penalty,lin]
  unfold F majorant at h
  rw [hz,zero_add] at h
  linarith only [h]

/-- Height one, with the upper allowance stated as a separate constant.
The coefficient on the upper allowance is 1/m and the squared-norm correction
is exactly (m−1) times the trace of the covariance. -/
theorem from_one (U : Factor n d) (u : Fin k → Space n) (b : Fin k → ℝ)
    (r a c : Space n) {p m ε : ℝ} (A C : ℝ)
    (he : 0 < ε) (hp : 0 ≤ p) (hm : 1 ≤ m)
    (hr : ∀ i, 0 ≤ r i) (ha : ∀ i, (a i)^2 * power U i * m^2 ≤ 1)
    (hlo : ∀ x, inside r x → logs U u b ε x 0 ≤ penalty c p x + A)
    (hhi : ∀ x, inside r x → logs U u b ε x m ≤ penalty c p x + C) :
    logs U u b ε 0 1 ≤ A + (C-A)/m + p*total U * (m-1) +
      4 * max 0 (C-A) * ∑ i, Real.exp (-(a i*r i)) := by
  have hm' := zero_lt_one.trans_le hm
  have eh := div_mul_cancel₀ (C-A) hm'.ne'
  have h := fixed_covariance U u b r a c A ((C-A)/m) he hp hm' hr ha hlo
    (by intro x hx; rw [eh,add_sub_cancel]; exact hhi x hx) zero_le_one hm
  simpa only [eh, mul_one,one_mul] using h

end Slicing.StopLog
