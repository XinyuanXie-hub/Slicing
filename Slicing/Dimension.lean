module

public import Slicing.Minimum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Parameters along a counterexample sequence, with the actual number of planes. -/
noncomputable section
open Filter
namespace Slicing

def L (n : ℕ) := Real.log n
def T (n : ℕ) := Real.log (L n)
def H (n : ℕ) := Real.sqrt (L n) * T n
def deficit (n k : ℕ) : ℝ := n / ((k : ℝ) * H n)
def StrongBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * n / (Real.sqrt (Real.log n) * Real.log (Real.log n)) ≤ S n

theorem tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_T : Tendsto T atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L

theorem H_pos {n : ℕ} (hl : 0 < L n) (ht : 0 < T n) : 0 < H n :=
  mul_pos (Real.sqrt_pos.2 hl) ht

theorem countersequence (h : ¬StrongBound) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
      Tendsto (fun m => deficit (d m) (S (d m))) atTop atTop := by
  have bad (m : ℕ) : ∃ n : ℕ, m ≤ n ∧ (m : ℝ) ≤ deficit n (S n) := by
    let c := (1 : ℝ) / (m + 1)
    have hc : 0 < c := by unfold c; positivity
    have freq : ∃ᶠ n : ℕ in atTop, (S n : ℝ) < c * n / H n := by
      by_contra hh
      apply h
      refine ⟨c, hc, ?_⟩
      simpa only [not_frequently, not_lt, H, L, T] using hh
    obtain ⟨n, hn, hm, hn0, hl, ht⟩ :=
      (freq.and_eventually ((eventually_ge_atTop m).and
        ((eventually_gt_atTop 0).and ((tendsto_L.eventually (eventually_gt_atTop 0)).and
          (tendsto_T.eventually (eventually_gt_atTop 0)))))).exists
    have hs : 0 < (S n : ℝ) := by exact_mod_cast S_pos hn0
    have hp := mul_pos hs (H_pos hl ht)
    refine ⟨n, hm, (le_div_iff₀ hp).2 ?_⟩
    have hs' := (lt_div_iff₀ (H_pos hl ht)).1 hn
    rw [show c * (n : ℝ) = n / (m + 1 : ℝ) by unfold c; ring] at hs'
    have hsm := (lt_div_iff₀ (show 0 < (m : ℝ) + 1 by positivity)).1 hs'
    nlinarith
  choose d hd using bad
  exact ⟨d, tendsto_atTop_mono (fun m => (hd m).1) tendsto_id,
    tendsto_atTop_mono (fun m => (hd m).2) tendsto_natCast_atTop_atTop⟩

end Slicing
