module

public import Slicing.SecondStep

@[expose] public section

/-! # What the first two signed restrictions imply for a cover
At the rounded vertex only exceptional planes can slice a free edge.
All tests in the allowance are on the same signed face. -/
noncomputable section
namespace Slicing.Manuscript
open Finset Filter
variable {n k l : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}
variable {s : FirstStep a b c l} {K : ℝ}

namespace SecondStep
variable (w : SecondStep s K)

theorem rounded (heta : c.C*eta2 n k ≤ (1/100:ℝ)^2) :
    ∃ v : Vertex n, (∀ i ∈ w.q.pins, point v i = w.r.x i) ∧
      ∀ i ∉ w.q.pins, ∀ j : Fin k,
        score (a j) (b j) (point v) * score (a j) (b j) (point (flipAt v i)) < 0 →
          j ∈ w.r.E := by
  have hi (i) : |w.r.x i| ≤ 1 := by
    by_cases h : i ∈ w.q.pins
    · exact (w.r.pinned i h).le
    · exact (w.r.small i h).trans (by norm_num)
  obtain ⟨v,hv,hr⟩ := partial_round (a:=a) (b:=b) (R:=univ \ w.r.E)
    hi w.r.pinned (fun j hj => w.separated j (mem_sdiff.mp hj).2)
    (fun i hi => (w.columns i hi).trans heta)
  refine ⟨v,hv,fun i h j hj => ?_⟩
  by_contra he
  exact hj.not_ge (hr i h j (mem_sdiff.mpr ⟨mem_univ _,he⟩))

theorem required (heta : c.C*eta2 n k ≤ (1/100:ℝ)^2) (hcov : Covers a b) :
    1 ≤ w.d.joint ∧ w.r.E.Nonempty ∧
    ∃ v : Vertex n, (∀ i ∈ w.q.pins, point v i = w.r.x i) ∧
      ∀ i ∉ w.q.pins, ∃ j ∈ w.r.E,
        score (a j) (b j) (point v) * score (a j) (b j) (point (flipAt v i)) < 0 := by
  obtain ⟨v,hv,hr⟩ := w.rounded heta
  have hn : w.r.E.Nonempty := by
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, i ∈ w.q.pins from fun h => w.r.free (eq_univ_of_forall h))
    obtain ⟨j,hj⟩ := hcov v i
    exact ⟨j,hr i hi j hj⟩
  refine ⟨le_of_not_gt (fun h => hn.ne_empty (w.d.no_exceptions h)),hn,v,hv,?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := hcov v i
  exact ⟨j,hr i hi j hj,hj⟩

end SecondStep

theorem cover_after_two {d k : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hk : ∀ i, 0 < k i) (hD : Tendsto (fun i => deficit (d i) (k i)) atTop atTop) :
    ∃ (c : Constants) (l : ℕ), ∀ᶠ i in atTop,
      ∀ (a : Fin (k i) → Fin (d i) → ℝ) (b : Fin (k i) → ℝ),
        Covers a b → (∀ j r, a j r ≠ 0) → ∃ (s : FirstStep a b c l)
          (w : SecondStep s 1), 1 ≤ w.d.joint ∧ w.r.E.Nonempty ∧
          ∃ v : Vertex (d i), (∀ r ∈ w.q.pins, point v r = w.r.x r) ∧
          ∀ r ∉ w.q.pins, ∃ j ∈ w.r.E,
            score (a j) (b j) (point v) * score (a j) (b j) (point (flipAt v r)) < 0 := by
  obtain ⟨c,l,hr⟩ := second_restriction_along hd hk hD
  have hη := (eta2_zero hd hD).const_mul c.C
  rw [mul_zero] at hη
  refine ⟨c,l,?_⟩
  filter_upwards [hr,hη.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < (1/100:ℝ)^2))]
    with i hi hsmall
  intro a b hcov ha
  obtain ⟨s,h⟩ := hi a b ha
  obtain ⟨w⟩ := h 1 zero_le_one (by norm_num)
  exact ⟨s,w,w.required hsmall.le hcov⟩

end Slicing.Manuscript
