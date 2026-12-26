module

public import Slicing.PaperFollowBad

@[expose] public section

/-! # §11. The positive term in (16) at an arbitrary late stage -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.LateNode
open Finset
open scoped Classical
variable {f : Family} {z : RowWidths f.n} {Λ₀ C C' A H ε c₁ : ℝ}
  {A₁ R K₀ C₀ C₁ C₂ K : ℝ}
  {a : LateNode f z Λ₀ C C' A H ε c₁}

/-- One choice precedes the universal quantifier over the outgoing tests. -/
theorem eq16 (rates : a.Rates A₁ R K₀ C₀ C₁ C₂) (he : a.ExitBounds K C₂)
    (w : Move a.s.data) (size : ∀ y : a.b.Bundle w, y.g.marks.J.card < a.face.card) :
    ∃ (y : a.b.Bundle w) (q : a.Result y C₀),
      ∀ t : (q.u.withLinear63 a.p.o ∅ q.Yb (q.u.nextData a.b.schedule.rates)).Test,
      t.gap = 0 →
        1/200*w.stepTerms + 1/200*a.s.d.a*a.s.d.p*t.N ≤ q.f.Cs a.p.o z.D C₀ := by
  obtain ⟨y⟩ := a.bundle w
  obtain ⟨q⟩ := a.sign y (size y) rates
    (y.all_exits a.birth he.large he.radius he.pi he.phi he.tau)
  refine ⟨y,q,fun t ht => ?_⟩
  have h := q.eq16 t ht
  change 1/200*w.stepTerms + 1/200*(if a.s.late then 1 else 0)*a.s.d.a*a.s.d.p*t.N ≤ _ at h
  rw [ite_eq_left a.b.law.late, mul_one] at h
  exact h

end Slicing.Paper.Correction.Dyadic.LateNode
end
end
