module

public import Slicing.PaperReservedAcross

@[expose] public section

/-! # §7. Equation (40) for a sequence of successful signed restrictions -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation
open Finset
variable {N n k m : ℕ} {I : ℕ → Type*} {κ : Type*} {C D : ℝ} {hD : 1 < D}
  (p : ∀ i, Preparation N n k (I i)) (v : ∀ i, (p i).Stop hD)
  (edges : ∀ i, i+1 < m → Across (v i) (p (i+1)))
  (hC : ∀ i < m, (p i).r.C = C)

include edges hC

/-- The count on any prefix of late preparations, including a last
preparation that need not yet have an outgoing signing. -/
theorem eq40 (hc : C ≤ L N) (hT : T N^300 ≤ L N)
    (first : (p 0).s.q.lateStart = (p 0).s.q.now+1)
    (births : ℕ → Finset (Fin k))
    (hb : ∀ i ∈ (p 0).s.q.I, (p 0).s.q.phaseOne i = false → (p 0).s.q.h i = 1 →
      ((p 0).s.q.G i).rows ⊆ births ((p 0).s.q.G i).birth.step) :
    let Mearly1 := ∑ t ∈ range (p 0).s.q.now, 2*(p 0).s.q.pAt t * ((births t).card:ℝ)
    (∑ i ∈ range m, (((p i).r.F₁ \ (v i).K).card:ℝ)) ≤
      L N * (∑ i ∈ range m, listSq (p i).o (p i).r.F₁ (v i).K (p i).old) +
      optionalBound (range m) (fun i => (p i).o) (fun i => (p i).final) (202*max 1 C)
        D Mearly1 (fun i => (v i).K) := by
  intro Mearly1
  have he : 0 ≤ Mearly1 := by
    apply sum_nonneg
    intro t ht
    have := (p 0).s.q.price_pos t (mem_range.mp ht).le
    positivity
  refine optional_count (F:=fun i => (p i).r.F₁) (old:=fun i => (p i).old)
    (fun i hi => (hC i hi) ▸ (p i).prepared) (fun i _ => (p i).s.q.hm')
    (fun i _ => (v i).sub) (fun i hi => (edges i hi).retain) he (fun _ => ?_) ?_
  · exact early_one (p 0).r (p 0).phase (p 0).pos (p 0).plateau first births hb
  · intro i hi
    rw [← hC i hi]
    exact (v i).single ((hC i hi).trans_le hc) hT

/-- The old-age mass immediately following (40). The collection indexed by
B includes the failed assignments from both phases before this prefix. -/
theorem old_mass (first : (p 0).s.q.lateStart = (p 0).s.q.now+1)
    (B : Finset κ) (W : κ → ℝ) (R : κ → Finset (Fin k))
    (hw : ∀ t ∈ B, 0 ≤ W t)
    (hb : ∀ l ∈ (p 0).r.labels, ∃ t ∈ B, ((p 0).r.proposedGroup l).rows ⊆ R t ∧
      ((p 0).r.proposedGroup l).birth.weight N = W t) :
    (∑ i ∈ range m, ∑ j ∈ entry (p i).r, onSq (p i).o (p i).r.F₁ j) ≤
      2*max 1 C * ((∑ t ∈ B, W t * ((R t).card:ℝ)) +
         ∑ i ∈ range m, (p i).o.p*(p i).o.Q) := by
  refine entry_prefix (o:=fun i => (p i).o) (F:=fun i => (p i).r.F₁)
    (K:=fun i => (v i).K) (E:=fun i => entry (p i).r) (fun i _ => (v i).sub)
    (sum_nonneg (fun t ht => mul_nonneg (hw t ht) (Nat.cast_nonneg _))) ?_ ?_
  · intro hm
    rw [← hC 0 hm]
    exact first_entry (p 0).r (p 0).phase (p 0).pos (p 0).plateau first B W R hw hb
  intro i hi
  rw [← hC i (Nat.lt_of_succ_lt hi)]
  exact (edges i hi).enter

end Slicing.Paper.Correction.Dyadic.Preparation
end
end

@[expose] public section

/-! # §§7, 9. Signing on the same surviving face used in (40) -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation
open Finset Tests Reserved
open Slicing.Body (signingConstant)
variable {N n k : ℕ} {ι κ : Type*} {p : Preparation N n k ι}
  {z : RowWidths N} {v : p.Stop z.hd}
  {s : MaxInput N n k κ} {w : Move s.data} {S X₀ : Finset (Fin k)}
  {I : Finset (Fin n)}
  {h : v.d.Tests z.hd v.K p.final w S} {splt : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {C μ A ε H : ℝ} {P : Height.Params s.data}

set_option maxHeartbeats 1600000 in
theorem Stop.sign (hb : Bounds h splt a P X₀ p.old C A ε H)
    (hd : p.s.q.RecentDoubling)
    (heC : p.r.C ≤ C) (hC : C*T N ≤ L N)
    (hp : p.o.p = s.d.p) (hpl : p.plateau = true → s.d.a = 1/T N)
    (hr : s.q.Rows s.rows s.c₁ C μ) (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*((4:ℝ)+16)) ≤ L N)
    (hi : I ⊆ v.K) :
    ∃ q : Sys v.d z v.K I w r C μ, ∃ u : Reserved.Data (LateSign.system q) r,
      ∃ c : u.Choice, Stored h splt a p.old u ∧ Signed P A ε H c := by
  have ho : p.o = p.r.order p.phase s.d.a P.ha p.plateau := by
    have he : p.a = s.d.a := h.price
    unfold o
    congr 1
  exact hb.sign p.r p.phase p.late p.plateau ho hd p.upper heC hC hp hpl hr hΛ hlarge
    p.r.F₁ v.e v.face v.tests hi

end Slicing.Paper.Correction.Dyadic.Preparation
end
end
