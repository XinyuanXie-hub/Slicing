module

public import Slicing.PaperGaussianDisplaceNumeric

@[expose] public section

/-! # §9.1. Simultaneous readiness from (31), (32) and the initial marking rule. -/
noncomputable section
namespace Slicing.Paper.Reserved.Data.Choice
open Matrix Finset LateSign Slicing.Manuscript.MatrixDrop
open Slicing.Manuscript.MatrixDrop.TwoChains
open Slicing.Body (signingConstant)
variable {N n k b m l : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ : ℝ} {J : Finset (Fin n)}
  {q : System w o J C μ b} {r : Proposal s.q s.rows} {p : Data q r} (c : p.Choice)
  {x : InsertionTest N n k m l} {t : x.pair.Split w.V} {X₀ : Finset (Fin k)} {G : ℝ} {M A δ ε₁ K F : ℝ}


theorem actual_ready_of_tail {C₃₂ : ℝ} (hr : x.Realizes w) (hp : p.Packing x)
    (h : InsertionTest.Aligned p x t X₀ δ)
    (P : Height.Params s.data) (z : RowWidths N) (hz : z.D = p.D)
    (hl : s.late = true) (hDr : P.drad = 1) (hcp : 0 ≤ s.cp) (hoa : o.a = s.d.a)
    (hC : 0 ≤ C₃₂) (hM : FallMoments.coefficient C₃₂ r.c₁ ≤ M)
    (hA : 9*reserveCoeff p.reserveFactor C p.K M s.q.M ≤ A)
    (hα : P.α⁻¹ ≤ A) (hδ : 0 ≤ δ) (hδ' : δ ≤ T N*L N^(-9/5:ℝ))
    (he : s.d.ε = 1/(N:ℝ)^10) (hc : 4/r.c₁ ≤ T N)
    (hphase : r.phaseOne = false) (hprice : 8*(r.C*s.q.p*s.q.mStar) ≤ (N:ℝ)^6)
    (h32 : FallMoments.Tail w.Z (L N^3) (C₃₂*w.V))
    (hI : r.I s.q.mStar ⊆ X₀) (hs : p.steep ⊆ X₀)
    (hn : ∀ j ∈ s.q.ordinary \ X₀, 1/4 ≤ ∑ i ∈ r.F₁, (s.d.v j i)^2)
    (hchain : 1 + 96*(comparisonConstant x.C)^2 ≤ F)
    (hF : (4*signingConstant)^2*M*s.q.M ≤ F) (hQ : chainCoeff F ≤ A)
    (hsmall : ε₁ ≤ 1) (hk : r.C ≤ K)
    (hrate : totalRate p.l₀ p.δ p.κ p.cw p.K (L N) ≤ ε₁/2)
    (hε : (65*A)/T N^(varsigma N p.D) ≤ ε₁/2)
    (hG : G + (32*x.pair.C^2+4*x.pair.C) ≤ K*(65*A))
    (hbase : ((X₀ \ p.incoming.deferred).card:ℝ) ≤
      K*(s.d.a*w.V/(s.q.M*T N)) + s.dFail w o p.D G) :
    (c.parts (x.beginAt 1 *ᵥ c.ξ)).Ready o z A P.θ δ ε₁ K := by
  obtain ⟨hcount,h₁,h₂⟩ := FallMoments.eq35 (H:=p.incoming.prot)
    P.ha p.hd hphase he hprice hC hM h32 h.initial hI hn hs
  have hs' : p.steep ⊆ r.X := by
    rw [h.marks]
    exact hs.trans subset_union_left
  have hM' : 0 ≤ M := le_trans (le_trans (by positivity : 0 ≤ 5*C₃₂) (le_max_left _ _)) hM
  intro Y I ε B hB
  exact c.actual_ready hr hp h P z hz hl hDr hcp hoa hM' hA hα hδ hδ' he hs' hc hcount h₁ h₂
    hchain hF hQ hsmall hk hrate hε hG hbase B hB

end Slicing.Paper.Reserved.Data.Choice
end
end
