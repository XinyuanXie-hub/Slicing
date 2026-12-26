module

public import Slicing.PaperGaussianDisplaceNumeric

@[expose] public section

/-! # §9.1. Including the fixed test in the first space -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset Matrix LateSign OrderData Correction Slicing.Manuscript.MatrixDrop
variable {N n k m J : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ δ : ℝ} {I : Finset (Fin n)}
  {r : Proposal s.q s.rows}
  {f : Frozen k m n J} {g : ℕ → o.Component} {p : ℕ → Submodule ℝ (Lift.X (n+k))}
  {q : Setup f g p w I C μ} (input : Reserved.Data (system q) r)

theorem testRows_sq (q : Setup f g p w I C μ) (i : Fin n) (hi : i ∈ I) :
    ∑ j, (testRows f p j i)^2 ≤ 21/25 := by
  have h : normSq (testCol f p i) ≤ 21 := f.proj_column p i (q.test i hi)
  simp only [normSq,dotProduct,← sq] at h
  simp only [testRows,firstTest,div_pow,← sum_div]
  linarith only [h]

def Room := ∀ i ∈ I, ∑ j, (input.B j i)^2 ≤ 4/25

def withTest (h : Room input) : Reserved.Data (system q) r where
  __ := input
  rows := input.rows + k
  B := Fin.append input.B (testRows f p)
  hB i hi := by
    simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right]
    linarith only [h i hi,testRows_sq q i hi]

theorem withTest_includes (h : Room input) : includesTest (withTest input h) :=
  fun j => ⟨Fin.natAdd input.rows j,(Fin.append_right _ _ _).symm⟩

theorem withTest_row (h : Room input) (i : Fin input.rows) :
    (withTest input h).B (Fin.castAdd k i) = input.B i :=
  Fin.append_left _ _ _

theorem withTest_layout (h : Room input) {E : Mat n} (hL : input.Layout E δ) :
    (withTest input h).Layout E δ := by
  refine ⟨hL.orient,hL.zero_off,hL.split,?_,hL.gaussian,?_,hL.exception⟩
  · intro j hj
    obtain ⟨i,a,he,ha⟩ := hL.terminal j hj
    exact ⟨Fin.castAdd k i,a,by rw [withTest_row,he],ha⟩
  · intro j hj hj'
    obtain ⟨i,l,a,z,u,he,hz,hu,ha⟩ := hL.ordinary j hj hj'
    exact ⟨Fin.castAdd k i,l,a,z,u,by rw [withTest_row,he],hz,hu,ha⟩

def third : Reserved.Data (system q) r where
  __ := input
  B := fun j => (1/3:ℝ) • input.B j
  hB i hi := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
    linarith only [input.hB i hi]

theorem third_room : Room (third input) := by
  intro i hi
  simp only [third,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
  exact (mul_le_of_le_one_right (sq_nonneg ((1:ℝ)/3)) (input.hB i hi)).trans (by norm_num)

def augmented := withTest (third input) (third_room input)
theorem augmented_includes : includesTest (augmented input) :=
  withTest_includes _ _

theorem augmented_row (j : Fin input.rows) :
    input.B j = (3:ℝ) • (augmented input).B (Fin.castAdd k j) := by
  refine Eq.trans ?_ (congrArg (fun v => (3:ℝ) • v) (withTest_row (third input) (third_room input) j)).symm
  change _ = (3:ℝ) • ((1/3:ℝ) • input.B j)
  rw [smul_smul]
  norm_num

end Slicing.Paper.LiftEnergy
end
end

@[expose] public section

/-! # §9.1. Constructing the system and choosing the signs for (58) -/
noncomputable section
namespace Slicing.Paper.LiftEnergy
open Finset Matrix LateSign OrderData Correction
open Slicing.Body (signingConstant)
variable {N n k m : ℕ} {ι κ : Type*} {s : MaxInput N n k ι}
  {o : OrderData N n k} {μ D : ℝ} {I K : Finset (Fin n)}
  {q₀ : Groups N k κ} {x₀ : RowData n k}

set_option maxHeartbeats 1800000 in
theorem construct (w : Move s.data) (r : Proposal s.q s.rows) (l : Dyadic o)
    (hD : 1 < D) (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)
    (hn : n ≤ N) (hk : k ≤ N) (hlate : s.late = true) (hcp : 0 ≤ s.cp)
    (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (ha : 0 < s.d.a) (pl : Bool)
    (ho : o = prev.order hph s.d.a ha pl) (hd : q₀.RecentDoubling)
    (haL : 1/L N ≤ o.a) (haT : o.a ≤ 1/T N) (hC : prev.C*T N ≤ L N)
    (hp : s.d.p = 2*q₀.p) (hpl : pl = true → s.d.a = 1/T N)
    (I : Finset (Fin n)) (hJ : o.Agrees K s) (hr : s.q.Rows s.rows s.c₁ prev.C μ)
    (ht : ∀ i, ((l.chain hD incl A₀).freeze D).test i ≤ 1)
    (orientation : Fin n → ℝ) {G : Set (o.Component → Lift.X (Width n k l.last))}
    (hG : Lift.Body G)
    (hl : (Lift.law (o.scales.card+1) (Width n k l.last)).real Gᶜ ≤ 1/20)
    (hkeep : ∀ j ∈ s.q.ordinary, j ∉ prev.X ∧ s.q.rowRatio j = o.f j)
    (hmark : ∀ j ∈ s.q.ordinary, w.fall s.q.ordinary j → s.q.rowRatio j < o.fend → j ∈ r.X)
    (hAK : (l.chain hD incl A₀).A = o.restrict K)
    (P : Height.Params s.data) (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*(4+16)) ≤ L N) :
    ∃ q : Setup ((l.chain hD incl A₀).freeze D) l.group
      ((l.chain hD incl A₀).fixed D (falling w r)) w I prev.C μ,
      Stacked q 4 ∧ q.c = orientation ∧ q.A ⊆ G ∧
      ∀ input : Reserved.Data (system q) r,
      ∃ c : (augmented input).Choice, ∀ (d : LogData n k) (t : d.Test), ∃ y y',
      matchedPair c t y y' ∧
      ‖c.Yb + pairedLift q y y'‖ ≤ s.d.r/s.d.L^10 ∧
      (∀ j ∈ s.q.oldRows, |s.rows.c j ⬝ᵥ (c.Yb + pairedLift q y y')| ≤
        44*signingConstant*Real.sqrt (2*(4+16))*Real.sqrt prev.C/L N^8) ∧
      ∀ X : ℝ, 0 ≤ X →
      Energy w o t D X (energyCoeff prev.C s.c₁ r.c₁) (o.restrict K)
        (c.Yb + pairedLift q y y') := by
  obtain ⟨q,hq,hc,hA⟩ := setup_exists (I := I) w r l hD incl A₀ hn hk prev hph hl₀ ha pl ho hd haL haT
    hC hJ hr (fun i _ => ht i) orientation hG hl
  refine ⟨q,hq,hc,hA,fun input => ?_⟩
  exact choose_complete l hD incl A₀ (augmented input) (augmented_includes input)
    hlate hcp prev hph hl₀ ha pl ho hp hpl le_rfl hkeep hmark hAK hq ht P hΛ hlarge

end Slicing.Paper.LiftEnergy
end
end
