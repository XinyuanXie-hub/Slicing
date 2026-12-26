module

public import Slicing.PaperAllowance
public import Slicing.Move

@[expose] public section

/-! # Section 1, pages 3–4. The displacement in (9)
The two score penalties are functions of the new point. Their row lists
stay fixed during the maximization. The Pi norm is the sup norm, and
the squared Euclidean norm is the sum of coordinate squares. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix
variable {n k : ℕ}

structure MoveData (n k : ℕ) where
  d : LogData n k
  x : Fin n → ℝ
  B : ℝ
  finalRange : Bool
  Phi : (Fin n → ℝ) → ℝ
  Pi : (Fin n → ℝ) → ℝ

namespace MoveData
variable (m : MoveData n k)

/-- Affine scores on the face, recovered from their values at x. -/
def scoreAt (y : Fin n → ℝ) (j : Fin k) := m.d.ell j + m.d.v j ⬝ᵥ (y - m.x)

theorem scoreAt_move (D : Fin n → ℝ) (j : Fin k) :
    m.scoreAt (m.x + D) j = m.d.ell j + m.d.v j ⬝ᵥ D := by
  rw [scoreAt,add_sub_cancel_left]

def P (Y : Fin n → ℝ) :=
  if m.finalRange then m.B * (8*max (‖Y‖/m.d.r - 3/4) 0) ^ (20*m.d.T)
  else 256*m.B * max (‖Y‖/m.d.r - 3/4) 0 ^ 2

def penalties (Y : Fin n → ℝ) := m.P Y + m.Phi (m.x+Y) + m.Pi (m.x+Y)

def objective (Y : Fin n → ℝ) :=
  m.d.Fx Y 0 - m.d.A Y - 3/2*m.d.a*m.d.p*(∑ i, (Y i)^2) -
    m.P Y - m.Phi (m.x+Y) - m.Pi (m.x+Y)

theorem P_before (hf : m.finalRange = false) :
    m.P = RealMove.radial m.B m.d.r 16 2 := by
  funext Y
  simp only [P,hf,Bool.false_eq_true,ite_false,RealMove.radial]
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  norm_num
  ring

theorem P_final (hf : m.finalRange = true) :
    m.P = RealMove.radial m.B m.d.r 8 (20*m.d.T) := by
  funext Y
  simp only [P,hf,ite_true,RealMove.radial]

theorem continuous_P (hT : 0 ≤ m.d.T) : Continuous m.P := by
  cases hf : m.finalRange with
  | false =>
    rw [m.P_before hf]
    exact RealMove.continuous_radial (by norm_num)
  | true =>
    rw [m.P_final hf]
    exact RealMove.continuous_radial (by positivity)

theorem continuous_penalties (hT : 0 ≤ m.d.T)
    (hPhi : Continuous m.Phi) (hPi : Continuous m.Pi) :
    Continuous m.penalties := by
  have hp := m.continuous_P hT
  unfold penalties
  fun_prop

theorem Fx_zero (Y : Fin n → ℝ) :
    m.d.Fx Y 0 = RealMove.logs m.d.test Y := by
  simp [LogData.Fx,Frame.quad,RealMove.logs,LogData.test,dotProduct]

/-- One copy of ap occurs in the test payoff. The other half gives
the coefficient 3/2 in the displayed formula (9). -/
theorem objective_eq (Y : Fin n → ℝ) :
    m.objective Y = RealMove.objective m.d.allowance m.penalties Y := by
  rw [objective,m.Fx_zero,m.d.linear_eval,RealMove.objective_eq]
  change RealMove.logs m.d.test Y - _ - _ - _ - _ - _ =
    RealMove.logs m.d.test Y - (∑ i, m.d.test.slope i * Y i) -
      3/2*(m.d.a*m.d.p) * (∑ i, (Y i)^2) - m.penalties Y
  unfold penalties
  ring

theorem box_iff (Y : Fin n → ℝ) :
    ‖Y‖ ≤ m.d.r ↔ ∀ i, |Y i| ≤ m.d.allowance.test.rad := by
  simp only [pi_norm_le_iff_of_nonneg m.d.r_nn,Real.norm_eq_abs,LogData.allowance,LogData.test]

end MoveData

structure Move (m : MoveData n k) where
  Dstar : Fin n → ℝ
  feasible : ‖Dstar‖ ≤ m.d.r
  maximal : ∀ Y, ‖Y‖ ≤ m.d.r → m.objective Y ≤ m.objective Dstar

/-- Compactness of the closed box gives the optimizer for both radial
penalties and arbitrary continuous score penalties. -/
theorem MoveData.exists_move (m : MoveData n k) (hT : 0 ≤ m.d.T)
    (hPhi : Continuous m.Phi) (hPi : Continuous m.Pi) :
    Nonempty (Move m) := by
  obtain ⟨w⟩ := RealMove.exists_optimum m.d.allowance
    (m.continuous_penalties hT hPhi hPi)
  refine ⟨⟨w.D,(m.box_iff _).mpr w.feasible,fun Y hy => ?_⟩⟩
  rw [m.objective_eq,m.objective_eq]
  exact w.maximal Y ((m.box_iff _).mp hy)

namespace Move
variable {m : MoveData n k} (w : Move m)

def Astar := m.objective w.Dstar
def z := m.x + w.Dstar
def g (j : Fin k) := m.scoreAt w.z j
def E := m.d.p * ∑ i, (w.Dstar i)^2
def Pstar := if m.finalRange then m.P w.Dstar else 0
def V := m.B + w.E + w.Pstar / m.d.a

def Az : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun D := m.d.A D + 3*m.d.a*m.d.p*(w.Dstar ⬝ᵥ D)
  map_add' _ _ := by rw [map_add,dotProduct_add]; ring
  map_smul' _ _ := by
    rw [map_smul,dotProduct_smul]
    simp only [RingHom.id_apply,smul_eq_mul]
    ring

def J₀ := univ.filter fun i => m.d.r/8 < |w.Dstar i|
def F₀ := univ \ w.J₀

def fall (targets : Finset (Fin k)) (j : Fin k) : Prop :=
  j ∈ targets ∧ |w.g j| < |m.d.ell j|/2

def Z (j : Fin k) := |m.d.v j ⬝ᵥ w.Dstar| / Real.sqrt ((w.g j)^2 + m.d.ε^2)

theorem eq9 (Y : Fin n → ℝ) (hy : ‖Y‖ ≤ m.d.r) :
    m.d.Fx Y 0 - m.d.A Y - 3/2*m.d.a*m.d.p*(∑ i, (Y i)^2) -
      m.P Y - m.Phi (m.x+Y) - m.Pi (m.x+Y) ≤ w.Astar := w.maximal Y hy

theorem max_attained :
    IsGreatest (m.objective '' {Y | ‖Y‖ ≤ m.d.r}) w.Astar := by
  refine ⟨⟨w.Dstar,w.feasible,rfl⟩,?_⟩
  rintro _ ⟨Y,hY,rfl⟩
  exact w.maximal Y hY

theorem g_eq (j : Fin k) : w.g j = m.d.ell j + m.d.v j ⬝ᵥ w.Dstar :=
  m.scoreAt_move _ _

theorem Az_apply (D : Fin n → ℝ) :
    w.Az D = m.d.A D + 3*m.d.a*m.d.p*(w.Dstar ⬝ᵥ D) := rfl

theorem mem_J₀ (i : Fin n) : i ∈ w.J₀ ↔ m.d.r/8 < |w.Dstar i| := by
  simp [J₀]

theorem mem_F₀ (i : Fin n) : i ∈ w.F₀ ↔ |w.Dstar i| ≤ m.d.r/8 := by
  simp [F₀,w.mem_J₀]

theorem outside {i : Fin n} (hi : i ∉ w.J₀) : |w.Dstar i| ≤ m.d.r/8 :=
  le_of_not_gt (fun he => hi ((w.mem_J₀ _).mpr he))

theorem moved {i : Fin n} (hi : i ∈ w.F₀) :
    |w.z i - m.x i| ≤ m.d.r/8 := by
  rw [z,Pi.add_apply,add_sub_cancel_left]
  exact (w.mem_F₀ _).mp hi

/-- The implication from P(D*) ≤ B uses no estimate from Section 5. -/
theorem box (hb : 0 < m.B) (hr : 0 < m.d.r) (ht : 0 < m.d.T)
    (hp : m.P w.Dstar ≤ m.B) : ‖w.Dstar‖ ≤ 7*m.d.r/8 := by
  cases hf : m.finalRange with
  | false =>
    rw [m.P_before hf] at hp
    exact RealMove.norm_le_of_radial hb hr (by norm_num) (by norm_num) hp
  | true =>
    rw [m.P_final hf] at hp
    exact RealMove.norm_le_of_radial hb hr le_rfl (by positivity) hp

/-- Conversion preserves the chosen maximizer, including when it is
nonunique. Thus later tests and all row lists use the same point. -/
def optimum : RealMove.Optimum m.d.allowance m.penalties where
  D := w.Dstar
  feasible := (m.box_iff _).mp w.feasible
  maximal Y hy := by
    rw [← m.objective_eq,← m.objective_eq]
    exact w.maximal Y ((m.box_iff _).mpr hy)

theorem optimum_D : w.optimum.D = w.Dstar := rfl
theorem optimum_large : w.optimum.large = w.J₀ := rfl
theorem optimum_delta : w.optimum.delta = m.d.test.best - w.Astar := by
  rw [Astar,m.objective_eq]
  rfl

end Move
end Slicing.Paper
