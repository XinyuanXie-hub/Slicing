module

public import Slicing.PaperOutgoingCombined

@[expose] public section

/-! # §§7–9. Recovering the normalized lists after the preceding successful restriction -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset OrderData
open Correction.Dyadic.Tests (FaceRows)
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {s₀ : MaxInput N n k ι} {w₀ : Move s₀.data}
  {prev : Proposal s₀.q s₀.rows} (u : Signing s₀ w₀ prev)
  {s : MaxInput N n k κ} {w : Move s.data} {r : Proposal s.q s.rows}
  {K : Finset (Fin n)} {ρ : Fin k → ℝ} {j : Fin k}

theorem kept_old_not_recent (hj : j ∈ prev.keep) (ho : prev.keptOld j) : j ∉ prev.recentRows := by
  obtain ⟨_,a,ha,hm,hage⟩ := ho
  have hr : j ∈ (prev.retained a).rows := mem_inter.mpr ⟨hm,hj⟩
  have hlabel := prev.label_eq (prev.left_label.mpr ⟨ha,j,hr⟩) hr
  intro hh
  have hh' := (mem_filter.mp hh).2
  rw [hlabel] at hh'
  exact hh' (Nat.le_succ_of_le hage)

theorem target_multiple (hj : j ∈ u.ordinary) :
    ∃ b : ℝ, u.nextTarget j = prev.target j * b ∧ 3/4 ≤ b ∧
      (j ∈ prev.recentRows → b = 1) := by
  rw [u.success_target hj]
  split
  next h =>
    have he : prev.target j = s₀.target j := by
      rw [Proposal.target,ite_eq_right (mem_sdiff.mp h.1).2,ite_eq_left h.2]
      rfl
    rw [he]
    exact ⟨_,rfl,(u.success_factor hj).1,fun h' => (kept_old_not_recent h.1 h.2 h').elim⟩
  exact ⟨1,(mul_one _).symm,by norm_num,fun _ => rfl⟩

theorem successful_multiple
    (hK : K ⊆ prev.F₁) (hj : j ∈ u.ordinary) (hρ : 0 < ρ j)
    (hv : ∀ i, s.d.v j i = if i ∈ K then s₀.d.v j i / ρ j else 0)
    (ht : s.target j = u.nextTarget j / ρ j) :
    ∃ b : ℝ, s.rows.c j = b • (fun i => if i ∈ K then prev.preparedRow j i else 0) ∧
      |b| ≤ 2 ∧ (j ∈ prev.recentRows → b = 1) := by
  obtain ⟨b,hb,hb',hn⟩ := u.target_multiple hj
  have hp : 0 < b := by linarith only [hb']
  refine ⟨b⁻¹,?_,?_,fun h => by rw [hn h,inv_one]⟩
  · funext i
    change s.d.v j i / s.target j = b⁻¹ * (if i ∈ K then prev.preparedRow j i else 0)
    rw [hv]
    by_cases hi : i ∈ K
    · rw [ite_eq_left hi,ite_eq_left hi,ht,hb,div_div_div_cancel_right₀ hρ.ne',
        Proposal.preparedRow,ite_eq_left (hK hi)]
      change s₀.d.v j i / (prev.target j * b) = b⁻¹ * (s₀.d.v j i / prev.target j)
      ring
    rw [ite_eq_right hi,ite_eq_right hi,zero_div,mul_zero]
  · rw [abs_of_pos (inv_pos.mpr hp),inv_le_iff_one_le_mul₀ hp]
    linarith only [hb']

theorem face_rows (hph : prev.phaseOne = false)
    (hl : s₀.q.lateStart ≤ s₀.q.now+1) (ha : 0 < s.d.a) (pl : Bool)
    (hK : K ⊆ prev.F₁)
    (hrows : s.q.ordinary ⊆ u.ordinary)
    (hρ : ∀ j, 0 < ρ j)
    (hv : ∀ j i, s.d.v j i = if i ∈ K then s₀.d.v j i / ρ j else 0)
    (ht : ∀ j ∈ s.q.ordinary, s.target j = u.nextTarget j / ρ j)
    (hm : ∀ j ∈ s.q.ordinary, w.fall s.q.ordinary j →
      (prev.order hph s.d.a ha pl).f j < (prev.order hph s.d.a ha pl).fend → j ∈ r.X) :
    FaceRows (prev.order hph s.d.a ha pl) K ((univ \ prev.X) \ prev.recentRows) w r := by
  constructor
  · intro j hj ho
    obtain ⟨b,hb,_,he⟩ := u.successful_multiple hK (hrows ho) (hρ j) (hv j) (ht j ho)
    rw [hb,he hj,one_smul]
    rfl
  · intro j hj hn
    have ho := (mem_sdiff.mp hj).1
    obtain ⟨b,hb,hb',_⟩ := u.successful_multiple hK (hrows ho) (hρ j) (hv j) (ht j ho)
    exact ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(u.mem_ordinary.mp (hrows ho)).1⟩,hn⟩,
      b,hb,hb'⟩
  · intro j hj
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    obtain ⟨ho,hx⟩ := mem_sdiff.mp hj
    have hc := le_of_not_gt (fun hp => hx (hm j ho hf hp))
    exact mem_filter.mpr ⟨prev.recent_of_cutoff hph hl ha pl
      (u.mem_ordinary.mp (hrows ho)).1 hc,hc⟩

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §9.1. Adjoining the original raw columns within the same column bound -/
noncomputable section
namespace Slicing.Paper.LateSign.Slots
open Matrix Finset Lift Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise
variable {N n k m J d : ℕ} {o : OrderData N n k} {g : ℕ → o.Component}
  (h : Slots g J d) (b : Slots g J k) (f : Correction.Frozen k m n J)
  (H : Rows d n)

theorem unread {l : ℕ} (z : Slots g J l) (hz : ∀ i j, h.e i ≠ z.e j)
    (x : Fin d → ℝ) (j : Fin l) :
    (assemble _ _).symm (h.extra x) (z.e j) = 0 := by
  rw [extra,LinearEquiv.symm_apply_apply]
  exact Function.extend_apply' x (0 : Fin ((o.scales.card+1)*Width n k J) → ℝ)
    (z.e j) (by rintro ⟨i,hi⟩; exact hz i j hi)

theorem raw_zero (hz : ∀ i j, h.e i ≠ b.e j) (i : Fin n) (j : Fin k) :
    (assemble _ _).symm (h.augmented f H i) (b.e j) = 0 := by
  rw [augmented,map_add,Pi.add_apply,b.signed_zero,h.unread b hz,add_zero]

def rawColumns (i : Fin n) := h.augmented f H i + b.extra (f.D.col i)

theorem extra_energy (V : o.Component → X (Width n k J)) (hV : ∀ z, (assemble _ _).symm V (h.e z) = 0) (x : Fin d → ℝ) :
    (∑ c, ‖(V + h.extra x) c‖^2) =
      (∑ c, ‖V c‖^2) + ∑ z, x z^2 := by
  let y := (assemble _ _).symm (V)
  let u := (assemble _ _).symm (h.extra x)
  have hn (z) (hz : z ∉ univ.map h.e) : u z = 0 := by
    unfold u extra
    rw [LinearEquiv.symm_apply_apply]
    exact Function.extend_apply' x (0 : Fin ((o.scales.card+1)*Width n k J) → ℝ) z (by
      rintro ⟨j,hj⟩
      exact hz (mem_map.mpr ⟨j,mem_univ _,hj⟩))
  have hp (z) : (y z+u z)^2 = y z^2 + u z^2 := by
    by_cases hz : z ∈ univ.map h.e
    · obtain ⟨j,_,rfl⟩ := mem_map.mp hz
      simp [y,hV]
    · simp [hn z hz]
  have hx : (∑ z, u z^2) = ∑ j, x j^2 := by
    rw [← sum_subset (subset_univ (univ.map h.e))
      (fun z _ hz => by rw [hn z hz,zero_pow (by decide : (2:ℕ) ≠ 0)]),sum_map]
    simp only [u,extra_read]
  rw [← assemble_norm,← assemble_norm,map_add]
  simp only [Pi.add_apply]
  exact (sum_congr rfl (fun z _ => hp z)).trans (by rw [sum_add_distrib,hx])

theorem raw_energy (hz : ∀ i j, h.e i ≠ b.e j) (i : Fin n) :
    (∑ c, ‖h.rawColumns b f H i c‖^2) ≤ f.test i + normSq (H.col i) := by
  rw [rawColumns,b.extra_energy _ (h.raw_zero b f H hz i),h.energy]
  rw [add_comm,←add_assoc]
  refine add_le_add ?_ le_rfl
  simpa only [normSq,dotProduct,sq] using f.column_test i

theorem raw_shift (x : Fin n → ℝ) (ε : Vertex n) :
    errorVec (h.rawColumns b f H) x ε =
      errorVec (h.augmented f H) x ε + b.extra (f.D *ᵥ (point ε - x)) := by
  have he := b.error_shift f f.D x ε
  simp only [errorVec,augmented,smul_add,sum_add_distrib,add_right_inj] at he
  simp only [errorVec,rawColumns,smul_add,sum_add_distrib,he]

theorem raw_value (hz : ∀ i j, h.e i ≠ b.e j) (x : Fin n → ℝ) (ε : Vertex n) :
    (assemble _ _).symm (errorVec (h.rawColumns b f H) x ε) ∘ b.e =
      f.D *ᵥ (point ε - x) := by
  funext j
  rw [h.raw_shift,Function.comp_apply,map_add,Pi.add_apply,b.extra_read]
  simp only [errorVec,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    h.raw_zero b f H hz,smul_zero,sum_const_zero,zero_add]

theorem raw_project (p : ℕ → Submodule ℝ (X (n+k))) (x : Fin n → ℝ) (ε : Vertex n) :
    proj (groupedSpace o g p J) (errorVec (h.rawColumns b f H) x ε) =
      proj (groupedSpace o g p J) (errorVec (signedColumns o f g) x ε) := by
  rw [h.raw_shift,b.project,h.error_shift,h.project]

theorem raw_chain (hz : ∀ i j, h.e i ≠ b.e j) (M : Fin 2 → Rows k d)
    {v : o.Component → X (Width n k J)} {x : Fin k → ℝ}
    (hv : v + b.extra x ∈ h.both M) : v ∈ h.both M := by
  have he : (assemble _ _).symm (v + b.extra x) ∘ h.e = (assemble _ _).symm v ∘ h.e := by
    funext i
    rw [map_add,Function.comp_apply,Pi.add_apply,b.unread h
        (fun j i => (hz i j).symm),add_zero,Function.comp_apply]
  simp only [both,chainBody,matrixBody,fourthBody,Set.mem_inter_iff,Set.mem_ofPred_eq,
    padRows_mul,he] at hv ⊢
  exact hv

end Slicing.Paper.LateSign.Slots
end
end

@[expose] public section

/-! # §9.1. The signed raw test and both chains in one system -/
noncomputable section
namespace Slicing.Paper.LateSign.Slots
open Matrix Finset Lift Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise
variable {N n k m J d : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {g : ℕ → o.Component}
  {I : Finset (Fin n)} {C μ : ℝ} {f : Correction.Frozen k m n J}
  {p : ℕ → Submodule ℝ (X (n+k))} (z : Slots g J d) (b : Slots g J k)
  (hz : ∀ i j, z.e i ≠ b.e j)
  (q : Setup f g p w I C μ) (H : Rows d n)
  (ht : ∀ i ∈ I, f.test i + normSq (H.col i) ≤ 1)

def rawSystem : Reserved.System w o I C μ (Width n k J) :=
  { z.system q H ht with
    u := z.rawColumns b f H
    hu := fun i hi => (z.raw_energy b f H hz i).trans (ht i hi) }

include hz in
theorem transfer_raw (hc : z.Compatible q) {S : Finset (Fin n)} {x : Fin n → ℝ}
    {ε : Vertex n} (hs : (z.rawSystem b hz q H ht).Signed S x ε) :
    (z.system q H ht).Signed S x ε := by
  let y := Reserved.fill S x ε
  have hf : fixed (groupedSpace o g p J) (z.rawColumns b f H) y ε =
      fixed (groupedSpace o g p J) (z.augmented f H) y ε := by
    unfold fixed
    rw [z.raw_shift,b.project]
  have hr : raw (grouped o f g) (z.rawColumns b f H) y ε =
      raw (grouped o f g) (z.augmented f H) y ε := by
    funext c
    unfold raw
    rw [grouped_eval,grouped_eval,z.raw_shift,b.extracted_eq]
  refine ⟨hs.orient,?_,?_,?_⟩
  · obtain ⟨M,l,A,B,hq⟩ := hc.body
    have hx : errorVec (z.rawColumns b f H) y ε ∈
        signingConstant • (q.A ∩ frobBody o f g p) := hs.body
    change errorVec (z.augmented f H) y ε ∈ signingConstant • (q.A ∩ frobBody o f g p)
    rw [hq,Set.mem_smul_set_iff_inv_smul_mem₀ signingConstant_pos.ne'] at hx ⊢
    rw [z.raw_shift,smul_add,b.extra_smul] at hx
    exact ⟨⟨z.raw_chain b hz M hx.1.1,b.signed_erase f p A B hx.1.2⟩,
      b.frob_erase f p hx.2⟩
  · change (∑ j, ‖fixed (groupedSpace o g p J) (z.augmented f H) y ε j‖^2) ≤ _
    rw [← hf]
    exact hs.length
  · intro d t
    obtain ⟨u,hu,hm⟩ := hs.lifts d t
    refine ⟨u,hu,hm.kernel,?_,hm.length,hm.total⟩
    intro a j hj h
    change s.rows.c j ⬝ᵥ (grouped o f g a *ᵥ
      (fixed (groupedSpace o g p J) (z.augmented f H) y ε a + u a).ofLp) =
      s.rows.c j ⬝ᵥ raw (grouped o f g) (z.augmented f H) y ε a
    rw [← hf,← hr]
    exact hm.large a j hj h

variable {r : Proposal s.q s.rows}

def RawBound (U : Seminorms (groupedSpace o g p J)) (S : Finset (Fin n))
    (x : Fin n → ℝ) (ε : Vertex n) :=
  ∃ y : o.Component → X (Width n k J), U.raw y ≤ signingConstant*semiBound 2 ∧
    U.fixed y ≤ signingConstant*semiBound 2 ∧
    (assemble _ _).symm y ∘ b.e = f.D *ᵥ Reserved.displacement S x ε ∧
    proj (groupedSpace o g p J) y = proj (groupedSpace o g p J)
      (errorVec (signedColumns o f g) (Reserved.fill S x ε) ε)

include hz in
theorem choose_raw (hc : z.Compatible q)
    (u : Reserved.Data (z.system q H ht) r)
    (U : Seminorms (groupedSpace o g p J)) (hr : (z.system q H ht).Room) :
    ∃ c : u.Choice, b.RawBound (f:=f) U (u.first c.t c.R) w.z c.α ∧
      b.RawBound (f:=f) U (c.t.J₂ u.κ) (w.z+c.G) c.β := by
  let v : Reserved.Data (z.rawSystem b hz q H ht) r := { u with }
  obtain ⟨c,h₁,h₂⟩ := v.choose_direct U hr
  have hα := z.transfer_raw b hz q H ht hc c.hα
  have hβ := z.transfer_raw b hz q H ht hc c.hβ
  have bound (S : Finset (Fin n)) (x : Fin n → ℝ) (ε : Vertex n)
      (h : errorVec (z.rawColumns b f H) (Reserved.fill S x ε) ε ∈ signingConstant • U.direct) :
      b.RawBound (f:=f) U S x ε := by
    obtain ⟨h₁,h₂⟩ := U.direct_bound h
    exact ⟨_,h₁,h₂,z.raw_value b f H hz _ _,z.raw_project b f H p _ _⟩
  exact ⟨⟨c.t,c.R,c.sub,c.sup,c.card,c.α,c.g,c.β,c.u,hα,c.hαB,c.hαE,
    c.hg,hβ,c.hβB,c.hβE,c.bounds,c.failures⟩,bound _ _ _ h₁,bound _ _ _ h₂⟩

end Slicing.Paper.LateSign.Slots
end
end

@[expose] public section

/-! # §9.1. The extra old-row test (55) on the same two nonreserved signings -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix Lift LateSign
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise Classical
variable {N n k b r : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ cw : ℝ} {J : Finset (Fin n)}

def oldKept (r : Proposal s.q s.rows) := r.keep.filter r.keptOld

def oldAfter (s : MaxInput N n k ι) (J : Finset (Fin n)) (j : Fin k) :=
  ∑ i ∈ univ \ J, (s.rows.c j i)^2

def oldScalar (w : Move s.data) (r : Proposal s.q s.rows) (J : Finset (Fin n)) (i : Fin n) :=
  ∑ j ∈ oldKept r, oldAfter s J j * ((s.inUnits w j)⁻¹ * s.rows.c j i)

def bound55 (B x : Fin n → ℝ) :=
  ∀ A : ℝ, 0 ≤ A → (∀ i, |B i| ≤ A) → |B ⬝ᵥ x| ≤ 4*signingConstant*A

theorem normalize55 (B : Fin n → ℝ) :
    ∃ u : Fin n → ℝ, (∀ i, (u i)^2 ≤ 1) ∧
      ∀ x, |u ⬝ᵥ x| ≤ 4*signingConstant → bound55 B x := by
  by_cases hz : B = 0
  · subst B
    refine ⟨0,by simp,fun x _ A ha _ => ?_⟩
    rw [zero_dotProduct,abs_zero]
    have := signingConstant_pos
    positivity
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun l => |B l|) ⟨i,mem_univ _⟩
  have hp : 0 < |B j| := (abs_pos.mpr (show B i ≠ 0 from hi)).trans_le (hj i (mem_univ _))
  refine ⟨|B j|⁻¹ • B,fun l => ?_,fun x hx A _ hA => ?_⟩
  · rw [← sq_abs,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp)]
    exact pow_le_one₀ (by positivity) ((inv_mul_le_iff₀ hp).mpr (by
      rw [mul_one]; exact hj l (mem_univ _)))
  · rw [smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,
        mul_comm |B j|] at hx
    have := signingConstant_pos
    exact hx.trans (mul_le_mul_of_nonneg_left (hA j) (by positivity))

namespace Reserved
private theorem System.sign_two (q : System w o J C μ b) {S : Finset (Fin n)}
    (hS : S ⊆ J) (x : Fin n → ℝ) (hx : ∀ i ∈ S, |x i| ≤ 1)
    (B : Fin r → Fin n → ℝ) (hB : ∀ i ∈ S, ∑ j, (B j i)^2 ≤ 2)
    (E : Fin k → Fin n → ℝ) (hE : ∀ i ∈ S, ∑ j, (E j i)^2 ≤ cw^2)
    (hcw : 0 ≤ cw) (hcw' : 12*signingConstant*cw ≤ 1)
    (M : Fin k → Fin n → ℝ) (hM : ∀ i ∈ S, ∑ j, (M j i)^2 ≤ 1) :
    ∃ ε, q.Signed S x ε ∧
      (∀ j, |B j ⬝ᵥ displacement S x ε| ≤ 2*signingConstant) ∧
      (∀ j, |E j ⬝ᵥ displacement S x ε| ≤ 1/6) ∧
      (∀ j, |M j ⬝ᵥ displacement S x ε| ≤ 2*signingConstant) := by
  let c := signingConstant
  have hc : 0 < c := signingConstant_pos
  let D : Fin (r+(k+k)) → Fin n → ℝ :=
    Fin.append (fun j => (1/2:ℝ) • B j) (Fin.append (fun j => (6*c) • E j)
      (fun j => (1/2:ℝ) • M j))
  have hD (i) (hi : i ∈ S) : ∑ j, (D j i)^2 ≤ 1 := by
    simp only [D,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.smul_apply,smul_eq_mul,
      mul_pow,← mul_sum]
    have hx := pow_le_pow_left₀ (by positivity : 0 ≤ 12*c*cw) hcw' 2
    linarith only [hB i hi,hM i hi,hx,mul_le_mul_of_nonneg_left (hE i hi) (sq_nonneg c)]
  obtain ⟨ε,hε,hd⟩ := q.sign hS x hx D hD
  refine ⟨ε,hε,fun j => ?_,fun j => ?_,fun j => ?_⟩
  · have h := hd (Fin.castAdd (k+k) j)
    simp only [D,Fin.append_left,smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos
      (by norm_num : (0:ℝ) < 1/2)] at h
    linarith only [h]
  · have h := hd (Fin.natAdd r (Fin.castAdd k j))
    simp only [D,Fin.append_right,Fin.append_left,smul_dotProduct,smul_eq_mul,
      abs_mul,abs_of_pos hc,abs_of_pos (by norm_num : (0:ℝ) < 6)] at h
    apply le_of_mul_le_mul_left _ hc
    change 6*c*|E j ⬝ᵥ displacement S x ε| ≤ c at h
    linarith only [h]
  · have h := hd (Fin.natAdd r (Fin.natAdd k j))
    simp only [D,Fin.append_right,smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos
      (by norm_num : (0:ℝ) < 1/2)] at h
    linarith only [h]


variable {q : System w o J C μ b} {r : Proposal s.q s.rows}

namespace Data
variable (p : Data q r) (B : Fin n → ℝ)


private theorem choose_row :
    ∃ c : p.Choice, bound55 B c.ξ := by
  obtain ⟨t⟩ := first_exists p.positive p.blocks
  have h₂ : t.J₂ p.κ ⊆ J := sdiff_subset
  have hU (j) : p.σ^2 * (∑ i ∈ t.J₂ p.κ, (p.U j i)^2) ≤ 1/(144*L N) :=
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg h₂
      (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)).trans (p.hU j)
  have hρ : 0 ≤ 2*signingConstant*p.κ :=
    mul_nonneg (mul_nonneg (by norm_num) signingConstant_pos.le) p.hκ.le
  obtain ⟨R,hR,hR',hc,hchoose⟩ := t.late_selection p.columns p.hL p.hn p.hx p.hl p.hδ
    p.hδ' p.hκ p.hs p.hσ hρ p.U p.hm hU p.Z p.hZ p.E p.hE
  have h₁ : p.first t R ⊆ J := sdiff_subset.trans (t.sub_J₁ _)
  obtain ⟨V,hV,hxV⟩ := normalize55 B
  let D := Fin.append p.B (fun _ : Fin 1 => V)
  have hD i (hi : i ∈ J) : ∑ j, (D j i)^2 ≤ 2 := by
    simp only [D,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Fin.sum_univ_one]
    exact (add_le_add (p.hB i hi) (hV i)).trans_eq (by norm_num)
  obtain ⟨α,hα,hB,hE,_⟩ := q.sign_two h₁ w.z
    (fun i hi => (p.hx _ (h₁ hi)).trans (by norm_num))
    D (fun i hi => hD _ (h₁ hi)) p.E (fun i hi => p.hE _ (h₁ hi))
    p.hcw p.hcw' 0 (by simp)
  obtain ⟨g,hg,hu⟩ := hchoose (fun j => w.g j + s.d.v j ⬝ᵥ displacement (p.first t R) w.z α)
  have hx (i) (hi : i ∈ t.J₂ p.κ) : |(w.z + t.shift p.κ g) i| ≤ 1 :=
    (abs_add_le _ _).trans ((add_le_add (p.hx i (h₂ hi)) (hg.1 i)).trans_eq (by norm_num))
  obtain ⟨β,hβ,hB',hE',hm⟩ := q.sign_two h₂ _ hx
    D (fun i hi => hD _ (h₂ hi)) p.E (fun i hi => p.hE _ (h₂ hi))
    p.hcw p.hcw' (t.markTest p.κ) (fun _ hi => t.mark_column p.hκ p.hs hi)
  obtain ⟨u,hf,hb⟩ := hu
    (fun j => s.d.v j ⬝ᵥ displacement (t.J₂ p.κ) (w.z + t.shift p.κ g) β)
    (fun _ hj => t.mark_error p.hκ p.hs hm hj)

  refine ⟨⟨t,R,hR,hR',hc,α,g,β,u,hα,?_,hE,hg,hβ,?_,hE',hb,hf⟩,?_⟩
  · intro j
    simpa only [D,Fin.append_left] using hB (Fin.castAdd 1 j)
  · intro j
    simpa only [D,Fin.append_left] using hB' (Fin.castAdd 1 j)
  · apply hxV
    rw [Choice.ξ,dotProduct_add]
    have ha := hB (Fin.natAdd p.rows 0)
    have hb' := hB' (Fin.natAdd p.rows 0)
    simp only [D,Fin.append_right] at ha hb'
    exact (abs_add_le _ _).trans ((add_le_add ha hb').trans_eq (by ring))

theorem choose_direct_row (a : Data q r) (u : Seminorms q.p) (hq : q.Room) (B : Fin n → ℝ) :
    ∃ c : a.Choice, errorVec q.u (fill (a.first c.t c.R) w.z c.α) c.α ∈
      signingConstant • u.direct ∧
      errorVec q.u (fill (c.t.J₂ a.κ) (w.z+c.G) c.β) c.β ∈ signingConstant • u.direct ∧
      bound55 B c.ξ := by
  obtain ⟨c,hc⟩ := (a.tighten u hq).choose_row B
  obtain ⟨hα,hα'⟩ := System.relax c.hα
  obtain ⟨hβ,hβ'⟩ := System.relax c.hβ
  exact ⟨⟨c.t,c.R,c.sub,c.sup,c.card,c.α,c.g,c.β,c.u,hα,c.hαB,c.hαE,
    c.hg,hβ,c.hβB,c.hβE,c.bounds,c.failures⟩,hα',hβ',hc⟩

end Data
end Reserved
end Slicing.Paper

namespace Slicing.Paper.LateSign.Slots

open Matrix Finset Lift Slicing.Manuscript.MatrixDrop
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise
variable {N n k m J d : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {g : ℕ → o.Component}
  {I : Finset (Fin n)} {C μ : ℝ} {f : Correction.Frozen k m n J}
  {p : ℕ → Submodule ℝ (X (n+k))} (z : Slots g J d) (b : Slots g J k)
  (hz : ∀ i j, z.e i ≠ b.e j)
  (q : Setup f g p w I C μ) (H : Rows d n)
  (ht : ∀ i ∈ I, f.test i + normSq (H.col i) ≤ 1)

variable {r : Proposal s.q s.rows}

include hz in
theorem choose_raw_row (hc : z.Compatible q)
    (u : Reserved.Data (z.system q H ht) r)
    (U : Seminorms (groupedSpace o g p J)) (hr : (z.system q H ht).Room) :
    ∃ c : u.Choice, b.RawBound (f:=f) U (u.first c.t c.R) w.z c.α ∧
      b.RawBound (f:=f) U (c.t.J₂ u.κ) (w.z+c.G) c.β ∧
      bound55 (oldScalar w r I) c.ξ := by
  let v : Reserved.Data (z.rawSystem b hz q H ht) r := { u with }
  obtain ⟨c,h₁,h₂,hc'⟩ := v.choose_direct_row U hr (oldScalar w r I)
  have hα := z.transfer_raw b hz q H ht hc c.hα
  have hβ := z.transfer_raw b hz q H ht hc c.hβ
  have bound (S : Finset (Fin n)) (x : Fin n → ℝ) (ε : Vertex n)
      (h : errorVec (z.rawColumns b f H) (Reserved.fill S x ε) ε ∈ signingConstant • U.direct) :
      b.RawBound (f:=f) U S x ε := by
    obtain ⟨h₁,h₂⟩ := U.direct_bound h
    exact ⟨_,h₁,h₂,z.raw_value b f H hz _ _,z.raw_project b f H p _ _⟩
  exact ⟨⟨c.t,c.R,c.sub,c.sup,c.card,c.α,c.g,c.β,c.u,hα,c.hαB,c.hαE,
    c.hg,hβ,c.hβB,c.hβE,c.bounds,c.failures⟩,bound _ _ _ h₁,bound _ _ _ h₂,hc'⟩

end Slicing.Paper.LateSign.Slots
end
end

@[expose] public section

/-! # §9.1. The joint seminorm in the lift body, with both insertion chains -/
noncomputable section
namespace Slicing.Paper
open Matrix Finset LateSign LiftEnergy Slicing.Manuscript.MatrixDrop Lift
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Pointwise

namespace LateSign
variable {N n k m J l : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {C μ : ℝ} {I : Finset (Fin n)}
  {f : Correction.Frozen k m n J} {g : ℕ → o.Component}
  {p : ℕ → Submodule ℝ (X (n+k))}

def Setup.withLift (q : Setup f g p w I C μ)
    (u : Seminorms (groupedSpace o g p J)) (A : Fin l → Fin n → ℝ)
    (hc : (((J+1)*l:ℕ):ℝ) ≤ Real.exp (4*L N)) : Setup f g p w I C μ :=
  { q with
    K := constraints (fun _ : Fin 1 => u.lift) (forms f g A) 4 (L N)
    hK := constraints_body _ _ (by norm_num) o.hl (fun _ => u.lift_dom)
    hsmall := constraints_kernel_loss _ _ _ (by norm_num) o.hl hc
      (fun _ => u.lift_dom) (fun _ => u.lift_mean) }

theorem subset_lift_body (u : Seminorms (groupedSpace o g p J)) (A : Fin l → Fin n → ℝ) :
    constraints (fun _ : Fin 1 => u.lift) (forms f g A) 4 (L N) ⊆ liftBody f g A 4 := by
  intro v hv
  exact (mem_constraints _ _).mpr ⟨fun j => Fin.elim0 j, ((mem_constraints _ _).mp hv).2⟩

theorem withLift_bound (u : Seminorms (groupedSpace o g p J)) (A : Fin l → Fin n → ℝ)
    (v : o.Component → X (Width n k J))
    (hv : v ∈ signingConstant • constraints (fun _ : Fin 1 => u.lift)
      (forms f g A) 4 (L N)) : u.lift v ≤ signingConstant*semiBound 1 :=
  (mem_scaled_constraints _ _ signingConstant_pos.le hv).1 0

end LateSign

namespace Correction.Dyadic.Tests
open Matrix Finset LateSign LiftEnergy Slicing.Manuscript.MatrixDrop
variable {N n k t : ℕ} {ι κ : Type*} {o : OrderData N n k} {D μ : ℝ}
    {d : Dyadic o} {hD : 1 < D} {K I : Finset (Fin n)} {final : Bool}
    {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
    (h : d.Tests hD K final w S) {q₀ : Groups N k κ} {x₀ : RowData n k}

set_option maxHeartbeats 900000 in
theorem setup_for_seminorms {C : ℝ} (r : Proposal s.q s.rows) (v : h.test.pair.Split w.V)
    (u : Seminorms (groupedSpace o d.group
      ((d.paddedChain hD K).fixed D (falling w r)) d.last))
    (hn : n ≤ N) (hk : k ≤ N)
    (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (ha : 0 < s.d.a) (pl : Bool)
    (ho : o = prev.order hph s.d.a ha pl) (hd : q₀.RecentDoubling)
    (haT : o.a ≤ 1/T N) (heC : prev.C ≤ C) (hC : C*T N ≤ L N)
    {face : Finset (Fin n)} (hJ : o.Agrees face s) (hr : s.q.Rows s.rows s.c₁ C μ)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card) (old : Finset (Fin k))
    (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace hD F₁).face e).tests (eta N D/L N^2) i +
      (d.more hD F₁ final old).score e i ≤ 1) :
    let b := d.paddedChain hD K
    let c := -(∑ j ∈ v.S, (w.g j)⁻¹ • (s.d.v j ᵥ* h.test.beginAt 1))
    ∃ ht : ∀ i ∈ I, (b.freeze D).test i + normSq (h.test.vertical.col i) ≤ 1,
    ∃ q : Setup (b.freeze D) d.group (b.fixed D (falling w r)) w I C μ,
      (d.slots.system q h.test.vertical ht).Room ∧
      (∀ y ∈ signingConstant • q.K, u.lift y ≤ signingConstant*semiBound 1) ∧
      Stacked q 4 ∧ q.c = c ∧ d.slots.Compatible q ∧
      ∀ u : Reserved.Data (d.slots.system q h.test.vertical ht) r,
        u.falls = v.S →
        ∀ row : Fin 2 → Fin k → Fin u.rows,
        (∀ a, ∀ j ∈ u.falls, s.rows.c j ᵥ* h.test.endAt a =
          (eta N u.D/L N^2) • u.B (row a j)) → Nonempty (u.Packing h.test) := by
  intro b c
  have hm : o.M ≤ T N := by rw [ho]; exact q₀.hm'
  have hp : o.Prepared C := by rw [ho]; exact (prev.order_prepared hph hl₀ _ ha pl).enlarge heC
  have hf : ∀ j ∈ o.recent, 1/L N^80 ≤ o.f j := by
    rw [ho]
    exact prev.order_recent_ratio hph _ ha pl hd
  have ht : ∀ i ∈ I, (b.freeze D).test i + normSq (h.test.vertical.col i) ≤ 1 :=
    fun i _ => h.joint_test F₁ e old he hall i
  have hnforms := stacked_count d haT hm (size_bound o hn hk)
  let q₀ := d.slots.setup h.test v.S (b.freeze D) (b.fixed D (falling w r)) w c
    (stacked b.A s.rows.c) 4 (by norm_num) (stacked_count d haT hm (size_bound o hn hk))
    hp haT hC hJ hr hm h.min hf ht
  let q := q₀.withLift u (stacked b.A s.rows.c) hnforms
  refine ⟨ht,q,?_,withLift_bound u (stacked b.A s.rows.c),
    ⟨fun _ hz => hz.2,subset_lift_body u _⟩,rfl,?_,?_⟩
  · change (law (o.scales.card+1) (Width n k d.last)).real
        ((d.slots.pairBody h.test v.S ∩ signedBody (b.freeze D) d.group
          (stacked b.A s.rows.c) (b.fixed D (falling w r)) 4) ∩
          frobBody o (b.freeze D) d.group (b.fixed D (falling w r)))ᶜ ≤ _
    rw [Set.compl_inter,Set.compl_inter]
    exact (MeasureTheory.measureReal_union_le _ _).trans
      ((add_le_add ((MeasureTheory.measureReal_union_le _ _).trans
        (add_le_add (d.slots.pair_loss h.test v.S)
          (signed_loss _ _ _ _ (by norm_num) hnforms))) (frob_loss _ _ _ _)).trans
          (by norm_num))
  · exact d.slots.compatible h.test q (S:=v.S) (A:=stacked b.A s.rows.c) (B:=4) rfl
  · intro u hu row ht'
    refine ⟨d.slots.packing h.test q ht u (A:=stacked b.A s.rows.c) (B:=4) ?_ ?_ row ht'⟩
    · rw [hu]; rfl
    · rw [hu]; exact v.sub

end Correction.Dyadic.Tests
end Slicing.Paper
end
end

@[expose] public section

/-! # §1. The actual phase-two rates satisfy the signed comparison hypotheses -/
noncomputable section
namespace Slicing.Paper.Signing
variable {N n k i : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {P : Height.Params s.data} {Λ₀ : ℝ}

structure PhaseTwoAt (P : Height.Params s.data) (Λ₀ : ℝ) (i : ℕ) : Prop where
  init : 0 < Λ₀
  small : P.cR ≤ 1
  threshold : 1/T N ≤ P.cR
  amount : s.d.a = aTwo N i
  price : s.d.p = priceTwo Λ₀ i
  radius : s.d.r = radiusTwo N Λ₀ i
  gamma : s.d.Γ = gammaTwo N P.cR Λ₀ i
  late : s.late ↔ lateTwo N i

namespace PhaseTwoAt
variable (q : PhaseTwoAt P Λ₀ i)
include q

theorem final : s.finalRange ↔ finalTwo N i := by
  rw [s.final_iff,q.late,q.amount]
  rfl

theorem decreasing : lambdaTwo N Λ₀ (i+1) ≤ lambdaTwo N Λ₀ i := by
  by_cases hi : finalTwo N i
  · rw [lambdaTwo_final _ hi]
    have hl := zero_lt_one.trans_le s.q.hl
    exact mul_le_of_le_one_left (lambdaTwo_bounds hl s.q.ht q.init i).1.le
      (sub_le_self _ (final_factor hl s.q.ht hi).1)
  rw [lambdaTwo_up_to_final _ hi]

theorem cap : gammaTwo N P.cR Λ₀ (i+1) = P.Γnext := by
  change _ = if s.finalRange then (1-s.d.a*s.d.T)^2*s.d.Γ else s.d.Γ
  rw [q.amount,q.gamma,s.hT]
  by_cases hi : finalTwo N i
  · rw [ite_eq_left (q.final.mpr hi),gammaTwo,lambdaTwo_final _ hi,gammaTwo]
    ring
  rw [ite_eq_right (mt q.final.mp hi),gammaTwo,lambdaTwo_up_to_final _ hi,gammaTwo]

theorem half_radius : radiusTwo N Λ₀ (i+1) ≤ s.d.r/2 := by
  have hp : 0 < priceTwo Λ₀ i := q.price ▸ s.d.p_pos
  rw [q.radius,radiusTwo,radiusTwo,priceTwo_succ]
  refine (div_le_div_of_nonneg_right q.decreasing (by positivity : 0 ≤ 9*(2*priceTwo Λ₀ i))).trans ?_
  exact le_of_eq (by ring)

def rates (q : PhaseTwoAt P Λ₀ i) : NextRates P where
  a := aTwo N (i+1)
  Λ := lambdaTwo N Λ₀ (i+1)
  Γ := gammaTwo N P.cR Λ₀ (i+1)
  r := radiusTwo N Λ₀ (i+1)
  alpha := P.hα'.trans (by linarith only [q.small])
  rate := by rw [q.amount]; exact (aTwo_adjacent (zero_lt_one.trans_le s.q.hl) s.q.ht i).1
  lower := by rw [s.hL,q.amount]; exact aTwo_lower (zero_lt_one.trans_le s.q.hl) s.q.ht _
  radius := by linarith only [q.half_radius,s.d.r_nn]
  cap := q.cap.le
  nonneg := (radiusTwo_pos (zero_lt_one.trans_le s.q.hl) s.q.ht q.init _).le
  positive := (lambdaTwo_bounds (zero_lt_one.trans_le s.q.hl) s.q.ht q.init _).1.le
  baseline := by
    rw [gammaTwo,div_le_iff₀ (sq_pos_of_pos s.q.tp),mul_comm _ (T N^2)]
    exact mul_le_mul_of_nonneg_right (q.small.trans (one_le_pow₀ s.q.tg)) (sq_nonneg _)
  floor := by rw [s.hL]; exact gammaTwo_base s.q.hl s.q.ht q.threshold _ _
  rbound := by
    have hΛ := (lambdaTwo_bounds (zero_lt_one.trans_le s.q.hl) s.q.ht q.init (i+1)).1
    have hp := s.d.p_pos
    rw [s.hT,radiusTwo,priceTwo_succ,← q.price]
    field_simp
    linarith only [s.q.ht]

end PhaseTwoAt
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §11. The late step for the phase-two schedule, including (15) and (16) -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix LateSign OrderData Correction
open LiftEnergy (matchedPair pairedLift Energy energyCoeff falling includesTest Stacked)
open Slicing.Body (signingConstant)

variable {N n k m J : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ D B : ℝ} {I K : Finset (Fin n)}
  {r : Proposal s.q s.rows} {q₀ : Groups N k κ} {x₀ : RowData n k}
  {P : Height.Params s.data} {d : LogData n k}
  {f : Frozen k m n J} {g : ℕ → o.Component} {p : ℕ → Submodule ℝ (Lift.X (n+k))}
  {q : Setup f g p w I C μ} {input : Reserved.Data (system q) r}

  {u : Signing s w r} {b : RowWidths N} {ε G F A R K₀ C₀ : ℝ}


namespace Reserved.Data.Choice
variable (c : input.Choice) {Λ₀ : ℝ} {i : ℕ}

def outgoing (z : Signing.PhaseTwoAt P Λ₀ i) :=
  c.result (c.signing.nextData z.rates)

theorem outgoing_units (z : Signing.PhaseTwoAt P Λ₀ i) (j : Fin k)
    (l : Fin n) (hl : l ∉ I) (hs : ∀ j, s.d.v j l ≠ 0) :
    (∑ i, ((c.outgoing z).v j i)^2) = 1 ∧
    (c.outgoing z).p = priceTwo Λ₀ (i+1) ∧
    (c.outgoing z).r = radiusTwo N Λ₀ (i+1) ∧
    (c.outgoing z).Γ = gammaTwo N P.cR Λ₀ (i+1) := by
  refine ⟨c.signing.next_unit z.rates (c.signing.survivor l hl hs) j,?_,rfl,rfl⟩
  change 2*s.d.p = _
  rw [z.price,priceTwo_succ]

set_option maxHeartbeats 1300000 in
theorem advance (z : Signing.PhaseTwoAt P Λ₀ i)
    (hc : c.beforeTests b.D B K)
    (hfix : w.J₀ ⊆ I) (l : Fin n) (hl : l ∉ I) (hs : ∀ j, s.d.v j l ≠ 0)
    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1)
    (h22 : w.Eq22)
    (hb : ∀ j ∈ c.signing.linearRows o ∅, |c.signing.fixedShift o c.Yb j/w.g j| ≤ 1/4)
    (hp : c.signing.LateConstants o b ε G F A (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    (hB : s.HasBudget) (hC : 0 ≤ C₀)
    (hlog : let h := c.signing.next_scales z.rates hfix (c.signing.survivor l hl hs);
      ∀ (t : (c.outgoing z).Test) (ht : t.Free c.signing.J)
        (x : Signing.Chosen (h.withLinear o ∅ c.Yb) t ht),
        c.matched b.D B K t x.Y → x.lateErrors o c.Yb b.D F A R C₀) :
    ∃ R : Corrections s w (c.outgoing z),
      R.Eq16 o b.D C₀ (1/200) ∧
      (c.outgoing z).betaPlus ≤ R.nextB o b.D C₀ ∧
      (c.outgoing z).E.card ≤ R.nextB o b.D C₀ ∧
      s.d.p*s.q.B ≤ (c.outgoing z).p*R.nextB o b.D C₀ := by
  have h := c.signing.next_scales z.rates hfix (c.signing.survivor l hl hs)
  obtain ⟨f,_,h16⟩ := c.late_eq16 hc h he hunit h22 hb hp hlog
  have ha : 0 ≤ s.d.a := P.ha.le
  have hbudget := h16.output (by norm_num) ha hp.cp hB
  refine ⟨f.corrections,h16,hbudget,((c.outgoing z).exception_count hbudget).2,?_⟩
  change s.d.p*s.q.B ≤ 2*s.d.p*f.corrections.nextB o b.D C₀
  rw [s.hp]
  exact f.corrections.product o b.D C₀ hC ha

end Reserved.Data.Choice
end Slicing.Paper
end
end

@[expose] public section

/-! # §§9–11. From the two signed blocks to the new budget

The numeric inequalities and analytic estimates are separate from
the simultaneous choice of signs, lifts and optimizers. -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix LateSign OrderData Correction
open LiftEnergy (energyCoeff falling Stacked)
open Slicing.Body (signingConstant)
variable {N n k m : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {o : OrderData N n k} {C μ D B : ℝ} {I K : Finset (Fin n)}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {b : RowWidths N}

namespace Signing
structure Coefficients (s : MaxInput N n k ι)
    (b : RowWidths N) (ε G F A B R K C : ℝ) : Prop where
  late : s.late = true
  now : s.q.now ≠ 0
  cp : 0 ≤ s.cp
  D : 1 < b.D
  Fnn : 0 ≤ F
  Ann : 0 ≤ A
  Bnn : 0 ≤ B
  direct : A+1+400 ≤ K
  cf : 4*K ≤ s.d.Cf
  ch : 8*(K+2*s.d.Cf) ≤ s.d.Ch
  miss : ε ≤ 1/8
  marks : s.d.Ch/4*G/s.q.M ≤ 1/2000
  rows : failCoeff s.d.Cf s.d.Ch (R+112*B) K G F ≤ C
  small : failCoeff s.d.Cf s.d.Ch (R+112*B) K G F*T N^(-varsigma N b.D) ≤ 1/2000
  lift : 4*B*T N^(-2*varsigma N b.D) ≤ 1/1000

end Signing

namespace LateSign
variable {Λ₀ : ℝ} {i : ℕ} {ε G A R K₀ C₀ A₁ δ : ℝ}
  (l : Dyadic o) (hD : 1 < b.D) (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)
  {q : Setup ((l.chain hD incl A₀).freeze b.D) l.group
    ((l.chain hD incl A₀).fixed b.D (falling w r)) w I C μ}
  {input : Reserved.Data (system q) r} (c : input.Choice)

set_option maxHeartbeats 1500000 in
theorem late_budget (z : Signing.PhaseTwoAt P Λ₀ i)
    (hq : Stacked q B) (hc : c.beforeTests b.D B K)
    (hf : falling w r ⊆ o.recent)
    (hAK : (l.chain hD incl A₀).A = o.restrict K) (ha : o.Agrees K s)
    (hsize : 180*signingConstant*Real.sqrt (2*(B+16)) ≤ L N)
    (hδ : tolerance N ≤ δ)
    (h : (c.parts (terminal (l.chain hD incl A₀) b.D *ᵥ c.ξ)).Ready o b A₁ P.θ δ ε G)
    (htail : TailLists input (terminal (l.chain hD incl A₀) b.D) (tolerance N))
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hs : ∀ j, s.d.v j i₀ ≠ 0)
    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1)
    (h22 : w.Eq22)
    (hb : ∀ j ∈ c.signing.linearRows o ∅, |c.signing.fixedShift o c.Yb j/w.g j| ≤ 1/4)
    (hp : Signing.Coefficients s b ε G (65*A₁) A (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    (hB : s.HasBudget) (hC : 0 ≤ C₀)
    (hlog : let hs' := c.signing.next_scales z.rates hfix (c.signing.survivor i₀ h₀ hs);
      ∀ (t : (c.outgoing z).Test) (ht : t.Free c.signing.J)
        (x : Signing.Chosen (hs'.withLinear o ∅ c.Yb) t ht),
        c.matched b.D B K t x.Y →
        c.signing.FallBounds (c.parts (terminal (l.chain hD incl A₀) b.D *ᵥ c.ξ))
          o b.D (65*A₁) P.θ δ x.Y →
        (∀ j ∈ o.Bplus ∩ s.nonfalls w, 1/4 < |(c.signing.test64 t j).1| →
          |c.signing.fallResidual c.ζ x.Y j| ≤ 3*tolerance N) →
        ∃ (Z : ℝ) (a : ℕ), 1 ≤ a ∧ x.input.ExitEstimate Z ∧
          Z + x.budgetBound o c.Yb a b.D (65*A₁) + (c.outgoing z).Φ ≤
            s.gamma/2 + A*T N*(s.d.E.card+c.signing.X+s.dFail w o b.D (65*A₁)) +
            R*(T N^(-2-varsigma N b.D)*s.W w o) +
            ((C₀-1)*s.d.a+s.iota)*s.q.B + x.activeError C₀ + w.stepTerms/400 +
            99/100*(s.Phi w.z+s.Pi w.z) + w.Pstar/5 + s.d.a*s.d.p*t.N/20) :
    ∃ R : Corrections s w (c.outgoing z),
      R.Eq16 o b.D C₀ (1/200) ∧
      (c.outgoing z).betaPlus ≤ R.nextB o b.D C₀ ∧
      (c.outgoing z).E.card ≤ R.nextB o b.D C₀ ∧
      s.d.p*s.q.B ≤ (c.outgoing z).p*R.nextB o b.D C₀ := by
  obtain ⟨hi,hm,_⟩ := before_counts l hD incl A₀ c hq hc hf hAK ha hsize hδ rfl h
  have hx : c.signing.LateConstants o b ε G (65*A₁) A (energyCoeff C s.c₁ r.c₁) R K₀ C₀ :=
    ⟨hm, hp.late, hp.now, hp.cp, hp.D, hp.Fnn, hp.Ann, hp.Bnn,
      hp.direct,hp.cf,hp.ch,hp.miss,hp.marks,hp.rows,hp.small,hp.lift⟩
  refine c.advance z hc hfix i₀ h₀ hs he hunit h22 hb hx hB hC ?_
  intro _ t ht x hy
  obtain ⟨hfall,hr⟩ := selected l hD incl A₀ c hq hy hf hAK ha hsize hδ htail hi
  obtain ⟨Z,a,ha',hZ,hlog'⟩ := hlog t ht x hy hfall hr
  exact x.lateErrors_of_budget ha' hp.cp he h22 hfall hZ hlog'

end LateSign
end Slicing.Paper
end
end

@[expose] public section

/-! # §§7–11. Extending a halted face through one late phase-two step -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix Slicing.Manuscript.MatrixDrop
open LateSign LiftEnergy Reserved
open Slicing.Body (signingConstant)
open scoped Classical
variable {N n k t : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S X₀ : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ} {P : Height.Params s.data}
  {q₀ : Groups N k κ} {x₀ : RowData n k}

variable {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
    {c : input.Choice}


variable {Λ₀ A₁ R K₀ C₀ : ℝ} {i : ℕ}

def Budget (c : input.Choice) (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hs : ∀ j, s.d.v j i₀ ≠ 0)
    (A A₁ R C₀ : ℝ) : Prop :=
  let hs' := c.signing.next_scales phase.rates hfix (c.signing.survivor i₀ h₀ hs)
  ∀ (t : (c.outgoing phase).Test) (ht : t.Free c.signing.J)
      (x : Signing.Chosen (hs'.withLinear o ∅ c.Yb) t ht),
    c.matched z.D 4 K t x.Y →
    c.signing.FallBounds (c.parts (LateSign.terminal (d.paddedChain z.hd K) z.D *ᵥ c.ξ))
      o z.D (65*A) P.θ (tolerance N) x.Y →
    (∀ j ∈ o.Bplus ∩ s.nonfalls w, 1/4 < |(c.signing.test64 t j).1| →
      |c.signing.fallResidual c.ζ x.Y j| ≤ 3*tolerance N) →
    ∃ (Z : ℝ) (b : ℕ), 1 ≤ b ∧ x.input.ExitEstimate Z ∧
      Z + x.budgetBound o c.Yb b z.D (65*A) + (c.outgoing phase).Φ ≤
        s.gamma/2 + A₁*T N*(s.d.E.card+c.signing.X+s.dFail w o z.D (65*A)) +
        R*(T N^(-2-varsigma N z.D)*s.W w o) +
        ((C₀-1)*s.d.a+s.iota)*s.q.B + x.activeError C₀ + w.stepTerms/400 +
        99/100*(s.Phi w.z+s.Pi w.z) + w.Pstar/5 + s.d.a*s.d.p*t.N/20

def Advanced (c : input.Choice) (phase : Signing.PhaseTwoAt P Λ₀ i) (C₀ : ℝ) : Prop :=
  (∀ j, (∑ i, ((c.outgoing phase).v j i)^2) = 1) ∧
  (c.outgoing phase).p = priceTwo Λ₀ (i+1) ∧
  (c.outgoing phase).r = radiusTwo N Λ₀ (i+1) ∧
  (c.outgoing phase).Γ = gammaTwo N P.cR Λ₀ (i+1) ∧
  ∃ R : Corrections s w (c.outgoing phase),
    R.Eq16 o z.D C₀ (1/200) ∧
    (c.outgoing phase).betaPlus ≤ R.nextB o z.D C₀ ∧
    (c.outgoing phase).E.card ≤ R.nextB o z.D C₀ ∧
    s.d.p*s.q.B ≤ (c.outgoing phase).p*R.nextB o z.D C₀

set_option maxHeartbeats 2000000 in
theorem Signed.advance (hc : Signed P A ε H c)
    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i^2) ≤ 1)
    (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hs : ∀ j, s.d.v j i₀ ≠ 0)
    (h22 : w.Eq22)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    (hB : s.HasBudget) (hC₀ : 0 ≤ C₀)
    (hlog : Budget c phase hfix i₀ h₀ hs A A₁ R C₀) :
    Advanced c phase C₀ := by
  refine ⟨fun j => (c.outgoing_units phase j i₀ h₀ hs).1,?_,rfl,rfl,?_⟩
  · change 2*s.d.p = _
    rw [phase.price,priceTwo_succ]
  · exact LateSign.late_budget d z.hd (padded K) (extend o.c) c phase hc.stack
      hc.before hc.recent (d.padded_A z.hd K) hc.agree hc.size le_rfl hc.ready hc.tails
      hfix i₀ h₀ hs he hunit h22 hc.shift hnum hB hC₀ hlog

set_option maxHeartbeats 1600000 in
theorem Bounds.step (hb : Bounds h v a P X₀ old C A ε H)
    (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (pl : Bool)
    (ho : o = prev.order hph s.d.a P.ha pl) (hd : q₀.RecentDoubling)
    (haT : o.a ≤ 1/T N) (heC : prev.C ≤ C) (hC : C*T N ≤ L N)
    (hp : o.p = s.d.p) (hpl : pl = true → s.d.a = 1/T N)
    (hr : s.q.Rows s.rows s.c₁ C μ) (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*((4:ℝ)+16)) ≤ L N)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card)
    (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace z.hd F₁).face e).tests (eta N z.D/L N^2) i +
      (d.more z.hd F₁ final old).score e i ≤ 1)
    (hi : I ⊆ K)
    (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hs : ∀ j, s.d.v j i₀ ≠ 0)
    (h22 : w.Eq22)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    (hB : s.HasBudget) (hC₀ : 0 ≤ C₀)
    (hlog : ∀ (q : Sys d z K I w r C μ) (u : Reserved.Data (LateSign.system q) r)
      (c : u.Choice), Stored h v a old u → Signed P A ε H c →
      Budget c phase hfix i₀ h₀ hs A A₁ R C₀) :
    ∃ q : Sys d z K I w r C μ, ∃ u : Reserved.Data (LateSign.system q) r,
      ∃ c : u.Choice, Stored h v a old u ∧ Signed P A ε H c ∧ Advanced c phase C₀ := by
  obtain ⟨q,u,c,g,hc⟩ := hb.sign prev hph hl₀ pl ho hd haT heC hC hp hpl hr hΛ hlarge
    F₁ e he hall hi
  exact ⟨q,u,c,g,hc,hc.advance hb.conditions.eps hb.conditions.unit phase hfix i₀ h₀ hs
    h22 hnum hB hC₀ (hlog q u c g hc)⟩

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §§9–11. Both signed seminorms and the joint lift on the actual choice -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix Slicing.Manuscript.MatrixDrop
open LateSign LiftEnergy Reserved
open Slicing.Body (signingConstant)
open scoped Classical
variable {N n k t : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S X₀ : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ} {P : Height.Params s.data}
  {q₀ : Groups N k κ} {x₀ : RowData n k}

variable {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
    {c : input.Choice}


open Lift
open scoped Pointwise
abbrev Semis (d : Dyadic o) (z : RowWidths N) (K : Finset (Fin n))
    (w : Move s.data) (r : Proposal s.q s.rows) :=
  Seminorms (groupedSpace o d.group ((d.paddedChain z.hd K).fixed z.D (falling w r)) d.last)

def ExtraBound (u : Semis d z K w r) (y : o.Component → X (Width n k d.last)) :=
  ∃ x, u.raw (y+d.slots.extra x) ≤ signingConstant*semiBound 2 ∧
    u.fixed (y+d.slots.extra x) ≤ signingConstant*semiBound 2

structure SignedSemis (u : Semis d z K w r) (c : input.Choice) : Prop where
  lift : ∀ y ∈ signingConstant • q.K, u.lift y ≤ signingConstant*semiBound 1
  first : ExtraBound u (errorVec (LateSign.system q).u
    (fill (input.first c.t c.R) w.z c.α) c.α)
  second : ExtraBound u (errorVec (LateSign.system q).u
    (fill (c.t.J₂ input.κ) (w.z+c.G) c.β) c.β)

theorem SignedSemis.lifts {u : Semis d z K w r} (hu : SignedSemis u c)
    {d' : LogData n k} {t : d'.Test} {y y' : o.Component → X (Width n k d.last)}
    (hy : matchedPair c t y y') :
    u.lift y ≤ signingConstant*semiBound 1 ∧ u.lift y' ≤ signingConstant*semiBound 1 :=
  ⟨hu.lift y hy.1.1,hu.lift y' hy.2.1⟩

set_option maxHeartbeats 1600000 in
theorem Bounds.sign_with (U : Semis d z K w r) (hb : Bounds h v a P X₀ old C A ε H)
    (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (pl : Bool)
    (ho : o = prev.order hph s.d.a P.ha pl) (hd : q₀.RecentDoubling)
    (haT : o.a ≤ 1/T N) (heC : prev.C ≤ C) (hC : C*T N ≤ L N)
    (hp : o.p = s.d.p) (hpl : pl = true → s.d.a = 1/T N)
    (hr : s.q.Rows s.rows s.c₁ C μ) (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*((4:ℝ)+16)) ≤ L N)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card)
    (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace z.hd F₁).face e).tests (eta N z.D/L N^2) i +
      (d.more z.hd F₁ final old).score e i ≤ 1)
    (hi : I ⊆ K) :
    ∃ q : Sys d z K I w r C μ, ∃ u : Reserved.Data (LateSign.system q) r,
      ∃ c : u.Choice, Stored h v a old u ∧ Signed P A ε H c ∧ SignedSemis U c := by
  obtain ⟨ht,q,hroom,hlift,hstack,hori,hcomp,hpack⟩ := h.setup_for_seminorms (I:=I) r v U
    hb.conditions.nle hb.conditions.kle prev hph hl₀ P.ha pl ho hd haT heC hC hb.rows.agree
    hr F₁ e old he hall
  obtain ⟨u,g⟩ := h.prepare v a old (d.slots.system q h.test.vertical ht)
    hb.conditions F₁ e he hall hi hb.comparison
  have hf := g.aligned hb.rows hb.X hb.marks hori hb.cap hb.terminal
  obtain ⟨pack⟩ := g.packed hb.rows (hpack u hf.falls)
  obtain ⟨c,hα,hβ⟩ := u.choose_direct U hroom
  have hex (x : Fin n → ℝ) (β : Vertex n) (hβ :
      errorVec (d.slots.system q h.test.vertical ht).u x β ∈ signingConstant • U.direct) :
      ExtraBound U (errorVec (LateSign.system q).u x β) := by
    change errorVec (d.slots.augmented _ _) x β ∈ _ at hβ
    rw [d.slots.error_shift] at hβ
    exact ⟨_, U.direct_bound hβ⟩
  have hrdy : (c.parts (LateSign.terminal (d.paddedChain z.hd K) z.D *ᵥ c.ξ)).Ready
      o z A P.θ (tolerance N) ε H := by
    intro Y J δ B hJ
    exact g.ready hb (h.realizes F₁ e old he hall) pack hori c B hJ
  have gb := g.base
  have htest : includesTest u.base := gb.tests
  have hre : falling w r ⊆ o.recent := hb.rows.sub.trans (filter_subset _ _)
  have htst (i) : ((d.paddedChain z.hd K).freeze z.D).test i ≤ 1 :=
    (le_add_of_nonneg_right (normSq_nn _)).trans (h.joint_test F₁ e old he hall i)
  have hu (Y : Fin n → ℝ) : LiftEnergy.rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2) := by
    have haL : 1/L N ≤ s.d.a := h.min.trans_eq h.price
    rw [ho]
    refine (prev.order_out hph hl₀ _ P.ha pl haL hpl Y).trans ?_
    let m := prev.order hph s.d.a P.ha pl
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left heC (by norm_num)) m.ap.le) m.pp.le)
      (pow_nonneg m.tp.le _)) (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨q,u.base,c.base hcomp,gb,⟨hstack,?_,hre,hb.rows.agree,hlarge,?_,?_,?_,?_⟩,
    hlift,hex _ _ hα,hex _ _ hβ⟩
  · exact for_all_choices (c.base hcomp) htest P h.late h.cp h.price hp hre hu
      hstack htst hΛ hlarge
  · intro Y J δ B hJ
    exact c.base_ready hcomp hrdy B hJ
  · exact OrdinaryLists.tails d z.hd (padded K) (extend o.c) gb.ordinaryLists
      (d.padded_A z.hd K) hb.rows.agree hb.terminal
  · exact fixed_shift (c.base hcomp) z.hd htest h.late (d.padded_A z.hd K)
      hb.rows.agree hb.shift
  · exact d.num_lists z.hd K final old _ gb.Z hb.rows.agree hp hb.conditions.unit

variable {Λ₀ A₁ R K₀ C₀ : ℝ} {i : ℕ}

set_option maxHeartbeats 1600000 in
theorem Bounds.step_with (U : Semis d z K w r) (hb : Bounds h v a P X₀ old C A ε H)
    (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (pl : Bool)
    (ho : o = prev.order hph s.d.a P.ha pl) (hd : q₀.RecentDoubling)
    (haT : o.a ≤ 1/T N) (heC : prev.C ≤ C) (hC : C*T N ≤ L N)
    (hp : o.p = s.d.p) (hpl : pl = true → s.d.a = 1/T N)
    (hr : s.q.Rows s.rows s.c₁ C μ) (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*((4:ℝ)+16)) ≤ L N)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card)
    (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace z.hd F₁).face e).tests (eta N z.D/L N^2) i +
      (d.more z.hd F₁ final old).score e i ≤ 1)
    (hi : I ⊆ K)
    (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hs : ∀ j, s.d.v j i₀ ≠ 0)
    (h22 : w.Eq22)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    (hB : s.HasBudget) (hC₀ : 0 ≤ C₀)
    (hlog : ∀ (q : Sys d z K I w r C μ) (u : Reserved.Data (LateSign.system q) r)
      (c : u.Choice), Stored h v a old u → Signed P A ε H c → SignedSemis U c →
      Budget c phase hfix i₀ h₀ hs A A₁ R C₀) :
    ∃ q : Sys d z K I w r C μ, ∃ u : Reserved.Data (LateSign.system q) r,
      ∃ c : u.Choice, Stored h v a old u ∧ Signed P A ε H c ∧ SignedSemis U c ∧ Advanced c phase C₀ := by
  obtain ⟨q,u,c,g,hc,hU⟩ := hb.sign_with U prev hph hl₀ pl ho hd haT heC hC hp hpl hr hΛ hlarge
    F₁ e he hall hi
  exact ⟨q,u,c,g,hc,hU,hc.advance hb.conditions.eps hb.conditions.unit phase hfix i₀ h₀ hs
    h22 hnum hB hC₀ (hlog q u c g hc hU)⟩

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # Section 10. Reinserting incoming exceptions via (31) -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix Slicing.Frame Outgoing LateSign RealMove
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {p : u.FallParts} {D A δ : ℝ}

theorem log64 (hA : A ≤ L N) (hi : P.θ⁻¹ ≤ A*L N*T N^2) :
    Real.log (64*s.d.L^5/P.θ) ≤ 9*T N := by
  have hT := s.q.tg
  have hL : 100 ≤ L N := by rw [←s.hL]; exact Scales.large_L
  have hp : 0 < L N := by linarith only [hL]
  have hT₂ : T N^2 ≤ L N := (pow_le_pow_right₀ hT (by decide : 2 ≤ 3)).trans s.q.hcube
  have hθ := P.theta_pos
  rw [s.hL,div_eq_mul_inv]
  refine (Real.log_le_log (by positivity) (show _ ≤ L N^9 from ?_)).trans_eq ?_
  · calc
      _ ≤ L N*L N^5*(L N*L N*L N) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity))
          (hi.trans (mul_le_mul (mul_le_mul_of_nonneg_right hA hp.le) hT₂
            (sq_nonneg _) (by positivity))) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [Real.log_pow]
    push_cast
    rfl

include ht in
theorem endpoint_tests (h₁ : ∀ i ∉ r.F₁, i ∈ u.J) (hph : r.phaseOne = false)
    (he : s.d.ε = 1/(N:ℝ)^10) (S : Finset (Fin k)) (hs : S ⊆ u.ordinary) :
    (∑ j ∈ S, (u.test64 t j).1^2) ≤ 2*r.C*s.q.p*s.q.mStar*t.N := by
  let f (j : Fin k) := (s.d.v j ⬝ᵥ t.D)^2 / ((r.g j)^2+(1/(N:ℝ)^10)^2)
  have hN : 1 ≤ (N:ℝ) := by
    apply Nat.one_le_cast.mpr
    apply Nat.pos_of_ne_zero
    intro hz
    have := s.q.hl
    norm_num [hz,L] at this
  have hr (j) (hj : j ∈ S) : (u.test64 t j).1^2 ≤ 2 * f j := by
    have h₂ : (s.d.ε/w.g j)^2 ≤ 1 := (u.eps_ratio63 (hs hj) he).trans
      ((one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hN)).trans_eq (by norm_num))
    have hg : 0 < (w.g j)^2 := sq_pos_of_ne_zero (abs_pos.mp
      (u.unmarked_pos (u.mem_ordinary.mp (hs hj)).1))
    rw [div_pow,div_le_iff₀ hg,one_mul] at h₂
    change ((s.d.v j ⬝ᵥ t.D) / w.g j)^2 ≤ 2*f j
    unfold f
    rw [div_pow,u.score_eq,←he,←mul_div_assoc,div_le_div_iff₀ hg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (s.d.v j ⬝ᵥ t.D))]
  have hS : S ⊆ univ \ r.I s.q.mStar := fun j hj => mem_sdiff.mpr
    ⟨mem_univ _,fun hi => (u.mem_ordinary.mp (hs hj)).1 (r.endpoint hi)⟩
  have hq := r.eq31 _ (endpoint_mem s.q.mStar) t.D (fun i hi => ht.1 i (h₁ i hi))
  simp only [levelFactor,hph,Bool.false_eq_true,ite_false,mul_one] at hq
  have hq' : (∑ j ∈ S, f j) ≤ r.C*s.q.p*s.q.mStar * (∑ i, t.D i^2) :=
    (sum_le_sum_of_subset_of_nonneg hS (f:=f) (fun j _ _ => by unfold f; positivity)).trans hq
  have hc := r.rows.constants.2
  have hp := s.q.pp
  have hm := zero_lt_one.trans_le s.q.star_ge
  refine (sum_le_sum hr).trans ?_
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (hq'.trans
    (mul_le_mul_of_nonneg_left t.norm_le (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring)

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # Section 10. The two temporary lists -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix Slicing.Frame Outgoing LateSign RealMove
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {p : u.FallParts} {D A δ : ℝ}

variable {j : Fin k}

def outsideSq (_x : Chosen h t ht) (o : OrderData N n k) :=
  ∑ j ∈ s.nonfalls w \ o.Bplus, (u.test64 t j).1^2

def secondOmissions (x : Chosen h t ht) :=
  (u.ordinary ∩ s.nonfalls w).filter fun j => 1/4 < |u.fallRatio x.Y j|

def MissingLargeSmall (x : Chosen h t ht) (o : OrderData N n k) : Prop :=
  ∀ j ∈ u.ordinary, j ∈ o.Bplus ∩ s.nonfalls w → 1/4 < |(u.test64 t j).1| →
    |u.fallRatio x.Y j| ≤ 1/4

theorem skip_alternatives (hf : u.FallBounds p o D A P.θ δ x.Y)
    (hsm : x.MissingLargeSmall o) (hj : j ∈ u.ordinary \ x.retained o) :
    j ∈ s.d.E ∨ (j ∈ s.nonfalls w ∧
      ((j ∈ x.secondOmissions ∧ |(u.test64 t j).1| ≤ 1/4) ∨
       (j ∉ o.Bplus ∧ 1/4 < |(u.test64 t j).1|))) := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
  by_cases ho : j ∈ s.q.ordinary
  · have hn : j ∈ s.nonfalls w := mem_filter.mpr ⟨ho,fun hfall =>
      h₂ (x.falls_retained hf (mem_inter.mpr ⟨mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨ho,(u.mem_ordinary.mp h₁).1⟩,hfall⟩,h₁⟩))⟩
    refine Or.inr ⟨hn,?_⟩
    rcases le_or_gt |(u.test64 t j).1| (1/4) with ha|ha
    · exact Or.inl ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨h₁,hn⟩,lt_of_not_ge fun hy =>
        h₂ (mem_filter.mpr ⟨mem_inter.mpr ⟨h₁,ho⟩,hy,Or.inr (Or.inr ha)⟩)⟩,ha⟩
    exact Or.inr ⟨fun hb => h₂ (mem_filter.mpr ⟨mem_inter.mpr ⟨h₁,ho⟩,
      hsm j h₁ (mem_inter.mpr ⟨hb,hn⟩) ha,Or.inr (Or.inl hb)⟩),ha⟩
  exact Or.inl (by rw [s.hE]; exact mem_sdiff.mpr ⟨mem_univ _,ho⟩)

def skipEnvelope (o : OrderData N n k) (j : Fin k) :=
  (u.test64 t j).1^2/s.d.L^5 +
  (if j ∈ s.d.E then 12*T N else 0) +
  (if j ∈ x.secondOmissions then 12*T N else 0) +
  (if j ∈ s.nonfalls w \ o.Bplus then 200*T N*(u.test64 t j).1^2 else 0)

theorem skip_row (hA : A ≤ L N) (hf : u.FallBounds p o D A P.θ δ x.Y)
    (hsm : x.MissingLargeSmall o) (hj : j ∈ u.ordinary \ x.retained o) :
    u.skippedErr o ∅ t (x.reinsertionScale j) P.θ j + T N ≤ x.skipEnvelope o j := by
  have hl := zero_lt_one.trans_le s.d.L_ge
  have hh := s.q.ht
  have hp := s.q.tp
  have hθ := P.theta_pos
  have hlog := log64 hA hf.invθ
  let a := (u.test64 t j).1
  have hsq : 0 ≤ a^2/s.d.L^5 := by positivity
  have hv : 0 ≤ if j ∈ x.secondOmissions then 12*T N else 0 := by split <;> positivity
  have hv' : 0 ≤ if j ∈ s.nonfalls w \ o.Bplus then 200*T N*a^2 else 0 := by split <;> positivity
  have h₀ : 0 ≤ if j ∈ s.d.E then 12*T N else 0 := by split <;> positivity
  rw [skippedErr,skipEnvelope]
  rcases x.skip_alternatives hf hsm hj with he | ⟨hn,halt⟩
  · have hne : j ∉ s.q.ordinary := (mem_sdiff.mp (s.hE ▸ he : j ∈ s.q.exceptional)).2
    have hlin : j ∉ u.linearRows o ∅ := fun h => hne (mem_filter.mp
      (u.mem_linearRows o ∅ h).2).1
    rw [reinsertionScale,ite_eq_right hne,ite_eq_right hlin,ite_eq_left he]
    linarith only [hlog,hv,hv',hp]
  have ho := (mem_filter.mp hn).1
  rw [reinsertionScale,ite_eq_left ho,mul_one,div_one]
  have h₁ : Real.log (64/P.θ) ≤ 9*T N :=
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ s.d.L_ge)) hθ.le)).trans hlog
  have hi : (if j ∈ u.linearRows o ∅ then 78*|a| else 0) ≤ 78*|a| := by split <;> simp [abs_nonneg]
  rcases halt with ⟨h₂,h₃⟩|⟨h₂,h₃⟩
  · rw [ite_eq_left h₂]
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
    rw [sq_abs] at h₄
    linarith only [h₁,h₃,h₄,hsq,h₀,hh,hi,hv']
  · rw [ite_eq_left (mem_sdiff.mpr ⟨hn,h₂⟩)]
    have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) h₃.le 2
    rw [sq_abs] at h₄
    have h₅ := mul_le_mul_of_nonneg_left h₄ hp.le
    have h₆ := mul_le_mul_of_nonneg_right hh (sq_nonneg a)
    have h₇ := mul_le_mul_of_nonneg_right h₃.le (abs_nonneg (u.test64 t j).1)
    rw [←sq,sq_abs] at h₇
    linarith only [h₁,h₅,h₆,h₇,hsq,h₀,hv,hi,hp,sq_nonneg a]

def skipBound (o : OrderData N n k) :=
  2*r.C*s.q.p*s.q.mStar*t.N/s.d.L^5 + 12*T N*s.d.E.card +
    12*T N*x.secondOmissions.card + 200*T N*x.outsideSq o

theorem skip_sum (hA : A ≤ L N) (hf : u.FallBounds p o D A P.θ δ x.Y)
    (hsm : x.MissingLargeSmall o) (h₁ : ∀ i ∉ r.F₁, i ∈ u.J) (hph : r.phaseOne = false)
    (he : s.d.ε = 1/(N:ℝ)^10) :
    (∑ j ∈ u.ordinary \ x.retained o,
      u.skippedErr o ∅ t (x.reinsertionScale j) P.θ j) +
      ((u.ordinary \ x.retained o).card:ℝ)*T N ≤ x.skipBound o := by
  let S := u.ordinary \ x.retained o
  have hs := sum_le_sum (s:=S) fun j hj => x.skip_row hA hf hsm hj
  have hp := s.q.tp
  have hl := zero_lt_one.trans_le s.d.L_ge
  have hc (U : Finset (Fin k)) :
      (∑ j ∈ S, if j ∈ U then 12*T N else 0) ≤ 12*T N*U.card := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
      (fun j hj => (mem_filter.mp hj).2))) (by positivity)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  refine hs.trans ?_
  simp only [skipEnvelope,sum_add_distrib]
  refine add_le_add (add_le_add (add_le_add ?_ (hc _)) (hc _)) ?_
  · rw [←sum_div]
    exact div_le_div_of_nonneg_right
      (endpoint_tests (ht:=ht) h₁ hph he S sdiff_subset) (by positivity)
  · rw [←sum_filter,←mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (fun j hj => (mem_filter.mp hj).2) (fun _ _ _ => sq_nonneg _)) (by positivity)

theorem skip_all (hA : A ≤ L N) (hf : u.FallBounds p o D A P.θ δ x.Y)
    (hsm : x.MissingLargeSmall o) (h₁ : ∀ i ∉ r.F₁, i ∈ u.J) (hph : r.phaseOne = false)
    (he : s.d.ε = 1/(N:ℝ)^10) {c : ℝ} (hc : c ≤ T N) :
    c*((univ \ x.retained o).card:ℝ) +
      (∑ j ∈ u.ordinary \ x.retained o,
        u.skippedErr o ∅ t (x.reinsertionScale j) P.θ j) ≤
      T N*u.eNext + x.skipBound o := by
  have hh : ((univ \ x.retained o).card:ℝ) =
      u.eNext + ((u.ordinary \ x.retained o).card:ℝ) := by
    have h := card_sdiff_add_card_eq_card (x.retained_sub o)
    have hm := card_sdiff_add_card_eq_card (subset_univ u.exceptions)
    have hn := card_sdiff_add_card_eq_card (subset_univ (x.retained o))
    change ((univ \ x.retained o).card:ℝ) =
      (u.exceptions.card:ℝ) + (((univ \ u.exceptions) \ x.retained o).card:ℝ)
    unfold Signing.ordinary at h
    exact_mod_cast (show (univ \ x.retained o).card =
      u.exceptions.card + ((univ \ u.exceptions) \ x.retained o).card by omega)
  refine (add_le_add (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) le_rfl).trans ?_
  rw [hh]
  linarith only [x.skip_sum hA hf hsm h₁ hph he]

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # Section 10. The second list of temporary omissions from (58) -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix LiftEnergy
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {C μ : ℝ} {K : Finset (Fin n)}

theorem second_card (hr : s.q.Rows s.rows s.c₁ C μ) (ha : o.Agrees K s)
    (hcov : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    (Yb : Fin n → ℝ)
    (hb : ∀ j ∈ o.C, |o.restrict K j ⬝ᵥ Yb| ≤ s.c₁/16) :
    (x.secondOmissions.card:ℝ)*(s.c₁/16)^2 ≤
      rows (o.restrict K) o.C (x.Y-Yb) +
      rows (o.restrict K) (o.recent \ o.C) x.Y + rows s.rows.c s.q.oldRows x.Y := by
  have hc := hr.constants.1
  let I := x.secondOmissions
  have hlarge (j) (hj : j ∈ I) : s.c₁/8 ≤ |s.rows.c j ⬝ᵥ x.Y| := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    have hn := (mem_inter.mp h₁).2
    have he := MaxInput.nonfall_gap w hr hn
    change 1/4 < |(s.d.v j ⬝ᵥ x.Y)/w.g j| at h₂
    rw [←MaxInput.test_ratio w hr (mem_filter.mp hn).1,abs_div,
      lt_div_iff₀ (by linarith only [he,hc])] at h₂
    unfold dotProduct
    linarith only [he,h₂]
  have ho (j) (hj : j ∈ I) : j ∈ s.q.ordinary :=
    (mem_filter.mp (mem_inter.mp (mem_filter.mp hj).1).2).1
  have h₁ : ((I ∩ o.C).card:ℝ)*(s.c₁/16)^2 ≤ rows (o.restrict K) o.C (x.Y-Yb) := by
    rw [←nsmul_eq_mul,←sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=I ∩ o.C) inter_subset_right
      (fun _ _ _ => sq_nonneg _))
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hi,hj⟩ := mem_inter.mp hj
    have hh := hb j hj
    rw [ha j (mem_filter.mp hj).1 (ho j hi),dotProduct_sub]
    rw [ha j (mem_filter.mp hj).1 (ho j hi)] at hh
    have hl := abs_sub_abs_le_abs_sub (s.rows.c j ⬝ᵥ x.Y) (s.rows.c j ⬝ᵥ Yb)
    apply sq_le_sq.mpr
    rw [abs_of_pos (by positivity : 0 < s.c₁/16)]
    linarith only [hlarge j hi,hh,hl]
  have h₂ : (((I \ o.C) ∩ o.recent).card:ℝ)*(s.c₁/16)^2 ≤
      rows (o.restrict K) (o.recent \ o.C) x.Y := by
    rw [←nsmul_eq_mul,←sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=(I \ o.C) ∩ o.recent)
      (fun j hj => mem_sdiff.mpr ⟨(mem_inter.mp hj).2,(mem_sdiff.mp (mem_inter.mp hj).1).2⟩)
      (fun _ _ _ => sq_nonneg _))
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hi,hj⟩ := mem_inter.mp hj
    rw [ha j hj (ho j (mem_sdiff.mp hi).1)]
    exact sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < s.c₁/16)]
                           linarith only [hlarge j (mem_sdiff.mp hi).1,hc])
  have h₃ : (((I \ o.C) \ o.recent).card:ℝ)*(s.c₁/16)^2 ≤
      rows s.rows.c s.q.oldRows x.Y := by
    rw [←nsmul_eq_mul,←sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=(I \ o.C) \ o.recent)
      (fun j hj => (mem_union.mp (hcov (ho j (mem_sdiff.mp (mem_sdiff.mp hj).1).1))).resolve_left
        (mem_sdiff.mp hj).2) (fun _ _ _ => sq_nonneg _))
    refine sum_le_sum fun j hj => sq_le_sq.mpr ?_
    rw [abs_of_pos (by positivity : 0 < s.c₁/16)]
    linarith only [hlarge j (mem_sdiff.mp (mem_sdiff.mp hj).1).1,hc]
  have hd : (x.secondOmissions.card:ℝ) = ((I ∩ o.C).card:ℝ) +
      ((I \ o.C) ∩ o.recent).card + ((I \ o.C) \ o.recent).card := by
    rw [add_assoc,←Nat.cast_add,card_inter_add_card_sdiff,←Nat.cast_add,card_inter_add_card_sdiff]
  rw [hd,add_mul,add_mul]
  exact add_le_add (add_le_add h₁ h₂) h₃

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # Section 10. Separate estimates for the fixed and variable corrections -/
noncomputable section
namespace Slicing.Paper.LateSign
open Finset Matrix OrderData Correction
open LiftEnergy
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n m k : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {C μ B D : ℝ} {I K : Finset (Fin n)}
  {r : Proposal s.q s.rows} {d : LogData n k} {t : d.Test} {Y : Fin n → ℝ}
  (l : Correction.Dyadic o) (hD : 1 < D) (incl : Fin n ↪ Fin m) (A₀ : Fin k → Fin m → ℝ)
  {q : Setup ((l.chain hD incl A₀).freeze D) l.group
    ((l.chain hD incl A₀).fixed D (falling w r)) w I C μ}
  {input : Reserved.Data (system q) r} (c : input.Choice)

theorem uSq_eta (ha : o.a ≤ 1/T N) (D : ℝ) (j : Fin k) :
    o.uSq D j ≤ (eta N D)^2 := by
  by_cases hj : j ∈ o.heavy
  · rw [o.uSq_heavy D hj]
    exact mul_le_of_le_one_right (sq_nonneg _) (max_le (div_le_self zero_le_one o.hl)
      (min_le_right _ _))
  rw [uSq,ite_eq_right hj]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  split
  · exact ha.trans (div_le_self zero_le_one o.tg)
  split
  · exact max_le (div_le_self zero_le_one o.hl) ((min_le_right _ _).trans (min_le_right _ _))
  exact div_le_self zero_le_one o.hl

theorem fixed_small (hb : includesTest input) (hAK : (l.chain hD incl A₀).A = o.restrict K)
    (hsize : 400*signingConstant^2*(eta N D)^2 ≤ (s.c₁/16)^2) (j : Fin k) (hj : j ∈ o.C) :
    |o.restrict K j ⬝ᵥ c.Yb| ≤ s.c₁/16 := by
  let b := l.chain hD incl A₀
  have hpoint : ∀ j, (((b.freeze D).D *ᵥ c.Yb) j)^2 ≤ 400*signingConstant^2 := by
    rw [← fixedPair_sum c]
    exact ((first_sign c hb).fixed_pair (second_sign c hb)).1
  have hp := fixed_pointwise o (b.freeze D) hD (b.scaled D) (fun j _ => hpoint j) j hj
  rw [←hAK]
  apply le_of_sq_le_sq _ (div_nonneg q.hr.constants.1.le (by norm_num))
  rw [sq_abs]
  exact hp.trans ((mul_le_mul_of_nonneg_left (uSq_eta q.ha D j) (by positivity)).trans hsize)

set_option maxHeartbeats 1200000 in
theorem variable_small (hy : c.matched D B K t Y)
    (hAK : (l.chain hD incl A₀).A = o.restrict K) :
    rows (o.restrict K) o.C (Y-c.Yb) ≤
      1008*liftCoeff C s.c₁*(eta N D^2*(o.a*o.p*t.N) + o.Q/L N^14) := by
  obtain ⟨y,y',hh,rfl⟩ := hy.1
  obtain ⟨hker,hcomp⟩ := variable_pair hh.1 hh.2
  let b := l.chain hD incl A₀
  let u := liftVec o l.group (J:=l.last) (k:=k) y + liftVec o l.group (J:=l.last) (k:=k) y'
  have ha := q.ha.trans (div_le_self zero_le_one o.tg)
  have hc : 0 ≤ liftCoeff C s.c₁ := liftCoeff_nn q.hp.pos.le
  obtain ⟨_,hs,hh⟩ := frozen_variable o t (b.freeze D) u l.group hD q.ha' ha
    (by positivity : 0 ≤ 4*liftCoeff C s.c₁) q.hm (by norm_num : (0:ℝ) ≤ 11)
    (l.count ha q.hm) (l.group_height D) hcomp (b.scaled D)
    (b.price_height D l.group hD q.hm (l.group_height D)) (b.zero_or_prior D (falling w r) u hker)
  rw [add_sub_cancel_left,pairedLift_eq,←hAK]
  have hQ := o.Q_nn
  have ht := t.nn
  have hL := o.lp
  have hp := o.pp
  have ha' := o.ap
  exact (variable_rows o hD q.ha' ha (by positivity : 0 ≤ 126*(4*liftCoeff C s.c₁)) hs
    (hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)))).trans_eq
      (by ring)

end Slicing.Paper.LateSign
end
end

@[expose] public section

/-! # Section 10. A matched large nonfall is not temporarily omitted -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests.Stored
open Finset Matrix Slicing.Manuscript Slicing.Manuscript.MatrixDrop
open LateSign LiftEnergy Reserved
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n k b : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ : ℝ} {q : Reserved.System w o I C μ b}
  {u : Reserved.Data q r} (g : Stored h v a old u) (c : u.Choice)
  {P : Height.Params s.data} {d' : LogData n k}
  {hs : c.signing.Scales P d'} {t : d'.Test} {ht : t.Free c.signing.J}
  (x : Signing.Chosen hs t ht)

include g in
theorem not_omitted (ha : o.Agrees K s)
    (hc : max (eta N z.D) (2*oldWidth N)*(4*signingConstant)+4*tolerance N ≤ r.c₁/8)
    (hr : ∀ j ∈ o.Bplus ∩ s.nonfalls w, 1/4 < |(c.signing.test64 t j).1| →
      |c.signing.fallResidual c.ζ x.Y j| ≤ 3*tolerance N) :
    x.MissingLargeSmall o := by
  intro j hj hbj hl
  have hδ := hr j hbj hl
  obtain ⟨hb,hn⟩ := mem_inter.mp hbj
  obtain ⟨ho,hn⟩ := mem_filter.mp hn
  obtain ⟨i,l,x₀,hx,_,hx'⟩ := g.normalized ha ho (fun h => (h (mem_filter.mp hb).1).elim)
  have he (v : Fin n → ℝ) : s.d.v j ⬝ᵥ v/s.target j = s.rows.c j ⬝ᵥ v := by
    simp only [MaxInput.rows,RowData.c,dotProduct,sum_div,div_mul_eq_mul_div]
  have h₁ : |s.d.v j ⬝ᵥ c.ξ/s.target j| ≤
      max (eta N z.D) (2*oldWidth N)*(4*signingConstant) := by
    rw [he,hx,smul_dotProduct,smul_eq_mul,abs_mul]
    exact mul_le_mul hx' (c.auxiliary _) (abs_nonneg _) ((abs_nonneg _).trans hx')
  have h₂ : |s.d.v j ⬝ᵥ c.G/s.target j| ≤ tolerance N := by
    have hg : s.rows.c j = (6*tolerance N) • u.U j := by rw [g.U j ho]; exact gaussian_row s j
    rw [he,hg,smul_dotProduct,smul_eq_mul,abs_mul]
    have hp := tolerance_pos o.lp
    rw [abs_of_pos (by positivity : 0 < 6*tolerance N)]
    exact (mul_le_mul_of_nonneg_left (c.gaussian j) (by positivity)).trans_eq (by ring)
  have h₃ : |s.d.v j ⬝ᵥ x.Y/s.target j| ≤ r.c₁/8 := by
    have hd : c.signing.delta j = s.d.v j ⬝ᵥ c.ξ + s.d.v j ⬝ᵥ c.ζ + s.d.v j ⬝ᵥ c.G := c.delta j
    have hsum : s.d.v j ⬝ᵥ x.Y/s.target j =
        s.d.v j ⬝ᵥ c.ξ/s.target j + s.d.v j ⬝ᵥ c.G/s.target j -
        c.signing.fallResidual c.ζ x.Y j := by rw [Signing.fallResidual,hd]; ring
    rw [hsum]
    exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂))
      hδ).trans (by linarith only [hc]))
  have ht : 0 < s.target j := (r.rows.ordinary_target ho).1
  have he : r.c₁*s.target j ≤ |s.d.ell j| := (r.rows.ordinary_target ho).2
  have hh : |s.d.ell j|/2 ≤ |w.g j| := le_of_not_gt fun h => hn ⟨ho,h⟩
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht] at h₃
  rw [Signing.fallRatio,abs_div,div_le_iff₀ (c.signing.unmarked_pos
    (c.signing.mem_ordinary.mp hj).1)]
  linarith only [he,hh,h₃]

end Slicing.Paper.Correction.Dyadic.Tests.Stored
end
end

@[expose] public section

/-! # Section 10. The first list of temporary omissions from (11) -/
noncomputable section
namespace Slicing.Paper.Signing.Chosen
open Finset Matrix LiftEnergy
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {C μ : ℝ} {K : Finset (Fin n)}

theorem units_estimate (hr : s.q.Rows s.rows s.c₁ C μ) {j : Fin k}
    (hj : j ∈ s.nonfalls w) (Y : Fin n → ℝ) :
    ((s.d.v j ⬝ᵥ Y)/w.g j)^2 ≤ 4/s.c₁^2 * (s.rows.c j ⬝ᵥ Y)^2 := by
  have hc := hr.constants.1
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ s.c₁/2) (MaxInput.nonfall_gap w hr hj) 2
  rw [sq_abs] at he
  rw [← MaxInput.test_ratio w hr (mem_filter.mp hj).1,div_pow]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) he).trans_eq
    (by unfold dotProduct; ring)

theorem uncovered (hr : s.q.Rows s.rows s.c₁ C μ) (ha : o.Agrees K s)
    (hcov : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    (U : Finset (Fin k)) (Y : Fin n → ℝ) :
    (∑ j ∈ s.nonfalls w \ U, ((s.d.v j ⬝ᵥ Y)/w.g j)^2) ≤
      4/s.c₁^2 * (rows (o.restrict K) (o.recent \ U) Y + rows s.rows.c s.q.oldRows Y) := by
  let I := s.nonfalls w \ U
  let f (j : Fin k) := (s.rows.c j ⬝ᵥ Y)^2
  have h₁ : (∑ j ∈ I ∩ o.recent, f j) ≤ rows (o.restrict K) (o.recent \ U) Y := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=I ∩ o.recent) (t:=o.recent \ U)
      (fun j hj => mem_sdiff.mpr ⟨(mem_inter.mp hj).2,(mem_sdiff.mp (mem_inter.mp hj).1).2⟩)
      (fun _ _ _ => sq_nonneg _))
    exact sum_le_sum fun j hj => by
      rw [ha j (mem_inter.mp hj).2 (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hj).1).1).1]
  have h₂ : (∑ j ∈ I \ o.recent, f j) ≤ rows s.rows.c s.q.oldRows Y :=
    sum_le_sum_of_subset_of_nonneg (fun j hj =>
      (mem_union.mp (hcov (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hj).1).1).1)).resolve_left
        (mem_sdiff.mp hj).2) (fun _ _ _ => sq_nonneg _)
  refine (sum_le_sum (s:=I) fun j hj => units_estimate hr (mem_sdiff.mp hj).1 Y).trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_trans (sum_inter_add_sum_sdiff I o.recent f).symm.le (add_le_add h₁ h₂)

theorem light_restrict (hp : o.Prepared C) {a : ℝ}
    (ha : 1/(o.M*L N*T N) ≤ a) (ha' : a ≤ 1) (K : Finset (Fin n))
    (Y : Fin n → ℝ) :
    rows (o.restrict K) (o.recent.filter (fun j => o.f j < a)) Y ≤
      4*C*o.p*a * ∑ i, Y i^2 := by
  let Z (i : Fin n) := if i ∈ K then Y i else 0
  have hl := o.lp
  have ht := o.tp
  have hm := o.mp
  have hc := hp.pos
  have hpr := o.pp
  have hs : 0 ≤ a := (by positivity : 0 ≤ 1/(o.M*L N*T N)).trans ha
  refine le_trans (le_of_eq ?_) ((hp.light a ha ha' Z).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · apply sum_congr rfl
    intro j _
    congr 1
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ K <;> simp [OrderData.restrict,Z,hi]
  exact sum_le_sum fun i _ => by by_cases hi : i ∈ K <;> simp [Z,hi,sq_nonneg]

theorem outsideSq_bound (hr : s.q.Rows s.rows s.c₁ C μ) (hp : o.Prepared C)
    (ha : o.Agrees K s) (hcov : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    (hl : s.late = true) (he : o.p = s.d.p) (hm : o.M ≤ T N)
    (hh : o.fend ≤ o.a/(o.M*T N)) :
    x.outsideSq o ≤ (20*C/s.c₁^2)*(o.a*o.p*t.N)/(o.M*T N) := by
  have ht := o.tp
  have hL := o.lp
  have hM := o.mp
  have hc := hr.constants.2
  have hP := o.pp
  have hw : 1/L N^20 ≤ o.fend := by
    refine (one_div_le_one_div_of_le (by positivity) ?_).trans o.fend_lower
    calc
      o.M*L N*T N ≤ T N*L N*T N := by gcongr
      _ = T N^2*L N := by ring
      _ ≤ L N*L N := mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ o.tg (by decide : 2 ≤ 3)).trans o.log_cube) hL.le
      _ ≤ L N^20 := by rw [←sq]; exact pow_le_pow_right₀ o.hl (by decide)
  have h₁ : rows (o.restrict K) (o.recent \ o.Bplus) t.D ≤ 4*C*o.p*o.fend*t.N := by
    have he' : o.recent \ o.Bplus = o.recent.filter (fun j => o.f j < o.fend) := by
      ext j
      simp only [mem_sdiff,OrderData.Bplus,mem_filter,←not_le]
      tauto
    rw [he']
    exact (light_restrict hp o.fend_lower
      (o.fend_le.trans (div_le_self zero_le_one o.hl)) K t.D).trans
        (mul_le_mul_of_nonneg_left t.norm_le (by have := o.fend_pos; positivity))
  have h₂ : rows s.rows.c s.q.oldRows t.D ≤ C*o.p*o.fend*t.N := by
    have ha' := hr.old_frame (s.late_iff.mp hl) t.D
    rw [←s.hp,←he,div_eq_mul_one_div] at ha'
    exact ha'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity)) t.norm_le
      (sum_nonneg fun _ _ => sq_nonneg _) (by have := o.fend_pos; positivity))
  refine (uncovered (w:=w) hr ha hcov o.Bplus t.D).trans
    ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 4/s.c₁^2)).trans ?_)
  calc
    _ = 20*C/s.c₁^2 * (o.p*t.N) * o.fend := by ring
    _ ≤ 20*C/s.c₁^2 * (o.p*t.N) * (o.a/(o.M*T N)) :=
      mul_le_mul_of_nonneg_left hh (by have := t.nn; positivity)
    _ = _ := by ring

end Slicing.Paper.Signing.Chosen
end
end

@[expose] public section

/-! # Section 10. Both temporary omissions for the same chosen test -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix LateSign OrderData Correction LiftEnergy
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical

namespace Signing.Chosen
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht)

def secondBound (_x : Chosen h t ht) (o : OrderData N n k) (C D : ℝ) :=
  (1008*liftCoeff C s.c₁*(eta N D^2*(s.d.a*s.d.p*t.N) + o.Q/L N^14) +
    (2*(3*C))*(4*energyCoeff C s.c₁ r.c₁*
      (T N^(-2-2*varsigma N D)*(s.W w o+u.X) +
        T N^(-2*varsigma N D)*(s.d.a*s.d.p*t.N)))/T N^5)/(s.c₁/16)^2

/-- The frame estimate outside B⁺ can always use the original proposal
constant when the previous ordering has its original preparation. Keeping
this separate from C avoids a dependence on the enlarged signing bound. -/
def outsideWidth (r : Proposal s.q s.rows) (o : OrderData N n k) (C : ℝ) :=
  if o.Prepared r.C ∧ r.c₁ = s.c₁ then r.C else C

def omissions (_x : Chosen h t ht) (o : OrderData N n k) (C D : ℝ) :=
  2*r.C*s.q.p*s.q.mStar*t.N/s.d.L^5 + 12*T N*s.d.E.card +
    12*T N*_x.secondBound o C D + 4000*outsideWidth r o C/s.c₁^2*(s.d.a*s.d.p*t.N)/o.M

end Signing.Chosen

namespace Correction.Dyadic.Tests.Stored
variable {N n k : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reserved.Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ} {P : Height.Params s.data}
  {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
  {c : input.Choice} (g : Stored h v a old input) (hs : Signed P A ε H c)
  {d' : LogData n k} {h' : c.signing.Scales P d'} {t : d'.Test} {ht : t.Free c.signing.J}
  (x : Signing.Chosen h' t ht) {q₀ : Groups N k κ} {x₀ : RowData n k}

include g hs in
set_option maxHeartbeats 1300000 in
theorem second_limit (hy : c.matched z.D 4 K t x.Y)
    (hcov : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    (hl : s.late = true) (ha : o.a = s.d.a) (hp : o.p = s.d.p)
    (hsize : 400*signingConstant^2*(eta N z.D)^2 ≤ (s.c₁/16)^2)
    (hu : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2)) :
    (x.secondOmissions.card:ℝ) ≤ x.secondBound o C z.D := by
  have h₀ := q.hr.constants.1
  have hC := q.hp.pos
  have hF := fixed_small d z.hd (padded K) (extend o.c) c g.tests (d.padded_A z.hd K) hsize
  have hV := variable_small d z.hd (padded K) (extend o.c) c hy (d.padded_A z.hd K)
  have hL := q.hr.old_frame (s.late_iff.mp hl) x.Y
  rw [←s.hp,←hp] at hL
  have h₁ : rows s.rows.c s.q.oldRows x.Y ≤ 3*C*o.p/L N^20 * (∑ i, (x.Y i)^2) :=
    hL.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hC]) o.pp.le) (by positivity))
      (sum_nonneg fun _ _ => sq_nonneg _))
  have h₂ := old_out o q.ha' (by positivity : 0 ≤ 3*C) h₁
    (o.out_restrict K (by positivity) hu x.Y)
  rw [ha,hp] at hV h₂
  rw [Signing.Chosen.secondBound,le_div_iff₀ (by positivity)]
  refine (x.second_card q.hr hs.agree hcov c.Yb hF).trans ?_
  rw [add_assoc,add_comm (rows (o.restrict K) (o.recent \ o.C) x.Y)]
  exact add_le_add hV (h₂.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy.2.2.1 (by positivity)) (by have := o.tp; positivity)))

include g hs in
set_option maxHeartbeats 1300000 in
theorem omissions_limit (hy : c.matched z.D 4 K t x.Y)
    (hcov : s.q.ordinary ⊆ o.recent ∪ s.q.oldRows)
    (hl : s.late = true) (ha : o.a = s.d.a) (hp : o.p = s.d.p)
    (hsize : 400*signingConstant^2*(eta N z.D)^2 ≤ (s.c₁/16)^2)
    (hu : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2))
    (hpl : o.plateau = true → o.a = 1/T N) :
    x.skipBound o ≤ x.omissions o C z.D := by
  have ht := o.tp
  have h₂ := g.second_limit hs x hy hcov hl ha hp hsize hu
  have h₁ : x.outsideSq o ≤ (20*Signing.Chosen.outsideWidth r o C/s.c₁^2)*
      (o.a*o.p*t.N)/(o.M*T N) := by
    rw [Signing.Chosen.outsideWidth]
    split
    next h =>
      have hr : s.q.Rows s.rows s.c₁ r.C r.multiplier := h.2 ▸ r.rows
      exact x.outsideSq_bound hr h.1 hs.agree hcov hl hp q.hm
        (o.fend_le_accel q.ha' hpl q.hm)
    exact x.outsideSq_bound q.hr q.hp hs.agree hcov hl hp q.hm
      (o.fend_le_accel q.ha' hpl q.hm)
  rw [ha,hp] at h₁
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by positivity)))
    ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 200*T N)).trans_eq ?_)
  have hM := o.mp
  have hc := q.hr.constants.1
  field_simp
  ring

end Correction.Dyadic.Tests.Stored

namespace Signing.Chosen
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {r : Proposal s.q s.rows} {P : Height.Params s.data} {d : LogData n k}
  {u : Signing s w r} {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}
  (x : Chosen h t ht) {o : OrderData N n k} {D A δ : ℝ} {p : u.FallParts}

def remainingRows (o : OrderData N n k) (Yb : Fin n → ℝ) (b : ℕ) :=
  ∑ j ∈ x.retained o \ u.passingFalls,
    (u.keptErr o ∅ Yb t x.Y 0 j + u.rowCoeff b*(u.fallRatio x.Y j)^2)

def strippedBound (o : OrderData N n k) (Yb : Fin n → ℝ) (b : ℕ) (C D A : ℝ) :=
  2*(480*s.q.B*s.d.T/s.d.L^10 + 3/2*s.d.a*s.d.p*(∑ i, (x.Y i)^2) +
    (s.Phi w.z+s.Pi w.z)/b) + 10*T N*u.eNext +
  (13+11*(4+u.rowCoeff b))*A*
    (T N^(1-varsigma N D)*u.X + T N^(-2-varsigma N D)*s.W w o) +
  u.passingFalls.card*(1/(N:ℝ)^14) + x.remainingRows o Yb b + x.omissions o C D

theorem stripped_bound (Yb : Fin n → ℝ) (b : ℕ) {C : ℝ}
    (hA : A ≤ L N) (hf : u.FallBounds p o D A P.θ δ x.Y)
    (hsm : x.MissingLargeSmall o) (h₁ : ∀ i ∉ r.F₁, i ∈ u.J) (hph : r.phaseOne = false)
    (he : s.d.ε = 1/(N:ℝ)^10) (hc : 2*(s.τ+64*s.cp+32) ≤ T N)
    (hbound : x.skipBound o ≤ x.omissions o C D) :
    x.stripped o Yb b D A ≤ x.strippedBound o Yb b C D A := by
  have h₀ := x.skip_all hA hf hsm h₁ hph he hc
  have hθ : Real.log (4/P.θ) ≤ 9*T N := by
    have hp := P.theta_pos
    exact (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 64).trans (le_mul_of_one_le_right (by norm_num)
        (one_le_pow₀ s.d.L_ge))) hp.le)).trans (log64 hA hf.invθ)
  unfold stripped strippedBound remainingRows
  linarith only [h₀,hbound,mul_le_mul_of_nonneg_left hθ
    (show 0 ≤ u.eNext from Nat.cast_nonneg _)]

end Signing.Chosen
end Slicing.Paper
end
end

@[expose] public section

/-! # §§9–11. Simultaneous signs, temporary omissions and (65) -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix Slicing.Manuscript.MatrixDrop
open LateSign LiftEnergy Reserved
open Slicing.Body (signingConstant)
open scoped Classical
variable {N n k t : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S X₀ : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ} {P : Height.Params s.data}
  {q₀ : Groups N k κ} {x₀ : RowData n k}

variable {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
    {c : input.Choice}


variable {Λ₀ A₁ R K₀ C₀ : ℝ} {i : ℕ}


open Slicing.Frame (f₀)
open Reserved.Data.Choice (weight53 weight53_nn)

structure PaymentReady (o : OrderData N n k) (a : Reservation w r I z)
    (X₀ : Finset (Fin k)) (A : ℝ) : Prop where
  ages : ∀ j ∈ s.q.ordinary, j ∈ o.recent ↔ j ∉ s.q.oldRows
  width : ∃ W : ℝ, W^2 ≤ 1 ∧ s.rows.columns s.q.ordinary W
  remain : ∀ j ∈ (s.q.ordinary \ X₀) ∩ o.B, s.d.p*(s.target j)^2 ≤ L N →
    1/2 ≤ ∑ i ∈ w.F₀, s.d.v j i^2
  face : ∀ i ∉ r.F₁, i ∈ I
  size : 400*signingConstant^2*(eta N z.D)^2 ≤ (s.c₁/16)^2
  caps : max (eta N z.D) (2*oldWidth N)*(4*signingConstant)+4*tolerance N ≤ r.c₁/8
  large : 65*A ≤ L N
  scale : 2*(s.τ+64*s.cp+32) ≤ T N
  gamma : L N^91 ≤ s.d.Γ

theorem PaymentReady.cover (b : PaymentReady o a X₀ A) :
    s.q.ordinary ⊆ o.recent ∪ s.q.oldRows := by
  intro j hj
  by_cases ho : j ∈ s.q.oldRows
  · exact mem_union_right _ ho
  exact mem_union_left _ ((b.ages j hj).mpr ho)

theorem PaymentReady.new (b : PaymentReady o a X₀ A) :
    ∀ j ∈ o.B, j ∉ s.q.oldRows := by
  intro j hj ho
  exact (b.ages j (s.q.oldRows_subset ho)).mp (mem_filter.mp hj).1 ho

variable {d' : LogData n k} {h' : c.signing.Scales P d'} {t' : d'.Test}
    {ht : t'.Free c.signing.J}

theorem PaymentReady.norm (b : PaymentReady o a X₀ A)
    (hb : Bounds h v a P X₀ old C A ε H)
    (x : Signing.Chosen h' t' ht) :
    ∀ j ∈ x.reserveRows o, 1/2 ≤ ∑ i ∈ w.F₀, s.d.v j i^2 := by
  intro j hj
  obtain ⟨hj,hsmall⟩ := mem_filter.mp hj
  obtain ⟨hj,hB⟩ := mem_inter.mp hj
  have hn : j ∈ c.signing.ordinary := by
    rcases mem_union.mp hj with h|h
    · exact (mem_inter.mp h).2
    exact x.retained_sub o (mem_sdiff.mp (mem_filter.mp h).1).1
  have hX := (c.signing.mem_ordinary.mp hn).1
  rw [hb.marks] at hX
  exact b.remain j (mem_inter.mpr ⟨mem_sdiff.mpr
    ⟨x.exposed_ordinary hj,fun h => hX (mem_union_left _ h)⟩,hB⟩) hsmall

set_option maxHeartbeats 1600000 in
theorem PaymentReady.payment (b : PaymentReady o a X₀ A)
    (hb : Bounds h v a P X₀ old C A ε H)
    (g : Stored h v a old input) (hc : Signed P A ε H c)
    (hp : o.p = s.d.p)
    (hu : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2))
    (hpl : o.plateau = true → o.a = 1/T N)
    (x : Signing.Chosen h' t' ht)
    (hy : c.matched z.D 4 K t' x.Y)
    (hf : c.signing.FallBounds (c.parts (LateSign.terminal (d.paddedChain z.hd K) z.D *ᵥ c.ξ))
      o z.D (65*A) P.θ (tolerance N) x.Y)
    (hr : ∀ j ∈ o.Bplus ∩ s.nonfalls w, 1/4 < |(c.signing.test64 t' j).1| →
      |c.signing.fallResidual c.ζ x.Y j| ≤ 3*tolerance N) (a₀ : ℕ) :
    x.budgetBound o c.Yb a₀ z.D (65*A) + x.tangentRemainder ≤
      x.strippedBound o c.Yb a₀ C z.D (65*A) + x.payment o z.D (65*A) (weight53 input 1) +
        ∑ j, f₀ (x.input.quotient x.U j) := by
  obtain ⟨W,hW,hcol⟩ := b.width
  have hsm := g.not_omitted c x hc.agree b.caps hr
  have hm := g.omissions_limit hc x hy b.cover h.late h.price hp b.size hu hpl
  have h₀ := x.stripped_bound c.Yb a₀ b.large hf hsm b.face hb.conditions.phase
    hb.conditions.eps b.scale hm
  have h₁ := x.payment65_le (weight53_nn input 1) b.gamma hf
  exact (c.budget_payment x hc.num b.new hW hcol (b.norm hb x) hc.recent rfl hf hr
    hb.conditions.unit a₀).trans (add_le_add (add_le_add h₀ h₁) le_rfl)

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §11. A late step reduced to its scalar inequality and the height estimate -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix Slicing.Manuscript.MatrixDrop
open LateSign LiftEnergy Reserved
open Slicing.Body (signingConstant)
open scoped Classical
variable {N n k t : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S X₀ : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ} {P : Height.Params s.data}
  {q₀ : Groups N k κ} {x₀ : RowData n k}

variable {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
    {c : input.Choice}


variable {Λ₀ A₁ R K₀ C₀ : ℝ} {i : ℕ}


open Slicing.Frame (f₀)
open Reserved.Data.Choice (weight53 weight53_nn)

def Reduced (c : input.Choice) (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hs : ∀ j, s.d.v j i₀ ≠ 0)
    (A A₁ R C₀ : ℝ) : Prop :=
  let hs' := c.signing.next_scales phase.rates hfix (c.signing.survivor i₀ h₀ hs)
  ∀ (t : (c.outgoing phase).Test) (ht : t.Free c.signing.J)
      (x : Signing.Chosen (hs'.withLinear o ∅ c.Yb) t ht),
    c.matched z.D 4 K t x.Y →
    c.signing.FallBounds (c.parts (LateSign.terminal (d.paddedChain z.hd K) z.D *ᵥ c.ξ))
      o z.D (65*A) P.θ (tolerance N) x.Y →
    (∀ j ∈ o.Bplus ∩ s.nonfalls w, 1/4 < |(c.signing.test64 t j).1| →
      |c.signing.fallResidual c.ζ x.Y j| ≤ 3*tolerance N) →
    ∃ (Z : ℝ) (b : ℕ), 1 ≤ b ∧ x.input.ExitEstimate
      (Z - ∑ j, f₀ (x.input.quotient x.U j)) ∧
      Z + x.strippedBound o c.Yb b C z.D (65*A) + x.payment o z.D (65*A) (weight53 input 1) +
        (c.outgoing phase).Φ - x.tangentRemainder ≤
        s.gamma/2 + A₁*T N*(s.d.E.card+c.signing.X+s.dFail w o z.D (65*A)) +
        R*(T N^(-2-varsigma N z.D)*s.W w o) +
        ((C₀-1)*s.d.a+s.iota)*s.q.B + x.activeError C₀ + w.stepTerms/400 +
        99/100*(s.Phi w.z+s.Pi w.z) + w.Pstar/5 + s.d.a*s.d.p*t.N/20


set_option maxHeartbeats 2000000 in
theorem PaymentReady.reduce (b : PaymentReady o a X₀ A)
    (hb : Bounds h v a P X₀ old C A ε H) (g : Stored h v a old input) (hc : Signed P A ε H c)
    (hp : o.p = s.d.p)
    (hu : ∀ Y, rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2))
    (hpl : o.plateau = true → o.a = 1/T N)
    (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hs : ∀ j, s.d.v j i₀ ≠ 0)
    (hd : Reduced c phase hfix i₀ h₀ hs A A₁ R C₀) :
    Budget c phase hfix i₀ h₀ hs A A₁ R C₀ := by
  intro t ht x hy hf hr
  obtain ⟨Z,r,h₁,hZ,hpay⟩ := hd t ht x hy hf hr
  refine ⟨_,r,h₁,hZ,?_⟩
  linarith only [hpay,b.payment hb g hc hp hu hpl x hy hf hr r]

set_option maxHeartbeats 1600000 in
theorem Bounds.reduced_step (U : Semis d z K w r) (hb : Bounds h v a P X₀ old C A ε H)
    (b : PaymentReady o a X₀ A) (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (pl : Bool)
    (ho : o = prev.order hph s.d.a P.ha pl) (hd : q₀.RecentDoubling)
    (haT : o.a ≤ 1/T N) (heC : prev.C ≤ C) (hC : C*T N ≤ L N)
    (hp : o.p = s.d.p) (hpl : pl = true → s.d.a = 1/T N)
    (hr : s.q.Rows s.rows s.c₁ C μ) (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*((4:ℝ)+16)) ≤ L N)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card)
    (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace z.hd F₁).face e).tests (eta N z.D/L N^2) i +
      (d.more z.hd F₁ final old).score e i ≤ 1)
    (hi : I ⊆ K)
    (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hs : ∀ j, s.d.v j i₀ ≠ 0)
    (h22 : w.Eq22)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    (hB : s.HasBudget) (hC₀ : 0 ≤ C₀)
    (hlog : ∀ (q : Sys d z K I w r C μ) (u : Reserved.Data (LateSign.system q) r)
      (c : u.Choice), Stored h v a old u → Signed P A ε H c → SignedSemis U c →
      Reduced c phase hfix i₀ h₀ hs A A₁ R C₀) :
    ∃ q : Sys d z K I w r C μ, ∃ u : Reserved.Data (LateSign.system q) r,
      ∃ c : u.Choice, Stored h v a old u ∧ Signed P A ε H c ∧ SignedSemis U c ∧ Advanced c phase C₀ := by
  refine hb.step_with U prev hph hl₀ pl ho hd haT heC hC hp hpl hr hΛ hlarge
    F₁ e he hall hi phase hfix i₀ h₀ hs h22 hnum hB hC₀ ?_
  intro q u c g hc hU
  have hu (Y : Fin n → ℝ) : LiftEnergy.rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2) := by
    have haL : 1/L N ≤ s.d.a := h.min.trans_eq h.price
    rw [ho]
    refine (prev.order_out hph hl₀ _ P.ha pl haL hpl Y).trans ?_
    let m := prev.order hph s.d.a P.ha pl
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left heC (by norm_num)) m.ap.le) m.pp.le)
      (pow_nonneg m.tp.le _)) (sum_nonneg fun _ _ => sq_nonneg _)
  have hplateau : o.plateau = true → o.a = 1/T N := by
    rw [ho]
    exact hpl
  exact b.reduce hb g hc hp hu hplateau phase hfix i₀ h₀ hs (hlog q u c g hc hU)

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §9.1. Choosing the signs against the full raw, fixed and variable tests -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix Slicing.Manuscript.MatrixDrop
open LateSign LiftEnergy Reserved
open Slicing.Body (signingConstant)
open scoped Classical
variable {N n k t : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S X₀ : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ} {P : Height.Params s.data}
  {q₀ : Groups N k κ} {x₀ : RowData n k}

variable {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
    {c : input.Choice}


open Lift
open scoped Pointwise

structure SignedRaw (u : Semis d z K w r) (c : input.Choice) : Prop where
  lift : ∀ y ∈ signingConstant • q.K, u.lift y ≤ signingConstant*semiBound 1
  first : d.rawSlots.RawBound (f:=((d.paddedChain z.hd K).freeze z.D)) u
    (input.first c.t c.R) w.z c.α
  second : d.rawSlots.RawBound (f:=((d.paddedChain z.hd K).freeze z.D)) u
    (c.t.J₂ input.κ) (w.z+c.G) c.β
  old : bound55 (oldScalar w r I) c.ξ

theorem SignedRaw.lifts {u : Semis d z K w r} (hu : SignedRaw u c)
    {d' : LogData n k} {t : d'.Test} {y y' : o.Component → X (Width n k d.last)}
    (hy : matchedPair c t y y') :
    u.lift y ≤ signingConstant*semiBound 1 ∧ u.lift y' ≤ signingConstant*semiBound 1 :=
  ⟨hu.lift y hy.1.1,hu.lift y' hy.2.1⟩

set_option maxHeartbeats 1600000 in
theorem Bounds.sign_raw (U : Semis d z K w r) (hb : Bounds h v a P X₀ old C A ε H)
    (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (pl : Bool)
    (ho : o = prev.order hph s.d.a P.ha pl) (hd : q₀.RecentDoubling)
    (haT : o.a ≤ 1/T N) (heC : prev.C ≤ C) (hC : C*T N ≤ L N)
    (hp : o.p = s.d.p) (hpl : pl = true → s.d.a = 1/T N)
    (hr : s.q.Rows s.rows s.c₁ C μ) (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*((4:ℝ)+16)) ≤ L N)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card)
    (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace z.hd F₁).face e).tests (eta N z.D/L N^2) i +
      (d.more z.hd F₁ final old).score e i ≤ 1)
    (hi : I ⊆ K) :
    ∃ q : Sys d z K I w r C μ, ∃ u : Reserved.Data (LateSign.system q) r,
      ∃ c : u.Choice, Stored h v a old u ∧ Signed P A ε H c ∧ SignedRaw U c := by
  obtain ⟨ht,q,hroom,hlift,hstack,hori,hcomp,hpack⟩ := h.setup_for_seminorms (I:=I) r v U
    hb.conditions.nle hb.conditions.kle prev hph hl₀ P.ha pl ho hd haT heC hC hb.rows.agree
    hr F₁ e old he hall
  obtain ⟨u,g⟩ := h.prepare v a old (d.slots.system q h.test.vertical ht)
    hb.conditions F₁ e he hall hi hb.comparison
  have hf := g.aligned hb.rows hb.X hb.marks hori hb.cap hb.terminal
  obtain ⟨pack⟩ := g.packed hb.rows (hpack u hf.falls)
  obtain ⟨c,hα,hβ,hold⟩ := d.slots.choose_raw_row d.rawSlots d.slots_disjoint q h.test.vertical ht
    hcomp u U hroom
  have hrdy : (c.parts (LateSign.terminal (d.paddedChain z.hd K) z.D *ᵥ c.ξ)).Ready
      o z A P.θ (tolerance N) ε H := by
    intro Y J δ B hJ
    exact g.ready hb (h.realizes F₁ e old he hall) pack hori c B hJ
  have gb := g.base
  have htest : includesTest u.base := gb.tests
  have hre : falling w r ⊆ o.recent := hb.rows.sub.trans (filter_subset _ _)
  have htst (i) : ((d.paddedChain z.hd K).freeze z.D).test i ≤ 1 :=
    (le_add_of_nonneg_right (normSq_nn _)).trans (h.joint_test F₁ e old he hall i)
  have hu (Y : Fin n → ℝ) : LiftEnergy.rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2) := by
    have haL : 1/L N ≤ s.d.a := h.min.trans_eq h.price
    rw [ho]
    refine (prev.order_out hph hl₀ _ P.ha pl haL hpl Y).trans ?_
    let m := prev.order hph s.d.a P.ha pl
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left heC (by norm_num)) m.ap.le) m.pp.le)
      (pow_nonneg m.tp.le _)) (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨q,u.base,c.base hcomp,gb,⟨hstack,?_,hre,hb.rows.agree,hlarge,?_,?_,?_,?_⟩,
    hlift,hα,hβ,hold⟩
  · exact for_all_choices (c.base hcomp) htest P h.late h.cp h.price hp hre hu
      hstack htst hΛ hlarge
  · intro Y J δ B hJ
    exact c.base_ready hcomp hrdy B hJ
  · exact OrdinaryLists.tails d z.hd (padded K) (extend o.c) gb.ordinaryLists
      (d.padded_A z.hd K) hb.rows.agree hb.terminal
  · exact fixed_shift (c.base hcomp) z.hd htest h.late (d.padded_A z.hd K)
      hb.rows.agree hb.shift
  · exact d.num_lists z.hd K final old _ gb.Z hb.rows.agree hp hb.conditions.unit

variable {Λ₀ A₁ R K₀ C₀ : ℝ} {i : ℕ}

set_option maxHeartbeats 1600000 in
theorem Bounds.raw_step (U : Semis d z K w r) (hb : Bounds h v a P X₀ old C A ε H)
    (b : PaymentReady o a X₀ A) (prev : Proposal q₀ x₀) (hph : prev.phaseOne = false)
    (hl₀ : q₀.lateStart ≤ q₀.now+1) (pl : Bool)
    (ho : o = prev.order hph s.d.a P.ha pl) (hd : q₀.RecentDoubling)
    (haT : o.a ≤ 1/T N) (heC : prev.C ≤ C) (hC : C*T N ≤ L N)
    (hp : o.p = s.d.p) (hpl : pl = true → s.d.a = 1/T N)
    (hr : s.q.Rows s.rows s.c₁ C μ) (hΛ : L N ^ 200 ≤ s.d.Λ)
    (hlarge : 180*signingConstant*Real.sqrt (2*((4:ℝ)+16)) ≤ L N)
    (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card)
    (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (hall : ∀ i, ((d.beforeFace z.hd F₁).face e).tests (eta N z.D/L N^2) i +
      (d.more z.hd F₁ final old).score e i ≤ 1)
    (hi : I ⊆ K)
    (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hfix : w.J₀ ⊆ I) (i₀ : Fin n) (h₀ : i₀ ∉ I) (hs : ∀ j, s.d.v j i₀ ≠ 0)
    (h22 : w.Eq22)
    (hnum : Signing.Coefficients s z ε H (65*A) A₁ (energyCoeff C s.c₁ r.c₁) R K₀ C₀)
    (hB : s.HasBudget) (hC₀ : 0 ≤ C₀)
    (hlog : ∀ (q : Sys d z K I w r C μ) (u : Reserved.Data (LateSign.system q) r)
      (c : u.Choice), Stored h v a old u → Signed P A ε H c → SignedRaw U c →
      Reduced c phase hfix i₀ h₀ hs A A₁ R C₀) :
    ∃ q : Sys d z K I w r C μ, ∃ u : Reserved.Data (LateSign.system q) r,
      ∃ c : u.Choice, Stored h v a old u ∧ Signed P A ε H c ∧ SignedRaw U c ∧ Advanced c phase C₀ := by
  obtain ⟨q,u,c,g,hc,hU⟩ := hb.sign_raw U prev hph hl₀ pl ho hd haT heC hC hp hpl hr hΛ
    hlarge F₁ e he hall hi
  refine ⟨q,u,c,g,hc,hU,hc.advance hb.conditions.eps hb.conditions.unit phase hfix i₀ h₀ hs
    h22 hnum hB hC₀ ?_⟩
  have hu (Y : Fin n → ℝ) : LiftEnergy.rows o.c (o.recent \ o.C) Y ≤ 3*C*o.a*o.p/T N^5 * (∑ i, Y i^2) := by
    have haL : 1/L N ≤ s.d.a := h.min.trans_eq h.price
    rw [ho]
    refine (prev.order_out hph hl₀ _ P.ha pl haL hpl Y).trans ?_
    let m := prev.order hph s.d.a P.ha pl
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left heC (by norm_num)) m.ap.le) m.pp.le)
      (pow_nonneg m.tp.le _)) (sum_nonneg fun _ _ => sq_nonneg _)
  have hplateau : o.plateau = true → o.a = 1/T N := by
    rw [ho]
    exact hpl
  exact b.reduce hb g hc hp hu hplateau phase hfix i₀ h₀ hs (hlog q u c g hc hU)

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! §10. The actual pair of signs satisfies (19) for every matched lift.
The three seminorms and their indices precede the choice of both signs. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix LateSign LiftEnergy Reserved Lift Outgoing
open Slicing.Body (signingConstant)
open scoped Classical
variable {N n k : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {d : Dyadic o} {K I : Finset (Fin n)}
  {r : Proposal s.q s.rows} {C μ : ℝ}
  {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
  {c : input.Choice}

def Controls (d : Dyadic o) (z : RowWidths N) (K : Finset (Fin n))
    (w : Move s.data) (r : Proposal s.q s.rows) (U : Semis d z K w r) : Prop :=
  SignedTests w (d.paddedChain z.hd K) z.D d.group _ d.rawSlots.e U

theorem controls_exist (d : Dyadic o) (z : RowWidths N) (K : Finset (Fin n))
    (w : Move s.data) (r : Proposal s.q s.rows) :
    ∃ U, Controls d z K w r U :=
  signedTests_exist (d.paddedChain z.hd K) d.group
    (groupedSpace o d.group ((d.paddedChain z.hd K).fixed z.D (falling w r)) d.last)
    d.rawSlots.e w z.D

set_option maxHeartbeats 1400000 in
theorem SignedRaw.eq19 {U : Semis d z K w r} (hs : SignedRaw U c)
    (h : Controls d z K w r U) (hag : o.Agrees K s)
    {d' : LogData n k} {t : d'.Test} {Y : Fin n → ℝ} (hy : c.matched z.D 4 K t Y) :
    |signedForm c.signing t o (c.ξ - Y)| ≤ jointValue w o z.D t.N := by
  obtain ⟨y,y',hm,he⟩ := hy.1
  obtain ⟨x,h₁,h₂,hr,hp⟩ := hs.first
  obtain ⟨x',h₁',h₂',hr',hp'⟩ := hs.second
  obtain ⟨h₃,h₃'⟩ := hs.lifts hm
  let b := d.paddedChain z.hd K
  let f := b.freeze z.D
  let p := groupedSpace o d.group (b.fixed z.D (falling w r)) d.last
  refine signed_joint c.signing t b d.group p d.rawSlots.e z.hd
    (d.padded_A z.hd K) q.hr hag q.hm h (x:=x+x') (y:=y+y') ?_ ?_ ?_ ?_ ?_
  · change (assemble _ _).symm (x+x') ∘ d.rawSlots.e = f.D *ᵥ (c.ξ₁+c.ξ₂)
    rw [map_add,mulVec_add]
    exact congrArg₂ (· + ·) hr hr'
  · have hadd : Lift.proj p (x+x') = Lift.proj p x + Lift.proj p x' := map_add (projCLM p) _ _
    rw [he,hadd]
    unfold p
    rw [hp,hp']
    rfl
  · rw [two_mul]
    exact (map_add_le_add _ _ _).trans (add_le_add h₁ h₁')
  · rw [two_mul]
    exact (map_add_le_add _ _ _).trans (add_le_add h₂ h₂')
  · rw [two_mul]
    exact (map_add_le_add _ _ _).trans (add_le_add h₃ h₃')

theorem SignedRaw.eq19_bound {U : Semis d z K w r} (hs : SignedRaw U c)
    (h : Controls d z K w r U) (hag : o.Agrees K s)
    {d' : LogData n k} {t : d'.Test} {Y : Fin n → ℝ} (hy : c.matched z.D 4 K t Y) :
    |signedForm c.signing t o (c.ξ - Y)| ≤
      jointRate s * eta N z.D * Real.sqrt (o.Q * (o.a*o.p*t.N)) :=
  (hs.eq19 h hag hy).trans (jointValue_bound w q.hr hag q.ha' z.hd t.nn)

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! §10. Removing failures and temporary omissions from the signed sum (64). -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix LiftEnergy Outgoing
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {j : Fin k}
  {D C μ : ℝ} {K : Finset (Fin n)} {r : Proposal s.q s.rows}
  {P : Height.Params s.data} {d : LogData n k} {u : Signing s w r}
  {h : u.Scales P d} {t : d.Test} {ht : t.Free u.J}

theorem Outgoing.abs_F64 (z : ℝ × ℝ) : |F64 z| ≤ 6 := by
  rw [F64]
  rcases le_total (1/2:ℝ) |z.1| with h|h
  · norm_num [χ₀_outer h]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (χ₀_bounds _).1]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (χ₀_bounds _).2).trans
    (fraction_four h z.2)) le_rfl).trans (by norm_num)

theorem Outgoing.rows64_sub (hm : o.M ≤ T N) :
    rows64 w o ⊆ o.C := fun _ hj =>
  o.Bplus_subset_C hm (o.B_subset_Bplus (mem_sdiff.mp (mem_inter.mp hj).1).1)

theorem Signing.fallRatio_total (u : Signing s w r) (Y : Fin n → ℝ)
    (hr : s.q.Rows s.rows s.c₁ C μ) (ha : o.Agrees K s)
    {S : Finset (Fin k)} (hS : S ⊆ o.C) (hn : S ⊆ s.nonfalls w) :
    (∑ j ∈ S, (u.fallRatio Y j)^2) ≤
      (2/s.c₁)^2 * rows (o.restrict K) o.C Y := by
  unfold rows
  rw [mul_sum]
  refine (sum_le_sum (s:=S) (g:=fun j => (2/s.c₁)^2*(o.restrict K j ⬝ᵥ Y)^2) ?_).trans
    (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity))
  intro j hj
  have ho := (mem_filter.mp (hn hj)).1
  rw [ha j (mem_filter.mp (hS hj)).1 ho,fallRatio,← MaxInput.test_ratio w hr ho,div_eq_inv_mul,
    mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (unit_inv hr (hn hj)) 2

namespace Signing.Chosen
variable (x : Chosen h t ht)

def signedSet (o : OrderData N n k) := x.retained o ∩ rows64 w o

theorem omitted_signed (o : OrderData N n k) :
    rows64 w o \ x.signedSet o ⊆ u.exceptions ∪ x.secondOmissions := by
  intro j hj
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hj
  by_cases he : j ∈ u.exceptions
  · exact mem_union_left _ he
  obtain ⟨hm,ho⟩ := mem_inter.mp hb
  have hs : j ∈ u.ordinary := mem_sdiff.mpr ⟨mem_univ _,he⟩
  refine mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hs,ho⟩,lt_of_not_ge fun hy => ?_⟩)
  exact hn (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨hs,(mem_filter.mp ho).1⟩,hy,
    Or.inr (Or.inl (o.B_subset_Bplus (mem_sdiff.mp hm).1))⟩,hb⟩)

theorem signed_remove (hr : s.q.Rows s.rows s.c₁ C μ) (ha : o.Agrees K s)
    (hm : o.M ≤ T N) {ξ : Fin n → ℝ} (hξ : ∀ j ∈ rows64 w o, |u.fallRatio ξ j| ≤ 1) :
    (∑ j ∈ x.signedSet o, (u.fallRatio ξ j-u.fallRatio x.Y j)*F64 (u.test64 t j)) ≤
    |signedForm u t o (ξ-x.Y)| + 12*(u.eNext+x.secondOmissions.card) +
      6*((2/s.c₁)^2 * rows (o.restrict K) o.C x.Y) := by
  let f (j) := (u.fallRatio ξ j-u.fallRatio x.Y j)*F64 (u.test64 t j)
  let S := rows64 w o \ x.signedSet o
  have he : signedForm u t o (ξ-x.Y) = ∑ j ∈ rows64 w o, f j := by
    simp only [signedForm_apply,f,fallRatio,dotProduct_sub,sub_div]
  have hb : S ⊆ rows64 w o := sdiff_subset
  have hl : -(∑ j ∈ S, f j) ≤ ∑ j ∈ S, (12+6*(u.fallRatio x.Y j)^2) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun j hj => ?_
    refine (neg_le_abs _).trans ?_
    unfold f
    rw [abs_mul]
    have hv := mul_le_mul ((abs_sub _ (u.fallRatio x.Y j)).trans (add_le_add (hξ j (hb hj)) le_rfl))
      (abs_F64 (u.test64 t j)) (abs_nonneg _) (by positivity)
    linarith only [hv,sq_nonneg (|u.fallRatio x.Y j|-1/2),sq_abs (u.fallRatio x.Y j)]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hl
  have hc : (S.card:ℝ) ≤ u.eNext+x.secondOmissions.card := by
    unfold eNext
    exact_mod_cast (card_le_card (x.omitted_signed o)).trans (card_union_le _ _)
  have hh := u.fallRatio_total x.Y hr ha (hb.trans (rows64_sub hm)) (hb.trans inter_subset_right)
  have he' : (∑ j ∈ S, f j) + (∑ j ∈ x.signedSet o, f j) = signedForm u t o (ξ-x.Y) :=
    (sum_sdiff (show x.signedSet o ⊆ rows64 w o from inter_subset_right)).trans he.symm
  change (∑ j ∈ x.signedSet o, f j) ≤ _
  linarith only [hl,hc,hh,he',le_abs_self (signedForm u t o (ξ-x.Y))]

end Signing.Chosen
end Slicing.Paper
end
end

@[expose] public section

/-! §10. Signed contribution of the retained rows after both tests of failure. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix LateSign LiftEnergy Reserved Lift Outgoing
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n k : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ : ℝ}
  {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
  {c : input.Choice} (g : Stored h v a old input)
  {P : Height.Params s.data} {d' : LogData n k}
  {hs : c.signing.Scales P d'} {t : d'.Test} {ht : t.Free c.signing.J}
  (x : Signing.Chosen hs t ht)

include g in
theorem Stored.raw_row (c : input.Choice) (ha : o.Agrees K s)
    {j : Fin k} (hj : j ∈ o.recent) (hn : j ∈ s.nonfalls w) :
    |c.signing.fallRatio c.ξ j| ≤
      (2/s.c₁)*(4*signingConstant)*Real.sqrt (o.uSq z.D j) := by
  let p := (d.paddedChain z.hd K).fixed z.D (falling w r)
  obtain ⟨i,h₀⟩ := d.all_recent z.hd K final old p j
  obtain ⟨l,h₁⟩ := g.B i
  have ho := (mem_filter.mp hn).1
  have he : s.rows.c j = (Real.sqrt (o.uSq z.D j)) • input.B l :=
    (d.recent_eq z.hd K ha q.hm hj ho).trans (congrArg _ (h₀.trans h₁))
  rw [Signing.fallRatio,← normal_dot,normal_row q.hr ho,he,smul_dotProduct,
    smul_dotProduct,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hc := q.hr.constants.1
  exact (mul_le_mul (unit_inv q.hr hn) (mul_le_mul_of_nonneg_left (c.auxiliary l)
    (Real.sqrt_nonneg _)) (by positivity) (by positivity)).trans_eq (by ring)

include g in
theorem Stored.raw_abs (c : input.Choice) (ha : o.Agrees K s)
    (hc : (2/s.c₁)*(4*signingConstant)*eta N z.D ≤ 1)
    (j : Fin k) (hj : j ∈ rows64 w o) : |c.signing.fallRatio c.ξ j| ≤ 1 := by
  obtain ⟨hb,hn⟩ := mem_inter.mp hj
  have hr := (mem_filter.mp (mem_sdiff.mp hb).1).1
  have hp := q.hr.constants.1
  have hs := signingConstant_pos
  have he := eta_pos (T_strict o) z.hd
  apply (g.raw_row c ha hr hn).trans
  exact (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (uSq_eta q.ha z.D j)).trans_eq
    (Real.sqrt_sq he.le)) (by positivity)).trans hc

include g in
theorem Stored.gaussian_abs (c : input.Choice) {j : Fin k} (hn : j ∈ s.nonfalls w) :
    |c.signing.fallRatio c.G j| ≤ (2/s.c₁)*tolerance N := by
  have ho := (mem_filter.mp hn).1
  have hp := q.hr.constants.1
  have hg : s.rows.c j = (6*tolerance N) • input.U j := by
    rw [g.U j ho]; exact gaussian_row s j
  rw [Signing.fallRatio,← normal_dot,normal_row q.hr ho,hg,smul_dotProduct,
    smul_dotProduct,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul]
  have htol := tolerance_pos o.lp
  rw [abs_of_pos (show 0 < 6*tolerance N by positivity)]
  exact mul_le_mul (unit_inv q.hr hn) ((mul_le_mul_of_nonneg_left (c.gaussian j)
    (by positivity : 0 ≤ 6*tolerance N)).trans_eq (by ring)) (by positivity) (by positivity)

include g in
theorem SignedRaw.retained {U : Semis d z K w r} (hu : SignedRaw U c)
    (hU : Controls d z K w r U) (ha : o.Agrees K s)
    (hc : (2/s.c₁)*(4*signingConstant)*eta N z.D ≤ 1)
    (hy : c.matched z.D 4 K t x.Y) :
    (∑ j ∈ x.signedSet o, (c.signing.fallRatio c.ξ j - c.signing.fallRatio x.Y j) *
      F64 (c.signing.test64 t j)) ≤
    jointRate s * eta N z.D * Real.sqrt (o.Q * (o.a*o.p*t.N)) +
      12*(c.signing.eNext + x.secondOmissions.card) +
      6*((2/s.c₁)^2 * rows (o.restrict K) o.C x.Y) :=
  (x.signed_remove q.hr ha q.hm (g.raw_abs c ha hc)).trans
    (add_le_add (add_le_add (hu.eq19_bound hU ha hy) le_rfl) le_rfl)

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! §10. The two frame sums for the nonheavy nonfalls in B.
The sum with inverse prices uses one application of (11) per dyadic scale. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Finset Matrix OrderData Slicing.Frame
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {j : Fin k}
  {C μ : ℝ} {K : Finset (Fin n)} {r : Proposal s.q s.rows}
  {d : LogData n k} (u : Signing s w r) (t : d.Test)

def frameFactor (C : ℝ) (s : MaxInput N n k ι) := (2/s.c₁)^2 * (8*C)

theorem frame64 {I : Finset (Fin k)} {b : ℝ} (hb : o.fend ≤ b)
    (hI : I ⊆ rows64 w o) (hF : ∀ j ∈ I, o.f j ≤ b)
    (hp : o.Prepared C) (hr : s.q.Rows s.rows s.c₁ C μ) (ha : o.Agrees K s)
    (y : Fin n → ℝ) :
    (∑ j ∈ I, (normals w j ⬝ᵥ y)^2) ≤ frameFactor C s * o.p * b * (∑ i, y i^2) := by
  let z := fun i => if i ∈ K then y i else 0
  let S := o.recent.filter fun j => o.f j < min 1 (2*b)
  have hs : I ⊆ S := by
    intro j hj
    obtain ⟨hh,he⟩ := mem_sdiff.mp (mem_inter.mp (hI hj)).1
    have ht := (mem_filter.mp hh).1
    exact mem_filter.mpr ⟨ht,lt_min (o.nonheavy_f ht he)
      ((hF j hj).trans_lt (by linarith only [hb,o.fend_pos]))⟩
  have hv : 1/(o.M*L N*T N) ≤ min 1 (2*b) :=
    o.fend_lower.trans (le_min (o.fend_le.trans (div_le_self zero_le_one o.hl))
      (by linarith only [hb,o.fend_pos]))
  have hz : (∑ i, z i^2) ≤ ∑ i, y i^2 := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ K <;> simp [z,hi,sq_nonneg]
  have hc := hp.pos
  have hq := o.pp
  have hn : 0 < b := o.fend_pos.trans_le hb
  have h₀ := (hp.light (min 1 (2*b)) hv (min_le_left _ _) z).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) hz
      (by positivity) (by positivity))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₀ (sq_nonneg (2/s.c₁))).trans_eq
    (by unfold frameFactor; ring))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  refine sum_le_sum fun j hj => ?_
  have hm := (mem_inter.mp (hI hj)).2
  have ho := (mem_filter.mp hm).1
  have he : s.rows.c j ⬝ᵥ y = ∑ i, o.c j i*z i := by
    rw [← ha j (mem_filter.mp (hs hj)).1 ho,dotProduct]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ K <;> simp [z,hi,OrderData.restrict]
  rw [normal_row hr ho,smul_dotProduct,smul_eq_mul,he,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (unit_inv hr hm) 2

theorem test64_sum {I : Finset (Fin k)} {b : ℝ} (hb : o.fend ≤ b)
    (hI : I ⊆ rows64 w o) (hF : ∀ j ∈ I, o.f j ≤ b)
    (hp : o.Prepared C) (hr : s.q.Rows s.rows s.c₁ C μ) (ha : o.Agrees K s) :
    (∑ j ∈ I, u.testSize63 t j) ≤ frameFactor C s * o.p * b * t.N := by
  have hv (j : Fin k) :
      u.testSize63 t j = (normals w j ⬝ᵥ t.D)^2 + quad t.S (normals w j) := by
    rw [← u.test64_norm,← normal_test u t j]
    simp only [Real.sq_sqrt (quad_nn t.ok.2.1 _)]
  have hf := frame64 hb hI hF hp hr ha
  simp only [hv,sum_add_distrib,LogData.Test.N,mul_add]
  refine add_le_add (hf t.D) ?_
  obtain ⟨U,hU⟩ := factor t.ok.2.1
  simp only [← hU,gram_quad,gram_trace]
  rw [sum_comm,show (∑ i, ∑ j, U i j ^2) = (∑ j, ∑ i, U i j ^2) from sum_comm,mul_sum]
  exact sum_le_sum fun j _ => hf (fun i => U i j)

theorem test64_full (hp : o.Prepared C) (hr : s.q.Rows s.rows s.c₁ C μ)
    (ha : o.Agrees K s) :
    (∑ j ∈ rows64 w o, u.testSize63 t j) ≤ frameFactor C s * o.p * t.N := by
  have hb := o.fend_le.trans (div_le_self zero_le_one o.hl)
  have hF (j) (hj : j ∈ rows64 w o) : o.f j ≤ 1 := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp (mem_inter.mp hj).1
    exact (o.nonheavy_f (mem_filter.mp hm).1 hn).le
  simpa only [mul_one] using test64_sum u t hb (Subset.refl _) hF hp hr ha

def band64 (w : Move s.data) (o : OrderData N n k) (i : ℕ) :=
  (rows64 w o).filter fun j => F i/2 < o.f j ∧ o.f j ≤ F i

theorem rows64_f (hj : j ∈ rows64 w o) : o.fend ≤ o.f j ∧ o.f j ≤ 1 := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp (mem_inter.mp hj).1
  exact ⟨o.fend_le.trans (mem_filter.mp hm).2,(o.nonheavy_f (mem_filter.mp hm).1 hn).le⟩

theorem test64_weighted (hp : o.Prepared C) (hr : s.q.Rows s.rows s.c₁ C μ)
    (ha : o.Agrees K s) (hm : o.M ≤ T N) :
    (∑ j ∈ rows64 w o, u.testSize63 t j/o.f j) ≤
      10*T N*frameFactor C s*o.p*t.N := by
  have hex (j) (hj : j ∈ rows64 w o) :=
    F_unique (o.fend_pos.trans_le (rows64_f hj).1) (rows64_f hj).2
  have he : o.scales.biUnion (band64 w o) = rows64 w o := by
    apply Subset.antisymm
    · intro j hj
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
      exact (mem_filter.mp hi).1
    intro j hj
    obtain ⟨i,hi,_⟩ := hex j hj
    exact mem_biUnion.mpr ⟨i,o.mem_scales.mpr ((rows64_f hj).1.trans hi.2),
      mem_filter.mpr ⟨hj,hi⟩⟩
  have hd : (↑o.scales : Set ℕ).PairwiseDisjoint (band64 w o) := by
    intro i _ l _ h
    apply disjoint_left.mpr
    intro j hi hl
    exact h ((hex j (mem_filter.mp hi).1).unique (mem_filter.mp hi).2 (mem_filter.mp hl).2)
  have hi (i : ℕ) (hi : i ∈ o.scales) :
      (∑ j ∈ band64 w o i, u.testSize63 t j/o.f j) ≤ 2*(frameFactor C s*o.p*t.N) := by
    have hf := F_pos i
    have h := test64_sum u t (o.mem_scales.mp hi)
      (show band64 w o i ⊆ rows64 w o from filter_subset _ _) (fun _ hj => (mem_filter.mp hj).2.2)
      hp hr ha
    refine le_trans (b:=∑ j ∈ band64 w o i, u.testSize63 t j/(F i/2)) ?_ ?_
    · exact sum_le_sum fun j hj => div_le_div_of_nonneg_left (u.testSize63_nn t j)
        (half_pos hf) (mem_filter.mp hj).2.1.le
    rw [←sum_div,div_le_iff₀ (half_pos hf)]
    exact h.trans_eq (by ring)
  rw [← he,sum_biUnion hd]
  refine (sum_le_sum hi).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hn := t.nn
  have hc := hp.pos
  have hv := o.pp
  exact (mul_le_mul_of_nonneg_right (o.scale_count hm)
    (show 0 ≤ 2*(frameFactor C s*o.p*t.N) by unfold frameFactor; positivity)).trans_eq (by ring)
end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! §10. Summation of the clipped size of the nonheavy tests. -/
noncomputable section
namespace Slicing.Paper.Outgoing
open Finset Matrix Gauss LiftEnergy
variable {N n k : ℕ} {ι : Type*} {o : OrderData N n k}
  {s : MaxInput N n k ι} {w : Move s.data} {j : Fin k}
  {D C μ : ℝ} {K : Finset (Fin n)} {r : Proposal s.q s.rows}
  {d : LogData n k} (u : Signing s w r) (t : d.Test)

def mass (j : Fin k) := min 1 (Real.sqrt (u.testSize63 t j))

theorem mass_nn (j : Fin k) : 0 ≤ mass u t j := le_min zero_le_one (Real.sqrt_nonneg _)

theorem mass_sq (j : Fin k) : mass u t j ^2 ≤ u.testSize63 t j :=
  (pow_le_pow_left₀ (mass_nn u t j) (min_le_right _ _) 2).trans_eq
    (Real.sq_sqrt (u.testSize63_nn t j))

theorem F64_mass (j : Fin k) : |F64 (u.test64 t j)| ≤ 32*mass u t j := by
  rw [mass,← u.test64_norm]
  generalize u.test64 t j = z
  obtain ⟨a,b⟩ := z
  simp only
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 32),mul_one]
  refine le_min ((abs_F64 _).trans (by norm_num)) ?_
  have ha : |a-0| ≤ Real.sqrt (a^2+b^2) := by
    rw [sub_zero,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hb : |b-0| ≤ Real.sqrt (a^2+b^2) := by
    rw [sub_zero,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  simpa only [show F64 (0,0) = 0 from F64_zero,sub_zero] using F64_diff ha hb

theorem signed_sub : rows64 w o ⊆ o.recent :=
  fun _ hj => (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hj).1).1).1

def massSum (s : MaxInput N n k ι) (o : OrderData N n k) (C R : ℝ) :=
  Real.sqrt (o.Q * (10*T N*frameFactor C s*o.p*R/o.a))

theorem mass_sum {S : Finset (Fin k)} (hI : S ⊆ rows64 w o) (hp : o.Prepared C)
    (hr : s.q.Rows s.rows s.c₁ C μ) (ha : o.Agrees K s) (hm : o.M ≤ T N) :
    (∑ j ∈ S, mass u t j) ≤ massSum s o C t.N := by
  let f j := Real.sqrt (o.q j)
  let g j := mass u t j / f j
  have hf (j) (hj : j ∈ S) : 0 < o.q j := o.q_pos (signed_sub (hI hj))
  have hs (j) (hj : j ∈ S) : f j ^2 = o.q j := Real.sq_sqrt (hf j hj).le
  have he : (∑ j ∈ S, mass u t j) = ∑ j ∈ S, f j * g j := by
    refine sum_congr rfl fun j hj => ?_
    exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hf j hj)).ne').symm
  have h₁ : (∑ j ∈ S, f j ^2) ≤ o.Q := by
    rw [sum_congr rfl hs]
    exact sum_le_sum_of_subset_of_nonneg (hI.trans signed_sub) fun _ hj _ => (o.q_pos hj).le
  have h₂ : (∑ j ∈ S, g j ^2) ≤ 10*T N*frameFactor C s*o.p*t.N/o.a := by
    apply le_trans _ (div_le_div_of_nonneg_right (test64_weighted u t hp hr ha hm) o.ap.le)
    rw [sum_div]
    have hnn (j) (hj : j ∈ rows64 w o) : 0 < o.f j := o.f_pos (signed_sub hj)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hI fun j hj _ =>
      div_nonneg (div_nonneg (u.testSize63_nn t _) (hnn j hj).le) o.ap.le)
    refine sum_le_sum fun j hj => ?_
    rw [show g j = mass u t j / f j from rfl,div_pow,hs j hj,div_div,mul_comm (o.f j)]
    exact (div_le_div_of_nonneg_right (mass_sq u t j) (hf j hj).le).trans
      (div_le_div_of_nonneg_left (u.testSize63_nn t j) (mul_pos o.ap (hnn j (hI hj))) (o.af_le_q j))
  rw [he]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  have hc := hp.pos
  have hv : 0 ≤ frameFactor C s := by unfold frameFactor; positivity
  have ht := t.nn
  have hp' := o.pp
  have ha' := o.ap
  have hT := o.tp
  have hQ := o.Q_nn
  rw [Real.sq_sqrt (by positivity)]
  exact (sum_mul_sq_le_sq_mul_sq S f g).trans (mul_le_mul h₁ h₂
    (sum_nonneg fun _ _ => sq_nonneg _) hQ)

theorem width_mass_sum {S : Finset (Fin k)} (hI : S ⊆ rows64 w o) (hp : o.Prepared C)
    (hr : s.q.Rows s.rows s.c₁ C μ) (ha : o.Agrees K s) :
    (∑ j ∈ S, o.uSq D j * mass u t j ^2) ≤
      eta N D^2 * (o.Q + frameFactor C s*o.p*t.N/L N) := by
  have hq (j) (hj : j ∈ S) := (o.q_pos (signed_sub (hI hj))).le
  have h₁ : (∑ j ∈ S, o.q j) ≤ o.Q :=
    sum_le_sum_of_subset_of_nonneg (hI.trans signed_sub) fun _ hj _ => (o.q_pos hj).le
  have h₂ := (sum_le_sum_of_subset_of_nonneg hI (fun j _ _ => u.testSize63_nn t j)).trans
    (test64_full u t hp hr ha)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add h₁ (div_le_div_of_nonneg_right h₂ o.lp.le)) (sq_nonneg _))
  rw [sum_div,←sum_add_distrib,mul_sum]
  refine sum_le_sum fun j hj => ?_
  refine (mul_le_mul_of_nonneg_right (scale_le o D j) (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left (mass_sq u t j) (one_div_nonneg.mpr o.lp.le)
  rw [div_mul_eq_mul_div 1 (L N) (u.testSize63 t j),one_mul] at h₃
  rcases le_total (o.q j) (1/L N) with h|h
  · rw [max_eq_left h]
    exact h₃.trans (le_add_of_nonneg_left (hq j hj))
  rw [max_eq_right h]
  have hm : mass u t j ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (mass_nn u t j) (min_le_left _ _) 2
  exact (mul_le_of_le_one_right (hq j hj) hm).trans
    (le_add_of_nonneg_right (div_nonneg (u.testSize63_nn t j) o.lp.le))

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! §10. Splitting the errors of a retained nonheavy row.
The term linear in the nonreserved signs stays signed. -/
noncomputable section
namespace Slicing.Paper.Outgoing

def linearFactor (A τ U : ℝ) := 32*τ + 307344*(A^2*U+τ^2)
def secondFactor (b U : ℝ) := 16*b + 307344*b^2*U

theorem signed_account {x y e z G F b A τ U v m : ℝ}
    (hb : 0 ≤ b) (hv : 0 ≤ v) (hu : v ≤ U)
    (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hx : |x| ≤ A * Real.sqrt v) (hG : |G| ≤ τ)
    (hz : |z| ≤ b*Real.sqrt v*|e|) (hf : |F| ≤ 32*m) :
    (x+z+G-y)*F + 102448*((x+z+G)^2+y^2)*m ≤
      (x-y)*F + linearFactor A τ U * m + secondFactor b U * e^2 +
      16*b*(v*m^2) + 102448*y^2 := by
  have h₁ : x^2 ≤ A^2*U := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hv] at h
    exact h.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  have h₂ : G^2 ≤ τ^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hG 2
  have h₃ : z^2 ≤ b^2*U*e^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hv,sq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
      (sq_nonneg _))
  have h₄ : G*F ≤ τ*(32*m) := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul hG hf (abs_nonneg _) ((abs_nonneg _).trans hG))
  have h₅ : z*F ≤ 16*b*(e^2+v*m^2) := by
    have he := sq_nonneg (|e|-Real.sqrt v*m)
    rw [sub_sq,mul_pow,sq_abs,Real.sq_sqrt hv] at he
    apply (le_abs_self _).trans
    rw [abs_mul]
    refine (mul_le_mul hz hf (abs_nonneg _) ((abs_nonneg _).trans hz)).trans ?_
    linarith only [mul_nonneg hb he]
  have h₆ : (x+z+G)^2+y^2 ≤ 3*(A^2*U + τ^2) + 3*z^2 + y^2 := by
    linarith only [h₁,h₂,sq_nonneg (x-z),sq_nonneg (x-G),sq_nonneg (G-z)]
  have h₇ := (mul_le_of_le_one_right (sq_nonneg z) hm').trans h₃
  unfold linearFactor secondFactor
  linarith only [h₄,h₅,h₇,mul_le_of_le_one_right (sq_nonneg y) hm',
    mul_le_mul_of_nonneg_right h₆ hm]

end Slicing.Paper.Outgoing
end
end

@[expose] public section

/-! §10. The retained signed row in the actual chosen correction. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix LateSign LiftEnergy Reserved Lift Outgoing
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n k : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ}
  {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
  {c : input.Choice} (g : Stored h v a old input)
  {P : Height.Params s.data} {d' : LogData n k}
  {hs : c.signing.Scales P d'} {t : d'.Test} {ht : t.Free c.signing.J}
  (x : Signing.Chosen hs t ht)

def massCoeff (s : MaxInput N n k ι) (o : OrderData N n k) (D : ℝ) :=
  linearFactor ((2/s.c₁)*(4*signingConstant)) ((2/s.c₁)*tolerance N) (eta N D^2*o.a)

def secondCoeff (s : MaxInput N n k ι) (o : OrderData N n k) (D : ℝ) :=
  secondFactor (2/s.c₁) (eta N D^2*o.a)

theorem Signed.zeta (hsg : Signed P A ε H c)
    {j : Fin k} (hj : j ∈ rows64 w o) :
    |c.signing.fallRatio c.ζ j| ≤ 2/s.c₁ * Real.sqrt (o.uSq z.D j) * |input.Z 0 j ⬝ᵥ c.ζ| := by
  have hn := (mem_inter.mp hj).2
  have ho := (mem_filter.mp hn).1
  have he := hsg.num.recent j (signed_sub hj) ho
  rw [one_mul] at he
  rw [Signing.fallRatio,← normal_dot,normal_row q.hr ho,he,smul_dotProduct,
    smul_dotProduct,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (unit_inv q.hr hn)
    (Real.sqrt_nonneg _)) (abs_nonneg _)

include g in
set_option maxHeartbeats 1000000 in
theorem Signed.retained_row (hsg : Signed P A ε H c)
    {j : Fin k} (hj : j ∈ x.signedSet o) (b : ℕ) :
    c.signing.keptErr o ∅ c.Yb t x.Y 0 j + c.signing.rowCoeff b*(c.signing.fallRatio x.Y j)^2 ≤
      (c.signing.fallRatio c.ξ j - c.signing.fallRatio x.Y j)*F64 (c.signing.test64 t j) +
      massCoeff s o z.D * mass c.signing t j +
      secondCoeff s o z.D * (input.Z 0 j ⬝ᵥ c.ζ)^2 +
      16*(2/s.c₁)*(o.uSq z.D j * mass c.signing t j^2) +
      (102448+c.signing.rowCoeff b)*(c.signing.fallRatio x.Y j)^2 +
      32*(1/(N:ℝ)^14) := by
  have hm := (mem_inter.mp hj).2
  obtain ⟨hb,hn⟩ := mem_inter.mp hm
  obtain ⟨hB,hh⟩ := mem_sdiff.mp hb
  have hf : j ∉ c.signing.passingFalls := fun hf =>
    (mem_filter.mp hn).2 (mem_filter.mp (mem_inter.mp hf).1).2
  have hl : j ∉ c.signing.linearRows o ∅ := by
    rw [Signing.linearRows,h.late]
    exact fun he => (mem_sdiff.mp he).2 hB
  have hδ : c.signing.delta j/w.g j =
      c.signing.fallRatio c.ξ j+c.signing.fallRatio c.ζ j+c.signing.fallRatio c.G j := by
    rw [show c.signing.delta j = _ from c.delta j,add_div,add_div]
    rfl
  have he := signed_account (div_nonneg (by norm_num : (0:ℝ) ≤ 2) q.hr.constants.1.le)
    (scale_pos o z.hd j).le (scale_nonheavy o z.D q.ha' hh)
    (mass_nn c.signing t j) (min_le_left _ _)
    (g.raw_row c hsg.agree (signed_sub hm) hn)
    (g.gaussian_abs c hn) (hsg.zeta hm) (F64_mass c.signing t j) (y:=c.signing.fallRatio x.Y j)
  simp only [Signing.keptErr,ite_eq_right hf,ite_eq_right hl,ite_eq_right hh,
    ite_self,add_zero,Signing.square64,hδ,Outgoing.mass,massCoeff,secondCoeff]
  unfold Outgoing.mass at he
  linarith only [he]

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! §10. Summing the full signed part of the chosen correction. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset Matrix LateSign LiftEnergy Reserved Lift Outgoing
open Slicing.Body (signingConstant signingConstant_pos)
open scoped Classical
variable {N n k : ℕ} {o : OrderData N n k} {z : RowWidths N}
  {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data} {S : Finset (Fin k)}
  {d : Dyadic o} {K I : Finset (Fin n)} {final : Bool}
  {h : d.Tests z.hd K final w S} {v : h.test.pair.Split w.V}
  {r : Proposal s.q s.rows} {a : Reservation w r I z}
  {old : Finset (Fin k)} {C μ A ε H : ℝ}
  {q : Sys d z K I w r C μ} {input : Reserved.Data (LateSign.system q) r}
  {c : input.Choice} (g : Stored h v a old input)
  {P : Height.Params s.data} {d' : LogData n k}
  {hs : c.signing.Scales P d'} {t : d'.Test} {ht : t.Free c.signing.J}
  (x : Signing.Chosen hs t ht)

def signedPayment (D : ℝ) (b : ℕ) :=
  let r := (2/s.c₁)^2 * rows (o.restrict K) o.C x.Y
  jointRate s * eta N D * Real.sqrt (o.Q * (o.a*o.p*t.N)) +
    12*(c.signing.eNext + x.secondOmissions.card) + 6*r +
    massCoeff s o D * massSum s o C t.N +
    secondCoeff s o D * (415000*input.reserveFactor*c.signing.X) +
    16*(2/s.c₁)*(eta N D^2 * (o.Q + frameFactor C s*o.p*t.N/L N)) +
    (102448+c.signing.rowCoeff b)*r + k*(32*(1/(N:ℝ)^14))

include g in
set_option maxHeartbeats 1800000 in
theorem SignedRaw.total {U : Semis d z K w r} (hu : SignedRaw U c)
    (hU : Controls d z K w r U) (hsg : Signed P A ε H c)
    (hc : (2/s.c₁)*(4*signingConstant)*eta N z.D ≤ 1)
    (hy : c.matched z.D 4 K t x.Y) (b : ℕ) :
    (∑ j ∈ x.signedSet o, (c.signing.keptErr o ∅ c.Yb t x.Y 0 j +
      c.signing.rowCoeff b*(c.signing.fallRatio x.Y j)^2)) ≤ signedPayment x z.D b := by
  have hI : x.signedSet o ⊆ rows64 w o := inter_subset_right
  have h₁ := hu.retained g x hU hsg.agree hc hy
  have h₂ := mass_sum c.signing t hI q.hp q.hr hsg.agree q.hm
  have h₃ : (∑ j ∈ x.signedSet o, (input.Z 0 j ⬝ᵥ c.ζ)^2) ≤
      415000*input.reserveFactor*c.signing.X :=
    (sum_le_sum fun _ _ => le_add_of_nonneg_right (sq_nonneg _)).trans
      (c.pairMoment_sum (x.signedSet o))
  have h₄ := width_mass_sum (D:=z.D) c.signing t hI q.hp q.hr hsg.agree
  have h₅ := c.signing.fallRatio_total x.Y q.hr hsg.agree
    (hI.trans (rows64_sub q.hm)) (hI.trans inter_subset_right)
  have h₆ : ((x.signedSet o).card:ℝ) ≤ k := by
    exact_mod_cast ((card_le_univ (x.signedSet o)).trans_eq (Fintype.card_fin _))
  have h' := q.hr.constants.1
  have ha := o.ap
  have ht := tolerance_pos o.lp
  have hc' := signingConstant_pos
  have hm : 0 ≤ massCoeff s o z.D := by unfold massCoeff linearFactor; positivity
  have hs : 0 ≤ secondCoeff s o z.D := by unfold secondCoeff secondFactor; positivity
  have hb := c.signing.rowCoeff_nn b h.cp
  refine (sum_le_sum fun j hj => hsg.retained_row g x hj b).trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [mul_left_comm (32:ℝ) ((x.signedSet o).card:ℝ)]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₁
    (mul_le_mul_of_nonneg_left h₂ hm)) (mul_le_mul_of_nonneg_left h₃ hs))
      (mul_le_mul_of_nonneg_left h₄ (by positivity)))
      (mul_le_mul_of_nonneg_left h₅ (by positivity))) (mul_le_mul_of_nonneg_right h₆ (show 0 ≤ 32*(1/(N:ℝ)^14) by positivity))

end Slicing.Paper.Correction.Dyadic.Tests
end
end
