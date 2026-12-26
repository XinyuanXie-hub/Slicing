module

public import Slicing.PaperOutgoingCombined

@[expose] public section

/-! # §7. Stopped marks for the actual current coordinate set

The incoming face may be padded by zeros. The preparation acts on the
rows of X only. It starts tracking them before the prescribed deletions
and continues until both column tests pass. -/
noncomputable section
namespace Slicing.Paper.Reserved
open Finset Slicing.Manuscript
open Slicing.Body (signingConstant)
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} {b : RowWidths N}

structure EarlyPlan (w : Move s.data) (r : Proposal s.q s.rows) (b : RowWidths N) where
  e : s.q.Exceptions s.rows
  matchesIn : e.Matches s.d
  marked : e.deferred ⊆ r.X
  hd : r.Dstar = w.Dstar
  face : Finset (Fin n)
  prescribed : Finset (Fin n)
  sub : prescribed ⊆ face
  dense : ∀ j i, i ∈ face → s.d.v j i ≠ 0
  padded : ∀ j i, i ∉ face → s.d.v j i = 0
  hx : ∀ i ∈ face, |w.z i| ≤ 1/2
  Wu : ℝ
  hw : 0 < Wu
  l₀ : ℕ
  δ : ℝ
  κ : ℝ
  cw : ℝ
  K : ℝ
  hl : 0 < l₀
  hδ : 0 < δ
  hδ' : δ ≤ 1/6
  hκ : 0 < κ
  hK : 0 < K
  hcw : 0 ≤ cw
  hcw' : 12*signingConstant*cw ≤ 1

namespace EarlyPlan
variable (p : EarlyPlan w r b)

def extra (N : ℕ) := ⌈20*Real.logb 2 (L N)⌉₊
def threshold := p.δ*RowWidths.σ N s.d.p

abbrev Prepared := Marks.Prepared (fun j => s.d.v (index r.X j))
  p.prescribed p.l₀ (extra N) (2*s.d.p) p.Wu b.W₀ p.threshold

def size := (p.prescribed.card:ℝ) + r.X.card *
    (4*(2*s.d.p/p.Wu^2)*((p.l₀:ℝ)+extra N) + 1/(b.W₀*(p.threshold*2^extra N))^2)

theorem prepare : ∃ z : p.Prepared, z.J ⊆ p.face := by
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have hp := s.d.p_pos
  have hw := b.hw
  have he := b.he
  have hd := p.hδ
  exact Marks.prepare_face _ _ _ (fun j => p.dense _) (fun j => p.padded _) p.sub
    p.hl (by positivity) p.hw (by unfold RowWidths.W₀ RowWidths.δ₀; positivity)
    (by unfold threshold RowWidths.σ; positivity)

variable (z : p.Prepared)
def stopped := z.H.image (index r.X)

def level (j : Fin k) :=
  if hj : j ∈ r.X then z.b (r.X.equivFin ⟨j,hj⟩) else 0

theorem level_index (j : Fin r.X.card) : p.level z (index r.X j) = z.b j := by
  simp [level,index]

theorem stopped_sub : p.stopped z ⊆ r.X := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact index_mem _ _

def reservation (hz : z.J ⊆ p.face) : Reservation w r z.J b where
  incoming := p.e
  matchesIn := p.matchesIn
  marked := p.marked
  hd := p.hd
  H := p.stopped z
  sub := p.stopped_sub z
  level := p.level z
  l₀ := p.l₀
  δ := p.δ
  κ := p.κ
  cw := p.cw
  K := p.K
  hx := fun i hi => p.hx _ (hz hi)
  hl := p.hl
  hδ := p.hδ
  hδ' := p.hδ'
  hκ := p.hκ
  hK := p.hK
  hcw := p.hcw
  hcw' := p.hcw'
  positive := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [p.level_index z]
    exact z.positive i hi
  blocks := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [p.level_index z]
    exact z.blocks i hi

theorem small (j : Fin k) (hj : j ∈ p.stopped z) :
    (∑ i ∈ univ \ z.J, (s.d.v j i)^2) ≤ (p.level z j/(p.threshold*2^extra N))^2 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  rw [p.level_index z]
  exact z.small i hi

private theorem injIndex (X : Finset (Fin k)) : Function.Injective (index X) :=
  fun _ _ h => X.equivFin.symm.injective (Subtype.ext h)

theorem stopped_cap (i : Fin n) (hi : i ∉ z.J) :
    (∑ j ∈ p.stopped z, (s.d.v j i/p.level z j)^2) ≤ b.W₀^2 := by
  rw [stopped,sum_image (injIndex r.X).injOn]
  simp_rw [p.level_index z]
  exact z.stopped i hi

theorem rest : r.X \ p.stopped z = (univ \ z.H).image (index r.X) := by
  ext j
  constructor
  · intro hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    let m := r.X.equivFin ⟨j,hj⟩
    have hm : index r.X m = j := by simp [index,m]
    exact mem_image.mpr ⟨m,mem_sdiff.mpr ⟨mem_univ _,fun he =>
      hn (mem_image.mpr ⟨m,he,hm⟩)⟩,hm⟩
  intro hj
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
  refine mem_sdiff.mpr ⟨index_mem _ _,fun he => ?_⟩
  obtain ⟨l,hl,h⟩ := mem_image.mp he
  exact (mem_sdiff.mp hm).2 ((injIndex _ h) ▸ hl)

theorem moving_cap (i : Fin n) (hi : i ∉ z.J) :
    (∑ j ∈ r.X \ p.stopped z,
      (2*s.d.p)*(s.d.v j i)^2/(∑ l ∈ univ \ z.J, (s.d.v j l)^2)) ≤ p.Wu^2 := by
  rw [p.rest z,sum_image (injIndex r.X).injOn]
  exact z.moving i hi

theorem survivor (hsize : p.size < p.face.card) :
    ∃ i ∈ p.face, i ∉ z.J := by
  by_contra! h
  exact (z.count.trans_lt hsize).not_ge (Nat.cast_le.mpr (card_le_card h))

end EarlyPlan
end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9. Conditional product measure for the early reservation

The reserved signs here are independent, with their original means.
The two errors tested are failures of the stopped marks and deviations
by more than half the tolerance on one of the three normalized lists. -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset Slicing.Joint
variable {n k : ℕ} {L δ σ κ ρ cw : ℝ}
    {J H₁ R : Finset (Fin n)} {x : Fin n → ℝ}

def earlyLaw (R : Finset (Fin n)) (x : Fin n → ℝ) :=
  Independent.mass (x ∘ index R)

theorem earlyLaw_nn (hx : ∀ i ∈ R, |x i| ≤ 1/2) (u : Vertex R.card) :
    0 ≤ earlyLaw R x u :=
  Independent.nonneg (fun i => (hx _ (index_mem R i)).trans (by norm_num)) u

theorem earlyLaw_total (R : Finset (Fin n)) (x : Fin n → ℝ) :
    ∑ u, earlyLaw R x u = 1 := Independent.total _

private theorem anti_concentration {a x : Fin n → ℝ} {d h : ℝ} (b : ℝ)
    (hx : ∀ i, |x i| ≤ 1/2) (hd : 0 < d) (hh : 0 ≤ h)
    (hm : d^2 ≤ h^2 * Joint.energy a d) :
    Independent.probInterval x a b d ≤ 8*h := by
  have hv (i) : 1/2 ≤ 1 - (x i)^2 := by
    have he : (x i)^2 ≤ (1/2 : ℝ)^2 := sq_le_sq.mpr ((hx i).trans (le_abs_self _))
    linarith
  have hu : Joint.energy a d ≤
      2 * ∑ i, (Independent.cap d (a i))^2 * (1 - (x i)^2) := by
    rw [Joint.energy,mul_sum]
    exact sum_le_sum fun i _ => by
      linarith only [mul_le_mul_of_nonneg_left (hv i) (sq_nonneg (Independent.cap d (a i)))]
  have hi := Independent.interval (fun i => (hx i).trans (by norm_num : (1:ℝ)/2 ≤ 1)) a b hd
  let p := Independent.probInterval x a b d
  have h₁ : p^2 * Joint.energy a d ≤ 32*d^2 := by
    unfold p
    linarith only [hi,mul_le_mul_of_nonneg_left hu (sq_nonneg (Independent.probInterval x a b d))]
  have h₂ : p^2 * d^2 ≤ (8*h)^2 * d^2 := by
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg p),
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg h),mul_nonneg (sq_nonneg h) (sq_nonneg d)]
  exact (le_abs_self p).trans
    (abs_le_of_sq_le_sq (le_of_mul_le_mul_right h₂ (sq_pos_of_pos hd)) (by positivity))

theorem early_interval (hx : ∀ i ∈ R, |x i| ≤ 1/2) (hL : 1 ≤ L)
    (v : Fin n → ℝ) (b : ℝ) {d h : ℝ}
    (hd : 0 < d) (hh : 0 ≤ h) (hm : d^2 ≤ h^2 * mass R v d) :
    (∑ u, earlyLaw R x u *
      (if |(∑ i ∈ R, v i * point (signs R u) i) - b| < d/L^40 then (1:ℝ) else 0)) ≤
      8*h := by
  have h : 1 ≤ L := by linarith
  have he : Joint.energy (v ∘ index R) d = mass R v d := by
    simp only [Joint.energy,Function.comp_apply,Joint.cap_sq hd]
    exact sum_index R (fun i => min (d^2) ((v i)^2))
  have hs (u) : (∑ i ∈ R, v i * point (signs R u) i) - b =
      score (v ∘ index R) b (point u) := by
    rw [← sum_index]
    simp only [score,Function.comp_apply,signs_index]
  simp_rw [hs]
  refine le_trans ?_ (anti_concentration (a:= v ∘ index R) (x:=x ∘ index R) b
    (fun i => hx _ (index_mem R i)) hd hh (he.symm ▸ hm))
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (earlyLaw_nn hx u)
  have hle := div_le_self hd.le (one_le_pow₀ h (n:=40))
  split
  next hl => rw [ite_eq_left (hl.trans_le hle)]
  split <;> norm_num

theorem early_missed_mean (hx : ∀ i ∈ R, |x i| ≤ 1/2) (hL : 1 ≤ L)
    (F : Finset (Fin k)) (v : Fin k → Fin n → ℝ) (b d : Fin k → ℝ)
    {h : ℝ} (hh : 0 ≤ h) (hd : ∀ j ∈ F, 0 < d j)
    (hm : ∀ j ∈ F, (d j)^2 ≤ h^2 * mass R (v j) (d j)) :
    (∑ u, earlyLaw R x u * (missed R L F v b d u).card) ≤ F.card * (8*h) := by
  have he := sum_le_sum fun j hj =>
    early_interval hx hL (v j) (b j) (hd j hj) hh (hm j hj)
  rw [sum_const,nsmul_eq_mul,sum_comm] at he
  apply le_trans _ he
  exact sum_le_sum fun u _ => by rw [← mul_sum]; simp [missed]

theorem early_bad_mean (hx : ∀ i ∈ R, |x i| ≤ 1/2)
    (E : Fin k → Fin n → ℝ) (hc : ∀ i ∈ R, (∑ j, (E j i)^2) ≤ cw^2) :
    (∑ u, earlyLaw R x u * (bad R x E u).card) ≤ 4*R.card*cw^2 := by
  have hb (u) : ((bad R x E u).card:ℝ) ≤ 4*∑ j, (E j ⬝ᵥ error R x u)^2 := by
    have hh (j) (hj : j ∈ bad R x E u) : (1:ℝ) ≤ 4*(E j ⬝ᵥ error R x u)^2 := by
      have ht := (mem_filter.mp hj).2
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) ht.le 2,
        sq_abs (E j ⬝ᵥ error R x u)]
    have he := (sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => by positivity))
    simpa only [sum_const,nsmul_eq_mul,mul_one,← mul_sum] using he
  apply (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hb u) (earlyLaw_nn hx u)).trans
  simp_rw [mul_left_comm (earlyLaw _ _ _) 4,← mul_sum]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp_rw [mul_sum,dot_error]
  rw [sum_comm]
  have hv := sum_le_sum (s:=univ) fun j _ => Independent.variance (x ∘ index R) (E j ∘ index R)
  refine hv.trans ?_
  simp only [Function.comp_apply]
  rw [sum_comm]
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
    sum_le_sum (s:=univ) (fun i _ => hc _ (index_mem R i))

end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9. Reservation followed by a conditional Gaussian shift at an early step -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset Slicing.Body
variable {n k l₀ : ℕ} {J : Finset (Fin n)} {H : Finset (Fin k)}
    {v : Fin k → Fin n → ℝ} {d : Fin k → ℝ} {δ σ κ L ρ cw : ℝ} {x : Fin n → ℝ}

theorem sign_early {S : Finset (Fin n)} (x : Fin n → ℝ) (hx : ∀ i ∈ S, |x i| ≤ 1)
    (E M : Fin k → Fin n → ℝ) (hE : ∀ i ∈ S, ∑ j, (E j i)^2 ≤ cw^2)
    (hcw : 0 ≤ cw) (hcw' : 12*signingConstant*cw ≤ 1)
    (hM : ∀ i ∈ S, ∑ j, (M j i)^2 ≤ 1) :
    ∃ ε, (∀ j, |E j ⬝ᵥ displacement S x ε| ≤ 1/6) ∧
      (∀ j, |M j ⬝ᵥ displacement S x ε| ≤ 2*signingConstant) := by
  let c := signingConstant
  have hc : 0 < c := signingConstant_pos
  let D : Fin (k+k) → Fin n → ℝ :=
    Fin.append (fun j => (6*c) • E j) (fun j => (1/2:ℝ) • M j)
  let z := fun i => if i ∈ S then x i else 0
  let B := fun i j => if i ∈ S then D j i else 0
  have hz (i) : |z i| ≤ 1 := by
    by_cases hi : i ∈ S
    · simpa [z,hi] using hx i hi
    simp [z,hi]
  have hB (i) : ∑ j, (B i j)^2 ≤ 1 := by
    by_cases hi : i ∈ S
    · simp only [B,ite_eq_left hi,D,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
        Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
      have he := pow_le_pow_left₀ (by positivity : 0 ≤ 12*c*cw) hcw' 2
      linarith only [hM i hi,he,mul_le_mul_of_nonneg_left (hE i hi) (sq_nonneg c)]
    simp [B,hi]
  obtain ⟨ε,hε,_⟩ := lemma_one (Set.univ : Set (Fin 0 → ℝ)) isClosed_univ
    (fun _ _ => Set.mem_univ _) convex_univ Filter.univ_mem (by norm_num)
    B 0 z 0 hz hB (by simp)
  have hd (j) : |D j ⬝ᵥ displacement S x ε| ≤ c := by
    refine le_trans (le_of_eq (congrArg abs ?_)) (hε j)
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [B,z,displacement_apply,hi,mul_comm]
  refine ⟨ε,fun j => ?_,fun j => ?_⟩
  · have h := hd (Fin.castAdd k j)
    simp only [D,Fin.append_left,smul_dotProduct,smul_eq_mul,
      abs_mul,abs_of_pos hc,abs_of_pos (by norm_num : (0:ℝ) < 6)] at h
    apply le_of_mul_le_mul_left _ hc
    linarith only [h]
  · have h := hd (Fin.natAdd k j)
    simp only [D,Fin.append_right,smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos
      (by norm_num : (0:ℝ) < 1/2)] at h
    change _ ≤ 2*c
    linarith only [h]

namespace First
variable (t : First J H v d l₀ δ σ)

theorem early_failure_count {R : Finset (Fin n)} (hL : 1 ≤ L) (hs : 0 < σ) (hδ : 0 < δ) (b : Fin k → ℝ)
    (g : Fin n → ℝ) (e : Fin k → ℝ)
    (he : ∀ j ∈ t.gaussian κ, |e j| ≤ ρ*σ*Real.sqrt (t.m2 j)) (u : Vertex R.card) :
    ((failed H v d R x L b (t.shift κ g) e u).card:ℝ) ≤
      ((missed R L (t.good κ R) v
        (fun j => (∑ i ∈ R, v j i*x i) - b j - v j ⬝ᵥ t.shift κ g - e j) d u).card:ℝ)
      + (t.broad κ ρ (fun j => b j + v j ⬝ᵥ error R x u) g).card + (t.thin κ R).card := by
  let S := missed R L (t.good κ R) v
    (fun j => (∑ i ∈ R, v j i*x i) - b j - v j ⬝ᵥ t.shift κ g - e j) d u
  let B := t.broad κ ρ (fun j => b j + v j ⬝ᵥ error R x u) g
  have hsub : failed H v d R x L b (t.shift κ g) e u ⊆ S ∪ B ∪ t.thin κ R := by
    intro j hj
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    rcases mem_union.mp (t.cover κ R hj) with h|h
    · rcases mem_union.mp h with h|h
      · refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,?_⟩))
        rw [dot_error_eq] at hf
        convert hf using 2
        ring
      · exact mem_union_right _ h
    · exact mem_union_left _ (mem_union_right _
        (t.broad_mem hL hs hδ h (b:=fun j => b j + v j ⬝ᵥ error R x u)
          (g:=g) (he j h) hf))
  exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem early_selection (hL : 2 ≤ L) (hx : ∀ i ∈ J, |x i| ≤ 1/2)
    (hl : 0 < l₀) (hδ : 0 < δ) (hκ : 0 < κ)
    (hs : 0 < σ) (hσ : σ^2 ≤ 1/(16*L)) (hρ : 0 ≤ ρ)
    (hm : 4*((n:ℝ)+k) ≤ Real.exp (2*L))
    (E : Fin k → Fin n → ℝ) (hE : ∀ i ∈ J, (∑ j, (E j i)^2) ≤ cw^2)
    (hU : ∀ j, σ^2*(∑ i ∈ t.J₂ κ, (E j i)^2) ≤ 1/(144*L)) :
    ∃ R : Finset (Fin n), t.R₀ ⊆ R ∧ R ⊆ t.R₀ ∪ t.J₁ κ ∧
      ∀ b : Fin k → ℝ, ∃ g ∈ t.admissible κ E, ∀ e : Fin k → ℝ,
        (∀ j ∈ t.gaussian κ, |e j| ≤ ρ*σ*Real.sqrt (t.m2 j)) →
        ∃ u, ((failed H v d R x 1 b (t.shift κ g) e u).card:ℝ) + (bad R x E u).card ≤
          rate l₀ δ κ ρ L cw*H.card := by
  have hp : 0 < L := by linarith
  have hs' : σ^2 ≤ 1 := hσ.trans ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨R,hR,hR',hcard,hthin⟩ := t.select hκ hδ hs hs'
  have hsub : R ⊆ J := hR'.trans (union_subset t.sub_R₀ (t.sub_J₁ κ))
  have hxr (i) (hi : i ∈ R) := hx i (hsub hi)
  refine ⟨R,hR,hR',fun b => ?_⟩
  let B (u : Vertex R.card) (j : Fin k) := b j + v j ⬝ᵥ error R x u
  obtain ⟨g,hg,hb⟩ := t.gaussian_select κ hρ hs hδ (earlyLaw R x) (earlyLaw_nn hxr)
    (earlyLaw_total _ _) B (t.admissible_mass κ E hp hm hσ hU)
  refine ⟨g,hg,fun e he => ?_⟩
  let b' (j) := (∑ i ∈ R, v j i*x i) - b j - v j ⬝ᵥ t.shift κ g - e j
  have hi := early_missed_mean hxr (le_refl (1:ℝ)) (t.good κ R) v b' d (coeff_nn l₀ δ)
    (fun j hj => t.positive _ (t.sub_good κ R hj)) (fun _ hj => t.mass_good hl hδ hR hj)
  have hu := early_bad_mean hxr E (fun i hi => hE i (hsub hi))
  have htot := add_le_add (add_le_add hi hb) hu
  rw [← sum_add_distrib,← sum_add_distrib] at htot
  simp_rw [← mul_add] at htot
  let F (u) := ((missed R 1 (t.good κ R) v b' d u).card:ℝ) +
    (t.broad κ ρ (B u) g).card + (bad R x E u).card
  let bound := ((t.good κ R).card:ℝ)*(8*coeff l₀ δ) + 8*(2*δ+ρ)*H.card + 4*R.card*cw^2
  obtain ⟨u,_,hfu⟩ := test_outcome (earlyLaw R x) (earlyLaw_nn hxr) (earlyLaw_total _ _)
    (fun _ : Unit => F) (fun _ => bound) (fun _ _ => by unfold F; positivity) (fun _ => htot)
  have hf : F u ≤ bound := by simpa using hfu ()
  refine ⟨u,?_⟩
  have hmiss := t.early_failure_count (x:=x) (le_refl (1:ℝ)) hs hδ b g e he u
  have hcard' : ((t.good κ R).card:ℝ) ≤ H.card := Nat.cast_le.mpr (card_le_card (t.sub_good κ R))
  have h₁ := coeff_nn l₀ δ
  have hlim := mul_le_mul_of_nonneg_right hcard' h₁
  have he' := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ cw^2)
  have hr : 8*coeff l₀ δ ≤ radiusBound L (coeff l₀ δ) := by
    unfold radiusBound
    exact le_trans (le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))
  have hc : 0 ≤ ((l₀:ℝ)+1/κ^2)*H.card*cw^2 := by positivity
  unfold F B b' bound at hf
  unfold rate
  linarith only [hf,hmiss,hthin,hlim,he',hc,mul_le_mul_of_nonneg_right hr
    (Nat.cast_nonneg (α:=ℝ) H.card),mul_nonneg h₁ (Nat.cast_nonneg (α:=ℝ) H.card),
    mul_nonneg (show 0 ≤ 2*δ+ρ by positivity) (Nat.cast_nonneg (α:=ℝ) H.card)]

end First
end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # §9. The simultaneous early choice of signs on the deleted coordinates -/
noncomputable section
namespace Slicing.Paper.Reserved
open Matrix Finset Slicing.Body Slicing.Manuscript
variable {n k l₀ : ℕ} {J : Finset (Fin n)} {H : Finset (Fin k)}
    {v : Fin k → Fin n → ℝ} {d : Fin k → ℝ} {δ σ κ L cw : ℝ} {x : Fin n → ℝ}

def movement (J : Finset (Fin n)) (x ε : Fin n → ℝ) (i : Fin n) :=
  if i ∈ J then ε i - x i else 0

set_option maxHeartbeats 1000000 in
theorem choose_early (g₀ : Fin k → ℝ) (hL : 2 ≤ L) (hx : ∀ i ∈ J, |x i| ≤ 1/2)
    (hl : 0 < l₀) (hδ : 0 < δ) (hκ : 0 < κ)
    (hs : 0 < σ) (hσ : σ^2 ≤ 1/(16*L))
    (hm : 4*((n:ℝ)+k) ≤ Real.exp (2*L))
    (hd : ∀ j ∈ H, 0 < d j)
    (hb : ∀ j ∈ H, Marks.Blocks (v j) J l₀ (δ*σ) (d j))
    (E : Fin k → Fin n → ℝ) (hE : ∀ i ∈ J, (∑ j, (E j i)^2) ≤ cw^2)
    (hU : ∀ j, σ^2*(∑ i ∈ J, (E j i)^2) ≤ 1/(144*L))
    (hcw : 0 ≤ cw) (hcw' : 12*signingConstant*cw ≤ 1) :
    ∃ (ε : Fin n → ℝ) (F : Finset (Fin k)),
      (∀ i, |ε i| = 1) ∧
      (∀ j ∉ F, |E j ⬝ᵥ movement J x ε| ≤ 1) ∧
      (((H.filter fun j => |g₀ j + v j ⬝ᵥ movement J x ε| < d j).card:ℝ) +
        F.card ≤ First.rate l₀ δ κ (2*signingConstant*κ) L cw*H.card) := by
  obtain ⟨t⟩ := first_exists hd hb
  have h₂ : t.J₂ κ ⊆ J := sdiff_subset
  have hU' (j) : σ^2*(∑ i ∈ t.J₂ κ, (E j i)^2) ≤ 1/(144*L) :=
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg h₂
      (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)).trans (hU j)
  have hρ : 0 ≤ 2*signingConstant*κ :=
    mul_nonneg (mul_nonneg (by norm_num) signingConstant_pos.le) hκ.le
  obtain ⟨R,hR,hR',hchoose⟩ := t.early_selection hL hx hl hδ hκ hs hσ hρ hm E hE hU'
  have h₁ : t.J₁ κ \ R ⊆ J := sdiff_subset.trans (t.sub_J₁ _)
  obtain ⟨α,hα,_⟩ := sign_early (S:= t.J₁ κ \ R) x
    (fun i hi => (hx _ (h₁ hi)).trans (by norm_num)) E 0
    (fun i hi => hE _ (h₁ hi)) hcw hcw' (by simp)
  let ξ₁ := displacement (t.J₁ κ \ R) x α
  obtain ⟨g,hg,hu⟩ := hchoose (fun j => g₀ j + v j ⬝ᵥ ξ₁)
  let G := t.shift κ g
  have hz (i) (hi : i ∈ t.J₂ κ) : |(x + G) i| ≤ 1 :=
    (abs_add_le _ _).trans ((add_le_add (hx i (h₂ hi)) (hg.1 i)).trans_eq (by norm_num))
  obtain ⟨β,hβ,hm'⟩ := sign_early _ hz E (t.markTest κ)
    (fun i hi => hE _ (h₂ hi)) hcw hcw' (fun _ hi => t.mark_column hκ hs hi)
  let ξ₂ := displacement (t.J₂ κ) (x + G) β
  obtain ⟨u,hf⟩ := hu (fun j => v j ⬝ᵥ ξ₂) (fun _ hj => t.mark_error hκ hs hm' hj)
  let ζ := error R x u
  let ε (i : Fin n) := if i ∈ R then point (signs R u) i
    else if i ∈ t.J₂ κ then point β i else point α i
  have split : movement J x ε = ξ₁ + ξ₂ + ζ + G := by
    have hr : R ⊆ J := hR'.trans (union_subset t.sub_R₀ (t.sub_J₁ κ))
    funext i
    simp only [movement,ξ₁,ξ₂,G,ζ,ε,displacement_apply,Pi.add_apply,error,First.shift,mem_sdiff]
    by_cases h : i ∈ R
    · have hn : i ∉ t.J₂ κ := fun hi => (mem_sdiff.mp hi).2 (hR' h)
      simp [h,hn,hr h]
    by_cases h₂ : i ∈ t.J₂ κ
    · obtain ⟨hj,hn⟩ := mem_sdiff.mp h₂
      have h₁ : i ∉ t.J₁ κ := fun h => hn (mem_union_right _ h)
      simp [h,h₂,h₁,hj]
      ring
    by_cases hj : i ∈ J
    · have he : i ∈ t.R₀ ∪ t.J₁ κ := of_not_not fun h => h₂ (mem_sdiff.mpr ⟨hj,h⟩)
      have h₁ := (mem_union.mp he).resolve_left (fun h' => h (hR h'))
      simp [h,h₂,hj,h₁]
    · have h₁ : i ∉ t.J₁ κ := fun h => hj (t.sub_J₁ κ h)
      simp [h,h₂,hj,h₁]
  refine ⟨ε,bad R x E u,fun i => ?_,fun j hj => ?_,?_⟩
  · have hv (ε : Vertex n) : |point ε i| = 1 := by unfold point; split <;> norm_num
    unfold ε
    split_ifs <;> exact hv _
  · have hu : |E j ⬝ᵥ ζ| ≤ 1/2 :=
      le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [split,dotProduct_add,dotProduct_add,dotProduct_add]
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (hα j) (hβ j))) hu)) (hg.2 j)).trans (by norm_num))
  · refine le_trans (add_le_add_left (Nat.cast_le.mpr (card_le_card ?_)) _) hf
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj,?_⟩
    rw [split,dotProduct_add,dotProduct_add,dotProduct_add] at hj'
    change |g₀ j + v j ⬝ᵥ ξ₁ + v j ⬝ᵥ ζ + v j ⬝ᵥ G + v j ⬝ᵥ ξ₂| < d j/1^40
    rw [one_pow,div_one]
    convert hj' using 2
    ring

end Slicing.Paper.Reserved
end
end

@[expose] public section

/-! # Section 10, page 25. The full early comparison before (21)

Separate successful falls, ordinary nonfalls using (63), and the rows
of the short lists. Restore all omitted incoming rows. No choice of
functional or list depends on the outgoing test. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame
open Manuscript (massFree)
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (o : OrderData N n k) (Y₀ : Finset (Fin k))
  {d : LogData n k} (t : d.Test) {θ δ δe : ℝ}

def short63 := (u.ordinary \ u.linearRows o Y₀) \ u.passingFalls

theorem short63_subset (hearly : s.late = false) :
    u.short63 o Y₀ ⊆ s.d.E ∪ Y₀ := by
  intro j hj
  obtain ⟨h₁,hf⟩ := mem_sdiff.mp hj
  obtain ⟨ho,hn⟩ := mem_sdiff.mp h₁
  rw [s.hE,Groups.exceptional]
  by_cases hz : j ∈ Y₀
  · exact mem_union_right _ hz
  refine mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,fun hi => ?_⟩)
  have hx := (u.mem_ordinary.mp ho).1
  have hfall : ¬w.fall s.q.ordinary j := fun ha =>
    hf (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,hx⟩,ha⟩,ho⟩)
  rw [u.linearRows_early o Y₀ hearly] at hn
  exact hn (mem_sdiff.mpr ⟨mem_inter.mpr ⟨ho,mem_filter.mpr ⟨hi,hfall⟩⟩,hz⟩)

theorem sum_ordinary63 (f : Fin k → ℝ) :
    (∑ j ∈ u.ordinary, f j) = (∑ j ∈ u.short63 o Y₀, f j) +
      (∑ j ∈ u.passingFalls, f j) + ∑ j ∈ u.linearRows o Y₀, f j := by
  have hl : u.linearRows o Y₀ ⊆ u.ordinary := fun _ hj => (u.mem_linearRows o Y₀ hj).1
  have hf : u.passingFalls ⊆ u.ordinary \ u.linearRows o Y₀ := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
    exact mem_sdiff.mpr ⟨h₂,fun h =>
      (mem_filter.mp (u.mem_linearRows o Y₀ h).2).2 (mem_filter.mp h₁).2⟩
  rw [short63,sum_sdiff hf,sum_sdiff hl]

theorem sum_short63 (hearly : s.late = false)
    (hpos : ∀ j ∈ u.ordinary, 0 < massFree (s.d.v j) u.J)
    (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1) (he : s.d.ε = 1/(N:ℝ)^10)
    (hδe : 0 ≤ δe) (hr : ∀ j ∈ u.short63 o Y₀, |u.delta j/w.g j| ≤ δe)
    (hθ : 0 < θ) :
    (∑ j ∈ u.short63 o Y₀, u.psiOut t j) ≤
      (∑ j ∈ u.short63 o Y₀, u.psiIn t 0 (u.prescribedU t 0 θ) j) +
      ((s.d.E.card:ℝ)+Y₀.card)*(20*(δe+1/(N:ℝ)^14+δe^2/θ)) := by
  have hc : ((u.short63 o Y₀).card:ℝ) ≤ (s.d.E.card:ℝ)+Y₀.card := by
    exact_mod_cast (card_le_card (u.short63_subset o Y₀ hearly)).trans (card_union_le _ _)
  have hs := sum_le_sum (s := u.short63 o Y₀) fun j hj =>
    let ho := (mem_sdiff.mp (mem_sdiff.mp hj).1).1
    u.direct_early t ho (hpos j ho) (hunit j) he (hr j hj) hθ
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity)))

theorem sum_omitted_early (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    (∑ j ∈ u.ordinary, u.psiIn t 0 (u.prescribedU t 0 θ) j) ≤
      (∑ j, u.psiIn t 0 (u.prescribedU t 0 θ) j) + u.eNext*Real.log (100/θ) := by
  have h := sum_le_sum (s := u.exceptions) fun j _ => u.omitted_early t hθ hθ' j
  rw [sum_const_zero,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  rw [ordinary,eNext,← sum_sdiff (subset_univ u.exceptions),add_assoc]
  exact le_add_of_nonneg_right h

def earlyTotal (δ δe θ : ℝ) (size : ℝ) :=
  earlyErr63 N δ θ * (4*((r.C*r.multiplier*s.q.p)*size)) +
    ((s.d.E.card:ℝ)+Y₀.card)*(20*(δe+1/(N:ℝ)^14+δe^2/θ)) +
    u.earlyFallErr δ θ + u.eNext*Real.log (100/θ)

/-- All rows, retaining the separate parameters for the target error
and the wider relative error on the short lists. -/
theorem compare_early (hearly : s.late = false)
    (hf : s.rows.frame (s.q.ordinary \ Y₀) s.rows.ell (r.C*r.multiplier*s.q.p))
    (hpos : ∀ j ∈ u.ordinary, 0 < massFree (s.d.v j) u.J)
    (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1) (he : s.d.ε = 1/(N:ℝ)^10)
    (hδ : 0 ≤ δ) (hδe : 0 ≤ δe)
    (hr : ∀ j ∈ u.linearRows o Y₀, |u.delta j/w.g j| ≤ δ)
    (hs : ∀ j ∈ u.short63 o Y₀, |u.delta j/w.g j| ≤ δe)
    (hp : ∀ j ∈ u.passingFalls, |u.delta j/s.target j| ≤ δ)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hD : ∀ i ∈ u.J, t.D i = 0) :
    (∑ j ∈ u.ordinary, u.psiOut t j) ≤
      (∑ j, u.psiIn t 0 (u.prescribedU t 0 θ) j) +
      (u.linear63 o Y₀ 0 t.D - w.Az t.D) + u.earlyTotal Y₀ δ δe θ t.N := by
  have h₁ := u.sum_short63 o Y₀ t hearly hpos hunit he hδe hs hθ
  have h₂ := u.sum_fall_early t hpos hunit he hδ hp hθ
  have h₃ := u.ordinary_early o Y₀ 0 t hearly hf hpos hunit he hδ hr hθ hθ' hD
  have h₄ := u.sum_omitted_early t hθ hθ'
  rw [u.sum_ordinary63 o Y₀] at h₄ ⊢
  unfold earlyTotal
  linarith only [h₁,h₂,h₃,h₄]

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §10. The early fall contribution

At an early input mStar is polynomial in T. The pointwise steep
mark and the frame (3) suffice for the sum that uses (35) on page 25.
-/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {Y₀ : Finset (Fin k)} {j : Fin k}

theorem early_floor_move (w : Move s.data) (ha : 0 < s.d.a) :
    0 ≤ w.V ∧ s.q.B ≤ w.V ∧ w.E ≤ w.V := by
  have h : s.q.B+w.E ≤ w.V :=
    le_add_of_nonneg_right (div_nonneg w.star_nn ha.le)
  exact ⟨(add_nonneg s.q.bn w.energy_nn).trans h,
    (le_add_of_nonneg_right w.energy_nn).trans h,(le_add_of_nonneg_left s.q.bn).trans h⟩

theorem early_fall_shift (hj : j ∈ u.falls) :
    (1:ℝ)/4 ≤ (∑ i, s.rows.v j i / s.rows.ell j * w.Dstar i)^2 := by
  have hf : |w.g j| < |s.d.ell j|/2 := (mem_filter.mp hj).2.2
  have he : w.g j = s.d.ell j + s.d.v j ⬝ᵥ w.Dstar := w.g_eq j
  have h := abs_add_le (w.g j) (-(s.d.v j ⬝ᵥ w.Dstar))
  rw [he,add_neg_cancel_right,abs_neg,← he] at h
  have hpos : 0 < |s.d.ell j| := by linarith only [hf,abs_nonneg (w.g j)]
  simp only [MaxInput.rows,div_mul_eq_mul_div,← sum_div]
  change (1:ℝ)/4 ≤ ((s.d.v j ⬝ᵥ w.Dstar) / s.d.ell j)^2
  rw [← sq_abs,abs_div]
  refine le_trans (by norm_num : (1:ℝ)/4 ≤ (1/2)^2) (pow_le_pow_left₀ (by norm_num) ?_ 2)
  exact (le_div_iff₀ hpos).mpr (by linarith only [hf,h])

theorem early_fall_count (ha : 0 < s.d.a) (hd : r.multiplier ≤ T N)
    (hC : r.C ≤ T N) (hy : (Y₀.card:ℝ) ≤ r.C*s.q.B)
    (hf : s.rows.frame (s.q.ordinary \ Y₀) s.rows.ell (r.C*r.multiplier*s.q.p)) :
    (u.falls.card:ℝ) ≤ 5*T N^2*w.V := by
  obtain ⟨hv,hb,he⟩ := early_floor_move w ha
  have ht := s.q.tp
  have hsub : u.falls \ Y₀ ⊆ s.q.ordinary \ Y₀ := by
    intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp hj).1).1,hn⟩
  have hsum := (sum_le_sum (s:=u.falls \ Y₀)
    fun _ hj => u.early_fall_shift (mem_sdiff.mp hj).1).trans
    ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans (hf w.Dstar))
  rw [sum_const,nsmul_eq_mul,mul_assoc (r.C*r.multiplier),← s.hp] at hsum
  change _ ≤ r.C*r.multiplier*w.E at hsum
  have h₁ : r.C*r.multiplier ≤ T N^2 := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left hd r.rows.constants.2.le).trans
      (mul_le_mul_of_nonneg_right hC ht.le)
  have h₂ := hsum.trans (mul_le_mul h₁ he w.energy_nn (sq_nonneg _))
  have h₃ := hy.trans (mul_le_mul (hC.trans (le_self_pow₀ s.q.tg (by decide : (2:ℕ) ≠ 0)))
    hb s.q.bn (sq_nonneg _))
  have hc : (u.falls.card:ℝ) ≤ ((u.falls \ Y₀).card:ℝ) + Y₀.card := by
    exact_mod_cast (card_le_card (show u.falls ⊆ (u.falls \ Y₀) ∪ Y₀ by
      intro j hj
      exact mem_union.mpr (or_iff_not_imp_right.mpr fun h => mem_sdiff.mpr ⟨hj,h⟩))).trans
      (card_union_le _ _)
  linarith only [h₂,h₃,hc]

theorem early_fall_sum (hc : (u.falls.card:ℝ) ≤ 5*T N^2*w.V)
    (h₁ : 1/r.c₁ ≤ T N) (hm : s.q.throughPlateau = true)
    (he : s.d.ε = 1/(N:ℝ)^10) (hs : u.steep ⊆ r.X) :
    (∑ j ∈ u.falls, |s.target j/w.g j|) ≤ 20*T N^8*w.V := by
  have ht := s.q.tp
  have hW : s.q.mStar ≤ T N^5 := by
    rw [Groups.mStar,ite_eq_left hm]
    exact (mul_le_mul_of_nonneg_right s.q.hm' (pow_nonneg ht.le 4)).trans_eq (by ring)
  have hB : 4/r.c₁*s.q.mStar ≤ 4*T N^6 := by
    rw [show 4/r.c₁ = 4*(1/r.c₁) by ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hW
      (zero_le_one.trans s.q.star_ge) (by positivity)).trans_eq (by ring)
  have hh := sum_le_sum (s:=u.falls) fun j hj => (u.fall_individual hj he hs).trans hB
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring))

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §10. Numerical bounds for the early logarithmic comparison -/
noncomputable section
namespace Slicing.Paper.EarlyTotals
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {δ δe θ a : ℝ}

theorem large_power (hT : 40000 ≤ T N) (hL : 1 ≤ L N) : T N^54 ≤ L N := by
  have ht : 0 < T N := by linarith
  have hl := zero_lt_one.trans_le hL
  rw [← Real.log_le_log_iff (by positivity) hl,Real.log_pow]
  push_cast
  change 54 * Real.log (T N) ≤ T N
  have h₁ : 200 ≤ Real.sqrt (T N) := Real.le_sqrt_of_sq_le (by linarith)
  have h₂ := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  rw [Real.log_sqrt ht.le] at h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (T N)),
    Real.sq_sqrt ht.le]

theorem small_width (b : RowWidths N) (hT : 40000 ≤ T N) (hL : 1 ≤ L N)
    (he : b.ce ≤ T N) :
    b.δ₁ ≤ 1/T N^24 := by
  have ht : 1 < T N := by linarith
  have ht' := zero_lt_one.trans ht
  have hl := zero_lt_one.trans_le hL
  have hs := slack_gt_one ht b.hd
  have hsq : T N^27 ≤ Real.sqrt (L N) := Real.le_sqrt_of_sq_le
    (by rw [← pow_mul]; exact large_power hT hL)
  have hp : price N b.D ≤ 1/T N^27 := by
    rw [price,H]
    apply one_div_le_one_div_of_le (by positivity)
    exact (hsq.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) ht.le)).trans
      (le_mul_of_one_le_right (by positivity) hs.le)
  have hpow : T N^(3/2:ℝ) ≤ T N^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht.le (by norm_num)
  unfold RowWidths.δ₁
  refine (mul_le_mul (mul_le_mul he hp (price_pos hl ht b.hd).le ht'.le)
    hpow (by positivity) (by positivity)).trans_eq ?_
  field_simp

theorem small_delta (b : RowWidths N) (hT : 40000 ≤ T N) (hL : 1 ≤ L N)
    (he : b.ce ≤ T N) (hδ : δ ≤ T N^8*b.δ₁) (hδe : δe ≤ T N^8*b.δ₁)
    (ha : 0 < a) (ha' : 1/a ≤ T N) :
    δ ≤ 1/T N^14 ∧ δe ≤ 1/T N^14 ∧ 2*δ/a ≤ 1/T N^14 := by
  have ht : 1 ≤ T N := by linarith
  have ht' := zero_lt_one.trans_le ht
  have h₀ : T N^8*b.δ₁ ≤ 1/T N^16 :=
    (mul_le_mul_of_nonneg_left (small_width b hT hL he) (by positivity : 0 ≤ T N^8)).trans_eq
      (by field_simp)
  have h₁ := h₀.trans (one_div_le_one_div_of_le (by positivity : 0 < T N^14)
    (pow_le_pow_right₀ ht (by decide)))
  refine ⟨hδ.trans h₁,hδe.trans h₁,?_⟩
  rw [show 2*δ/a = 2*(1/a)*δ by ring]
  refine (mul_le_mul_of_nonneg_left (hδ.trans h₀) (by positivity : 0 ≤ 2*(1/a))).trans ?_
  refine (mul_le_mul_of_nonneg_right (show 2*(1/a) ≤ T N^2 from
    (mul_le_mul_of_nonneg_left ha' (by norm_num)).trans (by nlinarith only [hT]))
    (by positivity : 0 ≤ 1/T N^16)).trans_eq ?_
  field_simp

theorem theta_bounds (P : Height.Params s.data) (ha : 1/T N ≤ s.d.a)
    (hd : P.drad ≤ T N) (hα : P.α ≤ T N) (hi : 1/P.α ≤ T N) :
    P.θ ≤ 1 ∧ 1/P.θ ≤ T N^6 ∧ Real.log (100/P.θ) ≤ 7*T N := by
  have ht := s.q.tp
  have h₁ := P.hα
  have h₂ := P.drad_pos
  have h₃ : 0 < s.d.a := P.ha
  have hθ : P.θ ≤ 1 := by
    change P.α*s.d.a/(s.d.T*P.drad)^2 ≤ 1
    rw [s.hT,div_le_one (by positivity)]
    have ha' : s.d.a ≤ 1 := P.ha'.trans (by norm_num)
    exact (mul_le_of_le_one_right h₁.le ha').trans (hα.trans
      ((le_mul_of_one_le_right ht.le P.hd).trans
        (le_self_pow₀ (one_le_mul_of_one_le_of_one_le s.q.tg P.hd) (by decide))))
  have hinv : 1/P.θ ≤ T N^6 := by
    have hₐ := one_div_le_one_div_of_le (by positivity : 0 < 1/T N) ha
    rw [one_div_one_div] at hₐ
    change 1/(P.α*s.d.a/(s.d.T*P.drad)^2) ≤ _
    rw [s.hT,show 1/(P.α*s.d.a/(T N*P.drad)^2) =
      (1/P.α)*(1/s.d.a)*(T N*P.drad)^2 by field_simp]
    exact (mul_le_mul (mul_le_mul hi hₐ (by positivity) ht.le)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hd ht.le) 2)
      (by positivity) (by positivity)).trans_eq (by ring)
  refine ⟨hθ,hinv,?_⟩
  have h₄ := P.theta_pos
  have h₅ : 100/P.θ ≤ T N^7 :=
    le_trans (le_of_eq (show 100/P.θ = 100*(1/P.θ) by ring))
      ((mul_le_mul s.q.ht hinv (by positivity) ht.le).trans_eq (by ring))
  refine (Real.log_le_log (by positivity) h₅).trans ?_
  rw [Real.log_pow]
  push_cast
  exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos ht).trans
    (sub_le_self _ zero_le_one)) (by norm_num)

theorem epsilon_le (hT : 100 ≤ T N) (hL : 1 ≤ L N) :
    1/(N:ℝ)^14 ≤ 1/T N^14 := by
  have hn : 0 < (N:ℝ) := by
    by_contra! h
    have hn : (N:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    norm_num [L,hn] at hL
  have ht : 0 < T N := by linarith
  have hh : T N ≤ L N :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hL)).trans (sub_le_self _ zero_le_one)
  have hl : L N ≤ N := (Real.log_le_sub_one_of_pos hn).trans (sub_le_self _ zero_le_one)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ht.le (hh.trans hl) _)

theorem sq_div (hT : 1 ≤ T N) (hθ : 0 < θ) (hi : 1/θ ≤ T N^6)
    (hp : 0 ≤ δ) (hu : δ ≤ 1/T N^14) :
    δ^2/θ ≤ 1/T N^14 := by
  have ht := zero_lt_one.trans_le hT
  have h : δ/θ ≤ 1 := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul hu (hi.trans (pow_le_pow_right₀ hT (by decide : 6 ≤ 14)))
      (by positivity) (by positivity)).trans_eq (by field_simp)
  rw [sq,mul_div_assoc]
  exact (mul_le_of_le_one_right hp h).trans hu

end Slicing.Paper.EarlyTotals
end
end

@[expose] public section

/-! # §10. Summation of the early errors, including the marked and failed rows -/
noncomputable section
namespace Slicing.Paper
namespace EarlyTotals
variable {T a M V E p θ δ δe c x : ℝ}

private theorem absorb (ht : 100 ≤ T) (ha : 1/T ≤ a) :
    12000*(1/T^14)*T^8 ≤ a/T := by
  have hp : 0 < T := by linarith only [ht]
  have h : 12000 ≤ T^4 :=
    (by norm_num : (12000:ℝ) ≤ 100^4).trans (pow_le_pow_left₀ (by norm_num) ht _)
  refine le_trans ?_ (div_le_div_of_nonneg_right ha hp.le)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/T^14))
    (by positivity : 0 ≤ T^8)).trans_eq (by field_simp)

theorem processed (ht : 100 ≤ T) (ha : 1/T ≤ a)
    (hp : 0 ≤ p) (hx : 0 ≤ x) (hM : M ≤ T^2) (hM' : 0 ≤ M)
    (hδ : δ ≤ 1/T^14) (hE : E ≤ 1/T^14) (hs : δ^2/θ ≤ 1/T^14) :
    1000*(δ+E+δ^2/θ)*(4*(M*p*x)) ≤ a/T*(p*x) := by
  have ht' : 1 ≤ T := by linarith only [ht]
  have hT := zero_lt_one.trans_le ht'
  have h₁ := hM.trans (pow_le_pow_right₀ ht' (by decide : 2 ≤ 8))
  have h₂ : 1000*(δ+E+δ^2/θ) ≤ 3000*(1/T^14) := by linarith only [hδ,hE,hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (absorb ht ha) (mul_nonneg hp hx))
  exact (mul_le_mul h₂ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ hp) hx) (by norm_num)) (by positivity)
    (by positivity)).trans_eq (by ring)

theorem exceptions_falls {b f g : ℝ} (ht : 100 ≤ T) (ha : 1/T ≤ a) (hv : 0 ≤ V)
    (hb : 0 ≤ b) (hb' : b ≤ 2*T*V) (hf : 0 ≤ f) (hf' : f ≤ 5*T^2*V)
    (hg : 0 ≤ g) (hg' : g ≤ 20*T^8*V)
    (hδ : δ ≤ 1/T^14) (hδe : δe ≤ 1/T^14) (hE : E ≤ 1/T^14)
    (hs : δe^2/θ ≤ 1/T^14) (hs' : (2*δ/c)^2/θ ≤ 1/T^14) :
    b*(20*(δe+E+δe^2/θ)) + (4*δ*g + f*(4*E+(2*δ/c)^2/θ)) ≤ a/T*V := by
  have ht' : 1 ≤ T := by linarith only [ht]
  have hT := zero_lt_one.trans_le ht'
  have hb₁ : b ≤ 2*T^8*V := hb'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_self_pow₀ ht' (by decide)) (by norm_num)) hv)
  have hf₁ : f ≤ 5*T^8*V := hf'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht' (by decide)) (by norm_num)) hv)
  have h₁ : 20*(δe+E+δe^2/θ) ≤ 60*(1/T^14) := by linarith only [hδe,hE,hs]
  have h₂ : 4*E+(2*δ/c)^2/θ ≤ 5*(1/T^14) := by linarith only [hE,hs']
  have h₃ := (mul_le_mul_of_nonneg_left h₁ hb).trans (mul_le_mul_of_nonneg_right hb₁ (by positivity))
  have h₄ := mul_le_mul (mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 4))
    hg' hg (by positivity)
  have h₅ := (mul_le_mul_of_nonneg_left h₂ hf).trans (mul_le_mul_of_nonneg_right hf₁ (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (absorb ht ha) hv)
  linarith only [h₃,h₄,h₅,show 0 ≤ 1/T^14*T^8*V by positivity]

end EarlyTotals
namespace Signing
open Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  {Y₀ : Finset (Fin k)} {δ δe θ size : ℝ}

set_option maxHeartbeats 1000000 in
theorem early_total_of_moments (ha : 1/T N ≤ s.d.a)
    (hd₀ : 0 ≤ r.multiplier) (hd : r.multiplier ≤ T N) (hC : r.C ≤ T N)
    (hy : (Y₀.card:ℝ) ≤ r.C*s.q.B)
    (hb : (s.d.E.card:ℝ) ≤ s.q.B)
    (hcount : (u.falls.card:ℝ) ≤ 5*T N^2*w.V)
    (h35 : (∑ j ∈ u.falls, |s.target j/w.g j|) ≤ 20*T N^8*w.V)
    (hδ : 0 ≤ δ) (hδe : 0 ≤ δe)
    (h₁ : δ ≤ 1/T N^14) (h₂ : δe ≤ 1/T N^14) (h₃ : 2*δ/r.c₁ ≤ 1/T N^14)
    (hθ : 0 < θ) (hi : 1/θ ≤ T N^6) (hl : Real.log (100/θ) ≤ 7*T N)
    (hs : 0 ≤ size) :
    u.earlyTotal Y₀ δ δe θ size ≤
      s.d.a/T N * (w.V + s.d.p*size) + 7*T N*u.eNext := by
  have ht := s.q.tp
  have ht' := s.q.tg
  obtain ⟨hv,hB,_⟩ := early_floor_move w ((one_div_pos.mpr ht).trans_le ha)
  have he := EarlyTotals.epsilon_le s.q.ht s.q.hl
  have h₄ := EarlyTotals.sq_div ht' hθ hi hδ h₁
  have h₅ := EarlyTotals.sq_div ht' hθ hi hδe h₂
  have hc := r.rows.constants.1
  have h₆ := EarlyTotals.sq_div ht' hθ hi (by positivity) h₃
  have hM : r.C*r.multiplier ≤ T N^2 := by
    rw [sq]
    exact mul_le_mul hC hd hd₀ ht.le
  have h₇ := EarlyTotals.processed s.q.ht ha s.q.pp.le hs hM
    (mul_nonneg r.rows.constants.2.le hd₀) h₁ he h₄
  have hb' : (s.d.E.card:ℝ)+Y₀.card ≤ 2*T N*w.V := by
    have h := hy.trans (mul_le_mul hC hB s.q.bn ht.le)
    linarith only [hb.trans hB,h,le_mul_of_one_le_left hv ht']
  have h₈ := EarlyTotals.exceptions_falls s.q.ht ha hv (by positivity) hb' (by positivity)
    hcount (sum_nonneg fun _ _ => abs_nonneg _) h35 h₁ h₂ he h₅ h₆
  have h₉ := mul_le_mul_of_nonneg_left hl (show 0 ≤ u.eNext from Nat.cast_nonneg _)
  rw [s.hp]
  unfold earlyTotal earlyErr63 earlyFallErr
  linarith only [h₇,h₈,h₉]

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §10. The full early sum in the two early regimes and at initialization -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} {Y₀ : Finset (Fin k)}
  {δ δe size : ℝ}

theorem early_price (P : Height.Params s.data) (r : Proposal s.q s.rows)
    (h : (∃ i, s.d.a = phaseOneA N i ∧ P.drad = phaseOneD N i ∧ r.multiplier = P.drad) ∨
      ∃ i, earlyTwo N i ∧ s.d.a = aTwo N i ∧ P.drad = 1 ∧ r.multiplier = 1) :
    1/T N ≤ s.d.a ∧ P.drad ≤ T N ∧ 0 ≤ r.multiplier ∧ r.multiplier ≤ T N := by
  rcases h with ⟨i,ha,hd,hμ⟩|⟨i,hi,ha,hd,hμ⟩
  · rw [hμ,hd,ha]
    obtain ⟨h₁,h₂⟩ := phaseOneD_bounds s.q.tg i
    exact ⟨le_max_right _ _,h₂,zero_le_one.trans h₁,h₂⟩
  rw [ha,hd,hμ]
  refine ⟨?_,s.q.tg,zero_le_one,s.q.tg⟩
  have he : i ≤ plateauEnd N := by
    have hc : ⌈150*T N⌉₊ ≤ ⌈350*T N⌉₊ := Nat.ceil_mono (by linarith only [s.q.tp])
    exact (Nat.le_of_lt hi).trans (Nat.add_le_add_left hc _)
  have hl := zero_lt_one.trans_le s.q.hl
  rw [← aTwo_plateau hl s.q.ht (plateauStart_le_end N) (le_refl _)]
  exact aTwo_antitone hl s.q.ht he

theorem early_exceptions (hb : s.Initial ∨ s.data.d.betaPlus ≤ s.q.B) :
    (s.d.E.card:ℝ) ≤ s.q.B := by
  rcases hb with h|h
  · have he : (s.d.E.card:ℝ) ≤ k := by exact_mod_cast card_le_univ s.d.E |>.trans (Fintype.card_fin k).le
    linarith only [he,h.large,Nat.cast_nonneg (α:=ℝ) k]
  exact (s.data.d.exception_count h).2

namespace Signing
variable (u : Signing s w r) (P : Height.Params s.data) (b : RowWidths N)

theorem early_total (hT : 40000 ≤ T N)
    (hα : P.α ≤ T N) (hi : 1/P.α ≤ T N) (hce : b.ce ≤ T N)
    (h₁ : 1/r.c₁ ≤ T N) (hC : r.C ≤ T N)
    (ha : 1/T N ≤ s.d.a) (hd : P.drad ≤ T N)
    (hμ : 0 ≤ r.multiplier) (hμ' : r.multiplier ≤ T N)
    (hm : s.q.throughPlateau = true)
    (hB : s.Initial ∨ s.data.d.betaPlus ≤ s.q.B)
    (hy : (Y₀.card:ℝ) ≤ r.C*s.q.B)
    (hf : s.rows.frame (s.q.ordinary \ Y₀) s.rows.ell (r.C*r.multiplier*s.q.p))
    (he : s.d.ε = 1/(N:ℝ)^10) (hsteep : u.steep ⊆ r.X)
    (hδ : 0 ≤ δ) (hδe : 0 ≤ δe)
    (hδ' : δ ≤ T N^8*b.δ₁) (hδe' : δe ≤ T N^8*b.δ₁)
    (hs : 0 ≤ size) :
    u.earlyTotal Y₀ δ δe P.θ size ≤
      s.d.a/T N * (w.V + s.d.p*size) + 7*T N*u.eNext := by
  have hcount := u.early_fall_count P.ha hμ' hC hy hf
  have h35 := u.early_fall_sum hcount h₁ hm he hsteep
  obtain ⟨_,ht,hl⟩ := EarlyTotals.theta_bounds P ha hd hα hi
  obtain ⟨h₄,h₅,h₆⟩ := EarlyTotals.small_delta b hT s.q.hl hce hδ' hδe' r.rows.constants.1 h₁
  exact u.early_total_of_moments ha hμ hμ' hC hy (early_exceptions hB)
    hcount h35 hδ hδe h₄ h₅ h₆ P.theta_pos ht hl hs

theorem compare_early_small (o : OrderData N n k) (Y₀ : Finset (Fin k)) {d : LogData n k} (t : d.Test)
    (hT : 40000 ≤ T N)
    (hα : P.α ≤ T N) (hi : 1/P.α ≤ T N) (hce : b.ce ≤ T N)
    (h₁ : 1/r.c₁ ≤ T N) (hC : r.C ≤ T N)
    (hphase : (∃ i, s.d.a = phaseOneA N i ∧ P.drad = phaseOneD N i ∧ r.multiplier = P.drad) ∨
      ∃ i, earlyTwo N i ∧ s.d.a = aTwo N i ∧ P.drad = 1 ∧ r.multiplier = 1)
    (hm : s.q.throughPlateau = true) (hearly : s.late = false)
    (hB : s.Initial ∨ s.data.d.betaPlus ≤ s.q.B)
    (hy : (Y₀.card:ℝ) ≤ r.C*s.q.B)
    (hf : s.rows.frame (s.q.ordinary \ Y₀) s.rows.ell (r.C*r.multiplier*s.q.p))
    (hpos : ∀ j ∈ u.ordinary, 0 < Manuscript.massFree (s.d.v j) u.J)
    (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hsteep : u.steep ⊆ r.X)
    (hδ : 0 ≤ δ) (hδe : 0 ≤ δe)
    (hδ' : δ ≤ T N^8*b.δ₁) (hδe' : δe ≤ T N^8*b.δ₁)
    (hr : ∀ j ∈ u.linearRows o Y₀, |u.delta j/w.g j| ≤ δ)
    (hs : ∀ j ∈ u.short63 o Y₀, |u.delta j/w.g j| ≤ δe)
    (hp : ∀ j ∈ u.passingFalls, |u.delta j/s.target j| ≤ δ)
    (hD : ∀ i ∈ u.J, t.D i = 0) :
    (∑ j ∈ u.ordinary, u.psiOut t j) ≤
      (∑ j, u.psiIn t 0 (u.prescribedU t 0 P.θ) j) +
      (u.linear63 o Y₀ 0 t.D - w.Az t.D) +
      (s.d.a/T N * (w.V + s.d.p*t.N) + 7*T N*u.eNext) := by
  obtain ⟨ha,hd,hμ,hμ'⟩ := early_price P r hphase
  have hθ := (EarlyTotals.theta_bounds P ha hd hα hi).1
  refine (u.compare_early o Y₀ t hearly hf hpos hunit he hδ hδe hr hs hp
    P.theta_pos hθ hD).trans (add_le_add le_rfl ?_)
  exact u.early_total P b hT hα hi hce h₁ hC ha hd hμ hμ' hm hB hy hf he hsteep
    hδ hδe hδ' hδe' t.nn

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §10. Passing from the three successful signing tolerances to the early relative errors -/
noncomputable section
namespace Slicing.Paper
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} {j : Fin k}

theorem RowWidths.early_widths (b : RowWidths N) (ht : 100 ≤ T N)
    (hl : 1 ≤ L N) (hT : T N^3 ≤ L N) : 0 < b.δ₁ ∧ b.δ₀ ≤ b.δ₁ := by
  have h := zero_lt_one.trans_le hl
  have ht' : 1 < T N := by linarith only [ht]
  have hp := price_pos h ht' b.hd
  have hs := zero_lt_one.trans (slack_gt_one ht' b.hd)
  have h₁ : slack N b.D ≤ Real.sqrt (L N) := by
    refine (min_le_right _ _).trans ?_
    have ha : T N^(1/8:ℝ) ≤ T N :=
      (Real.rpow_le_rpow_of_exponent_le ht'.le (by norm_num : (1:ℝ)/8 ≤ 1)).trans_eq
        (Real.rpow_one _)
    exact ha.trans (Real.le_sqrt_of_sq_le
      ((pow_le_pow_right₀ ht'.le (by decide : 2 ≤ 3)).trans hT))
  have ht₀ := zero_lt_one.trans ht'
  have hc := b.he
  have h₂ : 1/(L N*T N) ≤ price N b.D := by
    rw [price,H]
    apply one_div_le_one_div_of_le (by positivity)
    refine (mul_le_mul_of_nonneg_left h₁
      (by positivity : 0 ≤ Real.sqrt (L N)*T N)).trans_eq ?_
    rw [mul_right_comm,← sq,Real.sq_sqrt h.le]
  rw [δ₁,δ₀]
  refine ⟨by positivity,?_⟩
  rw [show b.ce/(L N*T N) = b.ce*(1/(L N*T N)) by ring]
  exact (mul_le_mul_of_nonneg_left h₂ hc.le).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ht'.le (by norm_num)))

namespace Signing
variable (u : Signing s w r)

theorem early_target_score (hj : j ∈ u.ordinary)
    (htg : j ∈ s.q.ordinary ∪ u.incoming.prot)
    (he : s.d.ε = 1/(N:ℝ)^10) (hs : u.steep ⊆ r.X) :
    |s.d.ell j| ≤ 4*s.q.mStar*|w.g j| := by
  have hx := (u.mem_ordinary.mp hj).1
  by_cases hf : |w.g j| < |s.d.ell j|/2
  · have hz : w.Z j < s.q.mStar :=
      lt_of_not_ge fun h => hx (hs (mem_filter.mpr ⟨htg,⟨htg,hf⟩,h⟩))
    have hscore : w.g j = s.d.ell j + s.d.v j ⬝ᵥ w.Dstar := w.g_eq j
    have hu := abs_add_le (w.g j) (-(s.d.v j ⬝ᵥ w.Dstar))
    rw [hscore,add_neg_cancel_right,abs_neg,← hscore] at hu
    have hN : 1 ≤ (N:ℝ) := by
      have hn : N ≠ 0 := by
        intro e
        have h := s.q.hl
        norm_num [e,L] at h
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hn := zero_lt_one.trans_le hN
    have he' : s.d.ε ≤ |w.g j| := by
      rw [he,← u.score_eq]
      exact (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hN (by decide : 3 ≤ 10))).trans (r.floor j hx)
    have hep := s.d.eps_pos
    have hroot : Real.sqrt ((w.g j)^2+s.d.ε^2) ≤ 2*|w.g j| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,sq_abs]
      have hh' := pow_le_pow_left₀ hep.le he' 2
      rw [sq_abs] at hh'
      linarith only [hh',sq_nonneg (w.g j)]
    change |s.d.v j ⬝ᵥ w.Dstar| / Real.sqrt ((w.g j)^2+s.d.ε^2) < s.q.mStar at hz
    have hZ := ((div_lt_iff₀ (by positivity)).mp hz).le.trans
      (mul_le_mul_of_nonneg_left hroot (zero_le_one.trans s.q.star_ge))
    linarith only [hf,hu,hZ]
  linarith only [not_lt.mp hf,abs_nonneg (w.g j),
    le_mul_of_one_le_left (abs_nonneg (w.g j)) s.q.star_ge]

theorem early_target_ratio (hj : j ∈ u.ordinary)
    (htg : j ∈ s.q.ordinary ∪ u.incoming.prot)
    (he : s.d.ε = 1/(N:ℝ)^10) (hs : u.steep ⊆ r.X)
    (h₁ : 1/r.c₁ ≤ T N) (hm : s.q.throughPlateau = true) :
    s.target j ≤ T N^8*|w.g j| := by
  have ht := s.q.tp
  have ht' := s.q.tg
  have hW : s.q.mStar ≤ T N^5 := by
    rw [Groups.mStar,ite_eq_left hm]
    exact (mul_le_mul_of_nonneg_right s.q.hm' (by positivity : 0 ≤ T N^4)).trans_eq (by ring)
  have hr : s.target j ≤ T N*|s.d.ell j| := by
    rcases mem_union.mp htg with ho|hp
    · have h : r.c₁*s.target j ≤ |s.d.ell j| := (r.rows.ordinary_target ho).2
      have hc := r.rows.constants.1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
      rw [one_div,le_inv_mul_iff₀ hc]
      exact h
    exact ((u.incoming.protect j hp).2).trans (le_mul_of_one_le_left (abs_nonneg _) ht')
  have h₂ := (u.early_target_score hj htg he hs).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num)) (abs_nonneg _))
  refine hr.trans ((mul_le_mul_of_nonneg_left h₂ ht.le).trans ?_)
  have h₃ : 4 ≤ T N^2 := (by linarith only [s.q.ht] : 4 ≤ T N).trans
    (le_self_pow₀ ht' (by decide))
  exact le_trans (le_of_eq (show T N * (4*T N^5*|w.g j|) = 4*(T N^6*|w.g j|) by ring))
    ((mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ T N^6*|w.g j|)).trans_eq (by ring))

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §10. The comparison from the successful signing tolerances of §9 -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (P : Height.Params s.data) (b : RowWidths N)

/-- Only unmarked, successful rows are tested. The score floor in the
last field comes from (33) in phase one and (31) in phase two. -/
structure EarlySuccess : Prop where
  ordinary : ∀ j ∈ u.ordinary, j ∈ s.q.ordinary → |u.delta j| ≤ b.δ₁*s.target j
  prot : ∀ j ∈ u.ordinary, j ∈ u.incoming.prot → |u.delta j| ≤ b.δ₀*s.target j
  free : ∀ j ∈ u.ordinary, j ∈ u.incoming.unprotected →
    Real.sqrt s.d.p * |u.delta j| ≤ b.δ₁
  score : ∀ j ∈ u.ordinary, j ∈ u.incoming.unprotected →
    1 ≤ T N^8 * (Real.sqrt s.d.p * |w.g j|)

theorem early_relative (h : u.EarlySuccess b) (h₁ : 1/r.c₁ ≤ T N)
    (hm : s.q.throughPlateau = true) (he : s.d.ε = 1/(N:ℝ)^10)
    (hs : u.steep ⊆ r.X) (j : Fin k) (hj : j ∈ u.ordinary) :
    |u.delta j/w.g j| ≤ T N^8*b.δ₁ := by
  obtain ⟨hp,hw⟩ := b.early_widths s.q.ht s.q.hl s.q.hcube
  have hx := (u.mem_ordinary.mp hj).1
  rw [abs_div,div_le_iff₀ (u.unmarked_pos hx)]
  by_cases ht : j ∈ s.q.ordinary ∪ u.incoming.prot
  · have hh : |u.delta j| ≤ b.δ₁*s.target j := by
      rcases mem_union.mp ht with ho|ho
      · exact h.ordinary j hj ho
      exact (h.prot j hj ho).trans (mul_le_mul_of_nonneg_right hw
        (u.incoming.prot_pos ho).le)
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (u.early_target_ratio hj ht he hs h₁ hm) hp.le).trans_eq (by ring))
  have hu : j ∈ u.incoming.unprotected := by
    have hall : j ∈ (s.q.ordinary ∪ u.incoming.prot) ∪
        (u.incoming.deferred ∪ u.incoming.unprotected) := by
      rw [union_assoc,u.incoming.partition]
      exact mem_univ _
    exact (mem_union.mp ((mem_union.mp hall).resolve_left ht)).resolve_left
      (fun hd => hx (u.marked hd))
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr s.d.p_pos)
  exact (h.free j hj hu).trans ((le_mul_of_one_le_right hp.le (h.score j hj hu)).trans_eq
    (by ring))

theorem early_target_delta (h : u.EarlySuccess b) (j : Fin k) (hj : j ∈ u.passingFalls) :
    |u.delta j/s.target j| ≤ T N^8*b.δ₁ := by
  obtain ⟨hf,ho⟩ := mem_inter.mp hj
  have ht := u.fall_target hf
  rw [abs_div,abs_of_pos ht]
  have h₁ := h.ordinary j ho (mem_sdiff.mp (mem_filter.mp hf).1).1
  exact ((div_le_iff₀ ht).mpr h₁).trans (le_mul_of_one_le_left
    (b.early_widths s.q.ht s.q.hl s.q.hcube).1.le (one_le_pow₀ s.q.tg))

theorem compare_early_success (o : OrderData N n k)
    (hT : 40000 ≤ T N)
    (hα : P.α ≤ T N) (hi : 1/P.α ≤ T N) (hce : b.ce ≤ T N)
    (h₁ : 1/r.c₁ ≤ T N) (hC : r.C ≤ T N)
    (hphase : (∃ i, s.d.a = phaseOneA N i ∧ P.drad = phaseOneD N i ∧ r.multiplier = P.drad) ∨
      ∃ i, earlyTwo N i ∧ s.d.a = aTwo N i ∧ P.drad = 1 ∧ r.multiplier = 1)
    (hm : s.q.throughPlateau = true) (hearly : s.late = false)
    (hB : s.Initial ∨ s.data.d.betaPlus ≤ s.q.B)
    (hpos : ∀ j ∈ u.ordinary, 0 < Manuscript.massFree (s.d.v j) u.J)
    (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hsteep : u.steep ⊆ r.X)
    (h : u.EarlySuccess b) :
    ∃ Y₀ : Finset (Fin k), (Y₀.card:ℝ) ≤ r.C*s.q.B ∧
      s.rows.frame (s.q.ordinary \ Y₀) s.rows.ell (r.C*r.multiplier*s.q.p) ∧
      ∀ (d : LogData n k) (t : d.Test), (∀ i ∈ u.J, t.D i = 0) →
      (∑ j ∈ u.ordinary, u.psiOut t j) ≤
        (∑ j, u.psiIn t 0 (u.prescribedU t 0 P.θ) j) +
        (u.linear63 o Y₀ 0 t.D - w.Az t.D) +
        (s.d.a/T N * (w.V + s.d.p*t.N) + 7*T N*u.eNext) := by
  obtain ⟨Y₀,hy,hf⟩ := r.rows.eq3
  refine ⟨Y₀,hy,hf,fun d t hD => ?_⟩
  have hp := (b.early_widths s.q.ht s.q.hl s.q.hcube).1
  have hδ := mul_nonneg (pow_nonneg s.q.tp.le 8) hp.le
  have hh := u.early_relative b h h₁ hm he hsteep
  exact u.compare_early_small P b o Y₀ t hT hα hi hce h₁ hC hphase hm hearly hB hy hf
    hpos hunit he hsteep hδ hδ le_rfl le_rfl
    (fun j hj => hh j (u.mem_linearRows o Y₀ hj).1)
    (fun j hj => hh j (mem_sdiff.mp (mem_sdiff.mp hj).1).1)
    (u.early_target_delta b h) hD

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §10. Recovering the early score floor directly from the marks of §6 -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix RealMove
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r) {j : Fin k}

include u in
theorem early_mass (hphase : r.phaseOne = false) (hx : j ∉ r.X) :
    (∑ i ∈ r.F₁, s.d.v j i^2) ≤
      r.C*s.d.p*s.q.mStar*((w.g j)^2+(1/(N:ℝ)^10)^2) := by
  let z := fun i => if i ∈ r.F₁ then s.d.v j i else 0
  let M := ∑ i ∈ r.F₁, s.d.v j i^2
  have hz : (∑ i, z i^2) = M := by
    rw [← sum_subset (subset_univ r.F₁) (fun i _ hi => by simp [z,hi])]
    exact sum_congr rfl fun i hi => by simp [z,hi]
  have hz' : (∑ i, s.rows.v j i*z i) = M := by
    rw [← sum_subset (subset_univ r.F₁) (fun i _ hi => by simp [z,hi])]
    exact sum_congr rfl fun i hi => by simp [z,hi,MaxInput.rows,sq]
  have he := r.eq31 _ (endpoint_mem s.q.mStar) z (fun i hi => by simp [z,hi])
  have hj : j ∈ univ \ r.I s.q.mStar :=
    mem_sdiff.mpr ⟨mem_univ _,fun hj => hx (r.endpoint hj)⟩
  have h := (single_le_sum (s:=univ \ r.I s.q.mStar)
    (f:=fun l => (∑ i, s.rows.v l i*z i)^2 /
      ((s.rows.g r.Dstar l)^2+(1/(N:ℝ)^10)^2))
    (fun _ _ => by positivity) hj).trans he
  rw [hz,hz',← s.hp,show s.rows.g r.Dstar j = w.g j from u.score_eq j,levelFactor,hphase] at h
  simp only [Bool.false_eq_true,ite_false,mul_one] at h
  have hN : 0 < (N:ℝ) := by
    by_contra! hh
    have hn := le_antisymm hh (Nat.cast_nonneg _)
    have hh' := s.q.hl
    norm_num [L,hn] at hh'
  have hC := r.rows.constants.2
  have hp := s.d.p_pos
  have hm := zero_lt_one.trans_le s.q.star_ge
  by_cases hM : 0 < M
  · refine le_of_mul_le_mul_right ?_ hM
    exact (le_of_eq (sq _).symm).trans (((div_le_iff₀ (by positivity)).mp h).trans_eq (by ring))
  exact (not_lt.mp hM).trans (by positivity)

include u in
theorem early_retained_score (hphase : r.phaseOne = false) (hx : j ∉ r.X)
    (hm : s.q.throughPlateau = true) (hC : r.C ≤ T N)
    (hmass : 1/4 ≤ ∑ i ∈ r.F₁, s.d.v j i^2) :
    1 ≤ T N^8 * (Real.sqrt s.d.p * |w.g j|) := by
  have hN : 1 ≤ (N:ℝ) := by
    have hn : N ≠ 0 := by
      intro e
      have hh := s.q.hl
      norm_num [e,L] at hh
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn := zero_lt_one.trans_le hN
  have he : 1/(N:ℝ)^10 ≤ |w.g j| := by
    rw [← u.score_eq]
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hN (by decide : 3 ≤ 10))).trans (r.floor j hx)
  have he₂ : (w.g j)^2+(1/(N:ℝ)^10)^2 ≤ 2*(w.g j)^2 := by
    have hv := pow_le_pow_left₀ (by positivity) he 2
    rw [sq_abs] at hv
    linarith only [hv]
  have ht := s.q.tp
  have hp := s.d.p_pos
  have hW : s.q.mStar ≤ T N^5 := by
    rw [Groups.mStar,ite_eq_left hm]
    exact (mul_le_mul_of_nonneg_right s.q.hm' (by positivity : 0 ≤ T N^4)).trans_eq (by ring)
  have hb := (hmass.trans (u.early_mass hphase hx)).trans
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hC hp.le) hW
      (zero_le_one.trans s.q.star_ge) (by positivity)) he₂ (by positivity) (by positivity))
  have h₈ : 8 ≤ T N^10 := (by linarith only [s.q.ht] : 8 ≤ T N).trans
    (le_self_pow₀ s.q.tg (by decide))
  apply le_of_sq_le_sq _ (by positivity)
  rw [one_pow,mul_pow,mul_pow,Real.sq_sqrt hp.le,sq_abs]
  linarith only [hb,mul_le_mul_of_nonneg_right h₈
    (by positivity : 0 ≤ T N^6*s.d.p*(w.g j)^2)]

theorem early_success_marks (b : RowWidths N)
    (hm : s.q.throughPlateau = true) (hC : r.C ≤ T N)
    (ho : ∀ j ∈ u.ordinary, j ∈ s.q.ordinary → |u.delta j| ≤ b.δ₁*s.target j)
    (hp : ∀ j ∈ u.ordinary, j ∈ u.incoming.prot → |u.delta j| ≤ b.δ₀*s.target j)
    (hu : ∀ j ∈ u.ordinary, j ∈ u.incoming.unprotected →
      Real.sqrt s.d.p * |u.delta j| ≤ b.δ₁)
    (h₁ : r.phaseOne = true → ∀ j ∈ u.incoming.unprotected,
      |w.g j| < 1/(T N^7*Real.sqrt s.d.p) → j ∈ r.X)
    (h₂ : r.phaseOne = false → ∀ j ∈ u.incoming.unprotected,
      (∑ i ∈ r.F₁, s.d.v j i^2) < 1/4 → j ∈ r.X) :
    u.EarlySuccess b := by
  refine ⟨ho,hp,hu,fun j hj hf => ?_⟩
  have hx := (u.mem_ordinary.mp hj).1
  cases hph : r.phaseOne with
  | false =>
    exact u.early_retained_score hph hx hm hC (le_of_not_gt fun hc => hx (h₂ hph j hf hc))
  | true =>
    have ht := s.q.tp
    have hp' := s.d.p_pos
    have h : 1/(T N^7*Real.sqrt s.d.p) ≤ |w.g j| :=
      le_of_not_gt fun hc => hx (h₁ hph j hf hc)
    refine ((div_le_iff₀ (by positivity)).mp h).trans ?_
    rw [mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s.q.tg (by decide)) (by positivity)

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # Sections 10–11. Early row estimate for the retained-test comparison

The list furnished by (3) and the functional fixed by (63) work
simultaneously for every supported outgoing test and its height input. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix Slicing.Frame
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (o : OrderData N n k) (Y₀ : Finset (Fin k))
  {d : LogData n k} (t : d.Test) (x : Height.Input w) {δ δe : ℝ}

theorem early_rowEstimate (hearly : s.late = false)
    (hf : s.rows.frame (s.q.ordinary \ Y₀) s.rows.ell (r.C*r.multiplier*s.q.p))
    (hn : u.Normalized d) (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hδ : 0 ≤ δ) (hδe : 0 ≤ δe)
    (hr : ∀ j ∈ u.linearRows o Y₀, |u.delta j/w.g j| ≤ δ)
    (hs : ∀ j ∈ u.short63 o Y₀, |u.delta j/w.g j| ≤ δe)
    (hp : ∀ j ∈ u.passingFalls, |u.delta j/s.target j| ≤ δ)
    (hθ : 0 < x.θ) (hθ' : x.θ ≤ 1) (ht : t.Free u.J)
    (hD : x.D = t.D) (hS : x.S = t.S) (hY : x.Y = 0) :
    u.RowEstimate o Y₀ 0 t x (u.earlyTotal Y₀ δ δe x.θ t.N) := by
  have h := u.compare_early o Y₀ t hearly hf (fun j _ => hn.pos j) hunit he hδ hδe
    hr hs hp hθ hθ' ht.1
  rw [u.linear63_apply o Y₀ 0 ht.1,add_sub_cancel_left] at h
  rw [RowEstimate,← u.prescribedU_eq t x hD hS,hY,map_zero,add_zero]
  exact h

theorem exists_early_rowEstimate (hearly : s.late = false)
    (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hδ : 0 ≤ δ) (hδe : 0 ≤ δe)
    (hr : ∀ j ∈ u.ordinary ∩ s.nonfalls w, |u.delta j/w.g j| ≤ δ)
    (hs : ∀ j ∈ u.ordinary \ u.passingFalls, |u.delta j/w.g j| ≤ δe)
    (hp : ∀ j ∈ u.passingFalls, |u.delta j/s.target j| ≤ δ) :
    ∃ I : Finset (Fin k), (I.card:ℝ) ≤ r.C*s.q.B ∧
      ∀ (d : LogData n k), u.Normalized d →
        ∀ (t : (u.withLinear63 o I 0 d).Test) (x : Height.Input w),
          0 < x.θ → x.θ ≤ 1 → t.Free u.J → x.D = t.D → x.S = t.S → x.Y = 0 →
          u.RowEstimate o I 0 t x (u.earlyTotal I δ δe x.θ t.N) := by
  obtain ⟨I,hi,hf⟩ := r.rows.eq3
  refine ⟨I,hi,fun d hn t x =>
    u.early_rowEstimate o I t x hearly hf (hn.withLinear o I 0) hunit he hδ hδe
      (fun j hj => hr j (mem_sdiff.mp hj).1) ?_ hp⟩
  intro j hj
  obtain ⟨ho,hnf⟩ := mem_sdiff.mp hj
  exact hs j (mem_sdiff.mpr ⟨(mem_sdiff.mp ho).1,hnf⟩)

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §10. The early row estimate in the units of the comparison in §11 -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
  (P : Height.Params s.data) (b : RowWidths N)

theorem early_row_small (o : OrderData N n k)
    (hT : 40000 ≤ T N)
    (hα : P.α ≤ T N) (hi : 1/P.α ≤ T N) (hce : b.ce ≤ T N)
    (h₁ : 1/r.c₁ ≤ T N) (hC : r.C ≤ T N)
    (hphase : (∃ i, s.d.a = phaseOneA N i ∧ P.drad = phaseOneD N i ∧ r.multiplier = P.drad) ∨
      ∃ i, earlyTwo N i ∧ s.d.a = aTwo N i ∧ P.drad = 1 ∧ r.multiplier = 1)
    (hm : s.q.throughPlateau = true) (hearly : s.late = false)
    (hB : s.Initial ∨ s.data.d.betaPlus ≤ s.q.B)
    (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1)
    (he : s.d.ε = 1/(N:ℝ)^10) (hsteep : u.steep ⊆ r.X)
    (h : u.EarlySuccess b) :
    ∃ I : Finset (Fin k), (I.card:ℝ) ≤ r.C*s.q.B ∧
      ∀ (d : LogData n k), u.Normalized d →
        ∀ (t : (u.withLinear63 o I 0 d).Test) (x : Height.Input w),
          x.θ = P.θ → t.Free u.J → x.D = t.D → x.S = t.S → x.Y = 0 →
          u.RowEstimate o I 0 t x (s.d.a/T N * (w.V + s.d.p*t.N) + 7*T N*u.eNext) := by
  obtain ⟨I,hy,hf⟩ := r.rows.eq3
  refine ⟨I,hy,fun d hn t x hx ht hd hS hY => ?_⟩
  have hp := (b.early_widths s.q.ht s.q.hl s.q.hcube).1
  have hδ := mul_nonneg (pow_nonneg s.q.tp.le 8) hp.le
  have hh := u.early_relative b h h₁ hm he hsteep
  obtain ⟨ha,hdr,hμ,hμ'⟩ := early_price P r hphase
  have hθ := (EarlyTotals.theta_bounds P ha hdr hα hi).1
  have hearly' := u.early_rowEstimate o I t x hearly hf (hn.withLinear o I 0) hunit he
    hδ hδ (fun j hj => hh j (u.mem_linearRows o I hj).1)
    (fun j hj => hh j (mem_sdiff.mp (mem_sdiff.mp hj).1).1)
    (u.early_target_delta b h) (hx.symm ▸ P.theta_pos) (hx.symm ▸ hθ) ht hd hS hY
  have hc := u.early_total P b hT hα hi hce h₁ hC ha hdr hμ hμ' hm hB hy hf he hsteep
    hδ hδ le_rfl le_rfl t.nn
  unfold RowEstimate at hearly' ⊢
  rw [hx] at hearly'
  exact hearly'.trans (add_le_add le_rfl hc)

open Filter Topology in
theorem early_factor_tendsto : Tendsto (fun N => 1/T N) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_T

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §11. Substitution of (34) and (61) at an early step

The fresh part of the mark count is at most 6 G V / T³ in both
early regimes. In the initial comparison there is no incoming
exception charge. The initial deferred list is paid out of B/4. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset

variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} {u : Signing s w r}
    {P : Height.Params s.data} {o : OrderData N n k} {b : RowWidths N}
    {ε G F A K C : ℝ}

private theorem early_width_sq (b : RowWidths N)
    (ht : 100 ≤ T N) (hl : 1 ≤ L N) (hce : b.ce ≤ T N) (hcw : b.cw ≤ T N) :
    (b.Wu .earlyTwo)^2 ≤ T N^8 := by
  have ht' : 1 < T N := by linarith
  have htp := zero_lt_one.trans ht'
  have hp := price_pos (zero_lt_one.trans_le hl) ht' b.hd
  have h₁ := (price_bounds hl ht' b.hd).2
  have h₂ : T N^(3/2:ℝ) ≤ T N^2 :=
    (Real.rpow_le_rpow_of_exponent_le ht'.le (by norm_num : (3:ℝ)/2 ≤ 2)).trans_eq
      (by rw [Real.rpow_two])
  have hw : b.Wu .earlyTwo ≤ T N^4 := by
    rw [RowWidths.Wu,RowWidths.W₁,RowWidths.δ₁]
    have he := b.he
    calc
      _ ≤ T N*(T N*1*T N^2) := by gcongr
      _ = _ := by ring
  have hc := b.hw
  have he := b.he
  exact (pow_le_pow_left₀ (by rw [RowWidths.Wu,RowWidths.W₁,RowWidths.δ₁]; positivity)
    hw 2).trans_eq (by ring)

private theorem early_two_unprotected (b : RowWidths N)
    (ha : 0 < s.d.a) (hce : b.ce ≤ T N) (hcw : b.cw ≤ T N)
    (hΛ : L N^200 ≤ s.d.Λ) :
    (b.Wu .earlyTwo)^2*(w.E+T N^3*s.q.B)/s.d.Λ^2 ≤ w.V/T N^3 := by
  have ht := s.q.tp
  have ht₁ := s.q.tg
  have hw := early_width_sq b s.q.ht s.q.hl hce hcw
  have hl : T N^7 ≤ s.d.Λ :=
    (pow_le_pow_left₀ ht.le
      ((le_self_pow₀ ht₁ (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube) 7).trans
        ((pow_le_pow_right₀ s.q.hl (by decide : 7 ≤ 200)).trans hΛ)
  have hL := pow_le_pow_left₀ (by positivity) hl 2
  have hp := s.q.bn
  have he := w.energy_nn
  have hv := (early_floor_move w ha).1
  have hv' : w.E+T N^3*s.q.B ≤ T N^3*w.V := by
    calc
      _ ≤ T N^3*w.E+T N^3*s.q.B := add_le_add_left
        (le_mul_of_one_le_left he (one_le_pow₀ ht₁)) _
      _ = T N^3*(s.q.B+w.E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (div_nonneg w.star_nn ha.le)) (by positivity)
  exact (div_le_div₀ (by positivity) (mul_le_mul hw hv' (by positivity) (by positivity))
    (by positivity) hL).trans_eq (by field_simp)

/-- In phase one the tail in (32) has V replaced by T V, so the
small extra term in (34) is G T V / mStar. -/
structure EarlyCounts (u : Signing s w r) (o : OrderData N n k) (b : RowWidths N)
    (ε G F : ℝ) : Prop where
  ha : 0 < s.d.a
  bound : r.C ≤ G
  marks : u.X ≤ (s.d.ed:ℝ) + u.markBound o b G F
  first : (u.missed.card:ℝ) + u.earlier.card ≤ ε/2*u.X
  last : u.last = ∅

theorem Estimates.earlyCounts (h : u.Estimates o b ε G F) (hl : s.late = false) :
    u.EarlyCounts o b ε G F :=
  ⟨h.ha,h.bound,u.marks_bound h,h.first,h.lastEarly hl⟩

theorem early_marks (h : u.EarlyCounts o b ε G F) (hl : s.late = false)
    (hm : s.q.throughPlateau = true) (hce : b.ce ≤ T N) (hcw : b.cw ≤ T N)
    (hΛ : r.phaseOne = false → L N^200 ≤ s.d.Λ) :
    u.markBound o b G F ≤ 6*G*w.V/T N^3 := by
  have ht := s.q.tp
  have hg := r.rows.constants.2.trans_le h.bound
  obtain ⟨hv,hb,_⟩ := early_floor_move w h.ha
  have hm' : T N^4 ≤ s.q.mStar := by
    rw [Groups.mStar,ite_eq_left hm]
    exact le_mul_of_one_le_left (by positivity) s.q.hm
  have h₁ : T N*w.V/s.q.mStar ≤ w.V/T N^3 :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hm').trans_eq (by field_simp)
  have h₂ : w.V/s.q.mStar ≤ w.V/T N^3 :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hv s.q.tg)
      (zero_le_one.trans s.q.star_ge)).trans h₁
  have h₃ : s.q.B/T N^4 ≤ w.V/T N^3 :=
    div_le_div₀ hv hb (by positivity) (pow_le_pow_right₀ s.q.tg (by decide))
  rw [markBound,ite_eq_right (by simp [hl])]
  refine le_trans ?_ (show 3*G*(w.V/T N^3+w.V/T N^3) ≤ 6*G*w.V/T N^3 by
    exact le_of_eq (by ring))
  split
  · exact mul_le_mul_of_nonneg_left (add_le_add h₃ h₁) (by positivity)
  next ho =>
    exact mul_le_mul_of_nonneg_left (add_le_add h₂
      (early_two_unprotected b h.ha hce hcw (hΛ (Bool.eq_false_iff.mpr ho)))) (by positivity)

private theorem early_mark_weight {T Ch G V a : ℝ}
    (ht : 0 < T) (hv : 0 ≤ V) (ha : 1/T ≤ a) (hsmall : 3000*Ch*G ≤ T) :
    Ch/4*T*(6*G*V/T^3) ≤ a*V/2000 := by
  calc
    _ ≤ 1/T*V/2000 := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hsmall hv]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha hv) (by norm_num)

private theorem early_initial_weight {T Ch G B k ed : ℝ}
    (ht : 1 ≤ T) (hc : 0 ≤ Ch) (hk : 0 ≤ k) (hb : 170*k ≤ B)
    (hsmall : 3000*Ch*G ≤ T) (he : ed ≤ G*k/T^3) :
    Ch/4*T*ed ≤ B/4 := by
  have ht' := zero_lt_one.trans_le ht
  calc
    _ ≤ Ch/4*T*(G*k/T^3) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ k/4 := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hsmall hk,
        mul_le_mul_of_nonneg_right (le_self_pow₀ ht (by decide : (2:ℕ) ≠ 0)) hk,
        mul_nonneg ht'.le hk]
    _ ≤ _ := by linarith only [hb,hk]

/-- The direct errors on the incoming exceptional rows are absent at initialization. -/
def earlyHeader (u : Signing s w r) (A : ℝ) :=
  if s.q.now = 0 then s.q.B/4 + A*T N*u.X
  else s.gamma/2 + A*T N*(s.d.E.card+u.X)

theorem early_weighted_counts (h : u.EarlyCounts o b ε G F) (hl : s.late = false)
    (hm : s.q.throughPlateau = true) (hce : b.ce ≤ T N) (hcw : b.cw ≤ T N)
    (hΛ : r.phaseOne = false → L N^200 ≤ s.d.Λ)
    (ha : 1/T N ≤ s.d.a)
    (hini : s.q.now = 0 → s.Initial ∧ (s.d.ed:ℝ) ≤ G*k/T N^3)
    (hA : 0 ≤ A) (hk : A+400 ≤ K) (hc : 4*K ≤ s.d.Cf)
    (hh : 8*(K+2*s.d.Cf) ≤ s.d.Ch) (hε : ε ≤ 1/8)
    (hsmall : 3000*s.d.Ch*G ≤ T N) :
    u.earlyHeader A + (22+s.d.Cf)*T N*u.eNext + s.d.Ch*T N*u.edNext ≤
      s.joint/2 + s.d.a*w.V/2000 := by
  have ht := s.q.tp
  have hv := (early_floor_move w h.ha).1
  have hX : 0 ≤ u.X := Nat.cast_nonneg _
  have cf : 0 ≤ s.d.Cf := by linarith only [hA,hk,hc]
  have ch : 0 ≤ s.d.Ch := by linarith only [hA,hk,hc,hh]
  have hx := early_marks h hl hm hce hcw hΛ
  have hx' := h.marks
  obtain ⟨hd,he⟩ := u.eq61 (o:=o) (C:=F) (D:=b.D)
    (hε.trans (by norm_num)) h.first (by
      rw [h.last,card_empty,Nat.cast_zero,(s.failures_early w o b.D F hl).2.2,add_zero]
      exact (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans h.first)
  rw [(s.failures_early w o b.D F hl).2.2,add_zero] at hd he
  have h₁ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (22+s.d.Cf)*T N)
  have h₂ := mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_right hε hX))
    (by positivity : 0 ≤ s.d.Ch*T N)
  have h₃ := mul_le_mul_of_nonneg_left
    (show A+2*(22+s.d.Cf)+s.d.Ch/8 ≤ s.d.Ch/4 by linarith only [hk,hh])
    (mul_nonneg ht.le hX)
  have h₄ := mul_le_mul_of_nonneg_left
    (hx'.trans (add_le_add_right hx _)) (by positivity : 0 ≤ s.d.Ch/4*T N)
  have h₅ := early_mark_weight ht hv ha hsmall
  rw [earlyHeader,MaxInput.joint]
  split
  next h₀ =>
    have h₆ := early_initial_weight s.q.tg ch (Nat.cast_nonneg _) (hini h₀).1.large
      hsmall (hini h₀).2
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆]
  next h₀ =>
    rw [s.betaPlus,s.hT,MaxInput.gamma]
    have h₆ := mul_le_mul_of_nonneg_left (show A+193 ≤ s.d.Cf/2 by linarith only [hA,hk,hc])
      (mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) s.d.E.card))
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,le_mul_of_one_le_left
      (Nat.cast_nonneg (α := ℝ) s.d.E.card) s.q.tg, Nat.cast_nonneg (α := ℝ) s.d.E.card,
      mul_nonneg ch (mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) s.d.ed))]

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §§10–11. Zero lift and the resulting supported comparison

An optimizer is chosen at the actual input constructed from the
outgoing rates. The exit estimate is the only analytic hypothesis
on this optimizer. All signed logarithm terms use the common list I. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset

variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} {u : Signing s w r}
    {P : Height.Params s.data} {o : OrderData N n k} {b : RowWidths N}
    {ε G F A K C : ℝ} {d : LogData n k} {h : u.Scales P d}
    {I : Finset (Fin k)} {t : d.Test} {ht : t.Free u.J}

/-- The two row counts, the phase schedule, and inequalities on fixed constants. -/
structure EarlyConstants (u : Signing s w r) (P : Height.Params s.data)
    (o : OrderData N n k) (b : RowWidths N) (ε G F A K : ℝ) : Prop where
  counts : u.EarlyCounts o b ε G F
  early : s.late = false
  plateau : s.q.throughPlateau = true
  cp : 0 ≤ s.cp
  initial : s.q.now = 0 → s.Initial ∧ (s.d.ed:ℝ) ≤ G*k/T N^3
  budget : s.q.now ≠ 0 → s.data.d.betaPlus ≤ s.q.B
  phase : (∃ i, s.d.a = phaseOneA N i ∧ P.drad = phaseOneD N i ∧ r.multiplier = P.drad) ∨
      ∃ i, earlyTwo N i ∧ s.d.a = aTwo N i ∧ P.drad = 1 ∧ r.multiplier = 1
  lambda : r.phaseOne = false → L N^200 ≤ s.d.Λ
  Ann : 0 ≤ A
  direct : A+400 ≤ K
  cf : 4*K ≤ s.d.Cf
  ch : 8*(K+2*s.d.Cf) ≤ s.d.Ch
  miss : ε ≤ 1/8
  small : 3000*s.d.Ch*G ≤ T N
  large : 40000 ≤ T N
  alpha : 1/P.α ≤ T N
  ce : b.ce ≤ T N
  cw : b.cw ≤ T N
  c₁ : 1/r.c₁ ≤ T N

namespace EarlyConstants
variable (p : u.EarlyConstants P o b ε G F A K)
include p

theorem before : s.q.now < s.q.lateStart :=
  not_le.mp fun he => by simpa [p.early] using (s.late_iff.mpr he)

theorem incoming : s.Initial ∨ s.data.d.betaPlus ≤ s.q.B := by
  by_cases h₀ : s.q.now = 0
  · exact Or.inl (p.initial h₀).1
  exact Or.inr (p.budget h₀)

theorem joint : s.joint ≤ s.q.B := by
  rw [MaxInput.joint]
  split
  · exact le_rfl
  next h₀ => exact p.budget h₀

theorem small_rows : r.C ≤ T N := by
  have hg := r.rows.constants.2.trans_le p.counts.bound
  have ch : 1 ≤ 3000*s.d.Ch := by linarith only [p.Ann,p.direct,p.cf,p.ch]
  exact p.counts.bound.trans ((le_mul_of_one_le_left hg.le ch).trans p.small)

theorem weighted :
    u.earlyHeader A + (22+s.d.Cf)*T N*u.eNext + s.d.Ch*T N*u.edNext ≤
      s.joint/2 + s.d.a*w.V/2000 :=
  early_weighted_counts p.counts p.early p.plateau p.ce p.cw p.lambda
    (early_price P r p.phase).1 p.initial p.Ann p.direct p.cf p.ch p.miss p.small

theorem next_phi (a : NextRates P) : (u.nextData a).Φ = 0 := by
  have hi : s.q.now+1-s.q.lateStart = 0 := Nat.sub_eq_zero_of_le p.before
  have ht : 0 < (u.nextData a).T := s.T_pos
  rw [u.next_phi,hi]
  cases decide (s.q.lateStart ≤ s.q.now+1)
  · exact LogData.phiPenalty_early _ _ _ _
  exact LogData.phiPenalty_wait _ (Nat.ceil_pos.mpr (by positivity)) _ _

end EarlyConstants

theorem Scales.select_early (h : u.Scales P d) :
    ∃ f : Selection h, ∀ t ht, (f t ht).Y = 0 := by
  have hy : ‖(0 : Fin n → ℝ)‖ ≤ s.d.r/s.d.L^10 := by
    rw [norm_zero]
    exact div_nonneg s.d.r_nn (pow_nonneg (zero_le_one.trans s.d.L_ge) _)
  have hx (t : d.Test) (ht : t.Free u.J) :=
    Chosen.exists_of_lift h t ht 0 hy
  exact ⟨fun t ht => Classical.choose (hx t ht),
    fun t ht => Classical.choose_spec (hx t ht)⟩

namespace Chosen
variable (x : Chosen h t ht)

/-- Local estimate from (27), after bounding γ/m and the jump terms.
It contains no outgoing gap, allowance, row sum, or deferred count. -/
def earlyExit (A C : ℝ) : Prop :=
  ∃ Z : ℝ, x.input.ExitEstimate Z ∧ Z ≤
    u.earlyHeader A + (C-1)*s.d.a*s.q.B + w.stepTerms/400 + s.d.a*s.d.p*t.N/25

theorem earlyComparison (p : u.EarlyConstants P o b ε G F A K)
    (hy : x.Y = 0) (hΦ : d.Φ = 0)
    (hz : x.earlyExit A C)
    (hh : u.RowEstimate o I 0 t x.input
      (s.d.a/T N * (w.V + s.d.p*t.N) + 7*T N*u.eNext)) :
    x.Comparison o I 0 b.D C 0 := by
  obtain ⟨Z,hZ,hk⟩ := hz
  refine ⟨Z,_,0,0,by norm_num,by simp [hy],hZ,hh,?_⟩
  have ha : 0 < s.d.a := P.ha
  have hb := mul_nonneg ha.le s.q.bn
  have ht := s.q.tp
  have hn := mul_nonneg (mul_pos ha s.d.p_pos).le t.nn
  have hv := (early_floor_move w ha).1
  have hs : s.d.a*w.V ≤ s.d.a*s.q.B+w.stepTerms := by
    rw [s.aV w ha,Move.stepTerms]
    linarith only [s.Phi_nn w.z,s.Pi_nn ha.le p.cp w.z]
  have hm : s.d.a/T N*(w.V+s.d.p*t.N) ≤ s.d.a*(w.V+s.d.p*t.N)/40000 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left
      (mul_nonneg ha.le (add_nonneg hv (mul_nonneg s.d.p_pos.le t.nn))) (by norm_num) p.large
  have ho : ¬s.active := fun h => (not_le.mpr p.before) h.1
  have he : s.smallRows o = 0 := by
    simp [MaxInput.smallRows,MaxInput.Qs,MaxInput.Hs,p.early]
  rw [losses,room,hΦ,he,activeError,ite_eq_right ho]
  linarith only [p.weighted,hk,hm,hs,hb,hn,w.terms_nn ha.le p.cp,w.star_nn,
    s.Phi_nn w.z,s.Pi_nn ha.le p.cp w.z,mul_nonneg s.iota_nonneg s.q.bn]

end Chosen
end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §§10–11. Early steps of (16), including the initial restriction

The list defining (63) is fixed before the outgoing test. The lift
on every free test is zero and the covariance optimizer is attained.
Equation (27) is required only at the chosen optimizers of supported
zero-gap tests. The mark and failure estimates enter separately. -/
noncomputable section
namespace Slicing.Paper.Signing
open Finset

variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} (u : Signing s w r)
    {P : Height.Params s.data} {o : OrderData N n k} {b : RowWidths N}
    {ε G F A K C : ℝ} {d : LogData n k}

set_option maxHeartbeats 800000 in
theorem early_select (p : u.EarlyConstants P o b ε G F A K)
    (hα : P.α ≤ 1) (he : s.d.ε = 1/(N:ℝ)^10)
    (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1)
    (hsteep : u.steep ⊆ r.X) (hs : u.EarlySuccess b) :
    ∃ I : Finset (Fin k), (I.card:ℝ) ≤ r.C*s.q.B ∧
      ∀ (d : LogData n k) (h : u.Scales P d), d.Φ = 0 →
        ∃ f : Selection (h.withLinear o I 0),
          (∀ t ht, (f t ht).Y = 0) ∧
          ∀ C : ℝ, (∀ t ht, t.gap = 0 → (f t ht).earlyExit A C) →
            (Selection.corrections f).Eq16 o b.D C (1/200) := by
  obtain ⟨I,hi,hr⟩ := u.early_row_small P b o p.large (hα.trans s.q.tg)
    p.alpha p.ce p.c₁ p.small_rows p.phase p.plateau p.early p.incoming hunit he hsteep hs
  refine ⟨I,hi,fun d h hΦ => ?_⟩
  obtain ⟨f,hf⟩ := (h.withLinear o I 0).select_early
  refine ⟨f,hf,fun C hexit => Selection.eq16 f (I := I) (Yb := 0) rfl p.cp ?_⟩
  intro t ht hg
  have hrow := hr d h.toNormalized t (f t ht).input rfl ht rfl rfl (hf t ht)
  exact ⟨0,le_rfl,(f t ht).earlyComparison p (hf t ht) hΦ (hexit t ht hg) hrow⟩

/-- A local bound on (27) for every possible small frame deletion list. -/
def EarlyExits (h : u.Scales P d) (o : OrderData N n k) (A C : ℝ) : Prop :=
  ∀ I : Finset (Fin k), (I.card:ℝ) ≤ r.C*s.q.B →
    ∀ (t : (u.withLinear63 o I 0 d).Test) (ht : t.Free u.J),
      t.gap = 0 → ∀ x : Chosen (h.withLinear o I 0) t ht, x.Y = 0 → x.earlyExit A C

theorem early_eq16 (p : u.EarlyConstants P o b ε G F A K)
    (h : u.Scales P d) (hΦ : d.Φ = 0)
    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1)
    (hsteep : u.steep ⊆ r.X) (hs : u.EarlySuccess b)
    (hexit : u.EarlyExits h o A C) :
    ∃ I : Finset (Fin k), (I.card:ℝ) ≤ r.C*s.q.B ∧
      ∃ f : Selection (h.withLinear o I 0),
        (∀ t ht, (f t ht).Y = 0) ∧
        (Selection.corrections f).Eq16 o b.D C (1/200) := by
  obtain ⟨I,hi,hf⟩ := u.early_select p h.alpha he hunit hsteep hs
  obtain ⟨f,hy,h16⟩ := hf d h hΦ
  exact ⟨I,hi,f,hy,h16 C (fun t ht hg => hexit I hi t ht hg (f t ht) (hy t ht))⟩

def earlyOutgoing (a : NextRates P) (o : OrderData N n k) (I : Finset (Fin k)) :=
  u.withLinear63 o I 0 (u.nextData a)

set_option maxHeartbeats 800000 in
theorem early_advance (p : u.EarlyConstants P o b ε G F A K)
    (a : NextRates P) (hfix : w.J₀ ⊆ u.J)
    (i : Fin n) (hi : i ∉ u.J) (hv : ∀ j, s.d.v j i ≠ 0)
    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1)
    (hsteep : u.steep ⊆ r.X) (hs : u.EarlySuccess b) (hC : 0 ≤ C)
    (hexit : u.EarlyExits (u.next_scales a hfix (u.survivor i hi hv)) o A C) :
    ∃ I : Finset (Fin k), (I.card:ℝ) ≤ r.C*s.q.B ∧
      ∃ R : Corrections s w (u.earlyOutgoing a o I),
        (∀ t : (u.earlyOutgoing a o I).Test, t.Free u.J → R.Y t = 0) ∧
        R.Eq16 o b.D C (1/200) ∧
        (u.earlyOutgoing a o I).betaPlus ≤ R.nextB o b.D C ∧
        (u.earlyOutgoing a o I).E.card ≤ R.nextB o b.D C ∧
        s.d.p*s.q.B ≤ (u.earlyOutgoing a o I).p*R.nextB o b.D C := by
  have h := u.next_scales a hfix (u.survivor i hi hv)
  obtain ⟨I,hI,f,hy,h16⟩ := u.early_eq16 p h (p.next_phi a) he hunit hsteep hs hexit
  have ha : 0 ≤ s.d.a := P.ha.le
  have hn := (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/200)
    (w.terms_nn ha p.cp)).trans (h16.terms (by norm_num) ha)
  have hbudget : (u.earlyOutgoing a o I).betaPlus ≤ f.corrections.nextB o b.D C := by
    rw [Corrections.Cs] at hn
    rw [Corrections.nextB]
    unfold earlyOutgoing
    linarith only [hn,p.joint]
  refine ⟨I,hI,f.corrections,?_,h16,hbudget,
    ((u.earlyOutgoing a o I).exception_count hbudget).2,?_⟩
  · unfold earlyOutgoing
    intro t ht
    change (t.projectTo u.J).D + (f _ (t.projected_free u.J)).Y - t.D = 0
    rw [hy,ht.project,add_zero,sub_self]
  change s.d.p*s.q.B ≤ 2*s.d.p*f.corrections.nextB o b.D C
  rw [s.hp]
  exact f.corrections.product o b.D C hC ha

end Slicing.Paper.Signing
end
end

@[expose] public section

/-! # §11. Using the early γ/m term of (27)

This form requires no terms involving the incoming or outgoing rows
on the right of the exit inequality. All three allowed remainders
are absorbed by 3 R a B. -/
noncomputable section
namespace Slicing.Paper
open Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
    {w : Move s.data} {r : Proposal s.q s.rows} {u : Signing s w r}
    {P : Height.Params s.data} {o : OrderData N n k} {b : RowWidths N}
    {ε G F A K C R Z : ℝ} {d : LogData n k} {h : u.Scales P d}
    {t : d.Test} {ht : t.Free u.J}

def MaxInput.earlyGamma (s : MaxInput N n k ι) :=
  if s.q.now = 0 then s.q.B/2 else s.gamma

namespace Signing
namespace EarlyConstants
variable (p : u.EarlyConstants P o b ε G F A K)
include p

theorem gamma_le : s.earlyGamma ≤ s.q.B := by
  rw [MaxInput.earlyGamma]
  split
  · exact half_le_self s.q.bn
  next hn =>
    have hc : 385 ≤ s.d.Cf := by linarith only [p.Ann,p.direct,p.cf]
    have ht : 1 ≤ s.d.T := by rw [s.hT]; exact s.q.tg
    exact s.gamma_le (p.budget hn)
      (hc.trans (le_mul_of_one_le_right (by linarith only [hc]) ht))

theorem header : s.earlyGamma/2 ≤ u.earlyHeader A := by
  have ht := s.q.tp
  have ha := p.Ann
  have hx : 0 ≤ u.X := Nat.cast_nonneg _
  rw [MaxInput.earlyGamma,earlyHeader]
  split
  · linarith only [mul_nonneg (mul_nonneg ha ht.le) hx]
  exact le_add_of_nonneg_right (by positivity)

theorem height (x : Height.Input w) :
    s.earlyGamma/x.height ≤ u.earlyHeader A + 3*s.d.a*s.q.B := by
  have hh := x.height_bounds.1
  have hp : 0 < x.height := lt_of_lt_of_le (by norm_num) hh
  have hb := mul_nonneg p.counts.ha.le s.q.bn
  have hg := mul_le_mul_of_nonneg_left p.gamma_le p.counts.ha.le
  calc
    _ ≤ s.earlyGamma/2 + 3*s.d.a*s.q.B := by
      apply (div_le_iff₀ hp).mpr
      have hd : x.height = 2*(1-5*s.d.a) := rfl
      have h₁ := mul_le_mul_of_nonneg_left hh hb
      rw [hd] at h₁ ⊢
      linarith only [h₁,hg,hb]
    _ ≤ _ := add_le_add_left p.header _
end EarlyConstants

theorem Scales.early_remainder (h : u.Scales P d)
    (x : Height.Input w) (hθ : x.θ = P.θ) :
    s.q.B/s.d.L^6 + x.θ*s.q.B + s.d.a*s.q.B ≤ 3*s.d.a*s.q.B := by
  have hl := zero_lt_one.trans_le s.d.L_ge
  have hx : 1/s.d.L^6 ≤ s.d.a :=
    (one_div_le_one_div_of_le hl (le_self_pow₀ s.d.L_ge (by decide))).trans h.lower
  have hb := mul_nonneg (show 0 ≤ s.d.a from P.ha.le) s.q.bn
  have h₁ := mul_le_mul_of_nonneg_right hx s.q.bn
  have h₂ := mul_le_mul_of_nonneg_right h.theta s.q.bn
  rw [div_mul_eq_mul_div,one_mul] at h₁
  rw [hθ]
  linarith only [h₁,h₂,hb]

theorem Chosen.earlyExit_of_height (x : Chosen h t ht)
    (p : u.EarlyConstants P o b ε G F A K) (hR : 0 ≤ R) (hC : 3*R+4 ≤ C)
    (hz : x.input.ExitEstimate Z)
    (hZ : Z ≤ s.earlyGamma/x.input.height +
      R*(s.q.B/s.d.L^6 + x.input.θ*s.q.B + s.d.a*s.q.B)) :
    x.earlyExit A C := by
  have he := mul_le_mul_of_nonneg_left (h.early_remainder x.input rfl) hR
  have hc := mul_le_mul_of_nonneg_right hC (mul_nonneg p.counts.ha.le s.q.bn)
  have hn := mul_nonneg (mul_pos p.counts.ha s.d.p_pos).le t.nn
  exact ⟨Z,hz,by linarith only [hZ,p.height x.input,he,hc,hn,w.terms_nn p.counts.ha.le p.cp]⟩

/-- The optimizer enters only via the exit estimate. The bound is for
the height input itself, without mentioning the optimizing covariance. -/
theorem EarlyExits.of_height (p : u.EarlyConstants P o b ε G F A K)
    (h : u.Scales P d) (hR : 0 ≤ R) (hC : 3*R+4 ≤ C)
    (hexit : ∀ x : Height.Input w, x.Y = 0 → x.θ = P.θ →
      ∃ Z, x.ExitEstimate Z ∧
        Z ≤ s.earlyGamma/x.height + R*(s.q.B/s.d.L^6 + x.θ*s.q.B + s.d.a*s.q.B)) :
    u.EarlyExits h o A C := by
  intro I hi t ht hg x hy
  obtain ⟨Z,hz,hZ⟩ := hexit x.input hy rfl
  exact x.earlyExit_of_height p hR hC hz hZ

set_option maxHeartbeats 800000 in
theorem early_budget (u : Signing s w r) (p : u.EarlyConstants P o b ε G F A K)
    (a : NextRates P) (hfix : w.J₀ ⊆ u.J)
    (i : Fin n) (hi : i ∉ u.J) (hv : ∀ j, s.d.v j i ≠ 0)
    (he : s.d.ε = 1/(N:ℝ)^10) (hunit : ∀ j, (∑ i, s.d.v j i ^ 2) ≤ 1)
    (hsteep : u.steep ⊆ r.X)
    (ho : ∀ j ∈ u.ordinary, j ∈ s.q.ordinary → |u.delta j| ≤ b.δ₁*s.target j)
    (hp : ∀ j ∈ u.ordinary, j ∈ u.incoming.prot → |u.delta j| ≤ b.δ₀*s.target j)
    (hu : ∀ j ∈ u.ordinary, j ∈ u.incoming.unprotected →
      Real.sqrt s.d.p * |u.delta j| ≤ b.δ₁)
    (h₁ : r.phaseOne = true → ∀ j ∈ u.incoming.unprotected,
      |w.g j| < 1/(T N^7*Real.sqrt s.d.p) → j ∈ r.X)
    (h₂ : r.phaseOne = false → ∀ j ∈ u.incoming.unprotected,
      (∑ i ∈ r.F₁, s.d.v j i^2) < 1/4 → j ∈ r.X)
    (hR : 0 ≤ R) (hC : 3*R+4 ≤ C)
    (hexit : ∀ x : Height.Input w, x.Y = 0 → x.θ = P.θ →
      ∃ Z, x.ExitEstimate Z ∧
        Z ≤ s.earlyGamma/x.height + R*(s.q.B/s.d.L^6 + x.θ*s.q.B + s.d.a*s.q.B)) :
    ∃ I : Finset (Fin k), (I.card:ℝ) ≤ r.C*s.q.B ∧
      ∃ f : Corrections s w (u.earlyOutgoing a o I),
        (∀ t : (u.earlyOutgoing a o I).Test, t.Free u.J → f.Y t = 0) ∧
        f.Eq16 o b.D C (1/200) ∧
        (u.earlyOutgoing a o I).betaPlus ≤ f.nextB o b.D C ∧
        (u.earlyOutgoing a o I).E.card ≤ f.nextB o b.D C ∧
        s.d.p*s.q.B ≤ (u.earlyOutgoing a o I).p*f.nextB o b.D C :=
  u.early_advance p a hfix i hi hv he hunit hsteep
    (u.early_success_marks b p.plateau p.small_rows ho hp hu h₁ h₂)
    (by linarith only [hR,hC]) (EarlyExits.of_height p _ hR hC hexit)

end Signing
end Slicing.Paper
end
end

@[expose] public section

/-! # §9. The three early lists in the input units

Every row has exactly one normalization. Protected and ordinary rows
use the target matrix. Unprotected rows use the raw matrix in units √p,
independently of their (zero) target. -/
noncomputable section
namespace Slicing.Paper.Early
open Matrix Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  (b : RowWidths N) (e : s.q.Exceptions s.rows) {j : Fin k} {stage : RowStage} {C : ℝ}

def test (j : Fin k) :=
  if j ∈ s.q.ordinary then b.δ₁⁻¹ • s.rows.c j
  else if j ∈ e.prot then b.δ₀⁻¹ • s.rows.c j
  else if j ∈ e.unprotected then b.δ₁⁻¹ • (Real.sqrt s.q.p • s.d.v j)
  else 0

theorem ordinary (hj : j ∈ s.q.ordinary) : test b e j = b.δ₁⁻¹ • s.rows.c j :=
  ite_eq_left hj

theorem protected_row (hj : j ∈ e.prot) : test b e j = b.δ₀⁻¹ • s.rows.c j := by
  have hn : j ∉ s.q.ordinary := fun h => disjoint_left.mp e.ordinary_prot h hj
  rw [test,ite_eq_right hn,ite_eq_left hj]

theorem unprotected (hj : j ∈ e.unprotected) :
    test b e j = b.δ₁⁻¹ • (Real.sqrt s.q.p • s.d.v j) := by
  have hn : j ∈ s.q.ordinary ∪ e.prot → j ∉ e.deferred ∪ e.unprotected :=
    fun h => disjoint_left.mp e.assigned_disjoint h
  have ho : j ∉ s.q.ordinary := fun h => hn (mem_union_left _ h) (mem_union_right _ hj)
  have hp : j ∉ e.prot := fun h => hn (mem_union_right _ h) (mem_union_right _ hj)
  rw [test,ite_eq_right ho,ite_eq_right hp,ite_eq_left hj]

theorem deferred (hj : j ∈ e.deferred) : test b e j = 0 := by
  have hn : j ∈ s.q.ordinary ∪ e.prot → j ∉ e.deferred ∪ e.unprotected :=
    fun h => disjoint_left.mp e.assigned_disjoint h
  have ho : j ∉ s.q.ordinary := fun h => hn (mem_union_left _ h) (mem_union_left _ hj)
  have hp : j ∉ e.prot := fun h => hn (mem_union_right _ h) (mem_union_left _ hj)
  have hu : j ∉ e.unprotected := disjoint_left.mp e.disjoint_du hj
  rw [test,ite_eq_right ho,ite_eq_right hp,ite_eq_right hu]

theorem width (h : stage.early) (hu : b.cu ≤ b.cw*b.ce*T N)
    (ht : 100 ≤ T N) (hl : 1 ≤ L N) : b.Wu stage ≤ b.W₁ := by
  have ht' : 1 < T N := by linarith
  have hp := price_pos (zero_lt_one.trans_le hl) ht' b.hd
  have hn := b.hu
  have hb : b.Wu .second ≤ b.W₁ := by
    rw [RowWidths.Wu,RowWidths.W₁,b.δ₁_eq (zero_lt_one.trans ht'),RowWidths.δu]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hp.le)
      (Real.sqrt_nonneg _)).trans_eq (by ring)
  cases stage with
  | first =>
    rw [RowWidths.Wu]
    exact (div_le_self (by positivity)
      (show 1 ≤ Real.sqrt b.J by simpa using Real.sqrt_le_sqrt b.hj)).trans hb
  | second => exact hb
  | earlyTwo => exact le_rfl
  | lateTwo => exact (h rfl).elim

theorem column (hc : e.Caps b stage C) (h : stage.early) (hu : b.cu ≤ b.cw*b.ce*T N)
    (i : Fin n) : (∑ j, (test b e j i)^2) ≤ (2*b.cw)^2 := by
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have hce := b.he
  have hw := b.hw
  have h₁ := (b.early_widths s.q.ht s.q.hl s.q.hcube).1
  have h₀ : 0 < b.δ₀ := by unfold RowWidths.δ₀; positivity
  have ho : (∑ j ∈ s.q.ordinary, (test b e j i)^2) ≤ b.cw^2 := by
    have hco := hc.ordinary_cap i
    rw [b.ordinaryWidth_early h,RowWidths.W₁] at hco
    calc
      _ = (b.δ₁⁻¹)^2 * ∑ j ∈ s.q.ordinary, (s.rows.c j i)^2 := by
        rw [mul_sum]
        exact sum_congr rfl fun j hj => by rw [ordinary b e hj,Pi.smul_apply,smul_eq_mul,mul_pow]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hco (sq_nonneg _)).trans_eq (by field_simp)
  have hp : (∑ j ∈ e.prot, (test b e j i)^2) ≤ b.cw^2 := by
    have hcp := hc.protected_cap i
    rw [RowWidths.W₀] at hcp
    calc
      _ = (b.δ₀⁻¹)^2 * ∑ j ∈ e.prot, (s.rows.c j i)^2 := by
        rw [mul_sum]
        exact sum_congr rfl fun j hj => by rw [protected_row b e hj,Pi.smul_apply,smul_eq_mul,mul_pow]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hcp (sq_nonneg _)).trans_eq (by field_simp)
  have hraw : (∑ j ∈ e.unprotected, (test b e j i)^2) ≤ b.cw^2 := by
    have hpos := price_pos hl (lt_of_lt_of_le (by norm_num) s.q.ht) b.hd
    have hh : 0 ≤ b.Wu stage := by
      have := b.hu
      cases stage <;> rw [RowWidths.Wu] <;> first | positivity | rw [RowWidths.W₁]; positivity
    have hcu := (hc.unprotected_cap i).trans
      (pow_le_pow_left₀ hh (width b h hu s.q.ht s.q.hl) 2)
    rw [RowWidths.W₁] at hcu
    calc
      _ = (b.δ₁⁻¹)^2 * ∑ j ∈ e.unprotected, (Real.sqrt s.q.p*s.rows.v j i)^2 := by
        rw [mul_sum]
        exact sum_congr rfl fun j hj => by
          rw [unprotected b e hj,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_pow]
          rfl
      _ ≤ _ := (mul_le_mul_of_nonneg_left hcu (sq_nonneg _)).trans_eq (by field_simp)
  have hz : (∑ j ∈ e.deferred, (test b e j i)^2) = 0 :=
    sum_eq_zero fun j hj => by simp [deferred b e hj]
  rw [← e.partition,sum_union e.ordinary_disjoint,sum_union e.disjoint,sum_union e.disjoint_du]
  linarith only [ho,hp,hraw,hz,sq_nonneg b.cw]

theorem dot_target {D : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (ht : 0 < s.target j)
    (hd : |(δ⁻¹ • s.rows.c j) ⬝ᵥ D| ≤ 1) :
    |s.d.v j ⬝ᵥ D| ≤ δ*s.target j := by
  have hh : s.rows.c j ⬝ᵥ D = (s.d.v j ⬝ᵥ D)/s.target j := by
    simp only [RowData.c,MaxInput.rows,dotProduct,sum_div,div_mul_eq_mul_div]
  rw [smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hδ),
    inv_mul_le_iff₀ hδ,mul_one,hh,abs_div,abs_of_pos ht] at hd
  exact (div_le_iff₀ ht).mp hd

theorem dot_raw {D : Fin n → ℝ} (hj : j ∈ e.unprotected) (hd : |test b e j ⬝ᵥ D| ≤ 1) :
    Real.sqrt s.d.p * |s.d.v j ⬝ᵥ D| ≤ b.δ₁ := by
  have hδ := (b.early_widths s.q.ht s.q.hl s.q.hcube).1
  rw [unprotected b e hj,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,abs_mul,
    abs_of_pos (inv_pos.mpr hδ),inv_mul_le_iff₀ hδ,mul_one,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hd
  rw [s.hp]
  exact hd

end Slicing.Paper.Early
end
end

@[expose] public section

/-! # §9. Gaussian tolerances from the current groups and width parameters -/
noncomputable section
namespace Slicing.Paper.Early
open Matrix Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {r : Proposal s.q s.rows} (b : RowWidths N) (e : s.q.Exceptions s.rows)
  {j : Fin k} {stage : RowStage} {C : ℝ}

theorem large_L (s : MaxInput N n k ι) : 100 ≤ L N :=
  s.q.ht.trans ((le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube)

theorem sigma (hp : 1/L N^3 ≤ s.d.p) : (RowWidths.σ N s.d.p)^2 ≤ 1/(16*L N) := by
  have hL := zero_lt_one.trans_le s.q.hl
  rw [RowWidths.σ,div_pow,Real.sq_sqrt s.d.p_pos.le]
  refine le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hp) ?_
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num) (large_L s) 2]

private theorem group_weight (h : s.q.now < s.q.lateStart)
    (hm : s.q.throughPlateau = true) (i : ι) (hi : i ∈ s.q.I) :
    s.q.w i ≤ T N^9*s.q.p := by
  have ht := s.q.tp
  have hm₀ := zero_lt_one.trans_le s.q.hm
  have hp := s.q.pp
  have hl := s.q.tg
  cases h₁ : s.q.phaseOne i with
  | true =>
    refine (single_le_sum (f:=s.q.w) (fun i hi =>
      (s.q.weight_pos _ (mem_filter.mp hi).1).le)
      (mem_filter.mpr ⟨hi,h₁⟩)).trans ((s.q.one_early h.le).trans ?_)
    have he : T N^(11/2:ℝ) ≤ T N^6 := by
      rw [← Real.rpow_natCast (T N) 6]
      exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    have h₉ : 9 ≤ T N := by linarith only [s.q.ht]
    rw [Groups.earlyBound]
    calc
      _ ≤ T N*(T N)^2*s.q.p*T N^6 := by
        have := s.q.hm'
        gcongr
      _ = _ := by ring
  | false =>
    have hi' : i ∈ s.q.eligible := mem_filter.mpr ⟨hi,Or.inl h₁⟩
    refine (single_le_sum (f:=s.q.w) (s:=s.q.eligible) (fun i hi =>
      (s.q.weight_pos _ (mem_filter.mp hi).1).le) hi').trans
      ((s.q.total_weights (Subset.refl _)).trans ?_)
    rw [Groups.mStar,ite_eq_left hm]
    have h₁₅ : 15 ≤ T N^4 := (by linarith only [s.q.ht] : 15 ≤ T N).trans
      (le_self_pow₀ hl (by decide))
    calc
      _ ≤ T N^4*s.q.p*(T N*T N^4) := by
        have := s.q.hm'
        gcongr
      _ = _ := by ring

private theorem ordinary_length (h : s.q.now < s.q.lateStart)
    (hm : s.q.throughPlateau = true) (hC : r.C ≤ T N) (hj : j ∈ s.q.ordinary) :
    (∑ i, (s.rows.c j i)^2) ≤ T N^10*s.q.p := by
  obtain ⟨a,ha,hj⟩ := mem_biUnion.mp hj
  have hw := s.q.weight_pos _ ha
  have hc := r.rows.constants.2
  have hb := group_weight h hm a ha
  have ht := s.q.tp
  refine le_trans ?_ ((mul_le_mul hC hb hw.le ht.le).trans_eq (by ring))
  have hu := (single_le_sum (f := fun a => (∑ i, s.rows.c a i*s.rows.c j i)^2)
    (fun _ _ => sq_nonneg _) hj).trans ((r.rows.eq1 _ ha).matrix (s.rows.c j))
  simp_rw [← sq] at hu
  by_cases hn : 0 < ∑ i, (s.rows.c j i)^2
  · rw [sq] at hu
    exact le_of_mul_le_mul_right hu hn
  exact (le_of_not_gt hn).trans (mul_nonneg hc.le hw.le)

private theorem protected_length (hj : j ∈ e.prot) (hv : ∑ i, s.d.v j i ^ 2 ≤ 1) :
    (∑ i, (s.rows.c j i)^2) ≤ s.q.p := by
  have hp := s.q.pp
  have ht : 1/Real.sqrt s.q.p ≤ s.target j := (e.protect j hj).1
  simp only [RowData.c,MaxInput.rows,div_pow,← sum_div]
  exact (div_le_div₀ zero_le_one hv (by positivity)
    (pow_le_pow_left₀ (by positivity) ht 2)).trans_eq (by
      rw [div_pow,one_pow,Real.sq_sqrt hp.le,one_div_one_div])

private theorem normalized_length {v : Fin n → ℝ} {δ : ℝ} (hT : 40000 ≤ T N) (hc : 1/b.ce ≤ T N)
    (hδ : b.δ₀ ≤ δ) (hv : (∑ i, (v i)^2) ≤ T N^10*s.q.p) :
    (∑ i, ((δ⁻¹ • v) i)^2) ≤ L N^3*s.q.p := by
  have hp := s.q.pp
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have he := b.he
  have h₀ : 0 < b.δ₀ := by rw [RowWidths.δ₀]; positivity
  have h₁ : 0 < δ := h₀.trans_le hδ
  have hi : δ⁻¹ ≤ L N*T N^2 := by
    refine (one_div δ ▸ (one_div_le_one_div_of_le h₀ hδ) : δ⁻¹ ≤ 1/b.δ₀).trans ?_
    rw [RowWidths.δ₀,show 1/(b.ce/(L N*T N)) = L N*T N*(1/b.ce) by field_simp]
    exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ L N*T N)).trans_eq (by ring)
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
  have hlt : T N^14 ≤ L N := (pow_le_pow_right₀ s.q.tg (by decide : 14 ≤ 54)).trans
    (EarlyTotals.large_power hT s.q.hl)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hi 2) hv
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hlt (by positivity : 0 ≤ L N^2*s.q.p)]

theorem gaussian (h : s.q.now < s.q.lateStart)
    (hm : s.q.throughPlateau = true) (hC : r.C ≤ T N)
    (ht : 40000 ≤ T N) (hc : 1/b.ce ≤ T N)
    (hv : ∀ j, ∑ i, s.d.v j i ^ 2 ≤ 1) (J : Finset (Fin n)) (j : Fin k) :
    (RowWidths.σ N s.d.p)^2*(∑ i ∈ J, (test b e j i)^2) ≤ 1/(144*L N) := by
  have hp := s.q.pp
  have hl := zero_lt_one.trans_le s.q.hl
  have hδ := (b.early_widths s.q.ht s.q.hl s.q.hcube).2
  have h₁ : s.q.p ≤ T N^10*s.q.p := le_mul_of_one_le_left hp.le (one_le_pow₀ s.q.tg)
  have hj : (∑ i, (test b e j i)^2) ≤ L N^3*s.q.p := by
    have hmem := e.partition.symm ▸ mem_univ j
    rcases mem_union.mp hmem with ho|ho
    · rw [ordinary b e ho]
      exact normalized_length b ht hc hδ (ordinary_length h hm hC ho)
    rcases mem_union.mp ho with hp|ho
    · rw [protected_row b e hp]
      exact normalized_length b ht hc le_rfl ((protected_length e hp (hv j)).trans h₁)
    rcases mem_union.mp ho with hd|hu
    · rw [deferred b e hd]
      simp
      positivity
    rw [unprotected b e hu]
    refine normalized_length b ht hc hδ (le_trans ?_ h₁)
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,Real.sq_sqrt hp.le]
    exact mul_le_of_le_one_right hp.le (hv j)
  have bound := (sum_le_sum_of_subset_of_nonneg (subset_univ J)
    (fun _ _ _ => sq_nonneg _)).trans hj
  refine (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans ?_
  rw [RowWidths.σ,s.hp,div_pow,Real.sq_sqrt hp.le]
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num) (large_L s) 2]

end Slicing.Paper.Early
end
end

@[expose] public section

/-! # §9. Signing the deleted coordinates and bounding the first failures -/
noncomputable section
namespace Slicing.Paper.Reserved.Reservation
open Matrix Finset Slicing.Body Early
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} {J : Finset (Fin n)}
  {b : RowWidths N} {ε : ℝ} (a : Reservation w r J b)

/-- Inputs to the two applications of Lemma 1. All are fixed before the signs. -/
structure EarlyReady (ε : ℝ) : Prop where
  before : s.q.now < s.q.lateStart
  plateau : s.q.throughPlateau = true
  cap : ∃ (stage : RowStage) (C : ℝ), stage.early ∧ a.incoming.Caps b stage C
  unit : ∀ j, (∑ i, (s.d.v j i)^2) ≤ 1
  nle : n ≤ N
  kle : k ≤ N
  price : 1/L N^3 ≤ s.d.p
  large : 40000 ≤ T N
  bound : r.C ≤ T N
  ce : 1/b.ce ≤ T N
  cu : b.cu ≤ b.cw*b.ce*T N
  cw : 2*b.cw ≤ a.cw
  rate : totalRate a.l₀ a.δ a.κ a.cw a.K (L N) ≤ ε/2

def initialMisses (f : Fin n → ℝ) :=
  a.H.filter fun j => |w.g j + s.d.v j ⬝ᵥ movement J w.z f| < a.level j

structure EarlySigns (ε : ℝ) where
  f : Fin n → ℝ
  bad : Finset (Fin k)
  signs : ∀ i, |f i| = 1
  good : ∀ j ∉ bad, |test b a.incoming j ⬝ᵥ movement J w.z f| ≤ 1
  count : ((a.initialMisses f).card:ℝ) + bad.card ≤ ε/2*r.X.card

theorem choose_signs (p : a.EarlyReady ε) (o : OrderData N n k) :
    Nonempty (a.EarlySigns ε) := by
  obtain ⟨stage,C,hs,hc⟩ := p.cap
  have hcol (i) (_ : i ∈ J) : (∑ j, (test b a.incoming j i)^2) ≤ a.cw^2 :=
    (column b a.incoming hc hs p.cu i).trans (pow_le_pow_left₀
      (mul_nonneg (by norm_num) b.hw.le) p.cw 2)
  have hL : 2 ≤ L N := (by norm_num : (2:ℝ) ≤ 100).trans (large_L s)
  have hσ : 0 < RowWidths.σ N s.d.p := by
    have hl := zero_lt_one.trans_le s.q.hl
    have hp := s.d.p_pos
    unfold RowWidths.σ
    positivity
  obtain ⟨f,F,hf,hgood,hcount⟩ := choose_early w.g hL a.hx a.hl a.hδ a.hκ hσ
    (Early.sigma p.price) (LiftEnergy.size_bound o p.nle p.kle) a.positive a.blocks
    (test b a.incoming) hcol (gaussian b a.incoming p.before p.plateau p.bound
      p.large p.ce p.unit J) a.hcw a.hcw'
  have hnn : 0 ≤ First.rate a.l₀ a.δ a.κ (2*signingConstant*a.κ) (L N) a.cw := by
    have ht := zero_lt_one.trans_le s.q.hl
    have hδ := a.hδ
    have hκ := a.hκ
    have h₁ := coeff_nn a.l₀ a.δ
    have h₂ := signingConstant_pos
    unfold First.rate radiusBound
    positivity
  have hle : First.rate a.l₀ a.δ a.κ (2*signingConstant*a.κ) (L N) a.cw ≤ ε/2 :=
    (le_add_of_nonneg_right (by positivity : 0 ≤
      5*83000*(2*((a.l₀:ℝ)+1/a.κ^2))/a.K^2)).trans p.rate
  exact ⟨⟨f,F,hf,hgood,hcount.trans (mul_le_mul hle (Nat.cast_le.mpr (card_le_card a.sub))
    (Nat.cast_nonneg _) (hnn.trans hle))⟩⟩

namespace EarlySigns
variable {a} (c : a.EarlySigns ε) {j : Fin k}

def excluded := (univ \ r.X) ∩ c.bad

def last := ((univ \ r.X) \ c.excluded).filter fun j =>
  1/4 < |s.rows.delta J w.z c.f j / w.g j|

def signing : Signing s w r where
  hd := a.hd
  incoming := a.incoming
  matchesIn := a.matchesIn
  marked := a.marked
  J := J
  ε := c.f
  signs := fun i _ => c.signs i
  stopped := a.H
  stopped_sub := a.sub
  reserve := a.level
  reserve_pos := a.positive
  earlier := c.excluded
  last := c.last
  earlier_sub := inter_subset_left
  last_sub := filter_subset _ _
  check := fun _ hj ht => mem_filter.mpr ⟨hj,ht⟩

theorem delta (j : Fin k) :
    c.signing.delta j = s.d.v j ⬝ᵥ movement J w.z c.f := by
  change s.rows.delta J w.z c.f j = _
  rw [dotProduct,← sum_subset (subset_univ J) (fun i _ hi => by simp [movement,hi])]
  exact sum_congr rfl fun i hi => by simp [movement,hi,MaxInput.rows]

theorem earlier_count :
    (c.signing.missed.card:ℝ) + c.signing.earlier.card ≤ ε/2*c.signing.X := by
  have hm : c.signing.missed = a.initialMisses c.f := by
    apply filter_congr
    intro j _
    rw [Signing.after,c.delta]
    rfl
  rw [hm]
  exact (add_le_add_right (Nat.cast_le.mpr
    (card_le_card (show c.signing.earlier ⊆ c.bad from inter_subset_right))) _).trans c.count

theorem not_bad (hj : j ∈ (univ \ r.X) \ c.signing.earlier) : j ∉ c.bad :=
  fun h => (mem_sdiff.mp hj).2 (mem_inter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)

theorem passes (hj : j ∈ (univ \ r.X) \ c.signing.earlier) :
    (j ∈ s.q.ordinary → |c.signing.delta j| ≤ b.δ₁*s.target j) ∧
    (j ∈ a.incoming.prot → |c.signing.delta j| ≤ b.δ₀*s.target j) ∧
    (j ∈ a.incoming.unprotected → Real.sqrt s.d.p * |c.signing.delta j| ≤ b.δ₁) := by
  have h := c.good _ (c.not_bad hj)
  rw [c.delta]
  refine ⟨fun h₀ => ?_,fun h₀ => ?_,fun h₀ => dot_raw _ _ h₀ h⟩
  · rw [ordinary b a.incoming h₀] at h
    exact dot_target (b.early_widths s.q.ht s.q.hl s.q.hcube).1
      (r.rows.ordinary_target h₀).1 h
  rw [protected_row b a.incoming h₀] at h
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have he := b.he
  exact dot_target (by rw [RowWidths.δ₀]; positivity) (a.incoming.prot_pos h₀) h

theorem passes_ordinary (hj : j ∈ c.signing.ordinary) :
    (j ∈ s.q.ordinary → |c.signing.delta j| ≤ b.δ₁*s.target j) ∧
    (j ∈ c.signing.incoming.prot → |c.signing.delta j| ≤ b.δ₀*s.target j) ∧
    (j ∈ c.signing.incoming.unprotected → Real.sqrt s.d.p * |c.signing.delta j| ≤ b.δ₁) := by
  obtain ⟨hx,h₁,_⟩ := c.signing.mem_ordinary.mp hj
  exact c.passes (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,h₁⟩)

end EarlySigns
end Slicing.Paper.Reserved.Reservation
end
end

@[expose] public section

/-! # §§6,9. No further failures are needed at an early step -/
noncomputable section
namespace Slicing.Paper.Reserved.Reservation
open Matrix Finset
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} {J : Finset (Fin n)}
  {b : RowWidths N} {ε : ℝ} (a : Reservation w r J b) {j : Fin k}

def steep := (s.q.ordinary ∪ a.incoming.prot).filter fun j =>
    w.fall (s.q.ordinary ∪ a.incoming.prot) j ∧ s.q.mStar ≤ w.Z j

def tiny := a.incoming.unprotected.filter fun j =>
    |w.g j| < 1/(T N^7*Real.sqrt s.d.p)

def lost := a.incoming.unprotected.filter fun j =>
    (∑ i ∈ r.F₁, s.d.v j i^2) < 1/4

def earlyMarks :=
  a.incoming.deferred ∪ r.I s.q.mStar ∪ a.steep ∪ (if r.phaseOne then a.tiny else a.lost)

variable {a}

structure EarlyMarked (a : Reservation w r J b) : Prop where
  marks : r.X = a.earlyMarks
  eps : s.d.ε = 1/(N:ℝ)^10
  c₁ : 1/r.c₁ ≤ T N
  ce : b.ce ≤ T N

namespace EarlyMarked
variable (h : a.EarlyMarked)
include h

theorem steep_sub : a.steep ⊆ r.X := by
  rw [h.marks,earlyMarks]
  exact subset_union_right.trans subset_union_left

theorem tiny_sub (h₁ : r.phaseOne = true) :
    ∀ j ∈ a.incoming.unprotected, |w.g j| < 1/(T N^7*Real.sqrt s.d.p) → j ∈ r.X := by
  intro j hj hg
  rw [h.marks,earlyMarks,ite_eq_left h₁]
  exact mem_union_right _ (mem_filter.mpr ⟨hj,hg⟩)

theorem lost_sub (h₂ : r.phaseOne = false) :
    ∀ j ∈ a.incoming.unprotected, (∑ i ∈ r.F₁, s.d.v j i^2) < 1/4 → j ∈ r.X := by
  intro j hj hg
  rw [h.marks,earlyMarks,ite_eq_right (by simp [h₂])]
  exact mem_union_right _ (mem_filter.mpr ⟨hj,hg⟩)

theorem target (hp : s.q.throughPlateau = true)
    (hj : j ∈ s.q.ordinary ∪ a.incoming.prot) (hx : j ∉ r.X) :
    s.target j ≤ T N^8 * |w.g j| := by
  have ht := s.q.tp
  have htg := s.q.tg
  have hc : 0 < min r.c₁ 1 := lt_min r.rows.constants.1 zero_lt_one
  have h₁ : 1/min r.c₁ 1 ≤ T N := by
    rcases min_choice r.c₁ 1 with he|he
    · rw [he]; exact h.c₁
    rw [he,div_one]
    exact htg
  obtain ⟨hp',hℓ⟩ := a.incoming.target_on r.rows hj
  change 0 < s.target j at hp'
  have hg := FallMoments.unmarked a.hd h.eps hx
  have hg' := s.d.eps_pos.trans_le hg
  have hw : s.q.mStar ≤ T N^5 := by
    rw [Groups.mStar,ite_eq_left hp]
    exact (mul_le_mul_of_nonneg_right s.q.hm' (by positivity : 0 ≤ T N^4)).trans_eq (by ring)
  have hm := zero_lt_one.trans_le s.q.star_ge
  have hr : |s.target j/w.g j| ≤ 4/min r.c₁ 1*s.q.mStar := by
    by_cases hf : |w.g j| < |s.d.ell j|/2
    · have hZ : w.Z j < s.q.mStar := lt_of_not_ge fun hz =>
        hx (h.steep_sub (mem_filter.mpr ⟨hj,⟨hj,hf⟩,hz⟩))
      exact (FallMoments.ratio_of_target hc hf ⟨hp',hℓ⟩ hg).2.trans
        (mul_le_mul_of_nonneg_left hZ.le (by positivity))
    rw [abs_div,abs_of_pos hp']
    refine ((div_le_iff₀ hg').mpr ?_).trans
      (le_mul_of_one_le_right (by positivity) s.q.star_ge)
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    change min r.c₁ 1*s.target j ≤ |s.d.ell j| at hℓ
    linarith only [hf,hℓ,hg']
  rw [abs_div,abs_of_pos hp'] at hr
  refine (div_le_iff₀ hg').mp (hr.trans ?_)
  have h₄ : 4 ≤ T N^2 := (by linarith only [s.q.ht] : 4 ≤ T N).trans
    (le_self_pow₀ htg (by decide))
  rw [show 4/min r.c₁ 1 = 4*(1/min r.c₁ 1) by ring]
  exact (mul_le_mul (mul_le_mul h₄ h₁ (by positivity) (by positivity)) hw
    hm.le (by positivity)).trans_eq (by ring)

end EarlyMarked
namespace EarlySigns
variable (c : a.EarlySigns ε)

theorem success (p : a.EarlyReady ε) (h : a.EarlyMarked) : c.signing.EarlySuccess b :=
  c.signing.early_success_marks b p.plateau p.bound
    (fun _ hj => (c.passes_ordinary hj).1) (fun _ hj => (c.passes_ordinary hj).2.1)
    (fun _ hj => (c.passes_ordinary hj).2.2) h.tiny_sub h.lost_sub

theorem ratio (p : a.EarlyReady ε) (h : a.EarlyMarked)
    (hj : j ∈ (univ \ r.X) \ c.signing.earlier) :
    |c.signing.delta j/w.g j| ≤ T N^8*b.δ₁ := by
  have hx := (mem_sdiff.mp (mem_sdiff.mp hj).1).2
  have hh := c.passes hj
  obtain ⟨hd,hδ⟩ := b.early_widths s.q.ht s.q.hl s.q.hcube
  rw [abs_div,div_le_iff₀ (c.signing.unmarked_pos hx)]
  by_cases hm : j ∈ s.q.ordinary ∪ a.incoming.prot
  · have he : |c.signing.delta j| ≤ b.δ₁*s.target j := by
      rcases mem_union.mp hm with ho|ho
      · exact hh.1 ho
      exact (hh.2.1 ho).trans (mul_le_mul_of_nonneg_right hδ (a.incoming.prot_pos ho).le)
    exact he.trans ((mul_le_mul_of_nonneg_left (h.target p.plateau hm hx) hd.le).trans_eq
      (by ring))
  have hu : j ∈ a.incoming.unprotected := by
    have hall : j ∈ (s.q.ordinary ∪ a.incoming.prot) ∪
        (a.incoming.deferred ∪ a.incoming.unprotected) := by
      rw [union_assoc,a.incoming.partition]
      exact mem_univ _
    exact (mem_union.mp ((mem_union.mp hall).resolve_left hm)).resolve_left
      (fun hd => hx (a.marked hd))
  have hfloor : 1 ≤ T N^8*(Real.sqrt s.d.p * |w.g j|) := by
    cases hph : r.phaseOne with
    | false =>
      exact c.signing.early_retained_score hph hx p.plateau p.bound
        (le_of_not_gt fun hc => hx (h.lost_sub hph j hu hc))
    | true =>
      have ht := s.q.tp
      have hp' := s.d.p_pos
      have hb : 1/(T N^7*Real.sqrt s.d.p) ≤ |w.g j| :=
        le_of_not_gt fun hc => hx (h.tiny_sub hph j hu hc)
      refine ((div_le_iff₀ (by positivity)).mp hb).trans ?_
      rw [mul_comm,mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s.q.tg (by decide)) (by positivity)
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr s.d.p_pos)
  exact (hh.2.2 hu).trans ((le_mul_of_one_le_right hd.le hfloor).trans_eq (by ring))

theorem last_empty (p : a.EarlyReady ε) (h : a.EarlyMarked) : c.signing.last = ∅ := by
  have ht : 4 ≤ T N^14 := (by linarith only [s.q.ht] : 4 ≤ T N).trans
    (le_self_pow₀ s.q.tg (by decide))
  have he : T N^8*b.δ₁ ≤ 1/T N^14 :=
    (EarlyTotals.small_delta b p.large s.q.hl h.ce le_rfl le_rfl
      r.rows.constants.1 h.c₁).1
  apply eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨hj,hbad⟩ := mem_filter.mp (show j ∈ c.last from hj)
  exact hbad.not_ge ((c.ratio p h hj).trans (he.trans
    (one_div_le_one_div_of_le (by norm_num) ht)))

end EarlySigns
end Slicing.Paper.Reserved.Reservation
end
end

@[expose] public section

/-! # §6. The mark bound (34) for the actual early lists

At a phase-one input the tail estimate is used with T V instead of V.
For phase two, rows losing at least three quarters of their squared norm
are counted by summing the raw column caps over the removed coordinates. -/
noncomputable section
namespace Slicing.Paper.Reserved.Reservation
open Matrix Finset
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} {J : Finset (Fin n)}
  {b : RowWidths N} {ε G : ℝ} {a : Reservation w r J b} {P : Height.Params s.data}

structure EarlyInputs (a : Reservation w r J b) (G : ℝ) : Prop where
  bound : r.C ≤ G
  large : 5184 ≤ G
  eq31 : r.phaseOne = false →
    ((w.F₀ \ r.F₁).card:ℝ) ≤ G*s.d.p*T N^3*s.q.B/s.d.Λ^2
  eq32 : FallMoments.Tail w.Z (L N^3) (G*(if r.phaseOne then T N else 1)*w.V)
  eq33 : r.phaseOne = true → (a.tiny.card:ℝ) ≤ G*s.q.B/T N^4
  unit : r.phaseOne = false → ∀ j ∈ a.incoming.unprotected, 1 ≤ ∑ i, (s.d.v j i)^2

namespace EarlyInputs
variable (h : a.EarlyInputs G)
include h

theorem steep_le : (a.steep.card:ℝ) ≤
    2*(G*(if r.phaseOne then T N else 1)*w.V)/s.q.mStar := by
  have h₀ := zero_lt_one.trans_le s.q.star_ge
  have hm := s.q.star_le.trans (pow_le_pow_right₀ s.q.hl (by decide : 2 ≤ 3))
  have hh := h.eq32.restrict a.steep s.q.star_ge hm
  have hlog (j) (hj : j ∈ a.steep) :
      1/2 ≤ Real.log (1+(w.Z j)^2/s.q.mStar^2) := by
    have hz := pow_le_pow_left₀ h₀.le (mem_filter.mp hj).2.2 2
    have hp := (one_le_div (sq_pos_of_pos h₀)).mpr hz
    have he := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ 1+(w.Z j)^2/s.q.mStar^2 by linarith)
    linarith only [he,Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb := (sum_le_sum hlog).trans hh
  rw [sum_const,nsmul_eq_mul] at hb
  rw [mul_div_assoc]
  linarith only [hb]

theorem removed (P : Height.Params s.data) (h₂ : r.phaseOne = false) :
    ((univ \ r.F₁).card:ℝ) ≤ G*s.d.p*(w.E+T N^3*s.q.B)/s.d.Λ^2 := by
  have hs : univ \ r.F₁ ⊆ w.J₀ ∪ (w.F₀ \ r.F₁) := by
    intro i hi
    by_cases h : i ∈ w.J₀
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,(mem_sdiff.mp hi).2⟩)
  have hx : ((univ \ r.F₁).card:ℝ) ≤ w.J₀.card + ((w.F₀ \ r.F₁).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have h₀ : (w.J₀.card:ℝ) ≤ 5184*s.d.p*w.E/(P.drad*s.d.Λ)^2 := w.J₀_count P.hr
  have hl : 0 < s.d.Λ := P.hΛ
  have hp := s.d.p_pos
  have he := w.energy_nn
  have hg := r.rows.constants.2.trans_le h.bound
  have h₁ := h₀.trans (div_le_div₀ (by positivity : 0 ≤ G*s.d.p*w.E)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.large hp.le) he)
    (sq_pos_of_pos hl)
    (pow_le_pow_left₀ hl.le (le_mul_of_one_le_left hl.le P.hd) 2))
  exact (hx.trans (add_le_add h₁ (h.eq31 h₂))).trans_eq (by ring)

theorem lost_le (P : Height.Params s.data) (p : a.EarlyReady ε) (h₂ : r.phaseOne = false) :
    (a.lost.card:ℝ) ≤ 2*G*((b.Wu .earlyTwo)^2*(w.E+T N^3*s.q.B)/s.d.Λ^2) := by
  obtain ⟨stage,C,hst,hc⟩ := p.cap
  have hp := s.d.p_pos
  have hw : 0 ≤ b.Wu stage := by
    have ht := s.q.tp
    have h₁ := (b.early_widths s.q.ht s.q.hl s.q.hcube).1
    have hprice := price_pos (zero_lt_one.trans_le s.q.hl)
      (lt_of_lt_of_le (by norm_num) s.q.ht) b.hd
    have hu := b.hu
    have hh := b.hw
    cases stage <;> rw [RowWidths.Wu] <;> first | positivity | rw [RowWidths.W₁]; positivity
  have hcol (i : Fin n) :
      s.d.p * (∑ j ∈ a.lost, (s.d.v j i)^2) ≤ (b.Wu .earlyTwo)^2 := by
    have hcap := (s.rows.rawColumns_iff _ s.q.pp.le).mp hc.unprotected_cap i
    rw [s.hp]
    have hsub : a.lost ⊆ a.incoming.unprotected := filter_subset _ _
    exact (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => sq_nonneg _)) s.q.pp.le).trans
      (hcap.trans (pow_le_pow_left₀ hw (Early.width b hst p.cu s.q.ht s.q.hl) 2))
  have hs := sum_le_sum (s:=univ \ r.F₁) (fun i _ => hcol i)
  rw [← mul_sum,sum_comm,sum_const,nsmul_eq_mul] at hs
  have hl (j) (hj : j ∈ a.lost) : 1/2 ≤ ∑ i ∈ univ \ r.F₁, (s.d.v j i)^2 := by
    obtain ⟨hj,hn⟩ := mem_filter.mp hj
    have ht := h.unit h₂ _ hj
    have he := sum_sdiff (f:=fun i => (s.d.v j i)^2) (subset_univ r.F₁)
    linarith only [ht,he,hn]
  have hm := (mul_le_mul_of_nonneg_left (sum_le_sum hl) hp.le).trans
    (hs.trans (mul_le_mul_of_nonneg_right (h.removed P h₂) (sq_nonneg _)))
  rw [sum_const,nsmul_eq_mul] at hm
  apply le_of_mul_le_mul_left _ hp
  exact le_trans (show s.d.p*(a.lost.card:ℝ) ≤
    2*(G*s.d.p*(w.E+T N^3*s.q.B)/s.d.Λ^2*(b.Wu .earlyTwo)^2) by linarith only [hm])
    (le_of_eq (by ring))

end EarlyInputs
end Slicing.Paper.Reserved.Reservation
end
end

@[expose] public section

/-! # §§6,9. Estimates (34) and (61) before applying the exit inequality -/
noncomputable section
namespace Slicing.Paper.Reserved.Reservation
open Matrix Finset RealMove
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} {J : Finset (Fin n)}
  {b : RowWidths N} {ε G : ℝ} {a : Reservation w r J b}

theorem EarlyReady.early (p : a.EarlyReady ε) : s.late = false := by
  simp [MaxInput.late,not_le.mpr p.before]

theorem EarlyMarked.count (h : a.EarlyMarked) :
    (r.X.card:ℝ) ≤ s.d.ed + ((r.I s.q.mStar).card:ℝ) + a.steep.card +
      ((if r.phaseOne then a.tiny else a.lost).card:ℝ) := by
  rw [h.marks,earlyMarks,a.matchesIn.deferred,Groups.Exceptions.ed]
  exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)

namespace EarlySigns
variable (c : a.EarlySigns ε)

theorem marks (P : Height.Params s.data) (p : a.EarlyReady ε) (h : a.EarlyMarked)
    (g : a.EarlyInputs G) (o : OrderData N n k) :
    c.signing.X ≤ (s.d.ed:ℝ) + c.signing.markBound o b G 0 := by
  have ht := s.q.tp
  have hm := zero_lt_one.trans_le s.q.star_ge
  have hB := s.q.bn
  have hg := r.rows.constants.2.trans_le g.bound
  obtain ⟨hv,hb,_⟩ := Signing.early_floor_move w P.ha
  have htop := (r.count _ (endpoint_mem _)).trans
    (div_le_div_of_nonneg_right (mul_le_mul g.bound hb hB hg.le) hm.le)
  have hs := g.steep_le
  have hx := h.count
  rw [Signing.markBound,ite_eq_right (by simp [p.early]),Signing.X]
  cases hph : r.phaseOne with
  | true =>
    rw [ite_eq_left rfl]
    rw [ite_eq_left hph] at hs hx
    have hp := g.eq33 hph
    have h₁ := htop.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hv s.q.tg) hg.le) hm.le)
    rw [show G*(T N*w.V)/s.q.mStar = G*(T N*w.V/s.q.mStar) by ring] at h₁
    rw [show 2*(G*T N*w.V)/s.q.mStar = 2*G*(T N*w.V/s.q.mStar) by ring] at hs
    rw [mul_div_assoc] at hp
    linarith only [hx,hs,hp,h₁,Nat.cast_nonneg (α:=ℝ) a.tiny.card]
  | false =>
    simp only [hph,Bool.false_eq_true,ite_false,mul_one] at hs hx ⊢
    rw [show 2*(G*w.V)/s.q.mStar = 2*G*(w.V/s.q.mStar) by ring] at hs
    rw [mul_div_assoc] at htop
    linarith only [hx,hs,htop,g.lost_le P p hph,Nat.cast_nonneg (α:=ℝ) a.lost.card]

theorem counts (P : Height.Params s.data) (p : a.EarlyReady ε) (h : a.EarlyMarked)
    (g : a.EarlyInputs G) (o : OrderData N n k) :
    c.signing.EarlyCounts o b ε G 0 :=
  ⟨P.ha,g.bound,c.marks P p h g o,c.earlier_count,c.last_empty p h⟩

theorem eq61 (p : a.EarlyReady ε) (h : a.EarlyMarked) (hε : ε ≤ 1/8) :
    c.signing.edNext ≤ ε*c.signing.X ∧ c.signing.eNext ≤ 2*c.signing.X := by
  have hf := c.earlier_count
  rw [Signing.ed_eq,Signing.e_eq,c.last_empty p h,card_empty,Nat.cast_zero]
  have hx : 0 ≤ c.signing.X := Nat.cast_nonneg _
  constructor <;> linarith only [hf,mul_le_mul_of_nonneg_right hε hx,hx,
    Nat.cast_nonneg (α:=ℝ) c.signing.missed.card,
    Nat.cast_nonneg (α:=ℝ) c.signing.earlier.card]

end EarlySigns
end Slicing.Paper.Reserved.Reservation
end
end

@[expose] public section

/-! # §§6–11. Signing the early lists and passing to the next budget

All assumptions precede the signing. The only estimate on a height input
is (27) with its early remainder. The mark estimate (34), the tolerance
conditions, and both counts in (61) are conclusions of the construction. -/
noncomputable section
namespace Slicing.Paper.Reserved.Reservation
open Matrix Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} {J : Finset (Fin n)}
  {b : RowWidths N} {ε G R C : ℝ} {a : Reservation w r J b}
  {P : Height.Params s.data}

structure EarlyParameters (a : Reservation w r J b) (P : Height.Params s.data)
    (ε G : ℝ) : Prop where
  ready : a.EarlyReady ε
  marked : a.EarlyMarked
  inputs : a.EarlyInputs G
  cp : 0 ≤ s.cp
  initial : s.q.now = 0 → s.Initial ∧ (s.d.ed:ℝ) ≤ G*k/T N^3
  budget : s.q.now ≠ 0 → s.data.d.betaPlus ≤ s.q.B
  phase : (∃ i, s.d.a = phaseOneA N i ∧ P.drad = phaseOneD N i ∧ r.multiplier = P.drad) ∨
      ∃ i, earlyTwo N i ∧ s.d.a = aTwo N i ∧ P.drad = 1 ∧ r.multiplier = 1
  lambda : r.phaseOne = false → L N^200 ≤ s.d.Λ
  cf : 4*400 ≤ s.d.Cf
  ch : 8*(400+2*s.d.Cf) ≤ s.d.Ch
  miss : ε ≤ 1/8
  small : 3000*s.d.Ch*G ≤ T N
  alpha : 1/P.α ≤ T N
  cw : b.cw ≤ T N

theorem EarlySigns.constants (c : a.EarlySigns ε) (p : a.EarlyParameters P ε G)
    (o : OrderData N n k) :
    c.signing.EarlyConstants P o b ε G 0 0 400 :=
  ⟨c.counts P p.ready p.marked p.inputs o,p.ready.early,p.ready.plateau,p.cp,
    p.initial,p.budget,p.phase,p.lambda,le_rfl,by norm_num,p.cf,p.ch,p.miss,
    p.small,p.ready.large,p.alpha,p.marked.ce,p.cw,p.marked.c₁⟩

/-- The actual signing is independent of the outgoing rates and all height tests. -/
theorem select_early (a : Reservation w r J b) (p : a.EarlyParameters P ε G)
    (o : OrderData N n k) :
    ∃ u : Signing s w r, u.J = J ∧ u.incoming = a.incoming ∧
      u.stopped = a.H ∧ u.reserve = a.level ∧
      u.steep ⊆ r.X ∧ u.last = ∅ ∧ u.EarlySuccess b ∧
      u.EarlyConstants P o b ε G 0 0 400 ∧
      u.X ≤ (s.d.ed:ℝ) + u.markBound o b G 0 ∧
      u.edNext ≤ ε*u.X ∧ u.eNext ≤ 2*u.X := by
  obtain ⟨c⟩ := a.choose_signs p.ready o
  exact ⟨c.signing,rfl,rfl,rfl,rfl,p.marked.steep_sub,c.last_empty p.ready p.marked,
    c.success p.ready p.marked,c.constants p o,c.marks P p.ready p.marked p.inputs o,
    c.eq61 p.ready p.marked p.miss⟩

set_option maxHeartbeats 1200000 in
theorem early_budget (a : Reservation w r J b) (p : a.EarlyParameters P ε G)
    (o : OrderData N n k) (next : Signing.NextRates P)
    (hfix : w.J₀ ⊆ J) (i : Fin n) (hi : i ∉ J) (hv : ∀ j, s.d.v j i ≠ 0)
    (hR : 0 ≤ R) (hC : 3*R+4 ≤ C)
    (hexit : ∀ x : Height.Input w, x.Y = 0 → x.θ = P.θ →
      ∃ Z, x.ExitEstimate Z ∧
        Z ≤ s.earlyGamma/x.height + R*(s.q.B/s.d.L^6 + x.θ*s.q.B + s.d.a*s.q.B)) :
    ∃ u : Signing s w r, u.J = J ∧ u.incoming = a.incoming ∧
      u.stopped = a.H ∧ u.reserve = a.level ∧
      u.last = ∅ ∧ u.EarlySuccess b ∧
      u.X ≤ (s.d.ed:ℝ) + u.markBound o b G 0 ∧
      u.edNext ≤ ε*u.X ∧ u.eNext ≤ 2*u.X ∧
      ∃ I : Finset (Fin k), (I.card:ℝ) ≤ r.C*s.q.B ∧
        ∃ f : Corrections s w (u.earlyOutgoing next o I),
          (∀ t : (u.earlyOutgoing next o I).Test, t.Free J → f.Y t = 0) ∧
          f.Eq16 o b.D C (1/200) ∧
          (u.earlyOutgoing next o I).betaPlus ≤ f.nextB o b.D C ∧
          (u.earlyOutgoing next o I).E.card ≤ f.nextB o b.D C ∧
          s.d.p*s.q.B ≤ (u.earlyOutgoing next o I).p*f.nextB o b.D C := by
  obtain ⟨c⟩ := a.choose_signs p.ready o
  have hsign := c.success p.ready p.marked
  obtain ⟨hed,he⟩ := c.eq61 p.ready p.marked p.miss
  refine ⟨c.signing,rfl,rfl,rfl,rfl,c.last_empty p.ready p.marked,hsign,
    c.marks P p.ready p.marked p.inputs o,hed,he,?_⟩
  exact c.signing.early_budget (c.constants p o) next hfix i hi hv p.marked.eps
    p.ready.unit p.marked.steep_sub hsign.ordinary hsign.prot hsign.free
    p.marked.tiny_sub p.marked.lost_sub hR hC hexit

end Slicing.Paper.Reserved.Reservation
end
end

@[expose] public section

/-! # §§6–11. Early step from the prescribed deletions

The stopped rows, levels and signed set are chosen here by the two
column tests, before any of the signs are chosen. The estimates (31)–(33)
refer to the incoming data only. -/
noncomputable section
namespace Slicing.Paper.Reserved.EarlyPlan
open Finset
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  {w : Move s.data} {r : Proposal s.q s.rows} {b : RowWidths N}
  {ε G R C : ℝ} {P : Height.Params s.data}

variable (p : EarlyPlan w r b)

def chosen : p.Prepared := Classical.choose p.prepare

theorem sub_face : p.chosen.J ⊆ p.face := Classical.choose_spec p.prepare

def input : Reservation w r p.chosen.J b := p.reservation p.chosen p.sub_face

set_option maxHeartbeats 1500000 in
theorem early_budget (h : p.input.EarlyParameters P ε G)
    (o : OrderData N n k) (next : Signing.NextRates P)
    (hfix : w.J₀ ⊆ p.prescribed) (hsize : p.size < p.face.card)
    (hR : 0 ≤ R) (hC : 3*R+4 ≤ C)
    (hexit : ∀ x : Height.Input w, x.Y = 0 → x.θ = P.θ →
      ∃ Z, x.ExitEstimate Z ∧
        Z ≤ s.earlyGamma/x.height + R*(s.q.B/s.d.L^6 + x.θ*s.q.B + s.d.a*s.q.B)) :
    ∃ u : Signing s w r, p.prescribed ⊆ u.J ∧ u.J ⊆ p.face ∧
      (u.J.card:ℝ) ≤ p.size ∧ (∃ i ∈ p.face, i ∉ u.J) ∧ u.incoming = p.e ∧
      (∀ j ∈ u.stopped, (∑ i ∈ univ \ u.J, (s.d.v j i)^2) ≤
        (u.reserve j/(p.threshold*2^extra N))^2) ∧
      (∀ i ∉ u.J, (∑ j ∈ u.stopped, (s.d.v j i/u.reserve j)^2) ≤ b.W₀^2) ∧
      (∀ i ∉ u.J, (∑ j ∈ u.unprotected,
        (2*s.d.p)*(s.d.v j i)^2/(∑ l ∈ univ \ u.J, (s.d.v j l)^2)) ≤ p.Wu^2) ∧
      u.last = ∅ ∧ u.EarlySuccess b ∧
      u.X ≤ (s.d.ed:ℝ) + u.markBound o b G 0 ∧
      u.edNext ≤ ε*u.X ∧ u.eNext ≤ 2*u.X ∧
      ∃ I : Finset (Fin k), (I.card:ℝ) ≤ r.C*s.q.B ∧
        ∃ f : Corrections s w (u.earlyOutgoing next o I),
          (∀ t : (u.earlyOutgoing next o I).Test, t.Free u.J → f.Y t = 0) ∧
          f.Eq16 o b.D C (1/200) ∧
          (u.earlyOutgoing next o I).betaPlus ≤ f.nextB o b.D C ∧
          (u.earlyOutgoing next o I).E.card ≤ f.nextB o b.D C ∧
          s.d.p*s.q.B ≤ (u.earlyOutgoing next o I).p*f.nextB o b.D C := by
  obtain ⟨i,hif,hij⟩ := p.survivor p.chosen hsize
  obtain ⟨u,hJ,he,hs,hr,hrest⟩ := p.input.early_budget h o next
    (hfix.trans p.chosen.prescribed) i hij (fun j => p.dense j i hif) hR hC hexit
  refine ⟨u,?_,?_,?_,?_,he,?_,?_,?_,?_⟩
  · rw [hJ]; exact p.chosen.prescribed
  · rw [hJ]; exact p.sub_face
  · rw [hJ]; exact p.chosen.count
  · rw [hJ]; exact ⟨i,hif,hij⟩
  · rw [hJ,hs,hr]; exact p.small p.chosen
  · rw [hJ,hs,hr]; exact p.stopped_cap p.chosen
  · rw [hJ,Signing.unprotected,hs]; exact p.moving_cap p.chosen
  · rw [hJ]; exact hrest

end Slicing.Paper.Reserved.EarlyPlan
end
end
