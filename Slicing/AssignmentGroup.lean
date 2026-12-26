module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Triggered assignments, §1
All score changes and margins are measured in target units. The finite
sets consist of birth groups at a single fixed level. -/
noncomputable section
namespace Slicing.Manuscript.Assign
open Finset
variable {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
  {r A B b c E K t : ℝ}

/-- Geometric separation, in either order. -/
def Separated (s : Finset ι) (f : ι → ℝ) (r : ℝ) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r*f i ≤ f j ∨ r*f j ≤ f i

theorem geometric_sum (h : Separated s f r) (hr : 1 < r) (hb : 0 ≤ B)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hB : ∀ i ∈ s, f i ≤ B) :
    ∑ i ∈ s, f i ≤ r/(r-1)*B := by
  classical
  have hr' := zero_lt_one.trans hr
  have hd := sub_pos.mpr hr
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [sum_empty]; positivity
    obtain ⟨j,hj,hmax⟩ := exists_max_image s f hs
    have hcap (i) (hi : i ∈ s.erase j) : f i ≤ f j / r := by
      obtain ⟨hne,hi'⟩ := mem_erase.mp hi
      apply (le_div_iff₀' hr').mpr
      rcases h i hi' j hj hne with h₁|h₂
      · exact h₁
      · exact (mul_le_mul_of_nonneg_left (hmax i hi') hr'.le).trans (h₂.trans (hmax i hi'))
    have hsum := ih (s.erase j) (erase_ssubset hj)
      (fun i hi k hk => h i (mem_erase.mp hi).2 k (mem_erase.mp hk).2)
      (div_nonneg (hf j hj) hr'.le) (fun i hi => hf i (mem_erase.mp hi).2) hcap
    rw [← sum_erase_add _ _ hj]
    calc
      _ ≤ r/(r-1)*(f j/r) + f j := add_le_add hsum le_rfl
      _ = r/(r-1)*f j := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB j hj) (by positivity)

def gamma (f b : ℝ) := min (f/b) (b/f) ^ (1/4:ℝ) / 16

theorem gamma_sq {f : ℝ} (hf : 0 < f) (hl : f ≤ b) :
    (gamma f b)^2 = Real.sqrt (f/b)/256 := by
  have hb := hf.trans_le hl
  have hmin : f/b ≤ b/f :=
    (div_le_one hb).mpr hl |>.trans ((one_le_div hf).mpr hl)
  rw [gamma,min_eq_left hmin,div_pow,← Real.rpow_mul_natCast (show 0 ≤ f/b by positivity)]
  rw [Real.sqrt_eq_rpow,show (1/4:ℝ)*((2:ℕ):ℝ) = 1/2 by norm_num]
  norm_num

def Trigger (s : Finset ι) (v d : ι → ℝ) (f b : ℝ) :=
  s.filter (fun j => |v j + d j| < (1 - gamma f b)*|v j|)

theorem trigger_bound {f : ℝ} {v d : ι → ℝ} (hf : 0 < f) (hl : f ≤ b)
    (hc : 0 < c) (hm : ∀ j ∈ s, c ≤ |v j|)
    (hop : ∑ j ∈ s, (d j)^2 ≤ K*f*E) :
    ((Trigger s v d f b).card:ℝ) ≤ (256*K/c^2) * Real.sqrt (b*f)*E := by
  have hb := hf.trans_le hl
  have hg : 0 ≤ gamma f b := by unfold gamma; positivity
  have h (j) (hj : j ∈ Trigger s v d f b) : (gamma f b * c)^2 ≤ (d j)^2 := by
    obtain ⟨hjs,hj'⟩ := mem_filter.mp hj
    have hδ := abs_sub_abs_le_abs_sub (v j) (v j+d j)
    rw [sub_add_cancel_left, abs_neg] at hδ
    rw [← sq_abs (d j)]
    apply pow_le_pow_left₀ (mul_nonneg hg hc.le)
    linarith only [hδ,hj',mul_le_mul_of_nonneg_left (hm j hjs) hg]
  have hsum := (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun j _ _ => sq_nonneg _)).trans hop)
  rw [sum_const,nsmul_eq_mul,mul_pow,gamma_sq hf hl] at hsum
  have hid : Real.sqrt (b*f)*Real.sqrt (f/b) = f := by
    rw [← Real.sqrt_mul (by positivity),show b*f*(f/b) = f^2 by field_simp,Real.sqrt_sq hf.le]
  refine le_of_mul_le_mul_right ?_ (show 0 < Real.sqrt (f/b)/256*c^2 by positivity)
  apply hsum.trans_eq
  field_simp
  rw [mul_comm b f] at hid
  linarith only [congrArg (fun x => K*x*E) hid]

/-- The h>1 group cardinality estimate, converted from birth to current
units by monotonicity of the product p B. Here t = h^(1/8) for phase one. -/
theorem convert_count {p p₀ B₀ h f w N : ℝ} (hp : 0 < p) (hf : 0 < f)
    (hh : 0 < h) (hk : 0 ≤ K) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hpb : p₀*B₀ ≤ p*B) (hN : N ≤ K*B₀/h)
    (hw : w = 2*p₀*b*h*t) (hF : f = w/p) :
    N ≤ 2*K*B*t*(b/f) := by
  apply hN.trans
  have he : f*p = 2*p₀*b*h*t := ((div_eq_iff hp.ne').mp hF.symm).symm.trans hw
  rw [← mul_div_assoc,div_le_div_iff₀ hh hf]
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left hpb (show 0 ≤ 2*K*b*h*t by positivity),
    congrArg (fun x => K*B₀*x) he]

/-- One band at level h. The quantity t is the eighth-root multiplier.
The coefficient K may absorb the factor 256/c₁² in the threshold estimate. -/
structure Band (K b t E B : ℝ) where
  n : ℕ
  f : Fin n → ℝ
  N : Fin n → ℝ
  pos : ∀ i, 0 < f i
  nn : ∀ i, 0 ≤ N i
  geom : Separated univ f (9/5)
  small : ∀ i, f i ≤ b → N i ≤ K*Real.sqrt (b*f i)*E
  large : ∀ i, b < f i → N i ≤ K*B*t*(b/f i)

namespace Band
variable (u : Band K b t E B) {q : ℝ}
def lower := ∑ i with u.f i ≤ b, u.N i
def upper := ∑ i with b < u.f i, u.N i
def total := ∑ i, u.N i

theorem split : u.total = u.lower + u.upper := by
  simpa only [total,lower,upper,not_le] using
    (sum_filter_add_sum_filter_not univ (fun i => u.f i ≤ b) u.N).symm

/-- Sum of the small ratios. The parameter q preserves decay from an earlier
phase when the current price has grown past the previous birth prices. -/
theorem lower_bound (hk : 0 ≤ K) (hb : 0 < b) (he : 0 ≤ E)
    (hq : 0 ≤ q) (hq' : ∀ i, u.f i ≤ b → u.f i ≤ b*q^2) :
    u.lower ≤ 4*K*b*q*E := by
  let s := univ.filter (fun i => u.f i ≤ b)
  let g := fun i => Real.sqrt (b*u.f i)
  have h (i j) (hij : 9/5*u.f i ≤ u.f j) : 4/3*g i ≤ g j := by
    have hi := u.pos i
    unfold g
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hij hb.le,mul_pos hb hi]
  have hsep : Separated s g (4/3) := by
    intro i _ j _ hne
    exact (u.geom i (mem_univ _) j (mem_univ _) hne).imp (h i j) (h j i)
  have hmax (i) (hi : i ∈ s) : g i ≤ b*q := by
    have hi' := u.pos i
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,(mul_le_mul_of_nonneg_left
      (hq' i (mem_filter.mp hi).2) hb.le).trans_eq (by ring)⟩
  have hs := geometric_sum hsep (by norm_num) (by positivity : 0 ≤ b*q)
    (fun i _ => Real.sqrt_nonneg _) hmax
  have hsum := sum_le_sum (s := s) fun i hi => u.small i (mem_filter.mp hi).2
  rw [← sum_mul,← mul_sum] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs hk) he).trans_eq (by ring))

theorem upper_bound (hk : 0 ≤ K) (hb : 0 < b) (hB : 0 ≤ B) (ht : 0 ≤ t) :
    u.upper ≤ 3*K*B*t := by
  let s := univ.filter (fun i => b < u.f i)
  let g := fun i => b/u.f i
  have h (i j) (hij : 9/5*u.f i ≤ u.f j) : 3/2*g j ≤ g i := by
    unfold g
    rw [← mul_div_assoc,div_le_div_iff₀ (u.pos j) (u.pos i)]
    linarith only [mul_le_mul_of_nonneg_left hij hb.le,mul_pos hb (u.pos i)]
  have hsep : Separated s g (3/2) := by
    intro i _ j _ hne
    exact ((u.geom i (mem_univ _) j (mem_univ _) hne).imp (h i j) (h j i)).symm
  have hs := geometric_sum hsep (by norm_num) zero_le_one
    (fun i _ => div_nonneg hb.le (u.pos i).le)
    (fun i hi => (div_le_one (u.pos i)).mpr (mem_filter.mp hi).2.le)
  have hsum := sum_le_sum (s := s) fun i hi => u.large i (mem_filter.mp hi).2
  rw [← mul_sum] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_left hs (show 0 ≤ K*B*t by positivity)).trans_eq (by ring))

theorem upper_zero (h : ∀ i, u.f i ≤ b) : u.upper = 0 := by
  exact sum_eq_zero fun i hi => False.elim ((mem_filter.mp hi).2.not_ge (h i))

end Band

/-- Turn actual dropped-score lists and the group bounds (1) into a band. -/
def of_scores {n : ℕ} (f : Fin n → ℝ) (s dropped : Fin n → Finset ι)
    (v d : Fin n → ι → ℝ) {K₀ K₁ : ℝ}
    (hc : 0 < c) (he : 0 ≤ E) (hB : 0 ≤ B) (ht : 0 ≤ t) (hb : 0 < b)
    (hK₀ : 256*K₀/c^2 ≤ K) (hK₁ : 2*K₁ ≤ K)
    (hf : ∀ i, 0 < f i) (hgeom : Separated univ f (9/5))
    (hm : ∀ i, ∀ j ∈ s i, c ≤ |v i j|)
    (hop : ∀ i, ∑ j ∈ s i, (d i j)^2 ≤ K₀*f i*E)
    (hd : ∀ i, dropped i ⊆ Trigger (s i) (v i) (d i) (f i) b)
    (hcount : ∀ i, b < f i → ((s i).card:ℝ) ≤ 2*K₁*B*t*(b/f i)) : Band K b t E B where
  n := n
  f := f
  N := fun i => (dropped i).card
  pos := hf
  nn := fun _ => Nat.cast_nonneg _
  geom := hgeom
  small i hi := (Nat.cast_le.mpr (card_le_card (hd i))).trans
    ((trigger_bound (hf i) hi hc (hm i) (hop i)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₀ (Real.sqrt_nonneg _)) he))
  large i hi := (Nat.cast_le.mpr (card_le_card ((hd i).trans (filter_subset _ _)))).trans
    ((hcount i hi).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₁ hB) ht)
      (div_nonneg hb.le (hf i).le)))

/-- Equation (11). The three disjoint parts represent phase one,
phase two at level one, and phase two above level one. -/
theorem eq11 {p u : ℝ} (A O H : Finset ι) (w : ι → ℝ)
    (hp : 0 < p) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hw : ∀ i ∈ A, 0 ≤ w i) (ho : ∀ i ∈ O, 0 ≤ w i)
    (hold : ∑ i ∈ O, w i ≤ u*p)
    (hgeom : Separated A w (9/5)) (hhigh : ∀ i ∈ H, p ≤ w i) :
    (∑ i ∈ O with w i < u*p, w i) + (∑ i ∈ A with w i < u*p, w i) +
      (∑ i ∈ H with w i < u*p, w i) ≤ 4*u*p := by
  have h₀ := (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun i => w i < u*p) O) (fun i hi _ => ho i hi)).trans hold
  have h₁ : Separated (A.filter (fun i => w i < u*p)) w (9/5) :=
    fun i hi j hj => hgeom i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  have h₂ := geometric_sum h₁ (by norm_num) (show 0 ≤ u*p by positivity)
    (fun i hi => hw i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2.le)
  have h₃ : (∑ i ∈ H with w i < u*p, w i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨h₄,h₅⟩ := mem_filter.mp hi
    exact False.elim (h₅.not_ge ((mul_le_of_le_one_left hp.le hu').trans (hhigh i h₄)))
  linarith only [h₀,h₂,h₃,mul_nonneg hu hp.le]

end Slicing.Manuscript.Assign
