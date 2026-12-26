module

public import Slicing.StripMove
public import Slicing.PackLog

@[expose] public section

/-! # From a radial move to the frame on the smaller face, (30) and (31) -/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.Frame
variable {n k : ℕ} {x : Allowance n k} {B c t m : ℝ}

def cutCap (J : Finset (Fin n)) (d : ℝ) (i : Fin n) := if i ∈ J then 0 else d

theorem radial_covariance (w : Optimum x (radial B x.test.rad c t))
    (hb : 0 ≤ B) (hc : 0 ≤ c) (ht : 0 ≤ t) (hr : 0 < x.test.rad)
    (ha : 0 ≤ x.test.ap) (hp : x.test.ap ≤ x.test.p)
    (hcap : x.test.cap ≤ (x.test.rad / 2)^2)
    (hδ : w.delta ≤ B) (hm : 1 ≤ m) {S : Cov n}
    (hs : feasible (fun i => cutCap w.large x.test.cap i / m^2) S) :
    logGain x.test.normal (regular x.test w.D) S ≤
      41943040 * (4*B) / m + 4*m*x.test.p*S.trace := by
  have nn := radial_nonneg (r := x.test.rad) (t := t) hb hc w.D
  have hd (i) : cutCap w.large x.test.cap i ≤ x.test.cap := by
    unfold cutCap
    split
    · exact x.test.cap_nn
    · exact le_rfl
  have hg : x.gap w.D 0 ≤ 4*B := by
    rw [w.split_delta] at hδ
    linarith only [hδ,nn,hb,mul_nonneg ha (sqLen_nonneg w.D)]
  apply w.gain_at_height hm (ha.trans hp) hg hd hs
  intro hm' v hv
  let r := m/327680
  have hpos : 0 < r := zero_lt_one.trans_le hm'
  have h (i) : r^2 * (v i)^2 ≤ cutCap w.large x.test.cap i := by
    rw [mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hpos)).mp (hv i)
  apply w.strip_gain v hm' ha hp nn hδ (fun i => (h i).trans (hd i))
  intro s hsr
  have hs' (i) : ((s • v) i)^2 ≤ cutCap w.large x.test.cap i := by
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← sq_abs s]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hsr 2)
      (sq_nonneg _)).trans (h i)
  refine radial_free hb hc ht hr w ?_ (fun i => abs_le_of_sq_le_sq
    ((hs' i).trans ((hd i).trans hcap)) (by positivity))
  intro i hi
  have he : ((s • v) i)^2 ≤ 0 := by simpa [cutCap, hi] using hs' i
  exact sq_eq_zero_iff.mp (he.antisymm (sq_nonneg _))

/-- First choose D. For every height and every price increment choose J₁
and Iₕ. Both cardinalities and the operator bound are simultaneous. -/
theorem radial_frame (w : Optimum x (radial B x.test.rad c t))
    (hb : 0 ≤ B) (hc : 0 ≤ c) (ht : 0 ≤ t) (hr : 0 < x.test.rad)
    (ha : 0 ≤ x.test.ap) (hp : x.test.ap ≤ x.test.p)
    (hpos : 0 < x.test.cap) (hcap : x.test.cap ≤ (x.test.rad / 2)^2)
    (hδ : w.delta ≤ B) (hm : 1 ≤ m) {l : ℝ} (hl : 0 < l) :
    ∃ (J : Finset (Fin n)) (I : Finset (Fin k)),
      Disjoint w.large J ∧
      (J.card : ℝ) ≤ 167772160*B*m / (l*x.test.cap) ∧
      (I.card : ℝ) ≤ 671088640*B/m ∧
      ∀ z : Fin n → ℝ, (∀ i ∈ w.large ∪ J, z i = 0) →
        (∑ j ∈ univ \ I, (response x.test z j)^2 / regular x.test w.D j) ≤
          (16*m*x.test.p + 2*l)*sqLen z := by
  have hm0 := zero_lt_one.trans_le hm
  have hpn := ha.trans hp
  have hd (i) : 0 ≤ cutCap w.large x.test.cap i / m^2 := by
    unfold cutCap
    split <;> positivity
  have hf (i) (hi : i ∈ univ \ w.large) :
      x.test.cap / m^2 ≤ cutCap w.large x.test.cap i / m^2 := by
    simp [cutCap, (mem_sdiff.mp hi).2]
  obtain ⟨J,I,sub,hJ,hI,hz⟩ := pack_log_on (u := x.test.normal) (l := l)
    (ω := 4*m*x.test.p) (B := 41943040*(4*B)/m)
    (univ \ w.large) hd hf (by positivity) (reg_pos x.test w.D)
    (by positivity) hl (fun _ h => radial_covariance w hb hc ht hr ha hp hcap hδ hm h)
  refine ⟨J,I,disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp (sub hj)).2 hi),
    hJ.trans_eq ?_,hI.trans_eq (by ring),fun z h₀ => ?_⟩
  · field_simp
    ring
  have hh := hz z (fun i hi => h₀ i (mem_union_left _ (by simpa using hi)))
    (fun i hi => h₀ i (mem_union_right _ hi))
  rw [show (16*m*x.test.p + 2*l) = (4*(4*m*x.test.p)+2*l) by ring]
  simpa only [response, sqLen, dotProduct, sq] using hh

end Slicing.RealMove
