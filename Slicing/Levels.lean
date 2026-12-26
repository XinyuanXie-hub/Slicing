module

public import Slicing.Phase

@[expose] public section

/-! # One coordinate set for all the levels of (31)

The logarithmic estimate is needed only for the specified finite collection
of heights. The input J₀ can include coordinates fixed in earlier steps.
We take the union of the coordinate sets produced at each height, while
keeping the row exclusions separate. -/
noncomputable section
namespace Slicing.RealMove
open Finset Slicing.Frame
variable {n k : ℕ} {x : LogTest n k} {D : Fin n → ℝ} {J₀ : Finset (Fin n)}
  {H : Finset ℝ} {d : ℝ → ℝ} {B Γ N : ℝ}

/-- A simultaneous regularized frame on the free face. The row set may
vary with height. The coordinate set is common to every height. -/
def AtLevels (x : LogTest n k) (D : Fin n → ℝ) (J₀ : Finset (Fin n))
    (H : Finset ℝ) (d : ℝ → ℝ) (B N : ℝ) : Prop :=
  ∃ J₁ : Finset (Fin n), Disjoint J₀ J₁ ∧ (J₁.card:ℝ) ≤ N ∧
    ∀ h ∈ H, ∃ I : Finset (Fin k), (I.card:ℝ) ≤ 671088640*B/h ∧
    ∀ z : Fin n → ℝ, (∀ i ∈ J₀ ∪ J₁, z i = 0) →
      (∑ j ∈ univ \ I, (response x z j)^2 / regular x D j) ≤
        36*d h*h*x.p*sqLen z

theorem AtLevels.mono {N' : ℝ} (f : AtLevels x D J₀ H d B N) (h : N ≤ N') :
    AtLevels x D J₀ H d B N' := by
  obtain ⟨J,hJ,hcard,hf⟩ := f
  exact ⟨J,hJ,hcard.trans h,hf⟩

/-- The input estimate (30), only at the heights used in the proof. -/
def CovarianceAt (x : LogTest n k) (D : Fin n → ℝ) (J₀ : Finset (Fin n))
    (H : Finset ℝ) (B : ℝ) : Prop :=
  ∀ h ∈ H, ∀ S : Cov n,
    feasible (fun i => cutCap J₀ x.cap i / (max 2 h)^2) S →
    logGain x.normal (regular x D) S ≤
      167772160 * B / max 2 h + 4 * max 2 h * x.p * S.trace

private theorem pack_height (hB : 0 ≤ B) (hp : 0 < x.p) (hΓ : 0 < Γ)
    (hcap : x.cap = Γ/x.p^2) (hcov : CovarianceAt x D J₀ H B)
    {h : ℝ} (hh : h ∈ H) (hh' : 1 ≤ h) (hd : 1 ≤ d h) :
    ∃ (J : Finset (Fin n)) (I : Finset (Fin k)), Disjoint J₀ J ∧
      (J.card:ℝ) ≤ 167772160*x.p*B/Γ * (1/d h) ∧
      (I.card:ℝ) ≤ 671088640*B/h ∧
      ∀ z : Fin n → ℝ, (∀ i ∈ J₀ ∪ J, z i = 0) →
        (∑ j ∈ univ \ I, (response x z j)^2 / regular x D j) ≤
          36*d h*h*x.p*sqLen z := by
  let m := max 2 h
  have hh₀ := zero_lt_one.trans_le hh'
  have hd₀ := zero_lt_one.trans_le hd
  have hm : 0 < m := hh₀.trans_le (le_max_right _ _)
  have hc : 0 < x.cap := hcap.symm ▸ div_pos hΓ (sq_pos_of_pos hp)
  have hdiag (i) : 0 ≤ cutCap J₀ x.cap i / m^2 := by
    unfold cutCap
    split <;> positivity
  have hfree (i) (hi : i ∈ univ \ J₀) :
      x.cap / m^2 ≤ cutCap J₀ x.cap i / m^2 := by
    simp [cutCap,(mem_sdiff.mp hi).2]
  obtain ⟨J,I,sub,hJ,hI,hz⟩ := pack_log_on (u := x.normal) (l := d h*m*x.p)
    (ω := 4*m*x.p) (B := 167772160*B/m) (univ \ J₀) hdiag hfree
    (by positivity) (reg_pos x D) (by positivity) (by positivity) (hcov h hh)
  refine ⟨J,I,disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp (sub hj)).2 hi),
    hJ.trans_eq ?_,hI.trans ?_,fun z hz₀ => ?_⟩
  · rw [hcap]
    field_simp
  · rw [← mul_div_assoc, ← mul_assoc]
    norm_num
    exact div_le_div_of_nonneg_left (by positivity) hh₀ (le_max_right _ _)
  have hbound : 4*(4*m*x.p)+2*(d h*m*x.p) ≤ 36*d h*h*x.p := by
    have hm' : m ≤ 2*h := max_le (by linarith) (by linarith)
    have ha := mul_le_mul_of_nonneg_left hm' hd₀.le
    have hb := le_mul_of_one_le_left hm.le hd
    linarith only [mul_le_mul_of_nonneg_right ha hp.le,
      mul_le_mul_of_nonneg_right hb hp.le]
  have hs := hz z (fun i hi => hz₀ i (mem_union_left _ (by simpa using hi)))
    (fun i hi => hz₀ i (mem_union_right _ hi))
  have hterm := mul_le_mul_of_nonneg_right hbound (sqLen_nonneg z)
  exact le_trans (by simpa only [response, sqLen, dotProduct, sq] using hs) hterm

/-- Summing over an arbitrary set of levels. No point, sign or removed
column is reselected once a row level has been chosen. -/
theorem levels_of_covariance (hB : 0 ≤ B) (hp : 0 < x.p) (hΓ : 0 < Γ)
    (hcap : x.cap = Γ/x.p^2) (hcov : CovarianceAt x D J₀ H B)
    (hh : ∀ h ∈ H, 1 ≤ h) (hd : ∀ h ∈ H, 1 ≤ d h) :
    AtLevels x D J₀ H d B (167772160*x.p*B/Γ * ∑ h ∈ H, 1/d h) := by
  induction H using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp⟩
  | @insert a H ha ih =>
    have hin (h) (ht : h ∈ H) := mem_insert_of_mem (b := a) ht
    have hain := mem_insert_self a H
    obtain ⟨J,I,hJ,hc,hI,hz⟩ := pack_height (d := d) hB hp hΓ hcap hcov hain
      (hh a hain) (hd a hain)
    obtain ⟨K,hK,hc',hk⟩ := ih (fun h ht => hcov h (hin h ht))
      (fun h ht => hh h (hin h ht)) (fun h ht => hd h (hin h ht))
    refine ⟨J ∪ K, disjoint_union_right.mpr ⟨hJ,hK⟩,?_,?_⟩
    · rw [sum_insert ha,mul_add]
      have hcard : ((J ∪ K).card:ℝ) ≤ (J.card:ℝ) + K.card := by
        exact_mod_cast card_union_le J K
      exact hcard.trans (add_le_add hc hc')
    intro h ht
    rcases mem_insert.mp ht with rfl | ht
    · refine ⟨I,hI,fun z h₀ => hz z fun i hi => h₀ i ?_⟩
      exact mem_union.mpr ((mem_union.mp hi).imp_right (mem_union_left _))
    · obtain ⟨I',hI',hz'⟩ := hk h ht
      refine ⟨I',hI',fun z h₀ => hz' z fun i hi => h₀ i ?_⟩
      exact mem_union.mpr ((mem_union.mp hi).imp_right (mem_union_right _))

/-- The radial penalty regime of (30) and (31), including initialization. -/
theorem radial_levels {u : Allowance n k} {c t : ℝ}
    (w : Optimum u (radial B u.test.rad c t))
    (hb : 0 ≤ B) (hc : 0 ≤ c) (ht : 0 ≤ t) (hr : 0 < u.test.rad)
    (ha : 0 ≤ u.test.ap) (hp : u.test.ap ≤ u.test.p) (hp' : 0 < u.test.p)
    (hΓ : 0 < Γ) (he : u.test.cap = Γ/u.test.p^2)
    (hcap : u.test.cap ≤ (u.test.rad / 2)^2) (hδ : w.delta ≤ B)
    (hh : ∀ h ∈ H, 1 ≤ h) (hd : ∀ h ∈ H, 1 ≤ d h) :
    AtLevels u.test w.D w.large H d B (167772160*u.test.p*B/Γ * ∑ h ∈ H, 1/d h) := by
  apply levels_of_covariance hb hp' hΓ he _ hh hd
  intro h hh' S hs
  rw [show 167772160*B = 41943040*(4*B) by ring]
  exact radial_covariance w hb hc ht hr ha hp hcap hδ ((hh h hh').trans (le_max_right _ _)) hs

end Slicing.RealMove
