module

public import Slicing.PaperOutgoingSignedSum
public import Slicing.PaperRunMarkPrice

@[expose] public section

/-! # §7. Counting the additional rows of the first determinant -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Slicing.Manuscript.MatrixDrop OrderData Slicing.Manuscript.Assign
variable {N n k : ℕ} {o : OrderData N n k} {D C : ℝ} {j : Fin k}
  (d : Dyadic o)

theorem logRow_nonneg (o : OrderData N n k) (j : Fin k) : 0 ≤ logRow o j :=
  Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (normSq_nn _) o.firstPrice_pos.le))

theorem logRow_le (h : o.Prepared C) (hc : C ≤ L N) (hj : j ∈ o.recent) :
    logRow o j ≤ 15*T N + o.f j := by
  have he : normSq (o.c j)/o.firstPrice = L N ^ 14 * o.d j := by
    have hl := o.lp
    have hp := o.pp
    simp only [normSq,dotProduct,firstPrice,OrderData.d,sq]
    field_simp
  have hf := o.f_pos hj
  have hl := o.lp
  have hd := (h.row j hj).trans (mul_le_mul_of_nonneg_right hc hf.le)
  have hu : 1+L N ^ 14 * o.d j ≤ L N ^ 15 * (1+o.f j) := by
    rw [mul_add,mul_one,pow_succ (L N) 14,mul_assoc]
    exact add_le_add ((one_le_pow₀ o.hl).trans (le_mul_of_one_le_right (by positivity) o.hl))
      (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [logRow,he]
  have hh := o.d_nn j
  refine (Real.log_le_log (by positivity) hu).trans ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  exact add_le_add le_rfl ((Real.log_le_sub_one_of_pos (by positivity : 0 < 1+o.f j)).trans_eq
    (by ring))

def totalWeight (j : Fin k) :=
  ∑ i ∈ range (d.last+1), if j ∈ d.extra i then 1/d.multiplier i else 0

theorem totalWeight_nn (j : Fin k) : 0 ≤ d.totalWeight j := by
  apply sum_nonneg
  intro i _
  split
  · exact (one_div_pos.mpr (d.pos _)).le
  exact le_rfl

theorem split_weight (j : Fin k) :
    d.totalWeight j =
      (∑ i ∈ range (d.r+1), if j ∈ d.extra (i+1) then 1/F (d.r-i) else 0) +
      (∑ i ∈ o.scales, if j ∈ d.extra (d.r+2+i) then F i else 0) := by
  rw [totalWeight,show d.last+1 = (d.r+2)+o.scales.card by unfold last; omega,
    sum_range_add,sum_range_succ' _ (d.r+1)]
  have h₀ : j ∉ d.extra 0 := by simp [extra,cumulative]
  rw [ite_eq_right h₀,add_zero,show range o.scales.card = o.scales by simp [scales]]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i _ => ?_)
  · rw [multiplier,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [show d.r+2+i = d.r+1+i+1 by omega,multiplier,
    ite_eq_right (show ¬d.r+1+i ≤ d.r by omega),Nat.add_sub_cancel_left,one_div_one_div]

theorem early_weight (hj : j ∈ o.recent) :
    (∑ i ∈ range (d.r+1), if j ∈ d.extra (i+1) then 1/F (d.r-i) else 0) ≤
      2*max 1 (o.a/o.q j) := by
  let S := (range (d.r+1)).filter fun i => j ∈ d.extra (i+1)
  let g := fun i => 1/F (d.r-i)
  have hs : Separated S g 2 := by
    intro i hi l hl hne
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hl' := mem_range.mp (mem_filter.mp hl).1
    rcases lt_or_gt_of_ne hne with h|h
    · right
      unfold g
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (F_pos _) (F_pos _)]
      linarith only [F_lt_index (show d.r-l < d.r-i by omega)]
    left
    unfold g
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (F_pos _) (F_pos _)]
    linarith only [F_lt_index (show d.r-i < d.r-l by omega)]
  have hb (i) (hi : i ∈ S) : g i ≤ max 1 (o.a/o.q j) := by
    obtain ⟨hr,hj'⟩ := mem_filter.mp hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hr)
    have hc := (mem_sdiff.mp hj').1
    rw [cumulative,ite_eq_left hi'] at hc
    have hle := (mem_filter.mp hc).2
    rcases le_total 1 (o.q j/o.a) with h|h
    · rw [min_eq_left h] at hle
      exact ((one_div_le_one_div_of_le zero_lt_one hle).trans (by norm_num : (1:ℝ)/1 ≤ 1)).trans
        (le_max_left _ _)
    rw [min_eq_right h] at hle
    refine le_trans ?_ (le_max_right _ _)
    simpa [one_div,g] using one_div_le_one_div_of_le (div_pos (o.q_pos hj) o.ap) hle
  rw [← sum_filter]
  exact (geometric_sum hs (by norm_num) (zero_le_one.trans (le_max_left _ _))
    (fun i _ => (one_div_pos.mpr (F_pos _)).le) hb).trans_eq (by ring)

theorem totalWeight_heavy (hj : j ∈ o.heavy) :
    d.totalWeight j ≤ 4*max 1 (o.a/o.q j) := by
  rw [d.split_weight]
  have he := d.early_weight (mem_filter.mp (mem_filter.mp hj).1).1
  rw [← sum_filter (s:=o.scales)]
  have hs := F_sum (o.scales.filter fun i => j ∈ d.extra (d.r+2+i)) zero_le_one
    (fun i _ => F_le_one i)
  linarith only [he,hs,le_max_left (1:ℝ) (o.a/o.q j)]

theorem totalWeight_light (hj : j ∉ o.heavy) : d.totalWeight j ≤ 4*T N*o.d j := by
  rw [d.split_weight]
  have he (i) (hi : i ∈ range (d.r+1)) : j ∉ d.extra (i+1) := by
    intro hm
    have hh := (mem_sdiff.mp hm).1
    rw [cumulative,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))] at hh
    exact hj (mem_filter.mp hh).1
  rw [sum_eq_zero (s:=range (d.r+1)) (fun i hi => ite_eq_right (he i hi)),zero_add,← sum_filter]
  refine le_trans ?_ (o.extra_sum j)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (F_pos _).le)
  intro i hi
  obtain ⟨hi,hj'⟩ := mem_filter.mp hi
  rw [extra,ite_eq_right (show ¬d.r+2+i < d.r+2 by omega),Nat.add_sub_cancel_left,
    show d.r+2+i = d.r+1+i+1 by omega,cumulative,ite_eq_right (by omega : ¬ d.r+1+i ≤ d.r),
    Nat.add_sub_cancel_left] at hj'
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hj'
  obtain ⟨hm,hf⟩ := mem_filter.mp ((mem_union.mp hb).resolve_left hj)
  exact mem_filter.mpr ⟨hi,le_of_not_gt fun h =>
    hn (o.mem_firstRows.mpr ⟨(mem_sdiff.mp hm).1,h⟩),hf⟩

theorem mass_eq (D : ℝ) :
    d.rowMass D = o.p/eta N D^2 * (∑ j ∈ o.Bplus, logRow o j * d.totalWeight j) := by
  have he (i) (hi : i ∈ range (d.last+1)) : d.extra i ⊆ o.Bplus := by
    have hx := (monotone_nat_of_le_succ d.cumulative_mono) (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [d.cumulative_last] at hx
    exact sdiff_subset.trans hx
  simp only [rowMass,totalWeight,Finset.mul_sum]
  rw [sum_comm (s:=o.Bplus)]
  apply sum_congr rfl
  intro i hi
  conv_lhs => rw [← inter_eq_right.mpr (he i hi),← filter_mem_eq_inter,sum_filter,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  split
  · rw [height,div_div_eq_mul_div]; ring
  · ring

theorem row_le (h : o.Prepared C) (hc : C ≤ L N)
    (ha : 1/L N ≤ o.a) (ha' : o.a ≤ 1/T N) (hj : j ∈ o.Bplus) :
    logRow o j * d.totalWeight j ≤
      64*(L N*(o.q j + (if j ∈ o.Alow then o.d j else 0)) +
        T N*(if j ∈ o.heavy then max 1 (o.a/o.q j) else 0)) := by
  have hr := (mem_filter.mp hj).1
  have hl := o.lp
  have ht := o.tp
  have hq := o.q_pos hr
  have hf := o.f_pos hr
  have hlog := logRow_le h hc hr
  by_cases hh : j ∈ o.heavy
  · have hb := (mem_filter.mp hh).1
    have hn : j ∉ o.Alow := fun hx => (mem_sdiff.mp hx).2 hb
    rw [ite_eq_left hh,ite_eq_right hn,add_zero]
    have hf' : o.f j ≤ L N*o.q j := by
      have hx := (mul_le_mul_of_nonneg_right ha hf.le).trans (o.af_le_q j)
      rwa [one_div,inv_mul_le_iff₀ hl] at hx
    have hv : o.f j*max 1 (o.a/o.q j) ≤ o.f j + 1 := by
      rw [mul_max_of_nonneg _ _ hf.le,mul_one,← mul_div_assoc]
      exact max_le (le_add_of_nonneg_right zero_le_one)
        ((div_le_one hq).mpr (by rw [mul_comm];exact o.af_le_q j) |>.trans
          (le_add_of_nonneg_left hf.le))
    have h1 := one_le_mul_of_one_le_of_one_le o.tg (le_max_left (1:ℝ) (o.a/o.q j))
    refine (mul_le_mul hlog (d.totalWeight_heavy hh) (d.totalWeight_nn _)
      (by positivity)).trans ?_
    linarith only [hf',hf,hv,h1]
  rw [ite_eq_right hh,mul_zero,add_zero]
  have h₁ : 15*T N + o.f j ≤ 16*T N := by linarith only [o.nonheavy_f hr hh,o.tg]
  have h₂ : T N ^ 2 * o.d j ≤ L N*(o.q j + (if j ∈ o.Alow then o.d j else 0)) := by
    by_cases hb : j ∈ o.B
    · have hn : j ∉ o.Alow := fun hx => (mem_sdiff.mp hx).2 hb
      rw [ite_eq_right hn,add_zero]
      have hd := ((o.nonheavy_d hb hh).le.trans (o.bStar_mul ha')).trans
        (div_le_self zero_le_one o.tg)
      exact (o.length_le_ω hd).trans (mul_le_mul_of_nonneg_left (o.ω_le_q hb) hl.le)
    rw [ite_eq_left (show j ∈ o.Alow from mem_sdiff.mpr ⟨hj,hb⟩)]
    exact (mul_le_mul_of_nonneg_right o.sq_le_L (o.d_nn _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hq.le) hl.le)
  refine (mul_le_mul (hlog.trans h₁) (d.totalWeight_light hh) (d.totalWeight_nn _)
    (by positivity)).trans ?_
  linarith only [h₂]

theorem rowMass_le (D : ℝ) (h : o.Prepared C) (hc : C ≤ L N)
    (ha : 1/L N ≤ o.a) (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N) :
    d.rowMass D ≤ o.p/eta N D^2 * (64*(L N*(o.Q + o.Dlow) + T N*o.H)) := by
  have hlo : o.Alow ⊆ o.Bplus := sdiff_subset
  have hhv : o.heavy ⊆ o.Bplus := (filter_subset _ _).trans o.B_subset_Bplus
  rw [d.mass_eq]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg o.pp.le (sq_nonneg _))
  refine (sum_le_sum (s:=o.Bplus) fun j hj => d.row_le h hc ha ha' hj).trans ?_
  simp only [← mul_sum,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hlo,inter_eq_right.mpr hhv]
  have hq : (∑ j ∈ o.Bplus, o.q j) ≤ o.Q :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ hj _ => (o.q_pos hj).le
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hq (o.Alow_sum hm)) o.lp.le) le_rfl)
    (by norm_num : (0:ℝ) ≤ 64)

theorem diagonal_bound (hD : 1 < D) (F₁ : Finset (Fin n)) {t : ℕ} (e : Fin t ↪ Fin F₁.card)
    (h : o.Prepared C) (hc : C ≤ L N) (ha : 1/L N ≤ o.a) (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N) :
    let f := d.beforeFace hD F₁
    let K := univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding)
    f.diagonal - (f.face e).diagonal ≤
      o.Pstar K / eta N D^2 + o.p/eta N D^2 * (64*(L N*(o.Q + o.Dlow) + T N*o.H)) +
      60*(gram f.D₀).trace :=
  (d.diagonal_split hD F₁ e).trans
    (add_le_add (add_le_add le_rfl (d.rowMass_le D h hc ha ha' hm)) le_rfl)

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §7. Equation (36) and the frozen trace in the column count -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Slicing.Manuscript.MatrixDrop OrderData
open Matrix hiding gram J
variable {N n k : ℕ} {o : OrderData N n k} {D C : ℝ} {j : Fin k}

theorem d_sqrt (hb : j ∈ o.B) (hs : ω N (o.d j) < 1) :
    o.d j ≤ L N * o.q j * max (1/L N) (ω N (o.d j)) := by
  have hl := o.lp
  have hq := o.q_pos (mem_filter.mp hb).1
  have hd := o.d_nn j
  have he := o.ω_le_q hb
  rcases le_total (o.d j) (min (Real.sqrt (o.d j/L N)) 1) with h|h
  · have hω : ω N (o.d j) = o.d j := min_eq_left h
    refine (hω.ge.trans he).trans ?_
    calc
      _ = L N * o.q j * (1/L N) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hw : ω N (o.d j) = Real.sqrt (o.d j/L N) := by
    rw [ω,min_eq_right h] at hs ⊢
    exact min_eq_left (le_of_not_gt (fun hh => by rw [min_eq_right hh.le] at hs; exact hs.false))
  have hw' : 0 ≤ ω N (o.d j) := hw.symm ▸ Real.sqrt_nonneg _
  calc
    _ = L N * (ω N (o.d j) * ω N (o.d j)) := by
      rw [hw,Real.mul_self_sqrt (div_nonneg hd hl.le)]
      field_simp
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul he (le_max_right _ _) hw' hq.le) hl.le

theorem d_scaled (h : o.Prepared C) (ha : 1/L N ≤ o.a) (ha' : o.a ≤ 1/T N)
    (hb : j ∈ o.B) (D : ℝ) :
    eta N D^2 * o.d j ≤ max 1 C * (L N * o.q j) * o.uSq D j := by
  have hl := o.lp
  have hr := (mem_filter.mp hb).1
  have hq := o.q_pos hr
  have hf := o.f_pos hr
  have hu : L N * o.q j ≤ max 1 C * (L N * o.q j) :=
    le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  by_cases hm : j ∈ o.middle
  · rw [o.uSq_middle D hm,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((o.d_le_q hm).trans ?_) (sq_nonneg _)
    calc
      _ = L N * o.q j * (1/L N) := by field_simp
      _ ≤ _ := mul_le_mul hu ha (by positivity) (by positivity)
  by_cases hh : j ∈ o.heavy
  · rw [o.uSq_heavy D hh,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rcases le_or_gt 1 (o.q j) with hv|hv
    · rw [min_eq_right hv]
      have hf' : o.f j ≤ L N*o.q j := by
        have hx := (mul_le_mul_of_nonneg_right ha hf.le).trans (o.af_le_q j)
        rwa [one_div,inv_mul_le_iff₀ hl] at hx
      exact ((h.row j hr).trans (mul_le_mul (le_max_right _ _) hf' hf.le
        (by positivity))).trans (le_mul_of_one_le_right (by positivity) (le_max_right _ _))
    rw [min_eq_left hv.le]
    have hw := o.ω_le_q hb
    exact (d_sqrt hb (hw.trans_lt hv)).trans (mul_le_mul hu
      (max_le_max le_rfl hw) (le_max_of_le_left (by positivity)) (by positivity))
  have h₁ : ω N (o.d j) < 1 := by
    exact (min_le_left _ _).trans_lt ((o.nonheavy_d hb hh).trans_le
      ((o.bStar_mul ha').trans (div_le_self zero_le_one o.tg)))
  rw [o.uSq_rest D (mem_sdiff.mpr ⟨hb,fun h => (mem_union.mp h).elim hh hm⟩),mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((d_sqrt hb h₁).trans
    (mul_le_mul_of_nonneg_right hu (le_max_of_le_left (by positivity)))) (sq_nonneg _)

theorem norm_raw (h : o.Prepared C) (ha : 1/L N ≤ o.a) (ha' : o.a ≤ 1/T N)
    (hD : 1 < D) (hj : j ∈ o.recent) :
    normSq (o.c j)/o.uSq D j ≤ (o.p/eta N D^2) *
      (max 1 C * (L N*o.q j) + L N*(if j ∈ o.B then 0 else o.d j)) := by
  have hp := o.pp
  have hl := o.lp
  have hq := o.q_pos hj
  have he := eta_pos (LiftEnergy.T_strict o) hD
  have hn : normSq (o.c j) = o.p*o.d j := by
    simp only [normSq,dotProduct,OrderData.d,sq]
    field_simp
  rw [hn]
  by_cases hb : j ∈ o.B
  · rw [ite_eq_left hb,mul_zero,add_zero,div_mul_eq_mul_div,
      div_le_div_iff₀ (LiftEnergy.scale_pos o hD _) (sq_pos_of_pos he)]
    exact (le_of_eq (by ring : o.p*o.d j*eta N D^2 = o.p*(eta N D^2*o.d j))).trans
      ((mul_le_mul_of_nonneg_left (d_scaled h ha ha' hb D) hp.le).trans_eq (by ring))
  rw [ite_eq_right hb,o.uSq_outside D hb,width,div_pow,Real.sq_sqrt hl.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (show 0 ≤ max 1 C * (L N * o.q j) by positivity))
      (by positivity : 0 ≤ o.p/eta N D^2))
  field_simp
  exact le_rfl

theorem raw_trace (d : Dyadic o) (F₁ : Finset (Fin n)) (hD : 1 < D) :
    (gram (d.beforeFace hD F₁).D₀).trace = ∑ j ∈ o.C, normSq (o.c j)/o.uSq D j := by
  change (gram (mask (fun j => atPrice (extend o.c j) (o.uSq D j)) o.C)).trace = _
  rw [mask_sum,trace_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [trace_vecMulVec]
  change normSq (atPrice (extend o.c j) (o.uSq D j)) = _
  rw [norm_price _ (LiftEnergy.scale_pos o hD _)]
  simp only [normSq,dotProduct,extend,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    mul_zero,sum_const_zero,add_zero]

theorem raw_trace_le (d : Dyadic o) (F₁ : Finset (Fin n)) (hD : 1 < D)
    (h : o.Prepared C) (ha : 1/L N ≤ o.a) (ha' : o.a ≤ 1/T N) :
    (gram (d.beforeFace hD F₁).D₀).trace ≤ o.p/eta N D^2 * (max 1 C*(L N*o.Q) + L N*o.Dlow) := by
  have hsub : o.C ⊆ o.recent := filter_subset _ _
  rw [d.raw_trace F₁ hD]
  refine (sum_le_sum fun j hj => norm_raw h ha ha' hD (hsub hj)).trans ?_
  simp only [← mul_sum,sum_add_distrib]
  have hx : (∑ j ∈ o.C, if j ∈ o.B then 0 else o.d j) = o.Dlow := by
    rw [Dlow,show o.C \ o.B = o.C.filter (fun j => j ∉ o.B) by ext; simp,sum_filter]
    simp only [ite_not]
  rw [hx]
  have hq : (∑ j ∈ o.C, o.q j) ≤ o.Q := sum_le_sum_of_subset_of_nonneg hsub
    (fun _ hj _ => (o.q_pos hj).le)
  have hl := o.lp
  have hp := o.pp
  gcongr

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §7. The three scaled lists and the cumulative residual caps in (40) -/
noncomputable section
namespace Slicing.Paper.Correction
open Finset Slicing.Manuscript.MatrixDrop OrderData
open Matrix hiding gram J
variable {N n k m b : ℕ} {o : OrderData N n k} {D C : ℝ}

theorem row_outer_le (A : Rows k n) (j : Fin k) :
    (gram A - vecMulVec (A j) (A j)).PosSemidef := by
  have h := gram_part_psd A (univ.erase j)
  rw [gram_sum,← add_sum_erase _ _ (mem_univ j),add_sub_cancel_left]
  exact h

theorem Frozen.row_cap (f : Frozen k m n b) (i : ℕ) (j : Fin k) :
    energy (f.base i) (f.A i j) ≤ f.ρ := by
  apply feature_cap (f.base_psd i) _ f.hρ
  rw [base,frozenBase,add_sub_right_comm,← smul_sub]
  exact ((row_outer_le (f.A i) j).smul (inv_nonneg.mpr f.hρ.le)).add
    ((gram_psd _).smul (sq_nonneg _))

theorem Frozen.trace_raw (f : Frozen k m n b) {H : Mat n} (hh : H.PosSemidef) :
    (∑ j, energy H (f.D j)) ≤ (gram f.D₀).trace := by
  rw [gram_sum,trace_sum]
  refine sum_le_sum fun j _ => (energy_le hh _).trans ?_
  rw [trace_vecMulVec,show f.D j = f.D₀ j ∘ f.incl by
    funext i; exact mul_embedding _ _ _ _]
  exact norm_restrict _ _

theorem Frozen.scaled_total (f : Frozen k m n b) :
    f.rawStage.trace / (1/2:ℝ)^2 + (f.scaledStage 0).trace / (1/2:ℝ)^2 +
      (f.scaledStage b).trace / (1/2:ℝ)^2 ≤ 12*(gram f.D₀).trace := by
  have h₀ : f.rawStage.trace ≤ (gram f.D₀).trace := f.trace_raw PosSemidef.zero
  have hs (i) : (f.scaledStage i).trace ≤ (gram f.D₀).trace := f.trace_raw (f.base_psd i)
  norm_num
  linarith only [h₀,hs 0,hs b]

namespace Dyadic
variable (d : Dyadic o) (F₁ : Finset (Fin n)) (hD : 1 < D)

theorem row_trace (i : ℕ) (hi : i ≤ d.last) :
    let f := d.beforeFace hD F₁
    (f.rowStage i).trace ≤ (o.Bplus.card:ℝ)*o.firstPrice := by
  intro f
  have hs : d.cumulative i ⊆ o.Bplus := d.cumulative_last ▸
    (monotone_nat_of_le_succ d.cumulative_mono hi)
  have hz (j) (hj : j ∉ o.Bplus) : f.A i j = 0 := by
    funext r
    change mask (d.paddedChain hD univ).A (d.cumulative i) j _ = 0
    simp [mask,mt (@hs j) hj]
  change (∑ j, energy (f.base i) (f.A i j)) ≤ _
  rw [← sum_subset (subset_univ o.Bplus) (fun j _ hj => by simp [hz j hj,energy])]
  exact (sum_le_sum (s:=o.Bplus) fun j _ => f.row_cap i j).trans_eq
    (by rw [sum_const,nsmul_eq_mul];rfl)

theorem card_plus (o : OrderData N n k) (ha : 1/L N ≤ o.a) (hm : o.M ≤ T N) :
    (o.Bplus.card:ℝ) ≤ L N^3*o.Q := by
  have hl := o.lp
  have ht := o.tp
  have hf : 1/L N^2 ≤ o.fend := by
    refine le_trans ?_ o.fend_lower
    apply one_div_le_one_div_of_le (by have := o.mp; positivity)
    rw [mul_right_comm,sq]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hm ht.le).trans (by rw [← sq];exact o.sq_le_L)) hl.le
  have hq (j) (hj : j ∈ o.Bplus) : 1 ≤ L N^3*o.q j := by
    have h₁ := (mul_le_mul ha (hf.trans (mem_filter.mp hj).2) (by positivity) o.ap.le).trans
      (o.af_le_q j)
    exact (le_of_eq (by field_simp : (1:ℝ) = L N^3*(1/L N*(1/L N^2)))).trans
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have he := sum_le_sum hq
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at he
  exact he.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ hj _ => (o.q_pos hj).le)) (by positivity))

theorem residual_total (ha : 1/L N ≤ o.a) (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N) :
    let f := d.beforeFace hD F₁
    let u := eta N D / L N^2
    (∑ i ∈ range (d.last+1), (f.rowStage i).trace/u^2) ≤
      11*(o.p/eta N D^2) * (L N*o.Q) := by
  intro f u
  have hp := o.pp
  have he := eta_pos (LiftEnergy.T_strict o) hD
  have hl := o.lp
  have hq := o.Q_nn
  have hr := o.firstPrice_pos
  refine (sum_le_sum (s:=range (d.last+1)) fun i hi =>
    div_le_div_of_nonneg_right (d.row_trace F₁ hD i (Nat.le_of_lt_succ (mem_range.mp hi)))
      (sq_nonneg u)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have ht := d.count (ha'.trans (div_le_self zero_le_one o.tg)) hm
  have h₁ := ht.trans (mul_le_mul_of_nonneg_left
    ((le_self_pow₀ o.tg (by decide : (2:ℕ) ≠ 0)).trans o.sq_le_L) (by norm_num))
  refine (mul_le_mul h₁ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (card_plus o ha hm) hr.le) (sq_nonneg u)) (by positivity) (by positivity)).trans ?_
  unfold u firstPrice
  field_simp
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ o.hl)

theorem potential_drop {t : ℕ} (e : Fin t ↪ Fin F₁.card)
    (h : o.Prepared C) (hc : C ≤ L N) (ha : 1/L N ≤ o.a) (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N) :
    let f := d.beforeFace hD F₁
    let K := univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding)
    let u := eta N D/L N^2
    f.potential u - (f.face e).potential u ≤
      o.Pstar K/eta N D^2 + o.p/eta N D^2 *
        (64*(L N*(o.Q+o.Dlow) + T N*o.H) + 11*(L N*o.Q) +
          72*(max 1 C*(L N*o.Q)+L N*o.Dlow)) := by
  intro f K u
  have hd := d.diagonal_bound hD F₁ e h hc ha ha' hm
  have hr := d.raw_trace_le F₁ hD h ha ha'
  have hs := d.residual_total F₁ hD ha ha' hm
  have h₀ : (f.face e).diagonal ≤ (f.face e).potential u := by
    unfold Frozen.potential Frozen.testPotential
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right
        (div_nonneg (f.face e).rawStage.trace_nn (sq_nonneg _)))
        (div_nonneg ((f.face e).scaledStage 0).trace_nn (sq_nonneg _)))
      (div_nonneg ((f.face e).scaledStage d.last).trace_nn (sq_nonneg _)))
      (sum_nonneg fun i _ => div_nonneg ((f.face e).rowStage i).trace_nn (sq_nonneg _))
  refine (sub_le_sub_left h₀ (f.potential u)).trans ?_
  rw [Frozen.potential,Frozen.testPotential]
  dsimp only at hd hs
  linarith only [hd,hr,hs,f.scaled_total]

end Dyadic
end Slicing.Paper.Correction
end
end

@[expose] public section

/-! # §7. A decomposition of each insertion into its priced copies

The copy set is exactly the one defining Jstar. In particular central
copies of the same row at successive stages are distinct summands. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Slicing.Manuscript.MatrixDrop OrderData ColumnTest
open Matrix hiding gram J
open scoped Classical
variable {N n k t : ℕ} {o : OrderData N n k} {D : ℝ}
  (d : Dyadic o) (hD : 1 < D) (F₁ : Finset (Fin n)) (final : Bool)

def localRow (F₁ : Finset (Fin n)) (x : Fin n → ℝ) :=
  x ∘ (F₁.orderEmbOfFin rfl).toEmbedding

def modRows (o : OrderData N n k) (F₁ : Finset (Fin n)) (r : ℕ) : Rows k F₁.card :=
  Matrix.of (fun j => if moderateAt o j r then localRow F₁ (atPrice (o.c j) (o.p*o.a)) else 0)

def copyRow (o : OrderData N n k) (F₁ : Finset (Fin n)) (c : StageCopy k) :=
  localRow F₁ (atPrice (o.c c.2.2) (o.copyPrice c))

def hasCopy (o : OrderData N n k) (final : Bool) (r : ℕ) (b : Bool) (j : Fin k) :=
  j ∈ o.recent ∧ if b then o.extraAt final j r else o.centralAt j r

def copyRows (o : OrderData N n k) (F₁ : Finset (Fin n)) (final : Bool)
    (r : ℕ) (b : Bool) : Rows k F₁.card :=
  Matrix.of (fun j => if hasCopy o final r b j then copyRow o F₁ (r,b,j) else 0)

def allCopies (o : OrderData N n k) (F₁ : Finset (Fin n)) (final : Bool) (r : ℕ) :=
  ∑ c ∈ o.stageRows final r, vecMulVec (copyRow o F₁ c) (copyRow o F₁ c)

theorem feature_gram (a : Fin 2) (r : ℕ) :
    gram ((d.chains hD F₁ final a).feature r) =
      gram (modRows o F₁ r) +
        (gram (copyRows o F₁ final r false) + gram (copyRows o F₁ final r true)) := by
  simp only [gram_sum]
  rw [Fin.sum_univ_add,Fin.sum_univ_add]
  have hm (j : Fin k) : (d.chains hD F₁ final a).feature r (Fin.castAdd (k+k) j) =
      modRows o F₁ r j := by
    funext i
    simp only [chains,submatrix_apply,insertionRows,of_apply,id_eq,Fin.append_left,modRows]
    split <;> rfl
  have hc (j : Fin k) : (d.chains hD F₁ final a).feature r
      (Fin.natAdd k (Fin.castAdd k j)) = copyRows o F₁ final r false j := by
    funext i
    simp only [chains,submatrix_apply,insertionRows,of_apply,id_eq,Fin.append_right,
      Fin.append_left,copyRows,hasCopy,Bool.false_eq_true,ite_false]
    split <;> rfl
  have hx (j : Fin k) : (d.chains hD F₁ final a).feature r
      (Fin.natAdd k (Fin.natAdd k j)) = copyRows o F₁ final r true j := by
    funext i
    simp only [chains,submatrix_apply,insertionRows,of_apply,id_eq,Fin.append_right,
      copyRows,hasCopy,ite_true]
    by_cases h : o.extraAt final j r
    · rw [ite_eq_left h,ite_eq_left ⟨(o.mem_extraRows.mp h.2.1).2.1,h⟩]
      rfl
    rw [ite_eq_right h,ite_eq_right (fun hh => h hh.2)]
    rfl
  simp only [hm,hc,hx]

theorem allCopies_step (o : OrderData N n k) (F₁ : Finset (Fin n)) (final : Bool)
    (r : ℕ) (hr : r+1 ∈ o.stages) :
    allCopies o F₁ final (r+1) = allCopies o F₁ final r +
      (gram (copyRows o F₁ final (r+1) false) + gram (copyRows o F₁ final (r+1) true)) := by
  let V := fun c => vecMulVec (copyRow o F₁ c) (copyRow o F₁ c)
  have h (c : StageCopy k) :
      c ∈ o.stageRows final (r+1) \ o.stageRows final r ↔
        c ∈ ((univ.filter (hasCopy o final (r+1) false)).image
          (fun j => (r+1,false,j))) ∪ ((univ.filter (hasCopy o final (r+1) true)).image
          (fun j => (r+1,true,j))) := by
    rcases c with ⟨s,b,j⟩
    by_cases hs : s = r+1
    · subst s; cases b <;> simp [o.stageRows_new,hr,hasCopy]
    cases b <;> simp [o.stageRows_new,hs,Ne.symm hs]
  have hv (b : Bool) : (∑ c ∈ ((univ.filter (hasCopy o final (r+1) b)).image
      (fun j => (r+1,b,j))), V c) = gram (copyRows o F₁ final (r+1) b) := by
    rw [sum_image (by intro i _ j _ hh; exact (Prod.mk.inj (Prod.mk.inj hh).2).2),sum_filter,gram_sum]
    refine sum_congr rfl fun j _ => ?_
    ext a z
    by_cases hh : hasCopy o final (r+1) b j <;> simp [V,copyRows,hh,vecMulVec_apply]
  have hd : Disjoint ((univ.filter (hasCopy o final (r+1) false)).image
      (fun j => (r+1,false,j))) ((univ.filter (hasCopy o final (r+1) true)).image
      (fun j => (r+1,true,j))) := by
    simp [disjoint_left]
  change ∑ c ∈ o.stageRows final (r+1), V c = _
  rw [← sum_sdiff (o.stageRows_mono final (Nat.le_succ r)),Finset.ext h,sum_union hd,
    hv,hv,add_comm]
  rfl

theorem copies_zero (o : OrderData N n k) (F₁ : Finset (Fin n)) (final b : Bool) :
    copyRows o F₁ final 0 b = 0 := by
  ext j i
  have hz : ¬hasCopy o final 0 b j := by
    cases b <;> simp [hasCopy,centralAt,extraAt,intermediate,terminalStage]
  simp [copyRows,hz]

theorem feature_zero (a : Fin 2) :
    gram ((d.chains hD F₁ final a).feature 0) = gram (modRows o F₁ 0) := by
  rw [d.feature_gram]
  simp [copies_zero,gram]

theorem allCopies_psd (o : OrderData N n k) (F₁ : Finset (Fin n)) (final : Bool) (r : ℕ) :
    (allCopies o F₁ final r).PosSemidef :=
  posSemidef_sum _ (fun _ _ => psd_self _)

theorem first_base (r : ℕ) (hr : r ≤ o.terminalStage) :
    (d.chains hD F₁ final 0).base (r+1) =
      allCopies o F₁ final r + ∑ s ∈ range (r+1), gram (modRows o F₁ s) := by
  induction r with
  | zero =>
    rw [Insertions.base,Insertions.base,d.chains_zero,d.feature_zero]
    simp [allCopies,o.stageRows_initial]
  | succ r ih =>
    rw [Insertions.base,ih (Nat.le_of_succ_le hr),d.feature_gram,
      allCopies_step o F₁ final r (mem_Icc.mpr ⟨Nat.succ_pos _,hr⟩),sum_range_succ _ (r+1)]
    abel

theorem saved_copies (o : OrderData N n k) (F₁ : Finset (Fin n)) (final : Bool) (r : ℕ)
    (e : Fin t ↪ Fin F₁.card) :
    J (allCopies o F₁ final r) - J ((allCopies o F₁ final r).submatrix e e) ≤
      deltaJ (o.Csr final r) (univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding)) := by
  have hh : allCopies o F₁ final r =
      ∑ j : o.stageRows final r, vecMulVec (copyRow o F₁ j) (copyRow o F₁ j) :=
    ((o.stageRows final r).sum_attach (fun c =>
      vecMulVec (copyRow o F₁ c) (copyRow o F₁ c))).symm
  rw [hh]
  exact face_delta (o.Csr final r) (F₁.orderEmbOfFin rfl).toEmbedding e

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §7. Terms D⁰ and J⁰ in the insertion count -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Slicing.Manuscript.MatrixDrop OrderData ColumnTest
open Matrix hiding gram J
open scoped Classical
variable {N n k t : ℕ} {o : OrderData N n k} {D : ℝ}
  (d : Dyadic o) (hD : 1 < D) (F₁ : Finset (Fin n)) (final : Bool)

theorem moderate_norm (o : OrderData N n k) (F₁ : Finset (Fin n)) (r : ℕ) (j : Fin k) :
    normSq (modRows o F₁ r j) ≤ o.d j/o.a := by
  have hs : modRows o F₁ r j = if moderateAt o j r then
      localRow F₁ (atPrice (o.c j) (o.p*o.a)) else 0 := rfl
  rw [hs]
  split
  · have hp := o.pp
    have ha := o.ap
    refine (norm_restrict _ _).trans_eq ?_
    rw [norm_price _ (mul_pos hp ha)]
    simp only [OrderData.d,normSq,dotProduct,sq]
    field_simp
  simpa [normSq] using div_nonneg (o.d_nn j) o.ap.le

theorem moderate_off (o : OrderData N n k) (F₁ : Finset (Fin n)) {r : ℕ} {j : Fin k}
    (hj : ¬moderateAt o j r) : normSq (modRows o F₁ r j) = 0 := by
  have hz : modRows o F₁ r j = 0 := by ext i; simp [modRows,hj]
  simp [hz,normSq]

theorem moderate_first (o : OrderData N n k) (F₁ : Finset (Fin n)) :
    (∑ j, normSq (modRows o F₁ 0 j)) ≤ (o.D0+o.Dlow)/o.a := by
  let H := (o.B \ o.heavy).filter (fun j => o.a ≤ o.f j)
  let I := o.C \ o.B
  have hd : Disjoint H I := by
    exact disjoint_left.mpr fun _ hj hi =>
      (mem_sdiff.mp hi).2 (mem_sdiff.mp (mem_filter.mp hj).1).1
  change _ ≤ ((∑ j ∈ H, o.d j)+(∑ j ∈ I, o.d j))/o.a
  rw [← sum_union hd,Finset.sum_div]
  rw [← sum_subset (subset_univ (H ∪ I)) (f:=fun j => normSq (modRows o F₁ 0 j)) ?_]
  · exact sum_le_sum fun j _ => moderate_norm o F₁ _ j
  intro j _ hj
  apply moderate_off
  rw [moderate_zero]
  exact fun hh => hj (mem_union.mpr (hh.symm.imp_left fun h => mem_filter.mpr h.symm))

theorem moderate_J (o : OrderData N n k) (F₁ : Finset (Fin n)) (r : ℕ) :
    J (gram (modRows o F₁ r)) ≤ (o.J0 + o.Dlow)/o.a := by
  let H := o.B.filter (fun j => o.a ≤ o.f j)
  let I := o.C \ o.B
  have hd : Disjoint H I := disjoint_left.mpr fun _ hj hi =>
    (mem_sdiff.mp hi).2 (mem_filter.mp hj).1
  have hi := insert_rows PosSemidef.zero (modRows o F₁ r)
  rw [zero_add,zeroJ,sub_zero] at hi
  refine hi.trans ?_
  have hZ (j) (_ : j ∈ univ) (hj : j ∉ H ∪ I) :
      Real.log (1+normSq (modRows o F₁ r j)) = 0 := by
    have hx : ¬moderateAt o j r := by
      intro hm
      apply hj
      rcases hm.2 with h|⟨ha,h⟩
      · exact mem_union_right _ h
      refine mem_union_left _ (mem_filter.mpr ⟨?_,ha⟩)
      split at h
      · exact (mem_sdiff.mp h).1
      exact h.1
    rw [moderate_off o F₁ hx,add_zero,Real.log_one]
  rw [← sum_subset (subset_univ (H ∪ I)) hZ,sum_union hd,J0,add_div,
    mul_div_cancel_left₀ _ o.ap.ne',Dlow,Finset.sum_div]
  refine add_le_add (sum_le_sum fun j _ => ?_) (sum_le_sum fun j _ => ?_)
  · exact Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (normSq_nn _))
      (add_le_add_right (moderate_norm o F₁ r j) _)
  exact (Real.log_le_sub_one_of_pos
    (add_pos_of_pos_of_nonneg one_pos (normSq_nn _))).trans
      (by simpa only [add_sub_cancel_left] using (moderate_norm o F₁ r j))

theorem first_trace (a : Fin 2) :
    ((d.chains hD F₁ final a).stage 0).trace ≤ (o.D0+o.Dlow)/o.a := by
  let c := d.chains hD F₁ final a
  refine (sum_le_sum (s:=univ) fun j _ => energy_le (c.stage 0).psd ((c.stage 0).rows j)).trans
    (le_trans (le_of_eq ?_) (moderate_first o F₁))
  have eq := congrArg Matrix.trace (d.feature_zero hD F₁ final a)
  rw [gram_sum,trace_sum,gram_sum,trace_sum] at eq
  simp only [trace_vecMulVec] at eq
  exact eq

theorem moderate_total (o : OrderData N n k) (F₁ : Finset (Fin n)) (r : ℕ) :
    J (∑ i ∈ range r, gram (modRows o F₁ i)) ≤ r*((o.J0 + o.Dlow)/o.a) := by
  induction r with
  | zero => simp [zeroJ]
  | succ r ih =>
    rw [sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    exact (det_add (posSemidef_sum _ fun i _ => gram_psd _) (gram_psd _)).trans
      (add_le_add ih (moderate_J o F₁ r))

def chargeValue {n m : ℕ} (u : Stage m n) (r : ℕ) :=
  if r == 0 then u.trace else u.block

def stageDrop {n m : ℕ} (u : Stage m n) (e : Fin t ↪ Fin n) (r : ℕ) :=
  chargeValue u r - chargeValue (stageFace u e) r

theorem stageDrop_le {n m : ℕ} (u : Stage m n) (e : Fin t ↪ Fin n) {r : ℕ} (hr : 0 < r) :
    stageDrop u e r ≤ J u.total - J (u.total.submatrix e e) := by
  have h := principal_le u.psd e
  simp only [stageDrop,chargeValue,beq_iff_eq,hr.ne',ite_false,Stage.block]
  change _ - (J (u.total.submatrix e e) - J (u.base.submatrix e e)) ≤ _
  linarith only [h]

theorem first_drop (e : Fin t ↪ Fin F₁.card) {r : ℕ} (hr : r ∈ o.stages) :
    stageDrop ((d.chains hD F₁ final 0).stage r) e r ≤
      deltaJ (o.Csr final r) (univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding)) +
      ((r:ℝ)+1)*((o.J0 + o.Dlow)/o.a) := by
  have hr' := mem_Icc.mp hr
  refine (stageDrop_le _ _ hr'.1).trans ?_
  let Y := ∑ i ∈ range (r+1), gram (modRows o F₁ i)
  let X := allCopies o F₁ final r
  have hx : X.PosSemidef := allCopies_psd _ _ _ _
  have hy : Y.PosSemidef := posSemidef_sum _ fun i _ => gram_psd _
  have he : ((d.chains hD F₁ final 0).stage r).total = X + Y := d.first_base hD F₁ final r hr'.2
  have hm := moderate_total o F₁ (r+1)
  rw [Nat.cast_succ] at hm
  rw [he]
  have hb : J (X.submatrix e e) ≤ J ((X+Y).submatrix e e) :=
    Slicing.Manuscript.MatrixDrop.mono (hx.submatrix e) (hy.submatrix e)
  refine le_trans ?_ (add_le_add (saved_copies o F₁ final r e) hm)
  change J (X+Y) - _ ≤ J X - J (X.submatrix e e) + J Y
  linarith only [hb,det_add hx hy]

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §7. Summing (38), with the central determinant (39) -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Slicing.Manuscript.MatrixDrop OrderData ColumnTest
open Matrix hiding gram J
variable {N n k t m l : ℕ} {o : OrderData N n k} {D : ℝ}
  (d : Dyadic o) (hD : 1 < D) (F₁ : Finset (Fin n)) (final : Bool)

def packet (c : Insertions n m l) := ColumnTest.total univ (insertTest c)

theorem packet_eq (c : Insertions n m l) (e : Fin t ↪ Fin n) :
    (packet c).pot (Function.Embedding.refl _) - (packet c).pot e =
      ∑ r ∈ range l, stageDrop (c.stage r) e r / c.κ r := by
  simp only [packet,ColumnTest.total,← sum_sub_distrib]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [stageDrop,chargeValue,insertTest,div_eq_mul_inv,sub_mul]
  split <;> rfl

theorem stage_total (o : OrderData N n k) :
    (∑ r ∈ o.stages, ((r:ℝ)+1)*F (r-1)) ≤ 8 := by
  let v := fun r : ℕ => (4*(r:ℝ)+8)*F r
  have hd (r : ℕ) (hr : r ∈ o.stages) : ((r:ℝ)+1)*F (r-1) ≤ v r - v (r+1) := by
    have h : F (r-1) = 2*F r := by
      have he := F_succ (r-1)
      rw [Nat.sub_add_cancel (mem_Icc.mp hr).1] at he
      linarith only [he]
    simp only [v,F_succ,h,Nat.cast_succ]
    exact le_of_eq (by ring)
  have ht : range (o.terminalStage+1) = insert 0 o.stages := by
    ext i
    simp only [mem_range,mem_insert,stages,mem_Icc]
    omega
  have he := sum_range_sub' v (o.terminalStage+1)
  rw [ht,sum_insert (show 0 ∉ o.stages by simp [stages])] at he
  have h₀ : v 0 = 8 := by simp [v,F]
  have h₁ : v 1 = 6 := by norm_num [v,F]
  have hn : 0 ≤ v (o.terminalStage+1) :=
    mul_nonneg (by positivity) (F_pos _).le
  linarith only [he,h₀,h₁,hn,sum_le_sum hd]

theorem stage_pay (o : OrderData N n k) (D : ℝ) {r : ℕ} {X E Y : ℝ}
    (hr : r ∈ o.stages) (he : 0 ≤ E) (h : X ≤ E+((r:ℝ)+1)*(Y/o.a)) :
    X/stageCap o D r ≤
      (2*L N/eta N D^2)*(o.p*o.a*o.stageWeight r*E) +
      (o.p*L N/eta N D^2)*Y*(((r:ℝ)+1)*F (r-1)) := by
  have hp := o.pp
  have hl := o.lp
  have ha := o.ap
  have hf := F_pos (r-1)
  have hs : F (r-1) ≤ 2*o.stageWeight r := by
    have h₀ := F_succ (r-1)
    rw [Nat.sub_add_cancel (mem_Icc.mp hr).1] at h₀
    rw [stageWeight]
    linarith only [h₀,F_anti (min_le_left r o.lastScale)]
  have hn : 0 ≤ stageCap o D r := div_nonneg (sq_nonneg _) (by positivity)
  refine (div_le_div_of_nonneg_right h hn).trans ?_
  rw [stageCap,div_div_eq_mul_div,add_mul,add_div]
  refine add_le_add ?_ (le_of_eq ?_)
  · refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (mul_pos hp hl).le) ha.le) he) (sq_nonneg _)).trans_eq ?_
    ring
  have h₁ : Y/o.a*o.a = Y := div_mul_cancel₀ Y ha.ne'
  conv_rhs => rw [← h₁]
  ring

theorem packet_bound (e : Fin t ↪ Fin F₁.card) (a : Fin 2) (E : ℕ → ℝ)
    (he : ∀ r ∈ o.stages, 0 ≤ E r) {Y : ℝ} (hy : 0 ≤ Y)
    (h : ∀ r ∈ o.stages, stageDrop ((d.chains hD F₁ final a).stage r) e r ≤
      E r + ((r:ℝ)+1)*(Y/o.a)) :
    let p := packet (d.chains hD F₁ final a)
    p.pot (Function.Embedding.refl _) - p.pot e ≤
      (2*L N/eta N D^2) * (∑ r ∈ o.stages, o.p*o.a*o.stageWeight r*E r) +
      (o.p*L N/eta N D^2)*(o.D0 + o.Dlow + 8*Y) := by
  intro p
  have hp := o.pp
  have hl := o.lp
  have ha := o.ap
  have hm : range (o.terminalStage+1) = insert 0 o.stages := by
    ext i
    simp only [mem_range,mem_insert,stages,mem_Icc]
    omega
  let u := (d.chains hD F₁ final a).stage 0
  have h₀ : stageDrop u e 0 / stageCap o D 0 ≤ o.p*L N/eta N D^2*(o.D0+o.Dlow) := by
    have ht : stageDrop u e 0 ≤ u.trace := sub_le_self _ (stageFace u e).trace_nn
    refine (div_le_div_of_nonneg_right (ht.trans (d.first_trace hD F₁ final a))
      (stageCap_pos o hD 0).le).trans_eq ?_
    rw [(stageCap_initial o D).1,div_div_eq_mul_div]
    have hv := div_mul_cancel₀ (o.D0+o.Dlow) ha.ne'
    conv_rhs => rw [← hv]
    ring
  have h₁ := sum_le_sum (s:=o.stages) fun r hr => stage_pay o D hr (he r hr) (h r hr)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h₁
  rw [packet_eq,hm,sum_insert (show 0 ∉ o.stages by simp [stages])]
  refine (add_le_add h₀ h₁).trans ?_
  have hs := mul_le_mul_of_nonneg_left (stage_total o)
    (by positivity : 0 ≤ (o.p*L N/eta N D^2)*Y)
  linarith only [hs]

theorem packet_first (e : Fin t ↪ Fin F₁.card) :
    let p := packet (d.chains hD F₁ final 0)
    let K := univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding)
    p.pot (Function.Embedding.refl _) - p.pot e ≤
      (2*L N/eta N D^2)*o.Jstar final K +
      (o.p*L N/eta N D^2)*(o.D0+o.Dlow+8*(o.J0+o.Dlow)) := by
  intro p K
  exact d.packet_bound hD F₁ final e 0 (fun r => deltaJ (o.Csr final r) K)
    (fun _ _ => deltaJ_nonneg _ _) (add_nonneg o.J0_nn o.Dlow_nn)
    (fun _ hr => d.first_drop hD F₁ final e hr)

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §7. The extra prices on the chain starting at R_end -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Slicing.Manuscript.MatrixDrop OrderData ColumnTest
open scoped Classical
open Matrix hiding gram J
variable {N n k t : ℕ} {o : OrderData N n k} {j : Fin k} {final : Bool}

theorem T_le_L (o : OrderData N n k) : T N ≤ L N :=
  (le_self_pow₀ o.tg (by decide : (2:ℕ) ≠ 0)).trans o.sq_le_L

theorem extra_weight (hj : j ∈ o.extraRows final) : o.p/L N^2 ≤ o.w j := by
  have hl := o.lp
  have hx := o.mem_extraRows.mp hj
  have hy := (one_div_le_one_div_of_le (mul_pos hl o.tp) ((mul_le_mul_of_nonneg_left
    (T_le_L o) hl.le).trans_eq (sq _).symm)).trans hx.2.2.1
  rw [f,div_le_div_iff₀ (pow_pos hl _) o.pp,one_mul] at hy
  exact (div_le_iff₀ (pow_pos hl _)).mpr hy

theorem upper_exp (hj : j ∈ o.extraRows final) (hu : o.upperRange j)
    (hf : o.f j ≤ F t) :
    1/L N ≤ Real.exp (-Real.sqrt (o.qAt j t)) := by
  have hh := o.mem_extraRows.mp hj
  have hpos := o.f_pos hh.2.1
  have h₁ : 1 / o.f j ≤ L N := by
    apply (div_le_iff₀' hpos).mpr
    exact (one_le_pow₀ o.tg).trans ((div_le_iff₀ o.lp).mp hu)
  have h₂ : 1/2 ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₃ : piH (o.f j) ≤ 1 + 2*T N := by
    refine (piH_spec hpos hh.2.2.2).1.trans (add_le_add_right ?_ _)
    rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    exact (Real.log_le_log (one_div_pos.mpr hpos) h₁).trans
      (by change T N ≤ _;linarith only [mul_le_mul_of_nonneg_left h₂ o.tp.le])
  have h₄ : o.Rf j ≤ 2*T N := by
    unfold upperRange at hu
    rw [Rf,piR,ite_eq_left hu]
    apply Real.sqrt_le_iff.mpr
    exact ⟨mul_nonneg (by norm_num) o.tp.le,by linarith only [mul_le_mul_of_nonneg_left h₃ o.tp.le,mul_le_mul_of_nonneg_left o.tg o.tp.le,o.tp]⟩
  have h₅ : Real.sqrt (o.qAt j t) ≤ T N := Real.sqrt_le_iff.mpr
    ⟨o.tp.le,((o.qAt_le hj hf).trans h₄).trans (by linarith only [mul_le_mul_of_nonneg_right o.ht o.tp.le,o.tp])⟩
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr h₅).trans_eq
    (Real.exp_log o.lp))

theorem lower_exp (hj : j ∈ o.extraRows final) :
    1/L N^4 ≤ Real.exp (-4*T N/Real.sqrt (o.sPrime j)) := by
  have hs := Real.one_le_sqrt.mpr (o.sPrime_ge hj)
  have he : 1/L N^4 = Real.exp (-(4*T N)) := by
    rw [Real.exp_neg,show Real.exp (4*T N) = L N ^ 4 from by
      rw [show 4*T N = Real.log (L N^4) by rw [Real.log_pow];norm_num; rfl,
        Real.exp_log (pow_pos o.lp _)],one_div]
  rw [he,Real.exp_le_exp,neg_mul,neg_div,neg_le_neg_iff]
  exact div_le_self (mul_nonneg (by norm_num) o.tp.le) hs

theorem extra_price (hT : T N^300 ≤ L N) (hj : o.extraAt final j t) :
    o.centralPrice ≤ o.copyPrice (t,true,j) := by
  have hr := hj.2.1
  have hf := hj.2.2.1
  have hp := o.pp
  have hl := o.lp
  have ht := o.tp
  have hw := extra_weight hr
  have hw' := o.wp j (o.mem_extraRows.mp hr).2.1
  have hR := o.Rf_ge hr
  have hR' := zero_lt_one.trans_le hR
  change _ ≤ if o.upperRange j then o.upperPrice j t else o.lowerPrice j
  split
  next hu =>
    have hy : 1/L N ≤ o.Rf j/T N := (one_div_le_one_div_of_le ht (T_le_L o)).trans
      (div_le_div_of_nonneg_right hR ht.le)
    calc
      _ ≤ o.p/L N ^ 5 :=
        div_le_div_of_nonneg_left hp.le (by positivity) (pow_le_pow_right₀ o.hl (by decide))
      _ = ((o.p/L N^2)/L N) * (1/L N) * (1/L N) := by field_simp
      _ ≤ _ := mul_le_mul
        (mul_le_mul (div_le_div_of_nonneg_right hw hl.le) hy (by positivity) (by positivity))
        (upper_exp hr hu hf) (by positivity) (by positivity)
  calc
    _ ≤ o.p/L N^8 :=
      div_le_div_of_nonneg_left hp.le (by positivity) (pow_le_pow_right₀ o.hl (by decide))
    _ = (o.p/L N^2 * (1/L N^4)) / (L N*L N) := by field_simp
    _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul hw (lower_exp hr) (by positivity) hw'.le)
      (mul_pos hl hl).le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hT hl.le))

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §7. Reusing the rows at price ϱ in the second chain -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Slicing.Manuscript.MatrixDrop OrderData ColumnTest
open Matrix hiding gram J
open scoped Classical
variable {N n k m t : ℕ} {o : OrderData N n k} {D : ℝ}
  (d : Dyadic o) (hD : 1 < D) (F₁ : Finset (Fin n)) (final : Bool)

theorem trace_gram (A : Mat n) (X : Rows m n) :
    (R A * gram X).trace = ∑ j, energy A (X j) := by
  rw [gram_sum,Finset.mul_sum,trace_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  rfl

theorem second_base (r : ℕ) {j : Fin k} (hj : j ∈ o.Bplus) :
    energy ((d.chains hD F₁ final 1).base r) (unscaled o F₁ j) ≤ o.firstPrice := by
  induction r with
  | zero =>
    let f := d.beforeFace hD F₁
    have he : f.A d.last j = unscaled o F₁ j := by
      funext i
      change mask (d.paddedChain hD univ).A (d.cumulative d.last) j _ = _
      simp [d.padded_A,d.cumulative_last,mask,hj,OrderData.restrict,unscaled]
    rw [Insertions.base,d.chains_one,← he]
    exact f.row_cap _ _
  | succ r ih =>
    rw [Insertions.base]
    exact (anti ((d.chains hD F₁ final 1).base_psd _) (gram_psd _) _).trans ih

theorem local_price (A : Mat F₁.card) (x : Fin n → ℝ) {ρ : ℝ} (hp : 0 < ρ) :
    energy A (localRow F₁ (atPrice x ρ)) = energy A (localRow F₁ x)/ρ := by
  have he : localRow F₁ (atPrice x ρ) = (Real.sqrt ρ)⁻¹ • localRow F₁ x := by
    funext i
    simp only [localRow,Function.comp_apply,Pi.smul_apply,smul_eq_mul,atPrice,div_eq_inv_mul]
  rw [he,energy,energy,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt hp.le,div_eq_inv_mul]

theorem second_scaled (r : ℕ) {j : Fin k} (hj : j ∈ o.Bplus)
    {ρ : ℝ} (hρ : o.centralPrice ≤ ρ) :
    energy ((d.chains hD F₁ final 1).base r) (localRow F₁ (atPrice (o.c j) ρ)) ≤ 1/L N^4 := by
  rw [local_price _ _ _ (o.centralPrice_pos.trans_le hρ)]
  have hl := o.lp
  have hp := o.pp
  refine (div_le_div_of_nonneg_right (d.second_base hD F₁ final r hj)
    (o.centralPrice_pos.trans_le hρ).le).trans
    ((div_le_div_of_nonneg_left o.firstPrice_pos.le o.centralPrice_pos hρ).trans_eq ?_)
  rw [firstPrice,centralPrice]
  field_simp

theorem copy_in (o : OrderData N n k) {b : Bool} {r : ℕ} {final : Bool} {j : Fin k}
    (hpl' : final = true → o.plateau = false) (h : hasCopy o final r b j) : j ∈ o.Bplus := by
  have hj := h.1
  have hv := h.2
  cases b
  · rcases (show o.centralAt j r from hv) with h|h
    · exact mem_filter.mpr ⟨hj,(o.mem_scales.mp (mem_range.mpr
        (Nat.lt_succ_of_le (mem_Icc.mp h.1).2))).trans h.2⟩
    exact h.2
  have hx : o.extraAt final j r := hv
  have hf := (o.mem_extraRows.mp hx.2.1).2.2.1
  have h₁ : ¬o.plateau = true → j ∈ o.Bplus := by
    intro hpl
    refine mem_filter.mpr ⟨hj,le_trans ?_ hf⟩
    rw [fend,ite_eq_right hpl,mul_assoc]
    exact one_div_le_one_div_of_le (mul_pos o.lp o.tp)
      (le_mul_of_one_le_left (mul_pos o.lp o.tp).le o.hm)
  exact h₁ (Bool.eq_false_iff.mp (hpl' (o.mem_extraRows.mp hx.2.1).1))

theorem copy_price (o : OrderData N n k) {b : Bool} {r : ℕ} {final : Bool} {j : Fin k}
    (hT : T N^300 ≤ L N) (h : hasCopy o final r b j) :
    o.centralPrice ≤ o.copyPrice (r,b,j) := by
  cases b
  · exact le_rfl
  exact extra_price hT (show o.extraAt final j r from h.2)

theorem copies_trace (r : ℕ) (b : Bool) (ha : 1/L N ≤ o.a) (hm : o.M ≤ T N)
    (hT : T N^300 ≤ L N) (hpl : final = true → o.plateau = false) :
    (∑ j, energy ((d.chains hD F₁ final 1).base r) (copyRows o F₁ final r b j)) ≤ o.Q := by
  let A := (d.chains hD F₁ final 1).base r
  have hz (j) (hh : ¬hasCopy o final r b j) : energy A (copyRows o F₁ final r b j) = 0 := by
    have hx : copyRows o F₁ final r b j = 0 := by ext i; simp [copyRows,hh]
    simp [hx,energy]
  have hl := o.lp
  rw [← sum_subset (subset_univ o.Bplus)
    (fun j _ hj => hz j (fun h => hj (copy_in o hpl h)))]
  have hh (j) (_ : j ∈ o.Bplus) : energy A (copyRows o F₁ final r b j) ≤ 1/L N^4 := by
    by_cases hv : hasCopy o final r b j
    · have he : copyRows o F₁ final r b j = copyRow o F₁ (r,b,j) := by
        ext i; simp [copyRows,hv]
      rw [he]
      exact d.second_scaled hD F₁ final _ (copy_in _ hpl hv) (copy_price _ hT hv)
    rw [hz j hv]
    positivity
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < L N^4)]
  rw [mul_comm o.Q]
  exact (card_plus o ha hm).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ o.hl (by decide)) o.Q_nn)

theorem moderate_trace (r : ℕ) (ha : 1/L N ≤ o.a) (hm : o.M ≤ T N) :
    (∑ j, energy ((d.chains hD F₁ final 1).base r) (modRows o F₁ r j)) ≤
      o.Q + o.Dlow/o.a := by
  let A := (d.chains hD F₁ final 1).base r
  have hp := o.pp
  have hl := o.lp
  have hh (j) (_ : j ∈ univ) : energy A (modRows o F₁ r j) ≤
      (if j ∈ o.Bplus then 1/L N^4 else 0) +
      (if j ∈ o.C \ o.B then o.d j/o.a else 0) := by
    have hn : 0 ≤ (if j ∈ o.C \ o.B then o.d j/o.a else 0) := by
      split; exact div_nonneg (o.d_nn _) o.ap.le; exact le_rfl
    by_cases hx : moderateAt o j r
    · by_cases hb : j ∈ o.Bplus
      · rw [ite_eq_left hb]
        refine le_add_of_le_of_nonneg ?_ hn
        have he : modRows o F₁ r j = localRow F₁ (atPrice (o.c j) (o.p*o.a)) := by
          ext i; simp [modRows,hx]
        rw [he]
        apply d.second_scaled hD F₁ final _ hb
        rw [centralPrice,div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left
          ((one_div_le_one_div_of_le hl (le_self_pow₀ o.hl (by decide))).trans ha) hp.le
      have hu : j ∈ o.C \ o.B := hx.2.resolve_right fun he => by
        apply hb
        apply o.B_subset_Bplus
        have hv := he.2
        split at hv
        · exact (mem_sdiff.mp hv).1
        exact hv.1
      rw [ite_eq_right hb,ite_eq_left hu,zero_add]
      exact (energy_le ((d.chains hD F₁ final 1).base_psd r) _).trans (moderate_norm o F₁ r j)
    refine (energy_le ((d.chains hD F₁ final 1).base_psd r) _).trans ?_
    rw [moderate_off o F₁ hx]
    exact add_nonneg (by split <;> positivity) hn
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    univ_inter,univ_inter,sum_const,nsmul_eq_mul,← Finset.sum_div]
  refine add_le_add ?_ le_rfl
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < L N^4),mul_comm o.Q]
  exact (card_plus o ha hm).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ o.hl (by decide)) o.Q_nn)

theorem second_drop (e : Fin t ↪ Fin F₁.card) (ha : 1/L N ≤ o.a)
    (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N) (hT : T N^300 ≤ L N)
    (hpl : final = true → o.plateau = false) {r : ℕ} (hr : r ∈ o.stages) :
    stageDrop ((d.chains hD F₁ final 1).stage r) e r ≤
      0 + ((r:ℝ)+1)*((3*o.Q+o.Dlow)/o.a) := by
  let c := d.chains hD F₁ final 1
  let u := c.stage r
  have h₀ : 0 < r := (mem_Icc.mp hr).1
  have hu : stageDrop u e r ≤ u.block := by
    simp only [stageDrop,chargeValue,beq_iff_eq,h₀.ne',ite_false]
    exact sub_le_self _ (stageFace u e).block_nn
  refine (hu.trans (insert_energy (c.base_psd r) (c.feature r))).trans ?_
  rw [← trace_gram,d.feature_gram hD F₁ final 1 r,
    Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,trace_gram,trace_gram,trace_gram]
  refine (add_le_add (d.moderate_trace hD F₁ final r ha hm) (add_le_add
    (d.copies_trace hD F₁ final r false ha hm hT hpl)
    (d.copies_trace hD F₁ final r true ha hm hT hpl))).trans ?_
  rw [zero_add]
  have hq := o.Q_nn
  have hl := o.Dlow_nn
  have hp := o.ap
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_left (Nat.cast_nonneg r)))
  rw [add_div]
  have hq' := le_div_self (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hq)
    hp (ha'.trans (div_le_self zero_le_one o.tg))
  linarith only [hq']

theorem packet_second (e : Fin t ↪ Fin F₁.card) (ha : 1/L N ≤ o.a)
    (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N) (hT : T N^300 ≤ L N)
    (hpl : final = true → o.plateau = false) :
    let p := packet (d.chains hD F₁ final 1)
    p.pot (Function.Embedding.refl _) - p.pot e ≤
      (o.p*L N/eta N D^2)*(o.D0+o.Dlow+8*(3*o.Q+o.Dlow)) := by
  have hq := o.Q_nn
  have hl := o.Dlow_nn
  simpa only [mul_zero,sum_const_zero,zero_add] using
    d.packet_bound hD F₁ final e 1 (fun _ => 0) (fun _ _ => le_rfl)
      (by positivity : 0 ≤ 3*o.Q+o.Dlow)
      (fun _ hr => d.second_drop hD F₁ final e ha ha' hm hT hpl hr)

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §7. The residual test at the two terminal stages -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Slicing.Manuscript.MatrixDrop OrderData ColumnTest
open Matrix hiding gram J
variable {N n k t : ℕ} {o : OrderData N n k} {D : ℝ}
  (d : Dyadic o) (hD : 1 < D) (F₁ : Finset (Fin n)) (final : Bool)

theorem terminal_energy (b : Fin 2) {j : Fin k} (hj : j ∈ o.Bplus) :
    energy ((d.chains hD F₁ final b).base (o.terminalStage+1)) (unscaled o F₁ j)
      ≤ o.centralPrice := by
  let c := d.chains hD F₁ final b
  let v := Fin.natAdd k (Fin.castAdd k j)
  have he : c.feature o.terminalStage v = localRow F₁ (atPrice (o.c j) o.centralPrice) := by
    have hz : o.centralAt j o.terminalStage := Or.inr ⟨rfl,hj⟩
    funext i
    simp only [c,chains,submatrix_apply,insertionRows,of_apply,id_eq,v,Fin.append_right,
      Fin.append_left,ite_eq_left (And.intro (mem_filter.mp hj).1 hz)]
    rfl
  have hu := (c.base_psd o.terminalStage).add (row_outer_le (c.feature o.terminalStage) v)
  rw [← add_sub_assoc,← Insertions.base] at hu
  have hcap := feature_cap (c.base_psd (o.terminalStage+1)) (c.feature o.terminalStage v)
    zero_lt_one (by simpa only [inv_one,one_smul] using hu)
  rw [he,local_price _ _ _ o.centralPrice_pos] at hcap
  exact (div_le_one o.centralPrice_pos).mp hcap

theorem terminal_trace (b : Fin 2) :
    (∑ j, energy ((d.chains hD F₁ final b).base (o.terminalStage+1))
      (terminalRows o F₁ j)) ≤ (o.Bplus.card:ℝ)*o.centralPrice := by
  rw [← sum_subset (subset_univ o.Bplus) ?_]
  · refine (sum_le_sum (s:=o.Bplus) (fun j hj =>
      (show energy ((d.chains hD F₁ final b).base (o.terminalStage+1))
        (terminalRows o F₁ j) ≤ o.centralPrice from ?_))).trans_eq (by rw [sum_const,nsmul_eq_mul])
    rw [show terminalRows o F₁ j = unscaled o F₁ j by ext i; simp [terminalRows,mask,hj]]
    exact d.terminal_energy hD F₁ final b hj
  intro j _ hj
  rw [show terminalRows o F₁ j = 0 by ext i; simp [terminalRows,mask,hj]]
  simp [energy]

theorem terminal_drop (e : Fin t ↪ Fin F₁.card) (b : Fin 2)
    (ha : 1/L N ≤ o.a) (hm : o.M ≤ T N) :
    let p := terminalTest (d.chains hD F₁ final b) (terminalRows o F₁) (eta N D/L N^2)
    p.pot (Function.Embedding.refl _) - p.pot e ≤ o.p*L N/eta N D^2 * o.Q := by
  intro p
  let u : Stage k F₁.card := ⟨(d.chains hD F₁ final b).base (o.terminalStage+1),
    terminalRows o F₁,(d.chains hD F₁ final b).base_psd _⟩
  have hp := o.pp
  have hl := o.lp
  have hq := o.Q_nn
  have he := eta_pos (LiftEnergy.T_strict o) hD
  have ht : u.trace ≤ L N^3*o.Q*o.centralPrice :=
    (d.terminal_trace hD F₁ final b).trans
      (mul_le_mul_of_nonneg_right (card_plus o ha hm) o.centralPrice_pos.le)
  change u.trace * ((eta N D/L N^2)^2)⁻¹ -
    (stageFace u e).trace * ((eta N D/L N^2)^2)⁻¹ ≤ _
  refine (sub_le_self _ (mul_nonneg (stageFace u e).trace_nn (by positivity))).trans
    ((mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_)
  unfold centralPrice
  field_simp
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ o.hl)

theorem pair_drop (e : Fin t ↪ Fin F₁.card) (ha : 1/L N ≤ o.a)
    (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N) (hT : T N^300 ≤ L N)
    (hpl : final = true → o.plateau = false) :
    let p := pair (d.chains hD F₁ final) (terminalRows o F₁) (eta N D/L N^2)
    let K := univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding)
    p.pot (Function.Embedding.refl _) - p.pot e ≤
      (2*L N/eta N D^2)*o.Jstar final K +
      (o.p*L N/eta N D^2)*(26*o.Q+18*o.Dlow+2*o.D0+8*o.J0) := by
  intro p K
  let X (b : Fin 2) := packet (d.chains hD F₁ final b)
  let Y (b : Fin 2) := terminalTest (d.chains hD F₁ final b)
    (terminalRows o F₁) (eta N D/L N^2)
  let val (q : ColumnTest F₁.card) :=
    q.pot (Function.Embedding.refl _) - q.pot e
  have h₀ : val p = val (X 0) + val (X 1) + val (Y 0) + val (Y 1) := by
    simp only [val,p,pair,ColumnTest.total,ColumnTest.join,Fin.sum_univ_two,X,Y,packet]
    ring
  change val p ≤ _
  rw [h₀]
  have hh := add_le_add (add_le_add (add_le_add (d.packet_first hD F₁ final e)
    (d.packet_second hD F₁ final e ha ha' hm hT hpl))
    (d.terminal_drop hD F₁ final e 0 ha hm)) (d.terminal_drop hD F₁ final e 1 ha hm)
  exact hh.trans_eq (by unfold K;ring)

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §7. Changing norms and the exact differences of the raw traces -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Slicing.Manuscript.MatrixDrop OrderData ColumnTest
open Matrix hiding gram J
open Function.Embedding (refl)
variable {N n k t : ℕ} {o : OrderData N n k} {D C : ℝ} {j : Fin k}

theorem moving_log (h : o.Prepared C) (hc : C ≤ L N)
    (ha : 1/L N ≤ o.a) (hj : j ∈ o.B) :
    Real.log (1+L N * o.d j) ≤ 16 * L N * o.q j := by
  have hr := (mem_filter.mp hj).1
  have hl := o.lp
  have hp := o.pp
  have hd := o.d_nn j
  have hq := o.q_pos hr
  by_cases ht : 1 ≤ o.q j
  · have he : normSq (o.c j)/o.firstPrice = L N ^ 14 * o.d j := by
      simp only [normSq,dotProduct,firstPrice,OrderData.d,sq]
      field_simp
    have hu := logRow_le h hc hr
    rw [logRow,he] at hu
    have hx := (mul_le_mul_of_nonneg_right ha (o.f_pos hr).le).trans (o.af_le_q j)
    rw [one_div,inv_mul_le_iff₀ hl] at hx
    refine (Real.log_le_log (by positivity) (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_self_pow₀ o.hl (by decide : (14:ℕ) ≠ 0)) hd)
      1)).trans (hu.trans ?_)
    linarith only [hx,(T_le_L o).trans (le_mul_of_one_le_right hl.le ht)]
  have hw := o.ω_le_q hj
  have hu := d_sqrt hj (hw.trans_lt (lt_of_not_ge ht))
  have h₁ := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+L N * o.q j)
  by_cases hm : ω N (o.d j) ≤ 1/L N
  · rw [max_eq_left hm,show L N * o.q j * (1/L N) = o.q j by field_simp] at hu
    refine (Real.log_le_log (by positivity) (add_le_add_right
      (mul_le_mul_of_nonneg_left hu hl.le) 1)).trans (h₁.trans ?_)
    linarith only [mul_pos hl hq]
  rw [max_eq_right (le_of_not_ge hm)] at hu
  have hh := hu.trans (mul_le_mul_of_nonneg_left hw (mul_pos hl hq).le)
  have hv : 1+L N * o.d j ≤ (1+L N * o.q j)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hh hl.le,mul_pos hl hq]
  refine (Real.log_le_log (by positivity) hv).trans ?_
  rw [Real.log_pow]
  push_cast
  linarith only [h₁,mul_pos hl hq]

variable (F₁ : Finset (Fin n)) (e : Fin t ↪ Fin F₁.card)
theorem changing_drop (h : o.Prepared C) (hc : C ≤ L N) (ha : 1/L N ≤ o.a) (D : ℝ) :
    let p := total o.B (fun j => moving (unscaled o F₁ j) o.lp o.pp (eta N D))
    p.pot (refl _) - p.pot e ≤ (o.p*L N/eta N D^2)*(16*o.Q) := by
  intro p
  have hl := o.lp
  have hp := o.pp
  have hh : (∑ j ∈ o.B, o.q j) ≤ o.Q := sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun i hi _ => (o.q_pos hi).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (show (0:ℝ) ≤ 16 by norm_num)) (by positivity))
  simp only [p,total,moving,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun j hj => ?_
  let x := unscaled o F₁ j
  have hn := mass_nn x e
  have h₀ := mass_nn x (refl _)
  have hu : mass x (refl _) ≤ ∑ i, o.c j i ^ 2 := by
    simp only [mass,sq]
    exact norm_restrict (o.c j) (F₁.orderEmbOfFin rfl).toEmbedding
  have hm : L N*mass x (refl _) / o.p ≤ L N*o.d j := by
    rw [OrderData.d,← mul_div_assoc]
    gcongr
  refine (sub_le_self _ (div_nonneg (mul_nonneg hp.le (Real.log_nonneg
    (le_add_of_nonneg_right (by change 0 ≤ L N*mass x e / o.p; positivity)))) (sq_nonneg _))).trans ?_
  have ht := (Real.log_le_log (by positivity : 0 < 1 + L N * mass x (refl _) / o.p)
    (add_le_add_right hm 1)).trans (moving_log h hc ha hj)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hp.le)
    (sq_nonneg (eta N D))).trans_eq (by ring)

def deletedSq (x : Fin n → ℝ) (F K : Finset (Fin n)) := ∑ i ∈ F \ K, (x i)^2
def listSq (o : OrderData N n k) (F K : Finset (Fin n)) (R : Finset (Fin k)) :=
  ∑ j ∈ R, deletedSq (o.c j) F K

theorem raw_drop (o : OrderData N n k) {K : Finset (Fin n)}
    (hk : K ⊆ F₁) (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (R : Finset (Fin k)) (w : ℝ) :
    let p := total R (fun j => raw (unscaled o F₁ j) w)
    p.pot (refl _) - p.pot e = listSq o F₁ K R /w^2 := by
  intro p
  simp only [p,total,raw,← sum_sub_distrib,← sub_div,listSq,sum_div]
  refine sum_congr rfl fun j _ => ?_
  have h₁ : mass (unscaled o F₁ j) (refl _) = ∑ i ∈ F₁, (o.c j i)^2 := by
    simpa only [map_orderEmbOfFin_univ] using!
      (sum_map (s:=univ) (F₁.orderEmbOfFin rfl).toEmbedding (fun i => (o.c j i)^2)).symm
  have h₂ : mass (unscaled o F₁ j) e = ∑ i ∈ K, (o.c j i)^2 := by
    rw [he,sum_map]
    rfl
  rw [h₁,h₂,deletedSq,sum_sdiff_eq_sub hk]


theorem other_drop (h : o.Prepared C) (hc : C ≤ L N) (ha : 1/L N ≤ o.a)
    {K : Finset (Fin n)} (hk : K ⊆ F₁)
    (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (old : Finset (Fin k)) (D : ℝ) :
    (other o D F₁ old).pot (refl _) - (other o D F₁ old).pot e ≤
      L N/eta N D^2 * listSq o F₁ K (o.recent \ o.C) +
      L N * listSq o F₁ K old + (o.p*L N/eta N D^2)*(16*o.Q) := by
  have h₁ := raw_drop F₁ e o hk he (o.recent \ o.C) (width N D)
  have h₂ := raw_drop F₁ e o hk he old (oldWidth N)
  have h₃ := changing_drop F₁ e h hc ha D
  simp only [width,oldWidth,div_pow,Real.sq_sqrt o.lp.le,one_pow,div_div_eq_mul_div,
    div_one] at h₁ h₂
  simp only [other,ColumnTest.join,width,oldWidth]
  dsimp only at h₁ h₂ h₃
  rw [add_sub_add_comm,add_sub_add_comm,h₁,h₂]
  exact add_le_add (le_of_eq (by ring)) h₃

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §7. Single-preparation count with both determinants evaluated on the same surviving set -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset Slicing.Manuscript.MatrixDrop OrderData ColumnTest
open Matrix hiding gram J
open Slicing.Manuscript.MatrixDrop.TwoChains
open Function.Embedding (refl)
variable {N n k t : ℕ} {o : OrderData N n k} {D C : ℝ}

def singleBound (o : OrderData N n k) (D C : ℝ) (final : Bool) (K : Finset (Fin n)) :=
  (200*max 1 C/eta N D^2) * (L N*(o.Jstar final K + o.columnFirst) +
    o.columnSecond + o.Pstar K)

private theorem single_estimate (o : OrderData N n k) (D C : ℝ)
    (final : Bool) (K : Finset (Fin n)) :
    (o.Pstar K/eta N D^2 + o.p/eta N D^2 *
        (64*(L N*(o.Q+o.Dlow) + T N*o.H) + 11*(L N*o.Q) +
          72*(max 1 C*(L N*o.Q)+L N*o.Dlow))) +
      ((2*L N/eta N D^2)*o.Jstar final K +
        (o.p*L N/eta N D^2)*(26*o.Q+18*o.Dlow+2*o.D0+8*o.J0)) +
        (o.p*L N/eta N D^2)*(16*o.Q) ≤ singleBound o D C final K := by
  let B := L N*(o.Jstar final K + o.columnFirst) + o.columnSecond + o.Pstar K
  have hp := o.pp
  have hl := o.lp
  have ht := o.tp
  have hq := o.Q_nn
  have hz := o.Pstar_nonneg K
  have hj := o.Jstar_nonneg final K
  have hl' := o.Dlow_nn
  have hd := o.D0_nn
  have h₀ := o.J0_nn
  have hh := (Nat.cast_nonneg _).trans o.H_ge_card
  have ha := o.ap
  have hb : 0 ≤ B - o.p*L N*o.Q := by
    unfold B columnFirst columnSecond
    ring_nf
    positivity
  have h₁ : B ≤ max 1 C * B := le_mul_of_one_le_left
    (by unfold B; have := o.columnFirst_nonneg; have := o.columnSecond_nonneg; positivity)
    (le_max_left _ _)
  have h₂ : o.p*L N*o.Q*(max 1 C - 1) ≤ (max 1 C - 1) * B := by
    rw [mul_comm _ (max 1 C - 1)]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hb) (sub_nonneg.mpr (le_max_left _ _))
  have h₃ : o.Pstar K + o.p *
        (64*(L N*(o.Q+o.Dlow) + T N*o.H) + 11*(L N*o.Q) +
          72*(max 1 C*(L N*o.Q)+L N*o.Dlow)) +
      (2*L N*o.Jstar final K +
        o.p*L N*(26*o.Q+18*o.Dlow+2*o.D0+8*o.J0)) +
        o.p*L N*(16*o.Q) ≤ 200*max 1 C*B := by
    unfold B columnFirst columnSecond at h₁ h₂ ⊢
    linarith only [h₁,h₂,mul_nonneg hl.le hj,hz,mul_nonneg hp.le (mul_nonneg ht.le hh),
      mul_nonneg hp.le (mul_nonneg ha.le (Nat.cast_nonneg o.Alow.card)),
      mul_nonneg (mul_pos hp hl).le hd,mul_nonneg (mul_pos hp hl).le h₀,
      mul_nonneg (mul_pos hp hl).le hq,mul_nonneg (mul_pos hp hl).le hl']
  exact le_trans (le_of_eq (by ring))
    ((div_le_div_of_nonneg_right h₃ (sq_nonneg (eta N D))).trans_eq
      (by unfold singleBound B; ring))

variable (d : Dyadic o) (hD : 1 < D) (F₁ : Finset (Fin n)) (final : Bool) (old : Finset (Fin k))

theorem count_real {X : ℝ} {K : Finset (Fin n)} (e : Fin t ↪ Fin F₁.card)
    (hk : K ⊆ F₁) (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (h : o.Prepared C) (hc : C ≤ L N) (ha : 1/L N ≤ o.a)
    (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N) (hT : T N^300 ≤ L N)
    (hpl : final = true → o.plateau = false)
    (hcnt : let f := d.beforeFace hD F₁
            let u := eta N D/L N^2
            let p := d.more hD F₁ final old
            X ≤ (f.potential u - (f.face e).potential u) +
              (p.pot (refl _) - p.pot e)) :
    X ≤ L N * listSq o F₁ K old +
      L N/eta N D^2 * listSq o F₁ K (o.recent \ o.C) + singleBound o D C final K := by
  have h₁ := d.potential_drop F₁ hD e h hc ha ha' hm
  have h₂ := d.pair_drop hD F₁ final e ha ha' hm hT hpl
  have h₃ := other_drop F₁ e h hc ha hk he old D
  dsimp only at h₁ h₂
  rw [← he] at h₁ h₂
  simp only [more,ColumnTest.join] at hcnt
  rw [add_sub_add_comm] at hcnt
  have hh := hcnt.trans (add_le_add h₁ (add_le_add h₂ h₃))
  exact hh.trans ((le_of_eq (by ring)).trans
    (add_le_add_right (single_estimate o D C final K)
      (L N * listSq o F₁ K old + L N/eta N D^2 * listSq o F₁ K (o.recent \ o.C))))

theorem count_survivors {K : Finset (Fin n)} (e : Fin t ↪ Fin F₁.card)
    (hk : K ⊆ F₁) (he : K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding))
    (h : o.Prepared C) (hc : C ≤ L N) (ha : 1/L N ≤ o.a)
    (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N) (hT : T N^300 ≤ L N)
    (hpl : final = true → o.plateau = false)
    (hcnt : let f := d.beforeFace hD F₁
            let u := eta N D/L N^2
            let p := d.more hD F₁ final old
            ((F₁ \ K).card:ℝ) ≤ (f.potential u - (f.face e).potential u) +
              (p.pot (refl _) - p.pot e)) :
    ((F₁ \ K).card:ℝ) ≤ L N * listSq o F₁ K old +
      L N/eta N D^2 * listSq o F₁ K (o.recent \ o.C) + singleBound o D C final K := by
  exact d.count_real hD F₁ final old e hk he h hc ha ha' hm hT hpl hcnt

theorem halt_count (h : o.Prepared C) (hc : C ≤ L N) (ha : 1/L N ≤ o.a)
    (ha' : o.a ≤ 1/T N) (hm : o.M ≤ T N) (hT : T N^300 ≤ L N)
    (hpl : final = true → o.plateau = false) :
    let f := d.beforeFace hD F₁
    let u := eta N D/L N^2
    let p := d.more hD F₁ final old
    ∃ (K : Finset (Fin n)) (l : ℕ) (e : Fin l ↪ Fin F₁.card),
      K ⊆ F₁ ∧ (d.paddedChain hD K).A = o.restrict K ∧
      (∀ i, ((d.paddedChain hD K).freeze D).test i ≤ 1) ∧
      (∀ i, (f.face e).tests u i + p.score e i ≤ 1) ∧
      (∀ i, (∑ a, (stack (d.ambient hD K final) (terminal o K) u a i)^2) ≤ 1) ∧
      (∀ Df : Rows k n, ∀ i, (∑ b, charge (d.ambient hD K final) Df 0 b i) ≤ 1) ∧
      K = univ.map (e.trans (F₁.orderEmbOfFin rfl).toEmbedding) ∧
      ((F₁ \ K).card:ℝ) ≤ L N * listSq o F₁ K old +
        L N/eta N D^2 * listSq o F₁ K (o.recent \ o.C) + singleBound o D C final K := by
  intro f u p
  obtain ⟨K,l,e,hk,hA,ht,hh,hs,hv,he,hcnt⟩ := d.halt_ambient hD final F₁ old
  exact ⟨K,l,e,hk,hA,ht,hh,hs,hv,he,
    d.count_survivors hD F₁ final old e hk he h hc ha ha' hm hT hpl hcnt⟩

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §7. The first crossing below B

On the surviving face, a prepared row below B still carries its remaining
squared norm. Only a crossing from B can increase the total. -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset OrderData
variable {N n k : ℕ} {o o' : OrderData N n k} {C : ℝ} {j : Fin k} {F K : Finset (Fin n)}

def lowSet (o : OrderData N n k) := o.recent \ o.B

theorem low_iff : j ∈ lowSet o ↔ j ∈ o.recent ∧ o.f j < 1/L N := by
  simp only [lowSet,B,mem_sdiff,mem_filter,not_and,not_le]
  tauto

theorem low_subset (o : OrderData N n k) : lowSet o ⊆ o.recent := sdiff_subset

def onSq (o : OrderData N n k) (F : Finset (Fin n)) (j : Fin k) :=
  ∑ i ∈ F, (o.c j i)^2

def remaining (o : OrderData N n k) (F : Finset (Fin n)) :=
  ∑ j ∈ lowSet o, onSq o F j

theorem onSq_nn (o : OrderData N n k) (F : Finset (Fin n)) (j : Fin k) :
    0 ≤ onSq o F j := sum_nonneg fun _ _ => sq_nonneg _

theorem remaining_nn (o : OrderData N n k) (F : Finset (Fin n)) :
    0 ≤ remaining o F := sum_nonneg fun j _ => onSq_nn o F j

theorem onSq_le (o : OrderData N n k) (F : Finset (Fin n)) (j : Fin k) :
    onSq o F j ≤ o.p * o.d j := by
  rw [OrderData.d,mul_div_cancel₀ _ o.pp.ne']
  exact sum_le_sum_of_subset_of_nonneg (subset_univ F) (fun _ _ _ => sq_nonneg _)

theorem first_remaining (h : o.Prepared C) (F : Finset (Fin n)) :
    remaining o F ≤ C * ∑ j ∈ lowSet o, o.w j := by
  rw [remaining,mul_sum]
  refine sum_le_sum fun j hj => (onSq_le o F j).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.row j (low_subset o hj)) o.pp.le).trans_eq ?_
  rw [mul_left_comm,OrderData.f,mul_div_cancel₀ _ o.pp.ne']

theorem crossing_le (h : o.Prepared C) (hb : j ∈ o.B) (hf : o.f j ≤ 2/L N) :
    o.d j ≤ 2*max 1 C * o.q j := by
  have hl := o.lp
  have hq := o.q_pos (mem_filter.mp hb).1
  have hw := o.ω_le_q hb
  have hc : 1 ≤ max 1 C := le_max_left _ _
  by_cases hm : ω N (o.d j) ≤ 1/L N
  · by_cases hz : ω N (o.d j) < 1
    · have hh := d_sqrt hb hz
      rw [max_eq_left hm,show L N * o.q j * (1/L N) = o.q j by field_simp] at hh
      exact hh.trans (le_mul_of_one_le_left hq.le (by linarith only [hc]))
    have ha := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) o.hl
    rw [div_one] at ha
    have hu := (ha.trans (le_of_not_gt hz)).trans hw
    calc
      _ ≤ C*(2/L N) := (h.row _ (mem_filter.mp hb).1).trans
        (mul_le_mul_of_nonneg_left hf h.pos.le)
      _ = 2*C*(1/L N) := by ring
      _ ≤ _ := mul_le_mul (by gcongr; exact le_max_right _ _) hu (by positivity) (by positivity)
  calc
    _ ≤ C*(2/L N) := (h.row _ (mem_filter.mp hb).1).trans
      (mul_le_mul_of_nonneg_left hf h.pos.le)
    _ = 2*C*(1/L N) := by ring
    _ ≤ _ := mul_le_mul (by gcongr; exact le_max_right _ _) ((le_of_not_ge hm).trans hw)
      (by positivity) (by positivity)

theorem remaining_deleted (o : OrderData N n k) (hk : K ⊆ F) (hm : o.M ≤ T N) :
    listSq o F K (o.recent \ o.C) + remaining o K ≤ remaining o F := by
  have hsub : o.recent \ o.C ⊆ lowSet o :=
    sdiff_subset_sdiff (Subset.refl _) (o.B_subset_Bplus.trans (o.Bplus_subset_C hm))
  have hh : listSq o F K (o.recent \ o.C) ≤ listSq o F K (lowSet o) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  refine (add_le_add_left hh (remaining o K)).trans_eq ?_
  rw [listSq,remaining,remaining,← sum_add_distrib]
  exact sum_congr rfl fun j _ => sum_sdiff hk

theorem carried (h : o.Prepared C) (K : Finset (Fin n)) {U : Finset (Fin k)}
    (hu : ∀ j ∈ U, j ∈ o.recent ∧ o.f j ≤ 2/L N) :
    (∑ j ∈ U, onSq o K j) ≤ remaining o K + 2*max 1 C*(o.p*o.Q) := by
  rw [← sum_inter_add_sum_sdiff U (lowSet o)]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => onSq_nn _ _ _)
  have hs : U \ lowSet o ⊆ o.recent := fun j hj => (hu j (mem_sdiff.mp hj).1).1
  rw [OrderData.Q,mul_sum,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun j hj _ => ?_))
  · refine sum_le_sum fun j hj => (onSq_le o K j).trans ?_
    obtain ⟨hj',hj''⟩ := mem_sdiff.mp hj
    obtain ⟨hr,hf⟩ := hu j hj'
    have hb : j ∈ o.B := by
      by_contra hh
      exact hj'' (mem_sdiff.mpr ⟨hr,hh⟩)
    exact (mul_le_mul_of_nonneg_left (crossing_le h hb hf) o.pp.le).trans_eq (by ring)
  have := o.pp
  have := o.q_pos hj
  positivity


/-- The transition condition is imposed only on rows below B in the next
preparation. Rows that enter old age can be included in the same sum. -/
def Retains (o : OrderData N n k) (K : Finset (Fin n))
    (o' : OrderData N n k) (F' : Finset (Fin n)) (U : Finset (Fin k)) :=
  ∀ j ∈ U, j ∈ o.recent ∧ o.f j ≤ 2/L N ∧ onSq o' F' j ≤ onSq o K j

theorem carried_next (h : o.Prepared C) {F' : Finset (Fin n)} {U : Finset (Fin k)}
    (hc : Retains o K o' F' U) :
    (∑ j ∈ U, onSq o' F' j) ≤ remaining o K + 2*max 1 C*(o.p*o.Q) :=
  (sum_le_sum fun j hj => (hc j hj).2.2).trans
    (carried h K (fun j hj => ⟨(hc j hj).1,(hc j hj).2.1⟩))

theorem low_and_old (h : o.Prepared C) {F' : Finset (Fin n)} {U : Finset (Fin k)}
    (hd : Disjoint (lowSet o') U)
    (hc : Retains o K o' F' (lowSet o' ∪ U)) :
    remaining o' F' + (∑ j ∈ U, onSq o' F' j) ≤
      remaining o K + 2*max 1 C*(o.p*o.Q) := by
  rw [remaining,← sum_union hd]
  exact carried_next h hc

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §3. The expression for the optional column count on a prefix
Both determinant sums are evaluated on the same sets of surviving
coordinates. The column count inequality itself is (40) of §7. -/
noncomputable section
namespace Slicing.Paper
open Finset
variable {n m k : ℕ} {ι : Type*} (I : Finset ι) (o : ι → OrderData n m k)
  (final : ι → Bool) (C D Mearly1 : ℝ)
def optionalBound (S : ι → Finset (Fin m)) :=
  columnCountRHS I o S C D Mearly1 (Jstar I o final S)

theorem optionalBound_nn (hc : 0 ≤ C) (hl : 0 ≤ L n) (he : 0 ≤ Mearly1)
    (S : ι → Finset (Fin m)) : 0 ≤ optionalBound I o final C D Mearly1 S :=
  columnCountRHS_nonneg I o S hc hl he (Jstar_nonneg _ _ _ _)

theorem optionalBound_antitone (hc : 0 ≤ C) (hl : 0 ≤ L n) :
    Antitone (optionalBound I o final C D Mearly1) := by
  intro S S' hs
  exact columnCountRHS_mono I o hc hl
    (sum_le_sum fun s _ => (o s).Jstar_antitone (final s) (hs s)) hs

end Slicing.Paper
end
end

@[expose] public section

/-! # §7. Summation of the column count on a late prefix, equation (40) -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset OrderData
variable {N n k m : ℕ} {C D M : ℝ}
  {o : ℕ → OrderData N n k} {F K : ℕ → Finset (Fin n)}

theorem raw_prefix (hp : ∀ i < m, (o i).Prepared C) (hm : ∀ i < m, (o i).M ≤ T N)
    (hk : ∀ i < m, K i ⊆ F i)
    (hret : ∀ i, i+1 < m → Retains (o i) (K i) (o (i+1)) (F (i+1)) (lowSet (o (i+1))))
    (he : 0 ≤ M) (h0 : 0 < m → (∑ j ∈ lowSet (o 0), (o 0).w j) ≤ M) :
    (∑ i ∈ range m, listSq (o i) (F i) (K i) ((o i).recent \ (o i).C)) ≤
      2*max 1 C * (M + ∑ i ∈ range m, (o i).columnFirst) := by
  let f (i : ℕ) := listSq (o i) (F i) (K i) ((o i).recent \ (o i).C)
  let g (i : ℕ) := (o i).columnFirst
  have hg (i : ℕ) : (o i).p*(o i).Q ≤ g i := by
    refine mul_le_mul_of_nonneg_left ?_ (o i).pp.le
    linarith only [(o i).Dlow_nn,(o i).D0_nn,(o i).J0_nn]
  have hx (i : ℕ) (hi : i < m) :
      (∑ s ∈ range (i+1), f s) + remaining (o i) (K i) ≤
        remaining (o 0) (F 0) + 2*max 1 C * ∑ s ∈ range i, g s := by
    have hu : f i + remaining (o i) (K i) ≤ remaining (o i) (F i) :=
      remaining_deleted _ (hk i hi) (hm i hi)
    induction i with
    | zero => simpa using hu
    | succ i ih =>
      have hlt : i < m := Nat.lt_of_succ_lt hi
      have h₁ := ih hlt (remaining_deleted _ (hk i hlt) (hm i hlt))
      have h₂ : remaining (o (i+1)) (F (i+1)) ≤
          remaining (o i) (K i) + 2*max 1 C * g i :=
        (carried_next (hp i hlt) (hret i hi)).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left (hg i) (by positivity)) _)
      rw [sum_range_succ,sum_range_succ g]
      linarith only [hu,h₁,h₂]
  cases m with
  | zero => simp only [range_zero,sum_empty,add_zero]; positivity
  | succ i =>
    have h₁ := (first_remaining (hp 0 (Nat.succ_pos _)) (F 0)).trans
      (mul_le_mul_of_nonneg_left (h0 (Nat.succ_pos _)) (hp 0 (Nat.succ_pos _)).pos.le)
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
      (by linarith only [le_max_right (1:ℝ) C,le_max_left (1:ℝ) C] : C ≤ 2*max 1 C) he)
    have h₃ : (∑ s ∈ range i, g s) ≤ (∑ s ∈ range (i+1), g s) := by
      rw [sum_range_succ]; exact le_add_of_nonneg_right (o i).columnFirst_nonneg
    rw [mul_add]
    exact (le_add_of_nonneg_right (remaining_nn (o i) (K i))).trans
      ((hx i (Nat.lt_succ_self _)).trans
        (add_le_add h₂ (mul_le_mul_of_nonneg_left h₃ (by positivity))))


variable {final : ℕ → Bool} {old : ℕ → Finset (Fin k)}

theorem optional_real {X : ℕ → ℝ} (hp : ∀ i < m, (o i).Prepared C) (hm : ∀ i < m, (o i).M ≤ T N)
    (hk : ∀ i < m, K i ⊆ F i)
    (hret : ∀ i, i+1 < m → Retains (o i) (K i) (o (i+1)) (F (i+1)) (lowSet (o (i+1))))
    (he : 0 ≤ M) (h0 : 0 < m → (∑ j ∈ lowSet (o 0), (o 0).w j) ≤ M)
    (hc : ∀ i < m, X i ≤ L N * listSq (o i) (F i) (K i) (old i) +
      L N/eta N D^2 * listSq (o i) (F i) (K i) ((o i).recent \ (o i).C) +
        singleBound (o i) D C (final i) (K i)) :
    (∑ i ∈ range m, X i) ≤
      L N * (∑ i ∈ range m, listSq (o i) (F i) (K i) (old i)) +
      optionalBound (range m) o final (202*max 1 C) D M K := by
  let I := range m
  let X := ∑ i ∈ I, (o i).columnFirst
  let Y := ∑ i ∈ I, (o i).columnSecond
  let J := Paper.Jstar I o final K
  let P := firstDeterminant I o K
  let R := L N*(M+J+X)+Y+P
  have hl := (o 0).lp
  have hj : 0 ≤ J := Paper.Jstar_nonneg I o final K
  have hy : 0 ≤ Y := sum_nonneg fun i _ => (o i).columnSecond_nonneg
  have hv : 0 ≤ P := firstDeterminant_nonneg I o K
  have h₁ : (∑ i ∈ range m, singleBound (o i) D C (final i) (K i)) ≤
      200*max 1 C/eta N D^2 * R := by
    simp only [singleBound,sum_add_distrib,← mul_sum]
    unfold R
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change L N*(J+X)+Y+P ≤ _
    linarith only [mul_nonneg hl.le he]
  have h₂ : L N/eta N D^2 *
      (∑ i ∈ range m, listSq (o i) (F i) (K i) ((o i).recent \ (o i).C)) ≤
        2*max 1 C/eta N D^2 * R := by
    refine (mul_le_mul_of_nonneg_left (raw_prefix hp hm hk hret he h0)
      (by positivity : 0 ≤ L N/eta N D^2)).trans ?_
    have hu : L N * (M + X) ≤ R := by
      unfold R
      linarith only [mul_nonneg hl.le hj,hy,hv]
    exact (le_of_eq (by unfold X I;ring)).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have h₃ := sum_le_sum (s:=range m) (fun i hi => hc i (mem_range.mp hi))
  simp only [sum_add_distrib,← mul_sum] at h₃
  rw [add_assoc] at h₃
  refine h₃.trans (add_le_add_right ((add_le_add h₂ h₁).trans_eq ?_) _)
  change _ = 202*max 1 C / eta N D^2 * R
  ring

theorem optional_count (hp : ∀ i < m, (o i).Prepared C) (hm : ∀ i < m, (o i).M ≤ T N)
    (hk : ∀ i < m, K i ⊆ F i)
    (hret : ∀ i, i+1 < m → Retains (o i) (K i) (o (i+1)) (F (i+1)) (lowSet (o (i+1))))
    (he : 0 ≤ M) (h0 : 0 < m → (∑ j ∈ lowSet (o 0), (o 0).w j) ≤ M)
    (hc : ∀ i < m, (((F i) \ K i).card:ℝ) ≤ L N * listSq (o i) (F i) (K i) (old i) +
      L N/eta N D^2 * listSq (o i) (F i) (K i) ((o i).recent \ (o i).C) +
        singleBound (o i) D C (final i) (K i)) :
    (∑ i ∈ range m, (((F i) \ K i).card:ℝ)) ≤
      L N * (∑ i ∈ range m, listSq (o i) (F i) (K i) (old i)) +
      optionalBound (range m) o final (202*max 1 C) D M K := by
  exact optional_real hp hm hk hret he h0 hc

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §9. The scalar inequalities at a late phase-two input -/
noncomputable section
namespace Slicing.Paper
open Finset LateSign
open Slicing.Body (signingConstant signingConstant_pos)

namespace Groups
variable {N k : ℕ} {ι : Type*} (q : Groups N k ι)

theorem reserve_mStar : q.mStar ≤ L N*T N^2 := by
  have ht := q.tp
  have hl := zero_lt_one.trans_le q.hl
  rw [mStar]
  split
  · exact (mul_le_mul_of_nonneg_right q.hm' (by positivity : 0 ≤ T N^4)).trans
      ((show T N*T N^4 = T N^3*T N^2 by ring).le.trans
        (mul_le_mul_of_nonneg_right q.hcube (sq_nonneg _)))
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q.hm' hl.le)
      ht.le).trans_eq (by ring)

theorem reserve_gaussian {C : ℝ} (hT : 40000 ≤ T N) (hC : 0 ≤ C) (hC' : C ≤ T N) :
    60*C*q.mStar ≤ L N^(7/5:ℝ) := by
  have ht := q.tp
  have hl := zero_lt_one.trans_le q.hl
  have h₁ : T N^4 ≤ L N^(2/5:ℝ) := by
    have hx := Real.rpow_le_rpow (by positivity) (EarlyTotals.large_power hT q.hl)
      (by norm_num : (0:ℝ) ≤ 2/5)
    rw [← Real.rpow_natCast_mul ht.le] at hx
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le q.tg (by norm_num :
      ((4:ℕ):ℝ) ≤ ((54:ℕ):ℝ)*(2/5:ℝ))).trans hx
  calc
    _ ≤ 60*C*(L N*T N^2) := mul_le_mul_of_nonneg_left q.reserve_mStar (by positivity)
    _ ≤ T N*T N*(L N*T N^2) := mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith only [hT]) hC' hC ht.le) (by positivity)
    _ = L N*(T N^4) := by ring
    _ ≤ L N*L N^(2/5:ℝ) := mul_le_mul_of_nonneg_left h₁ hl.le
    _ = _ := by rw [show (7/5:ℝ) = 1+2/5 by norm_num, Real.rpow_add hl,Real.rpow_one]

theorem reserve_price {C : ℝ} (hC : 0 ≤ C) (hC' : C ≤ T N)
    (hp : q.p*q.B ≤ (N:ℝ)^2) (hb : 1 ≤ q.B) :
    8*(C*q.p*q.mStar) ≤ (N:ℝ)^6 := by
  have hn : 0 < (N:ℝ) := by
    have h : N ≠ 0 := by
      intro he
      have hl := q.hl
      norm_num [L,he] at hl
    positivity
  have hT : T N ≤ L N := (le_self_pow₀ q.tg (by decide : (3:ℕ) ≠ 0)).trans q.hcube
  have h₀ : L N ≤ (N:ℝ) := (Real.log_le_sub_one_of_pos hn).trans (sub_le_self _ zero_le_one)
  have h₁ := (le_mul_of_one_le_right q.pp.le hb).trans hp
  have h₂ : T N^2 ≤ L N := (pow_le_pow_right₀ q.tg (by decide : 2 ≤ 3)).trans q.hcube
  have h₃ := q.reserve_mStar.trans (mul_le_mul h₀ (h₂.trans h₀) (sq_nonneg _) hn.le)
  have h₄ := mul_le_mul (hC'.trans (hT.trans h₀)) h₁ q.pp.le hn.le
  have h₅ : 8 ≤ (N:ℝ) := by linarith only [q.ht,h₀,hT]
  have hy := q.pp
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (by positivity))
    (by positivity : (0:ℝ) ≤ 8)).trans ?_
  exact (mul_le_mul h₅ (mul_le_mul_of_nonneg_right h₄ (by positivity))
    (by positivity) hn.le).trans_eq (by ring)

end Groups

namespace Correction.Dyadic.Tests
open Reserved
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {z : RowWidths N} {r : Proposal s.q s.rows} {I : Finset (Fin n)}
  {P : Height.Params s.data} {o : OrderData N n k}

theorem gamma_size (P : Height.Params s.data) (hR : 1/T N ≤ P.cR)
    (hΛ : L N^200 ≤ s.d.Λ) :
    L N^91 ≤ s.d.Γ := by
  have ht := s.q.tp
  have hl := zero_lt_one.trans_le s.q.hl
  have hc := P.Γ_scaled
  change P.cR*s.d.Λ^2 ≤ s.d.T^2*s.d.Γ at hc
  rw [s.hT] at hc
  refine le_of_mul_le_mul_left (le_trans ?_ hc) (by positivity)
  refine le_trans ?_ (mul_le_mul hR (pow_le_pow_left₀ (by positivity) hΛ 2)
    (by positivity) P.hR.le)
  rw [←pow_mul,one_div,←div_eq_inv_mul,le_div_iff₀ ht]
  rw [show T N^2*L N^91*T N = T N^3*L N^91 by ring]
  exact (mul_le_mul_of_nonneg_right s.q.hcube (by positivity : 0 ≤ L N^91)).trans
    (by rw [←pow_succ']; exact pow_le_pow_right₀ s.q.hl (by decide))

theorem widths (ht : 100 ≤ T N) (hl : 1 ≤ L N) (z : RowWidths N) :
    eta N z.D ≤ 1/Real.sqrt (T N) ∧
    max (eta N z.D) (2*oldWidth N) ≤ 2/Real.sqrt (T N) ∧
    tolerance N ≤ 1/Real.sqrt (T N) := by
  have hT : 1 < T N := by linarith only [ht]
  have hp := zero_lt_one.trans hT
  have hL := zero_lt_one.trans_le hl
  have htL : T N ≤ L N := (Real.log_le_sub_one_of_pos hL).trans (sub_le_self _ zero_le_one)
  have hs := Real.sqrt_pos.mpr hp
  have he : eta N z.D ≤ 1/Real.sqrt (T N) :=
    one_div_le_one_div_of_le hs (le_mul_of_one_le_right hs.le (slack_gt_one hT z.hd).le)
  have ho : oldWidth N ≤ 1/Real.sqrt (T N) :=
    one_div_le_one_div_of_le hs (Real.sqrt_le_sqrt htL)
  refine ⟨he,max_le (he.trans (div_le_div_of_nonneg_right (by norm_num) hs.le))
    ((mul_le_mul_of_nonneg_left ho (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)),?_⟩
  refine le_trans ?_ ho
  rw [oldWidth,one_div,Real.sqrt_eq_rpow,← Real.rpow_neg hL.le]
  exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (-9/5:ℝ) ≤ -(1/2))

theorem cap_size (ht : 100 ≤ T N) (hl : 1 ≤ L N) (z : RowWidths N) {K c : ℝ}
    (hk : 0 ≤ K) (hc : 8*(2*(4*signingConstant+K)+4) ≤ c*Real.sqrt (T N)) :
    capTotal N z.D K ≤ c/8 ∧
    max (eta N z.D) (2*oldWidth N)*(4*signingConstant)+4*tolerance N ≤ c/8 := by
  obtain ⟨_,hw,hδ⟩ := widths ht hl z
  have hs := signingConstant_pos
  have hp : 0 < Real.sqrt (T N) := Real.sqrt_pos.mpr (by linarith only [ht])
  have hu : 2/Real.sqrt (T N)*(4*signingConstant+K) + 4*(1/Real.sqrt (T N)) ≤ c/8 := by
    field_simp
    linarith only [hc]
  refine ⟨(add_le_add (mul_le_mul_of_nonneg_right hw (by positivity))
    (hδ.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))).trans hu,?_⟩
  exact (add_le_add (mul_le_mul hw (le_add_of_nonneg_right hk) (by positivity)
      (by positivity)) (mul_le_mul_of_nonneg_left hδ (by norm_num))).trans hu

theorem shift_size (ht : 100 ≤ T N) (hl : 1 ≤ L N) (z : RowWidths N) {c : ℝ}
    (hc : 320*signingConstant ≤ c*Real.sqrt (T N)) :
    400*signingConstant^2*(eta N z.D)^2 ≤ (c/16)^2 ∧
    25600*signingConstant^2 ≤ L N*c^2 := by
  have hs := signingConstant_pos
  have hp : 1 < T N := by linarith only [ht]
  have ht' := zero_lt_one.trans hp
  have hL := zero_lt_one.trans_le hl
  have hT : T N ≤ L N := (Real.log_le_sub_one_of_pos hL).trans (sub_le_self _ zero_le_one)
  obtain ⟨he,_,_⟩ := widths ht hl z
  have h : 320*signingConstant*eta N z.D ≤ c :=
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 320*signingConstant)).trans
      (by rw [←mul_div_assoc,mul_one]; exact (div_le_iff₀ (by positivity)).mpr hc)
  constructor
  · have hh := eta_pos hp z.hd
    linarith only [pow_le_pow_left₀ (by positivity) h 2]
  · have hh := pow_le_pow_left₀ (by positivity) hc 2
    rw [mul_pow c,Real.sq_sqrt ht'.le] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hT (sq_nonneg c),sq_nonneg signingConstant]

theorem form_size (ht : 100 ≤ T N) (hl : 1 ≤ L N) (hs : 4*signingConstant ≤ T N) :
    4*signingConstant ≤ L N^(1/5:ℝ) ∧
    180*signingConstant*Real.sqrt (2*((4:ℝ)+16)) ≤ L N := by
  have h := SignedFall.seventh ht hl
  have hT : 1 ≤ T N := by linarith only [ht]
  have hp := zero_lt_one.trans_le hT
  have hsc := signingConstant_pos
  constructor
  · have hx := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1/5)
    rw [← Real.rpow_natCast_mul hp.le] at hx
    exact hs.trans (((Real.rpow_one (T N)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le hT (by norm_num :
        (1:ℝ) ≤ ((7:ℕ):ℝ)*(1/5:ℝ)))).trans hx)
  · have hsq : Real.sqrt (2*((4:ℝ)+16)) ≤ 7 := by
      rw [Real.sqrt_le_iff]; norm_num
    have h' := (pow_le_pow_right₀ hT (by decide : 3 ≤ 7)).trans h
    have h'' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht 2) hp.le
    linarith only [h',h'',hs,hp,mul_le_mul_of_nonneg_left hsq hsc.le]

end Correction.Dyadic.Tests
end Slicing.Paper
end
end

@[expose] public section

/-! # §7. The below-B transition for actual proposals -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset OrderData
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {a : ℝ} {pl : Bool} {j : Fin k}
  {o : OrderData N n k} {K : Finset (Fin n)}

section
variable {q : Groups N k ι} {x : RowData n k} (r : Proposal q x)
  (hph : r.phaseOne = false) (ha : 0 < a) (pl : Bool)

theorem low_label (hj : j ∈ lowSet (r.order hph a ha pl)) :
    ∃ i ∈ q.I, r.labelOf j = .inl i ∧ j ∈ (r.retained i).rows ∧
      ¬(q.G i).old N ∧ (r.order hph a ha pl).w j = q.w i := by
  obtain ⟨hr,hf⟩ := low_iff.mp hj
  obtain ⟨hi,hm⟩ := r.label_recent hr
  have hage := (mem_filter.mp (show j ∈ r.recentRows from hr)).2
  change r.proposedWeight (r.labelOf j) / (2*q.p) < 1/L N at hf
  cases he : r.labelOf j with
  | inl i =>
    rw [he] at hi hm hage
    have hn : ¬(q.G i).old N := fun ho => hage (Nat.le_succ_of_le ho)
    refine ⟨i,(r.left_label.mp hi).1,rfl,hm,hn,?_⟩
    change r.proposedWeight (r.labelOf j) = q.w i
    rw [he,r.proposed_left,ite_eq_right (fun h => hn h.2),mul_one]
  | inr h =>
    rw [he] at hi
    have hh : 1 ≤ h := ((r.proposed hph).level_bounds _ hi).1
    rw [he,r.proposed_right,Birth.weight,Birth.factor] at hf
    simp only [Proposal.birth,hph,Bool.false_eq_true,ite_false] at hf
    have hp := q.pp
    rw [mul_div_cancel_left₀ _ (by positivity : 2*q.p ≠ 0)] at hf
    have hl : 1/L N ≤ 1 := (div_le_self (by norm_num) q.hl)
    exact False.elim ((hl.trans hh).not_gt hf)

theorem low_birth (hl : q.lateStart ≤ q.now+1)
    (hj : j ∈ lowSet (r.order hph a ha pl)) :
    ∃ i ∈ q.I, r.labelOf j = .inl i ∧ j ∈ (q.G i).rows ∧
      q.phaseOne i = false ∧ q.h i = 1 ∧ (q.G i).birth.step < q.now ∧
        (r.order hph a ha pl).w j = 2*q.pAt (q.G i).birth.step := by
  obtain ⟨i,hi,he,hr,hn,hw⟩ := low_label r hph ha pl hj
  have ht : q.phaseOne i = false := by
    by_contra! hu
    have hp : (r.proposed hph).phaseOne (.inl i) = true := by
      change q.phaseOne i = true
      simpa using hu
    have hz := ((r.proposed hph).first_old _ (r.left_label.mpr ⟨hi,j,hr⟩) hp hl).1
    have hy := (mem_filter.mp (show j ∈ r.recentRows from low_subset _ hj)).2
    rw [he] at hy
    exact hy hz
  have hh : q.h i = 1 := le_antisymm (le_of_not_gt fun hu => by
    rw [r.phase_two_high hi hph ht hu] at hr
    exact notMem_empty _ hr) (q.level_bounds i hi).1
  refine ⟨i,hi,he,(r.mem_retained.mp hr).1,ht,hh,?_,?_⟩
  · have := q.born i hi
    omega
  · unfold Groups.phaseOne at ht
    unfold Groups.h at hh
    rw [hw,Groups.w,Group.recent_weight _ _ _ hn,Birth.weight,Birth.factor,
      ite_eq_right (by simp [ht]),hh,mul_one,q.prices i hi]

end

variable {s : MaxInput N n k ι} (r : Proposal s.q s.rows)
  (hph : r.phaseOne = false) (ha : 0 < a) (pl : Bool)

theorem retained_sq (hK : o.Agrees K s)
    {i : ι} (hi : i ∈ s.q.I) (hr : j ∈ (r.retained i).rows) (hj : j ∈ o.recent) :
    onSq (r.order hph a ha pl) r.F₁ j ≤ onSq o K j := by
  have ho : j ∈ s.q.ordinary := mem_biUnion.mpr ⟨i,hi,(r.mem_retained.mp hr).1⟩
  have ht : s.rows.target j ≤ r.target j := by
    rw [r.retain_target hi hr]; split
    · exact le_rfl
    exact le_max_left _ _
  have hv := (r.rows.ordinary_target ho).1
  have hu := hK j hj ho
  have h₁ : onSq (r.order hph a ha pl) r.F₁ j ≤ ∑ i ∈ r.F₁, (s.rows.c j i)^2 := by
    refine sum_le_sum fun l hl => ?_
    change (if l ∈ r.F₁ then s.rows.v j l / r.target j else 0)^2 ≤
      (s.rows.v j l / s.rows.target j)^2
    rw [ite_eq_left hl,div_pow,div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hv.le ht _)
  refine h₁.trans ?_
  rw [← hu]
  have hz := sum_le_sum_of_subset_of_nonneg (subset_univ r.F₁)
    (f:=fun l => (o.restrict K j l)^2) (fun _ _ _ => sq_nonneg _)
  refine hz.trans_eq ?_
  simp [OrderData.restrict, onSq, ite_pow]

theorem retains_proposal (hK : o.Agrees K s) (hp : o.p = s.q.p)
    (hg : ∀ i ∈ s.q.I, ¬(s.q.G i).old N → ∀ j ∈ (s.q.G i).rows,
      j ∈ o.recent ∧ o.w j = s.q.w i) :
    Retains o K (r.order hph a ha pl) r.F₁ (lowSet (r.order hph a ha pl)) := by
  intro j hj
  obtain ⟨i,hi,_,hr,hn,hw⟩ := low_label r hph ha pl hj
  obtain ⟨hm,he⟩ := hg i hi hn j (r.mem_retained.mp hr).1
  refine ⟨hm,?_,retained_sq r hph ha pl hK hi hr hm⟩
  have hf := (low_iff.mp hj).2
  rw [OrderData.f,hw,← he] at hf
  change o.w j/(2*s.q.p) < 1/L N at hf
  rw [OrderData.f,hp]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hf.le
    (by norm_num : (0:ℝ) ≤ 2) |>.trans_eq (by ring))

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §7. The first late list and the successful assignment transition -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset OrderData
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {a : ℝ} {pl : Bool} {j : Fin k}

section
variable {q : Groups N k ι} {x : RowData n k} (r : Proposal q x)
  (hph : r.phaseOne = false) (ha : 0 < a) (pl : Bool)

/-- The list at a birth step may include failures. Only inclusion of
each surviving level-one group in its birth list is required. -/
theorem early_one (hl : q.lateStart = q.now+1) (births : ℕ → Finset (Fin k))
    (hb : ∀ i ∈ q.I, q.phaseOne i = false → q.h i = 1 →
      (q.G i).rows ⊆ births (q.G i).birth.step) :
    (∑ j ∈ lowSet (r.order hph a ha pl), (r.order hph a ha pl).w j) ≤
      ∑ t ∈ range q.now, 2*q.pAt t * ((births t).card:ℝ) := by
  let o := r.order hph a ha pl
  let W (j : Fin k) (t : ℕ) := if j ∈ births t then 2*q.pAt t else 0
  have hn (j : Fin k) (t : ℕ) (ht : t ∈ range q.now) : 0 ≤ W j t := by
    have := q.price_pos t (mem_range.mp ht).le
    unfold W; split <;> positivity
  have hu (j : Fin k) (hj : j ∈ lowSet o) : o.w j ≤ ∑ t ∈ range q.now, W j t := by
    obtain ⟨i,hi,_,hr,ht,hh,hs,hw⟩ := low_birth r hph ha pl hl.le hj
    refine le_trans ?_ (single_le_sum (hn j) (mem_range.mpr hs))
    unfold W
    rw [show o.w j = _ from hw,ite_eq_left (hb i hi ht hh hr)]
  refine (sum_le_sum hu).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun t ht => ?_
  have he := sum_le_sum_of_subset_of_nonneg (subset_univ (lowSet o))
    (f:=fun j => W j t) (fun j _ _ => hn j t ht)
  refine he.trans_eq ?_
  simp only [W,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  ring

end

variable {s₀ : MaxInput N n k ι} {w₀ : Move s₀.data} {prev : Proposal s₀.q s₀.rows}
  {s : MaxInput N n k κ} {K : Finset (Fin n)} {ρ : Fin k → ℝ}

/-- Successful groups keep their original birth labels. Group indices
may change, and discarded rows need not have a successor. -/
def KeepsBirth (prev : Proposal s₀.q s₀.rows) (s : MaxInput N n k κ) :=
  ∀ i ∈ s.q.I, ∀ j ∈ (s.q.G i).rows,
    ∃ l ∈ prev.labels, j ∈ (prev.proposedGroup l).rows ∧
      (s.q.G i).birth = (prev.proposedGroup l).birth

theorem recent_metadata (hp : prev.phaseOne = false) (ha : 0 < a) (pl : Bool)
    (hn : s.q.now = s₀.q.now+1) (hb : KeepsBirth prev s) :
    ∀ i ∈ s.q.I, ¬(s.q.G i).old N → ∀ j ∈ (s.q.G i).rows,
      j ∈ (prev.order hp a ha pl).recent ∧ (prev.order hp a ha pl).w j = s.q.w i := by
  intro i hi ho j hj
  obtain ⟨l,hl,hj',he⟩ := hb i hi j hj
  have h₁ := s.q.born i hi
  rw [he,hn] at h₁
  have h₂ := (prev.proposed hp).born l hl
  change (prev.proposedGroup l).birth.step + 1 + (prev.proposedGroup l).age = s₀.q.now+1 at h₂
  have hy : ¬ (prev.proposedGroup l).old N := by
    unfold Group.old at ho ⊢
    omega
  have hx := prev.label_eq hl hj'
  refine ⟨mem_filter.mpr ⟨?_,by rw [hx]; exact hy⟩,?_⟩
  · rw [← prev.labels_cover]
    exact mem_biUnion.mpr ⟨l,hl,hj'⟩
  change prev.proposedWeight (prev.labelOf j) = s.q.w i
  rw [hx,Proposal.proposedWeight,Groups.w,Group.recent_weight _ _ _ hy,
    Group.recent_weight _ _ _ ho,he]

theorem retains_signed (u : Signing s₀ w₀ prev) (r : Proposal s.q s.rows)
    (hp : prev.phaseOne = false) (hph : r.phaseOne = false)
    (ha : 0 < s.d.a) (pl : Bool) (ha' : 0 < a) (pl' : Bool)
    (hn : s.q.now = s₀.q.now+1) (hb : KeepsBirth prev s) (hprice : s.q.p = 2*s₀.q.p)
    (hK : K ⊆ prev.F₁) (hrows : s.q.ordinary ⊆ u.ordinary)
    (hρ : ∀ j, 0 < ρ j)
    (hv : ∀ j i, s.d.v j i = if i ∈ K then s₀.d.v j i / ρ j else 0)
    (ht : ∀ j ∈ s.q.ordinary, s.target j = u.nextTarget j / ρ j) :
    Retains (prev.order hp s.d.a ha pl) K (r.order hph a ha' pl') r.F₁
      (lowSet (r.order hph a ha' pl')) := by
  refine retains_proposal r hph ha' pl' ?_ hprice.symm (recent_metadata hp ha pl hn hb)
  intro j hj ho
  obtain ⟨b,he,_,he'⟩ := u.successful_multiple hK (hrows ho) (hρ j) (hv j) (ht j ho)
  rw [he,he' hj,one_smul]
  rfl

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §§9–11. The hypotheses on the marked rows and the actual price history -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Tests
open Finset LateSign Reserved
open scoped Classical
open Slicing.Body (signingConstant signingConstant_pos)
variable {N n k i : ℕ} {ι κ : Type*} {s : MaxInput N n k ι} {w : Move s.data}
  {z : RowWidths N} {r : Proposal s.q s.rows} {I : Finset (Fin n)}
  {P : Height.Params s.data} {o : OrderData N n k}
  {s₀ : MaxInput N n k κ} {prev : Proposal s₀.q s₀.rows}
  {a : Reservation w r I z} {A Λ₀ : ℝ} {X₀ : Finset (Fin k)}

theorem history_ages (hp : prev.phaseOne = false) (ha : 0 < s.d.a) (pl : Bool)
    (hn : s.q.now = s₀.q.now+1) (hb : KeepsBirth prev s) :
    ∀ j ∈ s.q.ordinary, j ∈ (prev.order hp s.d.a ha pl).recent ↔ j ∉ s.q.oldRows := by
  intro j hj
  constructor
  · intro h₀ ho
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp ho
    obtain ⟨hi,hage⟩ := mem_filter.mp hi
    obtain ⟨l,hl,hj',he⟩ := hb i hi j hj
    have h₁ := s.q.born i hi
    rw [he,hn] at h₁
    have h₂ := (prev.proposed hp).born l hl
    change (prev.proposedGroup l).birth.step + 1 + (prev.proposedGroup l).age = s₀.q.now+1 at h₂
    have hh := (mem_filter.mp (show j ∈ prev.recentRows from h₀)).2
    rw [prev.label_eq hl hj'] at hh
    unfold Group.old at hh hage
    omega
  · intro ho
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
    have hu : ¬(s.q.G i).old N :=
      fun h => ho (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,hj⟩)
    exact (recent_metadata hp ha pl hn hb i hi hu j hj).1

theorem scheduled_lambda (phase : Signing.PhaseTwoAt P Λ₀ i)
    (hΛ : L N^220 ≤ Λ₀) (hi : i ≤ horizonTwo N) (hd : P.drad = 1) :
    L N^200 ≤ s.d.Λ := by
  have h : s.d.r = P.drad*s.d.Λ/(9*s.d.p) := P.hr
  rw [hd,one_mul,phase.radius,phase.price,radiusTwo] at h
  have hp : 0 < priceTwo Λ₀ i := phase.price ▸ s.d.p_pos
  exact (lambdaTwo_lower (zero_lt_one.trans_le s.q.hl) s.q.ht hΛ hi).trans_eq
    (div_left_inj' (by positivity : (9:ℝ)*priceTwo Λ₀ i ≠ 0) |>.mp h)

theorem PaymentReady.of_history (hphase : Signing.PhaseTwoAt P Λ₀ i)
    (hΛ : L N^220 ≤ Λ₀) (hi : i ≤ horizonTwo N) (hd : P.drad = 1)
    (hp : prev.phaseOne = false) (pl : Bool)
    (ho : o = prev.order hp s.d.a P.ha pl)
    (hn : s.q.now = s₀.q.now+1) (hb : KeepsBirth prev s)
    {W : ℝ} (hw : 0 ≤ W) (hw' : W ≤ Real.sqrt (T N))
    (hcap : a.incoming.Caps z .lateTwo W)
    (hkeep : ∀ j ∈ (s.q.ordinary \ X₀) ∩ o.B, s.d.p*(s.target j)^2 ≤ L N →
      1/2 ≤ ∑ i ∈ w.F₀, s.d.v j i^2)
    (hface : ∀ i ∉ r.F₁, i ∈ I)
    (hshift : 320*signingConstant ≤ s.c₁*Real.sqrt (T N))
    (hres : 8*(2*(4*signingConstant+a.K)+4) ≤ r.c₁*Real.sqrt (T N))
    (hl : 65*A ≤ T N) (hc : 2*(s.τ+64*s.cp+32) ≤ T N) :
    PaymentReady o a X₀ A := by
  have he := eta_pos (show 1 < T N by linarith only [s.q.ht]) z.hd
  have hT := s.q.tp
  have hT' := Real.sqrt_pos.mpr hT
  have hm : W*eta N z.D ≤ 1 :=
    (mul_le_mul hw' (widths s.q.ht s.q.hl z).1 he.le hT'.le).trans_eq
      (by field_simp)
  refine ⟨?_,⟨_,?_,hcap.ordinary_cap⟩,hkeep,hface,
    (shift_size s.q.ht s.q.hl z hshift).1,(cap_size s.q.ht s.q.hl z a.hK.le hres).2,
    hl.trans ((le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans s.q.hcube),hc,
    gamma_size P hphase.threshold (scheduled_lambda hphase hΛ hi hd)⟩
  · rw [ho]
    exact history_ages hp P.ha pl hn hb
  · change (W*eta N z.D)^2 ≤ 1
    exact pow_le_one₀ (mul_nonneg hw he.le) hm

end Slicing.Paper.Correction.Dyadic.Tests
end
end

@[expose] public section

/-! # §7. Entry into old age in a late proposal -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset OrderData
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {a : ℝ} {j : Fin k}
  {o : OrderData N n k} {K : Finset (Fin n)}

def entry {q : Groups N k ι} {x : RowData n k} (r : Proposal q x) :=
  ((univ \ r.X) \ r.recentRows).filter fun j => ¬(j ∈ r.keep ∧ r.keptOld j)

variable {s : MaxInput N n k ι} (r : Proposal s.q s.rows)
  (hph : r.phaseOne = false) (ha : 0 < a) (pl : Bool)

theorem entry_disjoint : Disjoint (lowSet (r.order hph a ha pl)) (entry r) :=
  disjoint_left.mpr fun _ hj he => (mem_sdiff.mp (mem_filter.mp he).1).2 (low_subset _ hj)

theorem entry_label (hl : s.q.lateStart ≤ s.q.now) (hj : j ∈ entry r) :
    ∃ i ∈ s.q.I, j ∈ (r.retained i).rows ∧ ¬(s.q.G i).old N ∧
      (r.order hph a ha pl).w j = s.q.w i ∧
      (r.order hph a ha pl).f j < 1/L N := by
  obtain ⟨hm,hn⟩ := mem_filter.mp hj
  obtain ⟨hu,hr⟩ := mem_sdiff.mp hm
  have hx := (mem_sdiff.mp hu).2
  obtain ⟨hi,hj'⟩ := r.label_mem hx
  have hf : (r.order hph a ha pl).f j < 1/L N := by
    apply lt_of_not_ge
    intro h
    have h₁ : (r.order hph a ha true).fend = 1/L N := by simp [fend,Proposal.order]
    exact hr (r.recent_of_cutoff hph (Nat.le_succ_of_le hl) ha true hx (h₁.trans_le h))
  cases he : r.labelOf j with
  | inl i =>
    rw [he] at hi hj'
    have hi' := (r.left_label.mp hi).1
    obtain ⟨ho,hk⟩ : j ∈ (s.q.G i).rows ∧ j ∈ r.keep := mem_inter.mp hj'
    have hy : ¬(s.q.G i).old N := fun ho' => hn ⟨hk,hl,i,hi',ho,ho'⟩
    refine ⟨i,hi',hj',hy,?_,hf⟩
    change r.proposedWeight (r.labelOf j) = s.q.w i
    rw [he,r.proposed_left,ite_eq_right (fun h => hy h.2),mul_one]
  | inr h =>
    exact False.elim (hr (mem_filter.mpr ⟨hu,by
      rw [he]
      change ¬ oldAge N ≤ 0
      exact not_le_of_gt (Nat.ceil_pos.mpr (mul_pos (by norm_num) s.q.tp))⟩))

theorem retains_entry (hl : s.q.lateStart ≤ s.q.now) (hK : o.Agrees K s)
    (hp : o.p = s.q.p)
    (hg : ∀ i ∈ s.q.I, ¬(s.q.G i).old N → ∀ j ∈ (s.q.G i).rows,
      j ∈ o.recent ∧ o.w j = s.q.w i) :
    Retains o K (r.order hph a ha pl) r.F₁
      (lowSet (r.order hph a ha pl) ∪ entry r) := by
  intro j hj
  rcases mem_union.mp hj with hj|hj
  · exact retains_proposal r hph ha pl hK hp hg j hj
  obtain ⟨i,hi,hr,hn,hw,hf⟩ := entry_label r hph ha pl hl hj
  obtain ⟨hm,he⟩ := hg i hi hn j (r.mem_retained.mp hr).1
  refine ⟨hm,?_,retained_sq r hph ha pl hK hi hr hm⟩
  rw [OrderData.f,hw,← he] at hf
  change o.w j/(2*s.q.p) < 1/L N at hf
  rw [OrderData.f,hp]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hf.le
    (by norm_num : (0:ℝ) ≤ 2) |>.trans_eq (by ring))

theorem entry_bound {C : ℝ} (h : o.Prepared C)
    (hl : s.q.lateStart ≤ s.q.now) (hK : o.Agrees K s)
    (hp : o.p = s.q.p)
    (hg : ∀ i ∈ s.q.I, ¬(s.q.G i).old N → ∀ j ∈ (s.q.G i).rows,
      j ∈ o.recent ∧ o.w j = s.q.w i) :
    remaining (r.order hph a ha pl) r.F₁ +
      (∑ j ∈ entry r, onSq (r.order hph a ha pl) r.F₁ j) ≤
      remaining o K + 2*max 1 C*(o.p*o.Q) :=
  low_and_old h (entry_disjoint r hph ha pl) (retains_entry r hph ha pl hl hK hp hg)

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §7. Summed old-age entries, including the first late input -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset OrderData
open scoped Classical
variable {N n k m : ℕ} {ι κ : Type*} {a : ℝ} {j : Fin k}

section
variable {s : MaxInput N n k ι} (r : Proposal s.q s.rows)
  (hph : r.phaseOne = false) (ha : 0 < a) (pl : Bool)

/-- Unlike the estimate for a member of o.recent, this includes old proposals. -/
theorem all_mass (hj : j ∉ r.X) :
    onSq (r.order hph a ha pl) r.F₁ j ≤ r.C * (r.order hph a ha pl).w j := by
  obtain ⟨hi,hr⟩ := r.label_mem hj
  let o := r.order hph a ha pl
  let z := r.preparedRow j
  have hw : 0 < o.w j := (r.proposed hph).weight_pos _ hi
  have hc := r.rows.constants.2
  have h₀ := single_le_sum (f:=fun i => (∑ l, r.preparedRow i l * z l)^2)
    (fun _ _ => sq_nonneg _) hr
  have h₁ := h₀.trans (r.prepared_frame hph _ hi z)
  change (∑ l, z l*z l)^2 ≤ r.C * o.w j * ∑ l, z l^2 at h₁
  simp_rw [← sq] at h₁
  have h₂ : onSq o r.F₁ j ≤ ∑ l, z l^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ r.F₁) (fun _ _ _ => sq_nonneg _)
  refine h₂.trans ?_
  by_cases hh : 0 < ∑ l, z l^2
  · rw [sq] at h₁
    exact le_of_mul_le_mul_right h₁ hh
  exact (le_of_not_gt hh).trans (mul_pos hc hw).le

theorem first_entry (hl : s.q.lateStart = s.q.now+1)
    (I : Finset κ) (W : κ → ℝ) (R : κ → Finset (Fin k))
    (hw : ∀ t ∈ I, 0 ≤ W t)
    (hb : ∀ l ∈ r.labels, ∃ t ∈ I, (r.proposedGroup l).rows ⊆ R t ∧
      (r.proposedGroup l).birth.weight N = W t) :
    remaining (r.order hph a ha pl) r.F₁ +
      (∑ j ∈ entry r, onSq (r.order hph a ha pl) r.F₁ j) ≤
      r.C * ∑ t ∈ I, W t * ((R t).card:ℝ) := by
  let o := r.order hph a ha pl
  let H := lowSet o ∪ entry r
  have hx (j : Fin k) (hj : j ∈ H) : j ∉ r.X := by
    rcases mem_union.mp hj with hr|he
    · exact (mem_sdiff.mp (mem_filter.mp (show j ∈ r.recentRows from low_subset _ hr)).1).2
    exact (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
  let w (j : Fin k) (t : κ) := if j ∈ R t then W t else 0
  have hn (j : Fin k) (t : κ) (ht : t ∈ I) : 0 ≤ w j t := by
    unfold w;split
    · exact hw t ht
    exact le_rfl
  have hu (j : Fin k) (hj : j ∈ H) : o.w j ≤ ∑ t ∈ I, w j t := by
    obtain ⟨hi,hr⟩ := r.label_mem (hx j hj)
    obtain ⟨t,ht,hs,he⟩ := hb _ hi
    refine le_trans ?_ (single_le_sum (hn j) ht)
    change r.proposedWeight (r.labelOf j) ≤ _
    unfold w
    rw [ite_eq_left (hs hr),Proposal.proposedWeight,hl,Nat.sub_self,
      Group.early_weight,he]
  rw [remaining,← sum_union (entry_disjoint r hph ha pl)]
  have h₁ := sum_le_sum (s:=H) (fun j hj => all_mass r hph ha pl (hx j hj))
  rw [← mul_sum] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ((sum_le_sum hu).trans ?_) r.rows.constants.2.le)
  rw [sum_comm]
  refine sum_le_sum fun t ht => ?_
  have h₂ := sum_le_sum_of_subset_of_nonneg (subset_univ H)
    (f:=fun j => w j t) (fun j _ _ => hn j t ht)
  refine h₂.trans_eq ?_
  simp only [w,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  ring

end

/-- The age-entry mass on any late prefix. The transition estimate is
`entry_bound`, and the first term is covered by `first_entry`. -/
theorem entry_prefix {C M : ℝ} {o : ℕ → OrderData N n k} {F K : ℕ → Finset (Fin n)}
    {E : ℕ → Finset (Fin k)} (hk : ∀ i < m, K i ⊆ F i)
    (he : 0 ≤ M) (h0 : 0 < m → remaining (o 0) (F 0) +
      (∑ j ∈ E 0, onSq (o 0) (F 0) j) ≤ C*M)
    (ht : ∀ i, i+1 < m → remaining (o (i+1)) (F (i+1)) +
        (∑ j ∈ E (i+1), onSq (o (i+1)) (F (i+1)) j) ≤
        remaining (o i) (K i) + 2*max 1 C*((o i).p*(o i).Q)) :
    (∑ i ∈ range m, ∑ j ∈ E i, onSq (o i) (F i) j) ≤
      2*max 1 C * (M + ∑ i ∈ range m, (o i).p*(o i).Q) := by
  let f (i : ℕ) := ∑ j ∈ E i, onSq (o i) (F i) j
  let g (i : ℕ) := (o i).p*(o i).Q
  have hu (i : ℕ) (hi : i < m) : remaining (o i) (K i) ≤ remaining (o i) (F i) :=
    sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (hk i hi) (fun _ _ _ => sq_nonneg _)
  have hx (i : ℕ) (hi : i < m) :
      (∑ s ∈ range (i+1), f s) + remaining (o i) (F i) ≤
        C*M + 2*max 1 C * ∑ s ∈ range i, g s := by
    induction i with
    | zero => simpa [f,add_comm] using h0 hi
    | succ i ih =>
      have hlt : i < m := Nat.lt_of_succ_lt hi
      have h₁ := ih hlt
      have h₂ : remaining (o (i+1)) (F (i+1)) + f (i+1) ≤
          remaining (o i) (K i) + 2*max 1 C * g i := ht i hi
      rw [sum_range_succ,sum_range_succ g]
      linarith only [hu i hlt,h₁,h₂]
  cases m with
  | zero => simp only [range_zero,sum_empty,add_zero]; positivity
  | succ i =>
    have h₂ := mul_le_mul_of_nonneg_right
      (by linarith only [le_max_right (1:ℝ) C,le_max_left (1:ℝ) C] : C ≤ 2*max 1 C) he
    have h₃ : (∑ s ∈ range i, g s) ≤ (∑ s ∈ range (i+1), g s) := by
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (mul_nonneg (o i).pp.le (o i).Q_nn)
    rw [mul_add]
    exact (le_add_of_nonneg_right (remaining_nn (o i) (F i))).trans
      ((hx i (Nat.lt_succ_self _)).trans
        (add_le_add h₂ (mul_le_mul_of_nonneg_left h₃ (by positivity))))

end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §7. Late preparations in the original order

A preparation consists of a proposed assignment and schedule data. A stop
is the record furnished by the simultaneous column deletion algorithm.
There is no a priori estimate involving either Pstar or Jstar in the record.
-/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic
open Finset OrderData
open scoped Classical
variable {N n k m : ℕ} {ι κ : Type*} {C D : ℝ}

structure Preparation (N n k : ℕ) (ι : Type*) where
  s : MaxInput N n k ι
  r : Proposal s.q s.rows
  phase : r.phaseOne = false
  late : s.q.lateStart ≤ s.q.now+1
  a : ℝ
  pos : 0 < a
  lower : 1/L N ≤ a
  upper : a ≤ 1/T N
  plateau : Bool
  final : Bool
  later : final = true → plateau = false

namespace Preparation
variable (p : Preparation N n k ι)
def o := p.r.order p.phase p.a p.pos p.plateau
def old := (univ \ p.r.X) \ p.r.recentRows

theorem prepared : p.o.Prepared p.r.C :=
  p.r.order_prepared p.phase p.late p.a p.pos p.plateau

structure Stop (hD : 1 < D) where
  d : Dyadic p.o
  K : Finset (Fin n)
  t : ℕ
  e : Fin t ↪ Fin p.r.F₁.card
  sub : K ⊆ p.r.F₁
  face : K = univ.map (e.trans (p.r.F₁.orderEmbOfFin rfl).toEmbedding)
  matrix : (d.paddedChain hD K).A = p.o.restrict K
  tests : ∀ i, ((d.beforeFace hD p.r.F₁).face e).tests (eta N D/L N^2) i +
      (d.more hD p.r.F₁ p.final p.old).score e i ≤ 1
  decrease : let f := d.beforeFace hD p.r.F₁
             let u := eta N D/L N^2
             let q := d.more hD p.r.F₁ p.final p.old
             ((p.r.F₁ \ K).card:ℝ) ≤ (f.potential u - (f.face e).potential u) +
               (q.pot (Function.Embedding.refl _) - q.pot e)

theorem stop (hD : 1 < D) : Nonempty (p.Stop hD) := by
  obtain ⟨d⟩ := exists_order p.o p.lower
  obtain ⟨K,t,e,hs,ha,_,ht,_,_,he,hc⟩ := d.halt_ambient hD p.final p.r.F₁ p.old
  exact ⟨⟨d,K,t,e,hs,he,ha,ht,hc⟩⟩

variable {p} {hD : 1 < D} (v : p.Stop hD)

theorem Stop.single (hc : p.r.C ≤ L N) (hT : T N^300 ≤ L N) :
    ((p.r.F₁ \ v.K).card:ℝ) ≤ L N * listSq p.o p.r.F₁ v.K p.old +
      L N/eta N D^2 * listSq p.o p.r.F₁ v.K (p.o.recent \ p.o.C) +
      singleBound p.o D p.r.C p.final v.K :=
  v.d.count_survivors hD p.r.F₁ p.final p.old v.e v.sub v.face p.prepared
    hc p.lower p.upper p.s.q.hm' hT p.later v.decrease

/-- A step to the next input. Group indices are allowed to change. -/
structure Across (p' : Preparation N n k κ) where
  w : Move p.s.data
  u : Signing p.s w p.r
  ρ : Fin k → ℝ
  pos : ∀ j, 0 < ρ j
  next : p'.s.q.now = p.s.q.now+1
  late : p'.s.q.lateStart = p.s.q.lateStart
  price : p'.s.q.p = 2*p.s.q.p
  birth : KeepsBirth p.r p'.s
  rows : p'.s.q.ordinary ⊆ u.ordinary
  coeff : ∀ j i, p'.s.d.v j i = if i ∈ v.K then p.s.d.v j i / ρ j else 0
  target : ∀ j ∈ p'.s.q.ordinary, p'.s.target j = u.nextTarget j / ρ j

variable {v} {p' : Preparation N n k κ} (x : Across v p')

include x
theorem Across.agree : p.o.Agrees v.K p'.s := by
  intro j hj ho
  obtain ⟨b,he,_,he'⟩ := x.u.successful_multiple v.sub (x.rows ho) (x.pos j)
    (x.coeff j) (x.target j ho)
  rw [he,he' hj,one_smul]
  rfl

theorem Across.retain : Retains p.o v.K p'.o p'.r.F₁ (lowSet p'.o) :=
  retains_proposal p'.r p'.phase p'.pos p'.plateau x.agree x.price.symm
    (recent_metadata p.phase p.pos p.plateau x.next x.birth)

theorem Across.enter :
    remaining p'.o p'.r.F₁ + (∑ j ∈ entry p'.r, onSq p'.o p'.r.F₁ j) ≤
      remaining p.o v.K + 2*max 1 p.r.C*(p.o.p*p.o.Q) :=
  entry_bound p'.r p'.phase p'.pos p'.plateau p.prepared
    (by rw [x.late,x.next]; exact p.late) x.agree x.price.symm
    (recent_metadata p.phase p.pos p.plateau x.next x.birth)

end Preparation
end Slicing.Paper.Correction.Dyadic
end
end

@[expose] public section

/-! # §6. On late inputs the steep mark and the target floor suffice
for ordinary rows. No survival condition on the ordinary normal on F₁
is needed. -/
noncomputable section
namespace Slicing.Paper.FallMoments
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι} {w : Move s.data}
    {r : Proposal s.q s.rows} {j : Fin k} {X₀ H : Finset (Fin k)}

theorem target_lower (h : s.late = true) (hC : r.C ≤ L N)
    (hp : 8*(r.C*s.q.p*s.q.mStar) ≤ (N:ℝ)^6) (hj : j ∈ s.q.ordinary) :
    1/(N:ℝ)^4 ≤ s.target j := by
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  have hw := s.q.weight_pos _ hi
  have hs : ({i} : Finset ι) ⊆ s.q.eligible :=
    singleton_subset_iff.mpr (mem_filter.mpr ⟨hi,Or.inr (s.late_iff.mp h)⟩)
  have hw' := s.q.total_weights hs
  rw [sum_singleton] at hw'
  have ht : 0 < s.target j := (r.rows.eq1 i hi).positive _ hj
  have hc := r.rows.constants.2
  have hl : 1/Real.sqrt (s.q.w i) ≤ r.C*s.target j := (r.rows.eq1 i hi).target _ hj
  have hn : 0 < (N:ℝ) := by
    have h : N ≠ 0 := by
      intro he
      have hl := s.q.hl
      norm_num [L,he] at hl
    positivity
  have h₀ : L N ≤ (N:ℝ) := (Real.log_le_sub_one_of_pos hn).trans (sub_le_self _ zero_le_one)
  have h₂ : 2 ≤ (N:ℝ) := by
    linarith only [s.q.ht,(le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans
      (s.q.hcube.trans h₀)]
  have h₁ : r.C^2*s.q.w i ≤ ((N:ℝ)^4)^2 := by
    have h₃ : r.C*s.q.w i ≤ 2*(N:ℝ)^6 := by
      linarith only [mul_le_mul_of_nonneg_left hw' hc.le,hp,mul_nonneg hc.le hw.le]
    rw [sq,mul_assoc]
    exact (mul_le_mul (hC.trans h₀) h₃ (mul_nonneg hc.le hw.le) hn.le).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (by positivity :
          0 ≤ (N:ℝ)^6)) hn.le).trans_eq (by ring))
  have he : r.C*Real.sqrt (s.q.w i) ≤ (N:ℝ)^4 :=
    le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt hw.le]; exact h₁) (by positivity)
  rw [div_le_iff₀ (by positivity)] at hl ⊢
  exact hl.trans ((show r.C*s.target j*Real.sqrt (s.q.w i) =
    s.target j*(r.C*Real.sqrt (s.q.w i)) by ring).trans_le (mul_le_mul_of_nonneg_left he ht.le))


theorem survival (h : s.late = true) (hC : r.C ≤ L N)
    (hp : 8*(r.C*s.q.p*s.q.mStar) ≤ (N:ℝ)^6) (hc : 4/r.c₁ ≤ T N)
    (he : s.d.ε = 1/(N:ℝ)^10)
    (hs : ((s.q.ordinary ∪ H).filter fun j =>
      w.fall (s.q.ordinary ∪ H) j ∧ s.q.mStar ≤ w.Z j) ⊆ X₀) :
    Survival w X₀ := by
  intro j hj hf
  obtain ⟨ho,hx⟩ := mem_sdiff.mp hj
  have hz : w.Z j < s.q.mStar :=
    lt_of_not_ge fun hu => hx (hs (mem_filter.mpr
      ⟨mem_union_left _ ho,⟨mem_union_left _ ho,hf.2⟩,hu⟩))
  have hn : 0 < (N:ℝ) := by
    have h : N ≠ 0 := by
      intro he
      have hl := s.q.hl
      norm_num [L,he] at hl
    positivity
  have h₀ : L N ≤ (N:ℝ) := (Real.log_le_sub_one_of_pos hn).trans (sub_le_self _ zero_le_one)
  have h₁ : 1 ≤ (N:ℝ) := s.q.hl.trans h₀
  have hT : T N ≤ (N:ℝ) := (le_self_pow₀ s.q.tg (by decide : (3:ℕ) ≠ 0)).trans
    (s.q.hcube.trans h₀)
  have hM := s.q.star_le.trans (pow_le_pow_left₀ (zero_le_one.trans s.q.hl) h₀ 2)
  have hlow : 4*s.q.mStar*s.d.ε ≤ |s.d.ell j| := by
    have h₄ : 4/(N:ℝ) ≤ r.c₁ := (div_le_iff₀' hn).mpr
      ((div_le_iff₀ r.rows.constants.1).mp (hc.trans hT))
    refine le_trans ?_ ((mul_le_mul h₄ (target_lower h hC hp ho) (by positivity)
      r.rows.constants.1.le).trans (r.rows.ordinary_target ho).2)
    rw [he]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num :
      (0:ℝ) ≤ 4)) (by positivity : 0 ≤ 1/(N:ℝ)^10)).trans ?_
    field_simp
    exact one_le_pow₀ h₁


  have hep := s.d.eps_pos
  have hscore : w.g j = s.d.ell j + s.d.v j ⬝ᵥ w.Dstar := w.g_eq j
  have hfall : |w.g j| < |s.d.ell j|/2 := hf.2
  have hu := abs_add_le (w.g j) (-(s.d.v j ⬝ᵥ w.Dstar))
  rw [hscore,add_neg_cancel_right,abs_neg,← hscore] at hu
  by_contra! hg
  have hroot : Real.sqrt ((w.g j)^2+s.d.ε^2) ≤ 2*s.d.ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hh := pow_le_pow_left₀ (abs_nonneg _) hg.le 2
    rw [sq_abs] at hh
    linarith only [hh,sq_nonneg s.d.ε]
  change |s.d.v j ⬝ᵥ w.Dstar| / Real.sqrt ((w.g j)^2+s.d.ε^2) < s.q.mStar at hz
  have hz' := ((div_lt_iff₀ (by positivity)).mp hz).trans_le
    (mul_le_mul_of_nonneg_left hroot (zero_le_one.trans s.q.star_ge))
  linarith only [hlow,hu,hfall,hz']

end Slicing.Paper.FallMoments
end
end

@[expose] public section

/-! # §8. Initial marks in (42)
Only the first deletions, the level lists and the incoming rows enter these sets.
In particular none of the definitions depends on the final signed choice. -/
noncomputable section
namespace Slicing.Paper.LateMarks
open Finset Matrix
open scoped Classical
variable {N n k : ℕ} {ι : Type*} {s : MaxInput N n k ι}
  (o : OrderData N n k) (w : Move s.data) (e : s.q.Exceptions s.rows)
  (r : Proposal s.q s.rows)

def steep := (s.q.ordinary ∪ e.prot).filter fun j =>
  w.fall (s.q.ordinary ∪ e.prot) j ∧ s.q.mStar ≤ w.Z j
def lost := e.unprotected.filter fun j => (∑ i ∈ r.F₁, (s.d.v j i)^2) < 1/4
def lowFalls := s.q.ordinary.filter fun j => w.fall s.q.ordinary j ∧ s.q.rowRatio j < o.fend
def denseLost := (s.q.ordinary ∩ o.B).filter fun j =>
  s.d.p*(s.target j)^2 ≤ L N ∧ (∑ i ∈ w.F₀, (s.d.v j i)^2) < 1/2
def initial := e.deferred ∪
  (r.I s.q.mStar ∪ steep w e ∪ lost e r ∪ lowFalls o w ∪ denseLost o w)
def falls := (s.q.ordinary \ initial o w e r).filter fun j => w.fall s.q.ordinary j

theorem first : r.I s.q.mStar ⊆ initial o w e r := by
  unfold initial
  simp only [subset_iff,mem_union]; tauto
theorem steep_sub : steep w e ⊆ initial o w e r := by
  unfold initial
  simp only [subset_iff,mem_union]; tauto
theorem deferred_sub : e.deferred ⊆ initial o w e r := subset_union_left

theorem survival (hl : s.late = true) (hC : r.C ≤ L N)
    (hp : 8*(r.C*s.q.p*s.q.mStar) ≤ (N:ℝ)^6) (hc : 4/r.c₁ ≤ T N)
    (he : s.d.ε = 1/(N:ℝ)^10) :
    FallMoments.Survival w (initial o w e r) :=
  FallMoments.survival (H := e.prot) hl hC hp hc he (steep_sub o w e r)

theorem norm {X : Finset (Fin k)} (h : initial o w e r ⊆ X) :
    ∀ j ∈ e.unprotected \ X, 1/4 ≤ ∑ i ∈ r.F₁, (s.d.v j i)^2 := by
  intro j hj
  obtain ⟨hu,hx⟩ := mem_sdiff.mp hj
  refine le_of_not_gt fun hn => hx (h ?_)
  have hm : j ∈ lost e r := mem_filter.mpr ⟨hu,hn⟩
  unfold initial
  simp only [mem_union]; tauto

theorem low {X : Finset (Fin k)} (h : initial o w e r ⊆ X) :
    ∀ j ∈ s.q.ordinary, w.fall s.q.ordinary j → s.q.rowRatio j < o.fend → j ∈ X := by
  intro j hj hf hl
  have hm : j ∈ lowFalls o w := mem_filter.mpr ⟨hj,hf,hl⟩
  apply h
  unfold initial
  simp only [mem_union]; tauto

theorem dense_norm {X : Finset (Fin k)} (h : initial o w e r ⊆ X) :
    ∀ j ∈ (s.q.ordinary \ X) ∩ o.B, s.d.p*(s.target j)^2 ≤ L N →
      1/2 ≤ ∑ i ∈ w.F₀, (s.d.v j i)^2 := by
  intro j hj hp
  obtain ⟨hj,hb⟩ := mem_inter.mp hj
  obtain ⟨ho,hx⟩ := mem_sdiff.mp hj
  exact le_of_not_gt fun hn => hx (h (mem_union_right _ (mem_union_right _
    (mem_filter.mpr ⟨mem_inter.mpr ⟨ho,hb⟩,hp,hn⟩))))

end Slicing.Paper.LateMarks
end
end

@[expose] public section

/-! # §§7–9. The incoming weights and the surviving signed face -/
noncomputable section
namespace Slicing.Paper.Correction.Dyadic.Preparation.Across
open Finset Tests LiftEnergy Reserved
open scoped Classical
variable {N n k : ℕ} {ι κ : Type*} {p : Preparation N n k ι} {p' : Preparation N n k κ}
  {D : ℝ} {hD : 1 < D} {v : p.Stop hD} (x : Across v p')
  {w : Move p'.s.data} {e : p'.s.q.Exceptions p'.s.rows}

include x
theorem ratio (hCd : p'.s.q.Cd = p.s.q.Cd) {j : Fin k} (hj : j ∈ p'.s.q.ordinary) :
    p'.s.q.rowRatio j = p.o.f j := by
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  obtain ⟨l,hl,hj',hb⟩ := x.birth i hi j hj
  have h₁ := p'.s.q.born i hi
  rw [hb,x.next] at h₁
  have h₂ := (p.r.proposed p.phase).born l hl
  change (p.r.proposedGroup l).birth.step + 1 + (p.r.proposedGroup l).age = p.s.q.now+1 at h₂
  have he : (p'.s.q.G i).age = (p.r.proposedGroup l).age := by omega
  rw [p'.s.q.rowRatio_eq p'.r.rows hi hj,x.price]
  change _ = p.r.proposedWeight (p.r.labelOf j) / (2*p.s.q.p)
  rw [p.r.label_eq hl hj',Groups.w,Proposal.proposedWeight,Group.weight,Group.weight,
      Group.updates,Group.updates,Groups.lateSteps,x.next,x.late,hCd,hb,he]

omit x in
theorem order_eq (ha : p.a = p'.s.d.a) (P : Height.Params p'.s.data) :
    p.o = p.r.order p.phase p'.s.d.a P.ha p.plateau := by
  unfold o
  congr

theorem faceRows (hCd : p'.s.q.Cd = p.s.q.Cd)
    (hm : LateMarks.initial p.o w e p'.r ⊆ p'.r.X) :
    FaceRows p.o v.K p.old w p'.r := by
  refine ⟨x.agree,?_,?_⟩
  · intro j hj hn
    have ho := (mem_sdiff.mp hj).1
    obtain ⟨b,hb,hb',_⟩ := x.u.successful_multiple v.sub (x.rows ho)
      (x.pos j) (x.coeff j) (x.target j ho)
    exact ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(x.u.mem_ordinary.mp
      (x.rows ho)).1⟩,hn⟩,b,hb,hb'⟩
  · intro j hj
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    obtain ⟨ho,hx⟩ := mem_sdiff.mp hj
    have hc : p.o.fend ≤ p.o.f j := le_of_not_gt (fun hp => hx
      (LateMarks.low p.o w e p'.r hm j ho hf (by rw [x.ratio hCd ho]; exact hp)))
    exact mem_filter.mpr ⟨p.r.recent_of_cutoff p.phase p.late p.pos p.plateau
      (x.u.mem_ordinary.mp (x.rows ho)).1 hc,hc⟩

end Slicing.Paper.Correction.Dyadic.Preparation.Across
end
end
