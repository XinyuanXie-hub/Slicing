module

public import Slicing.StopLogCompare

@[expose] public section

/-!
# A one-dimensional strip estimate for §6

The two poles outside the strip give a positive barrier. A positive
regularization makes each term globally smooth, with a nonpositive
Laplacian inside the strip. The bound at the center survives when
the regularization goes to zero. All arguments are deterministic.
-/

noncomputable section
namespace Slicing.Strip
open StopLog Finset

def line : Factor 1 1 := fun _ _ => 1

/-- Positive regularization of the Poisson kernel. -/
def radius (δ s w : ℝ) := s^2 + w^2 + δ^2

theorem radius_pos {δ : ℝ} (hd : 0 < δ) (s w : ℝ) : 0 < radius δ s w := by
  unfold radius
  positivity

def K (δ s w : ℝ) := w / radius δ s w

theorem kernel_second {δ : ℝ} (hd : 0 < δ) (s w a b : ℝ) :
    Second (fun t => K δ (s+t*a) (w+t*b))
      ((-w * (2*(a^2+b^2)) * radius δ s w
        - 2 * (b * radius δ s w - w*(2*s*a+2*w*b)) * (2*s*a+2*w*b))
       / (radius δ s w)^3) := by
  let u (t : ℝ) := s+t*a
  let v (t : ℝ) := w+t*b
  let R (t : ℝ) := radius δ (u t) (v t)
  let r (t : ℝ) := 2*(u t)*a + 2*(v t)*b
  have hu (t : ℝ) : HasDerivAt u a t := by
    simpa [u] using ((hasDerivAt_id' t).mul_const a).const_add s
  have hv (t : ℝ) : HasDerivAt v b t := by
    simpa [v] using ((hasDerivAt_id' t).mul_const b).const_add w
  have hR (t : ℝ) : HasDerivAt R (r t) t := by
    simpa [r,R,radius] using (((hu t).fun_pow 2).fun_add ((hv t).fun_pow 2)).add_const (δ^2)
  have hr : HasDerivAt r (2*(a^2+b^2)) 0 := by
    rw [show 2*(a^2+b^2) = 2*a*a + 2*b*b by ring]
    exact (((hu 0).const_mul 2).mul_const a).fun_add (((hv 0).const_mul 2).mul_const b)
  have h₀ : 0 < R 0 := radius_pos hd _ _
  have h₁ : R 0 = radius δ s w := by simp [R,u,v]
  have h₂ : r 0 = 2*s*a+2*w*b := by simp [r,u,v]
  have h₃ : v 0 = w := by simp [v]
  refine ⟨fun t => (b*R t - v t*r t) / (R t)^2,fun t =>
    (hv t).fun_div (hR t) (radius_pos hd _ _).ne',?_⟩
  have h := (((hR 0).const_mul b).fun_sub ((hv 0).fun_mul hr)).fun_div
    ((hR 0).fun_pow 2) (pow_ne_zero 2 h₀.ne')
  convert h using 1
  simp only [h₁,h₂,h₃,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have hn := radius_pos hd s w
  field_simp
  ring

/-- Horizontal and vertical second derivatives at a translated point. -/
theorem kernel_trace {δ : ℝ} (hd : 0 < δ) (a : ℝ) (x : Space 1) (y : ℝ) :
    Trace line x y (fun z t => K δ (z 0+a) (t+δ))
      ((-8 * (y+δ) * δ^2) / (radius δ (x 0+a) (y+δ))^3) := by
  have hv := kernel_second hd (x 0+a) (y+δ) 0 1
  have hx := kernel_second hd (x 0+a) (y+δ) 1 0
  simp only [mul_zero,add_zero,mul_one] at hv hx
  have v : (fun t => K δ (x 0+a) (y+t+δ)) = fun t => K δ (x 0+a) (y+δ+t) := by
    funext t; rw [add_right_comm y t δ]
  have w (l : Fin 1) : (fun t => K δ (dir line x l t 0+a) (y+δ)) =
      fun t => K δ (x 0+a+t) (y+δ) := by
    funext t; simp only [dir,line,mul_one,add_right_comm (x 0) t a]
  rw [← v] at hv
  refine ⟨_, _, hv, fun l => (w l).symm ▸ hx, ?_⟩
  rw [Fin.sum_univ_one]
  unfold radius
  ring

def barrier (δ m s y : ℝ) :=
  2*m * (K δ (s+m) (y+δ) + K δ (s+ -m) (y+δ))

theorem barrier_trace {δ m : ℝ} (hd : 0 < δ) (hm : 0 ≤ m) (x : Space 1) {y : ℝ}
    (hy : 0 ≤ y) :
    ∃ L, Trace line x y (fun z t => barrier δ m (z 0) t) L ∧ L ≤ 0 := by
  refine ⟨_, ((kernel_trace hd m x y).add (kernel_trace hd (-m) x y)).mul (2*m), ?_⟩
  have hn (t : ℝ) : (-8 * (y+δ) * δ^2)/(radius δ t (y+δ))^3 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by
      rw [neg_mul, neg_mul]
      exact neg_nonpos.mpr (by positivity))
      (pow_nonneg (radius_pos hd _ _).le _)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (add_nonpos (hn _) (hn _))



theorem barrier_nonneg {δ m s y : ℝ} (hd : 0 < δ) (hm : 0 ≤ m) (hy : 0 ≤ y) :
    0 ≤ barrier δ m s y := by
  unfold barrier K radius
  positivity

theorem barrier_side {δ m s y : ℝ} (hd : 0 < δ) (hd' : 2*δ ≤ m)
    (hs : |s| = m) (hy : 0 ≤ y) (hy' : y ≤ m) :
    1 ≤ barrier δ m s y := by
  have hm : 0 < m := by linarith
  have h : 1 ≤ 2*m * K δ 0 (y+δ) := by
    rw [K, ← mul_div_assoc, le_div_iff₀ (radius_pos hd _ _), one_mul]
    unfold radius
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy') (show 0 ≤ y+δ by positivity),
      mul_le_mul_of_nonneg_right hd' (show 0 ≤ y+δ by positivity),mul_nonneg hy hd.le]
  unfold barrier
  rw [mul_add]
  rcases (abs_eq hm.le).mp hs with rfl | hneg
  · rw [add_neg_cancel]
    exact le_add_of_nonneg_of_le (by unfold K radius; positivity) h
  · rw [hneg, neg_add_cancel]
    exact le_add_of_le_of_nonneg h (by unfold K radius; positivity)

theorem barrier_top {δ m s : ℝ} (hd : 0 < δ) (hd' : 2*δ ≤ m) (hs : |s| ≤ m) :
    1 ≤ barrier δ m s m := by
  have hA := radius_pos hd (s+m) (m+δ)
  have hB := radius_pos hd (s+ -m) (m+δ)
  have hm : 0 < m := by linarith
  let A := radius δ (s+m) (m+δ)
  let B := radius δ (s+ -m) (m+δ)
  have hsum : A+B ≤ 8*m*(m+δ) := by
    unfold A B radius
    have ht : s^2 ≤ m^2 := by simpa using pow_le_pow_left₀ (abs_nonneg s) hs 2
    nlinarith only [ht, mul_le_mul_of_nonneg_right hd' hd.le,
      mul_nonneg hm.le hd.le, sq_nonneg m]
  have h : A*B ≤ 2*m*(m+δ)*(A+B) := by
    nlinarith only [sq_nonneg (A-B), mul_le_mul_of_nonneg_right hsum
      (show 0 ≤ A+B from (add_pos hA hB).le)]
  change 1 ≤ 2*m*((m+δ)/A + (m+δ)/B)
  have hA' : 0 < A := hA
  have hB' : 0 < B := hB
  field_simp
  linarith only [h]

theorem barrier_center {δ m : ℝ} (hd : 0 < δ) (hm : 0 < m) :
    barrier δ m 0 1 ≤ 4*(1+δ)/m := by
  have hk (s : ℝ) (h : s^2 = m^2) :
      K δ s (1+δ) ≤ (1+δ)/m^2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    unfold radius
    rw [h]
    linarith only [sq_nonneg (1+δ), sq_nonneg δ]
  unfold barrier
  simp only [zero_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add (hk m rfl) (hk (-m) (neg_sq _)))
    (show 0 ≤ 2*m by positivity)).trans_eq ?_
  field_simp
  ring


/-- A maximum principle in the strip with one allowance on the bottom,
and a separate, possibly larger, allowance on the top and sides. -/
theorem estimate (F : ℝ → ℝ → ℝ) {B P m : ℝ} (hm : 1 ≤ m) (hB : 0 ≤ B)
    (hc : Continuous (fun p : Space 1 × ℝ => F (p.1 0) p.2))
    (ht : ∀ x y, |x 0| ≤ m → 0 ≤ y → y ≤ m →
      ∃ L, Trace line x y (fun z t => F (z 0) t) L ∧ 0 ≤ L)
    (hlo : ∀ s, |s| ≤ m → F s 0 ≤ P)
    (hbd : ∀ s y, |s| ≤ m → 0 ≤ y → y ≤ m →
      (y = m ∨ |s| = m) → F s y ≤ P+B) :
    F 0 1 ≤ P + 4*B/m := by
  have hm' := zero_lt_one.trans_le hm
  have hlim (δ : ℝ) (hd : 0 < δ) (hd' : 2*δ ≤ m) :
      F 0 1 - P ≤ 4*B/m * (1+δ) := by
    have hc' : Continuous (fun p : Space 1 × ℝ => barrier δ m (p.1 0) p.2) := by
      unfold barrier K
      apply Continuous.mul continuous_const
      apply Continuous.add
      · exact Continuous.div (by fun_prop) (by unfold radius; fun_prop)
          (fun _ => (radius_pos hd _ _).ne')
      · exact Continuous.div (by fun_prop) (by unfold radius; fun_prop)
          (fun _ => (radius_pos hd _ _).ne')
    have h : F 0 1 - P - B * barrier δ m 0 1 ≤ 0 := by
      refine box_maximum line (fun _ => m) m (fun x y => F (x 0) y - P - B * barrier δ m (x 0) y)
        ((hc.sub continuous_const).sub (continuous_const.mul hc')) ?_ ?_
        (z := 0) (s := 1) (by intro i; simpa using hm'.le) zero_le_one hm
      · intro x y hx hy hy'
        obtain ⟨L,hL,hL'⟩ := ht x y (hx 0) hy hy'
        obtain ⟨W,hW,hW'⟩ := barrier_trace hd hm'.le x hy
        exact ⟨_, (hL.sub (Trace.const P)).sub (hW.mul B),
          by linarith only [hL',mul_nonpos_of_nonneg_of_nonpos hB hW']⟩
      · intro x y hx hy hy' hb
        rcases hb with rfl | hb
        · linarith only [hlo (x 0) (hx 0), mul_nonneg hB
            (barrier_nonneg (s := x 0) hd hm'.le hy)]
        have he : y = m ∨ |x 0| = m := by
          rcases hb with h | ⟨i,hi⟩
          · exact .inl h
          · rw [Subsingleton.elim i 0] at hi
            exact .inr hi
        have hbar : 1 ≤ barrier δ m (x 0) y := by
          rcases he with rfl | hside
          · exact barrier_top hd hd' (hx 0)
          · exact barrier_side hd hd' hside hy hy'
        linarith only [hbd (x 0) y (hx 0) hy hy' he, mul_le_mul_of_nonneg_left hbar hB]
    refine (sub_nonpos.mp h).trans ((mul_le_mul_of_nonneg_left (barrier_center hd hm') hB).trans_eq ?_)
    ring
  by_contra! hbad
  let R := 4*B/m
  let δ := min (m/2) ((F 0 1 - P - R)/(1+R))
  have hr : 0 ≤ R := by unfold R; positivity
  have hpos : 0 < F 0 1 - P - R := by unfold R; linarith only [hbad]
  have hd : 0 < δ := lt_min (by positivity) (div_pos hpos (by positivity))
  have hδ : δ*(1+R) ≤ F 0 1 - P - R :=
    (le_div_iff₀ (by positivity : 0 < 1+R)).mp (min_le_right _ _)
  have hu : 2*δ ≤ m := by linarith only [show δ ≤ m/2 from min_le_left _ _]
  have h := hlim δ hd hu
  change F 0 1 - P ≤ R * (1+δ) at h
  linarith only [h,hd,hδ]

variable {k : ℕ}

/-- Logarithmic increment along a real line, with affine and harmonic
quadratic terms removed. -/
def f (g z : Fin k → ℝ) (ε c q s y : ℝ) :=
  (∑ j, Real.log ((g j + s*z j)^2 + y^2*(z j)^2 + ε^2)) -
  (∑ j, Real.log ((g j)^2+ε^2)) - c*s - q*(s^2-y^2)

theorem identify (g z : Fin k → ℝ) (ε c q : ℝ) (x : Space 1) (y : ℝ) :
    f g z ε c q (x 0) y =
      logs line (fun j _ => z j) g ε x y -
      (∑ j, Real.log ((g j)^2+ε^2)) - c*(x 0) - q*((x 0)^2-y^2) := by
  simp only [f,logs,row,scoreSq,lin,variance,Fin.sum_univ_one,line,mul_one,add_assoc,
    mul_comm (x 0)]

set_option maxHeartbeats 600000 in
theorem f_trace (g z : Fin k → ℝ) {ε : ℝ} (he : 0 < ε) (c q : ℝ) (x : Space 1) (y : ℝ) :
    ∃ L, Trace line x y (fun v t => f g z ε c q (v 0) t) L ∧ 0 ≤ L := by
  obtain ⟨L,hL,hL'⟩ := logs_trace line (fun j _ => z j) g he x y
  simp_rw [identify]
  refine ⟨_, ((hL.sub (Trace.const (∑ j, Real.log ((g j)^2+ε^2)))).sub
    ((Trace.coord 0).mul c)).sub (((Trace.coord_sq 0).sub Trace.height_sq).mul q),?_⟩
  simpa [line] using hL'

/-- An arbitrary bottom allowance P and additional side and top allowance B.
The interior has no extra assumption. -/
theorem with_bottom (g z : Fin k → ℝ) {ε : ℝ} (c q : ℝ) {m P B : ℝ}
    (he : 0 < ε) (hm : 1 ≤ m) (hB : 0 ≤ B)
    (hlo : ∀ s, |s| ≤ m → f g z ε c q s 0 ≤ P)
    (hbd : ∀ s y, |s| ≤ m → 0 ≤ y → y ≤ m →
      (y = m ∨ |s| = m) → f g z ε c q s y ≤ P+B) :
    f g z ε c q 0 1 ≤ P + 4*B/m := by
  refine estimate (f g z ε c q) hm hB ?_ (fun x y _ _ _ => f_trace g z he c q x y) hlo hbd
  simp_rw [identify]
  exact (((logs_continuous line (fun j _ => z j) g he).sub continuous_const).sub
    (by fun_prop)).sub (by fun_prop)

/-- The strip bound with zero bottom allowance. -/
theorem strip (g z : Fin k → ℝ) {ε : ℝ} (c q : ℝ) {m B : ℝ}
    (he : 0 < ε) (hm : 1 ≤ m) (hB : 0 ≤ B)
    (hlo : ∀ s, |s| ≤ m → f g z ε c q s 0 ≤ 0)
    (hbox : ∀ s y, |s| ≤ m → 0 ≤ y → y ≤ m → f g z ε c q s y ≤ B) :
    f g z ε c q 0 1 ≤ 4*B/m := by
  simpa only [zero_add] using with_bottom g z c q he hm hB hlo
    (fun s y hs hy hy' _ => (hbox s y hs hy hy').trans_eq (zero_add _).symm)


/-- A constant allowance P on the bottom, with an absolute bound B on the box. -/
theorem strip_with_constant (g z : Fin k → ℝ) {ε : ℝ} (c q : ℝ) {m P B : ℝ}
    (he : 0 < ε) (hm : 1 ≤ m)
    (hlo : ∀ s, |s| ≤ m → f g z ε c q s 0 ≤ P)
    (hbox : ∀ s y, |s| ≤ m → 0 ≤ y → y ≤ m → f g z ε c q s y ≤ B) :
    f g z ε c q 0 1 ≤ P + 4 * max 0 (B-P) / m := by
  refine with_bottom g z c q he hm (le_max_left _ _) hlo ?_
  intro s y hs hy hy' _
  linarith only [hbox s y hs hy hy', le_max_right 0 (B-P)]

/-- The value at height one is the logarithmic gain of adding variance z², plus q. -/
theorem at_one (g z : Fin k → ℝ) {ε : ℝ} (he : 0 < ε) (c q : ℝ) :
    f g z ε c q 0 1 = (∑ j, Real.log (1 + (z j)^2 / ((g j)^2+ε^2))) + q := by
  simp only [f,zero_mul,add_zero,one_pow,one_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),
    sub_zero,zero_sub,mul_neg,mul_one,sub_neg_eq_add,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

end Slicing.Strip
