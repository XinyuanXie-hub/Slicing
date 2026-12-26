module

public import Slicing.AssignmentMass
public import Slicing.PaperReduction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! # Age decay and the level-one bound (12)
A single geometric majorant replaces the split into short and long
initial age intervals. A tenth power connects the decay of the relative
birth weight to the 99/100 decay of the quadratic coefficient. -/
noncomputable section
namespace Slicing.Manuscript.Assign
open Finset RealMove
variable {x D M K B E V p T L f w h p₀ : ℝ} {i : ℕ}

def decay (i : ℕ) := (99/100:ℝ)^i

theorem decay_pos (i : ℕ) : 0 < decay i := by unfold decay; positivity

/-- A phase one birth expressed at age i in phase two. The input price
has risen by at least 2^(i+1) relative to its birth price. -/
theorem birth_ratio (hx : 1 ≤ x) (hm : 1 ≤ M) (hp : 0 < p) (hp₀ : 0 < p₀)
    (hprice : 2*p₀*2^i ≤ p)
    (hh : 1 ≤ h) (hD : h ≤ (M*x^2)^8)
    (hw : w = 2*p₀*x*h*eighth h) (hf : f = w/p) :
    f*2^i ≤ x*(M*x^2)^10 := by
  have h₁ := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hx (n:=2))
  have h₂ := zero_lt_one.trans_le h₁
  have hh' := zero_lt_one.trans_le hh
  have hx' := zero_lt_one.trans_le hx
  have he : eighth h ≤ M*x^2 := by
    rw [eighth,one_div,Real.rpow_inv_le_iff_of_pos hh'.le h₂.le (by norm_num)]
    simpa only [Real.rpow_ofNat] using hD
  have hmul : h*eighth h ≤ (M*x^2)^10 := by
    apply (mul_le_mul hD he (Real.rpow_nonneg hh'.le _) (by positivity)).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ h₁ (by decide)
  rw [hf,hw,div_mul_eq_mul_div,div_le_iff₀ hp]
  calc
    _ = x*(h*eighth h)*(2*p₀*2^i) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hmul hx'.le)
      hprice (by positivity) (by positivity)

theorem tenth_power (hx : 1 ≤ x) (hm : 1 ≤ M)
    (hf : f*2^i ≤ x*(M*x^2)^10) :
    f ≤ x*(M*x^2*decay i)^10 := by
  have hx' := zero_lt_one.trans_le hx
  have hm' := zero_lt_one.trans_le hm
  have he : 1 ≤ (decay i)^10 * 2^i := by
    rw [decay,← pow_mul,Nat.mul_comm, pow_mul,← mul_pow]
    exact one_le_pow₀ (by norm_num)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^i)
  rw [mul_pow (M*x^2),← mul_assoc,mul_assoc (x*_)]
  exact hf.trans (le_mul_of_one_le_right (by positivity) he)

namespace Incoming
variable (u : Incoming K M D x B E)

theorem age_bound
    (hf : ∀ t ∈ dyadicLevels D, ∀ j, (u.old t).f j*2^i ≤ x*(M*x^2)^10) :
    u.new ≤ 7*K*(B+E) + 251*K*M^2*x^4*decay i*(B+E) := by
  let q := M*x^2*decay i
  have hk := u.hk
  have hm := zero_lt_one.trans_le u.hm
  have hx := zero_lt_one.trans_le u.hx
  have hb := u.hb
  have he := u.he
  have hq : 0 ≤ q := mul_nonneg (by positivity) (decay_pos i).le
  have hf' (t) (ht : t ∈ dyadicLevels D) (j) : (u.old t).f j ≤ x*q^10 :=
    tenth_power u.hx u.hm (hf t ht j)
  have h₁ : u.lower ≤ 200*K*M*x^2*q*E := by
    apply u.lower_bound hq
    intro t ht j hj
    rcases le_total q 1 with h|h
    · exact (hf' t ht j).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq h (by decide)) hx.le)
    · exact hj.trans (le_mul_of_one_le_right hx.le (one_le_pow₀ h))
  have h₂ : u.upper ≤ 51*K*M*x^2*B*q := by
    rcases le_total q 1 with h|h
    · rw [u.upper_zero (fun t ht j => (hf' t ht j).trans
        (mul_le_of_le_one_right hx.le (pow_le_one₀ hq h)))]
      positivity
    · exact u.upper_bound.trans (le_mul_of_one_le_right (by positivity) h)
  rw [show 251*K*M^2*x^4*decay i*(B+E) = 251*K*M*x^2*q*(B+E) by unfold q; ring]
  linarith only [u.basic,h₁,h₂,
    show 0 ≤ K*M*x^2*q*B by positivity,show 0 ≤ K*M*x^2*q*E by positivity]

theorem eq12_late (hp : 0 ≤ p) (hv : B+E ≤ V) (hl : x ≤ L)
    (hf : ∀ t ∈ dyadicLevels D, ∀ j, (u.old t).f j ≤ 1/L^20) :
    2*p*u.new ≤ 414*K*M*(p*V) :=
  (mul_le_mul_of_nonneg_left (u.late hv hl hf) (by positivity : 0 ≤ 2*p)).trans_eq (by ring)

end Incoming

theorem sum_decay (n : ℕ) : ∑ i ∈ range n, decay i ≤ 100 := by
  have hs := sum_range_sub decay n
  have de (i : ℕ) : decay (i+1) - decay i = -(1/100)*decay i := by
    unfold decay
    rw [pow_succ]
    ring
  simp only [de,← mul_sum,show decay 0 = 1 by simp [decay]] at hs
  linarith only [hs,decay_pos n]

theorem sum_decay_age {I : Finset ℕ} {age : ℕ → ℕ} (ha : Set.InjOn age ↑I) :
    ∑ i ∈ I, decay (age i) ≤ 100 := by
  rw [← sum_image ha]
  apply le_trans _ (sum_decay (I.sup age + 1))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => (decay_pos i).le)
  intro t ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hj))

/-- The actual schedule starts at 1/100 and stops decaying on the plateau. -/
theorem a_decay {a : ℕ → ℝ} (h₀ : 1/100 ≤ a 0)
    (hs : ∀ j < i, (99/100)*a j ≤ a (j+1)) : decay i ≤ 100*a i := by
  induction i with
  | zero => simp only [decay,pow_zero]; linarith
  | succ i ih =>
    have h := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    rw [decay,pow_succ,← decay]
    linarith only [h,hs i (Nat.lt_succ_self i)]

theorem Incoming.early (u : Incoming K M D x B E) {W a : ℝ}
    (ht : x^4 = T) (hp : 0 ≤ p) (hw : p*B ≤ W)
    (ha : 1/T ≤ a) (had : decay i ≤ 100*a)
    (hf : ∀ t ∈ dyadicLevels D, ∀ j, (u.old t).f j*2^i ≤ x*(M*x^2)^10) :
    2*p*u.new ≤ 14*K*W + 502*K*M^2*T*W*decay i + 50214*K*M^2*T*(p*(a*E)) := by
  have ht' := (pow_pos (zero_lt_one.trans_le u.hx) 4).trans_eq ht
  have hk := u.hk
  have he := u.he
  have hd := decay_pos i
  have ha' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ u.hm (n:=2)) ((div_le_iff₀ ht').mp ha)
  have h := u.age_bound hf
  rw [ht] at h
  linarith only [mul_le_mul_of_nonneg_left h hp,
    mul_le_mul_of_nonneg_left hw hk,
    mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ K*M^2*T*decay i),
    mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ K*p*E),
    mul_le_mul_of_nonneg_left had (by positivity : 0 ≤ K*M^2*T*p*E)]

/-- First inequality of (12) on an arbitrary prefix. W is the largest pB
up to the end of the prefix and I is the set of early phase two moves. -/
theorem eq12_early {W : ℝ} {I : Finset ℕ} {age : ℕ → ℕ} {p a B E first : ℕ → ℝ}
    (hk : 0 ≤ K) (hm : 1 ≤ M) (ht : 0 < T) (hW : 0 ≤ W) (hx : x^4 = T)
    (hage : Set.InjOn age ↑I) (hlen : (I.card:ℝ) ≤ M*T)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hw : ∀ i ∈ I, p i*B i ≤ W)
    (ha : ∀ i ∈ I, 1/T ≤ a i) (had : ∀ i ∈ I, decay (age i) ≤ 100*a i)
    (hu : ∀ i ∈ I, ∃ u : Incoming K M D x (B i) (E i), first i ≤ 2*p i*u.new ∧
      ∀ t ∈ dyadicLevels D, ∀ j, (u.old t).f j*2^age i ≤ x*(M*x^2)^10) :
    (∑ i ∈ I, first i) ≤ 50214*K*M^2*T*(W+∑ i ∈ I, p i*(a i*E i)) := by
  have h (i : ℕ) (hi : i ∈ I) : first i ≤ 14*K*W + 502*K*M^2*T*W*decay (age i) +
      50214*K*M^2*T*(p i*(a i*E i)) := by
    obtain ⟨u,hw',hf⟩ := hu i hi
    exact hw'.trans (u.early hx (hp i hi) (hw i hi) (ha i hi) (had i hi) hf)
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at hh
  have hh' : (I.card:ℝ) ≤ M^2*T :=
    hlen.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hm (by decide)) ht.le)
  linarith only [hh,mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ K*W),
    mul_le_mul_of_nonneg_left (sum_decay_age hage) (by positivity : 0 ≤ K*M^2*T*W)]

end Slicing.Manuscript.Assign
end
end

@[expose] public section

/-! # §1, page 2. Ordinary groups, their weights, and (1)–(3)

The dimension n determines L, T and U. The index m counts free coordinates.
The input indices are global, so a restart may increase the price by more
than two. The first late input has zero completed late restrictions. -/
noncomputable section
namespace Slicing.Paper
open Finset RealMove Manuscript.Assign
open scoped Classical
variable {n k m : ℕ} {ι : Type*}

structure RowData (m k : ℕ) where
  v : Fin k → Fin m → ℝ
  ell : Fin k → ℝ
  target : Fin k → ℝ

namespace RowData
variable (x : RowData m k)

def c (j : Fin k) (i : Fin m) := x.v j i / x.target j
def g (D : Fin m → ℝ) (j : Fin k) := x.ell j + ∑ i, x.v j i * D i
def delta (J : Finset (Fin m)) (z ε : Fin m → ℝ) (j : Fin k) :=
  ∑ i ∈ J, x.v j i * (ε i - z i)
def after (D : Fin m → ℝ) (J : Finset (Fin m)) (z ε : Fin m → ℝ) (j : Fin k) :=
  x.g D j + x.delta J z ε j

/-- A matrix inequality in quadratic form. -/
def frame (S : Finset (Fin k)) (t : Fin k → ℝ) (A : ℝ) : Prop :=
  ∀ z : Fin m → ℝ, (∑ j ∈ S, (∑ i, x.v j i / t j * z i)^2) ≤ A * ∑ i, (z i)^2

def columns (S : Finset (Fin k)) (W : ℝ) : Prop :=
  ∀ i, (∑ j ∈ S, (x.c j i)^2) ≤ W^2

end RowData

structure Birth where
  step : ℕ
  h : ℝ
  p : ℝ
  B : ℝ
  phaseOne : Bool

def Birth.factor (b : Birth) (n : ℕ) :=
  if b.phaseOne then (T n)^(1/4:ℝ)*b.h^(9/8:ℝ) else b.h

def Birth.weight (b : Birth) (n : ℕ) := 2*b.p*b.factor n

def oldAge (n : ℕ) := ⌈100*T n⌉₊
def growth (n : ℕ) (Cd : ℝ) := 1 + Cd*oldWidth n

structure Group (k : ℕ) where
  birth : Birth
  age : ℕ
  rows : Finset (Fin k)

namespace Group
variable (G : Group k)

def assign (b : Birth) (S : Finset (Fin k)) : Group k := ⟨b,0,S⟩
def old (n : ℕ) := oldAge n ≤ G.age
def retain (S : Finset (Fin k)) : Group k := ⟨G.birth,G.age+1,G.rows ∩ S⟩

/-- A retention raises the weight exactly when both conditions hold.
The two intervals of eligible steps end at the same input. -/
def updates (n N : ℕ) := min N (G.age - oldAge n)
def weight (n N : ℕ) (Cd : ℝ) := G.birth.weight n * growth n Cd ^ G.updates n N

theorem assign_weight (b : Birth) (S : Finset (Fin k)) (N : ℕ) (Cd : ℝ) :
    (assign b S).weight n N Cd = b.weight n := by simp [assign,weight,updates]

theorem early_weight (Cd : ℝ) : G.weight n 0 Cd = G.birth.weight n := by
  simp [weight,updates]

theorem recent_weight (N : ℕ) (Cd : ℝ) (h : ¬G.old n) :
    G.weight n N Cd = G.birth.weight n := by
  unfold old at h
  simp [weight,updates,Nat.sub_eq_zero_of_le (le_of_not_ge h)]

theorem retain_weight (S : Finset (Fin k)) (N : ℕ) (Cd : ℝ) :
    (G.retain S).weight n (N+1) Cd = G.weight n N Cd * (if G.old n then growth n Cd else 1) := by
  have he : (G.retain S).updates n (N+1) = G.updates n N + (if G.old n then 1 else 0) := by
    simp only [retain,updates,old]
    by_cases h : oldAge n ≤ G.age <;> simp only [h,ite_true,ite_false] <;> omega
  rw [weight,he,weight,pow_add,mul_assoc]
  split <;> simp [retain]

/-- (1), with C also absorbing the reciprocal of the implicit target constant. -/
structure Invariants (x : RowData m k) (n N : ℕ) (Cd c₁ C : ℝ) : Prop where
  positive : ∀ j ∈ G.rows, 0 < x.target j
  gap : ∀ j ∈ G.rows, c₁*x.target j ≤ |x.ell j|
  target : ∀ j ∈ G.rows, 1 / Real.sqrt (G.weight n N Cd) ≤ C*x.target j
  matrix : x.frame G.rows x.target (C*G.weight n N Cd)
  count : 1 < G.birth.h → (G.rows.card:ℝ) ≤ C*G.birth.B/G.birth.h
  recent : ¬G.old n → ∀ j ∈ G.rows, |x.ell j| ≤ 2*x.target j

end Group

/-- The history conditions are the schedule and local induction hypotheses.
Price and budget histories refer to inputs. A group is born on the output
of the restriction whose input is indexed by birth.step. -/
structure Groups (n k : ℕ) (ι : Type*) where
  I : Finset ι
  G : ι → Group k
  now : ℕ
  lateStart : ℕ
  throughPlateau : Bool
  pAt : ℕ → ℝ
  BAt : ℕ → ℝ
  M : ℝ
  Cd : ℝ
  ht : 100 ≤ T n
  hl : 1 ≤ L n
  hcube : T n^3 ≤ L n
  hm : 1 ≤ M
  hm' : M ≤ T n
  grow : 1 ≤ growth n Cd
  grow_le : growth n Cd ≤ 10/9
  price_pos : ∀ i ≤ now, 0 < pAt i
  budget_nn : ∀ i ≤ now, 0 ≤ BAt i
  double : ∀ i < now, 2*pAt i ≤ pAt (i+1)
  product : ∀ i < now, pAt i*BAt i ≤ pAt (i+1)*BAt (i+1)
  born : ∀ i ∈ I, (G i).birth.step + 1 + (G i).age = now
  prices : ∀ i ∈ I, (G i).birth.p = pAt (G i).birth.step
  budgets : ∀ i ∈ I, (G i).birth.B = BAt (G i).birth.step
  unique : ∀ i ∈ I, ∀ j ∈ I, (G i).birth.step = (G j).birth.step →
    (G i).birth.h = (G j).birth.h → i = j
  plateau : ∀ i ∈ I, (G i).birth.phaseOne = true →
    (G i).birth.step + 1 + ⌈150*T n⌉₊ ≤ lateStart
  levels : ∀ i ∈ I, (G i).birth.h ∈ dyadicLevels (M*T n^4) ∨
    ((G i).birth.phaseOne = false ∧ throughPlateau = false ∧
      (G i).birth.h ∈ dyadicLevels (M*L n*T n))

namespace Groups
variable (q : Groups n k ι)

def p := q.pAt q.now
def B := q.BAt q.now
def lateSteps := q.now - q.lateStart
def h (i : ι) := (q.G i).birth.h
def w (i : ι) := (q.G i).weight n q.lateSteps q.Cd
def size (i : ι) := ((q.G i).rows.card:ℝ)
def phaseOne (i : ι) := (q.G i).birth.phaseOne
def ordinary := q.I.biUnion fun i => (q.G i).rows
def exceptional := univ \ q.ordinary
def mStar := if q.throughPlateau then q.M*T n^4 else q.M*L n*T n
def levelScale := if q.throughPlateau then U n else T n
def levelsUsed := dyadicLevels (q.M*T n^4) ∪ dyadicLevels q.mStar
def eligible := q.I.filter fun i => q.phaseOne i = false ∨ q.lateStart ≤ q.now

/-- Equations (1) and (3). The multiplier is d_rad on a phase-one input,
and one at both restarts and throughout phase two. -/
structure Rows (x : RowData m k) (c₁ C multiplier : ℝ) : Prop where
  constants : 0 < c₁ ∧ 0 < C
  disjoint : ∀ i ∈ q.I, ∀ j ∈ q.I, i ≠ j → Disjoint (q.G i).rows (q.G j).rows
  eq1 : ∀ i ∈ q.I, (q.G i).Invariants x n q.lateSteps q.Cd c₁ C
  eq3 : ∃ Y₀ : Finset (Fin k), (Y₀.card:ℝ) ≤ C*q.B ∧
    x.frame (q.ordinary \ Y₀) x.ell (C*multiplier*q.p)

include q
theorem tp : 0 < T n := by linarith only [q.ht]
theorem tg : 1 ≤ T n := by linarith only [q.ht]
theorem pp : 0 < q.p := q.price_pos _ le_rfl
theorem bn : 0 ≤ q.B := q.budget_nn _ le_rfl

private theorem doubled (i r : ℕ) (h : i+r ≤ q.now) :
    q.pAt i * 2^r ≤ q.pAt (i+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ (2:ℝ)]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans
      (q.double _ (by omega))

private theorem product_mono (i r : ℕ) (h : i+r ≤ q.now) :
    q.pAt i * q.BAt i ≤ q.pAt (i+r) * q.BAt (i+r) := by
  induction r with
  | zero => simp
  | succ r ih => exact (ih (by omega)).trans (q.product _ (by omega))

theorem price_age (i : ι) (hi : i ∈ q.I) :
    2*(q.G i).birth.p * 2^(q.G i).age ≤ q.p := by
  have hb := q.born i hi
  have he : (q.G i).birth.step + ((q.G i).age + 1) = q.now := by omega
  have h := q.doubled _ _ he.le
  rw [he,pow_succ] at h
  rw [q.prices i hi,p]
  exact le_trans (le_of_eq (by ring)) h

theorem product_birth (i : ι) (hi : i ∈ q.I) :
    (q.G i).birth.p * (q.G i).birth.B ≤ q.p*q.B := by
  have hb := q.born i hi
  have he : (q.G i).birth.step + ((q.G i).age + 1) = q.now := by omega
  have h := q.product_mono _ _ he.le
  rw [he] at h
  rwa [q.prices i hi,q.budgets i hi]

theorem first_le : q.M*T n^4 ≤ q.mStar := by
  unfold mStar
  split
  · exact le_rfl
  · rw [show T n^4 = T n^3*T n by ring,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left q.hcube (zero_le_one.trans q.hm)) q.tp.le

theorem first_ge : 1 ≤ q.M*T n^4 :=
  one_le_mul_of_one_le_of_one_le q.hm (one_le_pow₀ q.tg)

theorem star_ge : 1 ≤ q.mStar := q.first_ge.trans q.first_le

theorem level_mem (i : ι) (hi : i ∈ q.I) : q.h i ∈ q.levelsUsed := by
  rcases q.levels i hi with h|⟨_,ht,h⟩
  · exact mem_union_left _ h
  · exact mem_union_right _ (by simpa [mStar,ht,Groups.h] using h)

theorem level_bounds (i : ι) (hi : i ∈ q.I) : 1 ≤ q.h i ∧ q.h i ≤ q.mStar := by
  rcases mem_union.mp (q.level_mem i hi) with h|h
  · obtain ⟨hl,hu⟩ := dyadic_bounds q.first_ge h
    exact ⟨hl,hu.trans q.first_le⟩
  · exact dyadic_bounds q.star_ge h

private theorem bp (i : ι) (hi : i ∈ q.I) : 0 < (q.G i).birth.p := by
  rw [q.prices i hi]
  exact q.price_pos _ (by have := q.born i hi; omega)

theorem factor_pos (i : ι) (hi : i ∈ q.I) : 0 < (q.G i).birth.factor n := by
  have hh : 0 < (q.G i).birth.h := zero_lt_one.trans_le (q.level_bounds i hi).1
  have := q.tp
  unfold Birth.factor
  split <;> positivity

theorem weight_pos (i : ι) (hi : i ∈ q.I) : 0 < q.w i := by
  have := q.factor_pos i hi
  have := q.bp i hi
  have := zero_lt_one.trans_le q.grow
  unfold w Group.weight Birth.weight
  positivity


private theorem grow_pow (i j r : ℕ) (h : i ≤ j+r) :
    (9/5:ℝ)^r * growth n q.Cd ^ i ≤ (2:ℝ)^r * growth n q.Cd ^ j := by
  have hp := zero_lt_one.trans_le q.grow
  have hb : 9/5*growth n q.Cd ≤ 2 := by linarith only [q.grow_le]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q.grow h)
    (by positivity : 0 ≤ (9/5:ℝ)^r)).trans ?_
  rw [pow_add,mul_comm (growth n q.Cd ^ j),← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (by positivity)

theorem decay_age (i : ι) (hi : i ∈ q.I) :
    q.w i * (9/5:ℝ)^(q.G i).age ≤ q.p*(q.G i).birth.factor n := by
  have hh := q.grow_pow ((q.G i).updates n q.lateSteps) 0 (q.G i).age
    (by unfold Group.updates; omega)
  rw [pow_zero,mul_one] at hh
  have hb := q.bp i hi
  have hf := q.factor_pos i hi
  exact le_trans (le_of_eq (by unfold w Group.weight Birth.weight; ring))
    ((mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(q.G i).birth.p*(q.G i).birth.factor n by positivity)).trans
      ((by ring : _ = 2*(q.G i).birth.p * 2^(q.G i).age * (q.G i).birth.factor n).trans_le
        (mul_le_mul_of_nonneg_right (q.price_age i hi) hf.le)))

theorem decay_plateau (i : ι) (hi : i ∈ q.I) (r : ℕ)
    (hr : q.lateSteps+r ≤ (q.G i).age) :
    q.w i * (2:ℝ)^r ≤ q.p*(q.G i).birth.factor n := by
  have hb := q.bp i hi
  have hf := q.factor_pos i hi
  have hg := zero_lt_one.trans_le q.grow
  have he := pow_le_pow_left₀ hg.le (show growth n q.Cd ≤ 2 by linarith only [q.grow_le])
    ((q.G i).updates n q.lateSteps)
  have hp : growth n q.Cd ^ (q.G i).updates n q.lateSteps * 2^r ≤ 2^(q.G i).age := by
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2:ℝ)^r)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold Group.updates; omega)
  unfold w Group.weight Birth.weight
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (q.price_age i hi) hf.le

private theorem separated_step (i j : ι) (hi : i ∈ q.I) (hj : j ∈ q.I)
    (he : q.phaseOne i = q.phaseOne j) (hh : q.h i = q.h j)
    (ht : (q.G i).birth.step < (q.G j).birth.step) :
    9/5*q.w i ≤ q.w j := by
  let r := (q.G j).birth.step - (q.G i).birth.step
  have hb := q.born i hi
  have hc := q.born j hj
  have hd := q.doubled (q.G i).birth.step r (by unfold r; omega)
  rw [show (q.G i).birth.step + r = (q.G j).birth.step by unfold r; omega,
    ← q.prices i hi,← q.prices j hj] at hd
  have hpow := q.grow_pow ((q.G i).updates n q.lateSteps) ((q.G j).updates n q.lateSteps) r
    (by unfold Group.updates r; omega)
  have heq : (q.G i).birth.factor n = (q.G j).birth.factor n := by
    unfold phaseOne at he
    unfold Groups.h at hh
    rw [Birth.factor,Birth.factor,he,hh]
  have hf := q.factor_pos j hj
  have hprice := q.bp i hi
  have hgr := zero_lt_one.trans_le q.grow
  apply (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 9/5) (show r ≠ 0 by unfold r; omega))
    (q.weight_pos i hi).le).trans
  unfold w Group.weight Birth.weight
  rw [heq]
  calc
    _ = 2*(q.G i).birth.p*(q.G j).birth.factor n *
        ((9/5)^r*growth n q.Cd ^ (q.G i).updates n q.lateSteps) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2*((q.G i).birth.p*2^r)*(q.G j).birth.factor n *
        growth n q.Cd ^ (q.G j).updates n q.lateSteps := by ring
    _ ≤ _ := by gcongr

theorem separated {S : Finset ι} (hs : S ⊆ q.I)
    (he : ∀ i ∈ S, ∀ j ∈ S, q.phaseOne i = q.phaseOne j ∧ q.h i = q.h j) :
    Separated S q.w (9/5) := by
  intro i hi j hj ne
  obtain ⟨hp,hh⟩ := he i hi j hj
  have hn : (q.G i).birth.step ≠ (q.G j).birth.step :=
    fun e => ne (q.unique i (hs hi) j (hs hj) e hh)
  exact (lt_or_gt_of_ne hn).imp (q.separated_step i j (hs hi) (hs hj) hp hh)
    (q.separated_step j i (hs hj) (hs hi) hp.symm hh.symm)

theorem star_le : q.mStar ≤ L n ^ 2 := by
  have ht := q.tp
  have hl := zero_lt_one.trans_le q.hl
  have hm : q.M*L n*T n ≤ L n^2 := by
    rw [mul_right_comm,sq]
    apply mul_le_mul_of_nonneg_right _ hl.le
    exact (mul_le_mul_of_nonneg_right q.hm' ht.le).trans
      ((show T n*T n ≤ T n^3 by rw [← sq]; exact pow_le_pow_right₀ q.tg (by decide)).trans q.hcube)
  unfold mStar
  split
  · rw [show T n^4 = T n^3*T n by ring,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left q.hcube (zero_le_one.trans q.hm)) ht.le).trans hm
  · exact hm

theorem level_count : (q.levelsUsed.card:ℝ) ≤ 24*q.levelScale := by
  have ht := q.tp
  have hs : (q.levelsUsed.card:ℝ) ≤ ((dyadicLevels (q.M*T n^4)).card:ℝ) +
      (dyadicLevels q.mStar).card := by exact_mod_cast card_union_le _ _
  have he : (q.levelsUsed.card:ℝ) ≤ 4*Real.log q.mStar + 4 := by
    linarith only [hs,dyadic_card q.first_ge,dyadic_card q.star_ge,
      Real.log_le_log (zero_lt_one.trans_le q.first_ge) q.first_le]
  unfold levelScale
  split
  · rename_i hp
    have hh : q.mStar ≤ T n^5 := by
      rw [mStar,ite_eq_left hp,show T n^5 = T n*T n^4 by ring]
      exact mul_le_mul_of_nonneg_right q.hm' (by positivity)
    have hlog := Real.log_le_log (zero_lt_one.trans_le q.star_ge) hh
    rw [Real.log_pow] at hlog
    have hu : 1 ≤ Real.log (T n) := by
      have h₁ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      have h₂ := Real.log_le_log (by norm_num : (0:ℝ) < 2^2)
        (by linarith only [q.ht] : (2:ℝ)^2 ≤ T n)
      rw [Real.log_pow] at h₂
      norm_num at h₁ h₂
      linarith
    push_cast at hlog
    unfold U
    linarith only [hu,hlog,he]
  · have hlog := Real.log_le_log (zero_lt_one.trans_le q.star_ge) q.star_le
    rw [Real.log_pow] at hlog
    push_cast at hlog
    change Real.log q.mStar ≤ 2*T n at hlog
    linarith only [hlog,q.ht,he]

omit q in
private theorem level_sum_aux {D : ℝ} (hD : 1 ≤ D) :
    ∑ h ∈ dyadicLevels D, h ≤ 3*D := by
  have h := geometric_sum (dyadic_separated hD) (by norm_num) (zero_le_one.trans hD)
    (fun i hi => zero_le_one.trans (dyadic_bounds hD (mem_erase.mp hi).2).1)
    (fun i hi => (dyadic_bounds hD (mem_erase.mp hi).2).2)
  simp only [id_eq] at h
  rw [← sum_erase_add _ _ (endpoint_mem _)]
  linarith

theorem level_sum : ∑ h ∈ q.levelsUsed, h ≤ 6*q.mStar := by
  have hh := sum_union_inter (s₁:=dyadicLevels (q.M*T n^4)) (s₂:=dyadicLevels q.mStar)
    (f:=fun x => x)
  have hn : 0 ≤ ∑ h ∈ dyadicLevels (q.M*T n^4) ∩ dyadicLevels q.mStar, h :=
    sum_nonneg fun _ he => zero_le_one.trans (dyadic_bounds q.star_ge (mem_inter.mp he).2).1
  unfold levelsUsed
  linarith only [hh,hn,level_sum_aux q.first_ge,level_sum_aux q.star_ge,q.first_le]


private theorem sum_by_level {S : Finset ι} {H : Finset ℝ} {ph : Bool}
    (hs : S ⊆ q.I) (hp : ∀ i ∈ S, q.phaseOne i = ph)
    (hh : ∀ i ∈ S, q.h i ∈ H) (f : ℝ → ℝ)
    (hn : ∀ h ∈ H, 0 ≤ f h) (hb : ∀ i ∈ S, q.w i ≤ f (q.h i)) :
    ∑ i ∈ S, q.w i ≤ 9/4 * ∑ h ∈ H, f h := by
  rw [← sum_fiberwise_of_maps_to hh q.w,mul_sum]
  refine sum_le_sum fun h hm => ?_
  let V := S.filter fun i => q.h i = h
  have hv (i) (hi : i ∈ V) := (mem_filter.mp hi).1
  have ht (i) (hi : i ∈ V) := (mem_filter.mp hi).2
  have he := q.separated (S:=V) (fun _ hi => hs (hv _ hi))
    (fun i hi j hj => ⟨(hp i (hv i hi)).trans (hp j (hv j hj)).symm,
      (ht i hi).trans (ht j hj).symm⟩)
  refine (geometric_sum he (by norm_num) (hn h hm)
    (fun _ hi => (q.weight_pos _ (hs (hv _ hi))).le) ?_).trans_eq ?_
  · intro i hi
    exact (hb _ (hv _ hi)).trans_eq (congrArg f (ht _ hi))
  · ring

private theorem levels_pos (h : ℝ) (hh : h ∈ q.levelsUsed) : 0 ≤ h := by
  rcases mem_union.mp hh with h|h
  · exact zero_le_one.trans (dyadic_bounds q.first_ge h).1
  · exact zero_le_one.trans (dyadic_bounds q.star_ge h).1

private theorem phase_two_sum {S : Finset ι} (hs : S ⊆ q.I)
    (hp : ∀ i ∈ S, q.phaseOne i = false) {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ i ∈ S, q.w i ≤ K*q.h i) :
    ∑ i ∈ S, q.w i ≤ 14*K*q.mStar := by
  have hu := q.sum_by_level hs hp (fun _ hi => q.level_mem _ (hs hi)) (fun h => K*h)
    (fun h hh => mul_nonneg hk (q.levels_pos h hh)) hb
  rw [← mul_sum] at hu
  have ht := mul_le_mul_of_nonneg_left q.level_sum hk
  linarith only [hu,ht,mul_nonneg hk (zero_le_one.trans q.star_ge)]

theorem phase_two_cap (i : ι) (hi : i ∈ q.I) (h : q.phaseOne i = false) :
    q.w i ≤ q.p*q.h i := by
  have he : (q.G i).birth.factor n = q.h i := by
    unfold phaseOne at h
    simp [Birth.factor,h,Groups.h]
  have hd := q.decay_age i hi
  rw [he] at hd
  exact (le_mul_of_one_le_right (q.weight_pos i hi).le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9/5))).trans hd

theorem old_decay (i : ι) (ho : (q.G i).old n) :
    L n^40 ≤ (9/5:ℝ)^(q.G i).age := by
  have hl := zero_lt_one.trans_le q.hl
  have hh : 100*T n ≤ ((q.G i).age:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ho)
  have he : (2:ℝ)/5 ≤ Real.log (9/5) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 9/5)
    linarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  change 40*T n ≤ _
  linarith only [hh,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (q.G i).age)]

theorem old_two {S : Finset ι} (hs : S ⊆ q.I) (hp : ∀ i ∈ S, q.phaseOne i = false)
    (ho : ∀ i ∈ S, (q.G i).old n) :
    ∑ i ∈ S, q.w i ≤ 14*(q.p/L n^40)*L n^2 := by
  have hl := zero_lt_one.trans_le q.hl
  have hn := div_nonneg q.pp.le (pow_nonneg hl.le 40)
  refine le_trans (q.phase_two_sum hs hp hn ?_)
    (mul_le_mul_of_nonneg_left q.star_le (by positivity))
  intro i hi
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (q.old_decay i (ho i hi))
    (q.weight_pos i (hs hi)).le).trans ((q.decay_age i (hs hi)).trans_eq ?_)
  have h : (q.G i).birth.phaseOne = false := hp i hi
  simp [Birth.factor,h,Groups.h]

theorem one_level (i : ι) (hi : i ∈ q.I) (h : q.phaseOne i = true) :
    q.h i ∈ dyadicLevels (q.M*T n^4) :=
  (q.levels i hi).resolve_right (fun x => Bool.noConfusion (h.symm.trans x.1))

theorem one_factor (i : ι) (hi : i ∈ q.I) (h : q.phaseOne i = true) :
    (q.G i).birth.factor n ≤ T n^(1/2:ℝ)*(q.M*T n)*q.h i := by
  have hh := dyadic_bounds q.first_ge (q.one_level i hi h)
  have hx := zero_lt_one.trans_le hh.1
  have ht := q.tp
  have hm := zero_lt_one.trans_le q.hm
  have hu : q.h i ^ (1/8:ℝ) ≤ q.M*T n := by
    rw [one_div,Real.rpow_inv_le_iff_of_pos hx.le (by positivity) (by norm_num),Real.rpow_ofNat,mul_pow]
    exact hh.2.trans (mul_le_mul (le_self_pow₀ q.hm (by decide))
      (pow_le_pow_right₀ q.tg (by decide)) (by positivity) (by positivity))
  unfold phaseOne at h
  rw [Birth.factor,ite_eq_left h]
  change T n ^ (1/4:ℝ) * q.h i ^ (9/8:ℝ) ≤ _
  rw [show (9/8:ℝ) = 1/8+1 by norm_num,Real.rpow_add hx,Real.rpow_one,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (Real.rpow_le_rpow_of_exponent_le q.tg (by norm_num)) hu
      (by positivity) (by positivity)) hx.le

def earlyBound := 9*q.M^2*q.p*T n^(11/2:ℝ)

theorem early_weights {S : Finset ι} (hs : S ⊆ q.I) (hp : ∀ i ∈ S, q.phaseOne i = true)
    (r : ℕ) (hr : ∀ i ∈ S, q.lateSteps+r ≤ (q.G i).age) :
    ∑ i ∈ S, q.w i ≤ q.earlyBound/2^r := by
  have ht := q.tp
  have hm := zero_lt_one.trans_le q.hm
  have hq := q.pp
  let K := q.p*(T n^(1/2:ℝ)*(q.M*T n))/2^r
  have hk : 0 ≤ K := by unfold K; positivity
  have hb (i) (hi : i ∈ S) : q.w i ≤ K*q.h i := by
    unfold K
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc q.p]
    exact (q.decay_plateau i (hs hi) r (hr _ hi)).trans
      (mul_le_mul_of_nonneg_left (q.one_factor _ (hs hi) (hp _ hi)) hq.le)
  have hu := q.sum_by_level hs hp (fun i hi => q.one_level i (hs hi) (hp i hi))
    (fun h => K*h) (fun h hh => mul_nonneg hk
      (zero_le_one.trans (dyadic_bounds q.first_ge hh).1)) hb
  rw [← mul_sum] at hu
  have hh := mul_le_mul_of_nonneg_left (level_sum_aux q.first_ge) hk
  have he : 9/4 * (K*(3*(q.M*T n^4))) ≤ q.earlyBound/2^r := by
    rw [earlyBound,show (11/2:ℝ) = 1/2 + ((5:ℕ):ℝ) by norm_num,
      Real.rpow_add ht,Real.rpow_natCast]
    unfold K
    field_simp
    norm_num
  exact hu.trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans he)

theorem first_old (i : ι) (hi : i ∈ q.I) (h : q.phaseOne i = true)
    (hl : q.lateStart ≤ q.now) :
    (q.G i).old n ∧ q.lateSteps + ⌈150*T n⌉₊ ≤ (q.G i).age := by
  have ht := q.tp
  have ha := q.born i hi
  have hb := q.plateau i hi h
  have hc : oldAge n ≤ ⌈150*T n⌉₊ := Nat.ceil_mono (by linarith)
  unfold Group.old lateSteps
  omega

theorem plateau_decay : q.earlyBound / 2^⌈150*T n⌉₊ ≤ q.p/L n^30 := by
  have ht := q.tp
  have hp := q.pp
  have hl := zero_lt_one.trans_le q.hl
  have hm := zero_lt_one.trans_le q.hm
  have hd : L n^75 ≤ (2:ℝ)^⌈150*T n⌉₊ := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    change 75*T n ≤ _
    have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [Nat.le_ceil (150*T n),
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) ⌈150*T n⌉₊)]
  have he : q.earlyBound ≤ q.p*L n^3 := by
    have he₁ : T n^(11/2:ℝ) ≤ T n^6 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le q.tg (by norm_num)
    calc
      _ ≤ T n*(T n)^2*q.p*T n^6 :=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith only [q.ht]) (pow_le_pow_left₀ hm.le q.hm' 2)
            (sq_nonneg _) ht.le) hp.le) he₁ (by positivity) (by positivity)
      _ = q.p*(T n^3)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q.hcube _) hp.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ q.hl (by decide)).trans hd) hp.le


theorem eligible_late (h : q.lateStart ≤ q.now) : q.eligible = q.I :=
  filter_eq_self.mpr fun _ _ => Or.inr h

theorem eligible_early (h : q.now < q.lateStart) :
    q.eligible = q.I.filter fun i => q.phaseOne i = false := by
  simp [eligible,not_le.mpr h]

theorem one_early (h : q.now ≤ q.lateStart) :
    ∑ i ∈ q.I with q.phaseOne i = true, q.w i ≤ q.earlyBound := by
  have he := q.early_weights (filter_subset (fun i => q.phaseOne i = true) q.I)
    (fun _ hi => (mem_filter.mp hi).2) 0 (fun _ _ => by simp [lateSteps,Nat.sub_eq_zero_of_le h])
  simpa using he

private theorem inside {S : Finset ι} (hs : S ⊆ q.eligible) : S ⊆ q.I :=
  hs.trans (filter_subset _ _)

theorem one_late {S : Finset ι} (hs : S ⊆ q.eligible) (hp : ∀ i ∈ S, q.phaseOne i = true) :
    ∑ i ∈ S, q.w i ≤ q.p / L n^30 := by
  refine le_trans ?_ q.plateau_decay
  apply q.early_weights (q.inside hs) hp
  intro i hi
  have hl := (mem_filter.mp (hs hi)).2.resolve_left (by simp [hp i hi])
  exact (q.first_old i (q.inside hs hi) (hp i hi) hl).2

theorem total_weights {S : Finset ι} (hs : S ⊆ q.eligible) :
    ∑ i ∈ S, q.w i ≤ 15*q.p*q.mStar := by
  rw [← sum_filter_add_sum_filter_not S (fun i => q.phaseOne i = true)]
  have he := q.one_late ((filter_subset (fun i => q.phaseOne i = true) S).trans hs)
    (fun _ hi => (mem_filter.mp hi).2)
  have htwo (i) (hi : i ∈ S.filter fun i => ¬ q.phaseOne i = true) : q.phaseOne i = false :=
    Bool.eq_false_iff.mpr (mem_filter.mp hi).2
  have hu := q.phase_two_sum ((filter_subset _ S).trans (q.inside hs)) htwo q.pp.le
    (fun i hi => q.phase_two_cap i (q.inside hs (mem_filter.mp hi).1) (htwo i hi))
  linarith only [he,hu,div_le_self q.pp.le (one_le_pow₀ q.hl (n:=30)),
    le_mul_of_one_le_right q.pp.le q.star_ge]

theorem old_weights {S : Finset ι} (hs : S ⊆ q.eligible) (ho : ∀ i ∈ S, (q.G i).old n) :
    ∑ i ∈ S, q.w i ≤ q.p/L n^20 := by
  rw [← sum_filter_add_sum_filter_not S (fun i => q.phaseOne i = true)]
  have he := q.one_late ((filter_subset (fun i => q.phaseOne i = true) S).trans hs)
    (fun _ hi => (mem_filter.mp hi).2)
  have htwo (i) (hi : i ∈ S.filter fun i => ¬ q.phaseOne i = true) : q.phaseOne i = false :=
    Bool.eq_false_iff.mpr (mem_filter.mp hi).2
  have hu := q.old_two ((filter_subset _ S).trans (q.inside hs)) htwo
    (fun i hi => ho i (mem_filter.mp hi).1)
  have hl := zero_lt_one.trans_le q.hl
  have hq := q.pp
  have hL : 100 ≤ L n := q.ht.trans
    ((le_self_pow₀ q.tg (by decide : (3:ℕ) ≠ 0)).trans q.hcube)
  refine (add_le_add he hu).trans ?_
  field_simp
  linarith only [one_le_pow₀ q.hl (n:=8),
    mul_le_mul_of_nonneg_right (hL.trans (le_self_pow₀ q.hl (by decide : (10:ℕ) ≠ 0)))
      (pow_nonneg hl.le 8)]

theorem light {u : ℝ} (hu : 1 ≤ u) {S : Finset ι}
    (hs : S ⊆ q.I) (hw : ∀ i ∈ S, q.w i ≤ u*q.p) :
    ∑ i ∈ S, q.w i ≤ 108*(u*q.p)*q.levelScale := by
  have hup := mul_pos (zero_lt_one.trans_le hu) q.pp
  have band {V : Finset ι} {ph : Bool} (hv : V ⊆ S) (hp : ∀ i ∈ V, q.phaseOne i = ph) :
      ∑ i ∈ V, q.w i ≤ 54*(u*q.p)*q.levelScale := by
    have he := q.sum_by_level (hv.trans hs) hp
      (fun i hi => q.level_mem i (hs (hv hi))) (fun _ => u*q.p)
      (fun _ _ => hup.le) (fun i hi => hw i (hv hi))
    rw [sum_const,nsmul_eq_mul] at he
    linarith only [he,mul_le_mul_of_nonneg_right q.level_count hup.le]
  rw [← sum_filter_add_sum_filter_not S (fun i => q.phaseOne i = true)]
  refine (add_le_add (band (ph:=true) (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2))
    (band (ph:=false) (filter_subset _ _) (fun i hi => Bool.eq_false_iff.mpr
      (mem_filter.mp hi).2))).trans_eq ?_
  ring

theorem heavy_birth (i : ι) (hi : i ∈ q.eligible) (hw : q.p < q.w i) :
    q.phaseOne i = false ∧ ¬(q.G i).old n ∧ 1 < q.h i := by
  have hs : ({i} : Finset ι) ⊆ q.eligible := singleton_subset_iff.mpr hi
  have hph : q.phaseOne i = false := by
    by_contra! h
    have h : q.phaseOne i = true := by simpa using h
    have hh := q.one_late hs (fun j hj => (mem_singleton.mp hj).symm ▸ h)
    rw [sum_singleton] at hh
    exact hw.not_ge (hh.trans (div_le_self q.pp.le (one_le_pow₀ q.hl)))
  refine ⟨hph,fun ho => ?_,?_⟩
  · have hh := q.old_weights hs (fun j hj => (mem_singleton.mp hj).symm ▸ ho)
    rw [sum_singleton] at hh
    exact hw.not_ge (hh.trans (div_le_self q.pp.le (one_le_pow₀ q.hl)))
  · by_contra! h
    exact hw.not_ge ((q.phase_two_cap i (mem_filter.mp hi).1 hph).trans
      (mul_le_of_le_one_right q.pp.le h))

theorem heavy_size {C : ℝ} (hC : 0 < C) (i : ι) (hi : i ∈ q.eligible)
    (hw : q.p < q.w i)
    (hc : 1 < q.h i → q.size i ≤ C*(q.G i).birth.B/q.h i) :
    q.size i ≤ 2*C*q.p*q.B*(q.w i)⁻¹ := by
  obtain ⟨hph,ho,hh⟩ := q.heavy_birth i hi hw
  have hi' := (mem_filter.mp hi).1
  have hp := q.bp i hi'
  have hl := zero_lt_one.trans hh
  have hw' : q.w i = 2*(q.G i).birth.p*q.h i := by
    unfold phaseOne at hph
    rw [w,Group.recent_weight _ _ _ ho,Birth.weight,Birth.factor]
    simp [hph,Groups.h]
  refine (hc hh).trans ?_
  rw [hw',← div_eq_mul_inv,div_le_div_iff₀ hl (by positivity)]
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left (q.product_birth i hi')
      (show 0 ≤ 2*C*q.h i by positivity)).trans_eq (by ring))

theorem heavy {u C : ℝ} (hu : 1 ≤ u) (hC : 0 < C) {S : Finset ι}
    (hs : S ⊆ q.eligible) (hw : ∀ i ∈ S, u*q.p < q.w i)
    (hc : ∀ i ∈ S, 1 < q.h i → q.size i ≤ C*(q.G i).birth.B/q.h i) :
    ∑ i ∈ S, q.size i ≤ 108*C*q.B*q.levelScale/u := by
  have hu' := zero_lt_one.trans_le hu
  have hp := q.pp
  have hb := q.bn
  have hup := le_mul_of_one_le_left hp.le hu
  have hph (i) (hi : i ∈ S) := (q.heavy_birth i (hs hi) (hup.trans_lt (hw i hi))).1
  have hsum := sum_le_sum fun i hi =>
    q.heavy_size hC i (hs hi) (hup.trans_lt (hw i hi)) (hc i hi)
  rw [← mul_sum] at hsum
  have hmem (i) (hi : i ∈ S) := q.level_mem i (q.inside hs hi)
  have hv : ∑ i ∈ S, (q.w i)⁻¹ ≤ 54*q.levelScale*(u*q.p)⁻¹ := by
    rw [← sum_fiberwise_of_maps_to hmem (fun i => (q.w i)⁻¹)]
    have band (h) (_hh : h ∈ q.levelsUsed) :
        (∑ i ∈ S with q.h i = h, (q.w i)⁻¹) ≤ (9/4)*(u*q.p)⁻¹ := by
      let V := S.filter fun i => q.h i = h
      have vs (i) (hi : i ∈ V) := (mem_filter.mp hi).1
      have vh (i) (hi : i ∈ V) := (mem_filter.mp hi).2
      have vp (i) (hi : i ∈ V) := q.weight_pos i (q.inside hs (vs i hi))
      have he := q.separated (S:=V) (fun i hi => q.inside hs (vs i hi))
        (fun i hi j hj => ⟨(hph i (vs i hi)).trans (hph j (vs j hj)).symm,
          (vh i hi).trans (vh j hj).symm⟩)
      have step (i j) (hi : i ∈ V) (hj : j ∈ V) (e : 9/5*q.w i ≤ q.w j) :
          9/5*(q.w j)⁻¹ ≤ (q.w i)⁻¹ := by
        rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (vp j hj) (vp i hi),one_mul]
        exact e
      have hg : Separated V (fun i => (q.w i)⁻¹) (9/5) :=
        fun i hi j hj hn => ((he i hi j hj hn).imp (step i j hi hj) (step j i hj hi)).symm
      refine (geometric_sum hg (by norm_num) (show 0 ≤ (u*q.p)⁻¹ by positivity)
        (fun i hi => inv_nonneg.mpr (vp i hi).le)
        (fun i hi => by simpa only [one_div] using
          one_div_le_one_div_of_le (mul_pos hu' hp) (hw i (vs i hi)).le)).trans_eq ?_
      ring
    have hh := sum_le_sum band
    rw [sum_const,nsmul_eq_mul] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right q.level_count
      (show 0 ≤ (u*q.p)⁻¹ by positivity)]
  exact hsum.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by field_simp; ring))

/-- Equation (2), with U in place of T through the end of the plateau. -/
theorem eq2 {x : RowData m k} {c₁ C d u : ℝ} (r : q.Rows x c₁ C d) (hu : 1 ≤ u) :
    (∑ i ∈ q.eligible with q.w i ≤ u*q.p, q.w i) ≤ 108*(u*q.p)*q.levelScale ∧
    (∑ i ∈ q.eligible with u*q.p < q.w i, q.size i) ≤ 108*C*q.B*q.levelScale/u ∧
    (∑ i ∈ q.eligible, q.w i) ≤ 15*q.p*q.mStar ∧
    (∑ i ∈ q.eligible with (q.G i).old n, q.w i) ≤ q.p/L n^20 := by
  refine ⟨q.light hu (q.inside (filter_subset _ _)) (fun _ hi => (mem_filter.mp hi).2),
    q.heavy hu r.constants.2 (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2) ?_,
    q.total_weights Subset.rfl,
    q.old_weights (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)⟩
  exact fun i hi => (r.eq1 i (mem_filter.mp (mem_filter.mp hi).1).1).count


/-- The actual common update, including the transition into the first late input. -/
theorem next_weight (i : ι) (S : Finset (Fin k)) :
    ((q.G i).retain S).weight n (q.now+1-q.lateStart) q.Cd =
      q.w i * (if q.lateStart ≤ q.now ∧ (q.G i).old n then growth n q.Cd else 1) := by
  by_cases h : q.lateStart ≤ q.now
  · rw [show q.now+1-q.lateStart = q.lateSteps+1 by unfold lateSteps; omega,
      Group.retain_weight]
    simp only [h,true_and,w]
  · rw [show q.now+1-q.lateStart = 0 by omega,Group.early_weight,w,
      show q.lateSteps = 0 by unfold lateSteps; omega,Group.early_weight,
      ite_eq_right (fun hh => h hh.1),mul_one]
    rfl

/-- Every surviving group's weight relative to the current price
decreases by at least a factor 1.8, including across a restart. -/
theorem relative_decrease (i : ι) (hi : i ∈ q.I) (S : Finset (Fin k))
    {p' : ℝ} (hp : 2*q.p ≤ p') :
    9/5 * (((q.G i).retain S).weight n (q.now+1-q.lateStart) q.Cd / p') ≤ q.w i/q.p := by
  have hq := q.pp
  have hp' := (show 0 < 2*q.p by positivity).trans_le hp
  have hw := q.weight_pos i hi
  have ha : (if q.lateStart ≤ q.now ∧ (q.G i).old n then growth n q.Cd else (1:ℝ)) ≤ 10/9 :=
    by split
       · exact q.grow_le
       · norm_num
  rw [q.next_weight,← mul_div_assoc,div_le_div_iff₀ hp' hq]
  linarith only [mul_le_mul_of_nonneg_left hp hw.le,
    mul_le_mul_of_nonneg_left ha (mul_pos hw hq).le]

theorem first_plateau_bound (hl : q.lateStart ≤ q.now) :
    (∑ i ∈ q.I with q.phaseOne i = true, q.w i) ≤ q.earlyBound/2^⌈150*T n⌉₊ ∧
    q.earlyBound/2^⌈150*T n⌉₊ ≤ q.p/L n^30 := by
  refine ⟨q.early_weights (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2) _ ?_,
    q.plateau_decay⟩
  exact fun i hi => (q.first_old i (mem_filter.mp hi).1 (mem_filter.mp hi).2 hl).2

end Groups
end Slicing.Paper
end
end

@[expose] public section

/-!
# Combining the deletion counts on page 38

Use the price and the slack of the original manuscript. The direct and
matrix tests and the prescribed and old deletions are measured in the same
units after the identity λ² LT = η².
-/
noncomputable section
namespace Slicing.Manuscript
open Filter

def eta2 (n k : ℕ) := 1 / (T n * (slack n k)^2)

variable {n k : ℕ}

theorem lam_sq (hl : 0 ≤ L n) :
    lam n k ^ 2 = eta2 n k / (L n * T n) := by
  rw [lam, eta2, H, div_pow, mul_pow, mul_pow, Real.sq_sqrt hl,
    one_pow, div_div]
  ring

/-- Total u from prescribed and preliminary deletions, v from old rows,
and w from the remaining tests. These estimates apply also to the prefix
ending at a putative last deletion. -/
theorem last_count (n k : ℕ) {C Z u v w : ℝ} (hl : 0 < L n) (ht : 1 ≤ T n)
    (hs : 1 ≤ slack n k) (hc : 1 ≤ C) (hz : 0 ≤ Z) (hz' : Z ≤ 2*k*lam n k)
    (hu : u ≤ C*(1/(lam n k)^2+L n*(T n)^2)*Z)
    (hv : v ≤ C*(L n*(T n)^2)*Z) (hw : w ≤ C*(L n*T n/eta2 n k)*Z) :
    u+v+w ≤ (8*C)*k / lam n k := by
  have ht' := zero_lt_one.trans_le ht
  have hs' := zero_lt_one.trans_le hs
  have hc' := zero_lt_one.trans_le hc
  have hlam : 0 < lam n k := one_div_pos.mpr (mul_pos (H_pos hl ht') hs')
  have he : L n * T n / eta2 n k = 1 / (lam n k)^2 := by
    rw [lam_sq hl.le, one_div, inv_div]
  have hlt : L n*(T n)^2 ≤ 1/(lam n k)^2 := by
    rw [← he, eta2, one_div, div_inv_eq_mul]
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ L n*(T n)^2)
      (one_le_pow₀ hs (n := 2))).trans_eq (by ring)
  calc
    u+v+w ≤ 4*C*(1/(lam n k)^2)*Z := by
      rw [he] at hw
      linarith only [hu,hv,hw,mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlt hc'.le) hz]
    _ ≤ 4*C*(1/(lam n k)^2)*(2*k*lam n k) :=
      mul_le_mul_of_nonneg_left hz' (by positivity)
    _ = _ := by field_simp; ring

theorem eta2_zero {d u : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hD : Tendsto (fun i => deficit (d i) (u i)) atTop atTop) :
    Tendsto (fun i => eta2 (d i) (u i)) atTop (nhds 0) := by
  have hs := slack_grows hd hD
  have ht : Tendsto (fun i => T (d i)) atTop atTop := tendsto_T.comp hd
  simpa only [eta2, one_div, sq, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (ht.atTop_mul_atTop₀ (hs.atTop_mul_atTop₀ hs))

/-- For L ≥ 1 the elementary inequality log L ≤ √L follows by
applying log x ≤ x − 1 with x = L^(1/4). -/
theorem T_sq_le_L (hl : 1 ≤ L n) : T n ^ 2 ≤ L n := by
  have hp := zero_lt_one.trans_le hl
  have ht : 0 ≤ T n := Real.log_nonneg hl
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp))
  rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hp.le] at h
  have hu : T n ≤ Real.sqrt (L n) := by
    unfold T
    linarith only [h,sq_nonneg (Real.sqrt (Real.sqrt (L n))-2),
      Real.sq_sqrt (Real.sqrt_nonneg (L n))]
  exact (pow_le_pow_left₀ ht hu 2).trans_eq (Real.sq_sqrt hp.le)

/-- Squared scale of the early column tolerance, before absolute factors. -/
def W1sq (n k : ℕ) := lam n k ^ 2 * (T n)^3

theorem W1sq_le_eta2 (hl : 1 ≤ L n) : W1sq n k ≤ eta2 n k := by
  have ht : 0 ≤ T n := Real.log_nonneg hl
  have hp := zero_lt_one.trans_le hl
  rw [W1sq, lam_sq hp.le]
  rcases ht.eq_or_lt with h | h
  · simp [eta2, ← h]
  have he : 0 ≤ eta2 n k := by unfold eta2; positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hp h)]
  apply mul_le_mul_of_nonneg_left _ he
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (T_sq_le_L hl) ht

theorem eventually_W1sq_le_eta2 {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    ∀ᶠ i in atTop, ∀ k, W1sq (d i) k ≤ eta2 (d i) k := by
  filter_upwards [(tendsto_L.comp hd).eventually (eventually_ge_atTop 1)] with i hi k
  exact W1sq_le_eta2 hi

end Slicing.Manuscript
end
end

@[expose] public section

/-! # Initial parameters from §§1 and 7 -/
noncomputable section
namespace Slicing.Manuscript
open Finset

/-- The constants do not depend on the dimension. -/
structure Constants where
  ce : ℝ
  cw : ℝ
  cu : ℝ
  δ : ℝ
  cR : ℝ
  J : ℝ
  M : ℝ
  C₀ : ℝ
  Cf : ℝ
  Ch : ℝ
  C : ℝ
  ce_pos : 0 < ce
  cw_pos : 0 < cw
  cu_pos : 0 < cu
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  cR_pos : 0 < cR
  cR_le : cR ≤ 1/324
  J_ge : 1 ≤ J
  M_ge : 1 ≤ M
  C₀_ge : 1344 ≤ C₀
  Cf_ge : 1375 ≤ Cf
  Ch_pos : 0 < Ch
  C_ge : 1 ≤ C

def firstLength (n : ℕ) := ⌈T n⌉₊
def extraLength (n : ℕ) := ⌈((20:ℕ):ℝ) * Real.logb 2 (L n)⌉₊

namespace Constants
def W₀ (c : Constants) (n : ℕ) := (c.cw * c.ce) / (L n * T n)
def Wu (c : Constants) (n k : ℕ) := c.cu / Real.sqrt c.J * lam n k * Real.sqrt (T n)
def κ (c : Constants) (n k : ℕ) := c.δ / (L n ^ 3 * Real.sqrt (lam n k))
def initialFactor (c : Constants) :=
  172/(c.cu/Real.sqrt c.J)^2 + 1/(c.δ*(c.cw*c.ce))^2
end Constants

structure Large (c : Constants) (n k : ℕ) : Prop where
  hn : 0 < n
  hk : 0 < k
  hl : 1 ≤ L n
  ht : 100 ≤ T n
  hs : 1 ≤ slack n k
  hδ : 1 ≤ c.δ * L n

namespace Large
variable {n k : ℕ} {c : Constants} (h : Large c n k)
include h

theorem T_ge : 1 ≤ T n := by linarith only [h.ht]
theorem lp : 0 < L n := zero_lt_one.trans_le h.hl
theorem tp : 0 < T n := zero_lt_one.trans_le h.T_ge
theorem sp : 0 < slack n k := zero_lt_one.trans_le h.hs
theorem price_pos : 0 < lam n k := one_div_pos.mpr (mul_pos (H_pos h.lp h.tp) h.sp)
theorem price_le : lam n k ≤ 1 := by
  have hsqrt : 1 ≤ Real.sqrt (L n) := by simpa using Real.sqrt_le_sqrt h.hl
  apply (div_le_one (mul_pos (H_pos h.lp h.tp) h.sp)).mpr
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hsqrt h.T_ge) h.hs

theorem T_le : T n ≤ L n := (Real.log_le_sub_one_of_pos h.lp).trans (by linarith)
theorem kappa_pos : 0 < c.κ n k :=
  div_pos c.δ_pos (mul_pos (pow_pos h.lp _) (Real.sqrt_pos.mpr h.price_pos))

theorem kappa_le : c.κ n k ≤ 1/8 := by
  have hst : slack n k ≤ T n :=
    (le_self_pow₀ h.hs (by decide : (8:ℕ) ≠ 0)).trans (slack_eight h.tp.le)
  have hl := h.lp
  have hs := h.sp
  have ht := h.tp
  have hp := h.price_pos
  have hbase : H n * slack n k ≤ (L n ^ 2)^2 := by
    have hr : Real.sqrt (L n) ≤ L n := Real.sqrt_le_iff.mpr ⟨hl.le,le_self_pow₀ h.hl (by decide)⟩
    have ht' := h.T_le
    calc
      _ ≤ L n * L n * L n := by unfold H; gcongr; exact hst.trans ht'
      _ = L n ^ 3 := by ring
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ h.hl (by decide)
  have hu : 1 ≤ (L n ^ 2) * Real.sqrt (lam n k) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow,Real.sq_sqrt hp.le,lam,← mul_div_assoc,mul_one]
    exact (one_le_div (mul_pos (H_pos hl ht) hs)).mpr hbase
  rw [Constants.κ,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu hl.le, h.T_le,h.ht,c.δ_le]

end Large
end Slicing.Manuscript
end
end

@[expose] public section

/-! # Uniform initial signs, §7

At the smallest of the sampled blocks, pair a sum with its negative.
On a successful pair at most one sign hits the interval. The enlarged
interval for the remaining blocks still has radius at most one eighth
of their smallest starting norm. This integrates out one block at a time. -/

noncomputable section
namespace Slicing.Manuscript.Block
open Finset
variable {n : ℕ}

def signed (v : Fin n → ℝ) (S : Finset (Fin n)) (x : Vertex n) : ℝ :=
  ∑ i ∈ S, v i * point x i

def success (s z : ℝ) : ℝ :=
  if s/4 ≤ |z| ∧ |z| ≤ 4*s then 1 else 0

private lemma witness {s : ℝ} (hs : 0 < s) (z : ℝ) :
    8*s^2*z^2 - z^4 - 2*s^4 ≤ 16*s^4 * success s z := by
  unfold success
  split
  · linarith only [sq_nonneg (4*s^2 - z^2),sq_nonneg (s^2)]
  next hn =>
    rw [mul_zero]
    by_cases h : s/4 ≤ |z|
    · have hbig := pow_le_pow_left₀ (by positivity : 0 ≤ 4*s)
        (le_of_not_ge (fun h' => hn ⟨h,h'⟩)) 2
      rw [sq_abs] at hbig
      linarith only [mul_le_mul_of_nonneg_right hbig (sq_nonneg z),
        sq_nonneg (s^2),sq_nonneg (z^2)]
    · have hsmall := pow_le_pow_left₀ (abs_nonneg z) (le_of_not_ge h) 2
      rw [sq_abs] at hsmall
      linarith only [mul_le_mul_of_nonneg_right hsmall (sq_nonneg s),
        sq_nonneg (s^2),sq_nonneg (z^2)]

theorem success_count (v : Fin n → ℝ) (S : Finset (Fin n)) {s : ℝ}
    (hs : 0 < s) (hl : 3/4*s^2 ≤ ∑ r ∈ S, (v r)^2)
    (hu : (∑ r ∈ S, (v r)^2) ≤ s^2) :
    (Fintype.card (Vertex n) : ℝ) ≤ 16 * ∑ x, success s (signed v S x) := by
  have h := sum_le_sum (s := univ) fun x => fun _ => witness hs (signed v S x)
  obtain ⟨h2,h4⟩ := Rad.moments v S
  unfold signed at *
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,h2,h4] at h
  have hq := pow_le_pow_left₀ (by positivity) hu 2
  have hn : 0 ≤ ∑ i ∈ S, (v i)^4 := by positivity
  have hm : 0 ≤ (Fintype.card (Vertex n) : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (pow_pos hs 4)
  linarith only [h,mul_le_mul_of_nonneg_left hq hm,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (sq_nonneg s)) hm,
    mul_nonneg hm hn]

def hit (r z : ℝ) : ℝ := if |z| < r then 1 else 0

def switch (S : Finset (Fin n)) (p : Vertex n × Vertex n) : Vertex n × Vertex n :=
  (fun i => if i ∈ S then p.2 i else p.1 i,
   fun i => if i ∈ S then p.1 i else p.2 i)

theorem pair_sum (v : Fin n → ℝ) (J S : Finset (Fin n)) (hS : S ⊆ J)
    (f : ℝ → ℝ) :
    (Fintype.card (Vertex n) : ℝ) * (∑ x, f (signed v J x)) =
    ∑ y, ∑ x, f (signed v (J \ S) x + signed v S y) := by
  have h : Function.Involutive (switch S) := by
    intro z
    ext i <;> by_cases hi : i ∈ S <;> simp [switch,hi]
  have he (p : Vertex n × Vertex n) :
      signed v J (switch S p).1 = signed v (J \ S) p.1 + signed v S p.2 := by
    unfold signed
    rw [← sum_sdiff hS]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp [point,switch,(mem_sdiff.mp hi).2]
    · apply sum_congr rfl
      intro i hi
      simp [point,switch,hi]
  have hp := Equiv.sum_comp h.toPerm (fun p => f (signed v J p.1))
  change (∑ p, f (signed v J (switch S p).1)) = _ at hp
  simp only [he,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hp
  rw [sum_comm (s := univ) (t := univ)]
  exact hp.symm

private theorem hit_pair {s r z : ℝ} (hs : 0 < s) (hr : r ≤ s/8)
    (h : s/4 ≤ |z| ∧ |z| ≤ 4*s) (y : ℝ) :
    hit r (y+z) + hit r (y-z) ≤ hit (s*5) y := by
  have h1 (w : ℝ) (hw : |w| ≤ 4*s) (h' : |y+w| < r) : |y| < s*5 := by
    have hh := abs_sub (y+w) w
    rw [add_sub_cancel_right] at hh
    linarith
  have h2 : |y+z| < r → ¬ |y-z| < r := by
    intro h₁ h₂
    have hu := abs_sub (y+z) (y-z)
    rw [show y+z-(y-z) = 2*z by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
    linarith [h.1]
  unfold hit
  by_cases hy : |y+z| < r
  · rw [ite_eq_left hy,ite_eq_right (h2 hy),ite_eq_left (h1 z h.2 hy),add_zero]
  rw [ite_eq_right hy,zero_add]
  by_cases hh : |y-z| < r
  · have hm := h1 (-z) (by simpa using h.2) (by simpa [sub_eq_add_neg] using hh)
    rw [ite_eq_left hh,ite_eq_left hm]
  rw [ite_eq_right hh]
  split <;> norm_num

private theorem sym_count (v : Fin n → ℝ) (J S : Finset (Fin n)) (hS : S ⊆ J)
    (b r : ℝ) :
    2*(Fintype.card (Vertex n) : ℝ) * (∑ x, hit r (signed v J x - b)) =
    ∑ y, ∑ x, (hit r (signed v (J \ S) x - b + signed v S y) +
                hit r (signed v (J \ S) x - b - signed v S y)) := by
  let g (y : Vertex n) := ∑ x, hit r (signed v (J \ S) x - b + signed v S y)
  let neg (y : Vertex n) := fun i => !(y i)
  have hh : Function.Involutive neg := by intro y; ext; simp [neg]
  have hn y : signed v S (neg y) = -signed v S y := by
    rw [signed,signed,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases hi : y i <;> simp [point,neg,hi]
  have hp : ∑ y, g (neg y) = ∑ y, g y := Equiv.sum_comp hh.toPerm g
  have hb := pair_sum v J S hS (fun z => hit r (z-b))
  rw [mul_assoc,hb,two_mul]
  simp only [g,hn,← sub_eq_add_neg] at hp
  simp only [sum_add_distrib]
  rw [hp]
  simp only [sub_add_eq_add_sub]

theorem step (v : Fin n → ℝ) (J S : Finset (Fin n)) (hS : S ⊆ J)
    {s r A : ℝ} (hs : 0 < s) (hr : r ≤ s/8)
    (hl : 3/4*s^2 ≤ ∑ i ∈ S, (v i)^2)
    (hu : (∑ i ∈ S, (v i)^2) ≤ s^2) (ha : 0 ≤ A)
    (h : ∀ b t : ℝ, t ≤ s*5 → (∑ x, hit t (signed v (J \ S) x - b)) ≤ A)
    (b : ℝ) :
    (∑ x, hit r (signed v J x - b)) ≤ 31/32*A := by
  have bound (y : Vertex n) :
      ∑ x, (hit r (signed v (J \ S) x - b + signed v S y) +
                hit r (signed v (J \ S) x - b - signed v S y)) ≤
      2*A - success s (signed v S y)*A := by
    unfold success
    split
    next hh =>
      apply (sum_le_sum (s := univ) fun x _ =>
        hit_pair hs hr hh (signed v (J \ S) x - b)).trans
      linarith only [h b (s*5) le_rfl]
    next =>
      rw [sum_add_distrib,zero_mul,sub_zero]
      have h₁ := h (b - signed v S y) r (by linarith)
      have h₂ := h (b + signed v S y) r (by linarith)
      simp only [sub_sub_eq_add_sub,← sub_sub] at h₁ h₂
      simp only [sub_add_eq_add_sub]
      linarith only [h₁,h₂]
  have hh := sum_le_sum (s := univ) fun y _ => bound y
  rw [← sym_count v J S hS b r,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card (Vertex n) : ℝ))
  linarith only [hh,mul_le_mul_of_nonneg_right (success_count v S hs hl hu) ha]

end Slicing.Manuscript.Block
end
end

@[expose] public section

/-! # Marked rows in §7

The stopping threshold is κ times the starting length of block l₀
(indexed from one). There are t more blocks after the first l₀.
All data here precede the choice of signs. -/
noncomputable section
namespace Slicing.Manuscript.Marks
open Finset
variable {n k : ℕ}

def Blocks (a : Fin n → ℝ) (J : Finset (Fin n)) (l₀ : ℕ) (κ b : ℝ) : Prop :=
  ∃ (S : ℕ → Finset (Fin n)) (s : ℕ → ℝ),
  (∀ i < l₀, S i ⊆ J) ∧
  (∀ i < l₀, ∀ t < l₀, i ≠ t → Disjoint (S i) (S t)) ∧
  (∀ i < l₀, 0 < s i) ∧
  (∀ i < l₀, b = κ * s (l₀-1)) ∧
  (∀ i t, i+t < l₀ → s (i+t) ≤ s i / 2^t) ∧
  (∀ i < l₀, 3/4*(s i)^2 ≤ ∑ r ∈ S i, (a r)^2) ∧
  (∀ i < l₀, (∑ r ∈ S i, (a r)^2) ≤ (s i)^2)

structure Prepared (a : Fin k → Fin n → ℝ) (P : Finset (Fin n))
    (l₀ t : ℕ) (p Wu W₀ κ : ℝ) where
  J : Finset (Fin n)
  H : Finset (Fin k)
  b : Fin k → ℝ
  prescribed : P ⊆ J
  count : (J.card:ℝ) ≤ (P.card:ℝ) +
    k * (4 * (p/Wu^2) * ((l₀:ℝ) + t) + 1 / (W₀ * (κ * 2^t))^2)
  positive : ∀ j ∈ H, 0 < b j
  blocks : ∀ j ∈ H, Blocks (a j) J l₀ κ (b j)
  small : ∀ j ∈ H, (∑ i ∈ univ \ J, (a j i)^2) ≤ (b j / (κ * 2^t))^2
  moving : ∀ i ∉ J, (∑ j ∈ univ \ H, p * (a j i)^2 / (∑ r ∈ univ \ J, (a j r)^2)) ≤ Wu^2
  stopped : ∀ i ∉ J, (∑ j ∈ H, (a j i / b j)^2) ≤ W₀^2

end Slicing.Manuscript.Marks
end
end

@[expose] public section

/-! # A common initial signing, page 15 -/
noncomputable section
namespace Slicing.Manuscript
open Finset Block
variable {n k l t : ℕ} {κ p Wu W₀ : ℝ}

theorem Marks.Blocks.avoid {v : Fin n → ℝ} {J : Finset (Fin n)} {b : ℝ}
    (blocks : Marks.Blocks v J l κ b) (hκ : κ ≤ 1/8) (a : ℝ) :
    (∑ x, hit b (signed v J x - a)) ≤ (31/32:ℝ)^(l/6) * Fintype.card (Vertex n) := by
  obtain ⟨S,s,sub,dis,pos,ht,dec,low,high⟩ := blocks
  have half (i j : ℕ) (hi : i ≤ j) (hj : j < l) :
      s j ≤ s i / 2^(j-i) := by
    simpa only [Nat.add_sub_of_le hi] using dec i (j-i) (by omega)
  have aux (q : ℕ) (F : Finset (Fin n)) (r c : ℝ) (hq : 6*q ≤ l)
      (hF : ∀ i < q, S (6*i) ⊆ F)
      (hr : ∀ i < q, r ≤ s (6*i)/8) :
      (∑ x, hit r (signed v F x - c)) ≤ (31/32:ℝ)^q * Fintype.card (Vertex n) := by
    induction q generalizing F r c with
    | zero =>
      rw [pow_zero,one_mul]
      apply le_trans (b := ∑ _ : Vertex n, (1:ℝ)) _ (by simp)
      apply sum_le_sum
      intro x _
      unfold hit
      split <;> norm_num
    | succ q ih =>
      have hq' : 6*q < l := by omega
      rw [pow_succ',mul_assoc]
      apply step v F (S (6*q)) (hF q (by omega)) (pos _ hq')
        (hr q (by omega)) (low _ hq') (high _ hq') (by positivity)
      intro b' t' ht'
      apply ih _ t' b' (by omega)
      · intro i hi x hx
        exact mem_sdiff.mpr ⟨hF i (by omega) hx, disjoint_left.mp
          (dis _ (by omega : 6*i < l) _ hq' (by omega)) hx⟩
      intro i hi
      have hh := half (6*i) (6*q) (by omega) hq'
      have h64 : (64:ℝ) ≤ 2^(6*q-6*i) :=
        (show (64:ℝ) = 2^6 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
      have h1 := div_le_div_of_nonneg_left (pos (6*i) (by omega)).le
        (by norm_num : (0:ℝ)<64) h64
      linarith only [ht',hh,h1,pos (6*i) (by omega)]
  apply aux (l/6) J b a (by omega) (fun i hi => sub _ (by omega))
  intro i hi
  have hl : l-1 < l := by omega
  have hm : s (l-1) ≤ s (6*i) :=
    (half (6*i) (l-1) (by omega) hl).trans
      (div_le_self (pos _ (by omega)).le (one_le_pow₀ (by norm_num)))
  rw [ht _ hl]
  linarith only [mul_le_mul_of_nonneg_right hκ (pos _ hl).le,hm]

def pinnedPoint (J : Finset (Fin n)) (x : Vertex n) (i : Fin n) : ℝ :=
  if i ∈ J then point x i else 0

theorem score_partial (v : Fin n → ℝ) (J : Finset (Fin n)) (x : Vertex n) (b : ℝ) :
    score v b (pinnedPoint J x) = signed v J x - b := by
  simp [score,pinnedPoint,signed,mul_ite]

theorem failure_rate {T : ℝ} (ht : 0 < T) (hl : T ≤ l) :
    (31/32:ℝ)^(l/6) * T^3 ≤ 558^3 := by
  let m := l/18
  have hm : (l:ℝ) ≤ 18*((m:ℝ)+1) := by
    exact_mod_cast (show l ≤ 18*(m+1) by unfold m; omega)
  have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/31) m
  rw [show (1:ℝ)+1/31 = 32/31 by norm_num] at h
  have ha : T ≤ 558 * (32/31:ℝ)^m := by
    linarith only [ht,hl,hm,h,Nat.cast_nonneg (α:=ℝ) m]
  have hb := pow_le_pow_left₀ ht.le ha 3
  rw [mul_pow, ← pow_mul] at hb
  have hc := pow_le_pow_right₀ (show (1:ℝ) ≤ 32/31 by norm_num)
    (show m*3 ≤ l/6 by unfold m; omega)
  rw [show (31/32:ℝ) = (32/31:ℝ)⁻¹ by norm_num,inv_pow,inv_mul_le_iff₀ (by positivity)]
  exact hb.trans ((mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 558^3)).trans_eq
    (mul_comm _ _))

theorem Marks.Prepared.sign {a : Fin k → Fin n → ℝ} {P : Finset (Fin n)}
    (u : Marks.Prepared a P l t p Wu W₀ κ) (b : Fin k → ℝ) (hκ : κ ≤ 1/8) :
    ∃ x : Vertex n, ∃ E : Finset (Fin k), E ⊆ u.H ∧
      (E.card:ℝ) ≤ (31/32:ℝ)^(l/6) * k ∧
      (∀ j ∈ E, |score (a j) (b j) (pinnedPoint u.J x)| < u.b j) ∧
      ∀ j ∈ u.H \ E, u.b j ≤ |score (a j) (b j) (pinnedPoint u.J x)| := by
  let E (x : Vertex n) := u.H.filter fun j => |signed (a j) u.J x - b j| < u.b j
  obtain ⟨x,_,hx⟩ := exists_min_image univ (fun x => (E x).card) univ_nonempty
  refine ⟨x,E x,filter_subset _ _,?_,?_,?_⟩
  · have hh := sum_le_sum fun j hj => (u.blocks j hj).avoid hκ (b j)
    rw [sum_comm,sum_const,nsmul_eq_mul] at hh
    simp only [hit,sum_boole] at hh
    have hmin := sum_le_sum (s := univ) fun y hy =>
      (Nat.cast_le (α:=ℝ)).mpr (hx y hy)
    rw [sum_const,card_univ,nsmul_eq_mul] at hmin
    have hk : (u.H.card:ℝ) ≤ k := by
      exact_mod_cast (card_le_univ u.H).trans_eq (Fintype.card_fin _)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card (Vertex n):ℝ))
    refine (hmin.trans hh).trans ?_
    exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (31/32:ℝ)^(l/6) * Fintype.card (Vertex n))).trans_eq (by ring)
  · intro j hj
    rw [score_partial]
    exact (mem_filter.mp hj).2
  intro j hj
  rw [score_partial]
  exact le_of_not_gt fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)

end Slicing.Manuscript
end
end

@[expose] public section

/-! # Halving blocks for a moving mark
A block records the free set at its start. Taking the difference between
two successive free sets produces exactly the coefficients deleted in
that block. At the stopping time the last recorded set stays fixed. -/
noncomputable section
namespace Slicing.Manuscript.Marks
open Finset
variable {n : ℕ} {a : Fin n → ℝ} {F : Finset (Fin n)}
  {M l₀ t : ℕ} {κ : ℝ}

def mass (a : Fin n → ℝ) (F : Finset (Fin n)) := ∑ i ∈ F, (a i)^2

theorem mass_nn (a : Fin n → ℝ) (F : Finset (Fin n)) : 0 ≤ mass a F :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem mass_mono (a : Fin n → ℝ) {F G : Finset (Fin n)} (h : F ⊆ G) :
    mass a F ≤ mass a G :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

theorem mass_pos (ha : ∀ i, a i ≠ 0) {i} (hi : i ∈ F) : 0 < mass a F :=
  (sq_pos_of_ne_zero (ha i)).trans_le (single_le_sum
    (f := fun r => (a r)^2) (fun _ _ => sq_nonneg _) hi)

theorem mass_erase (a : Fin n → ℝ) {i} (hi : i ∈ F) :
    mass a (F.erase i) + (a i)^2 = mass a F := sum_erase_add _ _ hi

structure Track (a : Fin n → ℝ) (F : Finset (Fin n)) (M : ℕ) where
  d : ℕ
  B : ℕ → Finset (Fin n)
  length : d ≤ M
  rem : F ⊆ B d
  nest : ∀ i < d, B (i+1) ⊆ B i
  prev : ∀ i < d, 0 < mass a (B i)
  ratio : ∀ i < d, mass a (B (i+1)) ≤ mass a (B i) / 4
  current : d < M → mass a (B d) ≤ 4 * mass a F

namespace Track
def start (a : Fin n → ℝ) (F : Finset (Fin n)) (M : ℕ) : Track a F M where
  d := 0
  B := fun _ => F
  length := Nat.zero_le _
  rem := Subset.refl _
  nest := by simp
  prev := by simp
  ratio := by simp
  current := by intro; linarith only [mass_nn a F]

variable (u : Track a F M)
def keep {i : Fin n} (h : u.d < M → mass a (u.B u.d) ≤ 4 * mass a (F.erase i)) :
    Track a (F.erase i) M where
  d := u.d
  B := u.B
  length := u.length
  rem := (erase_subset i F).trans u.rem
  nest := u.nest
  prev := u.prev
  ratio := u.ratio
  current := h

def advance {i : Fin n} (hi : i ∈ F) (ha : ∀ i, a i ≠ 0)
    (hm : u.d < M) (h : mass a (F.erase i) ≤ mass a (u.B u.d)/4) :
    Track a (F.erase i) M where
  d := u.d + 1
  B := Function.update u.B (u.d+1) (F.erase i)
  length := hm
  rem := by simp
  nest := by
    intro j hj
    by_cases h' : j = u.d
    · subst j
      simpa using (erase_subset i F).trans u.rem
    · simp only [Function.update_of_ne (show j+1 ≠ u.d+1 from by omega),
        Function.update_of_ne (show j ≠ u.d+1 from by omega)]
      exact u.nest j (by omega)
  prev := by
    intro j hj
    rw [Function.update_of_ne (show j ≠ u.d+1 from by omega)]
    by_cases h' : j = u.d
    · subst j; exact mass_pos ha (u.rem hi)
    · exact u.prev j (by omega)
  ratio := by
    intro j hj
    by_cases h' : j = u.d
    · subst j; simpa using h
    · simp only [Function.update_of_ne (show j+1 ≠ u.d+1 from by omega),
        Function.update_of_ne (show j ≠ u.d+1 from by omega)]
      exact u.ratio j (by omega)
  current := by
    intro _
    rw [Function.update_self]
    linarith only [mass_nn a (F.erase i)]

theorem mono {j i : ℕ} (hij : i ≤ j) (hj : j ≤ u.d) : u.B j ⊆ u.B i := by
  induction j, hij using Nat.le_induction with
  | base => exact Subset.refl _
  | succ j hij ih => exact (u.nest j hj).trans (ih (by omega))

def s (i : ℕ) : ℝ := Real.sqrt (mass a (u.B i))
def target (l₀ : ℕ) (κ : ℝ) : ℝ := κ * u.s (l₀-1)

theorem sq_s (i : ℕ) : (u.s i)^2 = mass a (u.B i) := Real.sq_sqrt (mass_nn _ _)

theorem decay (i t : ℕ) (h : i+t ≤ u.d) : u.s (i+t) ≤ u.s i / 2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs : u.s (i+t+1) ≤ u.s (i+t)/2 := by
      have hsq : (u.s (i+t+1))^2 ≤ (u.s (i+t)/2)^2 := by
        rw [div_pow, sq_s, sq_s]
        norm_num
        exact u.ratio _ h
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq
        (div_nonneg (Real.sqrt_nonneg _) (by norm_num)))
    rw [pow_succ, ← div_div]
    exact hs.trans (div_le_div_of_nonneg_right (ih (by omega)) (by norm_num))

theorem target_pos (hl : 0 < l₀) (hκ : 0 < κ) (hs : l₀ ≤ u.d) :
    0 < u.target l₀ κ :=
  mul_pos hκ (Real.sqrt_pos.mpr (u.prev _ (by omega)))

theorem small (hl : 0 < l₀) (hκ : 0 < κ) (hs : l₀+t ≤ u.d) :
    mass a F ≤ (u.target l₀ κ / (κ * 2^t))^2 := by
  have hm := mass_mono a (u.rem.trans (u.mono (show l₀-1 + t ≤ u.d by omega) le_rfl))
  rw [← u.sq_s] at hm
  rw [target, mul_div_mul_left _ _ hκ.ne']
  exact hm.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (u.decay _ _ (by omega)) _)

theorem blocks (hl : l₀ ≤ u.d) (κ : ℝ) :
    Blocks a (univ \ F) l₀ κ (u.target l₀ κ) := by
  let S (i) := u.B i \ u.B (i+1)
  have dis (i j) (hij : i < j) (hj : j < l₀) : Disjoint (S i) (S j) := by
    apply disjoint_left.mpr
    intro v hi hv
    exact (mem_sdiff.mp hi).2 (u.mono hij (by omega) (mem_sdiff.mp hv).1)
  have add (i) (hi : i < l₀) :
      (∑ r ∈ S i, (a r)^2) + mass a (u.B (i+1)) = (u.s i)^2 := by
    rw [u.sq_s]
    exact sum_sdiff (u.nest i (by omega))
  refine ⟨S,u.s,?_,?_,fun i hi => Real.sqrt_pos.mpr (u.prev _ (by omega)),
    fun _ _ => rfl, fun i t h => u.decay i t (by omega),?_,?_⟩
  · intro i hi v hv
    exact mem_sdiff.mpr ⟨mem_univ _, fun hv' =>
      (mem_sdiff.mp hv).2 (u.mono (show i+1 ≤ u.d by omega) le_rfl (u.rem hv'))⟩
  · intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact dis i j hlt hj
    · exact (dis j i hgt hi).symm
  · intro i hi
    linarith only [add i hi,u.ratio i (by omega),u.sq_s i]
  · intro i hi
    linarith only [add i hi,mass_nn a (u.B (i+1))]

end Track
end Slicing.Manuscript.Marks
end
end

@[expose] public section

/-! # Counting deletions for moving and stopped marks

A block with starting squared length A and remaining squared length R
has value 4pR/(Wu²A). Since R ≥ A/4, removing a coordinate of square c
decreases this by at least pc/(Wu²R). When the block closes, replace
the next untouched block by a new active one. The terminal term pays
for all subsequent deletions at the fixed threshold. -/
noncomputable section
namespace Slicing.Manuscript.Marks
open Finset
variable {n : ℕ} {a : Fin n → ℝ} {F : Finset (Fin n)}
  {l₀ t : ℕ} {p Wu W₀ κ : ℝ}

structure Parameters (l₀ : ℕ) (p Wu W₀ κ : ℝ) : Prop where
  hl : 0 < l₀
  hp : 0 < p
  hu : 0 < Wu
  h₀ : 0 < W₀
  hκ : 0 < κ

def reserve (t : ℕ) (W₀ κ : ℝ) := 1 / (W₀ * (κ * 2^t))^2

namespace Track

def remaining (u : Track a F (l₀+t)) (p Wu W₀ κ : ℝ) : ℝ :=
  if u.d = l₀+t then mass a F / (W₀ * u.target l₀ κ)^2
  else 4 * (p/Wu^2) * (((l₀+t-u.d-1 : ℕ):ℝ) + mass a F / mass a (u.B u.d)) +
    reserve t W₀ κ

def fee (u : Track a F (l₀+t)) (p Wu W₀ κ : ℝ) (i : Fin n) : ℝ :=
  if u.d = l₀+t then (a i / u.target l₀ κ)^2 / W₀^2
  else (p * (a i)^2 / mass a F) / Wu^2

variable (u : Track a F (l₀+t))

theorem remaining_nonneg (h : Parameters l₀ p Wu W₀ κ) :
    0 ≤ u.remaining p Wu W₀ κ := by
  have hf := mass_nn a F
  have hb := mass_nn a (u.B u.d)
  have hp := h.hp
  unfold remaining reserve
  split <;> positivity

theorem fee_nonneg (h : Parameters l₀ p Wu W₀ κ) (i : Fin n) :
    0 ≤ u.fee p Wu W₀ κ i := by
  have hf := mass_nn a F
  have hp := h.hp
  unfold fee
  split <;> positivity

theorem remaining_le (h : Parameters l₀ p Wu W₀ κ) :
    u.remaining p Wu W₀ κ ≤
      4 * (p/Wu^2) * ((l₀+t-u.d : ℕ):ℝ) + reserve t W₀ κ := by
  have hp := h.hp
  have h₀ := h.h₀
  have hκ := h.hκ
  unfold remaining
  split
  next e =>
    have hk := u.target_pos h.hl hκ (by omega)
    have hr := u.small (t:=t) h.hl hκ e.ge
    rw [e,Nat.sub_self,Nat.cast_zero,mul_zero,zero_add]
    apply (div_le_div_of_nonneg_right hr (sq_nonneg _)).trans_eq
    unfold reserve
    field_simp
  next e =>
    have hm := u.length
    have he : l₀+t-u.d = l₀+t-u.d-1+1 := by omega
    have hf : mass a F / mass a (u.B u.d) ≤ 1 := by
      rcases (mass_nn a (u.B u.d)).eq_or_lt with hz|hz
      · simp [← hz]
      exact (div_le_one hz).mpr (mass_mono a u.rem)
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (add_le_add_right hf _).trans_eq (by exact_mod_cast he.symm)

private theorem normalized {A R S c : ℝ}
    (hA : 0 < A) (hR : 0 < R) (h : S+c=R) (hc : 0 ≤ c)
    (hp : 0 < p) (hu : 0 < Wu) (h4 : A ≤ 4*R) :
    (p*c/R)/Wu^2 + 4*(p/Wu^2)*(S/A) ≤ 4*(p/Wu^2)*(R/A) := by
  have he := mul_le_mul_of_nonneg_left h4 hc
  have hh : S = R - c := by linarith only [h]
  rw [hh]
  field_simp
  linarith only [he]

theorem erase_step (h : Parameters l₀ p Wu W₀ κ) (ha : ∀ i, a i ≠ 0)
    {i : Fin n} (hi : i ∈ F) :
    ∃ v : Track a (F.erase i) (l₀+t),
      u.fee p Wu W₀ κ i + v.remaining p Wu W₀ κ ≤ u.remaining p Wu W₀ κ := by
  by_cases hm : u.d = l₀+t
  · let v := u.keep (i:=i) (by intro h; omega)
    refine ⟨v,?_⟩
    have he : v.d = l₀+t := hm
    have hv : v.target l₀ κ = u.target l₀ κ := rfl
    rw [fee,ite_eq_left hm,remaining,ite_eq_left he,remaining,ite_eq_left hm,hv,div_pow,
        div_div,mul_pow,mul_comm (u.target l₀ κ ^ 2),← add_div,add_comm,mass_erase a hi]
  have hd : u.d < l₀+t := lt_of_le_of_ne u.length hm
  have hF := mass_pos ha hi
  have hb := mass_pos ha (u.rem hi)
  have ht := normalized hb hF (mass_erase a hi) (sq_nonneg _) h.hp h.hu (u.current hd)
  rw [fee,ite_eq_right hm,remaining,ite_eq_right hm]
  by_cases stop : mass a (F.erase i) ≤ mass a (u.B u.d)/4
  · let v := u.advance hi ha hd stop
    refine ⟨v,?_⟩
    have he : l₀+t-v.d = l₀+t-u.d-1 := by
      change l₀+t-(u.d+1) = _
      omega
    have hv := v.remaining_le h
    rw [he] at hv
    have hs := mass_nn a (F.erase i)
    have hp := h.hp
    have hn : 0 ≤ 4 * (p/Wu^2) * (mass a (F.erase i)/mass a (u.B u.d)) := by positivity
    linarith only [hv,hn,ht]
  · let v := u.keep (i:=i) (by intro _; linarith only [not_le.mp stop])
    refine ⟨v,?_⟩
    have he : v.d ≠ l₀+t := hm
    rw [remaining,ite_eq_right he,show v.d = u.d from rfl,show v.B = u.B from rfl]
    linarith only [ht]

end Track
end Slicing.Manuscript.Marks
end
end

@[expose] public section

/-! # Preparation and initialization of marked rows, §7

Perform prescribed deletions first. Then select a column only when
one of the two tests fails, recomputing both tests after each deletion.
The coordinates of J are selected before their signs. -/
noncomputable section
namespace Slicing.Manuscript.Marks
open Finset
variable {n k : ℕ} {l₀ t : ℕ} {p Wu W₀ κ : ℝ}

abbrev Tracks (a : Fin k → Fin n → ℝ) (F : Finset (Fin n)) (M : ℕ) :=
  ∀ j, Track (a j) F M

def stoppedSet {a : Fin k → Fin n → ℝ} {F M} (u : Tracks a F M) : Finset (Fin k) :=
  univ.filter fun j => (u j).d = M

variable {a : Fin k → Fin n → ℝ} {F : Finset (Fin n)}

def passes (u : Tracks a F (l₀+t)) (p Wu W₀ κ : ℝ) (i : Fin n) : Prop :=
  (∑ j ∈ univ \ stoppedSet u, (u j).fee p Wu W₀ κ i) ≤ 1 ∧
  (∑ j ∈ stoppedSet u, (u j).fee p Wu W₀ κ i) ≤ 1

theorem fails (u : Tracks a F (l₀+t)) (h : Parameters l₀ p Wu W₀ κ) {i}
    (bad : ¬ passes u p Wu W₀ κ i) : 1 < ∑ j, (u j).fee p Wu W₀ κ i := by
  by_contra! h'
  have sub (R : Finset (Fin k)) : (∑ j ∈ R, (u j).fee p Wu W₀ κ i) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ R)
      (fun j _ _ => (u j).fee_nonneg h i)).trans h'
  exact bad ⟨sub _,sub _⟩

theorem finish (P : Finset (Fin n)) (h : Parameters l₀ p Wu W₀ κ)
    (ha : ∀ j i, a j i ≠ 0) (F : Finset (Fin n)) (u : Tracks a F (l₀+t)) :
    ∃ (G : Finset (Fin n)) (v : Tracks a G (l₀+t)), G ⊆ F ∧ Disjoint G P ∧
      (∀ i ∈ G, passes v p Wu W₀ κ i) ∧
      (F.card : ℝ) ≤ G.card + ((F ∩ P).card : ℝ) + ∑ j, (u j).remaining p Wu W₀ κ := by
  classical
  by_cases done : Disjoint F P ∧ ∀ i ∈ F, passes u p Wu W₀ κ i
  · refine ⟨F,u,Subset.refl _,done.1,done.2,?_⟩
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (sum_nonneg (fun j _ => (u j).remaining_nonneg h))
  have candidate : ∃ i ∈ F, i ∈ P ∨ (Disjoint F P ∧ ¬ passes u p Wu W₀ κ i) := by
    by_cases d : Disjoint F P
    · have bad : ¬ ∀ i ∈ F, passes u p Wu W₀ κ i := fun hh => done ⟨d,hh⟩
      push Not at bad
      obtain ⟨i,hi,hb⟩ := bad
      exact ⟨i,hi,Or.inr ⟨d,hb⟩⟩
    obtain ⟨i,hi,hp⟩ := not_disjoint_iff.mp d
    exact ⟨i,hi,Or.inl hp⟩
  obtain ⟨i,hi,why⟩ := candidate
  choose w hw using fun j => (u j).erase_step h (ha j) hi
  obtain ⟨G,v,hG,hd,he,hv⟩ := finish P h ha (F.erase i) w
  refine ⟨G,v,hG.trans (erase_subset i F),hd,he,?_⟩
  have hstep := sum_le_sum (s:=univ) fun j _ => hw j
  rw [sum_add_distrib] at hstep
  have hsize : ((F.erase i).card:ℝ) + 1 = F.card := by
    exact_mod_cast card_erase_add_one hi
  rcases why with hP|⟨_,hb⟩
  · have hsize' : ((F.erase i ∩ P).card:ℝ) + 1 = (F ∩ P).card := by
      rw [show F.erase i ∩ P = (F ∩ P).erase i by ext; simp]
      exact_mod_cast card_erase_add_one (mem_inter.mpr ⟨hi,hP⟩)
    have hnn := sum_nonneg (s:=univ) fun j _ => (u j).fee_nonneg h i
    linarith only [hsize,hsize',hstep,hnn,hv]
  · have hsub : F.erase i ∩ P ⊆ F ∩ P := inter_subset_inter (erase_subset i F) (Subset.refl _)
    have hle : ((F.erase i ∩ P).card : ℝ) ≤ (F ∩ P).card := Nat.cast_le.mpr (card_le_card hsub)
    linarith only [hsize,hstep,hle,hv,fails u h hb]
termination_by F.card
decreasing_by exact card_erase_lt_of_mem hi

/-- The initial face uses P = ∅ and p = λ. For later preparations take
P to contain the prescribed deletions and p to be the next input price.
The stopping ratio κ equals δσ early and δσ/L^40 late. -/
theorem prepare (a : Fin k → Fin n → ℝ) (P : Finset (Fin n))
    {l₀ t : ℕ} {p Wu W₀ κ : ℝ} (ha : ∀ j i, a j i ≠ 0)
    (hl : 0 < l₀) (hp : 0 < p) (hu : 0 < Wu) (h₀ : 0 < W₀) (hκ : 0 < κ) :
    Nonempty (Prepared a P l₀ t p Wu W₀ κ) := by
  have h : Parameters l₀ p Wu W₀ κ := ⟨hl,hp,hu,h₀,hκ⟩
  let w := fun j => Track.start (a j) univ (l₀+t)
  obtain ⟨F,u,_,hd,hcap,hsize⟩ := finish P h ha univ w
  have hstop j (hj : j ∈ stoppedSet u) : (u j).d = l₀+t := (mem_filter.mp hj).2
  have hf : (univ \ (univ \ F)) = F := by ext; simp
  refine ⟨{
    J := univ \ F
    H := stoppedSet u
    b := fun j => (u j).target l₀ κ
    prescribed := fun i hi => mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp hd hi⟩
    count := ?_
    positive := fun j hj => (u j).target_pos hl hκ (by rw [hstop j hj]; omega)
    blocks := fun j hj => (u j).blocks (by rw [hstop j hj]; omega) _
    small := ?_
    moving := ?_
    stopped := ?_ }⟩
  · have hsum := sum_le_sum (s:=univ) fun j _ => (w j).remaining_le h
    simp only [w,Track.start,Nat.sub_zero,Nat.cast_add,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,reserve] at hsum
    rw [univ_inter] at hsize
    simp only [w,Track.start] at hsize
    have hc : ((univ \ F).card:ℝ) + F.card = ((univ:Finset (Fin n)).card:ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card (subset_univ F)
    linarith only [hc,hsize,hsum]
  · rw [hf]
    intro j hj
    exact (u j).small hl hκ (hstop j hj).ge
  · rw [hf]
    intro i hi
    have hF : i ∈ F := by simpa using hi
    apply (div_le_one (sq_pos_of_pos hu)).mp
    rw [sum_div]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (hcap i hF).1
    intro j hj
    have he : (u j).d ≠ l₀+t := fun hh =>
      (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
    rw [Track.fee,ite_eq_right he]
    rfl
  · intro i hi
    have hF : i ∈ F := by simpa using hi
    apply (div_le_one (sq_pos_of_pos h₀)).mp
    rw [sum_div]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (hcap i hF).2
    intro j hj
    rw [Track.fee,ite_eq_left (hstop j hj)]

end Slicing.Manuscript.Marks
end
end

@[expose] public section

/-! # The initial input of §1 after preparing all the marks in §7

The initial inequality is the convention β⁺ = B = C₀ k. The exceptional
baseline and the test slope on later inputs play no role in this convention.
Every row is normalized on the remaining coordinates. -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove
variable {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

def massFree (v : Fin n → ℝ) (J : Finset (Fin n)) :=
  Real.sqrt (∑ i ∈ univ \ J, v i ^ 2)

def onFace (v : Fin n → ℝ) (J : Finset (Fin n)) (i : Fin n) :=
  if i ∈ J then 0 else v i / massFree v J

theorem free_pos {v : Fin n → ℝ} {J : Finset (Fin n)}
    (hv : ∀ i, v i ≠ 0) (hj : J ≠ univ) : 0 < massFree v J := by
  have hx : ∃ i, i ∉ J := by
    by_contra! h
    exact hj (eq_univ_of_forall h)
  obtain ⟨i,hi⟩ := hx
  exact Real.sqrt_pos.mpr ((sq_pos_of_ne_zero (hv i)).trans_le
    (single_le_sum (f := fun l => (v l)^2) (fun _ _ => sq_nonneg _)
      (mem_sdiff.mpr ⟨mem_univ i, hi⟩)))

theorem onFace_unit {v : Fin n → ℝ} {J : Finset (Fin n)}
    (hp : 0 < massFree v J) : ∑ i, (onFace v J i)^2 = 1 := by
  have he : (∑ i, (onFace v J i)^2) =
      ∑ i ∈ univ \ J, (v i)^2 / massFree v J ^ 2 := by
    rw [← sum_filter_of_ne (p := fun i => i ∉ J) (by
      intro i _ h
      by_contra hh
      simp [onFace,hh] at h)]
    rw [← sdiff_eq_filter]
    exact sum_congr rfl fun i hi => by simp [onFace,(mem_sdiff.mp hi).2,div_pow]
  rw [he,← sum_div]
  have hs : massFree v J ^ 2 = ∑ i ∈ univ \ J, v i ^ 2 := Real.sq_sqrt (by positivity)
  rw [← hs,div_self (pow_ne_zero _ hp.ne')]

abbrev InitialMarks (a : Fin k → Fin n → ℝ) (c : Constants) :=
  Marks.Prepared a ∅ (firstLength n) (extraLength n) (lam n k)
    (c.Wu n k) (c.W₀ n) (c.κ n k)

structure Opening (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (c : Constants) where
  large : Large c n k
  prepared : InitialMarks a c
  x : Vertex n
  deferred : Finset (Fin k)
  stopped : deferred ⊆ prepared.H
  count : (deferred.card:ℝ) * T n ^ 3 ≤ 558^3 * k
  fail : ∀ j ∈ deferred, |score (a j) (b j) (pinnedPoint prepared.J x)| < prepared.b j
  protect : ∀ j ∈ prepared.H \ deferred,
    prepared.b j ≤ |score (a j) (b j) (pinnedPoint prepared.J x)|

theorem prepare_opening (b : Fin k → ℝ) (ha : ∀ j i, a j i ≠ 0) (h : Large c n k) :
    Nonempty (Opening a b c) := by
  have h₀ : 0 < firstLength n := Nat.ceil_pos.mpr h.tp
  have hW : 0 < c.W₀ n := div_pos (mul_pos c.cw_pos c.ce_pos) (mul_pos h.lp h.tp)
  have hU : 0 < c.Wu n k :=
    mul_pos (mul_pos (div_pos c.cu_pos (Real.sqrt_pos.mpr (zero_lt_one.trans_le c.J_ge)))
      h.price_pos) (Real.sqrt_pos.mpr h.tp)
  obtain ⟨u⟩ := Marks.prepare a ∅ (t := extraLength n) ha h₀ h.price_pos hU hW h.kappa_pos
  obtain ⟨x,E,hd,hq,hf,hp⟩ := u.sign b h.kappa_le
  refine ⟨⟨h,u,x,E,hd,?_,hf,hp⟩⟩
  have ht := pow_pos h.tp 3
  have he := failure_rate h.tp (Nat.le_ceil (T n))
  unfold firstLength at hq
  linarith only [mul_le_mul_of_nonneg_right hq ht.le,
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) k)]

namespace Opening
variable (o : Opening a b c)

def point₀ := pinnedPoint o.prepared.J o.x

def data : Allowance n k where
  test := {
    normal := fun j => onFace (a j) o.prepared.J
    value := fun j => score (a j) (b j) o.point₀ / massFree (a j) o.prepared.J
    slope := 0
    ap := lam n k / 100
    p := lam n k
    eps := 1/(n:ℝ)^10
    eps_pos := one_div_pos.mpr (pow_pos (Nat.cast_pos.mpr o.large.hn) _)
    rad := 1/9
    cap := c.cR
    rad_nn := by norm_num
    cap_nn := c.cR_pos.le }
  exceptional := univ
  baseCap := 0
  basePrice := lam n k
  cap_nn := le_rfl
  cap_le := c.cR_pos.le
  price_ge := le_rfl
  unit := 1
  unit_ge := le_rfl
  extra := 0
  extra_nn := le_rfl

def budget (_o : Opening a b c) := c.C₀ * (k:ℝ)

theorem budget_ge : 1344 * (k:ℝ) ≤ o.budget :=
  mul_le_mul_of_nonneg_right c.C₀_ge (Nat.cast_nonneg _)

theorem budget_pos : 0 < o.budget :=
  (mul_pos (by norm_num) (Nat.cast_pos.mpr o.large.hk)).trans_le o.budget_ge

theorem point_in_box (i) : |o.point₀ i| ≤ 1 := by
  by_cases hi : i ∈ o.prepared.J
  · cases hx : o.x i <;> simp [point₀,pinnedPoint,point,hi,hx]
  · simp [point₀,pinnedPoint,hi]

theorem fixed_sign (i) (hi : i ∈ o.prepared.J) : |o.point₀ i| = 1 := by
  cases hx : o.x i <;> simp [point₀,pinnedPoint,point,hi,hx]

theorem radial_start :
    ∃ w : Optimum o.data (radial o.budget o.data.test.rad 16 2),
    w.delta ≤ o.budget ∧ o.data.test.ap * sqLen w.D ≤ 2*o.budget ∧
    radial o.budget o.data.test.rad 16 2 w.D ≤ o.budget ∧
    ‖w.D‖ ≤ 7*o.data.test.rad/8 ∧
    o.data.test.ap * ((w.large.card:ℝ) * o.data.test.rad^2) ≤ 128*o.budget := by
  have hp := o.large.price_pos
  have hr : o.data.test.cap ≤ o.data.test.rad^2 :=
    c.cR_le.trans (by norm_num [data])
  obtain ⟨w,hw,hh⟩ := initial_move o.data o.budget_pos o.budget_ge rfl
    (show 0 ≤ lam n k / 100 by positivity)
    (show lam n k / 100 ≤ lam n k by linarith) (by norm_num [data]) hr
  exact ⟨w,hw.trans o.budget_ge,hh⟩

/-- The common coordinate set in the first application of (31). -/
theorem levels (w : Optimum o.data (radial o.budget o.data.test.rad 16 2))
    (hδ : w.delta ≤ o.budget) :
    AtLevels o.data.test w.D w.large (dyadicLevels (c.M*T n^4))
      (phaseOneFactor 1 false) o.budget
      (167772160*lam n k*o.budget/(c.cR*lam n k^2) * 17) := by
  have hp := o.large.price_pos
  have hp' : 0 < o.data.test.p := hp
  have hΓ : 0 < c.cR * lam n k^2 := mul_pos c.cR_pos (sq_pos_of_pos hp)
  have hcap : o.data.test.cap = c.cR*lam n k^2/o.data.test.p^2 :=
    (mul_div_cancel_right₀ c.cR (pow_ne_zero 2 hp.ne')).symm
  have hM : 1 ≤ c.M * T n ^ 4 :=
    one_le_mul_of_one_le_of_one_le c.M_ge (one_le_pow₀ o.large.T_ge)
  have hs := radial_levels (d := phaseOneFactor 1 false)
    (H := dyadicLevels (c.M*T n^4)) w o.budget_pos.le (by norm_num) (by norm_num)
    (by norm_num [data]) (show 0 ≤ lam n k / 100 by positivity)
    (show lam n k / 100 ≤ lam n k by linarith) hp' hΓ hcap
    (c.cR_le.trans (by norm_num [data])) hδ
    (fun _ hh => (dyadic_bounds hM hh).1)
    (fun _ hh => phaseOneFactor_ge le_rfl _ (dyadic_bounds hM hh).1)
  apply hs.mono
  apply mul_le_mul_of_nonneg_left _ (by have := o.budget_pos; positivity)
  simpa using phase_one_sum hM (le_refl (1:ℝ)) false

end Opening
end Slicing.Manuscript
end
end

@[expose] public section

/-! # Mark constants in §§7 and 15
The extra blocks reduce the remaining squared length in target units
to at most p / (δ² L^34). The same estimate holds for the smaller
target in a late preparation. -/
noncomputable section
namespace Slicing.Manuscript.Marks
open Finset

def tail (L : ℝ) (A : ℕ) := ⌈(A:ℝ) * Real.logb 2 L⌉₊

variable {n k : ℕ} {a : Fin k → Fin n → ℝ} {P : Finset (Fin n)}
    {l₀ t : ℕ} {L p Wu W₀ κ δ cu c₀ : ℝ}

theorem tail_ge (hl : 0 < L) (A : ℕ) : L^A ≤ (2:ℝ)^tail L A := by
  rw [← Real.rpow_natCast (2:ℝ), ← Real.logb_le_iff_le_rpow
      (by norm_num : (1:ℝ)<2) (pow_pos hl A),Real.logb_pow]
  exact Nat.le_ceil _

theorem tail_le (ht : 1 ≤ Real.log L) (A : ℕ) :
    (tail L A : ℝ) ≤ (2*A+1) * Real.log L := by
  have h2 : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at h
    linarith only [h]
  have hT := zero_lt_one.trans_le ht
  have h2' : 0 < Real.log 2 := by linarith only [h2]
  have hh : Real.logb 2 L ≤ 2*Real.log L := by
    rw [Real.logb,div_le_iff₀ h2']
    linarith only [mul_le_mul_of_nonneg_right h2 hT.le]
  have hh' : 0 ≤ Real.logb 2 L := div_nonneg hT.le h2'.le
  have hc := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg (α:=ℝ) A) hh')
  unfold tail
  linarith only [hc,ht,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) A)]

theorem early_ratio (hl : 0 < L) (hp : 0 < p) (hd : 0 < δ) :
    δ*L^17 / Real.sqrt p ≤ δ/(L^3 * Real.sqrt p) * 2^tail L 20 := by
  calc
    _ = δ/(L^3 * Real.sqrt p)*L^20 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (tail_ge hl _) (by positivity)

theorem late_ratio (hl : 1 ≤ L) (hp : 0 < p) (hd : 0 < δ) :
    δ*L^17 / Real.sqrt p ≤ δ/(L^3 * Real.sqrt p)/L^40 * 2^tail L 80 := by
  have hl' := zero_lt_one.trans_le hl
  calc
    _ = δ/(L^3 * Real.sqrt p)/L^40 * L^60 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hl (by decide : (60:ℕ)≤80)).trans (tail_ge hl' 80)) (by positivity)

theorem reserve_le (hl : 0 < L) (hp : 0 < p) (hd : 0 < δ) (hw : 0 < W₀)
    (h : δ*L^17 / Real.sqrt p ≤ κ * 2^t) :
    1 / (W₀ * (κ * 2^t))^2 ≤ p / (W₀^2 * δ^2 * L^34) := by
  have h' : 0 < W₀*(δ*L^17 / Real.sqrt p) := by positivity
  have hx := pow_le_pow_left₀ h'.le (mul_le_mul_of_nonneg_left h hw.le) 2
  apply (one_div_le_one_div_of_le (sq_pos_of_pos h') hx).trans_eq
  rw [mul_pow,div_pow,Real.sq_sqrt hp.le]
  field_simp

theorem Prepared.stop_norm (u : Prepared a P l₀ t p Wu W₀ κ) (hl : 0 < L)
    {q : ℝ} (hq : 0 < q) (hd : 0 < δ) (h : δ*L^17 / Real.sqrt q ≤ κ * 2^t)
    (j : Fin k) (hj : j ∈ u.H) :
    (∑ i ∈ univ \ u.J, (a j i / u.b j)^2) ≤ q / (δ^2*L^34) := by
  simp_rw [div_pow]
  rw [← sum_div]
  have hb := u.positive j hj
  refine (div_le_div_of_nonneg_right (u.small j hj) (sq_nonneg _)).trans ?_
  rw [div_pow,div_right_comm,div_self (sq_pos_of_pos hb).ne']
  simpa only [one_mul, one_pow] using reserve_le hl hq hd (by norm_num : (0:ℝ)<1) h

theorem Prepared.protected_target (u : Prepared a P l₀ t p Wu W₀ κ) (hp : 0 < p)
    (h : 1 / Real.sqrt p ≤ κ * 2^t) (j : Fin k) (hj : j ∈ u.H) :
    Real.sqrt (∑ i ∈ univ \ u.J, (a j i)^2) / Real.sqrt p ≤ u.b j := by
  have hb := u.positive j hj
  have he : 0 < κ * 2^t := lt_of_lt_of_le (by positivity) h
  have hn := Real.sqrt_le_sqrt (u.small j hj)
  rw [Real.sqrt_sq (div_nonneg hb.le he.le)] at hn
  rw [div_eq_mul_one_div]
  exact (mul_le_mul hn h (by positivity) (by positivity)).trans_eq
    (div_mul_cancel₀ _ he.ne')

theorem protected_ratio (hl : 1 ≤ L) (hp : 0 < p) (hd : 0 < δ) (hδ : 1 ≤ δ * L) :
    1 / Real.sqrt p ≤ δ/(L^3 * Real.sqrt p) * 2^tail L 20 := by
  have hl' := zero_lt_one.trans_le hl
  have hh : 1 ≤ δ * L^17 := hδ.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ hl (by decide : (17:ℕ) ≠ 0)) hd.le)
  exact (div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _)).trans (early_ratio hl' hp hd)

theorem initial_moving_bound (ht : 1 ≤ Real.log L) (hp : 0 < p) (hu : 0 < cu) :
    4 * (p/(cu * p * Real.sqrt (Real.log L))^2) *
      ((⌈Real.log L⌉₊:ℝ) + tail L 20) ≤ (172 / cu^2) / p := by
  have ht' := zero_lt_one.trans_le ht
  have hs : (⌈Real.log L⌉₊:ℝ) + tail L 20 ≤ 43*Real.log L := by
    have h := tail_le ht 20
    norm_num at h
    linarith only [Nat.ceil_lt_add_one ht'.le,h,ht]
  apply (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ 4 * (p/(cu * p * Real.sqrt (Real.log L))^2))).trans_eq
  rw [mul_pow, Real.sq_sqrt ht'.le]
  field_simp
  ring

theorem initial_stopped_bound (hl : 1 ≤ L) (ht : 1 ≤ Real.log L)
    (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < δ) (hc : 0 < c₀) :
    1 / (c₀/(L*Real.log L) * (δ/(L^3*Real.sqrt p)*2^tail L 20))^2 ≤
      (1/(δ*c₀)^2) / p := by
  have ht' := zero_lt_one.trans_le ht
  have hl' := zero_lt_one.trans_le hl
  apply (reserve_le hl' hp hd (show 0 < c₀/(L*Real.log L) by positivity)
    (early_ratio hl' hp hd)).trans
  have h1 : (Real.log L)^2 ≤ L^2 := pow_le_pow_left₀ ht'.le
    ((Real.log_le_sub_one_of_pos hl').trans (by linarith only)) 2
  have h2 : p^2*(Real.log L)^2 ≤ L^32 := by
    have h3 : p^2 ≤ 1 := by simpa using pow_le_pow_left₀ hp.le hp' 2
    exact (mul_le_of_le_one_left (sq_nonneg _) h3).trans
      (h1.trans (pow_le_pow_right₀ hl (by decide)))
  field_simp
  linarith only [h2]

theorem Prepared.initial_count
    (u : Prepared a ∅ ⌈Real.log L⌉₊ (tail L 20) p
      (cu*p*Real.sqrt (Real.log L)) (c₀/(L*Real.log L)) (δ/(L^3 * Real.sqrt p)))
    (hl : 1 ≤ L) (ht : 1 ≤ Real.log L) (hp : 0 < p) (hp' : p ≤ 1)
    (hd : 0 < δ) (hu : 0 < cu) (hc : 0 < c₀) :
    (u.J.card:ℝ) ≤ k * (172 / cu^2 + 1 / (δ*c₀)^2) / p := by
  have h := u.count
  rw [card_empty,Nat.cast_zero,zero_add] at h
  rw [mul_div_assoc,add_div]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (initial_moving_bound ht hp hu)
    (initial_stopped_bound hl ht hp hp' hd hc)) (Nat.cast_nonneg _))

end Slicing.Manuscript.Marks
end
end

@[expose] public section

/-! # From the original family to the first proposed row lists -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove
variable {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

namespace Opening
variable (o : Opening a b c)

theorem pin_count : (o.prepared.J.card:ℝ) ≤ k * c.initialFactor / lam n k := by
  have hu := div_pos c.cu_pos (Real.sqrt_pos.mpr (zero_lt_one.trans_le c.J_ge))
  have hh := Marks.Prepared.initial_count (a := a) (L := L n) (p := lam n k)
    (cu := c.cu / Real.sqrt c.J) (c₀ := c.cw*c.ce) (δ := c.δ)
    o.prepared
    o.large.hl o.large.T_ge o.large.price_pos o.large.price_le c.δ_pos hu
    (mul_pos c.cw_pos c.ce_pos)
  exact hh

theorem protected_scale (j) (hj : j ∈ o.prepared.H) :
    massFree (a j) o.prepared.J / Real.sqrt (lam n k) ≤ o.prepared.b j := by
  apply o.prepared.protected_target o.large.price_pos _ _ hj
  simpa only [Constants.κ, extraLength,Marks.tail,Nat.cast_ofNat] using
    Marks.protected_ratio o.large.hl o.large.price_pos c.δ_pos o.large.hδ

theorem free (hc : c.initialFactor < slack n k) : o.prepared.J ≠ univ := by
  have hC : 0 < c.initialFactor := by
    have hJ := zero_lt_one.trans_le c.J_ge
    have hu := c.cu_pos
    have hw := c.cw_pos
    have he := c.ce_pos
    have hd := c.δ_pos
    unfold Constants.initialFactor
    positivity
  have h := budget_lt_dimension o.large.hn o.large.hk (H_pos o.large.lp o.large.tp) hC hc
  rw [mul_comm c.initialFactor] at h
  intro e
  have h' := o.pin_count.trans_lt h
  simp [e] at h'

theorem fixed_zero (w : Optimum o.data (radial o.budget o.data.test.rad 16 2))
    (i : Fin n) (hi : i ∈ o.prepared.J) : w.D i = 0 := by
  let y : Fin n → ℝ := Function.update w.D i 0
  have hle (j) : |y j| ≤ |w.D j| := by
    by_cases hj : j = i <;> simp [y,hj]
  have hnorm : ‖y‖ ≤ ‖w.D‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
      rw [Real.norm_eq_abs]
      exact (hle j).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w.D j)
  have hr : 0 < o.data.test.rad := by norm_num [data]
  have hP : radial o.budget o.data.test.rad 16 2 y ≤
      radial o.budget o.data.test.rad 16 2 w.D := by
    unfold radial
    apply mul_le_mul_of_nonneg_left _ o.budget_pos.le
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    gcongr
  have hlog : logs o.data.test y = logs o.data.test w.D := by
    have hterm j l : o.data.test.normal j l * y l = o.data.test.normal j l * w.D l := by
      by_cases hl : l = i
      · simp [hl,data,onFace,hi]
      · simp [y,hl]
    simp only [logs,hterm]
  have h := w.maximal y fun j => (hle j).trans (w.feasible j)
  rw [objective_eq,objective_eq,hlog,show o.data.test.slope = 0 by rfl] at h
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,sub_zero] at h
  have hsq : sqLen w.D - sqLen y = (w.D i)^2 := by
    rw [sqLen,sqLen,← sum_sub_distrib,sum_eq_single i]
    · simp [y]
    · intro j _ hj
      simp [y,hj]
    · simp
  have hp : 0 < o.data.test.ap := div_pos o.large.price_pos (by norm_num)
  by_contra hn
  have hu : 0 < o.data.test.ap * (sqLen w.D - sqLen y) := by
    rw [hsq]
    exact mul_pos hp (sq_pos_of_ne_zero hn)
  linarith only [h,hP,hu]

end Opening

/-- The common maximizer, its prescribed deletions and the simultaneous
lists for all heights. All rows remain exceptional at this input. -/
structure FirstInput (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (c : Constants) where
  o : Opening a b c
  free : o.prepared.J ≠ univ
  unit : ∀ j, ∑ i, (o.data.test.normal j i)^2 = 1
  target : ∀ j ∈ o.prepared.H, massFree (a j) o.prepared.J / Real.sqrt (lam n k) ≤ o.prepared.b j
  w : Optimum o.data (radial o.budget o.data.test.rad 16 2)
  zero : ∀ i ∈ o.prepared.J, w.D i = 0
  delta : w.delta ≤ o.budget
  energy : o.data.test.ap * sqLen w.D ≤ 2*o.budget
  penalty : radial o.budget o.data.test.rad 16 2 w.D ≤ o.budget
  norm : ‖w.D‖ ≤ 7*o.data.test.rad/8
  count : o.data.test.ap * ((w.large.card:ℝ) * o.data.test.rad^2) ≤ 128*o.budget
  J₁ : Finset (Fin n)
  disjoint : Disjoint w.large J₁
  count₁ : (J₁.card:ℝ) ≤ 167772160*lam n k*o.budget/(c.cR*lam n k^2)*17
  levels : ∀ h ∈ dyadicLevels (c.M*T n^4), ∃ I : Finset (Fin k),
    (I.card:ℝ) ≤ 671088640*o.budget/h ∧
    ∀ z : Fin n → ℝ, (∀ i ∈ w.large ∪ J₁, z i = 0) →
      (∑ j ∈ univ \ I, (response o.data.test z j)^2 / regular o.data.test w.D j) ≤
        36*phaseOneFactor 1 false h*h*o.data.test.p*sqLen z

theorem first_input (b : Fin k → ℝ) (ha : ∀ j i, a j i ≠ 0)
    (h : Large c n k) (hs : c.initialFactor < slack n k) :
    Nonempty (FirstInput a b c) := by
  obtain ⟨o⟩ := prepare_opening b ha h
  obtain ⟨w,hδ,hE,hP,hD,hJ⟩ := o.radial_start
  obtain ⟨J₁,hd,hJ₁,hl⟩ := o.levels w hδ
  exact ⟨⟨o,o.free hs,fun j => onFace_unit (free_pos (ha j) (o.free hs)),
    o.protected_scale,w,o.fixed_zero w,hδ,hE,hP,hD,hJ,J₁,hd,hJ₁,hl⟩⟩

end Slicing.Manuscript
end
end

@[expose] public section

/-! # Assigning the first unmarked rows
Each unmarked row is assigned to the smallest level whose exceptional
list omits it. No nesting of the lists is assumed. -/
noncomputable section
namespace Slicing.Manuscript
open Finset RealMove
variable {n k : ℕ} {a : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {c : Constants}

structure FirstLevels (f : FirstInput a b c) where
  I : ℝ → Finset (Fin k)
  count : ∀ h ∈ dyadicLevels (c.M*T n^4), ((I h).card:ℝ) ≤ 671088640*f.o.budget/h
  bound : ∀ h ∈ dyadicLevels (c.M*T n^4), ∀ z : Fin n → ℝ,
    (∀ i ∈ f.w.large ∪ f.J₁, z i = 0) →
      (∑ j ∈ univ \ I h, (response f.o.data.test z j)^2 / regular f.o.data.test f.w.D j) ≤
        36*phaseOneFactor 1 false h*h*f.o.data.test.p*sqLen z

theorem first_levels (f : FirstInput a b c) : Nonempty (FirstLevels f) := by
  classical
  let I (h : ℝ) := if hh : h ∈ dyadicLevels (c.M*T n^4) then (f.levels h hh).choose else ∅
  refine ⟨⟨I,fun h hh => ?_,fun h hh => ?_⟩⟩
  · simpa only [I,dite_eq_left hh] using (f.levels h hh).choose_spec.1
  · simpa only [I,dite_eq_left hh] using (f.levels h hh).choose_spec.2

namespace FirstLevels
variable {f : FirstInput a b c} (g : FirstLevels f) {X : Finset (Fin k)} {h t : ℝ} {j : Fin k}

def group (X : Finset (Fin k)) (h : ℝ) : Finset (Fin k) :=
  ((univ \ X) ∩ (univ \ g.I h)).filter fun j =>
    h ∈ dyadicLevels (c.M*T n^4) ∧ ∀ t ∈ dyadicLevels (c.M*T n^4), t < h → j ∈ g.I t

theorem sub : g.group X h ⊆ (univ \ X) ∩ (univ \ g.I h) := filter_subset _ _

theorem mem_group : j ∈ g.group X h ↔ j ∉ X ∧ j ∉ g.I h ∧ h ∈ dyadicLevels (c.M*T n^4) ∧
    ∀ t ∈ dyadicLevels (c.M*T n^4), t < h → j ∈ g.I t := by
  simp [group,and_assoc]

theorem assigned (hX : g.I (c.M*T n^4) ⊆ X) (hj : j ∉ X) :
    ∃ h ∈ dyadicLevels (c.M*T n^4), j ∈ g.group X h := by
  let S := (dyadicLevels (c.M*T n^4)).filter (fun h => j ∉ g.I h)
  have hs : S.Nonempty :=
    ⟨_,mem_filter.mpr ⟨endpoint_mem _,fun h => hj (hX h)⟩⟩
  obtain ⟨h,hh,hmin⟩ := exists_min_image S id hs
  obtain ⟨hl,hi⟩ := mem_filter.mp hh
  refine ⟨h,hl,(g.mem_group).mpr ⟨hj,hi,hl,?_⟩⟩
  intro t ht hlt
  by_contra hno
  exact hlt.not_ge (hmin t (mem_filter.mpr ⟨ht,hno⟩))

theorem cover (hX : g.I (c.M*T n^4) ⊆ X) :
    (dyadicLevels (c.M*T n^4)).biUnion (g.group X) = univ \ X := by
  ext j
  rw [mem_biUnion,mem_sdiff]
  constructor
  · rintro ⟨h,_,hj⟩
    exact ⟨mem_univ _,(g.mem_group.mp hj).1⟩
  · exact fun h => g.assigned hX h.2

theorem disjoint (hne : h ≠ t) : Disjoint (g.group X h) (g.group X t) := by
  rw [disjoint_left]
  intro j hj hj'
  obtain ⟨_,hn,hm,hb⟩ := g.mem_group.mp hj
  obtain ⟨_,tn,tm,tb⟩ := g.mem_group.mp hj'
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact hn (tb _ hm hlt)
  · exact tn (hb _ tm hlt)

theorem sum_card (hX : g.I (c.M*T n^4) ⊆ X) :
    ∑ h ∈ dyadicLevels (c.M*T n^4), (g.group X h).card = (univ \ X).card := by
  rw [← g.cover hX,card_biUnion (fun _ _ _ _ hne => g.disjoint hne)]

/-- The largest strictly smaller level is always at least h/2, including
when h is the extra endpoint and not a power of two. -/
theorem predecessor {m : ℝ} (hm : 1 ≤ m) (hh : h ∈ dyadicLevels m) (hne : h ≠ 1) :
    ∃ t ∈ dyadicLevels m, t < h ∧ h ≤ 2*t := by
  obtain ⟨h₁,h₂⟩ := dyadic_bounds hm hh
  let S := (dyadicLevels m).filter (· < h)
  have hs : S.Nonempty := ⟨1,mem_filter.mpr ⟨unit_mem _,lt_of_le_of_ne h₁ hne.symm⟩⟩
  obtain ⟨t,ht,hmax⟩ := exists_max_image S id hs
  obtain ⟨hl,ht'⟩ := mem_filter.mp ht
  refine ⟨t,hl,ht',?_⟩
  by_contra! hlt
  obtain ⟨i,hi,_⟩ := ((dyadic_mem hm).mp hl).resolve_left (ht'.trans_le h₂).ne
  have hd : 2*t ∈ dyadicLevels m := by
    apply (dyadic_mem hm).mpr
    exact Or.inr ⟨i+1,by rw [pow_succ',hi],hlt.le.trans h₂⟩
  have hm' : 2*t ≤ t := hmax _ (mem_filter.mpr ⟨hd,hlt⟩)
  linarith only [hm',(dyadic_bounds hm hl).1]

theorem previous (ht : t ∈ dyadicLevels (c.M*T n^4)) (ht' : t < h) :
    g.group X h ⊆ g.I t :=
  fun _ hj => (g.mem_group.mp hj).2.2.2 t ht ht'

theorem higher (hh : h ∈ dyadicLevels (c.M*T n^4)) (hne : h ≠ 1) :
    ((g.group X h).card:ℝ) ≤ 2*671088640*f.o.budget/h := by
  have hm := one_le_mul_of_one_le_of_one_le c.M_ge (one_le_pow₀ f.o.large.T_ge (n:=4))
  obtain ⟨t,ht,hlt,hle⟩ := predecessor hm hh hne
  apply (Nat.cast_le.mpr (card_le_card (g.previous ht hlt))).trans ((g.count t ht).trans _)
  have ht' := zero_lt_one.trans_le (dyadic_bounds hm ht).1
  rw [div_le_div_iff₀ ht' (ht'.trans hlt)]
  linarith only [mul_le_mul_of_nonneg_left hle f.o.budget_pos.le]

end FirstLevels
end Slicing.Manuscript
end
end

@[expose] public section

/-! # Section 1, page 4. Targets before signing
All groups here consist of proposals. Signing does not enter their
definitions, their charged weight or their frame bounds on F₁. -/
noncomputable section
namespace Slicing.Paper
open Finset RealMove
open scoped Classical
variable {n m k : ℕ} {ι : Type*}

def RowData.frameOn (x : RowData m k) (F : Finset (Fin m)) (S : Finset (Fin k))
    (t : Fin k → ℝ) (A : ℝ) : Prop :=
  ∀ z : Fin m → ℝ, (∀ i ∉ F, z i = 0) →
    (∑ j ∈ S, (∑ i, x.v j i / t j * z i)^2) ≤ A * ∑ i, (z i)^2

def levelFactor (n : ℕ) (dRad : ℝ) (one lastStep : Bool) (h : ℝ) :=
  if one then phaseOneFactor (min dRad ((T n)^(1/4:ℝ))) lastStep h else 1

/-- Data available before proposing any target. The last field is (31)
on the coordinates remaining after the two prescribed deletions. -/
structure Proposal (q : Groups n k ι) (x : RowData m k) where
  Dstar : Fin m → ℝ
  phaseOne : Bool
  dRad : ℝ
  lastStep : Bool
  F₁ : Finset (Fin m)
  X : Finset (Fin k)
  I : ℝ → Finset (Fin k)
  C : ℝ
  c₁ : ℝ
  multiplier : ℝ
  rows : q.Rows x c₁ C multiplier
  count : ∀ h ∈ dyadicLevels q.mStar, ((I h).card:ℝ) ≤ C*q.B/h
  endpoint : I q.mStar ⊆ X
  floor : ∀ j ∉ X, 1/(n:ℝ)^3 ≤ |x.g Dstar j|
  eq31 : ∀ h ∈ dyadicLevels q.mStar, ∀ z : Fin m → ℝ, (∀ i ∉ F₁, z i = 0) →
    (∑ j ∈ univ \ I h, (∑ i, x.v j i*z i)^2 / ((x.g Dstar j)^2+(1/(n:ℝ)^10)^2)) ≤
      C*q.p*h*levelFactor n dRad phaseOne lastStep h * ∑ i, (z i)^2

namespace Proposal
variable {q : Groups n k ι} {x : RowData m k} (r : Proposal q x)
  {i : ι} {j : Fin k} {h t : ℝ}

def g := x.g r.Dstar
def E := q.p * ∑ i, r.Dstar i^2
def f (_r : Proposal q x) (i : ι) := q.w i / q.p
def b (_r : Proposal q x) (i : ι) := if q.phaseOne i then T n^(1/4:ℝ) else 1
def gamma (i : ι) := Manuscript.Assign.gamma (r.f i) (r.b i)
def drop (i : ι) (j : Fin k) := |r.g j| < (1-r.gamma i)*|x.ell j|
def forced (i : ι) := r.phaseOne = false ∧ q.phaseOne i = false ∧ 1 < q.h i

def reassign := (univ \ r.X).filter fun j => j ∈ q.exceptional ∨
  ∃ i ∈ q.I, j ∈ (q.G i).rows ∧ (r.drop i j ∨ r.forced i)

def newRows (h : ℝ) := r.reassign.filter fun j =>
  j ∉ r.I h ∧ h ∈ dyadicLevels q.mStar ∧
    ∀ t ∈ dyadicLevels q.mStar, t < h → j ∈ r.I t

def birth (h : ℝ) : Birth := ⟨q.now,h,q.p,q.B,r.phaseOne⟩
def newGroup (h : ℝ) := Group.assign (r.birth h) (r.newRows h)
def keep := (univ \ r.X) \ r.reassign
def retained (i : ι) := (q.G i).retain r.keep

def keptOld (_r : Proposal q x) (j : Fin k) :=
  q.lateStart ≤ q.now ∧ ∃ i ∈ q.I, j ∈ (q.G i).rows ∧ (q.G i).old n

def target (j : Fin k) :=
  if j ∈ r.reassign then |r.g j|
  else if r.keptOld j then x.target j else max (x.target j) |r.g j|

def charged := ∑ h ∈ dyadicLevels q.mStar,
  (r.birth h).weight n * ((r.newRows h).card:ℝ)

theorem mem_reassign : j ∈ r.reassign ↔ j ∉ r.X ∧ (j ∈ q.exceptional ∨
    ∃ i ∈ q.I, j ∈ (q.G i).rows ∧ (r.drop i j ∨ r.forced i)) := by
  simp [reassign]

theorem reassign_ordinary (hi : i ∈ q.I) (hj : j ∈ (q.G i).rows) :
    j ∈ r.reassign ↔ j ∉ r.X ∧ (r.drop i j ∨ r.forced i) := by
  rw [r.mem_reassign]
  refine and_congr_right fun _ => ⟨?_,fun h => Or.inr ⟨i,hi,hj,h⟩⟩
  rintro (he|⟨t,ht,htj,h⟩)
  · exact ((mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨i,hi,hj⟩)).elim
  · have he : i = t := by
      by_contra hn
      exact disjoint_left.mp (r.rows.disjoint i hi t ht hn) hj htj
    exact he.symm ▸ h

theorem mem_retained : j ∈ (r.retained i).rows ↔
    j ∈ (q.G i).rows ∧ j ∉ r.X ∧ j ∉ r.reassign := by
  simp [retained,Group.retain,keep]

theorem retained_iff (hi : i ∈ q.I) : j ∈ (r.retained i).rows ↔
    j ∈ (q.G i).rows ∧ j ∉ r.X ∧ ¬r.drop i j ∧ ¬r.forced i := by
  rw [r.mem_retained]
  refine and_congr_right fun hj => ?_
  rw [r.reassign_ordinary hi hj]
  tauto

theorem old_iff (hi : i ∈ q.I) (hj : j ∈ (q.G i).rows) :
    r.keptOld j ↔ q.lateStart ≤ q.now ∧ (q.G i).old n := by
  refine and_congr_right fun _ => ⟨?_,fun ho => ⟨i,hi,hj,ho⟩⟩
  rintro ⟨t,ht,htj,ho⟩
  have he : i = t := by
    by_contra hn
    exact disjoint_left.mp (r.rows.disjoint i hi t ht hn) hj htj
  exact he.symm ▸ ho

theorem retain_target (hi : i ∈ q.I) (hj : j ∈ (r.retained i).rows) :
    r.target j = if q.lateStart ≤ q.now ∧ (q.G i).old n
      then x.target j else max (x.target j) |r.g j| := by
  obtain ⟨hs,_,hn⟩ := r.mem_retained.mp hj
  rw [target,ite_eq_right hn,if_congr (r.old_iff hi hs) rfl rfl]

theorem mem_new : j ∈ r.newRows h ↔ j ∈ r.reassign ∧ j ∉ r.I h ∧ h ∈ dyadicLevels q.mStar ∧
    ∀ t ∈ dyadicLevels q.mStar, t < h → j ∈ r.I t := mem_filter

theorem new_target (hj : j ∈ r.newRows h) : r.target j = |r.g j| :=
  ite_eq_left (r.mem_new.mp hj).1

theorem first_level (hj : j ∈ r.reassign) : ∃! h, j ∈ r.newRows h := by
  let S := (dyadicLevels q.mStar).filter (fun h => j ∉ r.I h)
  have hs : S.Nonempty := ⟨_,mem_filter.mpr ⟨endpoint_mem _,
    fun h => (r.mem_reassign.mp hj).1 (r.endpoint h)⟩⟩
  obtain ⟨h,hh,hmin⟩ := exists_min_image S id hs
  obtain ⟨hl,hi⟩ := mem_filter.mp hh
  refine ⟨h,r.mem_new.mpr ⟨hj,hi,hl,?_⟩,?_⟩
  · intro t ht hlt
    by_contra hn
    exact hlt.not_ge (hmin t (mem_filter.mpr ⟨ht,hn⟩))
  · intro t ht
    obtain ⟨_,hn,ht,hp⟩ := r.mem_new.mp ht
    exact le_antisymm (le_of_not_gt fun e => hi (hp h hl e)) (hmin t (mem_filter.mpr ⟨ht,hn⟩))

theorem new_cover :
    (dyadicLevels q.mStar).biUnion r.newRows = r.reassign := by
  ext j
  rw [mem_biUnion]
  constructor
  · rintro ⟨h,_,hj⟩
    exact (r.mem_new.mp hj).1
  · intro hj
    obtain ⟨h,hh,_⟩ := r.first_level hj
    exact ⟨h,(r.mem_new.mp hh).2.2.1,hh⟩

theorem new_disjoint (hne : h ≠ t) : Disjoint (r.newRows h) (r.newRows t) := by
  exact disjoint_left.mpr fun _ hj hj' =>
    hne ((r.first_level (r.mem_new.mp hj).1).unique hj hj')

theorem higher (hh : h ∈ dyadicLevels q.mStar) (hne : h ≠ 1) :
    ((r.newRows h).card:ℝ) ≤ 2*r.C*q.B/h := by
  obtain ⟨t,ht,hlt,hle⟩ := Manuscript.FirstLevels.predecessor q.star_ge hh hne
  have hp := zero_lt_one.trans_le (dyadic_bounds q.star_ge ht).1
  exact Manuscript.Assign.previous_list (hp.trans hlt) hp hle q.bn r.rows.constants.2.le
    (fun _ hj => (r.mem_new.mp hj).2.2.2 t ht hlt) (r.count t ht)

private theorem row_eq (v z : Fin m → ℝ) (t : ℝ) :
    (∑ i, v i/t*z i)^2 = (∑ i, v i*z i)^2/t^2 := by
  simp_rw [div_mul_eq_mul_div,← sum_div,div_pow]

theorem retain_matrix (hi : i ∈ q.I) :
    x.frameOn r.F₁ (r.retained i).rows r.target (r.C*q.w i) := by
  intro z _
  have hs : (r.retained i).rows ⊆ (q.G i).rows := fun _ hj => (r.mem_retained.mp hj).1
  refine le_trans (sum_le_sum ?_) ((sum_le_sum_of_subset_of_nonneg hs
    (fun j _ _ => sq_nonneg _)).trans ((r.rows.eq1 i hi).matrix z))
  intro j hj
  have ht : x.target j ≤ r.target j := by
    rw [r.retain_target hi hj]
    split
    · exact le_rfl
    · exact le_max_left _ _
  have hp := (r.rows.eq1 i hi).positive j (hs hj)
  rw [row_eq,row_eq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le ht 2)

theorem retain_preserves (hi : i ∈ q.I) (hj : j ∈ (r.retained i).rows) :
    0 < r.target j ∧ 1/Real.sqrt (q.w i) ≤ r.C*r.target j := by
  have ht : x.target j ≤ r.target j := by
    rw [r.retain_target hi hj]
    split
    · exact le_rfl
    · exact le_max_left _ _
  have hs := (r.mem_retained.mp hj).1
  exact ⟨((r.rows.eq1 i hi).positive _ hs).trans_le ht,
    ((r.rows.eq1 i hi).target _ hs).trans
      (mul_le_mul_of_nonneg_left ht r.rows.constants.2.le)⟩

theorem factor_bound (hh : h ∈ dyadicLevels q.mStar) :
    h * levelFactor n r.dRad r.phaseOne r.lastStep h ≤ (r.birth h).factor n := by
  have h₁ := (dyadic_bounds q.star_ge hh).1
  have hp := zero_lt_one.trans_le h₁
  unfold levelFactor Birth.factor birth
  dsimp only
  split
  · rw [show (9/8:ℝ) = 1+1/8 by norm_num,Real.rpow_add hp,Real.rpow_one,
      mul_left_comm ((T n)^(1/4:ℝ))]
    apply mul_le_mul_of_nonneg_left _ hp.le
    unfold phaseOneFactor
    split
    · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow q.tg (by norm_num))
        (Real.one_le_rpow h₁ (by norm_num))
    · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hp.le _)
  · exact (mul_one _).le

private theorem eps_le (hj : j ∈ r.newRows h) : 1/(n:ℝ)^10 ≤ |r.g j| := by
  have hn : 1 ≤ (n:ℝ) := by
    have h₀ : n ≠ 0 := by
      intro h
      have hx := q.hl
      norm_num [L,h] at hx
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₀
  have ht := zero_lt_one.trans_le hn
  exact (one_div_le_one_div_of_le (pow_pos ht _) (pow_le_pow_right₀ hn (by decide))).trans
    (r.floor j (r.mem_reassign.mp (r.mem_new.mp hj).1).1)

theorem new_matrix (hh : h ∈ dyadicLevels q.mStar) :
    x.frameOn r.F₁ (r.newRows h) r.target (r.C*(r.birth h).weight n) := by
  intro z hz
  have hs : r.newRows h ⊆ univ \ r.I h :=
    fun j hj => mem_sdiff.mpr ⟨mem_univ _,(r.mem_new.mp hj).2.1⟩
  let f (j) := (∑ i, x.v j i*z i)^2 / ((r.g j)^2+(1/(n:ℝ)^10)^2)
  have hrow (j) (hj : j ∈ r.newRows h) :
      (∑ i, x.v j i/r.target j*z i)^2 ≤ 2*f j := by
    have hg : (1/(n:ℝ)^10)^2 ≤ (r.g j)^2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)^10)]
      exact r.eps_le hj)
    rw [row_eq,r.new_target hj,sq_abs]
    unfold f
    rcases eq_or_ne (r.g j) 0 with he|he
    · rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),div_zero]; positivity
    · have hp := sq_pos_of_ne_zero he
      rw [← mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg (∑ i, x.v j i*z i))]
  have hsum := sum_le_sum hrow
  rw [← mul_sum] at hsum
  have hu := (sum_le_sum_of_subset_of_nonneg (f:=f) hs (fun _ _ _ => by
    unfold f; positivity)).trans (r.eq31 h hh z hz)
  refine hsum.trans ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  have h₀ := mul_le_mul_of_nonneg_left (r.factor_bound hh)
    (mul_nonneg r.rows.constants.2.le q.pp.le)
  change _ ≤ r.C*(2*q.p*(r.birth h).factor n) * ∑ i, (z i)^2
  linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ ∑ i, (z i)^2 from
    sum_nonneg fun _ _ => sq_nonneg _)]

theorem phase_two_high (hi : i ∈ q.I) (hph : r.phaseOne = false)
    (hb : q.phaseOne i = false) (hh : 1 < q.h i) : (r.retained i).rows = ∅ := by
  apply eq_empty_of_forall_notMem
  intro j hj
  exact (r.retained_iff hi |>.mp hj).2.2.2 ⟨hph,hb,hh⟩

def drops (i : ι) := (q.G i).rows.filter (r.drop i)

theorem trigger_eq (hi : i ∈ q.I) :
    r.drops i = Manuscript.Assign.Trigger (q.G i).rows
      (fun j => x.ell j / x.target j) (fun j => ∑ l, x.c j l*r.Dstar l)
      (r.f i) (r.b i) := by
  ext j
  rw [drops,Manuscript.Assign.Trigger,mem_filter,mem_filter]
  refine and_congr_right fun hj => ?_
  have ht := (r.rows.eq1 i hi).positive j hj
  change _ ↔ |x.ell j/x.target j + ∑ l, x.c j l*r.Dstar l| <
    (1-r.gamma i)*|x.ell j/x.target j|
  simp_rw [RowData.c,div_mul_eq_mul_div,← sum_div]
  rw [← add_div,abs_div,abs_div,abs_of_pos ht,← mul_div_assoc,div_lt_div_iff_of_pos_right ht]
  exact Iff.rfl

theorem trigger_count (hi : i ∈ q.I) (hf : r.f i ≤ r.b i) :
    ((r.drops i).card:ℝ) ≤ 256*r.C/r.c₁^2 * Real.sqrt (r.b i*r.f i)*r.E := by
  rw [r.trigger_eq hi]
  refine Manuscript.Assign.trigger_bound (div_pos (q.weight_pos i hi) q.pp)
    hf r.rows.constants.1 ?_ ?_
  · intro j hj
    have ht := (r.rows.eq1 i hi).positive j hj
    rw [abs_div,abs_of_pos ht,le_div_iff₀ ht]
    exact (r.rows.eq1 i hi).gap j hj
  · refine ((r.rows.eq1 i hi).matrix r.Dstar).trans_eq ?_
    change r.C*q.w i*(∑ l, r.Dstar l^2) = _
    have hp := q.pp
    unfold f E
    field_simp

theorem keep_cover : q.I.biUnion (fun i => (r.retained i).rows) = r.keep := by
  ext j
  rw [mem_biUnion]
  constructor
  · rintro ⟨i,_,hj⟩
    exact (mem_inter.mp hj).2
  · intro hj
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hj
    have ho : j ∈ q.ordinary := by
      by_contra he
      exact hn (r.mem_reassign.mpr ⟨(mem_sdiff.mp hu).2,
        Or.inl (mem_sdiff.mpr ⟨mem_univ _,he⟩)⟩)
    obtain ⟨i,hi,hj'⟩ := mem_biUnion.mp ho
    exact ⟨i,hi,mem_inter.mpr ⟨hj',hj⟩⟩

theorem proposals_cover :
    (dyadicLevels q.mStar).biUnion r.newRows ∪ q.I.biUnion (fun i => (r.retained i).rows)
      = univ \ r.X := by
  rw [r.new_cover,r.keep_cover,union_comm]
  exact sdiff_union_of_subset (filter_subset _ _)

theorem charged_one (ho : r.phaseOne = true) :
    r.charged = 2*q.p*T n^(1/4:ℝ)*((r.newRows 1).card:ℝ) +
      ∑ h ∈ (dyadicLevels q.mStar).erase 1,
        2*q.p*T n^(1/4:ℝ)*h*Manuscript.Assign.eighth h*((r.newRows h).card:ℝ) := by
  rw [charged,← add_sum_erase _ _ (unit_mem _)]
  simp only [birth,Birth.weight,Birth.factor,ho,ite_true,Real.one_rpow,mul_one]
  rw [add_right_inj]
  apply sum_congr rfl
  intro h hh
  have hp := zero_lt_one.trans_le (dyadic_bounds q.star_ge (mem_erase.mp hh).2).1
  rw [show (9/8:ℝ) = 1+1/8 by norm_num,Real.rpow_add hp,Real.rpow_one,Manuscript.Assign.eighth]
  ring

theorem charged_two (ho : r.phaseOne = false) :
    r.charged = 2*q.p*((r.newRows 1).card:ℝ) +
      ∑ h ∈ (dyadicLevels q.mStar).erase 1, 2*q.p*h*((r.newRows h).card:ℝ) := by
  rw [charged,← add_sum_erase _ _ (unit_mem _)]
  simp [birth,Birth.weight,Birth.factor,ho]

theorem target_pos (hj : j ∉ r.X) : 0 < r.target j := by
  by_cases hn : j ∈ r.reassign
  · obtain ⟨h,hh,_⟩ := r.first_level hn
    rw [r.new_target hh]
    have h₀ : 0 < n := by
      by_contra! hx
      have hh := q.hl
      norm_num [L,Nat.eq_zero_of_le_zero hx] at hh
    exact (by positivity : (0:ℝ) < 1/(n:ℝ)^10).trans_le (r.eps_le hh)
  · have hmem : j ∈ q.I.biUnion (fun i => (r.retained i).rows) := by
      rw [r.keep_cover]
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hj⟩,hn⟩
    obtain ⟨i,hi,hj'⟩ := mem_biUnion.mp hmem
    exact (r.retain_preserves hi hj').1

theorem proposed_retain_matrix (hi : i ∈ q.I) :
    x.frameOn r.F₁ (r.retained i).rows r.target
      (r.C*(r.retained i).weight n (q.now+1-q.lateStart) q.Cd) := by
  have hmono : q.w i ≤ (r.retained i).weight n (q.now+1-q.lateStart) q.Cd := by
    change (q.G i).weight n q.lateSteps q.Cd ≤
      ((q.G i).retain r.keep).weight n (q.now+1-q.lateStart) q.Cd
    by_cases hl : q.lateStart ≤ q.now
    · rw [show q.now+1-q.lateStart = q.lateSteps+1 by unfold Groups.lateSteps; omega,
        Group.retain_weight]
      exact le_mul_of_one_le_right (q.weight_pos i hi).le (by split; exact q.grow; exact le_rfl)
    · rw [show q.now+1-q.lateStart = 0 by omega,
        show q.lateSteps = 0 by unfold Groups.lateSteps; omega,
        Group.early_weight,Group.early_weight]
      exact le_rfl
  intro z hz
  exact (r.retain_matrix hi z hz).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmono r.rows.constants.2.le) (sum_nonneg fun _ _ => sq_nonneg _))

theorem proposed_new_matrix (hh : h ∈ dyadicLevels q.mStar) :
    x.frameOn r.F₁ (r.newGroup h).rows r.target
      (r.C*(r.newGroup h).weight n (q.now+1-q.lateStart) q.Cd) := by
  rw [newGroup,Group.assign_weight]
  exact r.new_matrix hh

end Proposal
end Slicing.Paper
end
end

@[expose] public section

/-! # §§7, 12. Ordinary columns in the early restrictions

In target units, a retention contributes at most its incoming squared
length. Each reassignment contributes at most the assigned frame bound,
including proposals that will fail in the signing. -/
noncomputable section
namespace Slicing.Paper
open Finset RealMove
open scoped Classical
variable {N n k : ℕ} {ι : Type*}

def Groups.ordinaryMass (q : Groups N k ι) (x : RowData n k) :=
  ∑ i, ∑ j ∈ q.ordinary, (x.c j i)^2

theorem Groups.ordinaryMass_nn (q : Groups N k ι) (x : RowData n k) :
    0 ≤ q.ordinaryMass x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem RowData.frameOn.row_bound {x : RowData n k} {F : Finset (Fin n)}
    {S : Finset (Fin k)} {t : Fin k → ℝ} {A : ℝ}
    (h : x.frameOn F S t A) (ha : 0 ≤ A) {j : Fin k} (hj : j ∈ S) :
    (∑ i ∈ F, (x.v j i/t j)^2) ≤ A := by
  let z i := if i ∈ F then x.v j i/t j else 0
  have hz (i) (hi : i ∉ F) : z i = 0 := ite_eq_right hi
  have h₁ := (single_le_sum (f:=fun l => (∑ i, x.v l i/t l*z i)^2)
    (fun _ _ => sq_nonneg _) hj).trans (h z hz)
  have hl : (∑ i, x.v j i / t j * z i) = ∑ i ∈ F, (x.v j i/t j)^2 := by
    rw [← sum_subset (subset_univ F) (fun i _ hi => by rw [hz i hi,mul_zero])]
    exact sum_congr rfl fun i hi => by rw [show z i = _ from ite_eq_left hi,sq]
  have hr : (∑ i, (z i)^2) = ∑ i ∈ F, (x.v j i/t j)^2 := by
    rw [← sum_subset (subset_univ F) (fun i _ hi => by rw [hz i hi]; norm_num)]
    exact sum_congr rfl fun i hi => by rw [show z i = _ from ite_eq_left hi]
  rw [hl,hr,sq] at h₁
  by_contra! he
  exact (mul_lt_mul_of_pos_right he (ha.trans_lt he)).not_ge h₁

namespace Proposal
variable {q : Groups N k ι} {x : RowData n k} (r : Proposal q x)

def colMass (i : Fin n) := ∑ j ∈ univ \ r.X, (x.v j i/r.target j)^2

theorem colMass_nn (i : Fin n) : 0 ≤ r.colMass i := sum_nonneg fun _ _ => sq_nonneg _

theorem new_mass :
    (∑ j ∈ r.reassign, ∑ i ∈ r.F₁, (x.v j i/r.target j)^2) ≤ r.C*r.charged := by
  rw [← r.new_cover,sum_biUnion (fun _ _ _ _ h => r.new_disjoint h),charged,mul_sum]
  refine sum_le_sum fun h hh => ?_
  have ha : 0 ≤ r.C*(r.birth h).weight N := by
    have ht := q.tp
    have hp := q.pp
    have hh' := zero_lt_one.trans_le (dyadic_bounds q.star_ge hh).1
    apply mul_nonneg r.rows.constants.2.le
    simp only [birth,Birth.weight,Birth.factor]
    by_cases hph : r.phaseOne = true <;> simp only [hph, ↓reduceIte] <;> positivity
  refine (sum_le_sum (fun _ hj => (r.new_matrix hh).row_bound ha hj)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

theorem keep_mass :
    (∑ j ∈ r.keep, ∑ i ∈ r.F₁, (x.v j i/r.target j)^2) ≤ q.ordinaryMass x := by
  have sub : r.keep ⊆ q.ordinary := by
    rw [← r.keep_cover]
    intro j hj
    obtain ⟨i,hi,hj'⟩ := mem_biUnion.mp hj
    exact mem_biUnion.mpr ⟨i,hi,(r.mem_retained.mp hj').1⟩
  unfold Groups.ordinaryMass
  conv_rhs => rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  apply sum_le_sum
  intro j hj
  obtain ⟨i,hi,hj'⟩ := mem_biUnion.mp (sub hj)
  have ht : x.target j ≤ r.target j := by
    rw [r.retain_target hi (show j ∈ (r.retained i).rows from mem_inter.mpr ⟨hj',hj⟩)]
    split
    · exact le_rfl
    exact le_max_left _ _
  have hp := (r.rows.eq1 i hi).positive j hj'
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ r.F₁) (fun _ _ _ => sq_nonneg _))
  apply sum_le_sum
  intro l _
  rw [RowData.c,div_pow,div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le ht 2)

theorem total_mass :
    (∑ i ∈ r.F₁, r.colMass i) ≤ q.ordinaryMass x + r.C*r.charged := by
  unfold colMass
  rw [sum_comm,← sum_sdiff (show r.reassign ⊆ univ \ r.X from filter_subset _ _)]
  exact add_le_add r.keep_mass r.new_mass

end Proposal
end Slicing.Paper
end
end
