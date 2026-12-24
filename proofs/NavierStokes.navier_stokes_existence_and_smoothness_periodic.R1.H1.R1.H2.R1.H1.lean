-- Reused by lts-wiki: OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1_H2_R1.H1 states the same proposition as OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1.H1,
-- solved in proofs/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H1.R1.H1.lean (LTS 0abfa55). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0abfa557f6d9ec96e768edd2a1901bc84f4b287c/proofs/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H1.R1.H1.lean (via LTS Wiki)

-- Credit: @longvvy
import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1_H2_R1
import Mathlib

/-!
# Global periodic flow for vertically invariant initial data

We combine the local theory from R1.H1.R1.H2 with the velocity estimate
from R1.H2.R1.H1. On the maximal interval, energy uniqueness identifies
the velocity with each of its vertical translates. The resulting uniform
bound gives a restart beyond any finite maximal endpoint.
-/

section

/-
The maximal smooth periodic flow and the sup-norm blow-up alternative.

We take the union of all positive lifespans for the prescribed initial data.
Uniqueness of velocity and of the pressure with p(0,t) = 0 makes this union
a smooth solution. A bounded velocity on a finite maximal interval would
give a uniform restart time and hence a longer lifespan.

The uniform local construction and energy argument are adapted from the
periodic continuation proof (R2.H1.R1.H1). We include the initial time
in the uniqueness argument by taking derivatives within the slab.

We use a Fourier construction for smoothness, but contract in the physical sup norm.
Gaussian averaging controls the heat operator and its first spatial derivatives.
Integrating the third derivative estimate in heat time treats the pressure projection.
The Picard iterates have bounded spatial derivatives of each fixed order on the same
time interval, so passage to the limit retains rapid decay.
-/
open NavierStokes Set Filter Topology MeasureTheory UnitAddTorus
open scoped Laplacian RealInnerProductSpace ComplexConjugate BigOperators

noncomputable section
namespace UniformFlow

abbrev J := Fin 3
abbrev K := J → ℤ
abbrev X := EuclideanSpace ℝ J
abbrev Tor := UnitAddTorus J

def W (k : K) : ℝ := 1 + ‖k‖

lemma oneW (k : K) : 1 ≤ W k := by simp [W]
lemma posW (k : K) : 0 < W k := lt_of_lt_of_le zero_lt_one (oneW k)

def b (n : ℕ) (k : K) : ℝ := 1 / W k ^ n

lemma bp (n : ℕ) (k : K) : 0 < b n k := one_div_pos.mpr (pow_pos (posW k) _)

lemma anti_b (k : K) {n m : ℕ} (h : n ≤ m) : b m k ≤ b n k :=
  one_div_le_one_div_of_le (pow_pos (posW k) _) (pow_le_pow_right₀ (oneW k) h)

lemma summable_b : Summable (b 6) := by
  let g : ℤ → ℝ := fun i => 1 / (1 + ‖i‖) ^ 2
  have hg0 : 0 ≤ g := by intro i; dsimp [g]; positivity
  have hg : Summable g := by
    refine Summable.of_norm_bounded_eventually
      (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)) ?_
    filter_upwards [show ∀ᶠ i : ℤ in cofinite, i ≠ 0 from
      (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with i hi
    rw [Real.norm_of_nonneg (hg0 i)]
    apply one_div_le_one_div_of_le (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hi))
    rw [Int.norm_eq_abs]
    nlinarith [sq_abs (i : ℝ), abs_nonneg (i : ℝ)]
  let e : K → ℤ × ℤ × ℤ := fun k => (k 0, k 1, k 2)
  have he : Function.Injective e := by
    intro k l h
    simp [e] at h
    funext i
    fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  have hgg := hg.mul_of_nonneg hg hg0 hg0
  have hggg := hg.mul_of_nonneg hgg hg0 (fun p => mul_nonneg (hg0 p.1) (hg0 p.2))
  refine (hggg.comp_injective he).of_nonneg_of_le (fun k => (bp _ _).le) ?_
  intro k
  have h (i : J) : 1 / W k ^ 2 ≤ g (k i) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_le_pi_norm k i) 1) _)
  calc
    _ = 1 / W k ^ 2 * (1 / W k ^ 2 * (1 / W k ^ 2)) := by unfold b; ring
    _ ≤ _ := mul_le_mul (h 0) (mul_le_mul (h 1) (h 2) (by positivity) (hg0 _))
      (by positivity) (hg0 _)

def mass : ℝ := ∑' k, b 6 k
def cost (n : ℕ) : ℝ := 2 ^ n * (mass + mass)

lemma cost_nonneg (n : ℕ) : 0 ≤ cost n := by
  have : 0 ≤ mass := tsum_nonneg fun k => (bp _ _).le
  unfold cost
  positivity

lemma b_le_one (n : ℕ) (k : K) : b n k ≤ 1 :=
  (anti_b k (Nat.zero_le n)).trans (by simp [b])

lemma b_shift (n : ℕ) (k : K) : W k * b (n+1) k = b n k := by
  have h := posW k
  unfold b
  rw [pow_succ]
  field_simp

lemma b_mul_bound {n : ℕ} (hn : 6 ≤ n) (k l : K) :
    b n l * b n (k-l) ≤ (2^n * b n k) * (b 6 l + b 6 (k-l)) := by
  have big (m : K) (h : W k ≤ 2 * W m) : b n m ≤ 2^n * b n k := by
    have hm := posW m
    have hk := posW k
    have ht := pow_le_pow_left₀ hk.le h n
    rw [mul_pow] at ht
    unfold b
    field_simp
    rwa [mul_comm (W m ^ n)]
  have alt : W k ≤ 2 * W l ∨ W k ≤ 2 * W (k-l) := by
    have ht : ‖k‖ ≤ ‖l‖ + ‖k - l‖ := by simpa using norm_add_le l (k-l)
    unfold W
    by_contra! hh
    linarith
  rcases alt with h | h
  · exact mul_le_mul (big l h) ((anti_b _ hn).trans (le_add_of_nonneg_left (bp _ _).le))
      (bp _ _).le (mul_nonneg (by positivity) (bp _ _).le)
  rw [mul_comm (b n l)]
  exact mul_le_mul (big _ h) ((anti_b _ hn).trans (le_add_of_nonneg_right (bp _ _).le))
    (bp _ _).le (mul_nonneg (by positivity) (bp _ _).le)

lemma b_sum_bound {n : ℕ} (hn : 6 ≤ n) (k : K) :
    Summable (fun l => b n l * b n (k-l)) ∧
    (∑' l, b n l * b n (k-l)) ≤ cost n * b n k := by
  have ha : Summable (fun l => b 6 (k-l)) :=
    summable_b.comp_injective (Equiv.subLeft k).injective
  have hb := (summable_b.add ha).mul_left (2^n * b n k)
  have hc := hb.of_nonneg_of_le (fun l => mul_nonneg (bp n l).le (bp n (k-l)).le)
    (b_mul_bound hn k)
  refine ⟨hc, (hc.tsum_le_tsum (b_mul_bound hn k) hb).trans ?_⟩
  rw [tsum_mul_left, summable_b.tsum_add ha, show (∑' l, b 6 (k-l)) = mass from
    (Equiv.subLeft k).tsum_eq (b 6)]
  unfold cost mass
  exact le_of_eq (by ring)

abbrev S := K → ℝ → ℂ
abbrev V := J → S

def Bound (D : Set ℝ) (n : ℕ) (a : ℝ) (u : S) : Prop :=
  ∀ k t, t ∈ D → ‖u k t‖ ≤ a * b n k

def Reg (D : Set ℝ) (u : S) : Prop :=
  ∀ k, ContinuousOn (u k) D

def cv (u v : S) : S := fun k t => ∑' l, u l t * v (k-l) t

variable {D : Set ℝ} {u v : S} {a c : ℝ} {n : ℕ}

lemma Bound.mono (h : Bound D n a u) (hac : a ≤ c) : Bound D n c u :=
  fun k t ht => (h k t ht).trans (mul_le_mul_of_nonneg_right hac (bp _ _).le)

lemma Bound.add (hu : Bound D n a u) (hv : Bound D n c v) :
    Bound D n (a+c) (u+v) := by
  intro k t ht
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hu k t ht) (hv k t ht))

lemma Bound.sub (hu : Bound D n a u) (hv : Bound D n c v) :
    Bound D n (a+c) (u-v) := by
  intro k t ht
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hu k t ht) (hv k t ht))

lemma Bound.lower {m : ℕ} (hu : Bound D n a u) (h : m ≤ n) (ha : 0 ≤ a) :
    Bound D m a u :=
  fun k t ht => (hu k t ht).trans (mul_le_mul_of_nonneg_left (anti_b _ h) ha)

lemma cv_aux (hu : Bound D n a u) (hv : Bound D n c v) (k l : K) {t : ℝ} (ht : t ∈ D) :
    ‖u l t * v (k-l) t‖ ≤ (a*c) * (b n l * b n (k-l)) := by
  rw [norm_mul, mul_mul_mul_comm]
  exact mul_le_mul (hu _ _ ht) (hv _ _ ht) (norm_nonneg _) ((norm_nonneg _).trans (hu _ _ ht))

lemma cv_sum (hn : 6 ≤ n) (hu : Bound D n a u) (hv : Bound D n c v)
    (k : K) {t : ℝ} (ht : t ∈ D) : Summable fun l => u l t * v (k-l) t :=
  Summable.of_norm_bounded ((b_sum_bound hn k).1.mul_left (a*c))
    (fun l => cv_aux hu hv k l ht)

lemma Bound.cv (hn : 6 ≤ n) (hu : Bound D n a u) (hv : Bound D n c v) :
    Bound D n (a*c*cost n) (UniformFlow.cv u v) := by
  intro k t ht
  have hm := (b_sum_bound hn k).1.mul_left (a*c)
  have hac : 0 ≤ a*c := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (cv_aux hu hv k k ht)) (mul_pos (bp _ _) (bp _ _))
  unfold UniformFlow.cv
  have hs := (cv_sum hn hu hv k ht).norm
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (fun l => cv_aux hu hv k l ht) hm).trans ?_)
  rw [tsum_mul_left, mul_assoc (a*c)]
  exact mul_le_mul_of_nonneg_left (b_sum_bound hn k).2 hac

lemma Reg.cv (hu : Reg D u) (hv : Reg D v) (hn : 6 ≤ n)
    (ha : Bound D n a u) (hc : Bound D n c v) : Reg D (UniformFlow.cv u v) := by
  intro k
  exact continuousOn_tsum (fun l => (hu l).mul (hv (k-l)))
    ((b_sum_bound hn k).1.mul_left (a*c)) (fun l _ ht => cv_aux ha hc k l ht)

/- Wave vectors, pressure, and projection onto the divergence-free subspace. -/

def w (k : K) (i : J) : ℝ := 2 * Real.pi * k i
def q (k : K) : ℝ := ∑ i, w k i ^ 2
def r (k : K) : ℝ := Real.sqrt (q k)
def z (k : K) (i : J) : ℂ := Complex.I * (w k i : ℂ)

lemma q0 (k : K) : 0 ≤ q k := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma r0 (k : K) : 0 ≤ r k := Real.sqrt_nonneg _
lemma rsq (k : K) : r k ^ 2 = q k := Real.sq_sqrt (q0 k)
lemma zn (k : K) (i : J) : ‖z k i‖ = |w k i| := by simp [z]
lemma wr (k : K) (i : J) : |w k i| ≤ r k := by
  have h : w k i ^ 2 ≤ q k := Finset.single_le_sum
    (f := fun j => w k j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact Real.le_sqrt_of_sq_le (by rwa [sq_abs])

lemma wt (k : K) (i : J) : |w k i| = 2 * Real.pi * ‖k i‖ := by
  simp [w, abs_mul, Int.norm_eq_abs, abs_of_pos Real.pi_pos]

lemma low_r (k : K) : W k ≤ 1 + r k := by
  apply add_le_add_right
  apply (pi_norm_le_iff_of_nonneg (r0 k)).mpr
  intro i
  have h := wr k i
  rw [wt] at h
  nlinarith [norm_nonneg (k i), Real.pi_gt_three]

lemma high_w (k : K) (i : J) : |w k i| ≤ 8 * W k := by
  rw [wt]
  unfold W
  nlinarith [norm_le_pi_norm k i, norm_nonneg (k i), Real.pi_lt_four]

lemma norm_sum3 {f : J → ℂ} {d : ℝ} (h : ∀ i, ‖f i‖ ≤ d) :
    ‖∑ i, f i‖ ≤ 3*d := by
  apply (norm_sum_le _ _).trans
  rw [Fin.sum_univ_three]
  linarith [h 0,h 1,h 2]

def pm (k : K) (i j : J) : ℂ := z k i * z k j / q k

lemma pm_le (k : K) (i j : J) : ‖pm k i j‖ ≤ 1 := by
  rw [pm, norm_div, norm_mul, zn, zn, Complex.norm_real, Real.norm_of_nonneg (q0 _)]
  rcases (q0 k).eq_or_lt with h | h
  · simp [← h]
  rw [div_le_iff₀ h, one_mul, ← rsq, sq]
  exact mul_le_mul (wr k i) (wr k j) (abs_nonneg _) (r0 _)

abbrev Tensor := J → J → S
def flux (U V' : V) : Tensor := fun i j => cv (U i) (V' j)
def press (A : Tensor) : S := fun k t => ∑ i, ∑ j, pm k i j * A i j k t
def force (A : Tensor) : V := fun i k t =>
  -(∑ j, z k j * A i j k t) - z k i * press A k t

lemma force_le {A : Tensor} {k : K} {t C : ℝ} (h : ∀ i j, ‖A i j k t‖ ≤ C) (i : J) :
    ‖force A i k t‖ ≤ r k * (12 * C) := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (h 0 0)
  have hp : ‖press A k t‖ ≤ 3*(3*C) := by
    apply norm_sum3
    intro i
    apply norm_sum3
    intro j
    rw [norm_mul]
    exact (mul_le_mul (pm_le _ _ _) (h i j) (norm_nonneg _) zero_le_one).trans (one_mul C).le
  have h1 : ‖∑ j, z k j * A i j k t‖ ≤ 3*(r k*C) := by
    apply norm_sum3
    intro j
    rw [norm_mul, zn]
    exact mul_le_mul (wr k j) (h _ _) (norm_nonneg _) (r0 _)
  unfold force
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_mul, zn]
  exact (add_le_add h1 (mul_le_mul (wr k i) hp (norm_nonneg _) (r0 _))).trans (by ring_nf; exact le_rfl)

/- Duhamel's integral. The constant extension in the integrand makes the endpoint
derivative an ordinary derivative even at initial time. -/

def cut (T t : ℝ) := max 0 (min T t)

lemma cut_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : cut T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

lemma cut_eq {T t : ℝ} (h : t ∈ Icc 0 T) : cut T t = t := by
  rw [cut, min_eq_right h.2, max_eq_right h.1]

def heat (T : ℝ) (k : K) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.exp (-(q k) * t) : ℂ) * ∫ s in (0:ℝ)..t, (Real.exp (q k * s) : ℂ) * f (cut T s)

variable {T t : ℝ} {k : K} {f g : ℝ → ℂ}

lemma exp_cancel (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

lemma heat_integrand (hT : 0 ≤ T) (k : K) (hf : ContinuousOn f (Icc 0 T)) :
    Continuous fun s => (Real.exp (q k * s) : ℂ) * f (cut T s) :=
  Continuous.mul (by fun_prop) (hf.comp_continuous (f := cut T)
    (by unfold cut; fun_prop) (cut_mem hT))

lemma heat_deriv (k : K) (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivAt (heat T k f) (f t - q k * heat T k f t) t := by
  have h := heat_integrand (ht.1.trans ht.2) k hf
  have hd := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    (h.stronglyMeasurableAtFilter volume _) h.continuousAt
  rw [cut_eq ht] at hd
  have he := (((hasDerivAt_id' t).const_mul (-q k)).exp).ofReal_comp
  have h1 : (Real.exp (-q k * t) : ℂ) * (Real.exp (q k*t) : ℂ) = 1 := by
    rw [neg_mul, ← Complex.ofReal_mul, exp_cancel, Complex.ofReal_one]
  convert he.mul hd using 1 <;> try rfl
  unfold heat
  push_cast at h1 ⊢
  linear_combination -f t * h1

lemma heat_sub (hT : 0 ≤ T) (k : K) (hf : ContinuousOn f (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) (t : ℝ) :
    heat T k f t - heat T k g t = heat T k (f-g) t := by
  unfold heat
  rw [← mul_sub, ← intervalIntegral.integral_sub
    ((heat_integrand hT k hf).intervalIntegrable _ _)
    ((heat_integrand hT k hg).intervalIntegrable _ _)]
  simp only [Pi.sub_apply, mul_sub]

lemma heat_short (ht : t ∈ Icc 0 T) (h : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ a) :
    ‖heat T k f t‖ ≤ a * T := by
  have ht' := ht.1.trans ht.2
  have ha : 0 ≤ a := (norm_nonneg _).trans (h _ (left_mem_Icc.mpr ht'))
  unfold heat
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (q k*t) * a) ?_)
    (Real.exp_pos _).le).trans ?_
  swap
  · rw [sub_zero, abs_of_nonneg ht.1, ← mul_assoc, ← mul_assoc, neg_mul, exp_cancel, one_mul]
    exact mul_le_mul_of_nonneg_left ht.2 ha
  intro s hs
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [Set.uIoc_of_le ht.1] at hs
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (q0 _)))
    (h _ (cut_mem ht' _)) (norm_nonneg _) (Real.exp_pos _).le

lemma heat_long (ht : t ∈ Icc 0 T) (h : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ a) :
    q k * ‖heat T k f t‖ ≤ a := by
  have ht' := ht.1.trans ht.2
  have ha : 0 ≤ a := (norm_nonneg _).trans (h _ (left_mem_Icc.mpr ht'))
  have haux : q k * ‖∫ s in (0:ℝ)..t, (Real.exp (q k * s) : ℂ) * f (cut T s)‖ ≤
      Real.exp (q k*t) * a := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun s => (Real.exp (q k * s) : ℂ) * f (cut T s))
      (g := fun s => Real.exp (q k * s) * a) (μ := volume) ht.1
      (Eventually.of_forall fun s _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (h _ (cut_mem ht' _)) (Real.exp_pos _).le)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    apply (mul_le_mul_of_nonneg_left h1 (q0 k)).trans
    rw [intervalIntegral.integral_mul_const, ← mul_assoc, mul_comm (q k),
      ← intervalIntegral.integral_mul_const]
    have he : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun s => Real.exp (q k*s))
        (Real.exp (q k*x) * q k) x := fun x _ => by
      simpa using ((hasDerivAt_id' x).const_mul (q k)).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) ha
  unfold heat
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
  apply (mul_le_mul_of_nonneg_left haux (Real.exp_pos _).le).trans
  rw [← mul_assoc, neg_mul, exp_cancel, one_mul]

lemma heat_small {δ : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc 0 (δ^2))
    (h : ∀ s ∈ Icc 0 (δ^2), ‖f s‖ ≤ r k * a) (ha : 0 ≤ a) :
    ‖heat (δ^2) k f t‖ ≤ δ * a := by
  by_cases hr : r k * δ ≤ 1
  · apply (heat_short ht h).trans
    nlinarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg hδ.le ha)]
  have hp : 0 < r k := pos_of_mul_pos_left (lt_trans zero_lt_one (not_le.mp hr)) hδ.le
  apply le_of_mul_le_mul_left _ hp
  apply (show r k * ‖heat (δ^2) k f t‖ ≤ a from ?_).trans
  · rw [← mul_assoc]
    exact le_mul_of_one_le_left ha (not_le.mp hr).le
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, ← sq, rsq]
  exact heat_long ht h

lemma heat_gain {δ : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc 0 (δ^2))
    (h : ∀ s ∈ Icc 0 (δ^2), ‖f s‖ ≤ r k * (a * b n k)) (ha : 0 ≤ a) :
    ‖heat (δ^2) k f t‖ ≤ ((δ+1)*a) * b (n+1) k := by
  have hr : r k * ‖heat (δ^2) k f t‖ ≤ a * b n k := by
    rcases (r0 k).eq_or_lt with h0|h0
    · rw [← h0, zero_mul]; exact mul_nonneg ha (bp _ _).le
    apply le_of_mul_le_mul_left _ h0
    rw [← mul_assoc, ← sq, rsq]
    exact heat_long ht h
  have hl := heat_small hδ ht h (mul_nonneg ha (bp _ _).le)
  apply le_of_mul_le_mul_left _ (posW k)
  apply (mul_le_mul_of_nonneg_right (low_r k) (norm_nonneg _)).trans
  rw [mul_left_comm (W k), b_shift]
  nlinarith only [hl,hr]

abbrev Data := J → K → ℂ

def Size (D : Set ℝ) (n : ℕ) (a : ℝ) (U : V) := ∀ i, Bound D n a (U i)
def Ready (D : Set ℝ) (U : V) := ∀ i, Reg D (U i)
def Quad (U : V) := force (flux U U)

def Lin (A : Data) : V := fun i k t => (Real.exp (-q k*t) : ℂ) * A i k
def turn (A : Data) (T : ℝ) (U : V) : V := fun i k t =>
  Lin A i k t + heat T k (Quad U i k) t

variable {U Y : V} {A : Data} {δ M : ℝ}

lemma qreg (hu : Ready D U) (ha : Size D 6 a U) : Ready D (Quad U) := by
  have hr (i j : J) (k : K) : ContinuousOn (flux U U i j k) D :=
    (hu i).cv (hu j) le_rfl (ha i) (ha j) k
  intro i k
  unfold Quad force press
  exact (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hr i j k)).neg.sub
    (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun l _ => continuousOn_const.mul (hr j l k)))

lemma qbound (hn : 6 ≤ n) (hu : Size D n a U) (i : J) (k : K) {t : ℝ} (ht : t ∈ D) :
    ‖Quad U i k t‖ ≤ r k * (12 * (a*a*cost n) * b n k) := by
  rw [mul_assoc 12]
  exact force_le (A := flux U U) (fun j l => (hu j).cv hn (hu l) k t ht) i

lemma force_sub (P Q : Tensor) : force (P-Q) = force P - force Q := by
  funext i k t
  simp only [force, press, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

lemma cv_diff {u v x y : S} (hu : Bound D 6 M u) (hv : Bound D 6 M v)
    (hx : Bound D 6 M x) (hy : Bound D 6 M y)
    (hu' : Bound D 6 a (u-x)) (hv' : Bound D 6 a (v-y)) :
    Bound D 6 (a*M*cost 6 + M*a*cost 6) (cv u v - cv x y) := by
  intro k t ht
  have hs : (cv u v - cv x y) k t = (cv (u-x) v + cv x (v-y)) k t := by
    change cv u v k t - cv x y k t = cv (u-x) v k t + cv x (v-y) k t
    unfold cv
    rw [← (cv_sum le_rfl hu hv k ht).tsum_sub (cv_sum le_rfl hx hy k ht),
      ← (cv_sum le_rfl hu' hv k ht).tsum_add (cv_sum le_rfl hx hv' k ht)]
    apply tsum_congr
    intro l
    simp only [Pi.sub_apply]
    ring
  rw [hs]
  exact ((hu'.cv le_rfl hv).add (hx.cv le_rfl hv')) k t ht

lemma quad_diff (hu : Size D 6 M U) (hy : Size D 6 M Y)
    (h : Size D 6 a (U-Y)) (i : J) (k : K) (ht : t ∈ D) :
    ‖(Quad U i k - Quad Y i k) t‖ ≤ r k * ((24*M*cost 6*a) * b 6 k) := by
  change ‖(force (flux U U) - force (flux Y Y)) i k t‖ ≤ _
  rw [← force_sub, show 24*M*cost 6*a = 12*(a*M*cost 6 + M*a*cost 6) by ring, mul_assoc 12]
  exact force_le (A := flux U U - flux Y Y)
    (fun j l => cv_diff (hu j) (hu l) (hy j) (hy l) (h j) (h l) k t ht) i

lemma turn_ready (hu : Ready (Icc 0 T) U) (ha : Size (Icc 0 T) 6 a U) :
    Ready (Icc 0 T) (turn A T U) := by
  intro i k
  have hl : Continuous (Lin A i k) := by unfold Lin; fun_prop
  exact hl.continuousOn.add (fun t ht =>
    (heat_deriv k (qreg hu ha i k) ht).continuousAt.continuousWithinAt)

lemma lin_bound (hA : ∀ i k, ‖A i k‖ ≤ a * b n k) : Size (Icc 0 T) n a (Lin A) := by
  intro i k t ht
  rw [Lin, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (q0 k)) ht.1))).trans
      (hA i k)

def Symm (D : Set ℝ) (U : V) : Prop := ∀ i k t, t ∈ D → conj (U i k t) = U i (-k) t

lemma zneg (k : K) (i : J) : conj (z k i) = z (-k) i := by simp [z,w,map_ofNat]
lemma qneg (k : K) : q (-k) = q k := by simp [q,w]

lemma cv_symm (hu : Symm D U) (i j : J) (k : K) (ht : t ∈ D) :
    conj (flux U U i j k t) = flux U U i j (-k) t := by
  unfold flux cv
  rw [Complex.conj_tsum, ← (Equiv.neg K).tsum_eq (fun l => U i l t * U j (-k-l) t)]
  apply tsum_congr
  intro l
  rw [map_mul, hu i _ _ ht, hu j _ _ ht, Equiv.neg_apply, neg_sub']

lemma quad_symm (hu : Symm D U) : Symm D (Quad U) := by
  intro i k t ht
  simp only [Quad, force, press, pm, map_sub, map_neg, map_sum, map_mul, map_div₀,
    Complex.conj_ofReal, zneg, qneg, cv_symm hu _ _ _ ht]

lemma turn_symm (hA : ∀ i k, conj (A i k) = A i (-k))
    (hu : Symm (Icc 0 T) U) (hc : Ready (Icc 0 T) U) (hb : Size (Icc 0 T) 6 a U) :
    Symm (Icc 0 T) (turn A T U) := by
  intro i k t ht
  have ht' := ht.1.trans ht.2
  have he := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    ((heat_integrand ht' k (qreg hc hb i k)).intervalIntegrable (μ := volume) 0 t)
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
    Complex.conj_ofReal, quad_symm hu i k _ (cut_mem ht' _)] at he
  simp only [turn, Lin, heat, map_add, map_mul, Complex.conj_ofReal, qneg, hA, ← he]

def Fixed (A : Data) (T : ℝ) (U : V) := ∀ i k t, t ∈ Icc 0 T → U i k t = turn A T U i k t

def Fast (A : Data) := ∀ n, ∃ a : ℝ, 0 ≤ a ∧ ∀ i k, ‖A i k‖ ≤ a * b n k
def Rapid (D : Set ℝ) (u : S) := Reg D u ∧ ∀ n, ∃ a, 0 ≤ a ∧ Bound D n a u

lemma fast_solution (hf : Fixed A (δ^2) U) (hδ : 0 < δ) (hA : Fast A)
    (hu : Ready (Icc 0 (δ^2)) U) (hb : Size (Icc 0 (δ^2)) 6 M U) (hm : 0 ≤ M) :
    ∀ i, Rapid (Icc 0 (δ^2)) (U i) := by
  have h (n : ℕ) : ∃ c, 0 ≤ c ∧ Size (Icc 0 (δ^2)) (6+n) c U := by
    induction n with
    | zero => exact ⟨M,hm,hb⟩
    | succ n ih =>
      obtain ⟨c,hc,h⟩ := ih
      obtain ⟨a,ha,h1⟩ := hA (6+n+1)
      have h2 := cost_nonneg (6+n)
      refine ⟨a+(δ+1)*(12*(c*c*cost (6+n))), by positivity, ?_⟩
      intro i k t ht
      rw [hf i k t ht,turn,add_mul]
      exact (norm_add_le _ _).trans (add_le_add (lin_bound h1 i k t ht)
        (heat_gain hδ ht (fun _ hh => qbound (by omega) h i k hh) (by positivity)))
  intro i
  refine ⟨hu i,fun n => ?_⟩
  obtain ⟨c,hc,h⟩ := h n
  exact ⟨c,hc,(h i).lower (by omega) hc⟩

def rhs (U : V) : V := fun i k t => Quad U i k t - q k * U i k t

lemma fixed_deriv (hf : Fixed A T U) (hu : Ready (Icc 0 T) U) (hb : Size (Icc 0 T) 6 M U)
    (i : J) (k : K) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (U i k) (rhs U i k t) (Icc 0 T) t := by
  have he := (((hasDerivAt_id' t).const_mul (-q k)).exp).ofReal_comp.mul_const (A i k)
  have hd := he.add (heat_deriv k (qreg hu hb i k) ht)
  have hh : HasDerivAt (turn A T U i k) (rhs U i k t) t := by
    convert hd using 1 <;> try rfl
    unfold rhs
    rw [hf i k t ht, turn, Lin]
    push_cast
    ring
  exact hh.hasDerivWithinAt.congr (hf i k) (hf i k t ht)

lemma zz (k : K) : ∑ i, z k i * z k i = -(q k : ℂ) := by
  simp only [z,q,Complex.ofReal_sum,Complex.ofReal_pow,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_mul_mul_comm,Complex.I_mul_I,neg_one_mul,sq]

lemma force_div (B : Tensor) (k : K) (t : ℝ) : ∑ i, z k i * force B i k t = 0 := by
  by_cases h : q k = 0
  · have hz (i : J) : z k i = 0 := by
      have hi := wr k i
      rw [r,h,Real.sqrt_zero] at hi
      exact norm_eq_zero.mp (by rw [zn]; exact le_antisymm hi (abs_nonneg _))
    simp [hz]
  have hq : (q k : ℂ) ≠ 0 := by exact_mod_cast h
  simp only [force, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← mul_assoc, ← Finset.sum_mul, zz, neg_mul, neg_sub_neg]
  simp only [press,Finset.mul_sum]
  refine sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  unfold pm
  field_simp

lemma fixed_div (hf : Fixed A T U) (hu : Ready (Icc 0 T) U) (hb : Size (Icc 0 T) 6 M U)
    (hA : ∀ k, ∑ i, z k i * A i k = 0) (k : K) (ht : t ∈ Icc 0 T) :
    ∑ i, z k i * U i k t = 0 := by
  let f (i : J) (s : ℝ) := (Real.exp (q k*s) : ℂ) * Quad U i k (cut T s)
  have hc (i) : Continuous (f i) :=
    heat_integrand (ht.1.trans ht.2) k (qreg hu hb i k)
  have h : (∑ i, z k i * ∫ s in (0:ℝ)..t, f i s) = 0 := by
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum (f := fun i s => z k i * f i s)
      (fun i _ => (continuous_const.mul (hc i)).intervalIntegrable _ _)]
    have he (s) : ∑ i, z k i * f i s = 0 := by
      simp only [f,mul_left_comm (z k _),← Finset.mul_sum, Quad,force_div,mul_zero]
    simp [he]
  simp only [fun i => hf i k t ht,turn,Lin,heat,mul_add,Finset.sum_add_distrib,
    mul_left_comm (z k _),← Finset.mul_sum,hA,zero_add,mul_zero]
  exact congrArg (fun c => (Real.exp (-q k*t) : ℂ) * c) h |>.trans (mul_zero _)

lemma fixed_zero (hf : Fixed A T U) (hT : 0 ≤ T) (i : J) (k : K) : U i k 0 = A i k := by
  rw [hf i k 0 (left_mem_Icc.mpr hT)]
  simp [turn,Lin,heat]

/- Differentiating an absolutely convergent series on a convex set, including
points on its boundary. -/

lemma series_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {s : Set E}
    {F : K → E → ℂ} {G : K → E → E →L[ℝ] ℂ} {C : K → ℝ} {x : E} {L : E →L[ℝ] ℂ}
    (hs : Convex ℝ s) (hc : Summable C) (hx : x ∈ s)
    (hf : ∀ k y, y ∈ s → HasFDerivWithinAt (F k) (G k y) s y)
    (hg : ∀ k y, y ∈ s → ∀ h, ‖G k y h‖ ≤ C k * ‖h‖)
    (ha : ∀ y ∈ s, Summable (fun k => F k y))
    (hl : ∀ h, (∑' k, G k x h) = L h) :
    HasFDerivWithinAt (fun y => ∑' k, F k y) L s x := by
  let err (y : E) (k : K) := F k y - F k x - G k x (y-x)
  have hC (k) : 0 ≤ C k := by
    obtain ⟨v,hv⟩ := exists_ne (0 : E)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg k x hx v)) (norm_pos_iff.mpr hv)
  have hd : Tendsto (fun y => ∑' k, ‖y-x‖⁻¹ * ‖err y k‖) (𝓝[s] x) (𝓝 (∑' _k : K, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (hc.add hc)
    · intro k
      exact hasFDerivWithinAt_iff_tendsto.mp (hf k x hx)
    filter_upwards [self_mem_nhdsWithin] with y hy k
    have hh := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (hf k)
      (fun p hp => (G k p).opNorm_le_bound (hC k) (hg k p hp)) hx hy
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases h : y = x
    · simp [h,hC]
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h)), mul_comm, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hh (hg k x hx _))
  rw [tsum_zero] at hd
  apply hasFDerivWithinAt_iff_tendsto.mpr
  refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ hd
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h1 : Summable (fun k => G k x (y-x)) :=
    Summable.of_norm_bounded (hc.mul_right _) (fun k => hg k x hx _)
  rw [← hl, ← (ha y hy).tsum_sub (ha x hx), ← ((ha y hy).sub (ha x hx)).tsum_sub h1,tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm
    (((ha y hy).sub (ha x hx)).sub h1).norm) (by positivity)

/- A scale of spaces stable under time differentiation, products, and
Fourier multipliers of at most linear growth. -/

def Times (D : Set ℝ) : ℕ → S → Prop
  | 0,u => Rapid D u
  | n+1,u => Rapid D u ∧ ∃ du, Times D n du ∧
      ∀ k t, t ∈ D → HasDerivWithinAt (u k) (du k t) D t

lemma Times.fast (h : Times D n u) : Rapid D u := by
  cases n
  · exact h
  · exact h.1

lemma Times.down (h : Times D (n+1) u) : Times D n u := by
  induction n generalizing u with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨h,d,hd,he⟩ := h
    exact ⟨h,d,ih hd,he⟩

lemma Rapid.sub (hu : Rapid D u) (hv : Rapid D v) : Rapid D (u-v) := by
  refine ⟨fun k => (hu.1 k).sub (hv.1 k),fun n => ?_⟩
  obtain ⟨a,ha,h1⟩ := hu.2 n
  obtain ⟨c,hc,h2⟩ := hv.2 n
  exact ⟨_,add_nonneg ha hc,h1.sub h2⟩

lemma Rapid.add (hu : Rapid D u) (hv : Rapid D v) : Rapid D (u+v) := by
  refine ⟨fun k => (hu.1 k).add (hv.1 k),fun n => ?_⟩
  obtain ⟨a,ha,h1⟩ := hu.2 n
  obtain ⟨c,hc,h2⟩ := hv.2 n
  exact ⟨_,add_nonneg ha hc,h1.add h2⟩

lemma Times.sub (hu : Times D n u) (hv : Times D n v) : Times D n (u-v) := by
  induction n generalizing u v with
  | zero => exact hu.fast.sub hv.fast
  | succ n ih =>
    obtain ⟨h,d,hd,he⟩ := hu
    obtain ⟨h',e,he',hf⟩ := hv
    exact ⟨h.sub h',d-e,ih hd he',fun k t ht => (he k t ht).sub (hf k t ht)⟩

lemma Times.add (hu : Times D n u) (hv : Times D n v) : Times D n (u+v) := by
  induction n generalizing u v with
  | zero => exact hu.fast.add hv.fast
  | succ n ih =>
    obtain ⟨h,d,hd,he⟩ := hu
    obtain ⟨h',e,he',hf⟩ := hv
    exact ⟨h.add h',d+e,ih hd he',fun k t ht => (he k t ht).add (hf k t ht)⟩

lemma Times.zero : Times D n 0 := by
  have h : Rapid D 0 := ⟨fun k => continuousOn_const,fun n =>
    ⟨0, le_rfl, by intro k t _; simp⟩⟩
  induction n with
  | zero => exact h
  | succ n ih => exact ⟨h,0,ih,fun _ _ _ => hasDerivWithinAt_const _ _ _⟩

def mult (m : K → ℂ) (u : S) : S := fun k t => m k * u k t
def diff (i : J) := mult (fun k => z k i)

lemma Rapid.mult {m : K → ℂ} (hu : Rapid D u) (hm : ∀ k, ‖m k‖ ≤ 8*W k) :
    Rapid D (UniformFlow.mult m u) := by
  refine ⟨fun k => continuousOn_const.mul (hu.1 k),fun n => ?_⟩
  obtain ⟨a,ha,h⟩ := hu.2 (n+1)
  refine ⟨8*a,by positivity,fun k t ht => ?_⟩
  rw [UniformFlow.mult,norm_mul]
  have hw := posW k
  apply (mul_le_mul (hm k) (h k t ht) (norm_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm,b_shift]

lemma Times.mult {m : K → ℂ} (hu : Times D n u) (hm : ∀ k, ‖m k‖ ≤ 8*W k) :
    Times D n (UniformFlow.mult m u) := by
  induction n generalizing u with
  | zero => exact hu.fast.mult hm
  | succ n ih =>
    obtain ⟨h,d,hd,he⟩ := hu
    exact ⟨h.mult hm,UniformFlow.mult m d,ih hd,fun k t ht => (he k t ht).const_mul _⟩

lemma Times.diff (hu : Times D n u) (i : J) : Times D n (UniformFlow.diff i u) :=
  hu.mult (fun k => by rw [zn]; exact high_w k i)

def total (f : J → S) : S := fun k t => ∑ i, f i k t

lemma times_sum {f : J → S} (h : ∀ i, Times D n (f i)) : Times D n (total f) := by
  rw [show total f = f 0 + f 1 + f 2 by funext k t; simp [total,Fin.sum_univ_three]]
  exact ((h 0).add (h 1)).add (h 2)

lemma Rapid.cv (hu : Rapid D u) (hv : Rapid D v) : Rapid D (UniformFlow.cv u v) := by
  obtain ⟨_,_,ha⟩ := hu.2 6
  obtain ⟨_,_,hc⟩ := hv.2 6
  refine ⟨hu.1.cv hv.1 le_rfl ha hc,fun n => ?_⟩
  obtain ⟨a,ha,h1⟩ := hu.2 (n+6)
  obtain ⟨c,hc,h2⟩ := hv.2 (n+6)
  have h := mul_nonneg (mul_nonneg ha hc) (cost_nonneg (n+6))
  exact ⟨_,h,(h1.cv (by omega) h2).lower (by omega) h⟩

lemma times_cv (hs : Convex ℝ D) (hu : Times D n u) (hv : Times D n v) :
    Times D n (cv u v) := by
  induction n generalizing u v with
  | zero => exact hu.fast.cv hv.fast
  | succ n ih =>
    have h1 := hu.down
    have h2 := hv.down
    obtain ⟨h,d,hd,he⟩ := hu
    obtain ⟨h',e,he',hf⟩ := hv
    refine ⟨h.cv h',cv d v + cv u e,(ih hd h2).add (ih h1 he'),fun k t ht => ?_⟩
    obtain ⟨a,_,ha⟩ := h.2 6
    obtain ⟨c,_,hc⟩ := h'.2 6
    obtain ⟨p,_,hp⟩ := hd.fast.2 6
    obtain ⟨q,_,hq⟩ := he'.fast.2 6
    let g (l : K) (s : ℝ) := d l s * v (k-l) s + u l s * e (k-l) s
    apply hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
    refine series_deriv (F := fun l s => u l s * v (k-l) s)
      (G := fun l s => ContinuousLinearMap.toSpanSingleton ℝ (g l s)) hs
      ((b_sum_bound le_rfl k).1.mul_left (p*c+a*q)) ht
      (fun l s h => ((he l s h).mul (hf (k-l) s h)).hasFDerivWithinAt) ?_
      (fun _ h => cv_sum le_rfl ha hc k h) ?_
    · intro l y hy r
      rw [ContinuousLinearMap.toSpanSingleton_apply,norm_smul,mul_comm ‖r‖,add_mul]
      exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
        (add_le_add (cv_aux hp hc k l hy) (cv_aux ha hq k l hy))) (norm_nonneg _)
    intro r
    simp only [ContinuousLinearMap.toSpanSingleton_apply,Complex.real_smul,tsum_mul_left,g,Pi.add_apply,cv,
      (cv_sum le_rfl hp hc k ht).tsum_add (cv_sum le_rfl ha hq k ht)]

lemma times_press (hs : Convex ℝ D) (hu : ∀ i, Times D n (U i)) :
    Times D n (press (flux U U)) := by
  exact times_sum (f := fun i => total (fun j => mult (fun k => pm k i j) (cv (U i) (U j))))
    (fun i => times_sum fun j => (times_cv hs (hu i) (hu j)).mult
      (fun k => (pm_le k i j).trans (by linarith [oneW k])))

lemma times_rhs (hs : Convex ℝ D) (hu : ∀ i, Times D n (U i)) (i : J) :
    Times D n (rhs U i) := by
  have h1 := times_sum (f := fun j => diff j (cv (U i) (U j)))
    (fun j => (times_cv hs (hu i) (hu j)).diff j)
  have h2 := times_sum (f := fun j => diff j (diff j (U i)))
    (fun j => ((hu i).diff j).diff j)
  have e : rhs U i = (0 - total (fun j => diff j (cv (U i) (U j))) -
      diff i (press (flux U U))) + total (fun j => diff j (diff j (U i))) := by
    funext k t
    simp only [rhs,Quad,force,flux,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,zero_sub,
      total,diff,mult,← mul_assoc,← Finset.sum_mul,zz,neg_mul]
    ring
  rw [e]
  exact ((Times.zero.sub h1).sub ((times_press hs hu).diff i)).add h2

/- Synthesis of rapid Fourier series. -/

def e (i : J) : X := EuclideanSpace.single i 1
def phase (k : K) (x : X) : ℂ := ∑ i, z k i * x i
def wave (k : K) (x : X) := Complex.exp (phase k x)
def synth (u : S) (x : X) (t : ℝ) := ∑' k, u k t * wave k x

lemma wave_norm (k : K) (x : X) : ‖wave k x‖ = 1 := by
  simp [wave,Complex.norm_exp,phase,z,Complex.re_sum]

lemma wave_neg (k : K) (x : X) : conj (wave k x) = wave (-k) x := by
  simp only [wave,← Complex.exp_conj,phase,map_sum,map_mul,zneg,Complex.conj_ofReal]

lemma wave_add (k l : K) (x : X) : wave (k+l) x = wave k x * wave l x := by
  simp only [wave,phase,z,w,Pi.add_apply,Int.cast_add,mul_add,Complex.ofReal_add,
    add_mul,Finset.sum_add_distrib,Complex.exp_add]

lemma phase_e (k : K) (i : J) : phase k (e i) = z k i := by
  simp [phase,e,apply_ite]

lemma wave_per (k : K) : IsOnePeriodic (wave k) := by
  intro x i
  change wave k (x+e i) = wave k x
  have h : phase k (x+e i) = phase k x + phase k (e i) := by
    simp [phase,mul_add,Finset.sum_add_distrib]
  have hz : z k i = k i * (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold z w
    push_cast
    ring
  rw [wave,h,Complex.exp_add,phase_e,hz,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rfl

lemma synth_per (u : S) (t : ℝ) : IsOnePeriodic (fun x => synth u x t) := by
  intro x i
  simp only [synth,fun k => wave_per k x i]

lemma synth_real (hu : Symm D U) (i : J) (x : X) (ht : t ∈ D) :
    conj (synth (U i) x t) = synth (U i) x t := by
  unfold synth
  rw [Complex.conj_tsum]
  simp only [map_mul,fun k => hu i k t ht,wave_neg]
  exact (Equiv.neg K).tsum_eq (fun k => U i k t * wave k x)

lemma Rapid.summable (hu : Rapid D u) (x : X) (ht : t ∈ D) :
    Summable fun k => u k t * wave k x := by
  obtain ⟨a,_,h⟩ := hu.2 6
  exact Summable.of_norm_bounded (summable_b.mul_left a)
    (fun k => by rw [norm_mul,wave_norm,mul_one]; exact h k t ht)

lemma Rapid.diff (hu : Rapid D u) (i : J) : Rapid D (UniformFlow.diff i u) :=
  Times.diff (n := 0) hu i

abbrev ST := X × ℝ
def space (i : J) : ST →L[ℝ] ℂ := Complex.ofRealCLM.comp
  ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ X ℝ))
def tm : ST →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ X ℝ)
def slopes (g : J → ℂ) (d : ℂ) : ST →L[ℝ] ℂ := (∑ i, g i • space i) + d • tm

lemma slopes_apply (g : J → ℂ) (d : ℂ) (h : ST) :
    slopes g d h = (∑ i, g i * h.1 i) + d * h.2 := by
  simp [slopes,tm,space]

def modeSlope (u d : S) (k : K) (p : ST) :=
  slopes (fun i => diff i u k p.2 * wave k p.1) (d k p.2 * wave k p.1)

def box (D : Set ℝ) : Set ST := univ ×ˢ D

lemma mode_deriv {d : S} {p : ST} (h : HasDerivWithinAt (u k) (d k p.2) D p.2) :
    HasFDerivWithinAt (fun y : ST => u k y.2 * wave k y.1)
      (modeSlope u d k p) (box D) p := by
  let L := ∑ i, z k i • space i
  have hl (y : ST) : L y = phase k y.1 := by
    simp [L,phase,space]
  have hw : HasFDerivAt (fun y : ST => wave k y.1) (wave k p.1 • L) p := by
    simpa only [hl,wave] using (L.hasFDerivAt (x := p)).cexp
  have hd := h.hasFDerivWithinAt.comp p
    ((ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt.hasFDerivWithinAt (s := box D)) (fun _ hy => hy.2)
  convert hd.mul hw.hasFDerivWithinAt using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro y
  simp only [modeSlope,slopes_apply,diff,mult,add_apply,
    smul_apply,smul_eq_mul,hl,phase,ContinuousLinearMap.comp_apply,
    Function.comp_apply, show (ContinuousLinearMap.snd ℝ X ℝ) y = y.2 from rfl,ContinuousLinearMap.toSpanSingleton_apply,Complex.real_smul,
    Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · ring

lemma slope_bound {d : S} (hu : Bound D 7 a u) (hd : Bound D 6 c d)
    (k : K) (p : ST) (hp : p ∈ box D) (h : ST) :
    ‖modeSlope u d k p h‖ ≤ ((3*(8*a)+c)*b 6 k)*‖h‖ := by
  have hg (i : J) : ‖diff i u k p.2‖ ≤ 8*a*b 6 k := by
    rw [diff,mult,norm_mul,zn]
    have hw := posW k
    apply (mul_le_mul (high_w k i) (hu k _ hp.2) (norm_nonneg _) (by positivity)).trans
    rw [mul_mul_mul_comm,b_shift 6]
  rw [modeSlope,slopes_apply,add_mul,add_mul,mul_assoc 3,mul_assoc 3]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply norm_sum3
    intro i
    rw [norm_mul,norm_mul,wave_norm,mul_one,Complex.norm_real]
    exact mul_le_mul (hg i) ((PiLp.norm_apply_le h.1 i).trans (norm_fst_le h))
      (norm_nonneg _) ((norm_nonneg _).trans (hg i))
  rw [norm_mul,norm_mul,wave_norm,mul_one,Complex.norm_real]
  exact mul_le_mul (hd k _ hp.2) (norm_snd_le h) (norm_nonneg _)
    ((norm_nonneg _).trans (hd k _ hp.2))

def fieldSlope (u d : S) (p : ST) :=
  slopes (fun i => synth (diff i u) p.1 p.2) (synth d p.1 p.2)

lemma synth_deriv {d : S} (hs : Convex ℝ D) (hu : Rapid D u) (hd : Rapid D d)
    (he : ∀ k t, t ∈ D → HasDerivWithinAt (u k) (d k t) D t)
    (p : ST) (hp : p ∈ box D) :
    HasFDerivWithinAt (fun y : ST => synth u y.1 y.2) (fieldSlope u d p) (box D) p := by
  obtain ⟨a,_,ha⟩ := hu.2 7
  obtain ⟨c,_,hc⟩ := hd.2 6
  refine series_deriv (F := fun k y => u k y.2 * wave k y.1) (G := modeSlope u d)
    (convex_univ.prod hs) (summable_b.mul_left (3*(8*a)+c)) hp
    (fun k y hy => mode_deriv (he k y.2 hy.2)) (slope_bound ha hc)
    (fun y hy => hu.summable _ hy.2) ?_
  intro h
  have hi (i : J) (_ : i ∈ Finset.univ) :
      Summable (fun k => diff i u k p.2 * wave k p.1 * ↑(h.1 i)) :=
    ((hu.diff i).summable _ hp.2).mul_right _
  simp only [fieldSlope,modeSlope,slopes_apply,synth,
    (summable_sum hi).tsum_add ((hd.summable p.1 hp.2).mul_right (h.2 : ℂ)),
    Summable.tsum_finsetSum hi,tsum_mul_right]

open ContDiff

lemma synth_smooth (hs : Convex ℝ D) (hu : ∀ n, Times D n u) :
    ContDiffOn ℝ ∞ (fun y : ST => synth u y.1 y.2) (box D) := by
  apply contDiffOn_infty.mpr
  suffices ∀ (n : ℕ) (v : S), Times D (n+1) v →
      ContDiffOn ℝ (n : WithTop ℕ∞) (fun y : ST => synth v y.1 y.2) (box D) from
    fun n => this n u (hu _)
  intro n
  induction n with
  | zero =>
    rintro v ⟨h,d,hd,he⟩
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun p hp => (synth_deriv hs h hd.fast he p hp).continuousWithinAt
  | succ n ih =>
    intro v hv
    have hv' := hv.down
    obtain ⟨h,d,hd,he⟩ := hv
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro x hx
    refine ⟨box D, by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin,
      fun hn => False.elim (by simp at hn),fieldSlope v d,synth_deriv hs h hd.fast he,?_⟩
    unfold fieldSlope slopes
    apply ContDiffOn.add
    · apply ContDiffOn.sum
      intro i _
      exact (ih _ (hv'.diff i)).smul (contDiffOn_const (c := space i))
    exact (ih _ hd).smul (contDiffOn_const (c := tm))

lemma synth_cv (hu : Rapid D u) (hv : Rapid D v) (x : X) (ht : t ∈ D) :
    synth (cv u v) x t = synth u x t * synth v x t := by
  let E : K × K ≃ K × K := ⟨fun p => (p.2,p.1-p.2),fun p => (p.1+p.2,p.1),
    fun p => by simp,fun p => by simp⟩
  have h := (hu.summable x ht).norm
  have h' := (hv.summable x ht).norm
  have hh := (h.mul_norm h').of_norm.comp_injective E.injective
  simp only [Function.comp_def] at hh
  unfold synth
  rw [tsum_mul_tsum_of_summable_norm h h', ← E.tsum_eq, hh.tsum_prod]
  apply tsum_congr
  intro k
  rw [cv,← tsum_mul_right]
  apply tsum_congr
  intro l
  change u l t * v (k-l) t * wave k x = u l t * wave l x * (v (k-l) t * wave (k-l) x)
  rw [mul_mul_mul_comm (u l t) (wave l x),← wave_add,add_sub_cancel]

def slice (u : S) (t : ℝ) (x : X) := synth u x t
def partialX (f : X → ℂ) (i : J) (x : X) := fderiv ℝ f x (e i)

lemma spatial (hs : Convex ℝ D) (hu : Times D 1 u) (ht : t ∈ D) :
    Differentiable ℝ (slice u t) ∧ ∀ i, partialX (slice u t) i = slice (diff i u) t := by
  obtain ⟨h,d,hd,he⟩ := hu
  have hh (x : X) := (synth_deriv hs h hd.fast he (x,t) ⟨mem_univ _,ht⟩).comp_hasFDerivAt (f := fun y => (y,t)) x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x))
    (Eventually.of_forall fun _ => ⟨mem_univ _,ht⟩)
  refine ⟨fun x => (hh x).differentiableAt, fun i => ?_⟩
  funext x
  unfold partialX
  rw [show fderiv ℝ (slice u t) x = _ from (hh x).fderiv]
  change fieldSlope u d (x,t) (e i,0) = _
  simp [fieldSlope,slopes_apply,e,apply_ite,slice]

lemma temporal {d : S} (hu : Rapid (Icc 0 T) u) (hd : Rapid (Icc 0 T) d)
    (he : ∀ k t, t ∈ Icc 0 T → HasDerivWithinAt (u k) (d k t) (Icc 0 T) t)
    (x : X) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (synth u x) (synth d x t) (Ici 0) t := by
  have hh := (synth_deriv (convex_Icc _ _) hu hd he (x,t)
    ⟨mem_univ _,ht.1,ht.2.le⟩).comp_hasDerivWithinAt t
    (((hasDerivAt_const t x).prodMk (hasDerivAt_id' t)).hasDerivWithinAt (s := Icc 0 T))
    (fun _ h => ⟨mem_univ _,h⟩)
  have h1 : Icc 0 T ∈ 𝓝[Ici 0] t :=
    inter_mem_nhdsWithin _ (Iic_mem_nhds ht.2)
  apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ h1
  simpa [fieldSlope,slopes_apply,Function.comp_def] using hh

/- The equation after summing the modes. -/
def pressure (U : V) := press (flux U U)

lemma synth_total {f : J → S} (h : ∀ i, Rapid D (f i)) (x : X) (ht : t ∈ D) :
    synth (total f) x t = ∑ i, synth (f i) x t := by
  simp only [synth,total,Finset.sum_mul]
  exact Summable.tsum_finsetSum (fun i _ => (h i).summable x ht)

lemma synth_sub (h : Rapid D u) (g : Rapid D v) (x : X) (ht : t ∈ D) :
    synth (u-v) x t = synth u x t - synth v x t := by
  simp only [synth,Pi.sub_apply,sub_mul,(h.summable x ht).tsum_sub (g.summable x ht)]

lemma synth_div (h : ∀ i, Rapid D (U i)) (x : X) (ht : t ∈ D)
    (hd : ∀ k, ∑ i, z k i * U i k t = 0) :
    ∑ i, synth (diff i (U i)) x t = 0 := by
  rw [← synth_total (f := fun i => diff i (U i)) (fun i => (h i).diff i) x ht]
  simp [synth,total,diff,mult,hd]

lemma synth_prod (hs : Convex ℝ D) (hu : Times D 1 u) (hv : Times D 1 v)
    (j : J) (x : X) (ht : t ∈ D) :
    synth (diff j (cv u v)) x t =
      synth u x t * synth (diff j v) x t + synth v x t * synth (diff j u) x t := by
  have h : slice (cv u v) t = slice u t * slice v t :=
    funext fun y => synth_cv hu.fast hv.fast y ht
  have h1 := (spatial hs hu ht)
  have h2 := (spatial hs hv ht)
  change slice _ t x = slice u t x * slice (diff j v) t x + slice v t x * slice (diff j u) t x
  rw [← (spatial hs (times_cv hs hu hv) ht).2 j,← h1.2 j,← h2.2 j,h]
  simp only [partialX,((h1.1 x).hasFDerivAt.mul (h2.1 x).hasFDerivAt).fderiv,
    add_apply,smul_apply,smul_eq_mul]

lemma synth_eqn (hs : Convex ℝ D) (hu : ∀ i, Times D 1 (U i)) (x : X)
    (ht : t ∈ D) (hd : ∑ i, synth (diff i (U i)) x t = 0) (i : J) :
    synth (rhs U i) x t + ∑ j, synth (U j) x t * synth (diff j (U i)) x t =
      (∑ j, synth (diff j (diff j (U i))) x t) - synth (diff i (pressure U)) x t := by
  let F := fun j => diff j (cv (U i) (U j))
  let L := fun j => diff j (diff j (U i))
  have hf (j) : Times D 1 (F j) := (times_cv hs (hu i) (hu j)).diff j
  have hl (j) : Times D 1 (L j) := ((hu i).diff j).diff j
  have hp : Times D 1 (diff i (pressure U)) := (times_press hs hu).diff i
  have he : rhs U i = total L - total F - diff i (pressure U) := by
    funext k t
    simp only [rhs,Quad,force,flux,Pi.sub_apply,total,L,F,diff,mult,pressure,
      ← mul_assoc,← Finset.sum_mul,zz,neg_mul]
    ring
  rw [he,synth_sub ((times_sum hl).fast.sub (times_sum hf).fast) hp.fast x ht,
    synth_sub (times_sum hl).fast (times_sum hf).fast x ht,
    synth_total (fun j => (hl j).fast) x ht,synth_total (fun j => (hf j).fast) x ht]
  simp only [F,L,fun j => synth_prod hs (hu i) (hu j) j x ht,
    Finset.sum_add_distrib,← Finset.mul_sum,hd]
  ring

open InnerProductSpace

def vel (U : V) (x : X) (t : ℝ) : X :=
  WithLp.toLp 2 (fun i => (synth (U i) x t).re)
def pr (U : V) (x : X) (t : ℝ) := (synth (pressure U) x t).re

lemma trace_eq (f : X → X) (x : X) :
    divergence f x = ∑ i, (fderiv ℝ f x (e i)) i := by
  unfold divergence
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun J ℝ)]
  simp [EuclideanSpace.inner_single_left,e]

structure Flow (T : ℝ) (U : V) : Prop where
  reg : ∀ n i, Times (Icc 0 T) n (U i)
  sym : Symm (Icc 0 T) U
  div : ∀ k t, t ∈ Icc 0 T → ∑ i, z k i * U i k t = 0
  ode : ∀ i k t, t ∈ Icc 0 T → HasDerivWithinAt (U i k) (rhs U i k t) (Icc 0 T) t

namespace Flow

lemma smooth (h : Flow T U) : ContDiffOn ℝ ∞ (↿(vel U)) (box (Icc 0 T)) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  exact Complex.reCLM.contDiff.comp_contDiffOn
    (synth_smooth (convex_Icc _ _) (fun n => h.reg n i))

lemma smooth_p (h : Flow T U) : ContDiffOn ℝ ∞ (↿(pr U)) (box (Icc 0 T)) :=
  Complex.reCLM.contDiff.comp_contDiffOn (synth_smooth (convex_Icc _ _)
    (fun n => times_press (convex_Icc _ _) (h.reg n)))

lemma fixed_time (h : Flow T U) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (vel U · t) :=
  h.smooth.comp_contDiff (f := fun x => (x,t)) (by fun_prop) (fun _ => ⟨mem_univ _,ht⟩)

lemma time_has (h : Flow T U) (x : X) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (vel U x) (vel (rhs U) x t) (Ici 0) t := by
  let a (s : ℝ) := fun i => (synth (U i) x s).re
  let b := fun i => (synth (rhs U i) x t).re
  have ha : HasDerivWithinAt a b (Ici 0) t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
      (temporal (h.reg 0 i).fast (times_rhs (convex_Icc _ _) (h.reg 0) i).fast (h.ode i) x ht)
  have hh : HasDerivWithinAt (vel U x) (vel (rhs U) x t) (Ici 0) t :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)).symm.hasFDerivAt.comp_hasDerivWithinAt t ha
  exact hh

lemma time (h : Flow T U) (x : X) (ht : t ∈ Ico 0 T) :
    derivWithin (vel U x) (Ici 0) t = vel (rhs U) x t :=
  (h.time_has x ht).derivWithin (uniqueDiffOn_Ici 0 t ht.1)

lemma spatial_re (hu : Times (Icc 0 T) 1 u) (x : X) (ht : t ∈ Icc 0 T) (j : J) :
    fderiv ℝ (fun y => (synth u y t).re) x (e j) = (synth (diff j u) x t).re := by
  obtain ⟨h,he⟩ := spatial (convex_Icc _ _) hu ht
  have hh := Complex.reCLM.hasFDerivAt.comp x (h x).hasFDerivAt
  change fderiv ℝ (Complex.reCLM ∘ slice u t) x (e j) = _
  rw [hh.fderiv]
  exact congrArg Complex.re (congrFun (he j) x)

lemma first (h : Flow T U) (x : X) (ht : t ∈ Icc 0 T) (i j : J) :
    (fderiv ℝ (vel U · t) x (e j)) i = (synth (diff j (U i)) x t).re := by
  rw [← spatial_re (h.reg 1 i) x ht j]
  have hh := (EuclideanSpace.proj i).hasFDerivAt.comp x
    (((h.fixed_time ht).differentiable (by simp)) x).hasFDerivAt
  exact (congrArg (fun L : X →L[ℝ] ℝ => L (e j)) hh.fderiv).symm

lemma second (h : Flow T U) (x : X) (ht : t ∈ Icc 0 T) (i j : J) :
    (fderiv ℝ (fderiv ℝ (vel U · t)) x (e j) (e j)) i =
    (synth (diff j (diff j (U i))) x t).re := by
  rw [← spatial_re ((h.reg 1 i).diff j) x ht j]
  let v := fderiv ℝ (vel U · t)
  have hv : ContDiff ℝ ∞ v := (h.fixed_time ht).fderiv_right (by simp)
  have hh := (EuclideanSpace.proj i).hasFDerivAt.comp x
    (((hv.differentiable (by simp) x).hasFDerivAt).clm_apply (hasFDerivAt_const (e j) x))
  have e1 : (fun y => (synth (diff j (U i)) y t).re) =
      (EuclideanSpace.proj i : X →L[ℝ] ℝ) ∘ (fun y => v y (e j)) :=
    funext fun y => (h.first y ht i j).symm
  rw [e1,hh.fderiv]
  simp [v]

lemma lap (h : Flow T U) (x : X) (ht : t ∈ Icc 0 T) (i : J) :
    (Δ (vel U · t) x) i = ∑ j, (synth (diff j (diff j (U i))) x t).re := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun J ℝ)]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    EuclideanSpace.basisFun_apply,Fin.sum_univ_three,PiLp.add_apply]
  simp only [← h.second x ht i,e]

lemma grad (h : Flow T U) (x : X) (ht : t ∈ Icc 0 T) (i : J) :
    gradient (pr U · t) x i = (synth (diff i (pressure U)) x t).re := by
  have hu : Times (Icc 0 T) 1 (pressure U) := times_press (convex_Icc _ _) (h.reg 1)
  rw [← spatial_re hu x ht i]
  change _ = fderiv ℝ (pr U · t) x (e i)
  rw [← inner_gradient_left]
  rw [e,EuclideanSpace.inner_single_right,one_mul]
  rfl

lemma div_zero (h : Flow T U) (x : X) (ht : t ∈ Icc 0 T) :
    ∑ i, synth (diff i (U i)) x t = 0 :=
  synth_div (fun i => (h.reg 0 i).fast) x ht (fun k => h.div k t ht)

lemma divergence_zero (h : Flow T U) (x : X) (ht : t ∈ Icc 0 T) :
    divergence (vel U · t) x = 0 := by
  rw [trace_eq]
  simp only [fun i => h.first x ht i i]
  simpa only [Complex.re_sum,Complex.zero_re] using
    congrArg Complex.re (h.div_zero x ht)

lemma basis_sum (v : X) : ∑ i, v i • e i = v := by
  simpa only [e,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun J ℝ).sum_repr v

lemma adv (h : Flow T U) (x : X) (ht : t ∈ Icc 0 T) (i : J) :
    (fderiv ℝ (vel U · t) x (vel U x t)) i =
      ∑ j, (synth (U j) x t).re * (synth (diff j (U i)) x t).re := by
  have hh (v : X) : fderiv ℝ (vel U · t) x v =
      ∑ j, v j • fderiv ℝ (vel U · t) x (e j) := by
    simpa only [map_sum,map_smul] using
      (congrArg (fderiv ℝ (vel U · t) x) (basis_sum v)).symm
  rw [hh]
  simp only [Fin.sum_univ_three,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,h.first x ht]
  rfl

lemma pde (h : Flow T U) (x : X) (ht : t ∈ Ico 0 T) :
    derivWithin (vel U x) (Ici 0) t + fderiv ℝ (vel U · t) x (vel U x t) =
      Δ (vel U · t) x - gradient (pr U · t) x := by
  have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.le⟩
  have him (i : J) : (synth (U i) x t).im = 0 :=
    Complex.conj_eq_iff_im.mp (synth_real h.sym i x ht')
  rw [h.time x ht]
  ext i
  rw [PiLp.add_apply,PiLp.sub_apply,h.lap x ht',h.grad x ht',h.adv x ht']
  have hh := congrArg Complex.re (synth_eqn (convex_Icc _ _) (h.reg 1) x ht'
    (h.div_zero x ht') i)
  simp only [Complex.add_re,Complex.sub_re,Complex.re_sum,Complex.mul_re,him,zero_mul,sub_zero] at hh
  exact hh

end Flow

/- Smooth initial data. Passing to the unit torus permits the use of Fourier
inversion. We prove the derivative rule by translation invariance of Haar measure. -/

def wrap (x : X) : Tor := fun i => ↑(x i)

lemma wrap_quot : IsQuotientMap wrap := by
  let p := PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)
  let f : J → ℝ → UnitAddCircle := fun _ x => ↑x
  have h (i) : Function.Surjective (f i) := QuotientAddGroup.mk_surjective
  have ho (i) : IsOpenMap (f i) := QuotientAddGroup.isOpenMap_coe
  have hc : Continuous (Pi.map f) := by
    exact continuous_pi fun i => ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i))
  exact ((IsOpenMap.piMap ho (Eventually.of_forall h)).comp p.isOpenMap).isQuotientMap
    (hc.comp p.continuous) ((Function.Surjective.piMap h).comp p.surjective)

lemma wrap_add (x y : X) : wrap (x+y) = wrap x + wrap y := by
  funext i
  exact AddCircle.coe_add 1 (x i) (y i)

lemma wave_wrap (k : K) (x : X) : mFourier k (wrap x) = wave k x := by
  change (∏ i, fourier (k i) (↑(x i) : UnitAddCircle)) = _
  rw [wave,phase,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [fourier_coe_apply]
  congr 1
  unfold z w
  push_cast
  ring

structure Smooth (g : X → ℂ) : Prop where
  reg : ContDiff ℝ ∞ g
  per : IsOnePeriodic g

def descend (g : X → ℂ) (y : Tor) : ℂ := g (wrap_quot.surjective.hasRightInverse.choose y)

variable {g : X → ℂ}

lemma periodic_fibre {E : Type} {g : X → E} (hp₀ : IsOnePeriodic g) {x y : X} (he : wrap x = wrap y) : g x = g y := by
  have hp (i : J) : Function.Periodic g ((-x+y) i • e i) := by
    have hi : (↑(x i) : UnitAddCircle) = ↑(y i) := congrFun he i
    obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hi)
    have h1 : Function.Periodic g (e i) := fun a => hp₀ a i
    change Function.Periodic g ((-x i+y i) • e i)
    rw [← hm, zsmul_eq_mul,mul_one,Int.cast_smul_eq_zsmul]
    exact h1.zsmul m
  have h1 := ((hp 0).add_period (hp 1)).add_period (hp 2)
  have hh := Flow.basis_sum (-x+y)
  rw [Fin.sum_univ_three] at hh
  rw [hh] at h1
  simpa using (h1 x).symm

lemma Smooth.wrap (h : Smooth g) (x : X) : descend g (UniformFlow.wrap x) = g x :=
  periodic_fibre h.per (wrap_quot.surjective.hasRightInverse.choose_spec _)

lemma Smooth.cont (h : Smooth g) : Continuous (descend g) := by
  apply wrap_quot.continuous_iff.mpr
  rw [show descend g ∘ UniformFlow.wrap = g by exact funext h.wrap]
  exact h.reg.continuous

lemma Smooth.spaceDerivative (h : Smooth g) (i : J) : Smooth (partialX g i) := by
  refine ⟨(h.reg.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const, ?_⟩
  intro x j
  have he : (fun y => g (y + e j)) = g := funext fun y => h.per y j
  change fderiv ℝ g (x + e j) (e i) = _
  rw [← fderiv_comp_add_right,he]
  rfl

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma tor_int {E : Type} [NormedAddCommGroup E] {F : Tor → E} (h : Continuous F) : Integrable F :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma haar_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F G : Tor → E} (hc : Continuous F) (hd : Continuous G)
    (i : J) (he : ∀ x : X, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => F (wrap (x+s • e i))) (G (wrap (x+t • e i))) t) :
    ∫ y, G y = 0 := by
  let H (f : Tor → E) (s : ℝ) (y : Tor) := f (y + wrap (s • e i))
  have h1 (s) : Continuous (H F s) := hc.comp (continuous_id.add continuous_const)
  have h2 (s) : Continuous (H G s) := hd.comp (continuous_id.add continuous_const)
  let d : C(Tor,E) := ⟨G,hd⟩
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := H F) (F' := H G) (bound := fun _ => ‖d‖)
    (univ_mem : univ ∈ 𝓝 (0:ℝ))
    (Eventually.of_forall fun s => (h1 s).aestronglyMeasurable) (tor_int (h1 0))
    (h2 0).aestronglyMeasurable
    (Eventually.of_forall fun y s _ => d.norm_coe_le_norm (y + wrap (s • e i)))
    (integrable_const _) (Eventually.of_forall (fun y s _ => by
      obtain ⟨x,rfl⟩ := wrap_quot.surjective y
      simpa only [wrap_add,H] using he x s))
  have h3 (f : Tor → E) (s : ℝ) : ∫ y, H f s y = ∫ y, f y :=
    integral_add_right_eq_self f _
  have hh := h.2
  simp only [h3] at hh
  exact hh.unique (hasDerivAt_const _ _)

def coeff (g : X → ℂ) (k : K) := mFourierCoeff (descend g) k

lemma coeff_eq (g : X → ℂ) (k : K) :
    coeff g k = ∫ y, mFourier (-k) y * descend g y := rfl

lemma wave_line (x : X) (i : J) (k : K) (t : ℝ) :
    HasDerivAt (fun s : ℝ => wave k (x + s • e i)) (wave k (x+t • e i)*z k i) t := by
  have hp (s : ℝ) : phase k (x + s • e i) = phase k x + s * z k i := by
    rw [← phase_e]
    simp only [phase,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_add,
      Complex.ofReal_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm (z k _)]
  simp only [wave,hp]
  simpa using ((((hasDerivAt_id' t).ofReal_comp.mul_const (z k i)).const_add
    (phase k x)).cexp)

lemma Smooth.coeff_partial (h : Smooth g) (i : J) (k : K) :
    coeff (partialX g i) k = z k i * coeff g k := by
  let F (y : Tor) := mFourier (-k) y * descend g y
  let V (y : Tor) := mFourier (-k) y * descend (partialX g i) y
  have hf : Continuous F := (mFourier _).continuous.mul h.cont
  have hv : Continuous V := (mFourier _).continuous.mul (h.spaceDerivative i).cont
  have he : (∫ y, (V y - z k i * F y)) = 0 := by
    apply haar_deriv hf (hv.sub (continuous_const.mul hf)) i
    intro x t
    have hl : HasDerivAt (fun s : ℝ => x+s • e i) (e i) t := by
      simpa using ((hasDerivAt_id' t).smul_const (e i)).const_add x
    have hd := ((h.reg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl)
    have hz : z (-k) i = -z k i := by simp [z,w]
    simp only [Pi.sub_apply,Pi.mul_apply,F,V,wave_wrap,h.wrap,(h.spaceDerivative i).wrap]
    convert (wave_line x i (-k) t).mul hd using 1 <;> try rfl
    simp only [partialX,hz,Function.comp_apply]
    ring
  rw [integral_sub (tor_int hv) (tor_int (F := fun y => z k i * F y) (continuous_const.mul hf)),integral_const_mul,
    sub_eq_zero] at he
  exact he

lemma coeff_bdd (g : X → ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖coeff g k‖ ≤ C := by
  refine ⟨∫ y, ‖descend g y‖, integral_nonneg fun _ => norm_nonneg _,fun k => ?_⟩
  rw [coeff_eq]
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with y
  obtain ⟨x,rfl⟩ := wrap_quot.surjective y
  rw [norm_mul,wave_wrap,wave_norm,one_mul]

lemma Smooth.decay_dir (h : Smooth g) (i : J) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖z k i‖^n * ‖coeff g k‖ ≤ C := by
  induction n generalizing g with
  | zero => simpa using coeff_bdd g
  | succ n ih =>
    obtain ⟨C,hC,hc⟩ := ih (h.spaceDerivative i)
    refine ⟨C,hC,fun k => ?_⟩
    simpa only [h.coeff_partial,norm_mul,pow_succ,mul_assoc] using hc k

lemma Smooth.decay (h : Smooth g) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖coeff g k‖ ≤ C * b n k := by
  choose a ha h1 using fun i => h.decay_dir i n
  obtain ⟨c,hc,h2⟩ := coeff_bdd g
  have hn : 0 ≤ ∑ i, a i := Finset.sum_nonneg (fun i _ => ha i)
  refine ⟨2^n*(c+∑ i, a i),by positivity,fun k => ?_⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image Finset.univ (fun j => ‖k j‖)
    Finset.univ_nonempty
  have hk : ‖k‖ ≤ ‖k i‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => hm j (Finset.mem_univ j))
  have hw : W k ≤ 2 * max 1 ‖z k i‖ := by
    rw [W,zn,wt]
    have hl : ‖k i‖ ≤ 2*Real.pi*‖k i‖ := by nlinarith [norm_nonneg (k i),Real.pi_gt_three]
    linarith [le_max_left (1:ℝ) (2*Real.pi*‖k i‖),le_max_right (1:ℝ) (2*Real.pi*‖k i‖)]
  rw [b,← mul_div_assoc,mul_one,le_div_iff₀ (pow_pos (posW k) _),mul_comm]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (posW k).le hw n) (norm_nonneg _)).trans
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 1 ‖z k i‖ with hh|hh
  · rw [max_eq_right hh]
    exact (h1 i k).trans ((Finset.single_le_sum (fun j _ => ha j) hi).trans
      (le_add_of_nonneg_left hc))
  rw [max_eq_left hh,one_pow,one_mul]
  exact (h2 k).trans (le_add_of_nonneg_right hn)

lemma Smooth.recover (h : Smooth g) (x : X) : ∑' k, coeff g k * wave k x = g x := by
  let F : C(Tor,ℂ) := ⟨descend g,h.cont⟩
  obtain ⟨a,_,ha⟩ := h.decay 6
  have hh : Summable (mFourierCoeff (⇑F)) :=
    Summable.of_norm_bounded (summable_b.mul_left a) ha
  have he := (hasSum_mFourier_series_apply_of_summable hh (UniformFlow.wrap x)).tsum_eq
  simp only [smul_eq_mul,wave_wrap] at he
  exact he.trans (h.wrap x)

def component (f : X → X) (i : J) (x : X) : ℂ := f x i
def data (f : X → X) : Data := fun i => coeff (component f i)

variable {v₀ : X → X}

lemma component_smooth (h : InitialVelocityConditionPeriodic v₀) (i : J) :
    Smooth (component v₀ i) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp h.smooth),
    fun x j => ?_⟩
  rw [component,h.isOnePeriodic x j]
  rfl

lemma data_fast (h : InitialVelocityConditionPeriodic v₀) : Fast (data v₀) := by
  intro n
  choose a ha h1 using fun i => (component_smooth h i).decay n
  refine ⟨∑ i, a i, Finset.sum_nonneg fun i _ => ha i,fun i k =>
    (h1 i k).trans (mul_le_mul_of_nonneg_right ?_ (bp n k).le)⟩
  exact Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ _)

lemma data_real (v₀ : X → X) (i : J) (k : K) :
    conj (data v₀ i k) = data v₀ i (-k) := by
  rw [data,coeff_eq,coeff_eq,← integral_conj,neg_neg]
  apply integral_congr_ae
  filter_upwards with y
  simp [mFourier_neg,descend,component]

lemma data_div (h : InitialVelocityConditionPeriodic v₀) (k : K) :
    ∑ i, z k i * data v₀ i k = 0 := by
  let d := fun i => partialX (component v₀ i) i
  have hi (i : J) (x : X) : d i x = ((fderiv ℝ v₀ x (e i)) i : ℂ) := by
    let L := Complex.ofRealCLM.comp (EuclideanSpace.proj i : X →L[ℝ] ℝ)
    have hL := L.hasFDerivAt.comp x (h.smooth.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ (L ∘ v₀) x (e i) = _
    rw [hL.fderiv]
    rfl
  have hz (x : X) : ∑ i, d i x = 0 := by
    simp only [hi,← Complex.ofReal_sum,← trace_eq,h.div_free,Complex.ofReal_zero]
  have he (i : J) : z k i * data v₀ i k = coeff (d i) k :=
    ((component_smooth h i).coeff_partial i k).symm
  simp only [he,coeff_eq]
  rw [← integral_finsetSum _ (f := fun i y => mFourier (-k) y * descend (d i) y)
    (fun i _ => tor_int ((mFourier _).continuous.mul ((component_smooth h i).spaceDerivative i).cont))]
  simp only [descend,← Finset.mul_sum,hz,mul_zero,integral_zero]

lemma data_init (h : InitialVelocityConditionPeriodic v₀)
    (hi : ∀ i k, U i k 0 = data v₀ i k) (x : X) : vel U x 0 = v₀ x := by
  ext i
  change (synth (U i) x 0).re = _
  simp only [synth,hi,data,(component_smooth h i).recover,component,Complex.ofReal_re]

end UniformFlow
end

open NavierStokes Set Filter Topology MeasureTheory UnitAddTorus
open scoped Laplacian RealInnerProductSpace ComplexConjugate BigOperators
noncomputable section
namespace UniformFlow
open ProbabilityTheory

variable {B L M δ t T : ℝ} {s : Finset K} {f : K → ℂ}

abbrev gauss := gaussianReal 0 2

lemma gaussian_transform (v : ℝ) :
    charFun gauss v = (Real.exp (-v^2) : ℂ) := by
  rw [gauss,charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

def kernel (x : ℝ) : ℂ := x / 2

lemma kernel_transform (v : ℝ) :
    (∫ y : ℝ, kernel y * Complex.exp (v * (y:ℂ) * Complex.I) ∂gauss) =
      Complex.I * v * (Real.exp (-v^2) : ℂ) := by
  have hd := iteratedDeriv_charFun (μ := gauss) (t := v) (n := 1)
    (IsGaussian.memLp_id (gaussianReal 0 2) _ (by simp))
  have he := (((hasDerivAt_id' v).pow 2).neg.exp).ofReal_comp
  rw [iteratedDeriv_one, show charFun gauss = _ from funext gaussian_transform] at hd
  rw [show deriv (fun y : ℝ => (Real.exp (-y^2) : ℂ)) v = _ from he.deriv] at hd
  simp only [pow_one] at hd
  simp only [kernel, div_eq_mul_inv,mul_right_comm (↑_ : ℂ) (2⁻¹:ℂ), integral_mul_const]
  norm_num [Pi.pow_apply] at hd
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [← mul_assoc, ← hd, ← mul_assoc Complex.I, ← mul_assoc Complex.I, Complex.I_mul_I,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow]
  ring

lemma kernel_int : Integrable kernel gauss := by
  have hi : Integrable (fun y : ℝ => y) (gaussianReal 0 2) := IsGaussian.integrable_id
  exact hi.ofReal.div_const _

def Gc := 1 + ∫ x, ‖kernel x‖ ∂gauss
lemma Gpos : 0 < Gc := add_pos_of_pos_of_nonneg zero_lt_one
  (integral_nonneg fun _ => norm_nonneg _)

def Poly (s : Finset K) (f : K → ℂ) (B : ℝ) :=
  ∀ x, ‖∑ k ∈ s, f k * wave k x‖ ≤ B

lemma Poly.mono (h : Poly s f B) (hb : B ≤ L) : Poly s f L :=
  fun x => (h x).trans hb

lemma Poly.shift (h : Poly s f B) (i : J) (a : ℝ) (g : ℝ → ℂ)
    (hg : Integrable g gauss) :
    Poly s (fun k => (∫ y : ℝ, g y * Complex.exp (((a * w k i : ℝ) : ℂ) * y * Complex.I)
      ∂gauss) * f k) ((∫ y, ‖g y‖ ∂gauss) * B) := by
  intro x
  let F (k : K) (y : ℝ) := g y * (f k * wave k (x + (a*y) • e i))
  have hi (k) : Integrable (F k) gauss := by
    apply (hg.norm.mul_const ‖f k‖).mono'
    · exact hg.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable
        (by unfold wave phase; fun_prop))
    · exact Eventually.of_forall fun y => by simp [F,wave_norm]
  have iden (k : K) : ∫ y, F k y ∂gauss =
      (∫ y : ℝ, g y * Complex.exp (((a * w k i : ℝ) : ℂ) * y * Complex.I) ∂gauss) *
       f k * wave k x := by
    rw [← integral_mul_const, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    have hp : phase k (x + (a*y) • e i) = phase k x + (↑(a * w k i : ℝ) * y * Complex.I) := by
      have hh : phase k (x + (a*y) • e i) = phase k x + ↑(a*y : ℝ) * z k i := by
        rw [← phase_e]
        simp only [phase,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_add,
          Complex.ofReal_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm (z k _)]
      rw [hh,z]; push_cast; ring
    simp only [F,wave,hp,Complex.exp_add]
    ring
  simp_rw [← iden]
  rw [← integral_finsetSum s (fun k _ => hi k), ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hg.norm.mul_const _)
  filter_upwards with y
  simp only [F, ← Finset.mul_sum, norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

def damp (a : ℝ) (i : J) (k : K) : ℂ := Real.exp (-(a * w k i)^2)
def Ht (u : ℝ) (k : K) : ℂ := Real.exp (-q k * u)

lemma Poly.damp (h : Poly s f B) (a : ℝ) (i : J) :
    Poly s (fun k => UniformFlow.damp a i k * f k) B := by
  have hh := h.shift i a (fun _ => 1) (integrable_const _)
  simpa only [one_mul, ← charFun_apply_real,gaussian_transform,norm_one,
    integral_const,probReal_univ,one_smul,UniformFlow.damp] using hh

lemma Poly.slope (h : Poly s f B) (a : ℝ) (i : J) :
    Poly s (fun k => a * z k i * UniformFlow.damp a i k * f k) (Gc * B) := by
  have hh := (h.shift i a kernel kernel_int).mono
    (mul_le_mul_of_nonneg_right (show (∫ y, ‖kernel y‖ ∂gauss) ≤ Gc by unfold Gc; linarith)
      ((norm_nonneg _).trans (h 0)))
  simp_rw [kernel_transform,Complex.ofReal_mul] at hh
  convert hh using 2
  unfold z UniformFlow.damp
  ring

lemma heat_factor (a : ℝ) (k : K) :
    Ht (a^2) k = damp a 2 k * (damp a 1 k * damp a 0 k) := by
  simp only [Ht,damp,q,Fin.sum_univ_three,← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  ring

lemma Poly.heat (h : Poly s f B) (a : ℝ) :
    Poly s (fun k => Ht (a^2) k * f k) B := by
  simp only [heat_factor, mul_assoc]
  exact ((h.damp a 0).damp a 1).damp a 2

lemma Poly.grad (h : Poly s f B) (a : ℝ) (i : J) :
    Poly s (fun k => a * z k i * Ht (a^2) k * f k) (Gc * B) := by
  have hh : ∃ j l : J, ∀ k, Ht (a^2) k = UniformFlow.damp a i k *
      (UniformFlow.damp a l k * UniformFlow.damp a j k) := by
    fin_cases i
    · exact ⟨1,2,fun k => by rw [heat_factor]; change _ = UniformFlow.damp a 0 k * _; ring⟩
    · exact ⟨0,2,fun k => by rw [heat_factor]; change _ = UniformFlow.damp a 1 k * _; ring⟩
    · exact ⟨0,1,heat_factor a⟩
  obtain ⟨j,l,he⟩ := hh
  simpa only [he,mul_assoc] using ((h.damp a j).damp a l).slope a i

lemma heat_triple (a : ℝ) (k : K) :
    Ht (3*a^2) k = Ht (a^2) k ^ 3 := by
  rw [Ht,Ht,← Complex.ofReal_pow, ← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (3:ℝ) * (-q k * a^2) = -q k * (3*a^2) by ring]

lemma Poly.triple (h : Poly s f B) (a : ℝ) (i j l : J) :
    Poly s (fun k => (a:ℂ)^3 * z k i * z k j * z k l * Ht (3*a^2) k * f k)
      (Gc^3 * B) := by
  have hh := ((h.grad a l).grad a j).grad a i
  rw [show Gc ^3 * B = Gc*(Gc*(Gc*B)) by ring]
  convert hh using 2
  rw [heat_triple]
  ring

/- Pressure is the integral of a third heat derivative. Using the inverse
radius as variable makes the bound on the derivative constant. -/
lemma pressure_deriv (k : K) (i j l : J) (v : ℝ) (hv : 0 < v) (c : ℂ) :
    HasDerivAt (fun u : ℝ => Ht (3*(u⁻¹)^2) k * z k i * pm k j l * c)
    (6 * ((v⁻¹:ℝ):ℂ)^3 * z k i * z k j * z k l * Ht (3*(v⁻¹)^2) k * c) v := by
  by_cases h : q k = 0
  · have hz : z k i = 0 := by
      have hi := wr k i
      rw [r,h,Real.sqrt_zero] at hi
      exact norm_eq_zero.mp (by rw [zn]; exact le_antisymm hi (abs_nonneg _))
    simp [hz,hasDerivAt_const]
  have hq : (q k : ℂ) ≠ 0 := by exact_mod_cast h
  have hd := (((((hasDerivAt_id' v).fun_inv hv.ne').fun_pow 2).const_mul 3).const_mul
    (-q k)).exp.ofReal_comp
  convert ((hd.mul_const (z k i)).mul_const (pm k j l)).mul_const c using 1 <;> try rfl
  simp only [Ht,pm]
  push_cast
  have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp
  ring

lemma Poly.pressure (h : Poly s f B) (a : ℝ) (ha : 0 < a) (i j l : J) :
    Poly s (fun k => (a:ℂ) * Ht (3*a^2) k * z k i * pm k j l * f k) (6 * (Gc^3 * B)) := by
  intro x
  let F (v : ℝ) (k : K) := Ht (3*(v⁻¹)^2) k * z k i * pm k j l * (f k * wave k x)
  let d (v : ℝ) (k : K) := 6 * ((v⁻¹:ℝ):ℂ)^3 * z k i * z k j * z k l *
    Ht (3*(v⁻¹)^2) k * (f k * wave k x)
  have hd (v) (hv : v ∈ Ioi (0:ℝ)) : HasDerivWithinAt (fun u => ∑ k ∈ s, F u k)
      (∑ k ∈ s, d v k) (Ioi 0) v :=
    (HasDerivAt.fun_sum (fun k _ => pressure_deriv k i j l v hv (f k * wave k x))).hasDerivWithinAt
  have hb (v) (_ : v ∈ Ioi (0:ℝ)) : ‖∑ k ∈ s, d v k‖ ≤ 6 * (Gc^3*B) := by
    have hh := mul_le_mul_of_nonneg_left (h.triple v⁻¹ i j l x) (show (0:ℝ) ≤ 6 by norm_num)
    rw [show (6:ℝ) = ‖(6:ℂ)‖ by norm_num, ← norm_mul, Finset.mul_sum] at hh
    simpa only [d, mul_assoc, Complex.norm_ofNat] using hh
  have hl (k : K) : Tendsto (fun v => F v k) (𝓝[>] 0) (𝓝 0) := by
    rcases (q0 k).eq_or_lt with he|hp
    · simp [F,pm,← he]
    have h1 : Tendsto (fun v : ℝ => -q k * (3 * (v⁻¹)^2)) (𝓝[>] 0) atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hp)
        (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 3)
          ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero))
    have h2 := (Complex.continuous_ofReal.tendsto _).comp (Real.tendsto_exp_atBot.comp h1)
    simpa [F,Ht,Function.comp_def] using
      (((h2.mul_const (z k i)).mul_const (pm k j l)).mul_const (f k * wave k x))
  have hl' : Tendsto (fun v => ∑ k ∈ s, F v k) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun k _ => hl k)
  have hm (v : ℝ) (hv : v ∈ Ioi 0) := (convex_Ioi (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hv (show a⁻¹ ∈ Ioi 0 from inv_pos.mpr ha)
  have hi : ‖∑ k ∈ s, F a⁻¹ k‖ ≤ 6 * (Gc^3*B) * a⁻¹ := by
    have hh := le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x := ∑ k ∈ s, F a⁻¹ k)).sub hl').norm
      (((tendsto_const_nhds (x := a⁻¹)).sub
       (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))).norm.const_mul
       (6 * (Gc^3 * B)))
      (Eventually.mono self_mem_nhdsWithin fun v hv => hm v hv)
    simpa [Real.norm_of_nonneg (inv_pos.mpr ha).le] using hh
  have hh := mul_le_mul_of_nonneg_left hi ha.le
  rw [mul_left_comm a, mul_inv_cancel₀ ha.ne',mul_one, ← Real.norm_of_nonneg ha.le,
    ← Complex.norm_real, ← norm_mul,Finset.mul_sum] at hh
  simpa only [F,inv_inv,mul_assoc,Complex.norm_real,Real.norm_of_nonneg ha.le] using hh

def Kc := 3*Gc + 54*Gc^3
lemma Kpos : 0 < Kc := by have := Gpos; unfold Kc; positivity

lemma Poly.sum3 {g : J → K → ℂ} (h : ∀ i, Poly s (g i) B) :
    Poly s (fun k => ∑ i, g i k) (3*B) := by
  intro x
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact norm_sum3 (fun i => h i x)

lemma force_poly {P : Tensor} (a : ℝ) (ha : 0 < a)
    (h : ∀ i j, Poly s (fun k => P i j k t) B) (i : J) :
    Poly s (fun k => a * Ht (3*a^2) k * force P i k t) (Kc * B) := by
  have h1 (j : J) : Poly s (fun k => a * Ht (3*a^2) k * (z k j * P i j k t)) (Gc*B) := by
    convert (((h i j).heat a).heat a).grad a j using 2
    rw [heat_triple]
    ring
  have h2 (j l : J) : Poly s (fun k => a * Ht (3*a^2) k * (z k i * (pm k j l * P j l k t)))
      (6*(Gc^3*B)) := by simpa only [mul_assoc] using (h j l).pressure a ha i j l
  intro x
  simp only [force, press, mul_sub, mul_neg, Finset.mul_sum, sub_mul, neg_mul,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  exact (add_le_add (Poly.sum3 h1 x) (Poly.sum3 (fun j => Poly.sum3 (h2 j)) x)).trans
    (by unfold Kc; apply le_of_eq; ring)

def part (T t : ℝ) (k : K) (g : ℝ → ℂ) (u : ℝ) :=
  Ht t k * ∫ y in (0:ℝ)..(t-3*u^2), (Real.exp (q k*y) : ℂ) * g (cut T y)

lemma part_deriv {u : ℝ} {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 T))
    (hu : t-3*u^2 ∈ Icc 0 T) (k : K) :
    HasDerivAt (part T t k g)
      (-6 * (u * Ht (3*u^2) k * g (t-3*u^2))) u := by
  have h := heat_integrand (hu.1.trans hu.2) k hg
  have hd := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 (t-3*u^2))
    (h.stronglyMeasurableAtFilter volume _) h.continuousAt
  rw [cut_eq hu] at hd
  have he := (((hasDerivAt_id' u).fun_pow 2).const_mul 3).const_sub t
  have eq : Ht t k * (Real.exp (q k*(t-3*u^2)) : ℂ) = Ht (3*u^2) k := by
    rw [Ht,Ht,← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    ring
  convert (hd.scomp u he).const_mul (Ht t k) using 1 <;> try rfl
  rw [← eq,Complex.real_smul]
  push_cast
  ring

lemma poly_duhamel {P : Tensor} (ht : t ∈ Icc 0 (δ^2)) (hδ : 0 < δ)
    (hr : Ready (Icc 0 (δ^2)) (force P))
    (hp : ∀ y ∈ Icc 0 (δ^2), ∀ i j, Poly s (fun k => P i j k y) B)
    (hB : 0 ≤ B) (i : J) :
    Poly s (fun k => heat (δ^2) k (force P i k) t) (6 * Kc * δ * B) := by
  intro x
  let a := Real.sqrt (t/3)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have he : t-3*a^2 = 0 := by dsimp [a]; rw [Real.sq_sqrt (by linarith [ht.1])]; ring
  have hm : a ≤ δ := by nlinarith [ht.1,ht.2]
  let F (u : ℝ) := ∑ k ∈ s, part (δ^2) t k (force P i k) u * wave k x
  let d (u : ℝ) := ∑ k ∈ s, -6 * (u * Ht (3*u^2) k * force P i k (t-3*u^2)) * wave k x
  have mem (u) (hu : u ∈ Icc 0 a) : t-3*u^2 ∈ Icc 0 (δ^2) :=
    ⟨by nlinarith [hu.1,hu.2],by nlinarith [ht.2]⟩
  have hd (u) (hu : u ∈ Icc 0 a) : HasDerivWithinAt F (d u) (Icc 0 a) u :=
    (HasDerivAt.fun_sum fun k _ =>
      (part_deriv (hr i k) (mem u hu) k).mul_const (wave k x)).hasDerivWithinAt
  have hK := Kpos
  have hb (u) (hu : u ∈ Icc 0 a) : ‖d u‖ ≤ 6 * (Kc * B) := by
    rcases hu.1.eq_or_lt with hu0|hu0
    · subst u; simp [d]; positivity
    have hh := force_poly (P := P) u hu0 (hp _ (mem u hu)) i x
    simp only [d,mul_assoc, ← Finset.mul_sum]
    rw [norm_mul,norm_neg,Complex.norm_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [mul_assoc, ← Finset.mul_sum] using hh
  have hh := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (right_mem_Icc.mpr ha) (left_mem_Icc.mpr ha)
  have hz : F a = 0 := by simp [F,part,he]
  rw [hz,sub_zero,zero_sub,norm_neg,Real.norm_of_nonneg ha] at hh
  have heq : F 0 = ∑ k ∈ s, heat (δ^2) k (force P i k) t * wave k x := by
    simp [F,part,Ht,heat]
  rw [← heq]
  exact hh.trans ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 6*(Kc*B))).trans
    (by apply le_of_eq; ring))

variable {D : Set ℝ} {u v : S} {U Y : V} {A : Data} {P : Tensor}

/- Passing the polynomial estimates to Fourier series. -/
structure Cap (D : Set ℝ) (B : ℝ) (u : S) : Prop where
  rap : Rapid D u
  bd : ∀ t ∈ D, ∀ x, ‖synth u x t‖ ≤ B

lemma Cap.mono (hu : Cap D B u) (h : B ≤ L) : Cap D L u :=
  ⟨hu.rap,fun t ht x => (hu.bd t ht x).trans h⟩

lemma Cap.approx (hu : Cap D B u) {L : ℝ} (hl : B < L) :
    ∀ᶠ s : Finset K in atTop, ∀ t ∈ D, Poly s (fun k => u k t) L := by
  obtain ⟨a,_,ha⟩ := hu.rap.2 6
  have h := tendstoUniformlyOn_tsum (f := fun k (p : ST) => u k p.2 * wave k p.1)
    (s := box D) (summable_b.mul_left a) fun k p hp => by
      rw [norm_mul,wave_norm,mul_one]; exact ha k _ hp.2
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (L-B) (by linarith)] with s hs t ht x
  have he : dist (synth u x t) (∑ k ∈ s, u k t * wave k x) < L-B :=
    hs (x,t) ⟨mem_univ _,ht⟩
  rw [dist_comm,dist_eq_norm] at he
  exact (norm_le_norm_sub_add _ (synth u x t)).trans (by linarith [hu.bd t ht x])

lemma Cap.sub (hu : Cap D B u) (hv : Cap D L v) : Cap D (B+L) (u-v) := by
  refine ⟨hu.rap.sub hv.rap, fun t ht x => ?_⟩
  rw [synth_sub hu.rap hv.rap x ht]
  exact (norm_sub_le _ _).trans (add_le_add (hu.bd _ ht _) (hv.bd _ ht _))

lemma Cap.add (hu : Cap D B u) (hv : Cap D L v) : Cap D (B+L) (u+v) := by
  refine ⟨hu.rap.add hv.rap, fun t ht x => ?_⟩
  simp only [synth,Pi.add_apply,add_mul,(hu.rap.summable x ht).tsum_add (hv.rap.summable x ht)]
  exact (norm_add_le _ _).trans (add_le_add (hu.bd _ ht _) (hv.bd _ ht _))

lemma Cap.cv (hu : Cap D B u) (hv : Cap D L v) :
    Cap D (B*L) (UniformFlow.cv u v) := by
  refine ⟨hu.rap.cv hv.rap,fun t ht x => ?_⟩
  rw [synth_cv hu.rap hv.rap x ht,norm_mul]
  exact mul_le_mul (hu.bd _ ht _) (hv.bd _ ht _) (norm_nonneg _) ((norm_nonneg _).trans (hu.bd _ ht x))

lemma Cap.zero (D : Set ℝ) {B : ℝ} (hb : 0 ≤ B) : Cap D B 0 :=
  ⟨⟨fun _ => continuousOn_const,fun _ => ⟨0,le_rfl,by intro k t _; simp⟩⟩,
    fun _ _ _ => by simpa [synth] using hb⟩

lemma Rapid.cap (hu : Rapid D u) : ∃ B, 0 ≤ B ∧ Cap D B u := by
  obtain ⟨a,ha,h⟩ := hu.2 6
  refine ⟨∑' k, a*b 6 k,tsum_nonneg (fun k => mul_nonneg ha (bp 6 k).le),hu,fun t ht x => ?_⟩
  exact (norm_tsum_le_tsum_norm (hu.summable x ht).norm).trans
    ((hu.summable x ht).norm.tsum_le_tsum (fun k => by
      rw [norm_mul,wave_norm,mul_one];exact h k t ht) (summable_b.mul_left a))

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma Poly.coefficient (h : Poly s f B) (k : K) (hk : k ∈ s) : ‖f k‖ ≤ B := by
  classical
  let F (j : K) (x : Tor) := f j * mFourier j x * conj (mFourier k x)
  have hi (j) : Integrable (F j) := tor_int (by unfold F; fun_prop)
  have he (j) : ∫ x, F j x = f j * (if k = j then 1 else 0) := by
    simp only [F,mul_assoc,integral_const_mul]
    have ho := (orthonormal_iff_ite.mp orthonormal_mFourier) k j
    simp only [mFourierLp,ContinuousMap.inner_toLp] at ho
    rw [ho]
  have hs : (∫ x, ∑ j ∈ s, F j x) = f k := by
    rw [integral_finsetSum _ fun j _ => hi j]
    simp [he,hk]
  rw [← hs]
  have hb : ∀ᵐ x : Tor, ‖∑ j ∈ s, F j x‖ ≤ B := by
    filter_upwards with y
    obtain ⟨x,rfl⟩ := wrap_quot.surjective y
    simp only [F, ← Finset.sum_mul, norm_mul, wave_wrap, wave_norm, mul_one, Complex.norm_conj]
    exact h x
  simpa using norm_integral_le_of_norm_le_const hb

lemma Cap.coefficient (hu : Cap D B u) (k : K) (ht : t ∈ D) : ‖u k t‖ ≤ B := by
  apply le_of_forall_gt
  intro c hc
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  apply lt_of_le_of_lt _ hd'
  obtain ⟨s,hs,hk⟩ := ((hu.approx hd).and (eventually_ge_atTop ({k} : Finset K))).exists
  exact (hs t ht).coefficient k (Finset.singleton_subset_iff.mp hk)

def pump (T : ℝ) (P : Tensor) : V := fun i k => heat T k (force P i k)

lemma pump_rapid (hδ : 0 < δ) (hp : ∀ i j, Rapid (Icc 0 (δ^2)) (P i j)) (i : J) :
    Rapid (Icc 0 (δ^2)) (pump (δ^2) P i) := by
  have hr (k) : ContinuousOn (force P i k) (Icc 0 (δ^2)) :=
    (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ((hp i j).1 k)).neg.sub
    (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun l _ => continuousOn_const.mul ((hp j l).1 k)))
  refine ⟨fun k t ht => (heat_deriv k (hr k) ht).continuousAt.continuousWithinAt, fun n => ?_⟩
  choose C hC hc using fun j l => (hp j l).2 n
  let a := ∑ j, ∑ l, C j l
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hC _ _
  have hm (j l) : C j l ≤ a :=
    (Finset.single_le_sum (f := C j) (fun _ _ => hC j _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun j => ∑ l, C j l)
        (fun _ _ => Finset.sum_nonneg fun _ _ => hC _ _) (Finset.mem_univ j))
  refine ⟨δ*(12*a),by positivity,fun k t ht => ?_⟩
  have hb (y) (hy : y ∈ Icc 0 (δ^2)) : ‖force P i k y‖ ≤ r k * (12*a*b n k) := by
    rw [mul_assoc 12]
    exact force_le (fun j l => ((hc j l).mono (hm j l)) k y hy) i
  have hbk := bp n k
  rw [mul_assoc]
  exact heat_small (f := force P i k) hδ ht hb (by positivity)

lemma pump_cap (hδ : 0 < δ) (hB : 0 ≤ B)
    (hp : ∀ i j, Cap (Icc 0 (δ^2)) B (P i j)) (i : J) :
    Cap (Icc 0 (δ^2)) (6*Kc*δ*B) (pump (δ^2) P i) := by
  have hr := pump_rapid hδ (fun i j => (hp i j).rap) i
  refine ⟨hr,fun t ht x => ?_⟩
  have hreg : Ready (Icc 0 (δ^2)) (force P) := by
    intro l k
    exact (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ((hp l j).rap.1 k)).neg.sub
      (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
        continuousOn_finsetSum _ fun m _ => continuousOn_const.mul ((hp j m).rap.1 k)))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_const_nhds (x := 6*Kc*δ)).mul (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] B ≤ 𝓝 B))) ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  have hh : ∀ᶠ s : Finset K in atTop, ∀ i j, ∀ y ∈ Icc 0 (δ^2), Poly s (fun k => P i j k y) L :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hp i j).approx hL
  apply le_of_tendsto (hr.summable x ht).hasSum.norm
  filter_upwards [hh] with s hs
  exact poly_duhamel ht hδ hreg (fun y hy j l => hs j l y hy) (hB.trans (le_of_lt hL)) i x

def flat (f : K → ℂ) : S := fun k _ => f k
lemma lin_cap (hf : Cap (Icc 0 T) B (flat f)) :
    Cap (Icc 0 T) B (fun k t => Ht t k * f k) := by
  have hr : Rapid (Icc 0 T) (fun k t => Ht t k * f k) := by
    refine ⟨fun _ => Continuous.continuousOn (by unfold Ht; fun_prop),fun n => ?_⟩
    obtain ⟨a,ha,h⟩ := hf.rap.2 n
    refine ⟨a,ha,fun k t ht => ?_⟩
    change ‖Ht t k * f k‖ ≤ _
    rw [Ht,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (q0 k)) ht.1))).trans
      (h k t ht)
  refine ⟨hr,fun t ht x => ?_⟩
  apply le_of_forall_gt
  intro c hc
  obtain ⟨L,hl,hl'⟩ := exists_between hc
  apply lt_of_le_of_lt _ hl'
  apply le_of_tendsto (hr.summable x ht).hasSum.norm
  filter_upwards [hf.approx hl] with s hs
  simpa only [Real.sq_sqrt ht.1,flat] using (hs t ht).heat (Real.sqrt t) x

def jet (j : J) (n : ℕ) (u : S) : S := fun k t => (z k j)^n * u k t

@[simp] lemma jet_zero (j : J) (u : S) : jet j 0 u = u := by
  funext k t
  simp [jet]

lemma Rapid.jet (hu : Rapid D u) (j : J) (n : ℕ) : Rapid D (UniformFlow.jet j n u) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    convert ih.diff j using 1
    funext k t
    simp only [UniformFlow.jet,UniformFlow.diff,UniformFlow.mult,pow_succ',mul_assoc]

lemma Rapid.cv_sum (hu : Rapid D u) (hv : Rapid D v) (k) (ht : t ∈ D) :
    Summable fun l => u l t * v (k-l) t := by
  obtain ⟨_,_,h⟩ := hu.2 6
  obtain ⟨_,_,g⟩ := hv.2 6
  exact UniformFlow.cv_sum le_rfl h g k ht

lemma jet_cv (hu : Rapid D u) (hv : Rapid D v) (j : J) (n : ℕ) (x : X) (ht : t ∈ D) :
    synth (jet j n (cv u v)) x t =
      ∑ m ∈ Finset.range (n+1), synth (jet j m u) x t *
        synth (jet j (n-m) v) x t * (n.choose m : ℂ) := by
  let A (m : ℕ) := jet j m u
  let B (m : ℕ) := jet j (n-m) v
  have hA (m) : Rapid D (A m) := hu.jet _ _
  have hB (m) : Rapid D (B m) := hv.jet _ _
  have he (k) : jet j n (cv u v) k t =
      ∑ m ∈ Finset.range (n+1), cv (A m) (B m) k t * (n.choose m : ℂ) := by
    change z k j ^ n * (∑' l, u l t * v (k-l) t) = _
    simp only [cv, ← tsum_mul_left, ← tsum_mul_right]
    rw [← Summable.tsum_finsetSum (fun m _ => ((hA m).cv_sum (hB m) k ht).mul_right
      (n.choose m : ℂ))]
    apply tsum_congr
    intro l
    have h : z k j = z l j + z (k-l) j := by simp [z,w]; ring
    rw [h,add_pow,Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by unfold A B jet; ring
  have hs (m) : synth (jet j m u) x t * synth (jet j (n-m) v) x t =
      synth (cv (A m) (B m)) x t := (synth_cv (hA m) (hB m) _ ht).symm
  simp_rw [hs]
  simp only [synth,he,Finset.sum_mul,← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun m _ => (((hA m).cv (hB m)).summable x ht).mul_right
    (n.choose m : ℂ))]
  exact tsum_congr fun k => Finset.sum_congr rfl fun m _ => by ring

/-- Only the two outer terms in Leibniz's rule involve the highest derivative. -/
lemma cap_product {n : ℕ} {j : J} (hu : Cap D M u) (hv : Cap D M v)
    (hi : ∀ m ≤ n, Cap D B (jet j m u)) (hj : ∀ m ≤ n, Cap D B (jet j m v))
    (hu' : Cap D L (jet j (n+1) u)) (hv' : Cap D L (jet j (n+1) v))
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    Cap D (2*M*L + ∑ m ∈ Finset.range n, B*B*((n+1).choose (m+1) : ℝ))
      (jet j (n+1) (cv u v)) := by
  refine ⟨(hu.rap.cv hv.rap).jet _ _,fun t ht x => ?_⟩
  rw [jet_cv hu.rap hv.rap j _ x ht,Finset.sum_range_succ,Finset.sum_range_succ']
  simp only [jet_zero,Nat.sub_zero,Nat.sub_self,Nat.choose_zero_right,Nat.choose_self,
    Nat.cast_one,mul_one]
  have h1 : ‖synth u x t * synth (jet j (n+1) v) x t‖ ≤ M*L := by
    rw [norm_mul]
    exact mul_le_mul (hu.bd _ ht _) (hv'.bd _ ht _) (norm_nonneg _) hM
  have h2 : ‖synth (jet j (n+1) u) x t * synth v x t‖ ≤ L*M := by
    rw [norm_mul]
    exact mul_le_mul (hu'.bd _ ht _) (hv.bd _ ht _) (norm_nonneg _) hL
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) h2).trans
  apply (add_le_add (add_le_add (norm_sum_le _ _) h1) le_rfl).trans
  rw [show ∀ a : ℝ, 2*M*L+a = a+M*L+L*M by intro; ring]
  apply add_le_add_left
  apply add_le_add_left
  refine Finset.sum_le_sum fun m hm => ?_
  have hm' := Finset.mem_range.mp hm
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (mul_le_mul ((hi (m+1) (by omega)).bd _ ht _)
    ((hj _ (by omega)).bd _ ht _) (norm_nonneg _) hB) (by positivity)

def jets (j : J) (n : ℕ) (P : Tensor) : Tensor := fun i l => jet j n (P i l)

lemma jet_turn (A : Data) (T : ℝ) (U : V) (i j : J) (n : ℕ) :
    jet j n (turn A T U i) =
      (fun k t => Ht t k * (z k j ^ n * A i k)) +
      pump T (jets j n (flux U U)) i := by
  funext k t
  have he (y : ℝ) : force (jets j n (flux U U)) i k y =
      z k j ^ n * Quad U i k y := by
    simp only [force,jets,jet,Quad,press,mul_sub,mul_neg,Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [jet,turn,Lin,Ht,Pi.add_apply,pump,heat,he]
  simp_rw [mul_left_comm (↑(Real.exp (q k * _)) : ℂ) (z k j ^ n)]
  rw [intervalIntegral.integral_const_mul]
  ring

def Ball (T M : ℝ) (U : V) := ∀ i, Cap (Icc 0 T) M (U i)

def Start (T M : ℝ) (A : Data) := ∀ i, Cap (Icc 0 T) (M/2) (flat (A i))

def pic (A : Data) (T : ℝ) (n : ℕ) := (turn A T)^[n] (0 : V)
lemma pic_step (A : Data) (T : ℝ) (n : ℕ) :
    pic A T (n+1) = turn A T (pic A T n) := Function.iterate_succ_apply' _ _ _

lemma ball_turn (hA : Start (δ^2) M A) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hs : 6*Kc*δ*(2*M) ≤ 1/2) (hU : Ball (δ^2) M U) : Ball (δ^2) M (turn A (δ^2) U) := by
  intro i
  have hh := pump_cap (P := flux U U) hδ (mul_nonneg hM hM) (fun j l => (hU j).cv (hU l)) i
  exact ((lin_cap (hA i)).add hh).mono (by nlinarith only [hM,mul_le_mul_of_nonneg_right hs hM])

lemma Ball.ready (h : Ball T M U) : Ready (Icc 0 T) U := fun i => (h i).rap.1

lemma cap_flux_sub (hu : Ball T M U) (hv : Ball T M Y) (hd : Ball T L (U-Y)) (i j : J) :
    Cap (Icc 0 T) (2*M*L) ((flux U U - flux Y Y) i j) := by
  have h := ((hu i).rap.cv (hu j).rap).sub ((hv i).rap.cv (hv j).rap)
  refine ⟨h, fun t ht x => ?_⟩
  have hb := (((hd i).cv (hu j)).add ((hv i).cv (hd j))).bd t ht x
  have h1 := ((hd i).rap.cv (hu j).rap).summable x ht
  have h2 := ((hv i).rap.cv (hd j).rap).summable x ht
  have he : synth (cv ((U-Y) i) (U j) + cv (Y i) ((U-Y) j)) x t =
      synth (cv ((U-Y) i) (U j)) x t + synth (cv (Y i) ((U-Y) j)) x t := by
    simp only [synth,Pi.add_apply,add_mul,h1.tsum_add h2]
  rw [he, synth_cv (hd i).rap (hu j).rap _ ht,synth_cv (hv i).rap (hd j).rap _ ht,
    Pi.sub_apply,Pi.sub_apply,synth_sub (hu i).rap (hv i).rap _ ht,
    synth_sub (hu j).rap (hv j).rap _ ht] at hb
  change ‖synth (cv (U i) (U j) - cv (Y i) (Y j)) x t‖ ≤ _
  rw [synth_sub ((hu i).rap.cv (hu j).rap) ((hv i).rap.cv (hv j).rap) x ht,
    synth_cv (hu i).rap (hu j).rap _ ht,synth_cv (hv i).rap (hv j).rap _ ht]
  convert hb using 1
  · congr 1; ring
  · ring

lemma pump_sub {Q : Tensor} (hT : 0 ≤ T) (hp : Ready (Icc 0 T) (force P))
    (hq : Ready (Icc 0 T) (force Q)) :
    pump T P - pump T Q = pump T (P-Q) := by
  funext i k t
  simp only [Pi.sub_apply,pump,force_sub,heat_sub hT k (hp i k) (hq i k)]

lemma Ball.quad (h : Ball T M U) : Ready (Icc 0 T) (Quad U) := by
  intro i k
  have hr (j l) := ((h j).rap.cv (h l).rap).1 k
  exact (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hr i j)).neg.sub
    (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun l _ => continuousOn_const.mul (hr j l)))

lemma ball_diff (A : Data) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hs : 6*Kc*δ*(2*M) ≤ 1/2) (hU : Ball (δ^2) M U) (hY : Ball (δ^2) M Y)
    (hL : 0 ≤ L) (hd : Ball (δ^2) L (U-Y)) :
    Ball (δ^2) (L/2) (turn A (δ^2) U - turn A (δ^2) Y) := by
  have he : turn A (δ^2) U - turn A (δ^2) Y =
      pump (δ^2) (flux U U - flux Y Y) := by
    rw [← pump_sub (P := flux U U) (Q := flux Y Y) (sq_nonneg _) hU.quad hY.quad]
    funext i k t
    simp only [turn,Pi.sub_apply,pump,Quad,add_sub_add_left_eq_sub]
  rw [he]
  intro i
  exact (pump_cap hδ (by positivity : 0 ≤ 2*M*L) (cap_flux_sub hU hY hd) i).mono
    (by linarith only [mul_le_mul_of_nonneg_right hs hL])

lemma iter_jet (hA : Start (δ^2) M A) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hs : 6*Kc*δ*(2*M) ≤ 1/2)
    (hb : ∀ r, Ball (δ^2) M (pic A (δ^2) r)) (j : J) (n : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ r i m, m ≤ n →
      Cap (Icc 0 (δ^2)) B (jet j m (pic A (δ^2) r i)) := by
  induction n with
  | zero => exact ⟨M,hM,fun r i m hm => by simpa [Nat.eq_zero_of_le_zero hm] using hb r i⟩
  | succ n ih =>
    obtain ⟨B,hB,h⟩ := ih
    choose a ha h1 using fun i => ((hA i).rap.jet j (n+1)).cap
    let C := ∑ i, a i
    have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => ha i
    let E := ∑ m ∈ Finset.range n, B*B*((n+1).choose (m+1) : ℝ)
    have hE : 0 ≤ E := Finset.sum_nonneg fun m _ => by positivity
    have hK := Kpos
    let L := B+2*(C + 6*Kc*δ*E)
    have hL : 0 ≤ L := by unfold L; positivity
    have hi (r : ℕ) : ∀ i, Cap (Icc 0 (δ^2)) L (jet j (n+1) (pic A (δ^2) r i)) := by
      induction r with
      | zero =>
        intro i
        have he : jet j (n+1) (pic A (δ^2) 0 i) = 0 := by funext k t; simp [pic,jet]
        rw [he]
        exact Cap.zero _ hL
      | succ r ih' =>
        let P := jets j (n+1) (flux (pic A (δ^2) r) (pic A (δ^2) r))
        have hp (i l) : Cap (Icc 0 (δ^2)) (2*M*L+E) (P i l) :=
          cap_product (hb r i) (hb r l) (h r i) (h r l) (ih' i) (ih' l) hM hL hB
        intro i
        rw [pic_step,jet_turn]
        have ha' : Cap (Icc 0 (δ^2)) C (flat (fun k => z k j ^ (n+1) * A i k)) :=
          (h1 i).mono (Finset.single_le_sum (fun l _ => ha l) (Finset.mem_univ i))
        apply ((lin_cap ha').add (pump_cap hδ (by positivity) hp i)).mono
        have ht := mul_le_mul_of_nonneg_right hs hL
        linarith only [ht,hB,show L = B+2*(C + 6*Kc*δ*E) from rfl]
    refine ⟨L,hL,fun r i m hm => ?_⟩
    rcases hm.eq_or_lt with he|he
    · subst m; exact hi r i
    exact (h r i m (by omega)).mono (le_add_of_nonneg_right (by positivity))

lemma iter_decay (hA : Start (δ^2) M A) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hs : 6*Kc*δ*(2*M) ≤ 1/2)
    (hb : ∀ r, Ball (δ^2) M (pic A (δ^2) r)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, Size (Icc 0 (δ^2)) n C (pic A (δ^2) r) := by
  choose a ha h1 using fun j => iter_jet hA hδ hM hs hb j n
  have hn : 0 ≤ ∑ i, a i := Finset.sum_nonneg (fun i _ => ha i)
  refine ⟨2^n*(M+∑ i, a i),by positivity,fun r l k t ht => ?_⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image Finset.univ (fun j => ‖k j‖)
    Finset.univ_nonempty
  have hk : ‖k‖ ≤ ‖k i‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => hm j (Finset.mem_univ j))
  have hw : W k ≤ 2 * max 1 ‖z k i‖ := by
    rw [W,zn,wt]
    have hl : ‖k i‖ ≤ 2*Real.pi*‖k i‖ := by nlinarith [norm_nonneg (k i),Real.pi_gt_three]
    linarith [le_max_left (1:ℝ) (2*Real.pi*‖k i‖),le_max_right (1:ℝ) (2*Real.pi*‖k i‖)]
  rw [b,← mul_div_assoc,mul_one,le_div_iff₀ (pow_pos (posW k) _),mul_comm]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (posW k).le hw n) (norm_nonneg _)).trans
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 1 ‖z k i‖ with hh|hh
  · rw [max_eq_right hh,← norm_pow,← norm_mul]
    exact ((h1 i r l n le_rfl).coefficient k ht).trans
      ((Finset.single_le_sum (fun j _ => ha j) hi).trans (le_add_of_nonneg_left hM))
  rw [max_eq_left hh,one_pow,one_mul]
  exact ((hb r l).coefficient k ht).trans (le_add_of_nonneg_right hn)

lemma interpolate {a : ℝ} (hu : Size D 12 B U) (hv : Size D 12 B Y)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (h : ∀ i k t, t ∈ D → ‖(U-Y) i k t‖ ≤ a) :
    Size D 6 (Real.sqrt (a*(B+B))) (U-Y) := by
  intro i k t ht
  have h2 := ((hu i).sub (hv i)) k t ht
  have h3 : b 12 k = b 6 k ^ 2 := by unfold b; ring
  have hb := bp 6 k
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),sq ‖_‖,mul_assoc,← h3]
  exact mul_le_mul (h i k t ht) h2 (norm_nonneg _) ha

lemma fixed_point (hA : Start (δ^2) M A) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hs : 6*Kc*δ*(2*M) ≤ 1/2) (hcon : ∀ i k, conj (A i k) = A i (-k)) :
    ∃ U, Fixed A (δ^2) U ∧ Ready (Icc 0 (δ^2)) U ∧
      Symm (Icc 0 (δ^2)) U ∧ ∃ B, 0 ≤ B ∧ Size (Icc 0 (δ^2)) 6 B U := by
  let D := Icc 0 (δ^2)
  let F := pic A (δ^2)
  have step (n) : F (n+1) = turn A (δ^2) (F n) := pic_step _ _ n
  have good (n) : Ball (δ^2) M (F n) := by
    induction n with
    | zero => exact fun i => Cap.zero _ hM
    | succ n ih => rw [step]; exact ball_turn hA hδ hM hs ih
  obtain ⟨C,hC,h12⟩ := iter_decay hA hδ hM hs good 12
  have h6 (n) : Size D 6 C (F n) := fun i => (h12 n i).lower (by decide) hC
  have sym (n) : Symm D (F n) := by
    induction n with
    | zero => intro i k t _; simp [F,pic]
    | succ n ih =>
      rw [step]
      exact turn_symm hcon ih (good n).ready (h6 n)
  have inc (n) : Ball (δ^2) (M*(1/2)^n) (F (n+1) - F n) := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one,show F 0 = 0 from rfl,sub_zero]
      exact good 1
    | succ n ih =>
      rw [step n, step (n+1), show M*(1/2)^(n+1) = M*(1/2)^n/2 by ring]
      exact ball_diff A hδ hM hs (good (n+1)) (good n) (by positivity) ih
  let U : V := fun i k t => limUnder atTop (fun n => F n i k t)
  have dg (i k t) (ht : t ∈ D) (n : ℕ) :
      dist (F n i k t) (F (n+1) i k t) ≤ M*(1/2)^n := by
    rw [dist_comm,dist_eq_norm]
    exact (inc n i).coefficient k ht
  have lim (i k t) (ht : t ∈ D) : Tendsto (fun n => F n i k t) atTop (𝓝 (U i k t)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric _ _ (by norm_num) (dg i k t ht)))
  have err (n i k t) (ht : t ∈ D) : ‖(F n - U) i k t‖ ≤ 2*M*(1/2)^n := by
    have h := dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) (dg i k t ht) (lim i k t ht) n
    rw [dist_eq_norm] at h
    exact h.trans (le_of_eq (by ring))
  have small : Tendsto (fun n : ℕ => 2*M*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2*M)
  have reg : Ready D U := by
    intro i k
    have hh : TendstoUniformlyOn (fun n => F n i k) (U i k) atTop D := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [small.eventually (gt_mem_nhds hε)] with n hn t ht
      rw [dist_comm,dist_eq_norm]
      exact (err n i k t ht).trans_lt hn
    exact hh.continuousOn (Eventually.frequently (Eventually.of_forall fun n => (good n).ready i k))
  have bu : Size D 12 C U := fun i k t ht => le_of_tendsto (lim i k t ht).norm
    (Eventually.of_forall fun n => h12 n i k t ht)
  have bu6 : Size D 6 C U := fun i => (bu i).lower (by decide) hC
  refine ⟨U, ?_, reg, fun i k t ht => tendsto_nhds_unique
    (Complex.continuous_conj.continuousAt.tendsto.comp (lim i k t ht))
    ((lim i (-k) t ht).congr' (Eventually.of_forall fun n => (sym n i k t ht).symm)),
    C,hC,bu6⟩
  intro i k t ht
  let E (n : ℕ) := Real.sqrt (2*M*(1/2)^n*(C+C))
  have he : Tendsto E atTop (𝓝 0) := by simpa [E] using (small.mul_const (C+C)).sqrt
  apply tendsto_nhds_unique ((lim i k t ht).comp (tendsto_add_atTop_nat 1))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (show Tendsto (fun n => δ * (24*C*cost 6*E n * b 6 k)) atTop (𝓝 0) by
      simpa using (((he.const_mul (24*C*cost 6)).mul_const (b 6 k)).const_mul δ))
  change dist (F (n+1) i k t) _ ≤ _
  rw [step,dist_eq_norm]
  simp only [turn, add_sub_add_left_eq_sub]
  rw [heat_sub (sq_nonneg _) k ((good n).quad i k) (qreg reg bu6 i k)]
  have hb := bp 6 k
  have hc := cost_nonneg 6
  have hE : Size D 6 (E n) (F n-U) := interpolate (h12 n) bu hC (by positivity) (err n)
  exact heat_small hδ ht (fun _ hh => quad_diff (h6 n) bu6 hE i k hh)
    (by unfold E; positivity)

lemma uniform_modes (hA : Fast A) (hr : ∀ i k, conj (A i k) = A i (-k))
    (hd : ∀ k, ∑ i, z k i * A i k = 0) (h0 : Start (δ^2) M A)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hs : 6*Kc*δ*(2*M) ≤ 1/2) :
    ∃ U, Flow (δ^2) U ∧ ∀ i k, U i k 0 = A i k := by
  obtain ⟨U,hf,hu,hc,C,hC,hb⟩ := fixed_point h0 hδ hM hs hr
  refine ⟨U,⟨?_,hc,fun k _ ht => fixed_div hf hu hb hd k ht,
    fun i k _ ht => fixed_deriv hf hu hb i k ht⟩,fixed_zero hf (sq_nonneg _)⟩
  have hh := fast_solution hf hδ hA hu hb hC
  intro n
  induction n with
  | zero => exact hh
  | succ n ih => exact fun i => ⟨hh i,rhs U i,times_rhs (convex_Icc _ _) ih i,
      fun k _ ht => fixed_deriv hf hu hb i k ht⟩

/- Restart at an arbitrary time. Fix the pressure constant separately at each
time, without changing its spatial gradient. -/
lemma init_cap {u : X → X} (h : InitialVelocityConditionPeriodic u)
    (hb : ∀ x, ‖u x‖ ≤ M) (T : ℝ) : Start T (2*M) (data u) := by
  intro i
  refine ⟨⟨fun _ => continuousOn_const,fun n => ?_⟩,fun t _ x => ?_⟩
  · obtain ⟨a,ha,h1⟩ := data_fast h n
    exact ⟨a,ha,fun k _ _ => h1 i k⟩
  · simp only [synth,flat,data,(component_smooth h i).recover,component,Complex.norm_real]
    exact (PiLp.norm_apply_le (u x) i).trans ((hb x).trans (by linarith))

lemma shift_time (h : Flow T U) (x : X) (a : ℝ) (ht : t ∈ Ico a (a+T)) :
    derivWithin (fun s => vel U x (s-a)) (Ici a) t =
      derivWithin (vel U x) (Ici 0) (t-a) := by
  have hs : t-a ∈ Ico 0 T := ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  have hd := (h.time_has x hs).scomp t ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt
    (show MapsTo (fun y => y-a) (Ici a) (Ici 0) from fun y hy =>
      show 0 ≤ y-a from sub_nonneg.mpr (show a ≤ y from hy))
  simpa only [Function.comp_def,one_smul,h.time x hs] using
    hd.derivWithin (uniqueDiffOn_Ici a t ht.1)

end UniformFlow
end

open NavierStokes Set Filter Topology MeasureTheory UnitAddTorus
open scoped Laplacian RealInnerProductSpace ComplexConjugate BigOperators
noncomputable section
namespace UniformFlow
open InnerProductSpace ContDiff
local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

section

/- A bounded section is useful for domination in time. Continuity in space
comes from periodicity, and does not require continuity of the section. -/
def cube := (fun r : J → ℝ => WithLp.toLp 2 r) '' univ.pi (fun _ => Icc (0:ℝ) 1)

lemma cube_compact : IsCompact cube := by
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)).symm.continuous

def rep (y : Tor) : X :=
  WithLp.toLp 2 fun i => Int.fract (wrap_quot.surjective.hasRightInverse.choose y i)

lemma rep_mem (y : Tor) : rep y ∈ cube :=
  ⟨_,fun _ _ => ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,rfl⟩

lemma wrap_rep (y : Tor) : wrap (rep y) = y := by
  let x := wrap_quot.surjective.hasRightInverse.choose y
  have h : wrap x = y := wrap_quot.surjective.hasRightInverse.choose_spec y
  exact (show wrap (rep y) = wrap x from funext fun i => AddCircle.coe_fract (x i)).trans h

lemma per_fibre {E : Type} {g : X → E} (hg : IsOnePeriodic g) (x : X) :
    g (rep (wrap x)) = g x := by
  exact periodic_fibre hg (wrap_rep _)

lemma per_cont {g : X → ℝ} (hc : Continuous g) (hg : IsOnePeriodic g) :
    Continuous (fun y => g (rep y)) := by
  apply wrap_quot.continuous_iff.mpr
  simpa only [Function.comp_def,per_fibre hg] using hc

lemma per_df {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X → E}
    (hg : IsOnePeriodic g) : IsOnePeriodic (fderiv ℝ g) := by
  intro x j
  have he : (fun y => g (y + e j)) = g := funext fun y => hg y j
  change fderiv ℝ g (x + e j) = _
  rw [← fderiv_comp_add_right,he]

lemma line_d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X → E}
    (hg : Differentiable ℝ g) (x : X) (i : J) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (x+s • e i)) (fderiv ℝ g (x+t • e i) (e i)) t := by
  have h : HasDerivAt (fun s : ℝ => x+s • e i) (e i) t := by
    simpa using (((hasDerivAt_id' t).smul_const (e i)).const_add x)
  exact (hg _).hasFDerivAt.comp_hasDerivAt _ h

def dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : X → E) (i : J) (x : X) :=
  fderiv ℝ g x (e i)

lemma dx_sm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X → E}
    (hg : ContDiff ℝ ∞ g) (i : J) : ContDiff ℝ ∞ (dx g i) :=
  (hg.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

lemma dx_per {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X → E}
    (hg : IsOnePeriodic g) (i : J) : IsOnePeriodic (dx g i) :=
  fun x j => congrArg (fun L : X →L[ℝ] E => L (e i)) (per_df hg x j)

lemma zero_dx {g : X → ℝ} (hs : ContDiff ℝ ∞ g) (hp : IsOnePeriodic g) (i : J) :
    ∫ y, dx g i (rep y) = 0 := by
  apply haar_deriv (per_cont hs.continuous hp)
    (per_cont (dx_sm hs i).continuous (dx_per hp i)) i
  intro x t
  simp only [per_fibre hp,per_fibre (dx_per hp i)]
  exact line_d (hs.differentiable (by simp)) x i t

lemma lap_dx {g : X → X} (hs : ContDiff ℝ ∞ g) (x : X) :
    Δ g x = ∑ i, dx (dx g i) i x := by
  have hd := (hs.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).differentiable (by simp)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun J ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    EuclideanSpace.basisFun_apply,dx,e]
  unfold dx
  rw [fderiv_clm_apply (hd x) (differentiableAt_const (e i))]
  simp [e]

end

section

/- Local energy identity for the difference w. The transport term and
the pressure work are divergences because both fields are solenoidal. -/
variable {u v w : X → X} {p q : X → ℝ}

def current (u w : X → X) (p : X → ℝ) (i : J) (x : X) : ℝ :=
  2 * ⟪w x,dx w i x⟫ - u x i * ‖w x‖^2 - 2 * (w x i * p x)

lemma current_sm (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
    (i : J) : ContDiff ℝ ∞ (current u w p i) := by
  have h (f : X → X) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun x => f x i) :=
    (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp hf
  exact ((contDiff_const.mul (hw.inner ℝ (dx_sm hw i))).sub
    ((h _ hu).mul (hw.norm_sq ℝ))).sub (contDiff_const.mul ((h _ hw).mul hp))

lemma current_per (hu : IsOnePeriodic u) (hw : IsOnePeriodic w) (hp : IsOnePeriodic p)
    (i : J) : IsOnePeriodic (current u w p i) := by
  intro x j
  simp only [current,hu x j,hw x j,hp x j,dx_per hw i x j]

lemma along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X → E}
    (hg : ContDiff ℝ ∞ g) (x : X) (i : J) :
    HasDerivAt (fun s : ℝ => g (x+s • e i)) (dx g i x) 0 := by
  simpa only [zero_smul,add_zero,dx] using line_d (hg.differentiable (by simp)) x i 0

lemma current_dx (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
    (i : J) (x : X) :
    dx (current u w p i) i x =
      2*(⟪w x,dx (dx w i) i x⟫ + ‖dx w i x‖^2) -
      ((dx u i x) i * ‖w x‖^2 + u x i * (2*⟪w x, dx w i x⟫)) -
      2*((dx w i x) i * p x + w x i * dx p i x) := by
  let L := (EuclideanSpace.proj i : X →L[ℝ] ℝ)
  have h1 := L.hasFDerivAt.comp_hasDerivAt 0 (along hu x i)
  have h2 := L.hasFDerivAt.comp_hasDerivAt 0 (along hw x i)
  have ht := ((((along hw x i).inner ℝ (along (dx_sm hw i) x i)).const_mul 2).sub
    (h1.mul (along hw x i).norm_sq)).sub ((h2.mul (along hp x i)).const_mul 2)
  apply (along (current_sm hu hw hp i) x i).unique
  simp only [Function.comp_def,zero_smul,add_zero,real_inner_self_eq_norm_sq] at ht
  exact ht

def outflow (u w : X → X) (p : X → ℝ) (x : X) :=
  ∑ i, dx (current u w p i) i x

lemma outflow_integral (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
    (hu' : IsOnePeriodic u) (hw' : IsOnePeriodic w) (hp' : IsOnePeriodic p) :
    Integrable (fun y => outflow u w p (rep y)) ∧ (∫ y, outflow u w p (rep y)) = 0 := by
  have hi (i : J) : Integrable (fun y => dx (current u w p i) i (rep y)) :=
    tor_int (per_cont (dx_sm (current_sm hu hw hp i) i).continuous
      (dx_per (current_per hu' hw' hp' i) i))
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  unfold outflow
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_eq_zero fun i _ =>
    zero_dx (current_sm hu hw hp i) (current_per hu' hw' hp' i) i

lemma outflow_eq (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
    (x : X) (du : divergence u x = 0) (dw : divergence w x = 0) :
    outflow u w p x =
      2*(⟪w x,Δ w x⟫ + ∑ i, ‖dx w i x‖^2) -
      2*⟪w x,fderiv ℝ w x (u x)⟫ - 2*⟪w x,gradient p x⟫ := by
  have adv : ⟪w x,fderiv ℝ w x (u x)⟫ = ∑ i, u x i * ⟪w x,dx w i x⟫ := by
    have h := congrArg (fderiv ℝ w x) (Flow.basis_sum (u x))
    rw [← h,map_sum,inner_sum]
    simp only [map_smul,real_inner_smul_right,dx]
  have work : ⟪w x,gradient p x⟫ = ∑ i, w x i * dx p i x := by
    rw [real_inner_comm,inner_gradient_left]
    exact (by simpa only [dx,map_sum,map_smul,smul_eq_mul] using
      (congrArg (fderiv ℝ p x) (Flow.basis_sum (w x))).symm)
  have h1 : ∑ i, (dx u i x) i = 0 := (trace_eq u x).symm.trans du
  have h2 : ∑ i, (dx w i x) i = 0 := (trace_eq w x).symm.trans dw
  simp only [outflow,current_dx hu hw hp,adv,work,lap_dx hw,inner_sum,
    mul_left_comm (u x _) (2:ℝ),Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,h1,h2,zero_mul,zero_add]

end

section

variable {u v : X → X} {p q : X → ℝ}

lemma dx_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : J) :
    dx (u - v) i = dx u i - dx v i := by
  ext x
  simp only [dx,fderiv_sub (hu.differentiable (by simp) x) (hv.differentiable (by simp) x),
    sub_apply,Pi.sub_apply]

lemma lap_diff (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : X) :
    Δ (u - v) x = Δ u x - Δ v x := by
  rw [lap_dx (g := u-v) (hu.sub hv),lap_dx hu,lap_dx hv,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [dx_sub hu hv,dx_sub (dx_sm hu i) (dx_sm hv i)]
  rfl

lemma grad_diff (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (x : X) :
    gradient (p - q) x = gradient p x - gradient q x := by
  simp only [gradient,fderiv_sub (hp.differentiable (by simp) x)
    (hq.differentiable (by simp) x),map_sub]

lemma div_diff (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : X)
    (du : divergence u x = 0) (dv : divergence v x = 0) :
    divergence (u - v) x = 0 := by
  rw [trace_eq] at *
  change ∑ i, (dx (u - v) i x) i = 0
  simp only [dx_sub hu hv,Pi.sub_apply,PiLp.sub_apply,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (du.trans dv.symm)

lemma energy_point (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (x : X)
    (du : divergence u x = 0) (dv : divergence v x = 0)
    (a b : X) (ha : a + fderiv ℝ u x (u x) = Δ u x - gradient p x)
    (hb : b + fderiv ℝ v x (v x) = Δ v x - gradient q x)
    {C : ℝ} (hc : ‖fderiv ℝ v x‖ ≤ C) :
    2*⟪(u-v) x,a-b⟫ ≤ outflow u (u-v) (p-q) x + 2*C*‖(u-v) x‖^2 := by
  let w := u - v
  have eqn : a-b = Δ w x - gradient (p-q) x - fderiv ℝ w x (u x) -
      fderiv ℝ v x (w x) := by
    rw [show w = u - v from rfl,lap_diff hu hv,grad_diff hp hq,
      fderiv_sub (hu.differentiable (by simp) x) (hv.differentiable (by simp) x),
      sub_apply,Pi.sub_apply,map_sub,eq_sub_of_add_eq ha,eq_sub_of_add_eq hb]
    abel
  have key : -⟪w x,fderiv ℝ v x (w x)⟫ ≤ C * ‖w x‖^2 := by
    calc
      _ ≤ ‖⟪w x,fderiv ℝ v x (w x)⟫‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
      _ ≤ ‖w x‖ * ‖fderiv ℝ v x (w x)‖ := norm_inner_le_norm _ _
      _ ≤ ‖w x‖ * (C * ‖w x‖) := mul_le_mul_of_nonneg_left
        (((fderiv ℝ v x).le_opNorm (w x)).trans
          (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have pos : 0 ≤ ∑ i, ‖dx w i x‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [eqn,outflow_eq (w := u-v) (p := p-q) hu (hu.sub hv) (hp.sub hq) x du (div_diff hu hv x du dv)]
  simp only [inner_sub_right]
  change 2 * (⟪w x,Δ w x⟫ - ⟪w x,gradient (p-q) x⟫ - ⟪w x,fderiv ℝ w x (u x)⟫ -
    ⟪w x,fderiv ℝ v x (w x)⟫) ≤
    2 * (⟪w x,Δ w x⟫ + ∑ i, ‖dx w i x‖^2) - 2*⟪w x,fderiv ℝ w x (u x)⟫ -
    2*⟪w x,gradient (p-q) x⟫ + 2*C*‖w x‖^2
  linarith only [key,pos]

end

section

/- Integrate over space first. A bound for the derivative of the integrand is
only needed locally in the open time interval. At the two endpoints we use
continuity, so the initial time of the restarted solution is included. -/
variable {a b t : ℝ} {f : ST → ℝ}

def dt (f : ST → ℝ) (z : ST) := fderiv ℝ f z (0,1)

def avg (f : ST → ℝ) (s : ℝ) := ∫ y, f (rep y,s)

lemma at_box {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ST → E}
    {D : Set ℝ} (h : ContDiffOn ℝ ∞ g (box D)) (x : X) (ht : D ∈ 𝓝 t) :
    ContDiffAt ℝ ∞ g (x,t) :=
  h.contDiffAt (prod_mem_nhds univ_mem ht)

lemma dt_deriv (hf : ContDiffOn ℝ ∞ f (box (Icc a b))) (ht : t ∈ Ioo a b) (x : X) :
    HasDerivAt (fun s => f (x,s)) (dt f (x,t)) t :=
  ((at_box hf x (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

lemma avg_cont (hf : ContDiffOn ℝ ∞ f (box (Icc a b)))
    (hp : ∀ s ∈ Icc a b, IsOnePeriodic (fun x => f (x,s))) (ht : t ∈ Icc a b) :
    Continuous (fun y => f (rep y,t)) :=
  per_cont (hf.continuousOn.comp_continuous (f := fun x => (x,t))
    (by fun_prop) (fun _ => ⟨mem_univ _,ht⟩)) (hp _ ht)

lemma avg_on (hf : ContDiffOn ℝ ∞ f (box (Icc a b)))
    (hp : ∀ s ∈ Icc a b, IsOnePeriodic (fun x => f (x,s))) :
    ContinuousOn (avg f) (Icc a b) := by
  obtain ⟨C,hC⟩ := (cube_compact.prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
    (hf.continuousOn.mono (prod_mono (subset_univ _) (Subset.refl _)))
  refine continuousOn_of_dominated (F := fun s y => f (rep y,s)) (bound := fun _ => C)
    (fun _ ht => (avg_cont hf hp ht).aestronglyMeasurable)
    (fun _ ht => Eventually.of_forall fun y => hC _ ⟨rep_mem y,ht⟩)
    (integrable_const _) (Eventually.of_forall fun y => ?_)
  exact hf.continuousOn.comp (f := fun s => (rep y,s)) (by fun_prop)
    (fun _ ht => ⟨mem_univ _,ht⟩)

lemma avg_deriv (hf : ContDiffOn ℝ ∞ f (box (Icc a b)))
    (hp : ∀ s ∈ Icc a b, IsOnePeriodic (fun x => f (x,s))) (ht : t ∈ Ioo a b) :
    Integrable (fun y => dt f (rep y,t)) ∧ HasDerivAt (avg f) (avg (dt f) t) t := by
  have hc : ContinuousOn (dt f) (box (Ioo a b)) := by
    intro z hz
    exact (((at_box hf z.1 (Icc_mem_nhds hz.2.1 hz.2.2)).continuousAt_fderiv
      (by simp)).clm_apply continuousAt_const).continuousWithinAt
  have hd : Continuous (fun y => dt f (rep y,t)) := by
    apply per_cont (g := fun x => dt f (x,t)) (hc.comp_continuous (f := fun x => (x,t))
      (by fun_prop) (fun _ => ⟨mem_univ _,ht⟩))
    intro x i
    dsimp only
    rw [← (dt_deriv hf ht _).deriv,← (dt_deriv hf ht _).deriv]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact hp _ hs x i
  obtain ⟨l,hl,hl'⟩ := exists_between ht.1
  obtain ⟨r,hr,hr'⟩ := exists_between ht.2
  have sub : Icc l r ⊆ Ioo a b := fun _ hs => ⟨hl.trans_le hs.1,hs.2.trans_lt hr'⟩
  obtain ⟨C,hC⟩ := (cube_compact.prod (isCompact_Icc (a := l) (b := r))).exists_bound_of_continuousOn
    (hc.mono (prod_mono (subset_univ _) sub))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => f (rep y,s)) (F' := fun s y => dt f (rep y,s)) (bound := fun _ => C)
    (Icc_mem_nhds hl' hr) ?_ (tor_int (avg_cont hf hp (Ioo_subset_Icc_self ht)))
    hd.aestronglyMeasurable (Eventually.of_forall fun y _ hs => hC _ ⟨rep_mem y,hs⟩)
    (integrable_const _) (Eventually.of_forall fun y _ hs => dt_deriv hf (sub hs) (rep y))
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact (avg_cont hf hp hs).aestronglyMeasurable

lemma decay_zero {g : ℝ → ℝ} (C : ℝ) (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (ha : g a = 0) (hb : 0 ≤ g b)
    (h : ∀ s ∈ Ioo a b, ∃ d, HasDerivAt g d s ∧ d ≤ C*g s) : g b = 0 := by
  let F (s : ℝ) := Real.exp (-(C*s)) * g s
  have hd (s : ℝ) (hs : s ∈ interior (Icc a b)) :
      DifferentiableAt ℝ F s ∧ deriv F s ≤ 0 := by
    rw [interior_Icc] at hs
    obtain ⟨d,hd,hle⟩ := h _ hs
    have he := (((hasDerivAt_id' s).const_mul C).neg.exp).mul hd
    refine ⟨he.differentiableAt,?_⟩
    have eqd : deriv F s = Real.exp (-(C*s)) * -(C*1) * g s + Real.exp (-(C*s)) * d :=
      he.deriv
    rw [eqd]
    nlinarith only [mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(C*s))).le]
  have hm := antitoneOn_of_deriv_nonpos (f := F) (convex_Icc a b)
    (ContinuousOn.mul (by fun_prop) hc)
    (fun s hs => (hd s hs).1.differentiableWithinAt) (fun s hs => (hd s hs).2)
  have hh := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [F,ha,mul_zero] at hh
  exact le_antisymm (nonpos_of_mul_nonpos_right hh (Real.exp_pos _)) hb

lemma energy_zero (C : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ ∞ f (box (Icc a b)))
    (hp : ∀ s ∈ Icc a b, IsOnePeriodic (fun x => f (x,s)))
    (hi : ∀ x, f (x,a) = 0) (hn : ∀ x, 0 ≤ f (x,b))
    (h : ∀ s ∈ Ioo a b, ∃ G : Tor → ℝ, Integrable G ∧ (∫ y, G y) = 0 ∧
      ∀ y, dt f (rep y,s) ≤ G y + C * f (rep y,s)) (x : X) : f (x,b) = 0 := by
  have hz : avg f b = 0 := by
    refine decay_zero C hab (avg_on hf hp) (by simp [avg,hi])
      (integral_nonneg fun _ => hn _) fun s hs => ?_
    obtain ⟨G,hG,hz,hle⟩ := h _ hs
    obtain ⟨h1,h2⟩ := avg_deriv hf hp hs
    refine ⟨_,h2,?_⟩
    have h3 := (tor_int (avg_cont hf hp (Ioo_subset_Icc_self hs))).const_mul C
    have hm := integral_mono h1 (hG.add h3) hle
    simp only [Pi.add_apply] at hm
    rw [integral_add hG h3,hz,zero_add,integral_const_mul] at hm
    exact hm
  have cont := avg_cont hf hp (right_mem_Icc.mpr hab)
  have ae := (integral_eq_zero_iff_of_nonneg (fun _ => hn _) (tor_int cont)).mp hz
  have hh := congrFun (Measure.eq_of_ae_eq ae cont continuous_const) (wrap x)
  exact (per_fibre (hp b (right_mem_Icc.mpr hab)) x).symm.trans hh

end

section

/- Solutions on half-open intervals; the derivative at the left endpoint
is always taken from the right. -/
abbrev FieldV := X → ℝ → X
abbrev FieldP := X → ℝ → ℝ

structure Slab (a T : ℝ) (v : FieldV) (p : FieldP) : Prop where
  eqn : ∀ x, ∀ t ∈ Ico a T, derivWithin (v x) (Ici a) t + fderiv ℝ (v · t) x (v x t) =
    Δ (v · t) x - gradient (p · t) x
  div : ∀ x, ∀ t ∈ Ico a T, divergence (v · t) x = 0
  reg : ContDiffOn ℝ ∞ (↿v) (box (Ico a T))
  regp : ContDiffOn ℝ ∞ (↿p) (box (Ico a T))
  per : ∀ t ∈ Ico a T, IsOnePeriodic (v · t)
  perp : ∀ t ∈ Ico a T, IsOnePeriodic (p · t)

variable {a b T S' t : ℝ} {u v : FieldV} {p q : FieldP}

lemma Slab.sm (h : Slab a T v p) (ht : t ∈ Ico a T) : ContDiff ℝ ∞ (v · t) :=
  h.reg.comp_contDiff (f := fun x => (x,t)) (by fun_prop) (fun _ => ⟨mem_univ _,ht⟩)

lemma Slab.smp (h : Slab a T v p) (ht : t ∈ Ico a T) : ContDiff ℝ ∞ (p · t) :=
  h.regp.comp_contDiff (f := fun x => (x,t)) (by fun_prop) (fun _ => ⟨mem_univ _,ht⟩)

lemma Slab.data (h : Slab a T v p) (ht : t ∈ Ico a T) :
    InitialVelocityConditionPeriodic (v · t) where
  div_free x := h.div x _ ht
  smooth := h.sm ht
  isOnePeriodic := h.per _ ht

lemma Slab.ode (h : Slab a T v p) (ht : t ∈ Ioo a T) (x : X) :
    deriv (v x) t + fderiv ℝ (v · t) x (v x t) = Δ (v · t) x - gradient (p · t) x := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)]
  exact h.eqn x t (Ioo_subset_Ico_self ht)

lemma Slab.der (h : Slab a T v p) (ht : t ∈ Ioo a T) (x : X) :
    HasDerivAt (v x) (deriv (v x) t) t := by
  have hc := at_box h.reg x (Ico_mem_nhds ht.1 ht.2)
  have hd : DifferentiableAt ℝ (v x) t :=
    (hc.differentiableAt (by simp)).comp t
      (show DifferentiableAt ℝ (fun s => (x,s)) t by fun_prop)
  exact hd.hasDerivAt

/- The derivative within the slab is continuous all the way to time zero.
Its restriction to spatial directions is the ordinary spatial derivative. -/
lemma Slab.local_bound (h : Slab 0 T v p) (ha : 0 ≤ a) (hb : b < T) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ y, ‖fderiv ℝ (v · t) (rep y)‖ ≤ C := by
  let L := ContinuousLinearMap.inl ℝ X ℝ
  let D (z : ST) := (fderivWithin ℝ (↿v) (box (Ico 0 T)) z).comp L
  have hs {s : ℝ} (ht : s ∈ Icc a b) : s ∈ Ico 0 T :=
    ⟨ha.trans ht.1,ht.2.trans_lt hb⟩
  have hu : UniqueDiffOn ℝ (box (Ico 0 T)) := uniqueDiffOn_univ.prod (uniqueDiffOn_Ico _ _)
  have hd : ContinuousOn D (cube ×ˢ Icc a b) :=
    ((h.reg.continuousOn_fderivWithin hu (by simp)).clm_comp
      (continuousOn_const (c := L))).mono fun _ hz => ⟨mem_univ _,hs hz.2⟩
  obtain ⟨C,hC⟩ := (cube_compact.prod isCompact_Icc).exists_bound_of_continuousOn hd
  refine ⟨C,fun s ht y => ?_⟩
  have hi : HasFDerivAt (fun x : X => (x,s)) L (rep y) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hv := (h.reg.differentiableOn (by simp) (rep y,s) ⟨mem_univ _,hs ht⟩).hasFDerivWithinAt
  have he : fderiv ℝ (v · s) (rep y) = D (rep y,s) :=
    (hv.comp_hasFDerivAt (f := fun x => (x,s)) (rep y) hi
      (Eventually.of_forall fun _ => ⟨mem_univ _,hs ht⟩)).fderiv
  rw [he]
  exact hC _ ⟨rep_mem y,ht⟩

lemma restart (M : ℝ) (hM : 0 < M) :
    ∃ L > (0:ℝ), ∀ (a : ℝ) (f : X → X), InitialVelocityConditionPeriodic f →
      (∀ x, ‖f x‖ ≤ M) → ∃ v p, Slab a (a+L) v p ∧ ∀ x, v x a = f x := by
  have hK := Kpos
  let δ := 1 / (2*(6*Kc*(2*(2*M))))
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : 6*Kc*δ*(2*(2*M)) ≤ 1/2 := by
    apply le_of_eq
    unfold δ
    field_simp
  refine ⟨δ^2,by positivity,fun a f hf hb => ?_⟩
  obtain ⟨U,h,hi⟩ := uniform_modes (data_fast hf) (data_real f) (data_div hf)
    (init_cap hf hb (δ^2)) hδ (by positivity) hsmall
  have ht (t) (h₁ : t ∈ Ico a (a+δ^2)) : t-a ∈ Ico 0 (δ^2) :=
    ⟨sub_nonneg.mpr h₁.1,by linarith [h₁.2]⟩
  have hc (t) (h₁ : t ∈ Ico a (a+δ^2)) : t-a ∈ Icc 0 (δ^2) := Ico_subset_Icc_self (ht t h₁)
  refine ⟨fun x t => vel U x (t-a),fun x t => pr U x (t-a),⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x t h₁
    rw [shift_time h x a h₁]
    exact h.pde x (ht _ h₁)
  · exact fun x t h₁ => h.divergence_zero x (hc t h₁)
  · exact h.smooth.comp (f := fun y : ST => (y.1,y.2-a)) (by fun_prop)
      (fun y hy => ⟨mem_univ _,hc y.2 hy.2⟩)
  · exact h.smooth_p.comp (f := fun y : ST => (y.1,y.2-a)) (by fun_prop)
      (fun y hy => ⟨mem_univ _,hc y.2 hy.2⟩)
  · intro t _ x j
    ext i
    exact congrArg Complex.re (synth_per (U i) (t-a) x j)
  · intro t _ x j
    exact congrArg Complex.re (synth_per (pressure U) (t-a) x j)
  · intro x
    change vel U x (a-a) = f x
    rw [sub_self]
    exact data_init hf hi x

end

section

variable {a b T S' : ℝ} {u v : FieldV} {p q : FieldP}

/- On [a,b] the spatial derivative of the old solution v is bounded.
No bound uniform in b as b approaches T is required here. -/
lemma velocity_agree (ha : 0 ≤ a) (hT : T ≤ S')
    (hu : Slab a S' u p) (hv : Slab 0 T v q) (hi : ∀ x, u x a = v x a)
    (hb : b ∈ Ico a T) (x : X) : u x b = v x b := by
  have hs (s : ℝ) (h : s ∈ Icc a b) : s ∈ Ico a S' :=
    ⟨h.1,(h.2.trans_lt hb.2).trans_le hT⟩
  have ht (s : ℝ) (h : s ∈ Icc a b) : s ∈ Ico 0 T :=
    ⟨ha.trans h.1,h.2.trans_lt hb.2⟩
  let f (z : ST) := ‖u z.1 z.2 - v z.1 z.2‖^2
  have hf : ContDiffOn ℝ ∞ f (box (Icc a b)) :=
    ((hu.reg.mono (fun z hz => ⟨hz.1,hs z.2 hz.2⟩)).sub
      (hv.reg.mono (fun z hz => ⟨hz.1,ht z.2 hz.2⟩))).norm_sq ℝ
  have hp : ∀ s ∈ Icc a b, IsOnePeriodic (fun y => f (y,s)) := by
    intro s h y i
    simp only [f,hu.per s (hs _ h) y i,hv.per s (ht _ h) y i]
  obtain ⟨C,hC⟩ := hv.local_bound ha hb.2
  suffices f (x,b) = 0 by simpa [f,sub_eq_zero] using this
  apply energy_zero (2*C) hb.1 hf hp (fun y => by simp [f,hi]) (fun _ => sq_nonneg _)
  intro s h
  have sc := Ioo_subset_Icc_self h
  have h₁ := hs _ sc
  have h₂ := ht _ sc
  have h₃ : s ∈ Ioo a S' := ⟨h.1,h₁.2⟩
  have h₄ : s ∈ Ioo 0 T := ⟨ha.trans_lt h.1,h₂.2⟩
  let w : X → X := (u · s) - (v · s)
  let P : X → ℝ := (p · s) - (q · s)
  have hw : IsOnePeriodic w := fun z i =>
    congrArg₂ (· - ·) (hu.per s h₁ z i) (hv.per s h₂ z i)
  have hP : IsOnePeriodic P := fun z i =>
    congrArg₂ (· - ·) (hu.perp s h₁ z i) (hv.perp s h₂ z i)
  have hG := outflow_integral (w := w) (p := P) (hu.sm h₁)
    ((hu.sm h₁).sub (hv.sm h₂)) ((hu.smp h₁).sub (hv.smp h₂)) (hu.per s h₁) hw hP
  refine ⟨_,hG.1,hG.2,fun y => ?_⟩
  have hD := ((hu.der h₃ (rep y)).sub (hv.der h₄ (rep y))).norm_sq
  rw [(dt_deriv hf h (rep y)).unique hD]
  exact energy_point (hu.sm h₁) (hv.sm h₂) (hu.smp h₁) (hv.smp h₂) (rep y)
    (hu.div _ s h₁) (hv.div _ s h₂) _ _ (hu.ode h₃ _) (hv.ode h₄ _) (hC s sc y)

def gauge (p : FieldP) (x : X) (t : ℝ) := p x t - p 0 t

lemma pressure_agree (ha : 0 ≤ a) (hT : T ≤ S')
    (hu : Slab a S' u p) (hv : Slab 0 T v q) (hi : ∀ x, u x a = v x a)
    (hb : b ∈ Ico a T) (x : X) : gauge p x b = gauge q x b := by
  have h₁ : b ∈ Ico a S' := ⟨hb.1,hb.2.trans_le hT⟩
  have h₂ : b ∈ Ico 0 T := ⟨ha.trans hb.1,hb.2⟩
  have hvel : ∀ {r : ℝ}, r ∈ Ico a T → ∀ z, u z r = v z r :=
    fun h => velocity_agree ha hT hu hv hi h
  have he : (u · b) = (v · b) := funext (hvel hb)
  have hgrad (y : X) : gradient (p · b) y = gradient (q · b) y := by
    have hn : u y =ᶠ[𝓝[Ici a] b] v y := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hb.2)] with s hs hst
      exact hvel ⟨hs,hst⟩ y
    have hdt : derivWithin (v y) (Ici a) b = derivWithin (v y) (Ici 0) b := by
      rcases ha.eq_or_lt with h | h
      · rw [h]
      · have hm : b ∈ Ioo 0 T := ⟨h.trans_le hb.1,hb.2⟩
        rw [derivWithin_of_mem_nhds (Ici_mem_nhds hm.1)]
        exact (hv.der hm y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici a b hb.1)
    have hu' := hu.eqn y b h₁
    rw [hn.derivWithin_eq (hvel hb y),hdt,he,hvel hb y,hv.eqn y b h₂] at hu'
    exact (sub_right_inj.mp hu').symm
  have hd := (hu.smp h₁).differentiable (by simp)
  have hd' := (hv.smp h₂).differentiable (by simp)
  have hzero (y : X) : fderiv ℝ ((p · b) - (q · b)) y = 0 := by
    rw [fderiv_sub (hd y) (hd' y),sub_eq_zero]
    apply ContinuousLinearMap.ext
    intro z
    rw [← inner_gradient_left,← inner_gradient_left,hgrad y]
  have heq := is_const_of_fderiv_eq_zero (hd.sub hd') hzero x 0
  change p x b - q x b = p 0 b - q 0 b at heq
  unfold gauge
  linarith only [heq]

end

/- The two representatives agree on an open overlap. We can therefore
use the old solution until T and the new one from T onwards. -/
variable {a T B S' : ℝ} {u v : FieldV} {p q : FieldP}

lemma Slab.normalized (h : Slab a T v p) : Slab a T v (gauge p) := by
  refine ⟨?_,h.div,h.reg,?_,h.per,?_⟩
  · intro x t ht
    have hg : gradient (gauge p · t) x = gradient (p · t) x := by
      simp only [gauge,gradient,fderiv_sub_const]
    rw [hg]
    exact h.eqn x t ht
  · exact h.regp.sub (h.regp.comp (f := fun y : ST => (0,y.2)) (by fun_prop)
      (fun _ hy => ⟨mem_univ _,hy.2⟩))
  · intro t ht x i
    simp only [gauge,h.perp t ht x i]

def splice {E : Type} (T : ℝ) (f g : X → ℝ → E) (x : X) (s : ℝ) :=
  if s < T then f x s else g x s

lemma splice_right {E : Type} {f g : X → ℝ → E}
    (h : ∀ {s}, s ∈ Ioo a T → ∀ x, g x s = f x s)
    {s : ℝ} (hs : a < s) (x : X) : splice T f g x s = g x s := by
  by_cases he : s < T
  · exact (if_pos he).trans (h ⟨hs,he⟩ x).symm
  · exact if_neg he

lemma splice_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → ℝ → E} (ha : a < T) (hB : B ≤ S')
    (hf : ContDiffOn ℝ ∞ (↿f) (box (Ico 0 T)))
    (hg : ContDiffOn ℝ ∞ (↿g) (box (Ico a S')))
    (h : ∀ {s}, s ∈ Ioo a T → ∀ x, g x s = f x s) :
    ContDiffOn ℝ ∞ (↿(splice T f g)) (box (Ico 0 B)) := by
  rintro ⟨x,t⟩ ⟨_,ht⟩
  by_cases he : t < T
  · have hn : {z : ST | z.2 < T} ∈ 𝓝[box (Ico 0 B)] (x,t) :=
      nhdsWithin_le_nhds (continuousAt_snd (Iio_mem_nhds he))
    have hc := hf (x,t) ⟨mem_univ _,ht.1,he⟩
    have hm : box (Ico 0 T) ∈ 𝓝[box (Ico 0 B)] (x,t) := by
      filter_upwards [self_mem_nhdsWithin,hn] with z hz hzt
      exact ⟨hz.1,hz.2.1,hzt⟩
    refine (hc.mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq ?_ (if_pos he)
    filter_upwards [hn] with z hz
    exact if_pos hz
  · have hat := ha.trans_le (le_of_not_gt he)
    have hn : {z : ST | a < z.2} ∈ 𝓝[box (Ico 0 B)] (x,t) :=
      nhdsWithin_le_nhds (continuousAt_snd (Ioi_mem_nhds hat))
    have hc := (at_box hg x (Ico_mem_nhds hat (ht.2.trans_le hB))).contDiffWithinAt
      (s := box (Ico 0 B))
    refine hc.congr_of_eventuallyEq ?_ (if_neg he)
    filter_upwards [hn] with z hz
    exact splice_right h hz z.1

lemma splice_slab (ha : 0 < a) (haT : a < T) (hB : B ≤ S')
    (hv : Slab 0 T v q) (hu : Slab a S' u p)
    (h : ∀ {s}, s ∈ Ioo a T → ∀ x, u x s = v x s)
    (hp : ∀ {s}, s ∈ Ioo a T → ∀ x, p x s = q x s) :
    Slab 0 B (splice T v u) (splice T q p) := by
  have left {E : Type} (f g : X → ℝ → E) {t : ℝ} (ht : t < T) :
      (splice T f g · t) = (f · t) := funext fun _ => if_pos ht
  have right {E : Type} (f g : X → ℝ → E) {t : ℝ} (ht : ¬t < T) :
      (splice T f g · t) = (g · t) := funext fun _ => if_neg ht
  have hmem {t : ℝ} (ht : t ∈ Ico 0 B) (he : ¬t < T) : t ∈ Ioo a S' :=
    ⟨haT.trans_le (le_of_not_gt he),ht.2.trans_le hB⟩
  refine ⟨?_,?_,splice_smooth haT hB hv.reg hu.reg h,
    splice_smooth haT hB hv.regp hu.regp hp,?_,?_⟩
  · intro x t ht
    by_cases he : t < T
    · have hn : splice T v u x =ᶠ[𝓝 t] v x := by
        filter_upwards [Iio_mem_nhds he] with s hs
        exact if_pos hs
      rw [(hn.filter_mono nhdsWithin_le_nhds).derivWithin_eq hn.eq_of_nhds,
        left v u he,left q p he,hn.eq_of_nhds]
      exact hv.eqn x t ⟨ht.1,he⟩
    · have hm := hmem ht he
      have hn : splice T v u x =ᶠ[𝓝 t] u x := by
        filter_upwards [Ioi_mem_nhds hm.1] with s hs
        exact splice_right h hs x
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds (ha.trans hm.1)),hn.deriv_eq,
        right v u he,right q p he,hn.eq_of_nhds]
      exact hu.ode hm x
  · intro x t ht
    by_cases he : t < T
    · rw [left v u he]
      exact hv.div x t ⟨ht.1,he⟩
    · rw [right v u he]
      exact hu.div x t (Ioo_subset_Ico_self (hmem ht he))
  · intro t ht
    by_cases he : t < T
    · rw [left v u he]
      exact hv.per t ⟨ht.1,he⟩
    · rw [right v u he]
      exact hu.per t (Ioo_subset_Ico_self (hmem ht he))
  · intro t ht
    by_cases he : t < T
    · rw [left q p he]
      exact hv.perp t ⟨ht.1,he⟩
    · rw [right q p he]
      exact hu.perp t (Ioo_subset_Ico_self (hmem ht he))

/- A lifespan is an endpoint of a half-open interval starting at zero.
There is no condition on a representative after that endpoint. -/
def lifespans (f : X → X) : Set ℝ :=
  {T | 0 < T ∧ ∃ v p, Slab 0 T v p ∧ ∀ x, v x 0 = f x}

variable {f : X → X}

lemma first_lifespan (hf : InitialVelocityConditionPeriodic f) :
    (lifespans f).Nonempty := by
  obtain ⟨C,hC⟩ := cube_compact.exists_bound_of_continuousOn hf.smooth.continuous.continuousOn
  obtain ⟨L,hL,start⟩ := restart (max 1 C) (zero_lt_one.trans_le (le_max_left _ _))
  have hb (x : X) : ‖f x‖ ≤ max 1 C := by
    rw [← per_fibre hf.isOnePeriodic x]
    exact (hC _ (rep_mem _)).trans (le_max_right _ _)
  exact ⟨0+L,by simpa using hL,start 0 f hf hb⟩

/- Choose the restart point sufficiently close to T that the new interval
extends past T. Its length depends only on the assumed velocity bound. -/
lemma longer_lifespan (hT : 0 < T) (old : Slab 0 T v q) (hf : ∀ x, v x 0 = f x)
    (M : ℝ) (hb : ∀ x, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M) :
    ∃ B ∈ lifespans f, T < B := by
  obtain ⟨L,hL,start⟩ := restart (max 1 M) (zero_lt_one.trans_le (le_max_left _ _))
  let a := max (T/2) (T-L/2)
  have ha : 0 < a := lt_of_lt_of_le (by positivity : 0 < T/2) (le_max_left _ _)
  have haT : a < T := max_lt (by linarith) (by linarith)
  have hS : T < a+L := by linarith [show T-L/2 ≤ a from le_max_right _ _]
  have ht : a ∈ Ico 0 T := ⟨ha.le,haT⟩
  obtain ⟨u,p,new,hi⟩ := start a (v · a) (old.data ht)
    (fun x => (hb x a ht).trans (le_max_right _ _))
  have joined := splice_slab ha haT le_rfl old.normalized new.normalized
    (fun h => velocity_agree ha.le hS.le new old hi (Ioo_subset_Ico_self h))
    (fun h => pressure_agree ha.le hS.le new old hi (Ioo_subset_Ico_self h))
  exact ⟨a+L,⟨hT.trans hS,_,_,joined,fun x => (if_pos hT).trans (hf x)⟩,hS⟩

/- Restricting the time derivative to the right half-line lets us transport
the equation at t = 0 as well as in the interior. -/
lemma Slab.congr (h : Slab 0 T v q)
    (he : ∀ t ∈ Ico 0 T, ∀ x, u x t = v x t ∧ p x t = q x t) : Slab 0 T u p := by
  have hv (t) (ht : t ∈ Ico 0 T) : (u · t) = (v · t) :=
    funext fun x => (he t ht x).1
  have hp (t) (ht : t ∈ Ico 0 T) : (p · t) = (q · t) :=
    funext fun x => (he t ht x).2
  refine ⟨?_,?_,h.reg.congr (fun z hz => (he z.2 hz.2 z.1).1),
    h.regp.congr (fun z hz => (he z.2 hz.2 z.1).2),?_,?_⟩
  · intro x t ht
    have hn : u x =ᶠ[𝓝[Ici 0] t] v x := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds ht.2)] with s hs hst
      exact (he s ⟨hs,hst⟩ x).1
    rw [hn.derivWithin_eq (he t ht x).1,hv t ht,hp t ht,(he t ht x).1]
    exact h.eqn x t ht
  · intro x t ht
    rw [hv t ht]
    exact h.div x t ht
  · intro t ht
    rw [hv t ht]
    exact h.per t ht
  · intro t ht
    rw [hp t ht]
    exact h.perp t ht

/- At each covered time choose any solution defined past that time.
Uniqueness identifies the entire resulting pair on every original interval. -/
lemma common_flow (f : X → X) :
    ∃ v p, ∀ T ∈ lifespans f, Slab 0 T v p ∧ ∀ x, v x 0 = f x := by
  classical
  have cover (t : ℝ) (ht : ∃ T ∈ lifespans f, t < T) :
      ∃ (B : ℝ) (u : FieldV) (p : FieldP), t < B ∧ Slab 0 B u p ∧ ∀ x, u x 0 = f x := by
    obtain ⟨B,⟨_,u,p,hu,hi⟩,hb⟩ := ht
    exact ⟨B,u,p,hb,hu,hi⟩
  choose! B u p hB hu hi using cover
  refine ⟨fun x t => u t x t,fun x t => gauge (p t) x t,?_⟩
  rintro T ⟨hT,v,q,hv,hv₀⟩
  have agree (t : ℝ) (ht : t ∈ Ico 0 T) (x : X) :
      u t x t = v x t ∧ gauge (p t) x t = gauge q x t := by
    have hm : ∃ A ∈ lifespans f, t < A := ⟨T,⟨hT,v,q,hv,hv₀⟩,ht.2⟩
    have he (y : X) : u t y 0 = v y 0 := (hi t hm y).trans (hv₀ y).symm
    rcases le_total T (B t) with h | h
    · exact ⟨velocity_agree le_rfl h (hu t hm) hv he ht x,
        pressure_agree le_rfl h (hu t hm) hv he ht x⟩
    · have ht' : t ∈ Ico 0 (B t) := ⟨ht.1,hB t hm⟩
      exact ⟨(velocity_agree le_rfl h hv (hu t hm) (fun y => (he y).symm) ht' x).symm,
        (pressure_agree le_rfl h hv (hu t hm) (fun y => (he y).symm) ht' x).symm⟩
  exact ⟨hv.normalized.congr agree,fun x => (agree 0 ⟨le_rfl,hT⟩ x).1.trans (hv₀ x)⟩

/- Smoothness on the union is local, including at the initial boundary. -/
lemma smooth_union {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ST → E} {D : Set ℝ} (hd : D ⊆ Ici 0)
    (h : ∀ t ∈ D, ∃ B, t < B ∧ ContDiffOn ℝ ∞ g (box (Ico 0 B))) :
    ContDiffOn ℝ ∞ g (box D) := by
  rintro ⟨x,t⟩ ⟨_,ht⟩
  obtain ⟨B,hB,hg⟩ := h t ht
  apply (hg (x,t) ⟨mem_univ _,hd ht,hB⟩).mono_of_mem_nhdsWithin
  have hn : {z : ST | z.2 < B} ∈ 𝓝[box D] (x,t) :=
    nhdsWithin_le_nhds (continuousAt_snd (Iio_mem_nhds hB))
  filter_upwards [self_mem_nhdsWithin,hn] with z hz hzt
  exact ⟨hz.1,hd hz.2,hzt⟩

lemma maximal_slab (hs : (lifespans f).Nonempty)
    (h : ∀ T ∈ lifespans f, Slab 0 T v p) : Slab 0 (sSup (lifespans f)) v p := by
  have cover (t : ℝ) (ht : t ∈ Ico 0 (sSup (lifespans f))) :=
    exists_lt_of_lt_csSup hs ht.2
  choose! B hB htB using cover
  refine ⟨fun x t ht => (h _ (hB t ht)).eqn x t ⟨ht.1,htB t ht⟩,
    fun x t ht => (h _ (hB t ht)).div x t ⟨ht.1,htB t ht⟩,
    smooth_union (fun _ ht => ht.1) (fun t ht => ⟨B t,htB t ht,(h _ (hB t ht)).reg⟩),
    smooth_union (fun _ ht => ht.1) (fun t ht => ⟨B t,htB t ht,(h _ (hB t ht)).regp⟩),
    fun t ht => (h _ (hB t ht)).per t ⟨ht.1,htB t ht⟩,
    fun t ht => (h _ (hB t ht)).perp t ⟨ht.1,htB t ht⟩⟩

lemma global_flow (hs : ¬ BddAbove (lifespans f))
    (h : ∀ T ∈ lifespans f, Slab 0 T v p) (hi : ∀ x, v x 0 = f x) :
    NavierStokesExistenceAndSmoothnessPeriodic 1 f 0 v p := by
  choose B hB htB using not_bddAbove_iff.mp hs
  refine
    { navier_stokes := ?_
      div_free := fun x t ht => (h _ (hB t)).div x t ⟨ht,htB t⟩
      initial_condition := hi
      velocity_smooth := smooth_union Subset.rfl fun t _ => ⟨B t,htB t,(h _ (hB t)).reg⟩
      pressure_smooth := smooth_union Subset.rfl fun t _ => ⟨B t,htB t,(h _ (hB t)).regp⟩
      isOnePeriodic_velocity := fun t ht => (h _ (hB t)).per t ⟨ht,htB t⟩
      isOnePeriodic_pressure := fun t ht => (h _ (hB t)).perp t ⟨ht,htB t⟩ }
  intro x t ht
  simpa only [one_smul,Pi.zero_apply,add_zero] using (h _ (hB t)).eqn x t ⟨ht,htB t⟩

end UniformFlow
end

/- ## Spatial translations and the propagation of symmetry -/

namespace UniformFlow
open InnerProductSpace

lemma laplacian_translate (f : X → X) (d x : X) :
    Δ (fun y => f (y + d)) x = Δ f (x + d) := by
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun J ℝ),
    iteratedFDeriv_comp_add_right (f := f)]

/-- Translating both fields leaves the time interval and the equations unchanged. -/
lemma Slab.translate {a T : ℝ} {v : FieldV} {p : FieldP} (h : Slab a T v p) (d : X) :
    Slab a T (fun x => v (x + d)) (fun x => p (x + d)) := by
  have hm : MapsTo (fun z : ST => (z.1 + d, z.2)) (box (Ico a T)) (box (Ico a T)) :=
    fun _ hz => ⟨mem_univ _, hz.2⟩
  have per {E : Type} {f : X → E} (hf : IsOnePeriodic f) :
      IsOnePeriodic (fun y => f (y + d)) := by
    intro y i
    change f (y + EuclideanSpace.single i 1 + d) = f (y + d)
    rw [add_right_comm y _ d]
    exact hf (y + d) i
  refine ⟨?_, ?_, h.reg.comp (f := fun z : ST => (z.1 + d, z.2)) (by fun_prop) hm,
    h.regp.comp (f := fun z : ST => (z.1 + d, z.2)) (by fun_prop) hm,
    fun t ht => per (h.per t ht), fun t ht => per (h.perp t ht)⟩
  · intro x t ht
    rw [fderiv_comp_add_right (f := (v · t)), laplacian_translate (v · t),
      gradient, fderiv_comp_add_right (f := (p · t))]
    exact h.eqn (x + d) t ht
  · intro x t ht
    rw [divergence, fderiv_comp_add_right (f := (v · t))]
    exact h.div (x + d) t ht

/-- Velocity uniqueness propagates each translation symmetry of the initial data. -/
lemma Slab.invariant {T : ℝ} {v : FieldV} {p : FieldP} (h : Slab 0 T v p)
    {f : X → X} (hi : ∀ x, v x 0 = f x) (d : X) (hd : ∀ x, f (x + d) = f x)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : X) : v (x + d) t = v x t :=
  velocity_agree le_rfl le_rfl (h.translate d) h
    (fun y => (hi (y + d)).trans ((hd y).trans (hi y).symm)) ht x

end UniformFlow

end

/-
# Uniform velocity bounds for vertically invariant periodic flows

We work on the open time interval when differentiating. Compactness handles the
initial half of the interval, including time zero. On the remaining half we apply
the scalar maximum principle to the vertical velocity and the planar vorticity.

For either horizontal component, integrate across a transverse segment. The flux
across a full period is conserved. A comparison with a quadratic function of
segment length then bounds the component itself, using only the vorticity bound.
The argument for this last step is in `transverse`.
-/

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry MeasureTheory Filter Topology
open scoped Laplacian
noncomputable section
namespace PlanarFlow
abbrev E := EuclideanSpace ℝ (Fin 3)

abbrev P := E × ℝ
abbrev I := Fin 3
abbrev S := P → ℝ

def e (i : I) : E := EuclideanSpace.single i 1
def X (i : I) : P := (e i, 0)
def Y : P := (0, 1)
def W (T : ℝ) : Set (P) := univ ×ˢ Ioo 0 T
def D {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : P) (f : (P) → F) (z : P) := fderiv ℝ f z b
def Sm (T : ℝ) (f : S) := ∀ z ∈ W T, ContDiffAt ℝ ∞ f z
def Per (T : ℝ) (f : S) := ∀ t ∈ Ioo 0 T, IsOnePeriodic fun x => f (x,t)

variable {T : ℝ} {f g : S} {z : P}

lemma wo (T : ℝ) : IsOpen (W T) := isOpen_univ.prod isOpen_Ioo

lemma Sm.df (h : Sm T f) (hz : z ∈ W T) : DifferentiableAt ℝ f z :=
  (h z hz).differentiableAt (by simp)

lemma Sm.d (h : Sm T f) (a : P) : Sm T (D a f) := by
  intro z hz
  exact ((h z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma Sm.mul (h : Sm T f) (k : Sm T g) : Sm T (fun z => f z * g z) :=
  fun z hz => (h z hz).mul (k z hz)

lemma Sm.sub (h : Sm T f) (k : Sm T g) : Sm T (fun z => f z - g z) :=
  fun z hz => (h z hz).sub (k z hz)

lemma Dsub (h : Sm T f) (k : Sm T g) (a : P) (hz : z ∈ W T) :
    D a (fun w => f w - g w) z = D a f z - D a g z := by
  unfold D
  rw [fderiv_fun_sub (h.df hz) (k.df hz)]
  rfl

lemma Dcongr (h : EqOn f g (W T)) (a : P) (hz : z ∈ W T) : D a f z = D a g z := by
  have he : f =ᶠ[𝓝 z] g := eventually_of_mem ((wo T).mem_nhds hz) fun _ hx => h hx
  unfold D
  rw [he.fderiv_eq]

lemma DD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : P → F}
    (h : ContDiffAt ℝ ∞ u z) (a b : P) :
    D a (D b u) z = fderiv ℝ (fderiv ℝ u) z a b := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold D
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

lemma swap (h : Sm T f) (a b : P) (hz : z ∈ W T) :
    D a (D b f) z = D b (D a f) z := by
  rw [DD (h z hz), DD (h z hz)]
  exact (h z hz).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) a b

lemma along (h : Sm T f) (z a : P) (s : ℝ) (hz : z + s • a ∈ W T) :
    HasDerivAt (fun r : ℝ => f (z + r • a)) (D a f (z + s • a)) s := by
  have hd : HasDerivAt (fun r : ℝ => z + r • a) a s := by
    simpa using ((hasDerivAt_id' s).smul_const a).const_add z
  exact (h.df hz).hasFDerivAt.comp_hasDerivAt s hd

lemma wx (hz : z ∈ W T) (i : I) (r : ℝ) : z + r • X i ∈ W T := by
  exact ⟨trivial, by simpa [X] using (show z.2 ∈ Ioo 0 T from hz.2)⟩

lemma shiftD (h : Sm T f) (a b : P) (hb : b.2 = 0)
    (hp : ∀ w ∈ W T, f (w + b) = f w) (hz : z ∈ W T) :
    D a f (z + b) = D a f z := by
  have hz' : z + b ∈ W T := ⟨trivial, by simpa [hb] using hz.2⟩
  have hd := (h.df hz').hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const b)
  have he : (fun w => f (w+b)) =ᶠ[𝓝 z] f :=
    eventually_of_mem ((wo T).mem_nhds hz) hp
  have hh := hd.congr_of_eventuallyEq he.symm
  unfold D
  rw [hh.fderiv]
  rfl

lemma Per.d (p : Per T f) (h : Sm T f) (a : P) : Per T (D a f) := by
  intro t ht x i
  have hs : ∀ w ∈ W T, f (w + X i) = f w := by
    rintro ⟨y,s⟩ hw
    change f (y + e i, s + 0) = _
    rw [add_zero]
    exact p s hw.2 y i
  simpa [X, e, Prod.mk_add_mk] using shiftD h a (X i) rfl hs (z := (x,t)) ⟨trivial,ht⟩

lemma right_sign {u : ℝ → ℝ} {x c : ℝ} (h : HasDerivAt u c x)
    (hm : ∀ᶠ r in 𝓝[>] (0 : ℝ), u (x+r) ≤ u x) : c ≤ 0 := by
  apply le_of_tendsto h.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, hm] with r hr hr'
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hr)) (sub_nonpos.mpr hr')

lemma second {u v : ℝ → ℝ} {x c : ℝ} (hm : IsLocalMax u x)
    (h : ∀ r, HasDerivAt u (v r) r) (k : HasDerivAt v c x) : c ≤ 0 := by
  by_contra! hc
  have hv := hm.hasDerivAt_eq_zero (h x)
  have hp : ∀ᶠ r in 𝓝[>] x, 0 < v r := by
    have ht := k.tendsto_slope_zero_right.eventually (lt_mem_nhds hc)
    have hs : Tendsto (fun y : ℝ => y-x) (𝓝[>] x) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have ht' : Tendsto (fun y : ℝ => y - x) (𝓝[>] x) (𝓝 (x-x)) :=
          ((continuous_id.sub continuous_const).tendsto x).mono_left nhdsWithin_le_nhds
        rwa [sub_self] at ht'
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact (show 0 < y-x from sub_pos.mpr hy)
    filter_upwards [hs.eventually ht, self_mem_nhdsWithin] with y hy hy'
    rw [show x + (y-x) = y by ring, hv, sub_zero, smul_eq_mul] at hy
    exact pos_of_mul_pos_right hy (inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt hy')))
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  obtain ⟨y, ⟨hy, hxy⟩, hmax⟩ := (Eventually.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hb))
    (show ∀ᶠ y in 𝓝[>] x, u y ≤ u x from mem_nhdsWithin_of_mem_nhds hm)).exists
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope u v hy
    (fun a _ => (h a).continuousAt.continuousWithinAt) (fun a _ => h a)
  exact (hb' ⟨hr.1, hr.2.trans hxy⟩).not_ge
    (he.trans_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmax) (sub_nonneg.mpr hy.le)))

def box : Set E := (fun y : I → ℝ => WithLp.toLp 2 y) ''
  Set.pi univ (fun _ => Icc (0 : ℝ) 1)

lemma box_comp : IsCompact box :=
  (isCompact_univ_pi (fun _ : I => isCompact_Icc)).image (by fun_prop)

lemma reduce_box {α : Type} {u : E → α} (h : IsOnePeriodic u) (x : E) :
    ∃ y ∈ box, u y = u x := by
  let y := x - ⌊x 0⌋ • e 0 - ⌊x 1⌋ • e 1 - ⌊x 2⌋ • e 2
  have hp (i : I) : Function.Periodic u (e i) := fun w => h w i
  refine ⟨y, ⟨fun i => Int.fract (x i),
    fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> simp [y, e, ← Int.cast_smul_eq_zsmul ℝ]
  · unfold y
    rw [(hp 2).sub_zsmul_eq, (hp 1).sub_zsmul_eq, (hp 0).sub_zsmul_eq]

lemma max_box {a b : ℝ} (hab : a ≤ b) {u : P → ℝ}
    (hc : ContinuousOn u (univ ×ˢ Icc a b))
    (hp : ∀ t ∈ Icc a b, IsOnePeriodic fun x => u (x,t)) :
    ∃ x t, t ∈ Icc a b ∧ ∀ y s, s ∈ Icc a b → u (y,s) ≤ u (x,t) := by
  obtain ⟨q,hq,_⟩ := reduce_box (hp a (left_mem_Icc.mpr hab)) 0
  obtain ⟨⟨x,t⟩,hx,hm⟩ := (box_comp.prod isCompact_Icc).exists_isMaxOn
    ⟨(q,a), hq, left_mem_Icc.mpr hab⟩ (hc.mono (prod_mono (subset_univ _) Subset.rfl))
  refine ⟨x,t,hx.2,fun y s hs => ?_⟩
  obtain ⟨w,hw,he⟩ := reduce_box (hp s hs) y
  exact he.symm.trans_le (hm (show (w,s) ∈ box ×ˢ Icc a b from ⟨hw,hs⟩))

lemma bound_box {a b : ℝ} (hab : a ≤ b) {u : P → ℝ}
    (hc : ContinuousOn u (univ ×ˢ Icc a b))
    (hp : ∀ t ∈ Icc a b, IsOnePeriodic fun x => u (x,t)) :
    ∃ M, ∀ x t, t ∈ Icc a b → u (x,t) ≤ M := by
  obtain ⟨x,t,_,h⟩ := max_box hab hc hp
  exact ⟨_,h⟩

def Adv (u v f : S) (z : P) : Prop :=
  D Y f z + u z * D (X 0) f z + v z * D (X 1) f z =
    D (X 0) (D (X 0) f) z + D (X 1) (D (X 1) f) z

lemma extreme (h : Sm T f) (hz : z ∈ W T) (i : I) (c : ℝ)
    (hm : ∀ r : ℝ, c * f (z + r • X i) ≤ c * f z) :
    c * D (X i) f z = 0 ∧ c * D (X i) (D (X i) f) z ≤ 0 := by
  have hmax : IsLocalMax (fun r : ℝ => c * f (z + r • X i)) 0 :=
    Eventually.of_forall fun r => by simpa using hm r
  have hd (s : ℝ) := (along h z _ s (wx hz i s)).const_mul c
  have hdd := (along (h.d (X i)) z _ 0 (wx hz i 0)).const_mul c
  simpa using And.intro (hmax.hasDerivAt_eq_zero (hd 0)) (second hmax hd hdd)

/-- The maximum of either sign of the scalar minus time occurs on the initial slice.
The fixed time penalty suffices because the time interval has finite length. -/
lemma scalar {u v : S} (h : Sm T f) (p : Per T f)
    (he : ∀ z ∈ W T, Adv u v f z) {a : ℝ} (ha : a ∈ Ioo 0 T) :
    ∃ M, ∀ x t, t ∈ Ico a T → |f (x,t)| ≤ M := by
  obtain ⟨B,hB⟩ := bound_box (le_refl a) (u := fun w => |f w|)
    (fun w hw => ((h w ⟨trivial, by rwa [show w.2 = a from
      le_antisymm hw.2.2 hw.2.1]⟩).continuousAt.abs.continuousWithinAt))
    (fun t ht x i => congrArg _root_.abs (p t (by rwa [le_antisymm ht.2 ht.1]) x i))
  have upper (c : ℝ) (hc : c = 1 ∨ c = -1) (x : E) (t : ℝ) (ht : t ∈ Ico a T) :
      c * f (x,t) ≤ B + T := by
    have sub (s : ℝ) (hs : s ∈ Icc a t) : s ∈ Ioo 0 T :=
      ⟨ha.1.trans_le hs.1,hs.2.trans_lt ht.2⟩
    let F (w : P) := c * f w - w.2
    obtain ⟨y,s,hs,hm⟩ := max_box ht.1 (u := F)
      (fun w hw => ((continuousAt_const.mul (h w ⟨trivial,sub _ hw.2⟩).continuousAt).sub
        continuousAt_snd).continuousWithinAt)
      (fun r hr q i => by simp only [F,p r (sub _ hr) q i])
    have hs0 : s = a := by
      by_contra hne
      have hs' : a < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
      have hz : (y,s) ∈ W T := ⟨trivial,sub _ hs⟩
      have hj (i : I) := extreme h hz i c (fun r => by
        have hh := hm (y + r • e i) s hs
        simpa [F,X,Prod.mk_add_mk,Prod.smul_mk] using hh)
      have hd := along h (y,s) (-Y) 0 (by simpa using hz)
      have hh := right_sign ((hd.const_mul c).add (hasDerivAt_id' (0:ℝ))) (by
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs')] with r hr
        have hl := hm y (s-r) ⟨by linarith [hr.2], by linarith [hr.1,hs.2]⟩
        simp [F, Y, Prod.mk_add_mk, Prod.smul_mk, sub_eq_add_neg] at hl ⊢
        linarith)
      have eq := he _ hz
      unfold Adv at eq
      simp [D] at hh
      change 1 ≤ c * D Y f (y,s) at hh
      linarith only [hh, (hj 0).2, (hj 1).2, congrArg (c * ·) eq,
        congrArg (u (y,s) * ·) (hj 0).1, congrArg (v (y,s) * ·) (hj 1).1]
    subst s
    have hh := hm x t (right_mem_Icc.mpr ht.1)
    simp only [F] at hh
    have hb := abs_le.mp (hB y a ⟨le_rfl,le_rfl⟩)
    rcases hc with rfl | rfl <;> linarith [ht.2,ha.1]
  refine ⟨B+T, fun x t ht => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [upper (-1) (Or.inr rfl) x t ht]
  · simpa using upper 1 (Or.inl rfl) x t ht

def flux (f : S) (j : I) (z : P) (a b : ℝ) := ∫ r in a..b, f (z + r • X j)

lemma Sm.line (h : Sm T f) (hz : z ∈ W T) (j : I) :
    Continuous fun r : ℝ => f (z + r • X j) :=
  continuous_iff_continuousAt.mpr fun s => (along h z _ s (wx hz j s)).continuousAt

lemma fluxD (h : Sm T f) (hz : z ∈ W T) (j : I) (a b : ℝ) :
    flux (D (X j) f) j z a b = f (z + b • X j) - f (z + a • X j) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f (z + s • X j))
    (fun s _ => along h z _ s (wx hz j s)) (((h.d _).line hz j).intervalIntegrable _ _)

lemma flux_diff (h : Sm T f) (z u : P) (j : I) (a b s : ℝ) (hz : z + s • u ∈ W T) :
    HasDerivAt (fun y : ℝ => flux f j (z + y • u) a b)
      (flux (D u f) j (z + s • u) a b) s := by
  let G (y r : ℝ) := z + y • u + r • X j
  have hs : ∀ᶠ y : ℝ in 𝓝 s, z + y • u ∈ W T :=
    (show Continuous (fun y : ℝ => z + y • u) by fun_prop).continuousAt
      ((wo T).mem_nhds hz)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hs
  let K := Metric.closedBall s (δ/2)
  have hK : K ∈ 𝓝 s := Metric.closedBall_mem_nhds s (by positivity)
  have hc : IsCompact K := isCompact_closedBall _ _
  have hk : ∀ {y}, y ∈ K → z + y • u ∈ W T :=
    fun {_} hy => hsub (Metric.closedBall_subset_ball (by linarith : δ/2 < δ) hy)
  have hg : ContinuousOn (fun p : ℝ × ℝ => D u f (G p.1 p.2)) (K ×ˢ uIcc a b) :=
    fun p hp => ((h.d u _ (wx (hk hp.1) j p.2)).continuousAt.comp (f := fun p : ℝ × ℝ => G p.1 p.2)
      (show ContinuousAt (fun p : ℝ × ℝ => G p.1 p.2) p by unfold G; fun_prop)).continuousWithinAt
  obtain ⟨M,hM⟩ := (hc.prod isCompact_uIcc).exists_bound_of_continuousOn hg
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y r => f (G y r)) (F' := fun y r => D u f (G y r))
    (bound := fun _ => M) hK ?_ ((h.line hz j).intervalIntegrable a b)
    ((h.d u).line hz j).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with y hy
    exact (h.line hy j).aestronglyMeasurable
  · exact Eventually.of_forall fun r hr y hy => hM (y,r) ⟨hy,uIoc_subset_uIcc hr⟩
  · refine Eventually.of_forall fun r _ y hy => ?_
    have he (q : ℝ) : G q r = z + r • X j + q • u := add_right_comm _ _ _
    simp only [he]
    exact along h _ _ _ (by rw [← he]; exact wx (hk hy) _ _)

lemma Per.shift (p : Per T f) (hz : z ∈ W T) (i : I) : f (z + X i) = f z := by
  rcases z with ⟨x,t⟩
  change f (x + e i, t + 0) = _
  rw [add_zero]
  exact p t hz.2 x i

lemma flux_per (p : Per T f) (hz : z ∈ W T) (i j : I) (a b : ℝ) :
    flux f j (z + X i) a b = flux f j z a b := by
  unfold flux
  congr 1
  funext r
  rw [add_right_comm, p.shift (wx hz j r)]

lemma flux_zero (h : Sm T f) (p : Per T f) (hz : z ∈ W T) (j : I) :
    flux (D (X j) f) j z 0 1 = 0 := by
  rw [fluxD h hz, one_smul, zero_smul, add_zero, p.shift hz, sub_self]

lemma flux_sub (h : Sm T f) (k : Sm T g) (hz : z ∈ W T) (j : I) (a b : ℝ) :
    flux (fun y => f y - g y) j z a b = flux f j z a b - flux g j z a b :=
  intervalIntegral.integral_sub ((h.line hz j).intervalIntegrable a b)
    ((k.line hz j).intervalIntegrable a b)

lemma flux_congr (he : EqOn f g (W T)) (hz : z ∈ W T) (j : I) (a b : ℝ) :
    flux f j z a b = flux g j z a b := by
  unfold flux
  congr 1
  exact funext fun r => he (wx hz j r)

variable {i j : I}

def Inc (T : ℝ) (i j : I) (f g : S) :=
  ∀ z ∈ W T, D (X i) f z + D (X j) g z = 0

/-- By incompressibility, the derivative of a moving segment's flux is the
difference of the other component at the two endpoints. -/
lemma flux_horizontal (h : Sm T f) (k : Sm T g) (d : Inc T i j f g)
    (hz : z ∈ W T) (a b s : ℝ) :
    HasDerivAt (fun r : ℝ => flux f j (z + r • X i) a b)
      (g (z + s • X i + a • X j) - g (z + s • X i + b • X j)) s := by
  have he : EqOn (D (X i) f) (fun w => -D (X j) g w) (W T) :=
    fun w hw => eq_neg_of_add_eq_zero_left (d w hw)
  have hh := flux_diff h z (X i) j a b s (wx hz i s)
  rw [flux_congr he (wx hz i s)] at hh
  have hn : flux (fun w => -D (X j) g w) j (z + s • X i) a b =
      -flux (D (X j) g) j (z + s • X i) a b := intervalIntegral.integral_neg
  rwa [hn, fluxD k (wx hz i s), neg_sub] at hh

lemma flux_indep (h : Sm T f) (k : Sm T g) (pg : Per T g) (d : Inc T i j f g)
    (hz : z ∈ W T) (s : ℝ) :
    flux f j (z + s • X i) 0 1 = flux f j z 0 1 := by
  have hd (r : ℝ) : HasDerivAt (fun q : ℝ => flux f j (z + q • X i) 0 1) 0 r := by
    simpa [pg.shift (wx hz i r)] using flux_horizontal h k d hz 0 1 r
  simpa using is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) s 0

/-- The flux across a full period is independent of the longitudinal coordinate.
Its time derivative is therefore the same on all parallel lines. In conservation
form this derivative vanishes on one such line by Rolle's theorem. -/
lemma mean_deriv {A B : S} (h : Sm T f) (k : Sm T g) (pg : Per T g)
    (d : Inc T i j f g) (ha : Sm T A) (hb : Sm T B) (pa : Per T A) (pb : Per T B)
    (he : EqOn (D Y f) (fun w => D (X i) A w - D (X j) B w) (W T))
    (x : E) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r : ℝ => flux f j (x,r) 0 1) 0 t := by
  let z : P := (x,t)
  have hz : z ∈ W T := ⟨trivial,ht⟩
  have hd (s : ℝ) := flux_diff ha z (X i) j 0 1 s (wx hz i s)
  obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_zero (f' := fun s => flux (D (X i) A) j
      (z + s • X i) 0 1) zero_lt_one
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (by simp [flux_per pa hz]) (fun s _ => hd s)
  have hw := wx hz i s
  have hd' := flux_diff h ((x,0) + s • X i) Y j 0 1 t
    (by rw [add_right_comm, show ((x,(0:ℝ)) : P) + t • Y = z by
          simp [Y,z,Prod.mk_add_mk,Prod.smul_mk]]; exact hw)
  have eq (r : ℝ) : ((x,0) : P) + s • X i + r • Y = (x,r) + s • X i := by
    rw [add_right_comm]
    simp [Y,Prod.mk_add_mk,Prod.smul_mk]
  simp only [eq] at hd'
  rw [flux_congr he hw,flux_sub (ha.d _) (hb.d _) hw,hs,flux_zero hb pb hw,sub_zero] at hd'
  apply hd'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact (flux_indep h k pg d (z := (x,r)) ⟨trivial,hr⟩ s).symm

def barrier (B C r : ℝ) := B*r + C*r*(1-r)

lemma barrier_d (B C r : ℝ) :
    HasDerivAt (barrier B C) (B + C - 2*C*r) r := by
  rw [show B + C - 2*C*r = B * 1 + (C * 1 * (1-r) + C*r * (-1)) by ring]
  exact ((hasDerivAt_id' r).const_mul B).add (((hasDerivAt_id' r).const_mul C).mul
    ((hasDerivAt_id' r).const_sub 1))

lemma slide (f : S) (j : I) (z : P) (a b : ℝ) :
    flux f j (z + a • X j) 0 (b-a) = flux f j z a b := by
  have he (r : ℝ) : z + a • X j + r • X j = z + (a+r) • X j := by
    rw [add_smul,add_assoc]
  simp only [flux,he]
  simpa only [add_zero,add_sub_cancel] using
    (intervalIntegral.integral_comp_add_left (a := 0) (b := b-a)
      (fun r => f (z + r • X j)) a)

lemma end_right (h : Sm T f) (hz : z ∈ W T) (j : I) (c B C r : ℝ)
    (hm : IsLocalMax (fun b => c * flux f j z 0 b - barrier B C b) r) :
    c * D (X j) f (z + r • X j) + 2*C ≤ 0 := by
  have hc := h.line hz j
  have hd (s : ℝ) : HasDerivAt (fun b => c * flux f j z 0 b - barrier B C b)
      (c * f (z + s • X j) - (B+C-2*C*s)) s :=
    ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul c).sub
        (barrier_d B C s)
  have hdd := ((along h z _ r (wx hz j r)).const_mul c).sub
    (((hasDerivAt_id' r).const_mul (2*C)).const_sub (B+C))
  simpa using second hm hd hdd

lemma end_left (h : Sm T f) (hz : z ∈ W T) (j : I) (c B C r : ℝ)
    (hm : IsLocalMax (fun a => c * flux f j z a r - barrier B C (r-a)) 0) :
    c * -D (X j) f z + 2*C ≤ 0 := by
  have hc := h.line hz j
  have hd (s : ℝ) : HasDerivAt (fun a => c * flux f j z a r - barrier B C (r-a))
      (c * -f (z + s • X j) - (B+C-2*C*(r-s)) * -1) s :=
    ((intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable s r)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul c).sub
        ((barrier_d B C (r-s)).comp s ((hasDerivAt_id' s).const_sub r))
  have hdd := ((along h z _ 0 (wx hz j 0)).neg.const_mul c).sub
    (((((hasDerivAt_id' (0:ℝ)).const_sub r).const_mul (2*C)).const_sub (B+C)).mul_const (-1))
  simpa using second hm hd hdd

/-- Bound a signed component by its full-period flux bound plus a curl bound.
Subtract `B*r + C*r*(1-r)` from its flux across a segment of length `r`. At an
interior maximum, vary the right endpoint, then the left endpoint, then shift
the segment longitudinally. Adding the three second derivative inequalities
leaves the difference of two signed curls plus `4*C`, which is strictly positive.
The boundary values thus control every segment. Differentiate at length zero. -/
lemma transverse (h : Sm T f) (k : Sm T g) (p : Per T f) (d : Inc T i j f g)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {B C c : ℝ} (hC : 0 < C)
    (hb : ∀ x, c * flux f j (x,t) 0 1 ≤ B)
    (hc : ∀ x, |c * (D (X i) g (x,t) - D (X j) f (x,t))| ≤ C)
    (x : E) : c * f (x,t) ≤ B + C := by
  let U (w : P) := c * flux f j (w.1,t) 0 w.2 - barrier B C w.2
  have hcont : Continuous (fun w : P => flux f j (w.1,t) 0 w.2) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (w : P) (r : ℝ) => f ((w.1,t) + r • X j)) ?_ continuous_snd
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (h _ (wx (z := (y.1.1,t)) ⟨trivial,ht⟩ j y.2)).continuousAt.comp
      (f := fun y : P × ℝ => (y.1.1,t) + y.2 • X j) (by fun_prop)
  have hu : Continuous U := by unfold U barrier; fun_prop
  have hper (r : ℝ) (_ : r ∈ Icc (0:ℝ) 1) : IsOnePeriodic fun y => U (y,r) := by
    intro y l
    have hh := flux_per p (z := (y,t)) ⟨trivial,ht⟩ l j 0 r
    simp only [X, Prod.mk_add_mk,add_zero] at hh
    simp only [U, show EuclideanSpace.single l (1:ℝ) = e l from rfl, hh]
  obtain ⟨y,r,hr,hm⟩ := max_box zero_le_one hu.continuousOn hper
  let w : P := (y,t)
  have hw : w ∈ W T := ⟨trivial,ht⟩
  have hn : U (y,r) ≤ 0 := by
    rcases hr.1.eq_or_lt with hr0|hr0
    · subst r
      simp [U,flux,barrier]
    rcases hr.2.eq_or_lt with hr1|hr1
    · subst r
      simpa [U,barrier] using sub_nonpos.mpr (hb y)
    have hright := end_right h hw j c B C r (by
      filter_upwards [Icc_mem_nhds hr0 hr1] with b hb'
      exact hm y b hb')
    have hleft := end_left h hw j c B C r (by
      have htend : Tendsto (fun a : ℝ => r-a) (𝓝 0) (𝓝 r) := by
        have hlim : Tendsto (fun a : ℝ => r-a) (𝓝 0) (𝓝 (r-0)) :=
          (continuous_const.sub continuous_id).tendsto 0
        rwa [sub_zero] at hlim
      filter_upwards [htend (Icc_mem_nhds hr0 hr1)] with a ha
      have he := hm (y + a • e j) (r-a) ha
      have heq : (y + a • e j,t) = w + a • X j := by
        simp [w,X,Prod.mk_add_mk,Prod.smul_mk]
      change c * flux f j w a r - barrier B C (r-a) ≤
        c * flux f j w 0 r - barrier B C (r-0)
      simp only [U,heq,slide] at he
      simpa only [sub_zero] using he)
    have hmax : IsLocalMax (fun s : ℝ => c * flux f j (w + s • X i) 0 r) 0 :=
      Eventually.of_forall fun s => by
        simpa [U,w,X,Prod.mk_add_mk,Prod.smul_mk] using hm (y + s • e i) r hr
    have hd (s : ℝ) := (flux_horizontal h k d hw 0 r s).const_mul c
    have hdd := ((along k (w + (0 : ℝ) • X j) (X i) 0
      (wx (wx hw j 0) i 0)).sub (along k (w + r • X j) (X i) 0
      (wx (wx hw j r) i 0))).const_mul c
    have hx : c * (D (X i) g w - D (X i) g (w + r • X j)) ≤ 0 := by
      have hd' (s : ℝ) : HasDerivAt (fun s : ℝ => c * flux f j (w + s • X i) 0 r)
          (c * (g (w + (0:ℝ) • X j + s • X i) - g (w + r • X j + s • X i))) s := by
        rw [add_right_comm w _ (s • X i), add_right_comm w (r • X j)]
        exact hd s
      simpa using second hmax hd' hdd
    have heq : (y + r • e j,t) = w + r • X j := by
      simp [w,X,Prod.mk_add_mk,Prod.smul_mk]
    have hv := (abs_le.mp (hc (y + r • e j))).2
    rw [heq] at hv
    have hl : -C ≤ c * (D (X i) g w - D (X j) f w) := (abs_le.mp (hc y)).1
    linarith only [hv,hl,hx,hleft,hright,hC]
  have hz : (x,t) ∈ W T := ⟨trivial,ht⟩
  have hi := h.line hz j
  have hder := ((intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable 0 0)
    hi.stronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt).const_mul c).sub
      (barrier_d B C 0)
  have hh := right_sign hder (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    rw [zero_add]
    have hq := (hm x s ⟨hs.1.le,hs.2.le⟩).trans hn
    simpa [U,flux,barrier] using hq)
  simpa using hh

def compV (v : P → E) (i : I) (z : P) : ℝ := v z i

variable {V : P → E}

lemma component (h : ∀ w ∈ W T, ContDiffAt ℝ ∞ V w) (i : I) :
    Sm T (compV V i) :=
  fun w hw => (EuclideanSpace.proj i (𝕜 := ℝ)).contDiff.contDiffAt.comp w (h w hw)

lemma project (h : ContDiffAt ℝ ∞ V z) (a : P) (i : I) :
    D a (compV V i) z = D a V z i := by
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
  change fderiv ℝ (L ∘ V) z a = _
  rw [fderiv_comp z L.differentiableAt (h.differentiableAt (by simp)), L.fderiv]
  rfl

lemma project2 (h : ∀ w ∈ W T, ContDiffAt ℝ ∞ V w) (hz : z ∈ W T) (a : P) (i : I) :
    D a (D a (compV V i)) z = D a (D a V) z i := by
  rw [Dcongr (g := compV (D a V) i) (fun _ hw => project (h _ hw) a i) a hz]
  exact project (((h z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) a i

lemma space {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : P → F}
    (x : E) (t : ℝ) (h : ContDiffAt ℝ ∞ U (x,t)) (b : E) :
    fderiv ℝ (fun y => U (y,t)) x b = D (b,0) U (x,t) := by
  have hl := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x)
  have hh := (h.differentiableAt (by simp)).hasFDerivAt.comp x hl
  rw [show fderiv ℝ (fun y => U (y,t)) x = _ from hh.fderiv]
  rfl

lemma lap (h : ∀ w ∈ W T, ContDiffAt ℝ ∞ V w) (x : E) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Δ (fun y => V (y,t)) x =
      D (X 0) (D (X 0) V) (x,t) + D (X 1) (D (X 1) V) (x,t) +
        D (X 2) (D (X 2) V) (x,t) := by
  let U := fun y => V (y,t)
  have hu : ContDiffAt ℝ ∞ U x := (h (x,t) ⟨trivial,ht⟩).comp
    (f := fun y => (y,t)) x (contDiffAt_id.prodMk contDiffAt_const)
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hh (i : I) : fderiv ℝ (fderiv ℝ U) x (e i) (e i) =
      D (X i) (D (X i) V) (x,t) := by
    have he : (fun y => fderiv ℝ U y (e i)) = fun y => D (X i) V (y,t) :=
      funext fun y => space y t (h (y,t) ⟨trivial,ht⟩) _
    have h2 : ContDiffAt ℝ ∞ (D (X i) V) (x,t) :=
      ((h _ ⟨trivial,ht⟩).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have h3 : fderiv ℝ (fun y => D (X i) V (y,t)) x (e i) =
        D (X i) (D (X i) V) (x,t) := space x t h2 (e i)
    rw [← h3, ← he,
      fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  change Δ U x = _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis U (EuclideanSpace.basisFun I ℝ)]
  simp only [Fin.sum_univ_three, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, EuclideanSpace.basisFun_apply]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hh 0) (hh 1)) (hh 2)

lemma divergence2 (h : ContDiffAt ℝ ∞ V z)
    (he : ∇⬝ (fun y => V (y,z.2)) z.1 = 0) :
    D (X 0) (compV V 0) z + D (X 1) (compV V 1) z + D (X 2) (compV V 2) z = 0 := by
  rw [divergence, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun I ℝ)] at he
  simp only [Fin.sum_univ_three, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, ContinuousLinearMap.coe_coe, map_one, one_mul] at he
  rw [project h, project h, project h]
  simp only [space z.1 z.2 h] at he
  exact he

def RHS (u v p f : S) (i : I) (z : P) :=
  D (X 0) (D (X 0) f) z + D (X 1) (D (X 1) f) z -
    D (X i) p z - u z * D (X 0) f z - v z * D (X 1) f z

lemma to_rhs {p : S} (h : ∀ w ∈ W T, ContDiffAt ℝ ∞ V w) (hp : Sm T p)
    (hv : ∀ i, EqOn (D (X 2) (compV V i)) (fun _ => 0) (W T))
    (x : E) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (he : derivWithin (fun r => V (x,r)) (Ici 0) t +
      fderiv ℝ (fun y => V (y,t)) x (V (x,t)) =
        Δ (fun y => V (y,t)) x - gradient (fun y => p (y,t)) x) (i : I) :
    D Y (compV V i) (x,t) =
      RHS (compV V 0) (compV V 1) p (compV V i) i (x,t) := by
  have hz : (x,t) ∈ W T := ⟨trivial,ht⟩
  have dt : HasDerivAt (fun r => V (x,r)) (D Y V (x,t)) t :=
    (h _ hz).differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt
      (f := fun r => (x,r)) t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  have gp : gradient (fun y => p (y,t)) x i = D (X i) p (x,t) := by
    have hh := inner_gradient_left (f := fun y => p (y,t)) (x := x) (y := e i)
    rw [space x t (hp _ hz)] at hh
    unfold e at hh
    rw [EuclideanSpace.inner_single_right] at hh
    simpa [X,e] using hh
  have split (w : E) : w = w 0 • e 0 + w 1 • e 1 + w 2 • e 2 := by
    ext k
    fin_cases k <;> simp [e]
  have adv : fderiv ℝ (fun y => V (y,t)) x (V (x,t)) =
      V (x,t) 0 • D (X 0) V (x,t) + V (x,t) 1 • D (X 1) V (x,t) +
        V (x,t) 2 • D (X 2) V (x,t) := by
    let L := fderiv ℝ (fun y => V (y,t)) x
    have lin (w : E) : L w = w 0 • L (e 0) + w 1 • L (e 1) + w 2 • L (e 2) := by
      exact (congrArg L (split w)).trans (by
        rw [_root_.map_add,_root_.map_add,_root_.map_smul,_root_.map_smul,_root_.map_smul])
    have hl (k : I) : L (e k) = D (X k) V (x,t) := space x t (h _ hz) _
    exact (lin (V (x,t))).trans (by rw [hl,hl,hl])
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1),dt.deriv,adv,lap h x ht] at he
  have hh := congrArg (fun w : E => w i) he
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,gp] at hh
  have hz2 := Dcongr (hv i) (X 2) hz
  have h0 : D (X 2) (fun _ => (0:ℝ)) (x,t) = 0 := by simp [D]
  rw [h0,project2 h hz] at hz2
  have hz1 := hv i hz
  rw [project (h _ hz)] at hz1
  unfold RHS
  rw [project2 h hz,project2 h hz,project (h _ hz),project (h _ hz),project (h _ hz)]
  unfold compV
  rw [hz2, hz1] at hh
  linarith

variable {u v p : S}

lemma Dmul (h : Sm T f) (k : Sm T g) (a : P) (hz : z ∈ W T) :
    D a (fun w => f w * g w) z = f z * D a g z + g z * D a f z := by
  unfold D
  rw [fderiv_fun_mul (h.df hz) (k.df hz)]
  rfl

lemma Sm.plus (h : Sm T f) (k : Sm T g) : Sm T (fun w => f w + g w) :=
  fun w hw => (h w hw).add (k w hw)

lemma Dplus (h : Sm T f) (k : Sm T g) (a : P) (hz : z ∈ W T) :
    D a (fun w => f w + g w) z = D a f z + D a g z := by
  unfold D
  rw [fderiv_fun_add (h.df hz) (k.df hz)]
  rfl

lemma commute (h : Sm T f) (a b : P) (hz : z ∈ W T) :
    D a (D b (D b f)) z = D b (D b (D a f)) z := by
  rw [swap (h.d b) a b hz]
  exact Dcongr (fun _ hw => swap h a b hw) b hz

lemma DR (hu : Sm T u) (hv : Sm T v) (hp : Sm T p) (h : Sm T f)
    (i : I) (he : EqOn (D Y f) (RHS u v p f i) (W T)) (a : P) (hz : z ∈ W T) :
    D Y (D a f) z =
      D (X 0) (D (X 0) (D a f)) z + D (X 1) (D (X 1) (D a f)) z -
      D a (D (X i) p) z -
      (u z * D (X 0) (D a f) z + D (X 0) f z * D a u z) -
      (v z * D (X 1) (D a f) z + D (X 1) f z * D a v z) := by
  rw [swap h Y a hz, Dcongr he a hz]
  unfold RHS
  have hl := ((h.d (X 0)).d (X 0)).plus ((h.d (X 1)).d (X 1))
  have ht := hl.sub (hp.d (X i))
  have hm := hu.mul (h.d (X 0))
  rw [Dsub (ht.sub hm) (hv.mul (h.d (X 1))) a hz, Dsub ht hm a hz,
    Dsub hl (hp.d _) a hz, Dplus ((h.d _).d _) ((h.d _).d _) a hz,
    Dmul hu (h.d _) a hz, Dmul hv (h.d _) a hz, commute h a _ hz,
    commute h a _ hz, swap h a (X 0) hz, swap h a (X 1) hz]

lemma Dsub2 (h : Sm T f) (k : Sm T g) (a : P) (hz : z ∈ W T) :
    D a (D a (fun w => f w - g w)) z = D a (D a f) z - D a (D a g) z := by
  rw [Dcongr (g := fun w => D a f w - D a g w)
    (fun _ hw => Dsub h k a hw) a hz, Dsub (h.d _) (k.d _) a hz]

def rot (u v : S) (w : P) := D (X 0) v w - D (X 1) u w

lemma curl_adv (hu : Sm T u) (hv : Sm T v) (hp : Sm T p)
    (equ : EqOn (D Y u) (RHS u v p u 0) (W T))
    (eqv : EqOn (D Y v) (RHS u v p v 1) (W T))
    (hd : D (X 0) u z + D (X 1) v z = 0) (hz : z ∈ W T) :
    Adv u v (rot u v) z := by
  unfold Adv rot
  have h := hv.d (X 0)
  have k := hu.d (X 1)
  rw [Dsub h k Y hz,Dsub h k (X 0) hz,Dsub h k (X 1) hz,
      Dsub2 h k (X 0) hz,Dsub2 h k (X 1) hz,
      DR hu hv hp hv 1 eqv _ hz, DR hu hv hp hu 0 equ _ hz,swap hp (X 0) (X 1) hz]
  linear_combination (D (X 1) u z - D (X 0) v z) * hd

lemma Dzero (h : EqOn f (fun _ => 0) (W T)) (a : P) :
    EqOn (D a f) (fun _ => 0) (W T) := by
  intro z hz
  rw [Dcongr h a hz]
  simp [D]

lemma vert_zero (h : Sm T f)
    (hi : ∀ w ∈ W T, ∀ s : ℝ, f (w + s • X 2) = f w) :
    EqOn (D (X 2) f) (fun _ => 0) (W T) := by
  intro w hw
  have hd := along h w _ 0 (wx hw 2 0)
  rw [show (fun s : ℝ => f (w + s • X 2)) = fun _ => f w from funext (hi w hw),
    zero_smul,add_zero] at hd
  exact hd.unique (hasDerivAt_const _ _)

/-- Differentiating the vertical equation in the invariant direction gives
zero second vertical derivative of pressure. Periodicity kills the first. -/
lemma vertical (hu : Sm T u) (hv : Sm T v) (hp : Sm T p) (pp : Per T p)
    (h : Sm T f) (he : EqOn (D Y f) (RHS u v p f 2) (W T))
    (du : EqOn (D (X 2) u) (fun _ => 0) (W T))
    (dv : EqOn (D (X 2) v) (fun _ => 0) (W T))
    (df : EqOn (D (X 2) f) (fun _ => 0) (W T))
    (z : P) (hz : z ∈ W T) : Adv u v f z := by
  have hpp : EqOn (D (X 2) (D (X 2) p)) (fun _ => 0) (W T) := by
    intro w hw
    have hh := DR hu hv hp h 2 he (X 2) hw
    rw [Dzero df Y hw,Dzero (Dzero df (X 0)) (X 0) hw,
      Dzero (Dzero df (X 1)) (X 1) hw,Dzero df (X 0) hw,Dzero df (X 1) hw,
      du hw,dv hw] at hh
    simpa using hh
  have hc (s : ℝ) : HasDerivAt (fun r : ℝ => D (X 2) p (z + r • X 2)) 0 s := by
    have hd := along (hp.d (X 2)) z _ s (wx hz 2 s)
    rwa [hpp (wx hz 2 s)] at hd
  have hs (r : ℝ) := along hp z _ r (wx hz 2 r)
  obtain ⟨s,_,hs'⟩ := exists_hasDerivAt_eq_zero (f' := fun r => D (X 2) p (z + r • X 2))
    zero_lt_one (fun r _ => (hs r).continuousAt.continuousWithinAt)
    (by simp [pp.shift hz]) (fun r _ => hs r)
  have h0 := is_const_of_deriv_eq_zero (fun r => (hc r).differentiableAt)
    (fun r => (hc r).deriv) (0:ℝ) s
  rw [zero_smul,add_zero,hs'] at h0
  unfold Adv
  rw [he hz]
  unfold RHS
  rw [h0]
  ring

lemma horizontal {i j : I} (h : Sm T f) (k : Sm T g) (hp : Sm T p)
    (pf : Per T f) (pg : Per T g) (pp : Per T p) (hd : Inc T i j f g)
    (he : ∀ w ∈ W T, D Y f w =
      D (X i) (D (X i) f) w + D (X j) (D (X j) f) w -
        D (X i) p w - f w * D (X i) f w - g w * D (X j) f w)
    {a : ℝ} (ha : a ∈ Ioo 0 T) {C : ℝ}
    (hc : ∀ x t, t ∈ Ico a T → |D (X i) g (x,t) - D (X j) f (x,t)| ≤ C) :
    ∃ M, ∀ x t, t ∈ Ico a T → |f (x,t)| ≤ M := by
  let A (w : P) := D (X i) f w - f w * f w - p w
  let B (w : P) := g w * f w - D (X j) f w
  have ha' : Sm T A := ((h.d _).sub (h.mul h)).sub hp
  have hb' : Sm T B := (k.mul h).sub (h.d _)
  have pa : Per T A := by
    intro t ht x l
    simp only [A,(pf.d h (X i)) t ht x l,pf t ht x l,pp t ht x l]
  have pb : Per T B := by
    intro t ht x l
    simp only [B,(pf.d h (X j)) t ht x l,pf t ht x l,pg t ht x l]
  have eq : EqOn (D Y f) (fun w => D (X i) A w - D (X j) B w) (W T) := by
    intro w hw
    dsimp only [A,B]
    rw [he w hw,Dsub ((h.d _).sub (h.mul h)) hp _ hw,Dsub (h.d _) (h.mul h) _ hw,
      Dsub (k.mul h) (h.d _) _ hw,Dmul h h _ hw,Dmul k h _ hw]
    linear_combination f w * hd w hw
  have same (x : E) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      flux f j (x,t) 0 1 = flux f j (x,a) 0 1 := by
    have h0 {r : ℝ} (hr : r ∈ Ioo 0 T) := mean_deriv h k pg hd ha' hb' pa pb eq x hr
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (h0 hr).differentiableAt.differentiableWithinAt)
      (fun _ hr => (h0 hr).deriv) ht ha
  have hc0 : Continuous (fun x : E => flux f j (x,a) 0 1) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : E) (s : ℝ) => f ((x,a) + s • X j)) ?_ _ _
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (h _ (wx (z := (y.1,a)) ⟨trivial,ha⟩ j y.2)).continuousAt.comp
      (f := fun y : E × ℝ => (y.1,a) + y.2 • X j) (by fun_prop)
  obtain ⟨L,hL⟩ := box_comp.exists_bound_of_continuousOn hc0.continuousOn
  have hp0 : IsOnePeriodic (fun x => flux f j (x,a) 0 1) := by
    intro x l
    simpa [X,e,Prod.mk_add_mk] using flux_per pf (z := (x,a)) ⟨trivial,ha⟩ l j 0 1
  refine ⟨L+(|C|+1), fun x t ht => ?_⟩
  have ht' : t ∈ Ioo 0 T := ⟨ha.1.trans_le ht.1,ht.2⟩
  have bnd (y : E) : |flux f j (y,t) 0 1| ≤ L := by
    obtain ⟨q,hq,hy⟩ := reduce_box hp0 y
    rw [same y t ht',← hy,← Real.norm_eq_abs]
    exact hL _ hq
  have pos : 0 < |C|+1 := by positivity
  have bnd' (y : E) : |D (X i) g (y,t) - D (X j) f (y,t)| ≤ |C| + 1 :=
    (hc y t ht).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  apply abs_le.mpr
  constructor
  · have hh := transverse h k pf hd ht' (B := L) (c := -1) pos
      (fun y => by simpa using (neg_le_abs _).trans (bnd y))
      (fun y => by simpa only [neg_one_mul,abs_neg] using bnd' y) x
    linarith
  · simpa using transverse h k pf hd ht' (B := L) (c := 1) pos
      (fun y => by simpa using (le_abs_self _).trans (bnd y))
      (fun y => by simpa using bnd' y) x

lemma norm_bound (w : E) : ‖w‖ ≤ |w 0| + |w 1| + |w 2| := by
  have hs : w = w 0 • e 0 + w 1 • e 1 + w 2 • e 2 := by
    ext k
    fin_cases k <;> simp [e]
  calc
    ‖w‖ = ‖w 0 • e 0 + w 1 • e 1 + w 2 • e 2‖ := congrArg norm hs
    _ ≤ ‖w 0 • e 0 + w 1 • e 1‖ + ‖w 2 • e 2‖ := norm_add_le _ _
    _ ≤ ‖w 0 • e 0‖ + ‖w 1 • e 1‖ + ‖w 2 • e 2‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ = _ := by simp [norm_smul,e]

/-- A spatially periodic solution independent of the vertical coordinate has
uniformly bounded velocity up to the open end of its time interval. -/
lemma velocity_bound {T : ℝ} (hT : 0 < T) {v : UniformFlow.FieldV} {p : UniformFlow.FieldP}
    (sol : UniformFlow.Slab 0 T v p)
    (hi : ∀ t ∈ Ico 0 T, ∀ x : E, ∀ s : ℝ, v (x + s • e 2) t = v x t) :
    ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M := by
  obtain ⟨ns,div,sv,sp,pv,pp⟩ := sol
  let V := Function.uncurry v
  let P₀ := Function.uncurry p
  let U := compV V
  have hs : ∀ w ∈ W T, ContDiffAt ℝ ∞ V w :=
    fun w hw => sv.contDiffAt (mem_of_superset ((wo T).mem_nhds hw)
      (prod_mono Subset.rfl Ioo_subset_Ico_self))
  have hp : Sm T P₀ :=
    fun w hw => sp.contDiffAt (mem_of_superset ((wo T).mem_nhds hw)
      (prod_mono Subset.rfl Ioo_subset_Ico_self))
  have hu (i) : Sm T (U i) := component hs i
  have pu (i) : Per T (U i) :=
    fun t ht x j => congrArg (fun w : ℝ³ => w i) (pv t ⟨ht.1.le,ht.2⟩ x j)
  have p₀ : Per T P₀ := fun t ht => pp t ⟨ht.1.le,ht.2⟩
  have dz (i) : EqOn (D (X 2) (U i)) (fun _ => 0) (W T) := by
    apply vert_zero (hu i)
    rintro ⟨x,t⟩ hw s
    have hh := hi t ⟨hw.2.1.le,hw.2.2⟩ x s
    simpa [X,e,Prod.mk_add_mk,Prod.smul_mk,U,compV,V] using
      congrArg (fun w : ℝ³ => w i) hh
  have inc : Inc T 0 1 (U 0) (U 1) := by
    intro w hw
    have hh := divergence2 (hs w hw) (div w.1 w.2 ⟨hw.2.1.le,hw.2.2⟩)
    rw [dz 2 hw,add_zero] at hh
    exact hh
  have eq (i) : EqOn (D Y (U i)) (RHS (U 0) (U 1) P₀ (U i) i) (W T) := by
    rintro ⟨x,t⟩ hw
    exact to_rhs hs hp dz x hw.2 (ns x t ⟨hw.2.1.le,hw.2.2⟩) i
  let a := T/2
  have ha : a ∈ Ioo 0 T := ⟨half_pos hT,half_lt_self hT⟩
  have pr : Per T (rot (U 0) (U 1)) := by
    intro t ht x i
    exact congrArg₂ (· - ·) ((pu 1).d (hu 1) (X 0) t ht x i)
      ((pu 0).d (hu 0) (X 1) t ht x i)
  obtain ⟨C,hC⟩ := scalar (((hu 1).d (X 0)).sub ((hu 0).d (X 1))) pr
    (fun w hw => curl_adv (hu 0) (hu 1) hp (eq 0) (eq 1) (inc w hw) hw) ha
  obtain ⟨M₂,h₂⟩ := scalar (hu 2) (pu 2)
    (vertical (hu 0) (hu 1) hp p₀ (hu 2) (eq 2) (dz 0) (dz 1) (dz 2)) ha
  obtain ⟨M₀,h₀⟩ := horizontal (hu 0) (hu 1) hp (pu 0) (pu 1) p₀ inc
    (fun _ hw => eq 0 hw) ha hC
  have inc' : Inc T 1 0 (U 1) (U 0) := fun w hw => (add_comm _ _).trans (inc w hw)
  obtain ⟨M₁,h₁⟩ := horizontal (hu 1) (hu 0) hp (pu 1) (pu 0) p₀ inc'
    (fun w hw => by rw [eq 1 hw]; unfold RHS; ring) ha
    (C := C) (fun x t ht => by rw [abs_sub_comm]; exact hC x t ht)
  obtain ⟨L,hL⟩ := bound_box ha.1.le (u := fun w => ‖V w‖)
    (sv.continuousOn.norm.mono (fun _ hw => ⟨trivial,hw.2.1,hw.2.2.trans_lt ha.2⟩))
    (fun t ht x i => congrArg norm (pv t ⟨ht.1,ht.2.trans_lt ha.2⟩ x i))
  refine ⟨max L (M₀+M₁+M₂), fun x t ht => ?_⟩
  rcases le_total t a with ht' | ht'
  · exact le_max_of_le_left (hL x t ⟨ht.1,ht'⟩)
  · have hm : t ∈ Ico a T := ⟨ht',ht.2⟩
    exact le_max_of_le_right ((norm_bound (v x t)).trans
      (add_le_add (add_le_add (h₀ x t hm) (h₁ x t hm)) (h₂ x t hm)))

end PlanarFlow
end

open UniformFlow in
theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1_H2_R1.H1 := by
  intro f hf hz
  obtain ⟨T₀,h₀⟩ := first_lifespan hf
  obtain ⟨v,p,flow⟩ := common_flow f
  have hi := (flow T₀ h₀).2
  have h (T) (ht : T ∈ lifespans f) := (flow T ht).1
  refine ⟨v, p, global_flow ?_ h hi⟩
  intro hb
  have hT : 0 < sSup (lifespans f) := h₀.1.trans_le (le_csSup hb h₀)
  have sol := maximal_slab ⟨T₀,h₀⟩ h
  obtain ⟨M,hM⟩ := PlanarFlow.velocity_bound hT sol
    (fun _ ht x s => sol.invariant hi (s • e 2) (fun y => hz y s) ht x)
  obtain ⟨B,hB,hlt⟩ := longer_lifespan hT sol hi M hM
  exact (not_lt_of_ge (le_csSup hb hB)) hlt
