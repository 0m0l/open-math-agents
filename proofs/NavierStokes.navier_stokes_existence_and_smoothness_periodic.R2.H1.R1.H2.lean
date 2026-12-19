import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H1_R1
import Mathlib

/-!
Short-time existence on the three-dimensional torus.
The Fourier estimates use the maximum norm on integer frequencies.
-/

-- Credit: @longvvy

open NavierStokes Set Filter Topology MeasureTheory UnitAddTorus
open scoped Laplacian RealInnerProductSpace ComplexConjugate BigOperators

noncomputable section
namespace LocalFlow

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
    Bound D n (a*c*cost n) (LocalFlow.cv u v) := by
  intro k t ht
  have hm := (b_sum_bound hn k).1.mul_left (a*c)
  have hac : 0 ≤ a*c := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (cv_aux hu hv k k ht)) (mul_pos (bp _ _) (bp _ _))
  unfold LocalFlow.cv
  have hs := (cv_sum hn hu hv k ht).norm
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (fun l => cv_aux hu hv k l ht) hm).trans ?_)
  rw [tsum_mul_left, mul_assoc (a*c)]
  exact mul_le_mul_of_nonneg_left (b_sum_bound hn k).2 hac

lemma Reg.cv (hu : Reg D u) (hv : Reg D v) (hn : 6 ≤ n)
    (ha : Bound D n a u) (hc : Bound D n c v) : Reg D (LocalFlow.cv u v) := by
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

lemma turn_ball (hA : ∀ i k, ‖A i k‖ ≤ (M/2) * b 6 k) (hm : 0 ≤ M)
    (hδ : 0 < δ) (hs : δ * (24*M*cost 6) ≤ 1/2)
    (hu : Size (Icc 0 (δ^2)) 6 M U) : Size (Icc 0 (δ^2)) 6 M (turn A (δ^2) U) := by
  intro i k t ht
  have hc := cost_nonneg 6
  have hb := (bp 6 k).le
  have h1 := heat_small (k := k) (f := Quad U i k) hδ ht
    (fun _ h => qbound le_rfl hu i k h) (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add (lin_bound hA i k t ht) h1).trans ?_)
  nlinarith only [mul_nonneg hm hb, mul_le_mul_of_nonneg_right hs (mul_nonneg hm hb)]

lemma turn_diff (A : Data) (hm : 0 ≤ M)
    (hδ : 0 < δ) (hs : δ * (24*M*cost 6) ≤ 1/2)
    (hu : Ready (Icc 0 (δ^2)) U) (hy : Ready (Icc 0 (δ^2)) Y)
    (hu' : Size (Icc 0 (δ^2)) 6 M U) (hy' : Size (Icc 0 (δ^2)) 6 M Y)
    (ha : 0 ≤ a) (h : Size (Icc 0 (δ^2)) 6 a (U-Y)) :
    Size (Icc 0 (δ^2)) 6 (a / 2) (turn A (δ^2) U - turn A (δ^2) Y) := by
  intro i k t ht
  simp only [Pi.sub_apply, turn, add_sub_add_left_eq_sub]
  rw [heat_sub (sq_nonneg _) k (qreg hu hu' i k) (qreg hy hy' i k)]
  have hc := cost_nonneg 6
  have hb := (bp 6 k).le
  apply (heat_small hδ ht (fun _ hh => quad_diff hu' hy' h i k hh) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg ha hb)]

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

lemma fixed_point (hA : ∀ i k, ‖A i k‖ ≤ (M/2) * b 6 k)
    (hcon : ∀ i k, conj (A i k) = A i (-k)) (hm : 0 ≤ M)
    (hδ : 0 < δ) (hs : δ * (24*M*cost 6) ≤ 1/2) :
    ∃ U, Fixed A (δ^2) U ∧ Ready (Icc 0 (δ^2)) U ∧
      Size (Icc 0 (δ^2)) 6 M U ∧ Symm (Icc 0 (δ^2)) U := by
  let D := Icc 0 (δ^2)
  let F (n : ℕ) := (turn A (δ^2))^[n] 0
  have step (n : ℕ) : F (n+1) = turn A (δ^2) (F n) := Function.iterate_succ_apply' _ _ _
  have good (n) : Ready D (F n) ∧ Size D 6 M (F n) ∧ Symm D (F n) := by
    induction n with
    | zero =>
      refine ⟨fun i k => continuousOn_const, fun i k t _ => ?_, fun i k t _ => ?_⟩
      · simpa [F] using mul_nonneg hm (bp 6 k).le
      · simp [F]
    | succ n ih =>
      rw [step]
      exact ⟨turn_ready ih.1 ih.2.1, turn_ball hA hm hδ hs ih.2.1,
        turn_symm hcon ih.2.2 ih.1 ih.2.1⟩
  have inc (n) : Size D 6 (M*(1/2)^n) (F n - F (n+1)) := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one, show F 0 = 0 from rfl, zero_sub]
      intro i k t ht
      simpa using (good 1).2.1 i k t ht
    | succ n ih =>
      rw [step n, step (n+1), pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
      exact turn_diff A hm hδ hs (good n).1 (good (n+1)).1
        (good n).2.1 (good (n+1)).2.1 (by positivity) ih
  let U : V := fun i k t => limUnder atTop (fun n => F n i k t)
  have dg (i k t) (ht : t ∈ D) (n : ℕ) :
      dist (F n i k t) (F (n+1) i k t) ≤ M*b 6 k*(1/2)^n := by
    rw [dist_eq_norm, mul_right_comm]
    exact inc n i k t ht
  have lim (i k t) (ht : t ∈ D) : Tendsto (fun n => F n i k t) atTop (𝓝 (U i k t)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric _ _ (by norm_num) (dg i k t ht)))
  have err (n) : Size D 6 (2*M*(1/2)^n) (F n-U) := by
    intro i k t ht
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
      filter_upwards [(show Tendsto (fun n : ℕ => 2*M*(1/2)^n * b 6 k) atTop (𝓝 0) by
        simpa using small.mul_const (b 6 k)).eventually (gt_mem_nhds hε)] with n hn t ht
      rw [dist_comm,dist_eq_norm]
      exact (err n i k t ht).trans_lt hn
    exact hh.continuousOn (Eventually.frequently (Eventually.of_forall fun n => (good n).1 i k))
  have bu : Size D 6 M U := fun i k t ht => le_of_tendsto (lim i k t ht).norm
    (Eventually.of_forall fun n => (good n).2.1 i k t ht)
  refine ⟨U, ?_, reg, bu, fun i k t ht => tendsto_nhds_unique
    (Complex.continuous_conj.continuousAt.tendsto.comp (lim i k t ht))
    ((lim i (-k) t ht).congr' (Eventually.of_forall fun n => ((good n).2.2 i k t ht).symm))⟩
  intro i k t ht
  apply tendsto_nhds_unique ((lim i k t ht).comp (tendsto_add_atTop_nat 1))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (show Tendsto (fun n : ℕ => 2*M*(1/2)^n / 2 * b 6 k) atTop (𝓝 0) by
      simpa using (small.div_const 2).mul_const (b 6 k))
  change dist (F (n+1) i k t) _ ≤ _
  rw [step,dist_eq_norm]
  exact turn_diff A hm hδ hs (good n).1 reg (good n).2.1 bu (by positivity) (err n) i k t ht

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
    Rapid D (LocalFlow.mult m u) := by
  refine ⟨fun k => continuousOn_const.mul (hu.1 k),fun n => ?_⟩
  obtain ⟨a,ha,h⟩ := hu.2 (n+1)
  refine ⟨8*a,by positivity,fun k t ht => ?_⟩
  rw [LocalFlow.mult,norm_mul]
  have hw := posW k
  apply (mul_le_mul (hm k) (h k t ht) (norm_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm,b_shift]

lemma Times.mult {m : K → ℂ} (hu : Times D n u) (hm : ∀ k, ‖m k‖ ≤ 8*W k) :
    Times D n (LocalFlow.mult m u) := by
  induction n generalizing u with
  | zero => exact hu.fast.mult hm
  | succ n ih =>
    obtain ⟨h,d,hd,he⟩ := hu
    exact ⟨h.mult hm,LocalFlow.mult m d,ih hd,fun k t ht => (he k t ht).const_mul _⟩

lemma Times.diff (hu : Times D n u) (i : J) : Times D n (LocalFlow.diff i u) :=
  hu.mult (fun k => by rw [zn]; exact high_w k i)

def total (f : J → S) : S := fun k t => ∑ i, f i k t

lemma times_sum {f : J → S} (h : ∀ i, Times D n (f i)) : Times D n (total f) := by
  rw [show total f = f 0 + f 1 + f 2 by funext k t; simp [total,Fin.sum_univ_three]]
  exact ((h 0).add (h 1)).add (h 2)

lemma Rapid.cv (hu : Rapid D u) (hv : Rapid D v) : Rapid D (LocalFlow.cv u v) := by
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

lemma Rapid.diff (hu : Rapid D u) (i : J) : Rapid D (LocalFlow.diff i u) :=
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

lemma solve_modes (hA : Fast A) (hr : ∀ i k, conj (A i k) = A i (-k))
    (hd : ∀ k, ∑ i, z k i * A i k = 0) :
    ∃ T > 0, ∃ U, Flow T U ∧ ∀ i k, U i k 0 = A i k := by
  obtain ⟨a,ha,h⟩ := hA 6
  let M := 2*a
  have hm : 0 ≤ M := by unfold M; positivity
  have hc := cost_nonneg 6
  let δ := 1 / (2*(24*M*cost 6+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : δ * (24*M*cost 6) ≤ 1/2 := by
    unfold δ
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have ha' : ∀ i k, ‖A i k‖ ≤ M/2 * b 6 k := by simpa [M] using h
  obtain ⟨U,hf,hu,hb,hc'⟩ := fixed_point ha' hr hm hδ hs
  refine ⟨δ^2,by positivity,U,⟨?_,hc',fun k _ ht => fixed_div hf hu hb hd k ht,
    fun i k _ ht => fixed_deriv hf hu hb i k ht⟩,fixed_zero hf (sq_nonneg _)⟩
  have h0 := fast_solution hf hδ hA hu hb hm
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => exact fun i => ⟨h0 i,rhs U i,times_rhs (convex_Icc _ _) ih i,
      fun k _ ht => fixed_deriv hf hu hb i k ht⟩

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

lemma time (h : Flow T U) (x : X) (ht : t ∈ Ico 0 T) :
    derivWithin (vel U x) (Ici 0) t = vel (rhs U) x t := by
  let a (s : ℝ) := fun i => (synth (U i) x s).re
  let b := fun i => (synth (rhs U i) x t).re
  have ha : HasDerivWithinAt a b (Ici 0) t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
      (temporal (h.reg 0 i).fast (times_rhs (convex_Icc _ _) (h.reg 0) i).fast (h.ode i) x ht)
  have hh : HasDerivWithinAt (vel U x) (vel (rhs U) x t) (Ici 0) t :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)).symm.hasFDerivAt.comp_hasDerivWithinAt t ha
  exact hh.derivWithin (uniqueDiffOn_Ici 0 t ht.1)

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

lemma Smooth.fibre (h : Smooth g) {x y : X} (he : wrap x = wrap y) : g x = g y := by
  have hp (i : J) : Function.Periodic g ((-x+y) i • e i) := by
    have hi : (↑(x i) : UnitAddCircle) = ↑(y i) := congrFun he i
    obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hi)
    have h1 : Function.Periodic g (e i) := fun a => h.per a i
    change Function.Periodic g ((-x i+y i) • e i)
    rw [← hm, zsmul_eq_mul,mul_one,Int.cast_smul_eq_zsmul]
    exact h1.zsmul m
  have h1 := ((hp 0).add_period (hp 1)).add_period (hp 2)
  have hh := Flow.basis_sum (-x+y)
  rw [Fin.sum_univ_three] at hh
  rw [hh] at h1
  simpa using (h1 x).symm

lemma Smooth.wrap (h : Smooth g) (x : X) : descend g (LocalFlow.wrap x) = g x :=
  h.fibre (wrap_quot.surjective.hasRightInverse.choose_spec _)

lemma Smooth.cont (h : Smooth g) : Continuous (descend g) := by
  apply wrap_quot.continuous_iff.mpr
  rw [show descend g ∘ LocalFlow.wrap = g by exact funext h.wrap]
  exact h.reg.continuous

lemma Smooth.directional (h : Smooth g) (i : J) : Smooth (partialX g i) := by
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

lemma tor_int {F : Tor → ℂ} (h : Continuous F) : Integrable F :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma haar_deriv {F G : Tor → ℂ} (hc : Continuous F) (hd : Continuous G)
    (i : J) (he : ∀ x : X, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => F (wrap (x+s • e i))) (G (wrap (x+t • e i))) t) :
    ∫ y, G y = 0 := by
  let H (f : Tor → ℂ) (s : ℝ) (y : Tor) := f (y + wrap (s • e i))
  have h1 (s) : Continuous (H F s) := hc.comp (continuous_id.add continuous_const)
  have h2 (s) : Continuous (H G s) := hd.comp (continuous_id.add continuous_const)
  let d : C(Tor,ℂ) := ⟨G,hd⟩
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := H F) (F' := H G) (bound := fun _ => ‖d‖)
    (univ_mem : univ ∈ 𝓝 (0:ℝ))
    (Eventually.of_forall fun s => (h1 s).aestronglyMeasurable) (tor_int (h1 0))
    (h2 0).aestronglyMeasurable
    (Eventually.of_forall fun y s _ => d.norm_coe_le_norm (y + wrap (s • e i)))
    (integrable_const _) (Eventually.of_forall (fun y s _ => by
      obtain ⟨x,rfl⟩ := wrap_quot.surjective y
      simpa only [wrap_add,H] using he x s))
  have h3 (f : Tor → ℂ) (s : ℝ) : ∫ y, H f s y = ∫ y, f y :=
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
  have hv : Continuous V := (mFourier _).continuous.mul (h.directional i).cont
  have he : (∫ y, (V y - z k i * F y)) = 0 := by
    apply haar_deriv hf (hv.sub (continuous_const.mul hf)) i
    intro x t
    have hl : HasDerivAt (fun s : ℝ => x+s • e i) (e i) t := by
      simpa using ((hasDerivAt_id' t).smul_const (e i)).const_add x
    have hd := ((h.reg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl)
    have hz : z (-k) i = -z k i := by simp [z,w]
    simp only [Pi.sub_apply,Pi.mul_apply,F,V,wave_wrap,h.wrap,(h.directional i).wrap]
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
    obtain ⟨C,hC,hc⟩ := ih (h.directional i)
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
  have he := (hasSum_mFourier_series_apply_of_summable hh (LocalFlow.wrap x)).tsum_eq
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
    (fun i _ => tor_int ((mFourier _).continuous.mul ((component_smooth h i).directional i).cont))]
  simp only [descend,← Finset.mul_sum,hz,mul_zero,integral_zero]

lemma data_init (h : InitialVelocityConditionPeriodic v₀)
    (hi : ∀ i k, U i k 0 = data v₀ i k) (x : X) : vel U x 0 = v₀ x := by
  ext i
  change (synth (U i) x 0).re = _
  simp only [synth,hi,data,(component_smooth h i).recover,component,Complex.ofReal_re]

end LocalFlow

open LocalFlow in
theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H1_R1.H2 := by
  intro u₀ h
  obtain ⟨T,hT,U,hu,hi⟩ := solve_modes (data_fast h) (data_real u₀) (data_div h)
  have hs : box (Ico 0 T) ⊆ box (Icc 0 T) := prod_mono Subset.rfl Ico_subset_Icc_self
  refine ⟨T,hT,vel U,pr U,fun x _ ht => hu.pde x ht,
    fun x _ ht => hu.divergence_zero x ⟨ht.1,ht.2.le⟩,data_init h hi,
    hu.smooth.mono hs,hu.smooth_p.mono hs,?_,?_⟩
  · intro t _ x j
    ext i
    exact congrArg Complex.re (synth_per (U i) t x j)
  · intro t _ x j
    exact congrArg Complex.re (synth_per (pressure U) t x j)
