import OMAReductions.R_arxiv_2603_29973_R2
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
A double integral for each of the three series of Sun, Conjecture 2.1.
Uses the polynomial recurrence and enclosure theorem of the imported R2.
Source https://arxiv.org/abs/2603.29973, section 2.

Each power of a cosine-linear factor integrates to a generalized central
trinomial coefficient times pi. The two exponents account for the constant
and linear parts of the central binomial generating function. Since the
binomial argument has norm at most one half, both integrations commute
with the series. The new problems ask for algebraic period evaluations.
-/

open Real MeasureTheory OMA.S_arxiv_2603_29973
namespace OMA.R_arxiv_2603_29973_R2_H2_R1

/-- Sun X1 as a period over a square with two cosine coordinates. -/
def H1 : Prop :=
  let X (x : ℝ) := ((1:ℤ):ℂ) + (Real.sqrt 48:ℂ)*Complex.I*(Real.cos x:ℂ)
  let Y (y : ℝ) := ((8:ℤ):ℂ) + (Real.sqrt 12:ℂ)*Complex.I*(Real.cos y:ℂ)
  let Z (x y : ℝ) := 1 + -4 * (X x * Y y ^ 2 / (((76:ℝ)^2):ℂ))
  (∫ x in (0:ℝ)..π, ∫ y in (0:ℝ)..π,
    (((5:ℤ):ℂ)-((24:ℤ):ℂ)/2)*Z x y ^ ((-1/2):ℂ) +
      (((24:ℤ):ℂ)/2)*Z x y ^ ((-3/2):ℂ)) =
        (π:ℂ)^2 * ((Real.sqrt (38 * (120 + 73 * Real.sqrt 3)) / (6 * Real.pi) : ℝ):ℂ)

/-- Sun X2 as a period over a square with two cosine coordinates. -/
def H2 : Prop :=
  let X (x : ℝ) := ((8:ℤ):ℂ) + (Real.sqrt 36:ℂ)*Complex.I*(Real.cos x:ℂ)
  let Y (y : ℝ) := ((7:ℤ):ℂ) + (Real.sqrt 36:ℂ)*Complex.I*(Real.cos y:ℂ)
  let Z (x y : ℝ) := 1 + -4 * (X x * Y y ^ 2 / ((-((85:ℝ)^2)):ℂ))
  (∫ x in (0:ℝ)..π, ∫ y in (0:ℝ)..π,
    (((136:ℤ):ℂ)-((585:ℤ):ℂ)/2)*Z x y ^ ((-1/2):ℂ) +
      (((585:ℤ):ℂ)/2)*Z x y ^ ((-3/2):ℂ)) =
        (π:ℂ)^2 * ((85 * Real.sqrt 255 / (6 * Real.pi) : ℝ):ℂ)

/-- Sun X3 as a period over a square with two cosine coordinates. -/
def H3 : Prop :=
  let X (x : ℝ) := ((19:ℤ):ℂ) + (Real.sqrt 80:ℂ)*Complex.I*(Real.cos x:ℂ)
  let Y (y : ℝ) := ((9:ℤ):ℂ) + (Real.sqrt 20:ℂ)*Complex.I*(Real.cos y:ℂ)
  let Z (x y : ℝ) := 1 + -4 * (X x * Y y ^ 2 / ((-((202:ℝ)^2)):ℂ))
  (∫ x in (0:ℝ)..π, ∫ y in (0:ℝ)..π,
    (((3:ℤ):ℂ)-((16:ℤ):ℂ)/2)*Z x y ^ ((-1/2):ℂ) +
      (((16:ℤ):ℂ)/2)*Z x y ^ ((-3/2):ℂ)) =
        (π:ℂ)^2 * ((43 * Real.sqrt 101 / (75 * Real.pi) : ℝ):ℂ)

/-- The factor -4 absorbs both the sign and the powers of two. -/
lemma scaled_choose (w : ℂ) (f : ℕ → ℂ) (f0 : f 0 = 1)
    (step : ∀ n : ℕ, (n+1:ℂ)*f (n+1) = f n*(w-n)*(-4)) (n : ℕ) :
    Ring.choose w n * (-4:ℂ)^n = f n := by
  induction n with
  | zero => rw [Ring.choose_zero_right, pow_zero, f0, mul_one]
  | succ n ih =>
    have hrec := Ring.choose_smul_choose w (show n ≤ n+1 by omega)
    rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_succ, Nat.add_sub_cancel_left,
      Ring.choose_one_right] at hrec
    apply mul_left_cancel₀ (show (n+1:ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
    rw [step, ← ih, pow_succ, ← mul_assoc (n+1:ℂ), hrec]
    ring

lemma binomial_sum (w z : ℂ) (hz : ‖-4*z‖ < 1) (f : ℕ → ℂ) (f0 : f 0 = 1)
    (step : ∀ n : ℕ, (n+1:ℂ)*f (n+1) = f n*(w-n)*(-4)) :
    HasSum (fun n : ℕ => f n * z^n) ((1 + -4*z)^w) := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := w)).hasSum
    (y := -4*z) (by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
      simpa [Metric.mem_ball] using hz)
  simp only [zero_add] at h
  refine h.congr_fun ?_
  intro n
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, mul_pow, ← mul_assoc,
    scaled_choose w f f0 step]

lemma central_rec (n : ℕ) :
    (n+1:ℂ) * (Nat.centralBinom (n+1) : ℂ) = 2*(2*n+1)*(Nat.centralBinom n : ℂ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

/-- Sum the linear weight without termwise differentiation. -/
lemma weighted_binomial (a b z : ℂ) (hz : ‖-4*z‖ < 1) :
    HasSum (fun k : ℕ => (a*k+b)*(Nat.centralBinom k:ℂ)*z^k)
      ((b-a/2)*(1 + -4*z)^((-1/2):ℂ) + (a/2)*(1 + -4*z)^((-3/2):ℂ)) := by
  have u := binomial_sum (-1/2) z hz (fun n => Nat.centralBinom n) (by simp) (by
    intro n
    rw [central_rec]
    ring)
  have v := binomial_sum (-3/2) z hz (fun n => (2*n+1:ℂ)*(Nat.centralBinom n:ℂ))
    (by simp) (by
      intro n
      rw [Nat.cast_succ, mul_left_comm, central_rec]
      ring)
  refine ((u.mul_left (b-a/2)).add (v.mul_left (a/2))).congr_fun ?_
  intro n
  ring

lemma cosine_step (p w : ℂ) (n : ℕ) :
    let X (t : ℝ) := p + w * (Real.cos t : ℂ)
    (n+2:ℂ) * (∫ t in (0:ℝ)..π, X t^(n+2)) =
      (2*n+3:ℂ)*p * (∫ t in (0:ℝ)..π, X t^(n+1)) -
      (n+1:ℂ)*(p^2-w^2) * (∫ t in (0:ℝ)..π, X t^n) := by
  intro X
  let G (t : ℝ) := w * (Real.sin t : ℂ) * X t^(n+1)
  let D (t : ℝ) := (n+2:ℂ)*X t^(n+2) - (2*n+3:ℂ)*p*X t^(n+1) +
    (n+1:ℂ)*(p^2-w^2)*X t^n
  have hX : Continuous X := by unfold X; fun_prop
  have deriv (t : ℝ) : HasDerivAt G (D t) t := by
    have hx : HasDerivAt X (w * ((-Real.sin t : ℝ) : ℂ)) t :=
      ((Real.hasDerivAt_cos t).ofReal_comp.const_mul w).const_add p
    have dg := ((Real.hasDerivAt_sin t).ofReal_comp.const_mul w).mul (hx.pow (n+1))
    refine dg.congr_deriv ?_
    have trig : (Real.sin t:ℂ)^2 + (Real.cos t:ℂ)^2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq t
    simp only [D, Pi.pow_apply, Nat.cast_add, Nat.cast_one, Complex.ofReal_neg]
    rw [Nat.add_sub_cancel, pow_succ (X t) (n+1), pow_succ (X t) n]
    generalize X t ^ n = V
    unfold X
    linear_combination -(n+1:ℂ)*w^2*V * trig
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
    (fun t _ => deriv t) (by apply Continuous.intervalIntegrable; unfold D; fun_prop)
  have z : G π - G 0 = 0 := by simp [G]
  rw [z] at eq
  unfold D at eq
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at eq
  · linear_combination eq
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- All cosine moments are fixed by the three-term recurrence. -/
lemma moment_by_recurrence (p w : ℂ) (T : ℕ → ℂ)
    (h0 : T 0 = 1) (h1 : T 1 = p)
    (step : ∀ n : ℕ, (n+2:ℂ)*T (n+2) =
       (2*n+3:ℂ)*p*T (n+1) - (n+1:ℂ)*(p^2-w^2)*T n)
    (k : ℕ) :
    (∫ t in (0:ℝ)..π, (p+w*(Real.cos t:ℂ))^k) = (π:ℂ)*T k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [h0]
    simp [intervalIntegral.integral_const, Complex.real_smul]
  | one =>
    rw [h1]
    simp only [pow_one]
    rw [intervalIntegral.integral_add intervalIntegrable_const
        (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_const]
    simp [Complex.real_smul]
  | more n h g =>
    have eq := cosine_step p w n
    dsimp only at eq
    rw [h,g] at eq
    apply mul_left_cancel₀ (show (n+2:ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero (n+1))
    rw [eq, mul_left_comm (n+2:ℂ), step n]
    ring

lemma through_integral (F : ℕ → ℝ → ℂ) (g : ℝ → ℂ) (B : ℕ → ℝ)
    (c : ∀ k, Continuous (F k)) (b : ∀ k x, ‖F k x‖ ≤ B k) (s : Summable B)
    (lim : ∀ x, HasSum (fun k => F k x) (g x)) :
    HasSum (fun k => ∫ x in (0:ℝ)..π, F k x) (∫ x in (0:ℝ)..π, g x) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := F) (fun k _ => B k) (fun k => (c k).aestronglyMeasurable)
    (fun k => ae_of_all _ fun x _ => b k x)
    (ae_of_all _ fun _ _ => s) intervalIntegrable_const (ae_of_all _ fun x _ => lim x)

/-- Integrate two separated factors with one summable bound, avoiding any
    regularity assumption on the final closed form. -/
lemma double_average (X Y : ℕ → ℝ → ℂ) (g : ℝ → ℝ → ℂ) (B : ℕ → ℝ)
    (cx : ∀ k, Continuous (X k)) (cy : ∀ k, Continuous (Y k))
    (b : ∀ k x y, ‖X k x * Y k y‖ ≤ B k) (s : Summable B)
    (lim : ∀ x y, HasSum (fun k => X k x * Y k y) (g x y)) :
    HasSum (fun k => (∫ x in (0:ℝ)..π, X k x) * (∫ y in (0:ℝ)..π, Y k y))
      (∫ x in (0:ℝ)..π, ∫ y in (0:ℝ)..π, g x y) := by
  let F (k : ℕ) (x : ℝ) := X k x * (∫ y in (0:ℝ)..π, Y k y)
  have inner (x : ℝ) : HasSum (fun k => F k x) (∫ y in (0:ℝ)..π, g x y) := by
    have hi := through_integral (fun k y => X k x * Y k y) (g x) B
      (fun k => continuous_const.mul (cy k)) (fun k => b k x) s (lim x)
    simpa only [intervalIntegral.integral_const_mul, F] using hi
  have bb (k : ℕ) (x : ℝ) : ‖F k x‖ ≤ B k * π := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π)
      (f := fun y => X k x * Y k y) (C := B k) (fun y _ => b k x y)
    simpa only [intervalIntegral.integral_const_mul, sub_zero, abs_of_pos Real.pi_pos, F] using h
  have h := through_integral F (fun x => ∫ y in (0:ℝ)..π, g x y)
    (fun k => B k * π) (fun k => (cx k).mul continuous_const) bb (s.mul_right π) inner
  simpa only [F, intervalIntegral.integral_mul_const] using h

lemma summable_bound (a b : ℂ) :
    Summable (fun k : ℕ => (‖a‖ * (k:ℝ) + ‖b‖) * (1/2:ℝ)^k) := by
  have ss := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  have st := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simpa only [pow_one, add_mul, mul_assoc] using (ss.mul_left ‖a‖).add (st.mul_left ‖b‖)

lemma kernel_bound (a b z : ℂ) (hz : ‖-4*z‖ ≤ 1/2) (k : ℕ) :
    ‖(a*k+b)*(Nat.centralBinom k:ℂ)*z^k‖ ≤ (‖a‖ * (k:ℝ) + ‖b‖) * (1/2:ℝ)^k := by
  have q : 4*‖z‖ ≤ (1/2:ℝ) := by simpa [norm_mul] using hz
  have ht := norm_add_le (a*(k:ℂ)) b
  rw [norm_mul, Complex.norm_natCast] at ht
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, mul_assoc]
  apply mul_le_mul ht _ (by positivity) (by positivity)
  calc
    _ ≤ (4:ℝ)^k * ‖z‖^k := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.centralBinom_le_four_pow k
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) q k

/-- A double integral evaluation is equivalent to the series evaluation. -/
lemma period_iff (a b D v : ℂ) (X Y : ℝ → ℂ) (u w : ℕ → ℂ)
    (cx : Continuous X) (cy : Continuous Y)
    (mx : ∀ n, (∫ t in (0:ℝ)..π, X t ^ n) = (π:ℂ)*u n)
    (my : ∀ n, (∫ t in (0:ℝ)..π, Y t ^ n) = (π:ℂ)*w n)
    (small : ∀ x y, ‖-4 * (X x * Y y ^ 2 / D)‖ ≤ 1/2) :
    ((∫ x in (0:ℝ)..π, ∫ y in (0:ℝ)..π,
      (b-a/2)*(1 + -4 * (X x * Y y ^ 2 / D))^((-1/2):ℂ) +
        (a/2)*(1 + -4 * (X x * Y y ^ 2 / D))^((-3/2):ℂ)) = (π:ℂ)^2 * v) ↔
    HasSum (fun k : ℕ => (a*k+b)*(Nat.centralBinom k:ℂ)*u k*w (2*k) / D^k) v := by
  let Z (x y : ℝ) := X x * Y y ^ 2 / D
  let K (x y : ℝ) := (b-a/2)*(1 + -4 * Z x y)^((-1/2):ℂ) +
    (a/2)*(1 + -4 * Z x y)^((-3/2):ℂ)
  let A (k : ℕ) := (a*k+b)*(Nat.centralBinom k:ℂ) / D^k
  let F (k : ℕ) (x : ℝ) := A k * X x^k
  let G (k : ℕ) (y : ℝ) := Y y^(2*k)
  have factor (k : ℕ) (x y : ℝ) :
      F k x * G k y = (a*k+b)*(Nat.centralBinom k:ℂ) * Z x y ^ k := by
    dsimp only [F,G,A,Z]
    rw [div_pow, mul_pow, pow_mul (Y y)]
    ring
  have big := double_average F G K _ (by intro k; unfold F; fun_prop)
    (by intro k; unfold G; fun_prop)
    (fun k x y => by rw [factor]; exact kernel_bound a b (Z x y) (small x y) k)
    (summable_bound a b)
    (fun x y => (weighted_binomial a b (Z x y) (lt_of_le_of_lt (small x y)
      (by norm_num))).congr_fun (fun k => factor k x y))
  let J : ℂ := ∫ x in (0:ℝ)..π, ∫ y in (0:ℝ)..π, K x y
  have pi2 : (π:ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have limit : HasSum
      (fun k : ℕ => (a*k+b)*(Nat.centralBinom k:ℂ)*u k*w (2*k) / D^k)
      (J / (π:ℂ)^2) := by
    refine (big.div_const ((π:ℂ)^2)).congr_fun ?_
    intro k
    dsimp only [F,G,A]
    rw [intervalIntegral.integral_const_mul, mx k, my (2*k)]
    apply (eq_div_iff pi2).mpr
    ring
  change J = (π:ℂ)^2 * v ↔ _
  constructor
  · intro val
    rwa [val, mul_div_cancel_left₀ _ pi2] at limit
  · intro h
    rw [mul_comm]
    exact (div_eq_iff pi2).mp (limit.unique h)

lemma cosine_bound (p r t : ℝ) :
    ‖(p:ℂ) + (r:ℂ) * Complex.I * (Real.cos t:ℂ)‖ ^ 2 ≤ p^2 + r^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  have trig := Real.sin_sq_add_cos_sq t
  have le : Real.cos t^2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin t)]
  linarith only [mul_le_mul_of_nonneg_left le (sq_nonneg r)]

lemma disk_bound (x y : ℂ) (d A B : ℝ) (hd : 0 < |d|) (ha : 0 ≤ A)
    (hx : ‖x‖^2 ≤ A^2) (hy : ‖y‖^2 ≤ B) (h : 8*A*B ≤ |d|) :
    ‖-4 * (x * y^2 / (d:ℂ))‖ ≤ 1/2 := by
  have hl : ‖x‖ ≤ A := by nlinarith [norm_nonneg x]
  have le := mul_le_mul hl hy (sq_nonneg _) ha
  rw [norm_mul, norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  norm_num
  rw [← mul_div_assoc, div_le_iff₀ hd]
  linarith only [h,le]

/-- Combine the R2 polynomial recurrence with integration by parts. -/
lemma trinomial_moment (p q : ℤ) (r : ℝ) (hr : r^2 = -4*(q:ℝ)) (n : ℕ) :
    (∫ t in (0:ℝ)..π, ((p:ℂ) + (r:ℂ) * Complex.I * (Real.cos t:ℂ))^n) =
      (π:ℂ) * (trinomial n p q : ℂ) := by
  apply moment_by_recurrence (p:ℂ) ((r:ℂ)*Complex.I)
    (fun k => (trinomial k p q : ℂ))
  · simp [trinomial]
  · have v : trinomial 1 p q = p := by
      simp [trinomial, Polynomial.coeff_add, Polynomial.coeff_X_pow]
      rw [← Polynomial.C_eq_intCast q, Polynomial.coeff_C_succ]
    rw [v]
  · intro k
    have rr : (r:ℂ)^2 = -4*(q:ℂ) := by exact_mod_cast hr
    have w : ((r:ℂ)*Complex.I)^2 = 4*(q:ℂ) := by
      rw [mul_pow, rr, Complex.I_sq]
      ring
    rw [w]
    have e := congrArg (fun x : ℤ => (x:ℂ))
      (OMA.R_arxiv_2603_29973_R2.recurrence k p q)
    push_cast at e
    exact e

/-- This includes both directions, so the new steps are necessary as well. -/
lemma sun_period (a b c d e f : ℤ) (D v r s A B : ℝ)
    (hr : r^2 = -4*(d:ℝ)) (hs : s^2 = -4*(f:ℝ))
    (ha : 0 ≤ A) (hA : (c:ℝ)^2 - 4*d = A^2) (hB : (e:ℝ)^2 - 4*f = B)
    (hd : 0 < |D|) (hle : 8*A*B ≤ |D|) :
    (let X (x : ℝ) := (c:ℂ) + (r:ℂ)*Complex.I*(Real.cos x:ℂ)
     let Y (y : ℝ) := (e:ℂ) + (s:ℂ)*Complex.I*(Real.cos y:ℂ)
     let Z (x y : ℝ) := 1 + -4 * (X x * Y y ^ 2 / (D:ℂ))
     (∫ x in (0:ℝ)..π, ∫ y in (0:ℝ)..π,
        ((b:ℂ)-(a:ℂ)/2)*Z x y ^ ((-1/2):ℂ) + ((a:ℂ)/2)*Z x y ^ ((-3/2):ℂ)) =
          (π:ℂ)^2 * (v:ℂ)) ↔
    HasSum (term a b c d e f D) v := by
  let X (x : ℝ) := (c:ℂ) + (r:ℂ)*Complex.I*(Real.cos x:ℂ)
  let Y (y : ℝ) := (e:ℂ) + (s:ℂ)*Complex.I*(Real.cos y:ℂ)
  have small (x y : ℝ) : ‖-4 * (X x * Y y ^ 2 / (D:ℂ))‖ ≤ 1/2 := by
    apply disk_bound (X x) (Y y) D A B hd ha _ _ hle
    · have h := cosine_bound (c:ℝ) r x
      rw [hr, Complex.ofReal_intCast] at h
      exact h.trans (by linarith)
    · have h := cosine_bound (e:ℝ) s y
      rw [hs, Complex.ofReal_intCast] at h
      exact h.trans (by linarith)
  have eq : (fun k : ℕ => ((term a b c d e f D k:ℝ):ℂ)) =
      (fun k : ℕ => ((a:ℂ)*k+b)*(Nat.centralBinom k:ℂ)*(trinomial k c d:ℂ)*
        (trinomial (2*k) e f:ℂ)/(D:ℂ)^k) := by
    funext k
    unfold term
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_natCast, Nat.centralBinom]
  rw [← Complex.hasSum_ofReal, eq]
  exact period_iff a b D v X Y (fun n => (trinomial n c d : ℂ))
    (fun n => (trinomial n e f : ℂ))
    (by unfold X; fun_prop) (by unfold Y; fun_prop)
    (trinomial_moment c d r hr) (trinomial_moment e f s hs) small

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_29973_R2.H2 := by
  intro h1 h2 h3
  apply OMA.R_arxiv_2603_29973_R2.enclosures_necessary
  refine ⟨?_,?_,?_⟩
  · apply (sun_period 24 5 1 (-12) 8 (-3) ((76:ℝ)^2) (Real.sqrt (38 * (120 + 73 * Real.sqrt 3)) / (6 * Real.pi)) (Real.sqrt 48) (Real.sqrt 12) 7 76
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp
    simpa only [H1, Complex.ofReal_pow] using h1
  · apply (sun_period 585 136 8 (-9) 7 (-9) (-((85:ℝ)^2)) (85 * Real.sqrt 255 / (6 * Real.pi)) (Real.sqrt 36) (Real.sqrt 36) 10 85
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp
    simpa only [H2, Complex.ofReal_pow, Complex.ofReal_neg] using h2
  · apply (sun_period 16 3 19 (-20) 9 (-5) (-((202:ℝ)^2)) (43 * Real.sqrt 101 / (75 * Real.pi)) (Real.sqrt 80) (Real.sqrt 20) 21 101
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp
    simpa only [H3, Complex.ofReal_pow, Complex.ofReal_neg] using h3

end OMA.R_arxiv_2603_29973_R2_H2_R1
