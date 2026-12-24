import OMAReductions.R_wp_skolem_problem_R1_H2_R1

/-!
# Skolem problem for normalized recurrences of order two without integral splitting

Let `u (n+2) = a * u n + b * u (n+1)` with `a ≠ 0`, `u 0 ≠ 0`, `u 1 ≠ 0`, and assume that
`b * b + 4 * a` is not a perfect square. Put `N = u1² - b u0 u1 - a u0²` and `T = 2 u1 - b u0`.
Then `N ≠ 0`, and if the sequence has a zero, it has a zero with index at most
`|T * T| + 2 * |N| + 6`. The decision procedure is a bounded search.

Proof of the bound. In `ℤ[ω]`, `ω² = a + b ω`, the element `α ω ^ n` with `α = (u1 - b u0) + u0 ω`
has `ω`-coordinate `u n`. If `u n = 0`, then `α ω ^ n` is an integer `ζ` with `ζ² = N (-a) ^ n`,
and `N² ω ^ (2 n) = ζ² β²` for the conjugate `β` of `α`. The trace gives
`N * V (2 n) = (-a) ^ n * (T² - 2 N)` for the Lucas sequence `V`. Write `a = g A`,
`b² = g P` with `g = gcd (a, b²)`. Then `V (2 n) = g ^ n * t n` for an integer sequence `t` with
`t n ≡ P ^ n` modulo `A`, and `N * t n = (-A) ^ n * (T² - 2 N)`.

* `|A| ≥ 2`: `A ^ n` divides `N`, thus `n < 2 ^ n ≤ |N|`.
* `|A| = 1`, `b = 0`: the sequence has no zero.
* `|A| = 1`, `P + 2 A ≥ 3`: `t n ≥ n + 2` and `|t n| ≤ |T² - 2 N|`.
* `|A| = 1`, `P + 2 A ≤ 2`: then `b² = -a`, `-2 a` or `-3 a`, and the sequence satisfies
  `u (n + k) = c * u n` with `k = 3, 4, 6` and `c ≠ 0`; a zero occurs before index `k`.
-/

open OMA.S_wp_skolem_problem

namespace OMA.Sk2

/-! ### Two-term linear recurrences -/

/-- The pair `(v n, v (n+1))` for `v (n+2) = c0 * v n + c1 * v (n+1)`, `v 0 = x0`, `v 1 = x1`. -/
noncomputable def lin2 (c0 c1 x0 x1 : ℤ) (n : ℕ) : ℤ × ℤ :=
  Nat.rec (motive := fun _ => ℤ × ℤ) (x0, x1) (fun _ w => (w.2, c0 * w.1 + c1 * w.2)) n

/-- The solution of the recurrence. -/
noncomputable def L (c0 c1 x0 x1 : ℤ) (n : ℕ) : ℤ := (lin2 c0 c1 x0 x1 n).1

theorem L_zero (c0 c1 x0 x1 : ℤ) : L c0 c1 x0 x1 0 = x0 := rfl

theorem L_one (c0 c1 x0 x1 : ℤ) : L c0 c1 x0 x1 1 = x1 := rfl

theorem L_step (c0 c1 x0 x1 : ℤ) (n : ℕ) :
    L c0 c1 x0 x1 (n+2) = c0 * L c0 c1 x0 x1 n + c1 * L c0 c1 x0 x1 (n+1) := rfl

theorem twoStep {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (step : ∀ n, P n → P (n+1) → P (n+2)) : ∀ n, P n := by
  have pair : ∀ n, P n ∧ P (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, step n ih.1 ih.2⟩
  exact fun n => (pair n).1

theorem L_unique {c0 c1 : ℤ} {v : ℕ → ℤ} (hv : ∀ n, v (n+2) = c0 * v n + c1 * v (n+1)) :
    ∀ n, v n = L c0 c1 (v 0) (v 1) n := by
  have key : ∀ n, v n = L c0 c1 (v 0) (v 1) n ∧ v (n+1) = L c0 c1 (v 0) (v 1) (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e := hv n
      have s := L_step c0 c1 (v 0) (v 1) n
      rw [ih.1, ih.2] at e
      exact e.trans s.symm
  exact fun n => (key n).1

/-! ### The quadratic ring -/

/-- The integer `c` as an element of the quadratic ring. -/
def cst (a b c : ℤ) : QuadraticAlgebra ℤ a b := ⟨c, 0⟩

/-- The root `ω`. -/
def om (a b : ℤ) : QuadraticAlgebra ℤ a b := ⟨0, 1⟩

/-- The square of the root. -/
def theta (a b : ℤ) : QuadraticAlgebra ℤ a b := ⟨a, b⟩

/-- The element `(x1 - b x0) + x0 ω`. -/
def alpha (a b x0 x1 : ℤ) : QuadraticAlgebra ℤ a b := ⟨x1 - b * x0, x0⟩

/-- The conjugate `x1 - x0 ω` of `alpha`. -/
def beta (a b x0 x1 : ℤ) : QuadraticAlgebra ℤ a b := ⟨x1, -x0⟩

theorem cst_mul_re {a b : ℤ} (c : ℤ) (y : QuadraticAlgebra ℤ a b) :
    (cst a b c * y).re = c * y.re := by
  rw [QuadraticAlgebra.re_mul]
  show c * y.re + a * 0 * y.im = c * y.re
  ring

theorem cst_mul_im {a b : ℤ} (c : ℤ) (y : QuadraticAlgebra ℤ a b) :
    (cst a b c * y).im = c * y.im := by
  rw [QuadraticAlgebra.im_mul]
  show c * y.im + 0 * y.re + b * 0 * y.im = c * y.im
  ring

theorem cst_mul (a b x y : ℤ) : cst a b (x * y) = cst a b x * cst a b y := by
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [QuadraticAlgebra.re_mul]
    show x * y = x * y + a * 0 * 0
    ring
  · rw [QuadraticAlgebra.im_mul]
    show (0 : ℤ) = x * 0 + 0 * y + b * 0 * 0
    ring

theorem mul_om_im {a b : ℤ} (z : QuadraticAlgebra ℤ a b) :
    (z * om a b).im = z.re + b * z.im := by
  rw [QuadraticAlgebra.im_mul]
  show z.re * 1 + z.im * 0 + b * z.im * 1 = z.re + b * z.im
  ring

theorem mul_om_re {a b : ℤ} (z : QuadraticAlgebra ℤ a b) :
    (z * om a b).re = a * z.im := by
  rw [QuadraticAlgebra.re_mul]
  show z.re * 0 + a * z.im * 1 = a * z.im
  ring

theorem theta_eq (a b : ℤ) : theta a b = om a b * om a b := by
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [QuadraticAlgebra.re_mul]
    show a = 0 * 0 + a * 1 * 1
    ring
  · rw [QuadraticAlgebra.im_mul]
    show b = 0 * 1 + 1 * 0 + b * 1 * 1
    ring

/-- Coordinates of `alpha * ω ^ n`. -/
theorem coords (a b x0 x1 : ℤ) (n : ℕ) :
    (alpha a b x0 x1 * om a b ^ n).im = L a b x0 x1 n ∧
    (alpha a b x0 x1 * om a b ^ n).re = L a b x0 x1 (n+1) - b * L a b x0 x1 n := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    constructor
    · rfl
    · show x1 - b * x0 = x1 - b * x0
      rfl
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : alpha a b x0 x1 * om a b ^ (n+1) = (alpha a b x0 x1 * om a b ^ n) * om a b := by
      rw [pow_succ, mul_assoc]
    have s := L_step a b x0 x1 n
    rw [e]
    constructor
    · rw [mul_om_im, h1, h2]
      ring
    · rw [mul_om_re, h1]
      show a * L a b x0 x1 n = L a b x0 x1 (n+2) - b * L a b x0 x1 (n+1)
      rw [s]
      ring

/-! ### The quantities `T`, `N` and the bound -/

/-- `T = 2 x1 - b x0`. -/
def Tq (b x0 x1 : ℤ) : ℤ := 2 * x1 + (-1) * (b * x0)

/-- `N = x1² - b x0 x1 - a x0²`. -/
def Nq (a b x0 x1 : ℤ) : ℤ := x1 * x1 + (-1) * (b * x0 * x1) + (-1) * (a * x0 * x0)

/-- The discriminant. -/
def Dq (a b : ℤ) : ℤ := b * b + 4 * a

/-- The search bound. -/
def Bq (a b x0 x1 : ℤ) : ℕ :=
  (Tq b x0 x1 * Tq b x0 x1).natAbs + 2 * (Nq a b x0 x1).natAbs + 6

theorem alpha_mul_beta (a b x0 x1 : ℤ) :
    alpha a b x0 x1 * beta a b x0 x1 = cst a b (Nq a b x0 x1) := by
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [QuadraticAlgebra.re_mul]
    show (x1 - b * x0) * x1 + a * x0 * (-x0) = Nq a b x0 x1
    unfold Nq
    ring
  · rw [QuadraticAlgebra.im_mul]
    show (x1 - b * x0) * (-x0) + x0 * x1 + b * x0 * (-x0) = 0
    ring

theorem beta_sq_re (a b x0 x1 : ℤ) :
    (beta a b x0 x1 * beta a b x0 x1).re = x1 * x1 + a * x0 * x0 := by
  rw [QuadraticAlgebra.re_mul]
  show x1 * x1 + a * (-x0) * (-x0) = x1 * x1 + a * x0 * x0
  ring

theorem beta_sq_im (a b x0 x1 : ℤ) :
    (beta a b x0 x1 * beta a b x0 x1).im = b * x0 * x0 - 2 * x0 * x1 := by
  rw [QuadraticAlgebra.im_mul]
  show x1 * (-x0) + (-x0) * x1 + b * (-x0) * (-x0) = b * x0 * x0 - 2 * x0 * x1
  ring

theorem theta_pow_re (a b : ℤ) (n : ℕ) :
    (theta a b ^ (n+1)).re = (theta a b ^ n).re * a + a * (theta a b ^ n).im * b := by
  rw [pow_succ, QuadraticAlgebra.re_mul]
  rfl

theorem theta_pow_im (a b : ℤ) (n : ℕ) :
    (theta a b ^ (n+1)).im =
      (theta a b ^ n).re * b + (theta a b ^ n).im * a + b * (theta a b ^ n).im * b := by
  rw [pow_succ, QuadraticAlgebra.im_mul]
  rfl

/-- The trace of `ω ^ (2 n)`. -/
def trq (a b : ℤ) (n : ℕ) : ℤ := 2 * (theta a b ^ n).re + b * (theta a b ^ n).im

theorem trq_eq (a b : ℤ) (n : ℕ) :
    trq a b n = L (-(a * a)) (b * b + 2 * a) 2 (b * b + 2 * a) n := by
  have h0 : trq a b 0 = 2 := by
    unfold trq
    rw [pow_zero]
    show 2 * (1 : ℤ) + b * 0 = 2
    ring
  have h1 : trq a b 1 = b * b + 2 * a := by
    unfold trq
    rw [pow_one]
    show 2 * a + b * b = b * b + 2 * a
    ring
  have hrec : ∀ k, trq a b (k+2) = -(a * a) * trq a b k + (b * b + 2 * a) * trq a b (k+1) := by
    intro k
    have re1 := theta_pow_re a b k
    have im1 := theta_pow_im a b k
    have re2 : (theta a b ^ (k+2)).re =
        (theta a b ^ (k+1)).re * a + a * (theta a b ^ (k+1)).im * b := theta_pow_re a b (k+1)
    have im2 : (theta a b ^ (k+2)).im =
        (theta a b ^ (k+1)).re * b + (theta a b ^ (k+1)).im * a
          + b * (theta a b ^ (k+1)).im * b := theta_pow_im a b (k+1)
    unfold trq
    linear_combination 2 * re2 + b * im2 - (2 * a + b * b) * re1 + a * b * im1
  have h := L_unique hrec n
  rw [h0, h1] at h
  exact h

/-- The norm equation at a zero. -/
theorem zeta_sq (a b x0 x1 : ℤ) (n : ℕ) (h : L a b x0 x1 n = 0) :
    (alpha a b x0 x1 * om a b ^ n).re * (alpha a b x0 x1 * om a b ^ n).re
      = Nq a b x0 x1 * (-a) ^ n := by
  have hn := map_mul (QuadraticAlgebra.norm : QuadraticAlgebra ℤ a b →* ℤ)
    (alpha a b x0 x1) (om a b ^ n)
  rw [map_pow] at hn
  have him := (coords a b x0 x1 n).1
  rw [h] at him
  have e1 : (QuadraticAlgebra.norm : QuadraticAlgebra ℤ a b →* ℤ) (alpha a b x0 x1 * om a b ^ n)
      = (alpha a b x0 x1 * om a b ^ n).re * (alpha a b x0 x1 * om a b ^ n).re := by
    rw [QuadraticAlgebra.norm_def, him]
    ring
  have e2 : (QuadraticAlgebra.norm : QuadraticAlgebra ℤ a b →* ℤ) (alpha a b x0 x1)
      = Nq a b x0 x1 := by
    rw [QuadraticAlgebra.norm_def]
    show (x1 - b * x0) * (x1 - b * x0) + b * (x1 - b * x0) * x0 - a * x0 * x0 = Nq a b x0 x1
    unfold Nq
    ring
  have e3 : (QuadraticAlgebra.norm : QuadraticAlgebra ℤ a b →* ℤ) (om a b) = -a := by
    rw [QuadraticAlgebra.norm_def]
    show (0 : ℤ) * 0 + b * 0 * 1 - a * 1 * 1 = -a
    ring
  rw [e1, e2, e3] at hn
  exact hn

/-- The trace identity at a zero of the sequence. -/
theorem E0 (a b x0 x1 : ℤ) (n : ℕ) (hN : Nq a b x0 x1 ≠ 0) (h : L a b x0 x1 n = 0) :
    Nq a b x0 x1 * L (-(a * a)) (b * b + 2 * a) 2 (b * b + 2 * a) n
      = (-a) ^ n * (Tq b x0 x1 * Tq b x0 x1 - 2 * Nq a b x0 x1) := by
  have him : (alpha a b x0 x1 * om a b ^ n).im = 0 := by
    rw [(coords a b x0 x1 n).1, h]
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℤ, ζ = (alpha a b x0 x1 * om a b ^ n).re := ⟨_, rfl⟩
  have hz : alpha a b x0 x1 * om a b ^ n = cst a b ζ := by
    refine QuadraticAlgebra.ext ?_ ?_
    · show _ = ζ
      exact hζ.symm
    · show _ = (0 : ℤ)
      exact him
  have hsq : ζ * ζ = Nq a b x0 x1 * (-a) ^ n := by
    rw [hζ]
    exact zeta_sq a b x0 x1 n h
  have hR : cst a b (Nq a b x0 x1 * Nq a b x0 x1) * theta a b ^ n
      = cst a b (ζ * ζ) * (beta a b x0 x1 * beta a b x0 x1) := by
    rw [cst_mul, cst_mul, ← alpha_mul_beta, ← hz, theta_eq]
    ring
  have hre := congrArg QuadraticAlgebra.re hR
  have him2 := congrArg QuadraticAlgebra.im hR
  rw [cst_mul_re, cst_mul_re, beta_sq_re] at hre
  rw [cst_mul_im, cst_mul_im, beta_sq_im] at him2
  have htr := trq_eq a b n
  unfold trq at htr
  have hNdef : Nq a b x0 x1 = x1 * x1 - b * x0 * x1 - a * x0 * x0 := by
    unfold Nq
    ring
  apply mul_left_cancel₀ hN
  rw [← htr]
  unfold Tq
  rw [hNdef] at hre him2 hsq ⊢
  linear_combination 2 * hre + b * him2
    + (2 * (x1 * x1 + a * x0 * x0) + b * (b * x0 * x0 - 2 * x0 * x1)) * hsq

/-! ### The scaled sequence -/

theorem scale (g A P : ℤ) (n : ℕ) :
    L (-((g * A) * (g * A))) (g * P + 2 * (g * A)) 2 (g * P + 2 * (g * A)) n
      = g ^ n * L (-(A * A)) (P + 2 * A) 2 (P + 2 * A) n := by
  have key : ∀ n,
      (L (-((g * A) * (g * A))) (g * P + 2 * (g * A)) 2 (g * P + 2 * (g * A)) n
        = g ^ n * L (-(A * A)) (P + 2 * A) 2 (P + 2 * A) n) ∧
      (L (-((g * A) * (g * A))) (g * P + 2 * (g * A)) 2 (g * P + 2 * (g * A)) (n+1)
        = g ^ (n+1) * L (-(A * A)) (P + 2 * A) 2 (P + 2 * A) (n+1)) := by
    intro n
    induction n with
    | zero =>
      constructor
      · show (2 : ℤ) = g ^ 0 * 2
        ring
      · show g * P + 2 * (g * A) = g ^ (0+1) * (P + 2 * A)
        ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have s1 := L_step (-((g * A) * (g * A))) (g * P + 2 * (g * A)) 2 (g * P + 2 * (g * A)) n
      have s2 := L_step (-(A * A)) (P + 2 * A) 2 (P + 2 * A) n
      show L (-((g * A) * (g * A))) (g * P + 2 * (g * A)) 2 (g * P + 2 * (g * A)) (n+2)
        = g ^ (n+2) * L (-(A * A)) (P + 2 * A) 2 (P + 2 * A) (n+2)
      rw [s1, s2, ih.1, ih.2]
      ring
  exact (key n).1

theorem t_mod (A P : ℤ) (n : ℕ) :
    ∃ c : ℤ, L (-(A * A)) (P + 2 * A) 2 (P + 2 * A) (n+1) = P ^ (n+1) + A * c := by
  induction n with
  | zero =>
    refine ⟨2, ?_⟩
    show P + 2 * A = P ^ (0+1) + A * 2
    ring
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    have s := L_step (-(A * A)) (P + 2 * A) 2 (P + 2 * A) n
    refine ⟨P * c + 2 * L (-(A * A)) (P + 2 * A) 2 (P + 2 * A) (n+1)
      - A * L (-(A * A)) (P + 2 * A) 2 (P + 2 * A) n, ?_⟩
    show L (-(A * A)) (P + 2 * A) 2 (P + 2 * A) (n+2) = _
    rw [s]
    linear_combination P * hc

theorem growth (m : ℤ) (hm : 3 ≤ m) (n : ℕ) :
    (n : ℤ) + 2 ≤ L (-1) m 2 m n ∧ L (-1) m 2 m n + 1 ≤ L (-1) m 2 m (n+1) := by
  induction n with
  | zero =>
    constructor
    · show ((0 : ℕ) : ℤ) + 2 ≤ 2
      simp
    · show (2 : ℤ) + 1 ≤ m
      linarith
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have s : L (-1) m 2 m (n+2) = (-1) * L (-1) m 2 m n + m * L (-1) m 2 m (n+1) :=
      L_step (-1) m 2 m n
    have hnn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    have hpos : (0 : ℤ) ≤ L (-1) m 2 m (n+1) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hm hpos
    constructor
    · push_cast
      linarith
    · show L (-1) m 2 m (n+1) + 1 ≤ L (-1) m 2 m (n+2)
      rw [s]
      linarith

/-! ### Elementary cases -/

theorem all_ne_zero {a : ℤ} {u : ℕ → ℤ} (rec : ∀ n, u (n+2) = a * u n) (ha : a ≠ 0)
    (h0 : u 0 ≠ 0) (h1 : u 1 ≠ 0) : ∀ n, u n ≠ 0 := by
  refine twoStep (P := fun n => u n ≠ 0) h0 h1 ?_
  intro n hn _
  show u (n+2) ≠ 0
  rw [rec n]
  exact mul_ne_zero ha hn

theorem periodic {u : ℕ → ℤ} {k : ℕ} {c : ℤ} (hk : 0 < k) (hc : c ≠ 0)
    (hper : ∀ n, u (n + k) = c * u n) : ∀ n, u n = 0 → u (n % k) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hz
    by_cases hlt : n < k
    · rw [Nat.mod_eq_of_lt hlt]
      exact hz
    · have hge : k ≤ n := Nat.le_of_not_lt hlt
      have e : n - k + k = n := Nat.sub_add_cancel hge
      have h1 : u (n - k) = 0 := by
        have h2 := hper (n - k)
        rw [e, hz] at h2
        exact (mul_eq_zero.mp h2.symm).resolve_left hc
      have h3 := ih (n - k) (by omega) h1
      rw [Nat.mod_eq_sub_mod hge]
      exact h3

theorem Nq_ne_zero (a b x0 x1 : ℤ) (hx0 : x0 ≠ 0) (hns : ∀ k : ℤ, k * k ≠ b * b + 4 * a) :
    Nq a b x0 x1 ≠ 0 := by
  intro hN
  have hT : Tq b x0 x1 * Tq b x0 x1 = (b * b + 4 * a) * (x0 * x0) := by
    unfold Nq at hN
    unfold Tq
    linear_combination 4 * hN
  have hdvd : x0 ^ 2 ∣ Tq b x0 x1 ^ 2 := by
    refine ⟨b * b + 4 * a, ?_⟩
    rw [pow_two, pow_two, hT]
    ring
  obtain ⟨k, hk⟩ := (Int.pow_dvd_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hdvd
  apply hns k
  have hx : x0 * x0 ≠ 0 := mul_ne_zero hx0 hx0
  apply mul_left_cancel₀ hx
  rw [hk] at hT
  linear_combination hT

/-! ### The bound on the first zero -/

theorem zero_bound (a b : ℤ) (u : ℕ → ℤ) (rec : ∀ n, u (n+2) = a * u n + b * u (n+1))
    (ha : a ≠ 0) (h0 : u 0 ≠ 0) (h1 : u 1 ≠ 0) (hns : ∀ k : ℤ, k * k ≠ b * b + 4 * a)
    (n : ℕ) (hz : u n = 0) : ∃ m, m ≤ Bq a b (u 0) (u 1) ∧ u m = 0 := by
  have hu : ∀ n, u n = L a b (u 0) (u 1) n := L_unique rec
  have hN : Nq a b (u 0) (u 1) ≠ 0 := Nq_ne_zero a b (u 0) (u 1) h0 hns
  have hLz : L a b (u 0) (u 1) n = 0 := by
    rw [← hu n]
    exact hz
  have hE0 := E0 a b (u 0) (u 1) n hN hLz
  have hgpos : 0 < Int.gcd a (b * b) := Int.gcd_pos_of_ne_zero_left _ ha
  obtain ⟨A, P, hcop, hA, hP⟩ := Int.exists_gcd_one hgpos
  have hg' : (0 : ℤ) < ((Int.gcd a (b * b) : ℕ) : ℤ) := by exact_mod_cast hgpos
  generalize ((Int.gcd a (b * b) : ℕ) : ℤ) = g at hA hP hg'
  have hcop' : IsCoprime A P := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hA0 : A ≠ 0 := by
    intro hA0
    apply ha
    rw [hA, hA0]
    ring
  have e1 : a * a = (g * A) * (g * A) := by
    rw [hA]
    ring
  have e2 : b * b + 2 * a = g * P + 2 * (g * A) := by
    rw [hP, hA]
    ring
  have hW : L (-(a * a)) (b * b + 2 * a) 2 (b * b + 2 * a) n
      = g ^ n * L (-(A * A)) (P + 2 * A) 2 (P + 2 * A) n := by
    rw [e1, e2]
    exact scale g A P n
  have e3 : (-a) ^ n = g ^ n * (-A) ^ n := by
    rw [← mul_pow, hA]
    congr 1
    ring
  have hE : Nq a b (u 0) (u 1) * L (-(A * A)) (P + 2 * A) 2 (P + 2 * A) n
      = (-A) ^ n * (Tq b (u 0) (u 1) * Tq b (u 0) (u 1) - 2 * Nq a b (u 0) (u 1)) := by
    have h := hE0
    rw [hW, e3] at h
    have hgn : g ^ n ≠ 0 := pow_ne_zero n hg'.ne'
    apply mul_left_cancel₀ hgn
    linear_combination h
  have hAabs : 1 ≤ A.natAbs := Int.natAbs_pos.mpr hA0
  have hNabs : 1 ≤ (Nq a b (u 0) (u 1)).natAbs := Int.natAbs_pos.mpr hN
  by_cases hA2 : 2 ≤ A.natAbs
  · -- `A ^ n` divides `N`
    refine ⟨n, ?_, hz⟩
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · rw [hn0]
      exact Nat.zero_le _
    · obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [hn'] at hE
      obtain ⟨c, hc⟩ := t_mod A P n'
      have hct : IsCoprime (A ^ (n'+1)) (L (-(A * A)) (P + 2 * A) 2 (P + 2 * A) (n'+1)) := by
        rw [hc]
        exact ((hcop'.pow_right).add_mul_left_right c).pow_left
      have hdvd : A ^ (n'+1) ∣
          Nq a b (u 0) (u 1) * L (-(A * A)) (P + 2 * A) 2 (P + 2 * A) (n'+1) := by
        rw [hE, neg_pow]
        exact ⟨(-1) ^ (n'+1) *
          (Tq b (u 0) (u 1) * Tq b (u 0) (u 1) - 2 * Nq a b (u 0) (u 1)), by ring⟩
      have hdvdN : A ^ (n'+1) ∣ Nq a b (u 0) (u 1) := hct.dvd_of_dvd_mul_right hdvd
      have hle := Int.natAbs_le_of_dvd_ne_zero hdvdN hN
      rw [Int.natAbs_pow] at hle
      have h2 : 2 ^ (n'+1) ≤ A.natAbs ^ (n'+1) := Nat.pow_le_pow_left hA2 _
      have h3 : n' + 1 < 2 ^ (n'+1) := Nat.lt_two_pow_self
      have h4 : n' + 1 ≤ (Nq a b (u 0) (u 1)).natAbs :=
        le_of_lt (lt_of_lt_of_le h3 (le_trans h2 hle))
      rw [hn']
      unfold Bq
      omega
  · have hA1 : A.natAbs = 1 := by omega
    have hAA : A * A = 1 := by
      have h := Int.natAbs_mul_self' A
      rw [hA1] at h
      simpa using h.symm
    by_cases hb : b = 0
    · exfalso
      have rec' : ∀ k, u (k+2) = a * u k := by
        intro k
        rw [rec k, hb]
        ring
      exact all_ne_zero rec' ha h0 h1 n hz
    · have hPpos : 0 < P := by
        have hbb : 0 < b * b := mul_self_pos.mpr hb
        rw [hP] at hbb
        by_contra hneg
        push_neg at hneg
        nlinarith
      rw [hAA] at hE
      by_cases hm : 3 ≤ P + 2 * A
      · -- growth of `t`
        refine ⟨n, ?_, hz⟩
        have hgr := (growth (P + 2 * A) hm n).1
        have hnat := congrArg Int.natAbs hE
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, hA1, one_pow,
          one_mul] at hnat
        have hK : (Tq b (u 0) (u 1) * Tq b (u 0) (u 1) - 2 * Nq a b (u 0) (u 1)).natAbs
            ≤ (Tq b (u 0) (u 1) * Tq b (u 0) (u 1)).natAbs
              + 2 * (Nq a b (u 0) (u 1)).natAbs := by
          have h := Int.natAbs_sub_le (Tq b (u 0) (u 1) * Tq b (u 0) (u 1))
            (2 * Nq a b (u 0) (u 1))
          rw [Int.natAbs_mul 2 (Nq a b (u 0) (u 1))] at h
          simpa using h
        have hnn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
        have h5 : (((L (-1) (P + 2 * A) 2 (P + 2 * A) n).natAbs : ℕ) : ℤ)
            = L (-1) (P + 2 * A) 2 (P + 2 * A) n :=
          Int.natAbs_of_nonneg (by linarith)
        have h6 : ((n + 2 : ℕ) : ℤ) ≤ (((L (-1) (P + 2 * A) 2 (P + 2 * A) n).natAbs : ℕ) : ℤ) := by
          rw [h5]
          push_cast
          exact hgr
        have h7 : n + 2 ≤ (L (-1) (P + 2 * A) 2 (P + 2 * A) n).natAbs := by exact_mod_cast h6
        have h8 : (L (-1) (P + 2 * A) 2 (P + 2 * A) n).natAbs
            ≤ (Nq a b (u 0) (u 1)).natAbs * (L (-1) (P + 2 * A) 2 (P + 2 * A) n).natAbs :=
          Nat.le_mul_of_pos_left _ hNabs
        rw [hnat] at h8
        unfold Bq
        omega
      · -- periodic cases
        have hAm : A = -1 := by
          rcases Int.natAbs_eq A with h | h
          · rw [hA1] at h
            have hA' : A = 1 := by simpa using h
            exfalso
            omega
          · rw [hA1] at h
            simpa using h
        have hP4 : P ≠ 4 := by
          intro h4
          apply hns 0
          rw [hP, hA, hAm, h4]
          ring
        have hcases : P = 1 ∨ P = 2 ∨ P = 3 := by omega
        have hab : b * b = -(P * a) := by
          rw [hP, hA, hAm]
          ring
        have hB6 : 6 ≤ Bq a b (u 0) (u 1) := by
          unfold Bq
          omega
        rcases hcases with hP1 | hP2 | hP3
        · have hbb : b * b = -a := by
            rw [hab, hP1]
            ring
          have hper : ∀ k, u (k + 3) = (a * b) * u k := by
            intro k
            have r0 : u (k+2) = a * u k + b * u (k+1) := rec k
            have r1 : u (k+3) = a * u (k+1) + b * u (k+2) := rec (k+1)
            linear_combination r1 + b * r0 + u (k+1) * hbb
          have hzm := periodic (by norm_num) (mul_ne_zero ha hb) hper n hz
          have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
          exact ⟨n % 3, by omega, hzm⟩
        · have hbb : b * b = -(2 * a) := by
            rw [hab, hP2]
          have hper : ∀ k, u (k + 4) = (-(a * a)) * u k := by
            intro k
            have r0 : u (k+2) = a * u k + b * u (k+1) := rec k
            have r1 : u (k+3) = a * u (k+1) + b * u (k+2) := rec (k+1)
            have r2 : u (k+4) = a * u (k+2) + b * u (k+3) := rec (k+2)
            linear_combination r2 + b * r1 + (a + b * b) * r0 + (a * u k + b * u (k+1)) * hbb
          have hzm := periodic (by norm_num) (neg_ne_zero.mpr (mul_ne_zero ha ha)) hper n hz
          have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
          exact ⟨n % 4, by omega, hzm⟩
        · have hbb : b * b = -(3 * a) := by
            rw [hab, hP3]
          have hper : ∀ k, u (k + 6) = (a * a * a) * u k := by
            intro k
            have r0 : u (k+2) = a * u k + b * u (k+1) := rec k
            have r1 : u (k+3) = a * u (k+1) + b * u (k+2) := rec (k+1)
            have r2 : u (k+4) = a * u (k+2) + b * u (k+3) := rec (k+2)
            have r3 : u (k+5) = a * u (k+3) + b * u (k+4) := rec (k+3)
            have r4 : u (k+6) = a * u (k+4) + b * u (k+5) := rec (k+4)
            linear_combination r4 + b * r3 + (b * b + a) * r2 + (b * b * b + 2 * a * b) * r1
              + (b * b * b * b + 3 * a * b * b + a * a) * r0
              + (a * b * b * u k + b * (b * b + a) * u (k+1)) * hbb
          have hzm := periodic (by norm_num) (mul_ne_zero (mul_ne_zero ha ha) ha) hper n hz
          have hlt : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
          exact ⟨n % 6, by omega, hzm⟩

/-! ### Integral splitting and perfect squares -/

theorem ns_of_nonsplit (a b : ℤ) (h : ¬ ∃ r s : ℤ, r + s = b ∧ -(r * s) = a) :
    ∀ k : ℤ, k * k ≠ b * b + 4 * a := by
  intro k hk
  apply h
  have hev : Even ((k - b) * (k - b)) := ⟨2 * a - b * (k - b), by linear_combination hk⟩
  obtain ⟨m, hm⟩ := (Int.even_mul.mp hev).elim id id
  have hk' : k = b + (m + m) := by linarith
  rw [hk'] at hk
  have h4 : 4 * ((b + m) * m) = 4 * a := by linear_combination hk
  have h5 : (b + m) * m = a := by linarith
  refine ⟨b + m, -m, by ring, ?_⟩
  rw [mul_neg, neg_neg]
  exact h5

theorem nonsplit_of_nosq (a b : ℤ)
    (h : ¬ ∃ k : ℕ, k ≤ (Dq a b).natAbs ∧ (k : ℤ) * (k : ℤ) = Dq a b) :
    ¬ ∃ r s : ℤ, r + s = b ∧ -(r * s) = a := by
  rintro ⟨r, s, hrs, hp⟩
  apply h
  have hD : Dq a b = (r - s) * (r - s) := by
    unfold Dq
    rw [← hrs, ← hp]
    ring
  refine ⟨(r - s).natAbs, ?_, ?_⟩
  · rw [hD, Int.natAbs_mul]
    exact Nat.le_mul_self _
  · rw [Int.natAbs_mul_self', hD]

/-! ### Integer arithmetic is primitive recursive -/

/-- The code of an integer, for the `Primcodable ℤ` instance. -/
def enc (z : ℤ) : ℕ := @Encodable.encode ℤ Primcodable.toEncodable z

theorem enc_ofNat (n : ℕ) : enc (Int.ofNat n) = 2 * n := rfl

theorem enc_negSucc (n : ℕ) : enc (Int.negSucc n) = 2 * n + 1 := rfl

theorem enc_primrec : Primrec enc := (Primrec.encode (α := ℤ)).of_eq (fun _ => rfl)

/-- Positive part read from the code. -/
def pos (z : ℤ) : ℕ := enc z / 2 * (1 - enc z % 2)

/-- Negative part read from the code. -/
def neg (z : ℤ) : ℕ := (enc z / 2 + 1) * (enc z % 2)

theorem pos_primrec : Primrec pos :=
  (Primrec.nat_mul.comp (Primrec.nat_div.comp enc_primrec (Primrec.const 2))
    (Primrec.nat_sub.comp (Primrec.const 1)
      (Primrec.nat_mod.comp enc_primrec (Primrec.const 2)))).of_eq (fun _ => rfl)

theorem neg_primrec : Primrec neg :=
  (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_div.comp enc_primrec (Primrec.const 2)) (Primrec.const 1))
    (Primrec.nat_mod.comp enc_primrec (Primrec.const 2))).of_eq (fun _ => rfl)

theorem pos_sub_neg (z : ℤ) : ((pos z : ℕ) : ℤ) - ((neg z : ℕ) : ℤ) = z := by
  cases z with
  | ofNat n =>
    have h1 : 2 * n / 2 = n := by omega
    have h2 : 2 * n % 2 = 0 := by omega
    simp only [pos, neg, enc_ofNat, h1, h2]
    simp
  | negSucc n =>
    have h1 : (2 * n + 1) / 2 = n := by omega
    have h2 : (2 * n + 1) % 2 = 1 := by omega
    simp only [pos, neg, enc_negSucc, h1, h2]
    simp [Int.negSucc_eq]

theorem pos_add_neg (z : ℤ) : pos z + neg z = z.natAbs := by
  cases z with
  | ofNat n =>
    have h1 : 2 * n / 2 = n := by omega
    have h2 : 2 * n % 2 = 0 := by omega
    simp only [pos, neg, enc_ofNat, h1, h2]
    simp
  | negSucc n =>
    have h1 : (2 * n + 1) / 2 = n := by omega
    have h2 : (2 * n + 1) % 2 = 1 := by omega
    simp only [pos, neg, enc_negSucc, h1, h2]
    simp

theorem enc_sub (p n : ℕ) :
    enc ((p : ℤ) - (n : ℤ)) = 2 * (p - n) + (2 * (n - p) - 1) := by
  by_cases h : n ≤ p
  · have e : (p : ℤ) - (n : ℤ) = Int.ofNat (p - n) := by
      simp only [Int.ofNat_eq_coe]
      omega
    rw [e, enc_ofNat]
    omega
  · have e : (p : ℤ) - (n : ℤ) = Int.negSucc (n - p - 1) := by
      rw [Int.negSucc_eq]
      omega
    rw [e, enc_negSucc]
    omega

theorem ofPair {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => ((f a : ℕ) : ℤ) - ((g a : ℕ) : ℤ)) := by
  refine Primrec.encode_iff.mp ?_
  have h : Primrec (fun a => 2 * (f a - g a) + (2 * (g a - f a) - 1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hf hg))
      (Primrec.nat_sub.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hg hf)) (Primrec.const 1))
  exact h.of_eq (fun a => (enc_sub (f a) (g a)).symm)

theorem int_mul {α : Type*} [Primcodable α] {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a * g a) := by
  have hp := ofPair
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (pos_primrec.comp hf) (pos_primrec.comp hg))
      (Primrec.nat_mul.comp (neg_primrec.comp hf) (neg_primrec.comp hg)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (pos_primrec.comp hf) (neg_primrec.comp hg))
      (Primrec.nat_mul.comp (neg_primrec.comp hf) (pos_primrec.comp hg)))
  refine hp.of_eq (fun a => ?_)
  have h1 := pos_sub_neg (f a)
  have h2 := pos_sub_neg (g a)
  push_cast
  linear_combination ((pos (g a) : ℤ) - (neg (g a) : ℤ)) * h1 + f a * h2

theorem int_add {α : Type*} [Primcodable α] {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a + g a) := by
  have hp := ofPair
    (Primrec.nat_add.comp (pos_primrec.comp hf) (pos_primrec.comp hg))
    (Primrec.nat_add.comp (neg_primrec.comp hf) (neg_primrec.comp hg))
  refine hp.of_eq (fun a => ?_)
  have h1 := pos_sub_neg (f a)
  have h2 := pos_sub_neg (g a)
  push_cast
  linear_combination h1 + h2

theorem natAbs_prim : Primrec Int.natAbs :=
  (Primrec.nat_add.comp pos_primrec neg_primrec).of_eq pos_add_neg

theorem natCast_prim {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => ((f x : ℕ) : ℤ)) :=
  (ofPair hf (Primrec.const 0)).of_eq (fun x => by simp)

/-! ### The decision procedure -/

/-- An instance of the problem. -/
abbrev Input := List ℤ × List ℤ

/-- Coefficient of `u n`. -/
def c0 (p : Input) : ℤ := p.1.getD 0 0

/-- Coefficient of `u (n+1)`. -/
def c1 (p : Input) : ℤ := p.1.getD 1 0

/-- First initial value. -/
def y0 (p : Input) : ℤ := p.2.getD 0 0

/-- Second initial value. -/
def y1 (p : Input) : ℤ := p.2.getD 1 0

theorem c0_prim : Primrec c0 := (Primrec.list_getD (0 : ℤ)).comp Primrec.fst (Primrec.const 0)

theorem c1_prim : Primrec c1 := (Primrec.list_getD (0 : ℤ)).comp Primrec.fst (Primrec.const 1)

theorem y0_prim : Primrec y0 := (Primrec.list_getD (0 : ℤ)).comp Primrec.snd (Primrec.const 0)

theorem y1_prim : Primrec y1 := (Primrec.list_getD (0 : ℤ)).comp Primrec.snd (Primrec.const 1)

theorem lin2_prim {α : Type*} [Primcodable α] {k0 k1 z0 z1 : α → ℤ}
    (h0 : Primrec k0) (h1 : Primrec k1) (g0 : Primrec z0) (g1 : Primrec z1) :
    Primrec₂ (fun (x : α) (n : ℕ) => lin2 (k0 x) (k1 x) (z0 x) (z1 x) n) := by
  have s1 : Primrec (fun t : α × (ℕ × ℤ × ℤ) => t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have s2 : Primrec (fun t : α × (ℕ × ℤ × ℤ) => t.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have a0 : Primrec (fun t : α × (ℕ × ℤ × ℤ) => k0 t.1) := h0.comp Primrec.fst
  have a1 : Primrec (fun t : α × (ℕ × ℤ × ℤ) => k1 t.1) := h1.comp Primrec.fst
  have step : Primrec₂ (fun (x : α) (w : ℕ × ℤ × ℤ) =>
      ((w.2.2, k0 x * w.2.1 + k1 x * w.2.2) : ℤ × ℤ)) :=
    (s2.pair (int_add (int_mul a0 s1) (int_mul a1 s2))).to₂
  exact (Primrec.nat_rec (g0.pair g1) step).of_eq (fun x n => rfl)

/-- The term with index `n` is zero. -/
def trial (n : ℕ) (p : Input) : Prop := (lin2 (c0 p) (c1 p) (y0 p) (y1 p) n).1 = 0

theorem trial_prim : PrimrecRel trial :=
  Primrec.eq.comp
    (Primrec.fst.comp ((lin2_prim c0_prim c1_prim y0_prim y1_prim).comp Primrec.snd Primrec.fst))
    (Primrec.const 0)

/-- The search bound of an instance. -/
def Bp (p : Input) : ℕ := Bq (c0 p) (c1 p) (y0 p) (y1 p)

theorem Bp_prim : Primrec Bp := by
  have T : Primrec (fun p : Input => Tq (c1 p) (y0 p) (y1 p)) :=
    (int_add (int_mul (Primrec.const (2 : ℤ)) y1_prim)
      (int_mul (Primrec.const (-1 : ℤ)) (int_mul c1_prim y0_prim))).of_eq (fun _ => rfl)
  have N : Primrec (fun p : Input => Nq (c0 p) (c1 p) (y0 p) (y1 p)) :=
    (int_add
      (int_add (int_mul y1_prim y1_prim)
        (int_mul (Primrec.const (-1 : ℤ)) (int_mul (int_mul c1_prim y0_prim) y1_prim)))
      (int_mul (Primrec.const (-1 : ℤ)) (int_mul (int_mul c0_prim y0_prim) y0_prim))).of_eq
      (fun _ => rfl)
  exact (Primrec.nat_add.comp
    (Primrec.nat_add.comp (natAbs_prim.comp (int_mul T T))
      (Primrec.nat_mul.comp (Primrec.const 2) (natAbs_prim.comp N)))
    (Primrec.const 6)).of_eq (fun _ => rfl)

theorem bounded_prim : PrimrecPred (fun p : Input => ∃ n ≤ Bp p, trial n p) :=
  ((PrimrecRel.exists_mem_list trial_prim).comp
    (Primrec.list_range.comp (Primrec.nat_add.comp Bp_prim (Primrec.const 1)))
    Primrec.id).of_eq (by intro p; simp)

/-- The discriminant of an instance. -/
def Dp (p : Input) : ℤ := Dq (c0 p) (c1 p)

theorem Dp_prim : Primrec Dp :=
  (int_add (int_mul c1_prim c1_prim) (int_mul (Primrec.const (4 : ℤ)) c0_prim)).of_eq
    (fun _ => rfl)

/-- `k` is a square root of the discriminant. -/
def sqr (k : ℕ) (p : Input) : Prop := (k : ℤ) * (k : ℤ) = Dp p

theorem sqr_prim : PrimrecRel sqr :=
  Primrec.eq.comp
    (int_mul (natCast_prim (Primrec.fst (α := ℕ) (β := Input)))
      (natCast_prim (Primrec.fst (α := ℕ) (β := Input))))
    (Dp_prim.comp Primrec.snd)

theorem sq_prim : PrimrecPred (fun p : Input => ∃ k ≤ (Dp p).natAbs, sqr k p) :=
  ((PrimrecRel.exists_mem_list sqr_prim).comp
    (Primrec.list_range.comp
      (Primrec.nat_add.comp (natAbs_prim.comp Dp_prim) (Primrec.const 1)))
    Primrec.id).of_eq (by intro p; simp)

/-! ### The sequence of an instance -/

theorem seq_init (p : Input) {i : ℕ} (hi : i < p.1.length) :
    seqOf p i = p.2.getD i 0 :=
  (recurrenceOf p.1).mkSol_eq_init (fun j => p.2.getD j 0) ⟨i, hi⟩

theorem seq_step (p : Input) (order : p.1.length = 2) (n : ℕ) :
    seqOf p (n+2) = p.1.getD 0 0 * seqOf p n + p.1.getD 1 0 * seqOf p (n+1) := by
  rcases p with ⟨c, x⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp order
  have h := (recurrenceOf [a, b]).is_sol_mkSol (fun i => x.getD i 0) n
  change seqOf ([a, b], x) (n+2) =
    ∑ j : Fin 2, ([a, b] : List ℤ).get j * seqOf ([a, b], x) (n + j.val) at h
  rw [Fin.sum_univ_two] at h
  simpa using h

theorem ev_eq (p : Input) (order : p.1.length = 2) (n : ℕ) :
    seqOf p n = (lin2 (c0 p) (c1 p) (y0 p) (y1 p) n).1 := by
  have h := L_unique (seq_step p order) n
  rw [seq_init p (by omega : 0 < p.1.length), seq_init p (by omega : 1 < p.1.length)] at h
  exact h

end OMA.Sk2

open OMA.Sk2 in
theorem OMA.solution : OMA.R_wp_skolem_problem_R1_H2_R1.H1 := by
  unfold OMA.R_wp_skolem_problem_R1_H2_R1.H1
  have lenL : Primrec (fun p : Input => p.1.length) := Primrec.list_length.comp Primrec.fst
  have lenR : Primrec (fun p : Input => p.2.length) := Primrec.list_length.comp Primrec.snd
  have nz : PrimrecPred (fun z : ℤ => z ≠ 0) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).not
  have norm_prim :=
    (Primrec.eq.comp lenR lenL).and
      ((nz.comp c0_prim).and (nz.forall_mem_list.comp Primrec.snd))
  have good := ((Primrec.eq.comp lenL (Primrec.const 2)).and
    (norm_prim.and (sq_prim.not.and bounded_prim))).computablePred
  refine ComputablePred.of_eq good (fun p => ?_)
  constructor
  · rintro ⟨order, norm, nosq, n, _, ht⟩
    refine ⟨order, norm, ?_, n, ?_⟩
    · exact nonsplit_of_nosq (p.1.getD 0 0) (p.1.getD 1 0) nosq
    · rw [ev_eq p order n]
      exact ht
  · rintro ⟨order, norm, nons, n, hz⟩
    have hns := ns_of_nonsplit (p.1.getD 0 0) (p.1.getD 1 0) nons
    obtain ⟨hlen, hc, hi⟩ := norm
    have initNZ (i : ℕ) (h : i < 2) : seqOf p i ≠ 0 := by
      rw [seq_init p (by omega)]
      apply hi
      have hil : i < p.2.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨m, hm, hzm⟩ := zero_bound (p.1.getD 0 0) (p.1.getD 1 0) (seqOf p)
      (seq_step p order) hc (initNZ 0 (by decide)) (initNZ 1 (by decide)) hns n hz
    rw [seq_init p (by omega : 0 < p.1.length), seq_init p (by omega : 1 < p.1.length)] at hm
    rw [ev_eq p order m] at hzm
    refine ⟨order, ⟨hlen, hc, hi⟩, ?_, m, hm, hzm⟩
    rintro ⟨k, _, hk⟩
    exact hns k hk
