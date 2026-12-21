import Mathlib

/-!
# Generalize $\frac1{48^{1/4}\,K(k_3)}\,\int_0^1 \frac{dx}{\sqrt{1-x}\,\sqrt[3]{x^2+27x^3}}=\,_2F_1\big(\tfrac13,\tfrac13;\tfrac56;-27\big)=\frac47\,$?

Source: https://mathoverflow.net/questions/258206
Credit: @sachmeetsb

The question (Tito Piezas III, MathOverflow 258206) states three conjectures, one for each of the
cases `a = 1/3, 1/4, 1/6` of `₂F₁(a, a; a + 1/2; -u)`, and asks: Are the three related conjectures
true? Writing `τ₃ = (1 + N√-3)/2` and `τ₁ = (1 + N√-1)/2`, with `η` the Dedekind eta function:
* I. `H₁ = ₂F₁(1/3, 1/3; 5/6; -α) = β` with `α = (λ³ - √27 λ⁻³)² / (4√27)`,
  `λ = η((τ₃ + 1)/3) / η(τ₃)`, for any integer `N > 1`;
  e.g. `₂F₁(1/3, 1/3; 5/6; -4) = 3/5^(5/6)` (`N = 5`), `₂F₁(1/3, 1/3; 5/6; -27) = 4/7` (`N = 7`).
* II. `H₂ = ₂F₁(1/4, 1/4; 3/4; -α) = β` with `α = (λ⁶ - √64 λ⁻⁶)² / (4√64)`,
  `λ = √2 η(2τ₁) / (ζ₄₈ η(τ₁))`, `ζ₄₈ = e^(2πi/48)`, for any integer `N > 1`;
  e.g. `₂F₁(1/4, 1/4; 3/4; -3) = 2/3^(3/4)` (`N = 3`), `₂F₁(1/4, 1/4; 3/4; -80) = 3/5` (`N = 5`).
* III. `H₃ = ₂F₁(1/6, 1/6; 2/3; -α) = β` with `α` a root of `16·432 α(1 + α) = -j(τ₃)`, for any
  integer `N > 1`; e.g. `₂F₁(1/6, 1/6; 2/3; -125/3) = 2/3^(5/6)` (`N = 3`).
Each conjecture reads: there are infinitely many algebraic numbers `α, β` with `H(τ) = β`,
given by the displayed formulas. `main` states the conjunction of the three, in the form the
formulas give: for every integer `N > 1` the number `α` is algebraic and `₂F₁(a, a; a + 1/2; -α)` is
algebraic. (The numbers `α` grow with `N` numerically, so this yields infinitely many pairs.) The
second question of the post, how to prove them, is not formalized.

Reading choices (for the reviewer):
* `-α` lies outside the unit disc for most `N`, where the hypergeometric series diverges, so the
  source's `₂F₁` is its analytic continuation to `ℂ \ [1, ∞)`. `F a z` is Euler's integral
  `Γ(c)/(Γ(b)Γ(c-b)) ∫₀¹ t^(b-1) (1-t)^(c-b-1) (1-zt)^(-a) dt` with `b = a`, `c = a + 1/2`
  (valid because `Re c > Re b > 0`), with principal powers; it is the standard continuation, and
  for `|z| < 1` it equals the series. It also agrees with the source's own formula (1),
  `₂F₁(a, a; a + 1/2; -u) = 2^a Γ(a + 1/2) / (√π Γ(a)) ∫₀^∞ (1 + 2u + cosh x)^(-a) dx`.
* `η` is Mathlib's `ModularForm.eta`, `η(τ) = e^(2πiτ/24) ∏ₙ (1 - e^(2πi(n+1)τ))`.
* Mathlib has no `j`-function, so `jInv τ = E₄(τ)³ / η(τ)²⁴` with
  `E₄ = 1 + 240 ∑ₙ σ₃(n) qⁿ`, `q = e^(2πiτ)`. This is the usual `j = E₄³/Δ`, `Δ = η²⁴`, normalized
  so that `j(i) = 1728`.
* Conjecture III says `α` is a root of the quadratic. Its roots are `α` and `-1 - α`; for these
  `τ₃` the value `j(τ₃)` is real and negative, so one root is positive and the other is below
  `-1`, which puts `-(-1 - α) = 1 + α` on the branch cut `[1, ∞)`. All the source's examples use
  the positive root. `main` makes the claim for every root with positive real part.
* `N` ranges over the integers `N > 1`, written as `N : ℕ` with `1 < N`. Algebraic means
  algebraic over `ℚ`, as complex numbers.

Status (2026-12): the question has no answer on MathOverflow. arXiv:2607.16331 (Bhattacharjee,
Exceptional sets for certain ₂F₁ hypergeometric functions) characterizes the algebraic `z` with
`₂F₁(a, b; c; z)` algebraic for data that include these three (as `z = t(τ)` at CM points, for its
own Hauptmoduln `t`), but does not identify the source's `-α` with such values, so it does not
settle the conjectures as stated.

Numeric check (ExperimentEML; Arb ball arithmetic at 256 bits, evidence, not proof):
* For `N = 2, …, 10` and each case, the ball for `α` has imaginary part containing `0`, and the
  case III root is positive.
* Every example above holds: the ball for `α` contains the quoted `α`, and the ball for
  `₂F₁(a, a; a + 1/2; -α)` contains the quoted value. Also `N = 3` in case I gives `α = 1/3` and
  `₂F₁(1/3, 1/3; 5/6; -1/3) = (8/9)^(1/3)` (found by an integer-relation search, then checked).
* The definitions here agree with Arb's built-ins: `jInv τ₃` (with a tail bound on the `E₄` series)
  overlaps `acb.modular_j` for `N = 2, 3, 5` (`j(τ₃) = -12288000` at `N = 3`), and the Euler
  integral (rigorous Arb integral) overlaps `acb.hypgeom_2f1` at `u = 27, 80, 125/3`, radius below
  `3·10⁻⁷³`.
-/

namespace OMA.S_mo_258206

open Complex
open scoped Real

/-- `₂F₁(a, a; a + 1/2; z)` on `ℂ \ [1, ∞)`, by Euler's integral
`Γ(a + 1/2)/(Γ(a)Γ(1/2)) ∫₀¹ t^(a-1) (1-t)^(-1/2) (1 - z t)^(-a) dt`. -/
noncomputable def F (a : ℝ) (z : ℂ) : ℂ :=
  Gamma ((a : ℂ) + 1 / 2) / (Gamma (a : ℂ) * Gamma (1 / 2)) *
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ ((a : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) *
      (1 - z * t) ^ (-(a : ℂ))

/-- `τ = (1 + N√-3)/2`. -/
noncomputable def τ₃ (N : ℕ) : ℂ := (1 + N * (Real.sqrt 3 : ℂ) * I) / 2

/-- `τ = (1 + N√-1)/2`. -/
noncomputable def τ₁ (N : ℕ) : ℂ := (1 + N * I) / 2

/-- Case I: `α = (λ³ - √27 λ⁻³)² / (4√27)` with `λ = η((τ + 1)/3) / η(τ)`, `τ = τ₃ N`. -/
noncomputable def αI (N : ℕ) : ℂ :=
  let lam := ModularForm.eta ((τ₃ N + 1) / 3) / ModularForm.eta (τ₃ N)
  (lam ^ 3 - (Real.sqrt 27 : ℂ) * lam⁻¹ ^ 3) ^ 2 / (4 * (Real.sqrt 27 : ℂ))

/-- Case II: `α = (λ⁶ - √64 λ⁻⁶)² / (4√64)` with `λ = √2 η(2τ) / (ζ₄₈ η(τ))`,
`ζ₄₈ = e^(2πi/48)`, `τ = τ₁ N`. -/
noncomputable def αII (N : ℕ) : ℂ :=
  let lam := (Real.sqrt 2 : ℂ) * ModularForm.eta (2 * τ₁ N) /
    (cexp (2 * π * I / 48) * ModularForm.eta (τ₁ N))
  (lam ^ 6 - (Real.sqrt 64 : ℂ) * lam⁻¹ ^ 6) ^ 2 / (4 * (Real.sqrt 64 : ℂ))

/-- The Eisenstein series `E₄(τ) = 1 + 240 ∑_{n ≥ 1} σ₃(n) qⁿ`, `q = e^(2πiτ)`. -/
noncomputable def E₄ (τ : ℂ) : ℂ :=
  1 + 240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * cexp (2 * π * I * τ) ^ (n + 1)

/-- Klein's `j`-function, `j = E₄³ / η²⁴`. -/
noncomputable def jInv (τ : ℂ) : ℂ := E₄ τ ^ 3 / ModularForm.eta τ ^ 24

theorem main :
    (∀ N : ℕ, 1 < N →
      IsAlgebraic ℚ (αI N) ∧ IsAlgebraic ℚ (F (1 / 3) (-αI N))) ∧
    (∀ N : ℕ, 1 < N →
      IsAlgebraic ℚ (αII N) ∧ IsAlgebraic ℚ (F (1 / 4) (-αII N))) ∧
    (∀ N : ℕ, 1 < N → ∀ α : ℂ, 16 * 432 * α * (1 + α) = -jInv (τ₃ N) → 0 < α.re →
      IsAlgebraic ℚ α ∧ IsAlgebraic ℚ (F (1 / 6) (-α))) := by
  sorry

end OMA.S_mo_258206
