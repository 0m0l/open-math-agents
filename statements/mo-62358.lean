import Mathlib

/-!
# Legendre Function "Types"

Source: https://mathoverflow.net/questions/62358
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The question
Mathematica and mpmath define Legendre functions `P^μ_ν` of "type 2" and "type 3"
(functions.wolfram.com, LegendreP2General/02 and LegendreP3General/02):

* type 2 : `P^μ_ν(z) = ((1+z)/(1-z))^(μ/2) · ₂F̃₁(-ν, ν+1; 1-μ; (1-z)/2)`,
* type 3 : `P^μ_ν(z) = ((z+1)/(z-1))^(μ/2) · ₂F̃₁(-ν, ν+1; 1-μ; (1-z)/2)`,

where `₂F̃₁` is the regularized Gauss hypergeometric function. The asker asks what these types are,
whether they are mere conventions or subtleties that can affect the solutions of Legendre's
differential equation, and worries about the power `(…)^(μ/2)` of negative numbers.

## The answer formalized here
For all complex `ν, μ`:
1. type 2 is holomorphic and solves Legendre's equation
   `(1-z²) y'' - 2 z y' + (ν(ν+1) - μ²/(1-z²)) y = 0` off its cut `[1, ∞)`;
2. type 3 is holomorphic and solves the same equation off its cut `(-∞, 1]`;
3. on the upper (resp. lower) half plane, type 3 = `e^{-iπμ/2}` (resp. `e^{iπμ/2}`) · type 2,
   so the two types are the same solution up to a constant phase (a choice of branch of the
   power `(·)^(μ/2)`);
4. on the cut `-1 < x < 1`, where the base `(x+1)/(x-1)` of the type-3 power is negative, the
   boundary values are `P₃(x ± i0) = e^{∓iπμ/2} P₂(x)`, and the principal value of the type-3
   formula at the real point `x` is `e^{iπμ/2} P₂(x)`.

All claims are made in the disk `|z - 1| < 2`, where the defining hypergeometric series in
`(1-z)/2` converges (Mathlib has no analytic continuation of `₂F₁`); this disk contains the whole
interval `(-1, 1)` together with neighbourhoods of it in both half planes.
Powers are Mathlib's principal complex powers `x ^ y = exp (log x * y)`.
-/

namespace OMA.S_mo_62358

open Complex Filter Topology

/-- Coefficients of the regularized Gauss hypergeometric series:
`(a)ₙ (b)ₙ / (Γ(c+n) n!)`. Mathlib sets `Γ = 0` at its poles, so `(Γ s)⁻¹` is exactly the entire
function `1/Γ(s)` (which vanishes at `0, -1, -2, …`). -/
noncomputable def hypCoeff (a b c : ℂ) (n : ℕ) : ℂ :=
  (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b * (Complex.Gamma (c + n))⁻¹ /
    (n.factorial : ℂ)

/-- The regularized Gauss hypergeometric function `₂F̃₁(a, b; c; w) = ∑ (a)ₙ (b)ₙ wⁿ / (Γ(c+n) n!)`,
given by its power series (convergent for `‖w‖ < 1`). -/
noncomputable def hyp2F1Reg (a b c w : ℂ) : ℂ :=
  ∑' n : ℕ, hypCoeff a b c n * w ^ n

/-- Legendre function of the first kind, "type 2" (Ferrers function, cut off `(-1, 1)`). -/
noncomputable def legendreP2 (ν μ z : ℂ) : ℂ :=
  ((1 + z) / (1 - z)) ^ (μ / 2) * hyp2F1Reg (-ν) (ν + 1) (1 - μ) ((1 - z) / 2)

/-- Legendre function of the first kind, "type 3" (cut along `(-∞, 1]`). -/
noncomputable def legendreP3 (ν μ z : ℂ) : ℂ :=
  ((z + 1) / (z - 1)) ^ (μ / 2) * hyp2F1Reg (-ν) (ν + 1) (1 - μ) ((1 - z) / 2)

/-- `y` is holomorphic near `z`, with holomorphic derivative, and satisfies the associated
Legendre equation `(1-z²) y'' - 2 z y' + (ν(ν+1) - μ²/(1-z²)) y = 0` at `z`. -/
def SolvesLegendreAt (ν μ : ℂ) (y : ℂ → ℂ) (z : ℂ) : Prop :=
  DifferentiableAt ℂ y z ∧ DifferentiableAt ℂ (deriv y) z ∧
    (1 - z ^ 2) * deriv (deriv y) z - 2 * z * deriv y z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * y z = 0

theorem main : ∀ ν μ : ℂ,
    -- 1. type 2 solves Legendre's equation off its cut `[1, ∞)`
    (∀ z : ℂ, ‖z - 1‖ < 2 → ¬ (z.im = 0 ∧ 1 ≤ z.re) →
      SolvesLegendreAt ν μ (legendreP2 ν μ) z) ∧
    -- 2. type 3 solves Legendre's equation off its cut `(-∞, 1]`
    (∀ z : ℂ, ‖z - 1‖ < 2 → ¬ (z.im = 0 ∧ z.re ≤ 1) →
      SolvesLegendreAt ν μ (legendreP3 ν μ) z) ∧
    -- 3. off the real axis the two types differ by a constant phase factor
    (∀ z : ℂ, ‖z - 1‖ < 2 → 0 < z.im →
      legendreP3 ν μ z = exp (-(Real.pi * I * μ / 2)) * legendreP2 ν μ z) ∧
    (∀ z : ℂ, ‖z - 1‖ < 2 → z.im < 0 →
      legendreP3 ν μ z = exp (Real.pi * I * μ / 2) * legendreP2 ν μ z) ∧
    -- 4. on the cut `(-1, 1)` of type 3: boundary values and principal value
    (∀ x : ℝ, -1 < x → x < 1 →
      Tendsto (fun ε : ℝ => legendreP3 ν μ (x + ε * I)) (𝓝[>] 0)
          (𝓝 (exp (-(Real.pi * I * μ / 2)) * legendreP2 ν μ x)) ∧
      Tendsto (fun ε : ℝ => legendreP3 ν μ (x + ε * I)) (𝓝[<] 0)
          (𝓝 (exp (Real.pi * I * μ / 2) * legendreP2 ν μ x)) ∧
      legendreP3 ν μ x = exp (Real.pi * I * μ / 2) * legendreP2 ν μ x) := by
  sorry

end OMA.S_mo_62358
