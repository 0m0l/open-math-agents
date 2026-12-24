import Mathlib

/-!
# Möbius inversion for Riemann's prime-counting functions `π_0(x)` and `Π_0(x)` (MathOverflow 419790)

Source: https://mathoverflow.net/questions/419790 (question body, opening definition of `π_0(x)`
and EDIT display:
"Let $\pi(x)$ denote the prime counting function and
$\pi_0(x) = \lim_{\epsilon \to 0} \frac{\pi(x+\epsilon)+\pi(x-\epsilon)}{2}$.
... for all $x > 1$, one has $\pi_0(x) = \sum_{n=1}^\infty \frac{\mu(n)}{n}\Pi_0(x^{1/n})$.").

Conventions mapped to Mathlib:
- `π(x) = ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).card : ℝ` (number of primes `p ≤ x`).
- `π_0(x) = (π(x) + #{p prime | p < x}) / 2 = (π(x) + ((Finset.range ⌈x⌉₊).filter Nat.Prime).card) / 2`.
- `Π(x) = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ)⁻¹ * π(x ^ ((m + 1 : ℕ) : ℝ)⁻¹)`.
- `Π_0(x) = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ)⁻¹ * π_0(x ^ ((m + 1 : ℕ) : ℝ)⁻¹)`.
- `μ` is `ArithmeticFunction.moebius`.

For every `x : ℝ` with `1 < x`, we assert:
1. `(π(x + ε) + π(x - ε)) / 2 → π_0(x)` as `ε → 0⁺`.
2. `(Π(x + ε) + Π(x - ε)) / 2 → Π_0(x)` as `ε → 0⁺`.
3. `π_0(x) = ∑' n : ℕ, (μ(n + 1) : ℝ) / (n + 1) * Π_0(x ^ (1 / (n + 1)))`.

(Since `x^{1/n} < 2` for `2^n > x`, all infinite sums are genuinely finite.)

What is not formalized: the Riemann-von Mangoldt explicit formula for `Π_0(x)` and the
resulting explicit formula `π_0(x) = R(x) - ∑_ρ R(x^ρ)` over zeta zeros.

Credit: @yhay81
-/

namespace OMA.S_mo_419790

theorem main :
    ∀ (x : ℝ), 1 < x →
      let pi : ℝ → ℝ := fun y ↦ (((Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime).card : ℝ)
      let pi0 : ℝ → ℝ := fun y ↦
        ((((Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime).card : ℝ) +
          (((Finset.range ⌈y⌉₊).filter Nat.Prime).card : ℝ)) / 2
      let Pi : ℝ → ℝ := fun y ↦
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ)⁻¹ * pi (y ^ ((m + 1 : ℕ) : ℝ)⁻¹)
      let Pi0 : ℝ → ℝ := fun y ↦
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ)⁻¹ * pi0 (y ^ ((m + 1 : ℕ) : ℝ)⁻¹)
      Filter.Tendsto (fun ε : ℝ ↦ (pi (x + ε) + pi (x - ε)) / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (pi0 x)) ∧
      Filter.Tendsto (fun ε : ℝ ↦ (Pi (x + ε) + Pi (x - ε)) / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Pi0 x)) ∧
      pi0 x = ∑' n : ℕ,
        (ArithmeticFunction.moebius (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) *
          Pi0 (x ^ ((n + 1 : ℕ) : ℝ)⁻¹) := by
  sorry

end OMA.S_mo_419790
