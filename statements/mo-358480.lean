import Mathlib

/-!
# Coleman-Mazur `p`-adic Weight Continuity of Eisenstein Series vs Archimedean Discreteness

Source: https://mathoverflow.net/questions/358480 (question body comparing
the `p`-adic family `E_k^*(q) = ((1 - p^{k-1}) ζ(1 - k)) / 2 + ∑ σ_{k-1}(n) q^n`
with the naive complex family `E_k(q) = ζ(1 - k) / 2 + ∑ (∑_{d ∣ n} d^{k-1}) q^n`;
comment `[1]` observing that `ℤ` is discrete in `ℝ` and `ℂ`, obstructing any
complex-analytic interpolation of classical weights).

This statement formalizes four exact arithmetic/analytic pillars directly from
the question and comment `[1]`:

1. **Exact `p`-adic congruence continuity of `p`-depleted Eisenstein coefficients:**
   defining `σ_p(p, r, n) := ∑ d ∈ n.divisors.filter (fun d ↦ ¬ p ∣ d), d ^ r`,
   for every prime `p`, every `m : ℕ`, every `n : ℕ`, and all `k₁, k₂ : ℕ` with
   `1 ≤ k₁`, `k₁ ≤ k₂`, and `(p - 1) * p ^ m ∣ (k₂ - k₁)`, we have
   `σ_p(p, k₁ - 1, n) ≡ σ_p(p, k₂ - 1, n) [MOD p ^ (m + 1)]`
   (by Euler's theorem `d^{φ(p^{m+1})} ≡ 1 [MOD p^{m+1}]`, where `φ(p^{m+1}) = (p-1) p^m`!).
2. **Exact `p`-adic closeness of congruent integer weights (`k₂ = k₁ + (p-1) p^m`):**
   for every prime `p`, every `k : ℤ`, and every `m : ℕ`,
   `padicNorm p ((k + (p - 1 : ℤ) * p ^ m) - k : ℚ) ≤ (p : ℚ) ^ (-(m : ℤ))`!
3. **Archimedean discreteness of classical integer weights (comment `[1]`):**
   for all distinct `k₁, k₂ : ℤ` (`k₁ ≠ k₂`),
   `1 ≤ |(k₁ : ℝ) - (k₂ : ℝ)|` AND `1 ≤ ‖(k₁ : ℂ) - (k₂ : ℂ)‖`
   (so no sequence of distinct classical weights converges in `ℝ` or `ℂ`!).
4. **Exact `p`-stabilization divisor-sum identity (`σ_p(p, r, n) = σ_r(n) - p^r σ_r(n/p)`):**
   for every prime `p`, every `r : ℕ`, and every `n ≥ 1`:
   - if `¬ p ∣ n`, then `σ_p(p, r, n) = ∑ d ∈ n.divisors, d ^ r`,
   - if `p ∣ n`, then `(∑ d ∈ n.divisors, d ^ r) = σ_p(p, r, n) + p ^ r * ∑ d ∈ (n / p).divisors, d ^ r`!

What is not formalized: the Coleman-Mazur eigencurve `𝒞_{N,p}`, overconvergent
`p`-adic modular forms, or analytic continuation of `ζ(1 - k)`.

Credit: @yhay81
-/

namespace OMA.S_mo_358480

/-- The `p`-depleted divisor-power sum `∑_{d ∣ n, p ∤ d} d^r`. -/
def sigmaP (p r n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d ↦ ¬ p ∣ d), d ^ r

theorem main :
    (∀ (p m n k₁ k₂ : ℕ), p.Prime → 1 ≤ k₁ → k₁ ≤ k₂ →
      (p - 1) * p ^ m ∣ (k₂ - k₁) →
      sigmaP p (k₁ - 1) n ≡ sigmaP p (k₂ - 1) n [MOD p ^ (m + 1)]) ∧
    (∀ (p : ℕ) [Fact p.Prime] (k : ℤ) (m : ℕ),
      padicNorm p ((((k + ((p : ℤ) - 1) * (p : ℤ) ^ m) - k : ℤ) : ℚ)) ≤ (p : ℚ) ^ (-(m : ℤ))) ∧
    (∀ (k₁ k₂ : ℤ), k₁ ≠ k₂ →
      (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| ∧ (1 : ℝ) ≤ ‖(k₁ : ℂ) - (k₂ : ℂ)‖) ∧
    (∀ (p r n : ℕ), p.Prime → 1 ≤ n →
      (¬ p ∣ n → sigmaP p r n = ∑ d ∈ n.divisors, d ^ r) ∧
      (p ∣ n → ∑ d ∈ n.divisors, d ^ r =
        sigmaP p r n + p ^ r * ∑ d ∈ (n / p).divisors, d ^ r)) := by
  sorry

end OMA.S_mo_358480
