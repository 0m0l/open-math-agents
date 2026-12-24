import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_194927

/-- The finite `q`-Pochhammer symbol `(a; q)_k = ∏_{j=0}^{k-1} (1 - a q^j)`. -/
def qPoch {K : Type} [Field K] (a q : K) (k : ℕ) : K :=
  ∏ j ∈ Finset.range k, (1 - a * q ^ j)

/-- The terminating Gasper–Rahman basic hypergeometric series `₂φ₁(a, b; c; q, z)`
summed over `0 ≤ k ≤ n`. -/
def phi21 {K : Type} [Field K] (n : ℕ) (a b c q z : K) : K :=
  ∑ k ∈ Finset.range (n + 1),
    qPoch a q k * qPoch b q k / (qPoch q q k * qPoch c q k) * z ^ k

/-- The terminating Gasper–Rahman basic hypergeometric series `₃φ₂(a, b, c; d, e; q, z)`
summed over `0 ≤ k ≤ n`. -/
def phi32 {K : Type} [Field K] (n : ℕ) (a b c d e q z : K) : K :=
  ∑ k ∈ Finset.range (n + 1),
    qPoch a q k * qPoch b q k * qPoch c q k /
      (qPoch q q k * qPoch d q k * qPoch e q k) * z ^ k

/-- The terminating Gasper–Rahman basic hypergeometric series `₃φ₁(a, b, c; d; q, z)`
summed over `0 ≤ k ≤ n`, including the Gasper–Rahman weight `((-1)^k q^{k(k-1)/2})⁻¹`. -/
def phi31 {K : Type} [Field K] (n : ℕ) (a b c d q z : K) : K :=
  ∑ k ∈ Finset.range (n + 1),
    qPoch a q k * qPoch b q k * qPoch c q k / (qPoch q q k * qPoch d q k) *
      ((-1) ^ k * (q ^ (k * (k - 1) / 2))⁻¹) * z ^ k

/-- Reduction, quadratic transformation, and summation identities for the Gasper–Rahman
basic hypergeometric series `₃φ₁` over any field `K`:
1. General reversal reduction of a terminating `₃φ₁` to a terminating `₃φ₂` (`ᵣ₊₁φᵣ` form).
2. Jackson's transformation (Gasper–Rahman III.8 / DLMF 17.9.2) reducing a terminating
   `₃φ₁` to a terminating `₂φ₁` in the same base `q`.
3. Quadratic transformation relating a terminating `₃φ₁` in base `q` to a terminating
   `₃φ₂` in base `q²` (limiting Singh's transformation, Gasper–Rahman III.21).
4. Direct two-parameter quadratic transformation relating a terminating `₃φ₁` in base `q`
   to a terminating `₂φ₁` in base `q²`.
5. Closed-form summation formula for a terminating `₃φ₁` in base `q` as a `q²`-Pochhammer
   quotient. -/
theorem main :
    ∀ {K : Type} [Field K],
    (∀ (n : ℕ) (a b c q z : K),
      q ≠ 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 → z ≠ 0 →
      (∀ j < n, q ^ (j + 1) ≠ 1) →
      (∀ j < n, a * q ^ j ≠ 1) →
      (∀ j < n, b * q ^ j ≠ 1) →
      (∀ j < n, c * q ^ j ≠ 1) →
      phi31 n (q ^ n)⁻¹ a b c q z =
        qPoch a q n * qPoch b q n / qPoch c q n * ((q ^ (n * n))⁻¹ * z ^ n) *
          phi32 n (q ^ n)⁻¹ (q / (c * q ^ n)) 0 (q / (a * q ^ n)) (q / (b * q ^ n)) q
            (c * q ^ (n + 1) / (a * b * z))) ∧
    (∀ (n : ℕ) (b c q z : K),
      q ≠ 0 → b ≠ 0 → c ≠ 0 → z ≠ 0 →
      (∀ j < n, q ^ (j + 1) ≠ 1) →
      (∀ j < n, c * q ^ j ≠ 1) →
      (∀ j < n, b * q ^ (j + 1) ≠ c * q ^ n) →
      phi21 n (q ^ n)⁻¹ b c q z =
        qPoch (c / b) q n / qPoch c q n * b ^ n *
          phi31 n (q ^ n)⁻¹ b (q / z) (b * q / (c * q ^ n)) q (z / c)) ∧
    (∀ (n : ℕ) (d x q : K),
      q ≠ 0 → x ≠ 0 →
      (∀ j < 2 * n, q ^ (j + 1) ≠ 1) →
      (∀ j < 2 * n, -(d * q ^ j) ≠ q ^ n) →
      phi31 n (q ^ n)⁻¹ d x (-(d * (q ^ n)⁻¹)) q (-x⁻¹) =
        phi32 n ((q ^ 2) ^ n)⁻¹ (d ^ 2) x (-(d * (q ^ n)⁻¹)) (-(d * q * (q ^ n)⁻¹)) (q ^ 2)
          (q / x)) ∧
    (∀ (n : ℕ) (d q : K),
      q ≠ 0 → d ≠ 0 →
      (∀ j < 2 * n, q ^ (j + 1) ≠ 1) →
      (∀ j < 2 * n, -(d * q ^ j) ≠ q ^ n) →
      phi31 n (q ^ n)⁻¹ d (-(d * q * (q ^ n)⁻¹)) (-(d * (q ^ n)⁻¹)) q (q ^ n / (d * q)) =
        phi21 n ((q ^ 2) ^ n)⁻¹ (d ^ 2) (-(d * (q ^ n)⁻¹)) (q ^ 2) (-(q ^ n / d))) ∧
    (∀ (n : ℕ) (x q : K),
      q ≠ 0 → x ≠ 0 →
      (∀ j < 2 * n, q ^ (j + 1) ≠ 1) →
      phi31 n (q ^ n)⁻¹ (-(q ^ n)⁻¹) x ((q ^ (2 * n))⁻¹) q (-x⁻¹) =
        qPoch (q / (x * (q ^ 2) ^ n)) (q ^ 2) n / qPoch (q / (q ^ 2) ^ n) (q ^ 2) n) := by
  sorry

end OMA.S_mo_194927
