import Mathlib

/-!
# k-almost primes in short intervals

Source: https://mathoverflow.net/questions/234393
MathOverflow question 234393 by Xiaoyu He (CC BY-SA 3.0).

The question asks for the smallest constant `c_k` such that every sufficiently large interval
`[x, x + x^{c_k}]` contains a `k`-almost prime, and remarks on whether `c_k → 0` as `k → ∞`.

Conventions:
* A `k`-almost prime is a positive integer with exactly `k` prime factors counted with
  multiplicity (`n ≠ 0 ∧ n.primeFactorsList.length = k`, i.e., `Ω(n) = k`).
* `c k` is the infimum of positive exponents `c : ℝ` for which `[x, x + x^c]` contains a
  `k`-almost prime for all sufficiently large real `x`. (For every `k ≥ 1`, `c = 1` is admissible
  by Bertrand's postulate applied to `2^(k - 1) * p`, so `c k ∈ [0, 1]`.)
* `main` states the question whether `c_k → 0` as `k → ∞` for exact `k`-almost primes.
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_234393

/-- A positive integer `n` is a `k`-almost prime if `Ω(n) = k` (counted with multiplicity). -/
def IsAlmostPrime (k n : ℕ) : Prop :=
  n ≠ 0 ∧ n.primeFactorsList.length = k

/-- Exponent `c > 0` is admissible for `k`-almost primes if every sufficiently large interval
`[x, x + x^c]` contains a `k`-almost prime. -/
def AdmissibleExponent (k : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ ∃ X₀ : ℝ, 1 ≤ X₀ ∧
    ∀ x : ℝ, X₀ ≤ x →
      ∃ n : ℕ, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + Real.rpow x c ∧ IsAlmostPrime k n

/-- Infimum of admissible short-interval exponents for `k`-almost primes. -/
noncomputable def c (k : ℕ) : ℝ :=
  sInf {r : ℝ | AdmissibleExponent k r}

theorem main :
    Filter.Tendsto (fun k : ℕ => c (k + 1)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_234393
