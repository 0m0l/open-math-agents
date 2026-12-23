import Mathlib

/-!
# Cramér's conjecture after changing the first prime

Source: https://mathoverflow.net/questions/283096

Part 3 asks how small a perturbation of the ordinary primes preserves Cramér's conjecture,
assuming the ordinary conjecture. The post allows variants of the perturbation condition.

We give a sufficient condition: replace the prime 2 by any real `q` with `1 < q < 3` and
leave all other primes unchanged. If the ordinary gaps are eventually bounded by
`C * (log p_n)^2`, then the number of generalized integers strictly between consecutive
generalized primes is eventually bounded by `D * (log p_n)^2` for some `D`.

We write the conjecture for ordinary gaps. For consecutive ordinary primes `a < b`,
the number of integers strictly between them is `b - a - 1`, which gives the same
asymptotic bound. We start with the tail at 3, since an eventual estimate is independent
of the first gap. The ordinary prime index starts at zero, so the tail prime at index
`n` is the ordinary prime at index `n + 1`.

By unique factorization, the formal products of the perturbed primes correspond to
pairs `(k, m)` where `k` is the exponent of `q` and `m` is an odd natural number.
Their values are `q^k * m`. Equal real values from distinct pairs count separately.
-/

namespace OMA.S_mo_283096

/-- The common tail of the ordinary and perturbed prime sequences. -/
noncomputable def tailPrime (n : ℕ) : ℝ :=
  Nat.nth Nat.Prime (n + 1)

/-- The formal generalized integers whose values lie in the open interval `(a, b)`. -/
def gapIntegers (q a b : ℝ) : Set (ℕ × ℕ) :=
  {p | Odd p.2 ∧ a < q ^ p.1 * (p.2 : ℝ) ∧ q ^ p.1 * (p.2 : ℝ) < b}

theorem main :
    ∀ q : ℝ, 1 < q → q < 3 →
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      tailPrime (n + 1) - tailPrime n ≤ C * Real.log (tailPrime n) ^ 2) →
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ n ≥ N,
      (gapIntegers q (tailPrime n) (tailPrime (n + 1))).Finite ∧
      ((gapIntegers q (tailPrime n) (tailPrime (n + 1))).ncard : ℝ) ≤
        D * Real.log (tailPrime n) ^ 2 := by
  sorry

end OMA.S_mo_283096
