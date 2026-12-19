import OMAReductions.R_oeis_a248029_R1_H1_R1

-- Reduction oeis-a248029.R1.H1.R1.H1.R1 of step oeis-a248029.R1.H1.R1.H1
-- Credit: @EN1AK

/-!
# The odd divisor-sum case of Sun's A248029 conjecture

For odd `n`, write `σ(n)` as the product of its prime-power geometric sums.  If
`σ(n)` is odd then every geometric sum is odd.  Since every prime is odd, this
forces every prime exponent to be even.  The residual statement can therefore
be attacked with the additional hypothesis that `n` is a square.
-/

namespace OMA.R_oeis_a248029_R1_H1_R1_H1_R1

/-- Parity of the divisor sum forces all prime exponents to be even. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → Odd (∑ d ∈ n.divisors, d) →
    ∀ p ∈ n.primeFactors, Even (n.factorization p)

/-- A nonzero natural number with even prime exponents is a square. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≠ 0 → (∀ p ∈ n.primeFactors, Even (n.factorization p)) → IsSquare n

/-- The residual witness problem, now with the square structure available. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n →
    Odd (∑ d ∈ n.divisors, d) → IsSquare n →
    (∀ k t : ℕ, 2^k ∣ (∑ d ∈ n.divisors, d) →
      (∀ p ∈ n.primeFactors, 2*t+3 ≤ p) →
      (2*t+1)*(2^(k+1))^2 < 2*(n.primeFactors.card+t)+1) →
    (∀ b t : ℕ, n = b*t → t.Coprime b → Odd t → Squarefree t → 2*b < (∑ j ∈ b.divisors, j)) ∧
    (∀ a u : ℕ, n = 2^a*u → Odd u → 2*u < (∑ j ∈ u.divisors, j)) ∧
    (∀ a u d : ℕ, n = 2^a*u → Odd u → d ∣ (∑ j ∈ u.divisors, j) → u+1 < d → 2*u < d) ∧
    (∀ d : ℕ, d ∣ 2*(∑ j ∈ n.divisors, j) → n+2 < d → 2*n < d) →
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (m+n) ∣ Nat.totient m * (∑ j ∈ n.divisors, j)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a248029_R1_H1_R1.H1 := by
  intro hparity hsquare hresidual n hn ho hsum hbound hprevious
  exact hresidual n hn ho hsum (hsquare n (by omega) (hparity n hn ho hsum))
    hbound hprevious

end OMA.R_oeis_a248029_R1_H1_R1_H1_R1
