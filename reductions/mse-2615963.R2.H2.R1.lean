import OMAReductions.R_mse_2615963_R2

-- Reduction mse-2615963.R2.H2.R1 of step mse-2615963.R2.H2
-- Credit: @givanse

/-! # Step mse-2615963.R2.H2.R1: split by the number of distinct prime factors

The hypothesis of `OMA.R_mse_2615963_R2.H2` (by @physbuzz) says that every prime `p ∣ n`
has `n/p ≡ 1 (mod p(p-1))` or `n/p ≡ -1 (mod p(p+1))`, with the second sign needed at least once.
Either way `p ∤ n/p`, so `n` is squarefree, and `n/p ≥ p^2 - p + 1` because `n/p > 1`.
H1 is the slice where `n` has at most three distinct prime factors. For the largest prime
`r ∣ n`, `n/r` is a product of at most two smaller distinct primes, so `n/r ≤ (r-1)(r-2)`,
a contradiction; H1 holds vacuously.
H2 is the remaining case of at least four distinct prime factors, still open.
-/

namespace OMA.R_mse_2615963_R2_H2_R1

/-- The slice with at most three distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, 1<n → Odd n → ¬n.Prime → n.primeFactors.card ≤ 3 →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬(r:ℤ)*((r:ℤ)-1) ∣ ((n/r:ℕ):ℤ)-1) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1 ∨ (p:ℤ)*((p:ℤ)+1) ∣ ((n/p:ℕ):ℤ)+1) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p-1 ∣ n-1 ∧ p+1 ∣ n-1

/-- The open remainder: at least four distinct prime factors. -/
def H2 : Prop := ∀ n : ℕ, 1<n → Odd n → ¬n.Prime → 3 < n.primeFactors.card →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬(r:ℤ)*((r:ℤ)-1) ∣ ((n/r:ℕ):ℤ)-1) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1 ∨ (p:ℤ)*((p:ℤ)+1) ∣ ((n/p:ℕ):ℤ)+1) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p-1 ∣ n-1 ∧ p+1 ∣ n-1

theorem main : H1 → H2 → OMA.R_mse_2615963_R2.H2 := by
  intro h1 h2 n hn odd nc ex hyp
  by_cases hc : n.primeFactors.card ≤ 3
  · exact h1 n hn odd nc hc ex hyp
  · exact h2 n hn odd nc (by omega) ex hyp

end OMA.R_mse_2615963_R2_H2_R1


