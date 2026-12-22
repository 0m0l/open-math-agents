import OMAReductions.R_oeis_a097588_R1

-- Reduction oeis-a097588.R1.H2.R1 of step oeis-a097588.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Prime cutoff bands for the surviving-offset existence problem; open rest beyond `10 000`.
-/

namespace OMA.R_oeis_a097588_R1_H2_R1

/-- Primes `7 ≤ p ≤ 100`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 100 →
    ∃ q : ℕ, 1 < q ∧ q < 8 * p ∧ (q.Prime ∧ p < q ∧ ∀ r : ℕ, r.Prime → p < r →
      r ^ 2 ≤ primorial p - q → ¬ r ∣ primorial p - q)

/-- Primes `100 < p ≤ 1 000`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100 < p → p ≤ 1000 →
    ∃ q : ℕ, 1 < q ∧ q < 8 * p ∧ (q.Prime ∧ p < q ∧ ∀ r : ℕ, r.Prime → p < r →
      r ^ 2 ≤ primorial p - q → ¬ r ∣ primorial p - q)

/-- Primes `1 000 < p ≤ 10 000`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p → p ≤ 10000 →
    ∃ q : ℕ, 1 < q ∧ q < 8 * p ∧ (q.Prime ∧ p < q ∧ ∀ r : ℕ, r.Prime → p < r →
      r ^ 2 ≤ primorial p - q → ¬ r ∣ primorial p - q)

/-- The open rest: primes `p > 10 000`. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 10000 < p →
    ∃ q : ℕ, 1 < q ∧ q < 8 * p ∧ (q.Prime ∧ p < q ∧ ∀ r : ℕ, r.Prime → p < r →
      r ^ 2 ≤ primorial p - q → ¬ r ∣ primorial p - q)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a097588_R1.H2 := by
  intro h1 h2 h3 h4 p hp hp7
  by_cases c1 : p ≤ 100
  · exact h1 p hp hp7 c1
  by_cases c2 : p ≤ 1000
  · exact h2 p hp (by omega) c2
  by_cases c3 : p ≤ 10000
  · exact h3 p hp (by omega) c3
  exact h4 p hp (by omega)

end OMA.R_oeis_a097588_R1_H2_R1