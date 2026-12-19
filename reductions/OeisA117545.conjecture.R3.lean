import FormalConjectures.OEIS.«117545»

-- Reduction OeisA117545.conjecture.R3 of Least $k$ such that cyclotomic polynomial $\Phi_k(n)$ is prime
-- Credit: @CrimsonSithria
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA117545_conjecture_R3

/-- The lower-neighbour case: if `n - 1` is prime, some positive cyclotomic index gives a prime
value at `n`. The expected witness is `k = 1`, since `Φ₁(x) = x - 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (n - 1).Prime →
    ∃ k : ℕ, 0 < k ∧ ((Polynomial.cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime

/-- The upper-neighbour case: if `n + 1` is prime, some positive cyclotomic index gives a prime
value at `n`. The expected witness is `k = 2`, since `Φ₂(x) = x + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (n + 1).Prime →
    ∃ k : ℕ, 0 < k ∧ ((Polynomial.cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime

/-- The genuinely hard case: both neighbours are composite, so neither `Φ₁` nor `Φ₂` supplies the
prime value and a larger cyclotomic index is needed. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ (n - 1).Prime → ¬ (n + 1).Prime →
    ∃ k : ℕ, 0 < k ∧ ((Polynomial.cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime

theorem main : H1 → H2 → H3 → type_of% @OeisA117545.conjecture := by
  intro hlower hupper hhard n hn
  by_cases hlow : (n - 1).Prime
  · exact hlower n hn hlow
  · by_cases hhigh : (n + 1).Prime
    · exact hupper n hn hhigh
    · exact hhard n hn hlow hhigh

end OMA.R_OeisA117545_conjecture_R3
