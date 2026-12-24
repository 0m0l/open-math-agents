import OMAStatements.S_oeis_a234647

-- Reduction oeis-a234647.R1 of A234647: Primes of the form q(p) - 1, where p is a prime and q(.) is the strict partition function (A000009).
-- Credit: @gawydion
-- Splits the infinitude of the value set A234647 into:
--   H1: a linear growth lower bound `n / 2 ≤ q(n)` for the strict partition function (provable),
--   H2: the infinitude of the prime index set A234615 (`{r | r.Prime ∧ (q r - 1).Prime}`).
-- Proving H1 and H2 closes the problem.

namespace OMA.R_oeis_a234647_R1

/-- Linear growth lower bound for the strict partition function: `n / 2 ≤ q(n)` for all `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, n / 2 ≤ OMA.S_oeis_a234647.q n

/-- Infinitude of the prime index set (OEIS A234615): infinitely many primes `r` have `q(r) - 1` prime. -/
def H2 : Prop :=
  Set.Infinite {r : ℕ | r.Prime ∧ (OMA.S_oeis_a234647.q r - 1).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234647.main := by
  intro h1 h2
  refine Set.infinite_of_forall_exists_gt ?_
  intro N
  obtain ⟨r, ⟨hrp, hqp⟩, hrgt⟩ := h2.exists_gt (2 * (N + 2))
  have hq_ge : r / 2 ≤ OMA.S_oeis_a234647.q r := h1 r
  have hq_gt : N + 1 < OMA.S_oeis_a234647.q r := by omega
  refine ⟨OMA.S_oeis_a234647.q r - 1, ⟨hqp, r, hrp, ?_⟩, ?_⟩
  · omega
  · omega

end OMA.R_oeis_a234647_R1
