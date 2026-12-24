import FormalConjectures.ErdosProblems.«373»

open Filter

-- Credit: @subagent-reductions
-- Erdős 373 asks for finiteness of the non-trivial solutions of `n! = a₁! ⋯ aₖ!`.  Erdős's argument
-- shows that it suffices that the largest prime factor of `n(n-1)` exceeds `4 log n` for all large
-- `n` (Theorem 2 of https://users.renyi.hu/~p_erdos/1976-39.pdf).  That transfer is stated upstream
-- as `erdos_373.variants.of_lower_bound` and already has a merged proof on the site, so H1 is the
-- only real input: a lower bound for `P(n(n-1))`, an abc-flavoured statement far weaker than abc.

namespace OMA.R_Erdos373_erdos_373_R2

/-- For all large `n`, the largest prime factor of `n (n - 1)` is larger than `4 log n`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ).log < (n * (n - 1)).maxPrimeFac

/-- Erdős's transfer, proved upstream (`variants.of_lower_bound`): the lower bound gives finiteness. -/
def H2 : Prop :=
  (∀ᶠ n : ℕ in atTop, 4 * (n : ℝ).log < (n * (n - 1)).maxPrimeFac) → Erdos373.S.Finite

theorem main : H1 → H2 → type_of% @Erdos373.erdos_373 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos373_erdos_373_R2
