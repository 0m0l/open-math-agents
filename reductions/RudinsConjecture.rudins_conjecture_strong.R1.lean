import FormalConjectures.Wikipedia.RudinsConjecture

-- Reduction of Rudin's conjecture (strong form) for @Alphino1.
-- Q(N; q, a) counts squares in the first N terms of the progression q*n + a.
-- Qmax N is the largest such count over all nontrivial progressions.
-- The target is the equality Q N 24 1 = Qmax N for N >= 6.
-- H1: the progression 24*n+1 cannot exceed the maximum (attained-supremum bound).
-- H2: no nontrivial progression can beat 24*n+1 (the open extremal bound).
-- These are opposite inequalities, each with its own mathematical content.

namespace OMA.R_RudinsConjecture_rudins_conjecture_strong_R1

/-- Lower side of the extremal problem: the count for 24*n+1 is below the maximum. -/
def H1 : Prop :=
  ∀ N : ℕ, 6 ≤ N → RudinsConjecture.Q N 24 1 ≤ RudinsConjecture.Qmax N

/-- Upper side of the extremal problem: the maximum is attained by 24*n+1. -/
def H2 : Prop :=
  ∀ N : ℕ, 6 ≤ N → RudinsConjecture.Qmax N ≤ RudinsConjecture.Q N 24 1

theorem main : H1 → H2 → type_of% @RudinsConjecture.rudins_conjecture_strong := by
  intro h1 h2 N hN
  exact le_antisymm (h1 N hN) (h2 N hN)

end OMA.R_RudinsConjecture_rudins_conjecture_strong_R1
