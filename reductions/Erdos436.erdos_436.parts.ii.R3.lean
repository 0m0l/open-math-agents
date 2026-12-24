import FormalConjectures.ErdosProblems.«436»

namespace OMA.R_Erdos436_erdos_436_parts_ii_R3

-- Credit: @bigdegenenergy.

/-- The cubic case: the least positive start of a run of three nonzero cubes
has finite limsup along the primes. -/
def H1 : Prop :=
  Erdos436.runLimsup 3 3 < ⊤

/-- The open remainder: finiteness for odd exponents at least five. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k → Erdos436.runLimsup k 3 < ⊤

theorem main : H1 → H2 → type_of% @Erdos436.erdos_436.parts.ii := by
  intro cubic higher k hk hodd
  by_cases h : k = 3
  · subst k
    exact cubic
  · obtain ⟨j, hj⟩ := hodd
    exact higher k (by omega) ⟨j, hj⟩

end OMA.R_Erdos436_erdos_436_parts_ii_R3
