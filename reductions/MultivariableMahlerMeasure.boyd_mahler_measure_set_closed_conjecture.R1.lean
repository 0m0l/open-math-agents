import FormalConjectures.Wikipedia.MultivariableMahlerMeasure

-- Reduction MultivariableMahlerMeasure.boyd_mahler_measure_set_closed_conjecture.R1 of Boyd's Closedness Conjecture.
-- Boyd's own formulation.  By Lawton's limit theorem every multivariable value is a limit of
-- one-variable values (H1, a known theorem), so the union of the value sets is closed as soon
-- as every limit of one-variable values is a multivariable value (H2, the open core).

namespace OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_set_closed_conjecture_R1

open MultivariableMahlerMeasure

/-- Density: every Mahler measure of an integer polynomial in n variables is a limit of
Mahler measures of integer polynomials in one variable. -/
def H1 : Prop := ∀ n : ℕ, intLogMahlerSet n ⊆ closure (intLogMahlerSet 1)

/-- Every limit of one-variable Mahler measures of integer polynomials is the Mahler measure
of an integer polynomial in some number of variables. -/
def H2 : Prop := closure (intLogMahlerSet 1) ⊆ ⋃ n, intLogMahlerSet n

theorem main : H1 → H2 →
    type_of% @MultivariableMahlerMeasure.boyd_mahler_measure_set_closed_conjecture := by
  intro h1 h2
  apply closure_subset_iff_isClosed.mp
  exact (closure_minimal (Set.iUnion_subset h1) isClosed_closure).trans h2

end OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_set_closed_conjecture_R1
