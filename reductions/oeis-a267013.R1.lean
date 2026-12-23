import OMAStatements.S_oeis_a267013

/-!
# Reduction of OEIS A267013

The target asserts **three concrete values** of the same counting function at consecutive arguments:

  `primeTypeCount 14 = 190402538 ∧ primeTypeCount 15 = 1378294708 ∧ primeTypeCount 16 = 10437142874`

Each conjunct is an independent computation: `primeTypeCount 15` says nothing about `primeTypeCount 16`, and although
the arguments are consecutive there is no recursion making one follow from the other — each is a separate enumeration
result. So the conjunction splits into three separately checkable computations, and `main` regroups them. Splitting is
worthwhile because each value can be verified (or attacked) on its own, and a single wrong value does not invalidate
work on the others.
-/

namespace OMA.R_oeis_a267013_R1

open OMA.S_oeis_a267013

/-- The value at `14`. -/
def H1 : Prop := primeTypeCount 14 = 190402538

/-- The value at `15`. -/
def H2 : Prop := primeTypeCount 15 = 1378294708

/-- The value at `16`. -/
def H3 : Prop := primeTypeCount 16 = 10437142874

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a267013.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a267013_R1
