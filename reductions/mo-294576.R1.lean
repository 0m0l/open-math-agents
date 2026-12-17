import OMAStatements.S_mo_294576

-- Reduction mo-294576.R1 of Is the conjunction of Goldbach and NFPR conjecture actually equivalent to Hardy-Littlewood k-tuple conjecture?
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R1 for mo-294576 (Goldbach and NFPR versus the prime tuples conjecture)

The target is an equivalence, so it splits into its two independent implications.

* H1: the conjunction of Goldbach and NFPR implies the Hardy-Littlewood prime tuples
  conjecture in its infinitude form.
* H2: the prime tuples conjecture implies both Goldbach and NFPR.

Neither implication is known; each one is a separate open problem, and the two directions
share no argument (one produces infinitely many prime tuples from bounds on prime pair radii,
the other produces bounds on radii from infinitely many prime tuples). Proving both steps
closes the problem; proving one of them leaves the other direction open.
-/

namespace OMA.R_mo_294576_R1

open OMA.S_mo_294576

/-- Forward direction: Goldbach and NFPR together imply the prime tuples conjecture. -/
def H1 : Prop :=
  (goldbach ∧ nfpr) → primeTuples

/-- Backward direction: the prime tuples conjecture implies Goldbach and NFPR. -/
def H2 : Prop :=
  primeTuples → (goldbach ∧ nfpr)

theorem main : H1 → H2 → type_of% @OMA.S_mo_294576.main := by
  intro h1 h2
  exact Iff.intro h1 h2

end OMA.R_mo_294576_R1
