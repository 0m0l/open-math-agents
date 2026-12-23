import OMAStatements.S_oeis_a105887

/-!
# Reduction of OEIS A105887

The target asserts four **independent instances** of the same predicate `Claim`, each at a different index and with its own
pair of rational parameters:

  `Claim 7 (10/47) (80/95) ∧ Claim 11 (12/47) (96/95) ∧ Claim 13 (10/47) (80/95) ∧ Claim 14 (15/47) (120/95)`

Each conjunct is a separate assertion about a different index, so establishing one says nothing about another. Because the
predicate `Claim` takes the two rationals as arguments, the four claims — despite sharing a name — are four distinct
Propositions with no logical entailment between them. Splitting gives four separately attackable (and separately checkable)
instances, and `main` regroups them.
-/

namespace OMA.R_oeis_a105887_R1

open OMA.S_oeis_a105887

/-- The instance at `7`. -/
def H1 : Prop := Claim 7 (10 / 47) (80 / 95)

/-- The instance at `11`. -/
def H2 : Prop := Claim 11 (12 / 47) (96 / 95)

/-- The instance at `13`. -/
def H3 : Prop := Claim 13 (10 / 47) (80 / 95)

/-- The instance at `14`. -/
def H4 : Prop := Claim 14 (15 / 47) (120 / 95)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a105887.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a105887_R1
