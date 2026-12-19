import OMAStatements.S_mo_43679

/-!
# Reduction of `mo-43679`

Splits NP-completeness of the edge-triple partition problem into membership in NP and NP-hardness.
-/

namespace OMA.R_mo_43679_R1

open OMA.S_mo_43679

/-- Membership in NP. -/
def H1 : Prop :=
  inNP yesInstances

/-- NP-hardness via polynomial-time many-one reductions. -/
def H2 : Prop :=
  ∀ L : Set Bits, inNP L → ∃ f : Bits → Bits,
    poly id id f ∧ ∀ x, x ∈ L ↔ f x ∈ yesInstances

theorem main : H1 → H2 → type_of% @OMA.S_mo_43679.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_43679_R1
