import OMAStatements.S_mo_172649

/-!
# Conjunction split of `mo-172649`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_172649_R1

open OMA.S_mo_172649

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (IsPrincipalIdealRing ℤ ∧
      ¬ IsDomain (AdicCompletion (Ideal.span {(6 : ℤ)}) ℤ))

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ (K : Type) [Field K],
      IsDomain (AdicCompletion (MvPolynomial.idealOfVars Unit K) (MvPolynomial Unit K)) ∧
      IsPrincipalIdealRing
        (AdicCompletion (MvPolynomial.idealOfVars Unit K) (MvPolynomial Unit K)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_172649.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_172649_R1
