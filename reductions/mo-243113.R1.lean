import OMAStatements.S_mo_243113

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_243113_R1

open OMA.S_mo_243113 (projLimRing)

/-- A surjective tower of principal ideal domains has a limit isomorphic to one of its stages.
This applies in particular to towers of fields and discrete valuation rings. -/
def H1 : Prop :=
  ∀ (R : ℕ → Type) [∀ i, CommRing (R i)]
    (φ : ∀ i : ℕ, R (i + 1) →+* R i),
    (∀ i, IsDomain (R i) ∧ IsPrincipalIdealRing (R i)) →
    (∀ i, Function.Surjective (φ i)) →
    ∃ i, Nonempty (projLimRing R φ ≃+* R i)

/-- The remaining regularity assertion, for towers with at least one stage that is not a PID. -/
def H2 : Prop :=
  ∀ (R : ℕ → Type) [∀ i, CommRing (R i)] [∀ i, IsRegularLocalRing (R i)]
    (φ : ∀ i : ℕ, R (i + 1) →+* R i),
    (∀ i, ringKrullDim (R i) < ⊤) →
    (∀ i, Function.Surjective (φ i)) →
    (∃ i, ¬ (IsDomain (R i) ∧ IsPrincipalIdealRing (R i))) →
    ∀ (Q : Ideal (projLimRing R φ)) [Q.IsPrime],
      Q.height < ⊤ → IsRegularLocalRing (Localization.AtPrime Q)

theorem main : H1 → H2 → type_of% @OMA.S_mo_243113.main := by
  classical
  intro h₁ h₂ R _ _ φ hdim hsurj Q _ hQ
  refine ⟨?_, IsLocalization.AtPrime.ringKrullDim_eq_height Q _⟩
  by_cases hPID : ∀ i, IsDomain (R i) ∧ IsPrincipalIdealRing (R i)
  · obtain ⟨i, ⟨e⟩⟩ := h₁ R φ hPID hsurj
    letI := (hPID i).1
    letI := (hPID i).2
    letI : IsRegularRing (R i) := inferInstance
    letI : IsRegularRing (projLimRing R φ) := IsRegularRing.of_ringEquiv e.symm
    exact IsRegularRing.isRegularLocalRing_localization Q
  · exact h₂ R φ hdim hsurj (not_forall.mp hPID) Q hQ

end OMA.R_mo_243113_R1
