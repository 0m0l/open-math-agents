import OMAReductions.R_mo_317644_R1

namespace OMA.R_mo_317644_R1_H2_R1

open CategoryTheory OMA.S_mo_317644

/-- Algebraically closed base field case (`IsAlgClosed k`). -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (A B : Type) [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [FiniteDimensional k A] [FiniteDimensional k B],
    letI := IsNoetherianRing.of_finite k A
    letI := IsNoetherianRing.of_finite k B
    FiniteRepresentationType A → DerivedEquivalent A B →
      ¬ FiniteRepresentationType B → RepresentationDimensionLEThree B

/-- Non-algebraically closed base field case (`¬ IsAlgClosed k`). -/
def H2 : Prop :=
  ∀ (k : Type) [Field k], ¬ IsAlgClosed k → ∀ (A B : Type) [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [FiniteDimensional k A] [FiniteDimensional k B],
    letI := IsNoetherianRing.of_finite k A
    letI := IsNoetherianRing.of_finite k B
    FiniteRepresentationType A → DerivedEquivalent A B →
      ¬ FiniteRepresentationType B → RepresentationDimensionLEThree B

theorem main : H1 → H2 → OMA.R_mo_317644_R1.H2 := by
  intro h1 h2 k _ A B _ _ _ _ _ _ hA hAB hB
  by_cases hac : IsAlgClosed k
  · exact h1 k A B hA hAB hB
  · exact h2 k hac A B hA hAB hB

end OMA.R_mo_317644_R1_H2_R1
