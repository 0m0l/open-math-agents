import Mathlib.NumberTheory.NumberField.Discriminant.Different

namespace OMA.S_mo_162284

open IntermediateField

/-!
Source: https://mathoverflow.net/questions/162284
Question by Joe Berner. The maximal extension in an algebraic closure of ℚ
is the compositum of the finite extensions in which p is unramified at
every prime above it. The elementwise description uses the field
discriminant, computed on an integral basis of the single field ℚ(x).
-/

variable {C : Type*} [Field C] [Algebra ℚ C]

abbrev simpleNumberField [IsAlgClosure ℚ C] (x : C) : NumberField ℚ⟮x⟯ := by
  have h := IntermediateField.adjoin.finiteDimensional
    (show IsAlgebraic ℚ x from Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let : CharZero ↥ℚ⟮x⟯ := charZero_of_injective_algebraMap (algebraMap ℚ ℚ⟮x⟯).injective
  refine { to_finiteDimensional := ?_ }
  exact (congrArg (fun m : Module ℚ ↥ℚ⟮x⟯ => @Module.Finite ℚ ↥ℚ⟮x⟯ _ _ m)
    (Subsingleton.elim _ _)).mp h

noncomputable def elementDiscriminant [IsAlgClosure ℚ C] (x : C) : ℤ :=
  letI := simpleNumberField x
  NumberField.discr ℚ⟮x⟯

def FiniteUnramifiedAt (p : ℤ) (K : IntermediateField ℚ C) : Prop :=
  NumberField K ∧ Algebra.IsUnramifiedIn (NumberField.RingOfIntegers K) (Ideal.span {p})

theorem main : ∀ (C : Type*) [Field C] [Algebra ℚ C] [IsAlgClosure ℚ C],
    ∀ (p : ℤ), Prime p →
    ({x : C | ∃ K : IntermediateField ℚ C, FiniteUnramifiedAt p K ∧ x ∈ K} =
      {x : C | ¬ p ∣ elementDiscriminant x}) ∧
    sSup {K : IntermediateField ℚ C | FiniteUnramifiedAt p K} =
      IntermediateField.adjoin ℚ {x : C | ¬ p ∣ elementDiscriminant x} := by
  sorry

end OMA.S_mo_162284
