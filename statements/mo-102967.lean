import Mathlib

/-!
# Adjunction between Pro and Ind Completions
Source: https://mathoverflow.net/questions/102967

The first question asks whether the canonical functors U and F are always
faithful and preserve both epimorphisms and monomorphisms. The answer is no:
U can fail faithfulness for a small model of finitely generated abelian groups.
The pro-object of the doubling tower of integers has distinct projection and
zero maps to the constant integers, and U identifies them. Lean uses the
opposite of the ind-category of the opposite category for the pro-category,
and specifies U by its restriction along the pro-embedding and preservation
of small cofiltered limits. The theorem quantifies over every such U; that one
exists (here Ind(C) is equivalent to all abelian groups, and U sends a pro-system to
its inverse limit there) is standard but is not formalized. The answer on the page explains the adjunction.
The separate preservation and reference requests are left open here.
-/

namespace OMA.S_mo_102967

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∃ (C : Type) (_ : SmallCategory C), HasFiniteLimits C ∧ HasFiniteColimits C ∧
      ∀ U : (Ind Cᵒᵖ)ᵒᵖ ⥤ Ind C,
        Nonempty ((Ind.yoneda (C := Cᵒᵖ)).rightOp ⋙ U ≅ Ind.yoneda (C := C)) →
        (∀ (J : Type) [SmallCategory J] [IsCofiltered J], PreservesLimitsOfShape J U) →
        ¬ U.Faithful := by
  sorry

end OMA.S_mo_102967
