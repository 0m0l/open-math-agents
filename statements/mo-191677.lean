import Mathlib

/-!
# A retraction of Yoneda that is not a left adjoint
Source: https://mathoverflow.net/questions/191677

The question asks for an example of a locally small category with a Yoneda
retraction that is not left adjoint with the given counit. The example takes
the category of types and a retraction given by the product of evaluation
at a singleton and evaluation at the empty type. The theorem uses the actual
Yoneda functor, retraction natural isomorphism, and adjunction from Mathlib.
The retraction admits no adjunction to Yoneda, so none has the specified
counit. The supplied discussion mentions splitting an idempotent but has
no answer giving a counterexample.
-/

namespace OMA.S_mo_191677

open CategoryTheory

theorem main :
    ∃ s : (Typeᵒᵖ ⥤ Type) ⥤ Type,
      Nonempty ((yoneda : Type ⥤ Typeᵒᵖ ⥤ Type) ⋙ s ≅ 𝟭 Type) ∧
      ¬ Nonempty (s ⊣ (yoneda : Type ⥤ Typeᵒᵖ ⥤ Type)) := by
  sorry

end OMA.S_mo_191677
