import Mathlib

/-!
Source: https://mathoverflow.net/questions/307591
Credit: @Kay0k1

Algebraic split-generation criterion for equivariant K groups over any field: a section gives a left inverse; generation by differences of pulled-back classes suffices for an additive isomorphism. Does not establish generation for arbitrary affine bundles.
-/

namespace OMA.S_mo_307591

theorem main :
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
    (pull : A →+ B) (sectionPull : B →+ A),
    (∀ a, sectionPull (pull a) = a) →
    Function.Injective pull ∧
    ((∀ b, ∃ x y, b = pull x - pull y) ↔
      ∃ e : A ≃+ B, (∀ a, e a = pull a) ∧ ∀ b, e.symm b = sectionPull b) := by
  sorry

end OMA.S_mo_307591
