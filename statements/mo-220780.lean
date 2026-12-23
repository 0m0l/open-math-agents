import Mathlib

/-!
# A category with all small products and equalizers is complete

Source: https://mathoverflow.net/questions/220780 (A completeness criterion for ∞-categories),
question body: for ordinary categories the limit of a functor from a small category can be
constructed from products and equalizers, which gives the criterion that a category is complete if
it admits all products and equalizers. The question states this as the known starting point
before asking for an analogue in Riehl and Verity's ∞-cosmoi.

Credit: @yhay81

Conventions. The ordinary-category criterion of the question body is stated for a locally small
category `D` (objects in `Type 1`, morphisms in `Type`, the setting of `Type` itself):
"all products" is `HasProducts.{0} D` (products indexed by small types), "equalizers" is
`HasEqualizers D`, and "complete" is `HasLimits D` (limits of all small diagrams).

Not stated: the question's actual subject, the analogue in an ∞-cosmos, and the comments'
Bousfield–Kan formula.
-/

namespace OMA.S_mo_220780

open CategoryTheory Limits

theorem main :
    ∀ (D : Type 1) [Category.{0} D], HasProducts.{0} D → HasEqualizers D → HasLimits D := by
  sorry

end OMA.S_mo_220780
