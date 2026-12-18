import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Noetherian.Defs

/-!
# Can we prove an open affine subscheme of a noetherian scheme is noetherian without Axiom of Choice?

Source: https://mathoverflow.net/questions/164065

The question highlights the key affine gluing step for Noetherian schemes: if `Spec A` is
covered by finitely many distinguished open affines `Spec A_{f_i}` with each `A_{f_i}`
Noetherian, and the elements `f_i` generate the unit ideal of `A` (the algebraic covering
condition emphasized in the discussion), then `A` itself is Noetherian.
-/

namespace OMA.S_mo_164065

/-- If a finite set `s` of elements of a commutative ring `A` generates the unit ideal and
each localization `Localization.Away f` (`f ∈ s`) is Noetherian, then `A` is Noetherian. -/
theorem main :
    ∀ (A : Type) [CommRing A] (s : Finset A),
      Ideal.span (s : Set A) = ⊤ →
      (∀ f ∈ s, IsNoetherianRing (Localization.Away f)) →
      IsNoetherianRing A := by
  sorry

end OMA.S_mo_164065
