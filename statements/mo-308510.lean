import Mathlib

/-!
# Freyd's theorem: every small complete category is thin

Source: https://mathoverflow.net/questions/308510

In the discussion of foundations for category theory, the question recalls Freyd's theorem:
any small category that has all small limits (in particular, all small products) is thin, i.e.,
between any two objects there is at most one morphism.
-/

namespace OMA.S_mo_308510

open CategoryTheory CategoryTheory.Limits

/-- Freyd's theorem: every small category with all small limits is thin (every Hom-set is a
subsingleton). -/
theorem main :
    ∀ (C : Type) [SmallCategory C] [HasLimitsOfSize.{0, 0} C],
      ∀ (X Y : C), Subsingleton (X ⟶ Y) := by
  sorry

end OMA.S_mo_308510
