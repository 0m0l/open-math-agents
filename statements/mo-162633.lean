import Mathlib

/-! Source: https://mathoverflow.net/questions/162633 -/

namespace OMA.S_mo_162633

open CategoryTheory CategoryTheory.Limits

/-- Pulling a functor back along a fully faithful functor in the lax sense can destroy finite-limit preservation. -/
theorem main : ¬ ∀ (C D F : Type) [Category.{0} C] [Category.{0} D] [Category.{0} F]
    (p : C ⥤ D) (i : F ⥤ D), PreservesFiniteLimits p → i.Full → i.Faithful →
      PreservesFiniteLimits (Comma.snd p i) := by sorry

end OMA.S_mo_162633
