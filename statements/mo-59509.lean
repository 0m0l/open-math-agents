import Mathlib

/-!
# Classification of sheaves of ℚ-modules over ℝ

Source: https://mathoverflow.net/questions/59509

The question asks whether the direct-sum classification by indecomposable
sheaves survives after dropping constructibility. We show that it fails at the
level of the decomposition itself. Some nonzero sheaf of rational vector
spaces on the real line admits no expression as a sum of indecomposable
sheaves, even with an arbitrary index set. A colimit cofan expresses the
categorical direct-sum property.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_59509

universe u

theorem main :
    ∃ F : (TopCat.of ℝ).Sheaf (ModuleCat.{0} ℚ), ¬ IsZero F ∧
      ∀ {ι : Type u} (S : ι → (TopCat.of ℝ).Sheaf (ModuleCat.{0} ℚ))
        (j : ∀ i, S i ⟶ F), IsColimit (Cofan.mk F j) → ∃ i, ¬ Indecomposable (S i) := by
  sorry

end OMA.S_mo_59509
