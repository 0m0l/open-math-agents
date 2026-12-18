import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Basic

namespace OMA.S_mo_348436

open CategoryTheory CategoryTheory.Limits

/--
Non-preservation of products by the discrete space functor `Set → Top`
(MathOverflow 348436, comment by Todd Trimble):
1. Cantor space `ℕ → Bool` (equipped with the product topology of discrete `Bool`) is not discrete.
2. Consequently, the discrete space functor `TopCat.discrete : Type 0 ⥤ TopCat.{0}` does not
   preserve countable products (`¬ PreservesLimitsOfShape (Discrete ℕ) TopCat.discrete`).
-/
theorem main :
    ¬ DiscreteTopology (ℕ → Bool) ∧
    ¬ PreservesLimitsOfShape (Discrete ℕ) TopCat.discrete.{0} := by
  sorry

end OMA.S_mo_348436
