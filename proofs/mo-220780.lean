import OMAStatements.S_mo_220780
import Mathlib

namespace OMA.MO220780

open OMA.S_mo_220780

open OMA.S_mo_220780

open CategoryTheory Limits

theorem main' : 
    ∀ (D : Type 1) [Category.{0} D], HasProducts.{0} D → HasEqualizers D → HasLimits D
    := by
  intro D _ h1 h2
  exact @has_limits_of_hasEqualizers_and_products D _ h1 h2

end OMA.MO220780

theorem OMA.solution : type_of% @OMA.S_mo_220780.main := by
  exact OMA.MO220780.main'
