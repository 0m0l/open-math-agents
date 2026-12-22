import OMAStatements.S_mo_452562
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452562.main := by
  intro L M _ s κ h1 h2 h3 h4
  simpa using FirstOrder.Language.exists_elementarySubstructure_card_eq L s κ h1 (by simpa using h2)
    (by simpa using h3) (by simpa using h4)
