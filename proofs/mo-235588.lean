import OMAStatements.S_mo_235588
import Mathlib

/-!
This is Pajor's lemma, available in Mathlib as `Finset.card_le_card_shatterer`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235588.main := by
  intro n F
  exact F.card_le_card_shatterer
