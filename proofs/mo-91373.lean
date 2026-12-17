import OMAStatements.S_mo_91373
import Mathlib

open OMA.S_mo_91373 

theorem OMA.solution : type_of% @OMA.S_mo_91373.main :=
  fun _ _ _ _ t h => (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp h
