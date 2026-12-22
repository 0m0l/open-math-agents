import OMAStatements.S_mo_214476

open OMA.S_mo_214476

theorem OMA.solution : type_of% @OMA.S_mo_214476.main := by
  intro n i j χ V _ _ D K L H E C B R hK hH hE hL hR
  rw [map_smul, hE, map_add, map_sub, map_smul, hK, hH, hL]
  by_cases h : i = j <;>
    simp [hR, Finset.sum_sub_distrib, Finset.sum_add_distrib, h] <;> ring
