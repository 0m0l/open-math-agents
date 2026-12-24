import OMAStatements.S_mo_128756

open OMA.S_mo_128756

theorem OMA.solution : type_of% @OMA.S_mo_128756.main := by
  intro M _ _ _ _ _ h
  exact exists_idempotent_of_compact_t2_of_continuous_mul_left h
