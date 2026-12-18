import OMAStatements.S_oeis_a085785

open OMA.S_oeis_a085785

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085785.main) := by
  intro h
  obtain ⟨m, hm⟩ := h 1 le_rfl
  norm_num [Function.iterate_fixed, f, Int.ceil_eq_iff] at hm
