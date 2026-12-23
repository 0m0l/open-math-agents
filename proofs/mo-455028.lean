import OMAStatements.S_mo_455028

theorem OMA.solution : type_of% @OMA.S_mo_455028.main := by
  rintro Alg Representable Schema Sentence instances models fixed ⟨book, h⟩
  exact fixed 3 (by norm_num) ⟨book, h 3⟩
