import OMAStatements.S_oeis_a211873

theorem OMA.solution : type_of% @OMA.S_oeis_a211873.main := by
  grind [OMA.S_oeis_a211873.fromDigits]
