import OMAStatements.S_mo_161824

theorem OMA.solution : type_of% @OMA.S_mo_161824.main := by
  intro n A hA hn
  simpa using hA.four_dvd_card (by simpa using hn)
