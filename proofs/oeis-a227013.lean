import OMAStatements.S_oeis_a227013

open OMA.S_oeis_a227013 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227013.main) := by
  grind [a, proposed, seriesCoeff, numeratorCoeff]
