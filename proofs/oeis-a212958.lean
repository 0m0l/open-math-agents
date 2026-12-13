import OMAStatements.S_oeis_a212958

open OMA.S_oeis_a212958

namespace D7DigitPairs

theorem whole : ¬ (type_of% @OMA.S_oeis_a212958.main) := by
  intro h
  have hh := (h 2 (by decide)).2
  have hc : pairCount 2 = 6 := by decide
  norm_num [hc] at hh

end D7DigitPairs

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a212958.main) := D7DigitPairs.whole
