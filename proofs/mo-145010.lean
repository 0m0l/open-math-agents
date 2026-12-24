import OMAStatements.S_mo_145010

/-!
Source: https://mathoverflow.net/questions/145010
Credit: @Kay0k1

Multisegment combinatorics only: for two linked integer segments the union/intersection move increases covering ranks by exactly a rectangle indicator. This does not identify the historical Fundamental Lemmas or establish any transfer theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_145010.main := by
  intro a b c d i j ha hc hb hij r
  unfold r
  split_ifs <;> omega
