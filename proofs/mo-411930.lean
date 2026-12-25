import OMAStatements.S_mo_411930

/-!
Source: https://mathoverflow.net/questions/411930
Credit: @Kay0k1

Nonidentifiability from moments through order three: two distinct symmetric empirical spectral laws of four by four real diagonal matrices. No plot is present in the supplied text; no identification of the pictured law is claimed.
-/

open OMA.S_mo_411930

theorem OMA.solution : type_of% @OMA.S_mo_411930.main := by
  refine ⟨1, 4, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  intro k hk
  interval_cases k <;> norm_num
