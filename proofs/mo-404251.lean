import OMAStatements.S_mo_404251

/-!
Source: https://mathoverflow.net/questions/404251
Credit: @Kay0k1

Two adjacent degrees with known total multiplicity: recover both multiplicities and characterize occurrence from total and signed multiplicity. Without the total, simultaneous additions are invisible. No geometric concentration assumed outside this case.
-/

open OMA.S_mo_404251

theorem OMA.solution : type_of% @OMA.S_mo_404251.main := by
  intro a b t v ht hv
  exact ⟨by omega, by omega, by omega, by omega, fun k => by omega⟩
