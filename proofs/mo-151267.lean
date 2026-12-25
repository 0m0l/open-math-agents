import OMAStatements.S_mo_151267

/-!
Source: https://mathoverflow.net/questions/151267
Credit: @Kay0k1

Conditional two-curve criterion in the ambient topology. If one connected curve is maximal proper special and another meets it and escapes it, their connected union lies in no proper special member. Does not establish existence in Siegel moduli.
-/

open OMA.S_mo_151267

theorem OMA.solution : type_of% @OMA.S_mo_151267.main := by
  intro X _ S C D hc hd hm he hmax
  refine ⟨hc.union hm hd, ?_⟩
  intro Z hz h
  apply hmax Z hz
  exact ⟨fun _ hx => h (Or.inl hx), fun hzc => he (fun _ hx => hzc (h (Or.inr hx)))⟩
