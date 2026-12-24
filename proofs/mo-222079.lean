import OMAStatements.S_mo_222079

/-!
Source: https://mathoverflow.net/questions/222079
Credit: @Kay0k1

For a curve target of genus h > 1, the unmarked virtual dimension vanishes exactly at the unramified genus. With Riemann-Hurwitz imposed, it equals total ramification. No virtual integration is claimed.
-/

open OMA.S_mo_222079

theorem OMA.solution : type_of% @OMA.S_mo_222079.main := by
  intro g h d b hh hd hr
  refine ⟨by linarith, ⟨fun hb => by linarith, fun hg => by linarith⟩, ?_⟩
  intro hb
  nlinarith [mul_nonneg (show 0 ≤ d-1 by omega) (show 0 ≤ h-1 by omega)]
