import OMAStatements.S_mo_28660

/-!
Source: https://mathoverflow.net/questions/28660
Credit: @Kay0k1

For the monodromy operator restricted to inertia invariants, the Deligne conductor correction equals its rank. Assumes the conductor formula, not local Langlands compatibility.
-/

open OMA.S_mo_28660

theorem OMA.solution : type_of% @OMA.S_mo_28660.main := by
  intro V _ _ _ N a
  have h := N.finrank_range_add_finrank_ker
  omega
