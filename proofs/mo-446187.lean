import OMAStatements.S_mo_446187

/-!
Source: https://mathoverflow.net/questions/446187
Credit: @Kay0k1

Mode-action transport: reindex operators along any equivalence of mode labels. This gives inverse transports and preserves and reflects every intertwiner. Assumes the mode identification; no vertex identities or DS lift.
-/

open OMA.S_mo_446187

theorem OMA.solution : type_of% @OMA.S_mo_446187.main := by
  intro A B V W e ρ σ f
  refine ⟨by funext a; simp, ?_, ?_⟩
  · intro h a x
    simpa using h (e a) x
  · intro h b x
    exact h (e.symm b) x
