import OMAStatements.S_mo_241530
open OMA.S_mo_241530

-- gaussian equals bisec whenever both g-values are positive, so the two sets coincide and the strict inequality fails.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241530.main) :=
  have h p v w (a : 0 < g p v v) (b : 0 < g p w w) : gaussian p = bisec p v w := by
    rw [bisec, eq_div_iff (mul_pos a b).ne']; unfold g J; ring
  have hp p : 0 < g p (1,0) (1,0) := by simp [g, scale]; positivity
  (·.ne (congrArg sSup (Set.ext fun k => ⟨fun ⟨p, e⟩ => ⟨p, _, _, hp p, hp p, e ▸ h p _ _ (hp p) (hp p)⟩, fun ⟨p, v, w, a, b, e⟩ => ⟨p, e ▸ h p v w a b⟩⟩)))
