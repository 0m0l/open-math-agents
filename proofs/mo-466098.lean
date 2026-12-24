import OMAStatements.S_mo_466098

/-!
Source: https://mathoverflow.net/questions/466098
Credit: @Kay0k1

Degree zero, finite etale permutation model. The characteristic function of a subset is monodromy invariant exactly when the subset is stable. No construction of higher cycle classes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466098.main := by
  intro G X K _ _ _ Z _
  constructor
  · intro h g x hx
    by_contra hn
    have e := h g (g • x)
    simp [hx, hn] at e
  · intro h g x
    have e : g⁻¹ • x ∈ Z ↔ x ∈ Z := ⟨fun a => by simpa using h g _ a, h g⁻¹ x⟩
    simp only [e]
