import OMAReductions.R_mo_230382_R1

/-!
# Proof of mo-230382.R1.H1

Choosing `m₀ = N - 1`, `m₁ = 1`, and `j = r` witnesses that
`((N - 1).choose r) = (N - 1).choose r * 1.choose 0` belongs to the defining set.
-/

theorem OMA.solution : OMA.R_mo_230382_R1.H1 := by
  intro N r hN _ _
  refine ⟨N - 1, 1, r, by omega, by omega, by omega, le_rfl, ?_⟩
  simp
