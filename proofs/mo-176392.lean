import OMAStatements.S_mo_176392

/-!
Source: https://mathoverflow.net/questions/176392
Credit: @Kay0k1

Formal Tate shift for absolutely convergent real Dirichlet series at even weight 2r: multiplying coefficients by n^(r-1) transports the central value to the endpoint, with unique shift. Not an identification of Skinner-Urban conventions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_176392.main := by
  intro r hr a ha
  constructor
  · apply tsum_congr
    intro n
    rw [show 2*r-1 = r+(r-1) by omega, pow_add]
    field_simp
  · exact ⟨r-1, by omega, fun s hs => by omega⟩
