import OMAStatements.S_mo_296336

theorem OMA.solution : type_of% @OMA.S_mo_296336.main := by
  intro b
  constructor
  · rintro ⟨g, hg, h⟩
    have h1 : (b : ℤ) = 2 * g + 2 := by linarith
    have h2 : b = 2 * g + 2 := by exact_mod_cast h1
    exact ⟨by omega, ⟨g + 1, by omega⟩⟩
  · rintro ⟨h6, ⟨k, hk⟩⟩
    refine ⟨k - 1, by omega, ?_⟩
    have : 1 ≤ k := by omega
    push_cast [this, hk]
    ring
