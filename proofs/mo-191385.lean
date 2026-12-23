import OMAStatements.S_mo_191385

open OMA.S_mo_191385

theorem OMA.solution : type_of% @OMA.S_mo_191385.main := by
  intro K _ _ _
  constructor
  · intro hA x
    constructor
    · rintro y ⟨q, rfl, hq⟩
      exact hq
    · intro b hb
      by_contra hlt
      push_neg at hlt
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
      have := hb ⟨q, rfl, h2.le⟩
      linarith
  · intro h
    rw [archimedean_iff_rat_lt]
    by_contra hn
    push_neg at hn
    obtain ⟨x, hx⟩ := hn
    have hub : x - 1 ∈ upperBounds {y : K | ∃ q : ℚ, y = (q : K) ∧ y ≤ x} := by
      rintro y ⟨q, rfl, _⟩
      have := hx (q + 1)
      push_cast at this
      linarith
    have := (h x).2 hub
    linarith
