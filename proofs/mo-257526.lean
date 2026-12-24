import OMAStatements.S_mo_257526
/-- First part: `w*z = 1` by commutativity; second: chart conditions plus `p i = q (-1-i)` force all coefficients to vanish. -/
theorem OMA.solution : type_of% @OMA.S_mo_257526.main := by
  intro K _
  refine ⟨?_, ?_⟩
  · intro z w h v
    have : w * z = 1 := by grind
    rw [this]
  · intro S p q hs ⟨s, i, hi⟩
    obtain ⟨hp, hq, hpq⟩ := hs s
    have hp0 : ∀ i, p s i = 0 := by
      intro i
      by_cases h : i < 0
      · exact hp i h
      · rw [hpq i]; exact hq _ (by omega)
    have hq0 : ∀ i, q s i = 0 := by
      intro i
      by_cases h : i < 0
      · exact hq i h
      · have := hpq (-1 - i)
        rw [show (-1 - (-1 - i) : Int) = i by omega] at this
        rw [← this]; exact hp _ (by omega)
    rcases hi with hi | hi
    · exact hi (hp0 i)
    · exact hi (hq0 i)
