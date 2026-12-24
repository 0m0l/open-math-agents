import OMAStatements.S_mo_257526

theorem OMA.solution : type_of% @OMA.S_mo_257526.main := by
  intro K inst
  constructor
  · intro z w h v
    rw [Lean.Grind.CommSemiring.mul_comm w z, h]
  · intro S p q hs
    rintro ⟨s, i, hi⟩
    obtain ⟨hp, hq, he⟩ := hs s
    have hz (j : Int) : p s j = 0 := by
      by_cases hj : j < 0
      · exact hp j hj
      · exact (he j).trans (hq _ (by omega))
    rcases hi with h | h
    · exact h (hz i)
    · apply h
      have e := he (-1 - i)
      rw [show -1 - (-1 - i) = i by omega] at e
      exact e.symm.trans (hz _)
