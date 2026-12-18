import OMAReductions.R_oeis_a055940_R1

-- Credit: @muhuuh (as in the upstream proof).
-- The product of the two linear factors is strictly increasing.
theorem OMA.solution : OMA.R_oeis_a055940_R1.H3 := by
  intro isTerm infinite
  have increasing : StrictMono (fun m : ℕ => (5 * m + 1) * (20 * m + 13)) := by
    intro a b h
    dsimp
    nlinarith
  refine (Set.Infinite.image increasing.injective.injOn infinite).mono ?_
  rintro _ ⟨m, ⟨hp, hq⟩, rfl⟩
  have hm : m ≠ 0 := by
    rintro rfl
    norm_num at hp
  exact isTerm m (Nat.pos_of_ne_zero hm) hp hq
