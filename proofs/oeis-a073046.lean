import OMAStatements.S_oeis_a073046

open OMA.S_oeis_a073046

-- Shortening of the original proof by @sobrien032.
theorem OMA.solution : type_of% @OMA.S_oeis_a073046.main := by
  intro goldbach n hn
  obtain ⟨p, q, hp, hq, hsum⟩ := goldbach (2 * n) (by omega) ⟨n, by omega⟩
  -- The product of this pair witnesses nonemptiness, so the infimum is attained.
  exact ⟨_, isLeast_csInf (s := candidateProducts n) ⟨p * q, p, q, hp, hq, hsum.symm, rfl⟩⟩
