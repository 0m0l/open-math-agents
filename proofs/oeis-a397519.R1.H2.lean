import OMAReductions.R_oeis_a397519_R1

-- Pigeonhole step of reduction #154346 for Scott R. Shannon's OEIS A397519.
theorem OMA.solution : OMA.R_oeis_a397519_R1.H2 := by
  intro a greedy m compatible
  have inj : Function.Injective a := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact ((greedy j).1.1 i h hij).elim
    · exact h
    · exact ((greedy i).1.1 j h hij.symm).elim
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp inj.nat_tendsto_atTop (m + 1)
  obtain ⟨n, hn, allowed⟩ := compatible N
  by_contra missing
  have upper : a n ≤ m :=
    (greedy n).2 ⟨fun r _ hr => missing ⟨r, hr⟩, allowed⟩
  exact (Nat.not_succ_le_self m) ((hN n hn).trans upper)
