import OMAReductions.R_Erdos382_erdos_382_parts_ii_R3

/-!
Proof of `Erdos382.erdos_382.parts.ii.R3.H1`:
the pair `(48, 50)` witnesses `LargestPrimeRepeated 48 50` with `0 ≤ 50 - 48`.
-/

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R3.H1 :=
  ⟨48, 50, Erdos382.largestPrimeRepeated_48_50, Nat.zero_le _⟩
