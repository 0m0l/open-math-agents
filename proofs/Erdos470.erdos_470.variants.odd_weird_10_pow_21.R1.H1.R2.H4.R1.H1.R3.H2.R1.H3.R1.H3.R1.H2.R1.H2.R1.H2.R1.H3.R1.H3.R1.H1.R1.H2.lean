import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

-- Credit: @damred
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2
  intro closes branches xs ys fit
  obtain ⟨hslots, tail, len⟩ := fit
  cases ys with
  | nil => cases len
  | cons x rest =>
    have lo : 31 ≤ x.1 := tail.1
    have hp : x.1.Prime := tail.2.2.1
    by_cases large : 33 ≤ x.1
    · exact branches.1 xs (x :: rest) ⟨hslots, ⟨large, tail.2⟩, len⟩
    have eq : x.1 = 31 := by
      have ne : x.1 ≠ 32 := fun h => (by decide : ¬ Nat.Prime 32) (h ▸ hp)
      omega
    have pos : 1 ≤ x.2 := tail.2.2.2.2.1
    have nextBound := tail.2.2.2.2.2
    rw [eq] at nextBound
    have size : rest.length = 7 := Nat.succ.inj len
    -- Moving the first free factor into the prefix leaves the full list unchanged.
    have ext := branches.2.2.2 (xs ++ [x]) rest
    rw [List.append_assoc] at ext
    refine ext ⟨?_, nextBound, size⟩
    cases hslots with
    | cons h3 more =>
      cases more with
      | cons h7 last =>
        cases last
        exact .cons h3 (.cons h7 (.cons ⟨hp, eq.symm, pos, by intro h; cases h⟩ .nil))
