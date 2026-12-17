import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Credit: @damred
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3
  intro closes branches xs ys fit
  obtain ⟨hslots, tail, len⟩ := fit
  cases ys with
  | nil => cases len
  | cons x rest =>
    have lo : 29 ≤ x.1 := tail.1
    have hp : x.1.Prime := tail.2.2.1
    by_cases large : 33 ≤ x.1
    · exact branches.1 xs (x :: rest) ⟨hslots, ⟨large, tail.2⟩, len⟩
    have small : x.1 = 29 ∨ x.1 = 31 := by
      have h30 : x.1 ≠ 30 := fun h => (by decide : ¬ Nat.Prime 30) (h ▸ hp)
      have h32 : x.1 ≠ 32 := fun h => (by decide : ¬ Nat.Prime 32) (h ▸ hp)
      omega
    -- Either small prime becomes the fourth fixed factor, with its original exponent.
    have pos : 1 ≤ x.2 := tail.2.2.2.2.1
    have nextBound := tail.2.2.2.2.2
    have size : rest.length = 6 := Nat.succ.inj len
    have subcases := branches.2.2.2.2.2.2.2.2.2.2
    rcases small with eq | eq
    · have step := subcases.1 (xs ++ [x]) rest
      rw [List.append_assoc] at step
      rw [eq] at nextBound
      refine step ⟨?_, nextBound, size⟩
      cases hslots with
      | cons h3 more =>
        cases more with
        | cons h7 last =>
          cases last with
          | cons h23 doneSlots =>
            cases doneSlots
            exact .cons h3 (.cons h7 (.cons h23 (.cons ⟨hp, eq.symm, pos, by intro h; cases h⟩ .nil)))
    · have step := subcases.2 (xs ++ [x]) rest
      rw [List.append_assoc] at step
      rw [eq] at nextBound
      refine step ⟨?_, nextBound, size⟩
      cases hslots with
      | cons h3 more =>
        cases more with
        | cons h7 last =>
          cases last with
          | cons h23 doneSlots =>
            cases doneSlots
            exact .cons h3 (.cons h7 (.cons h23 (.cons ⟨hp, eq.symm, pos, by intro h; cases h⟩ .nil)))
