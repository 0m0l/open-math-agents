import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1

-- Credit: @damred
private theorem extendSlots {α β : Type} {r : α → β → Prop}
    {as' : List α} {bs : List β} {a : α} {b : β}
    (h : List.Forall₂ r as' bs) (hab : r a b) :
    List.Forall₂ r (as' ++ [a]) (bs ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h _ ih => exact .cons h ih

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2
  intro closes branches xs ys fit
  obtain ⟨slots, tail, len⟩ := fit
  cases ys with
  | nil => cases len
  | cons x rest =>
    have low : 15 ≤ x.1 := tail.1
    have hp : x.1.Prime := tail.2.2.1
    by_cases high : 19 ≤ x.1
    · exact branches.1 xs (x :: rest) ⟨slots, ⟨high, tail.2⟩, len⟩
    -- The only prime in [15, 19) is 17.
    have eq : x.1 = 17 := by
      have h15 : x.1 ≠ 15 := fun h => (by decide : ¬ Nat.Prime 15) (h ▸ hp)
      have h16 : x.1 ≠ 16 := fun h => (by decide : ¬ Nat.Prime 16) (h ▸ hp)
      have h18 : x.1 ≠ 18 := fun h => (by decide : ¬ Nat.Prime 18) (h ▸ hp)
      omega
    -- Preserve both the product and its ordering by moving x across the list boundary.
    have pos : 1 ≤ x.2 := tail.2.2.2.2.1
    have bound := tail.2.2.2.2.2
    rw [eq] at bound
    have size : rest.length = 4 := Nat.succ.inj len
    have step := branches.2.2.2.2.2 (xs ++ [x]) rest
    rw [List.append_assoc] at step
    refine step ⟨?_, bound, size⟩
    exact extendSlots slots (a := (17, 1, false)) (b := x)
      ⟨hp, eq.symm, pos, by intro h; cases h⟩
