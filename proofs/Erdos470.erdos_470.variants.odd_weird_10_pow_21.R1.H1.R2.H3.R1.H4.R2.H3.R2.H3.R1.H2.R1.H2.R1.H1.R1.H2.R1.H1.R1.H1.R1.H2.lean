import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Credit: @zy32tang
/- After 3, 5 and 13 the first free prime is 17, 19, or at least 21.
   In either small case move its whole prime power to the prescribed prefix.
   The concatenated list, hence its order and product, stays the same. -/

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h xs ys data
  obtain ⟨hx, hy, hn⟩ := data
  obtain ⟨h17, h21, _, _, _, _, h19⟩ := h
  cases ys with
  | nil => simp at hn
  | cons z zs =>
    obtain ⟨hle, hgt, hp, ho, he, ht⟩ := hy
    by_cases large : 21 ≤ z.1
    · exact h21 xs (z :: zs) ⟨hx, ⟨large, hgt, hp, ho, he, ht⟩, hn⟩
    have cases' : ∀ p : Fin 21, 15 ≤ p.val → p.val.Prime → p.val = 17 ∨ p.val = 19 := by
      decide
    have len : zs.length = 5 := Nat.succ.inj hn
    rcases cases' ⟨z.1, Nat.lt_of_not_ge large⟩ hle hp with hz | hz
    · have htail := ht
      change z.1 = 17 at hz
      rw [hz] at htail
      have pre := h17 (xs ++ [z]) zs
        ⟨List.rel_append hx (.cons ⟨hp, hz.symm, he, by simp⟩ .nil), htail, len⟩
      rw [List.append_assoc, List.singleton_append] at pre
      exact pre
    · have htail := ht
      change z.1 = 19 at hz
      rw [hz] at htail
      have pre := h19 (xs ++ [z]) zs
        ⟨List.rel_append hx (.cons ⟨hp, hz.symm, he, by simp⟩ .nil), htail, len⟩
      rw [List.append_assoc, List.singleton_append] at pre
      exact pre
