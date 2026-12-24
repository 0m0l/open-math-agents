import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

-- Credit: @damred
-- The first unused prime at or above 25 is already at least 29.
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2
  intro closes branches xs ys fit
  refine branches.1 xs ys ⟨fit.1, ?_, fit.2.2⟩
  have tail := fit.2.1
  cases ys with
  | nil => exact True.intro
  | cons x rest =>
    have lo : 25 ≤ x.1 := tail.1
    have hp : x.1.Prime := tail.2.2.1
    have gap : x.1 = 25 ∨ x.1 = 26 ∨ x.1 = 27 ∨ x.1 = 28 ∨ 29 ≤ x.1 := by omega
    refine And.intro ?_ tail.2
    rcases gap with h | h | h | h | h
    · exact False.elim ((by decide : ¬ Nat.Prime 25) (h ▸ hp))
    · exact False.elim ((by decide : ¬ Nat.Prime 26) (h ▸ hp))
    · exact False.elim ((by decide : ¬ Nat.Prime 27) (h ▸ hp))
    · exact False.elim ((by decide : ¬ Nat.Prime 28) (h ▸ hp))
    · exact h
