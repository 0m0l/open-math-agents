import OMAReductions.R_Erdos677_erdos_677_R3_H2_R1

open Finset in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R3_H2_R1.H1 := by
  intro d r _
  dsimp only
  intro hr hab hdiv
  have ht : lcmInterval 0 2 = 2 := by decide
  simp only [ht] at hr hab hdiv
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · rcases Nat.mod_two_eq_zero_or_one (0 + d) with hdd | hdd <;> simp only [hdd] at hab hdiv
    · exact absurd hab (by decide)
    · exact absurd (by decide) hdiv
  · rcases Nat.mod_two_eq_zero_or_one (1 + d) with hdd | hdd <;> simp only [hdd] at hab
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
