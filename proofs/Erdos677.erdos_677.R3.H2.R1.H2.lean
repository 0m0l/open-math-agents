import OMAReductions.R_Erdos677_erdos_677_R3_H2_R1

open Finset in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R3_H2_R1.H2 := by
  intro d r _
  dsimp only
  intro hr hab hdiv
  have ht : lcmInterval 0 3 = 6 := by decide
  simp only [ht] at hr hab hdiv
  generalize hs : (r + d) % 6 = s at hab hdiv
  have hs6 : s < 6 := hs ▸ Nat.mod_lt _ (by norm_num)
  exfalso
  interval_cases r <;> interval_cases s <;> revert hab hdiv <;> decide
