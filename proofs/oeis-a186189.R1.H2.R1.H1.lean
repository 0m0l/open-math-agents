import OMAReductions.R_oeis_a186189_R1_H2_R1

-- Credit: @manolosake

open OMA.S_oeis_a186189

theorem OMA.solution : OMA.R_oeis_a186189_R1_H2_R1.H1 := by
  apply monotone_nat_of_le_succ
  intro n
  have hword : kolakoskiPrefix n <+: kolakoskiPrefix (n + 1) := by
    rw [kolakoskiPrefix]
    exact List.prefix_append _ _
  have hread := (hword.take n).trans
    (List.take_prefix_take_left (l := kolakoskiPrefix (n + 1)) (Nat.le_succ n))
  exact hread.sublist.count_le 2
