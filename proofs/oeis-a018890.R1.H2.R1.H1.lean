import OMAReductions.R_oeis_a018890_R1_H2_R1

-- Step oeis-a018890.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a018890.R1.H2.R1
-- Credit: @meishijin10086
-- H1 := ∀ n : ℕ, 20000 < n → n ≤ 20150 →     ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n

theorem OMA.solution : OMA.R_oeis_a018890_R1_H2_R1.H1 :=
  OMA.R_oeis_a018890_R1_H2_R1.H1_holds
