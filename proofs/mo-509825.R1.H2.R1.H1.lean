import OMAReductions.R_mo_509825_R1_H2_R1

-- Step mo-509825.R1.H2.R1.H1: hypothesis H1 of reduction mo-509825.R1.H2.R1
-- Credit: @<handle>
-- H1 := ∀ n : ℕ, 1000 < n → n ≤ 1150 → ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime
-- The reduction file already proves this finite range (explicit witnesses checked by norm_num).

theorem OMA.solution : OMA.R_mo_509825_R1_H2_R1.H1 :=
  OMA.R_mo_509825_R1_H2_R1.H1_holds
