import OMAReductions.R_OeisA2407_conjecture_R1

/-!
# Proof of OeisA2407.conjecture.R1.H1

The single cuban prime `1021417 = 584 ^ 3 - 583 ^ 3` satisfies `1000000 < 1021417 ≤ 120000600001`,
so it witnesses every `M ≤ 1000000`.
-/

theorem OMA.solution : OMA.R_OeisA2407_conjecture_R1.H1 := by
  intro M hM
  exact ⟨1021417, by omega, by omega, by norm_num, 583, by norm_num, by norm_num⟩
