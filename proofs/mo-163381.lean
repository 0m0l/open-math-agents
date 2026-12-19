import OMAStatements.S_mo_163381
import Mathlib

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_163381.main := by
  intro n
  dsimp only
  refine ⟨fun x t => ⟨hasDerivAt_id t, hasFDerivAt_const t x⟩, fun x => rfl,
    LipschitzWith.prod_snd, ?_, ?_⟩
  · rintro T - ⟨x, t⟩ ⟨-, ht0, htT⟩
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg ht0]
    exact htT
  · rw [not_bddAbove_iff]
    intro M
    refine ⟨max M 0 + 1, ⟨(0, max M 0 + 1), ⟨mem_univ _, ?_⟩, rfl⟩, ?_⟩
    · show (0 : ℝ) ≤ max M 0 + 1
      positivity
    · linarith [le_max_left M 0]
