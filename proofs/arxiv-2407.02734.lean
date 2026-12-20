import OMAStatements.S_arxiv_2407_02734
import Mathlib

-- Problem: arxiv-2407.02734
-- Upstream: https://arxiv.org/abs/2407.02734
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_arxiv_2407_02734

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_02734.main := by
  refine ⟨?_, ⟨?_, by decide⟩, ?_, ?_, ?_, by decide⟩
  · intro Q op inv h
    obtain ⟨_, left, right, dist⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      rintro ⟨a, b, c⟩
      simp only [sigma1, sigma2, sigma1Inv, sigma2Inv, virt1, virt2, left, right, ← dist]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      cases x <;> rfl
    · intro x y
      cases x <;> cases y <;> rfl
    · intro x y
      cases x <;> cases y <;> rfl
    · intro x y z
      cases x <;> cases y <;> cases z <;> rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      cases x <;> rfl
    · intro x y
      cases x <;> cases y <;> rfl
    · intro x y
      cases x <;> cases y <;> rfl
    · intro x y z
      cases x <;> cases y <;> cases z <;> rfl
  · rintro ⟨a, b, c⟩
    cases a <;> cases b <;> rfl
  · rintro ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> rfl
