import OMAStatements.S_mo_492844
import Mathlib

-- Problem: mo-492844
-- Upstream: https://mathoverflow.net/questions/492844
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_492844.main := by
  constructor
  · intro M r hw he f hf x
    induction x using hw.induction with
    | h x ih =>
      apply he
      intro z
      constructor
      · intro hz
        obtain ⟨y, rfl⟩ := f.surjective z
        have hy := (hf y x).mp hz
        rw [ih y hy]
        exact hy
      · intro hz
        have h := (hf z x).mpr hz
        rwa [ih z hz] at h
  · refine ⟨Bool, Eq, ?_, ?_, Equiv.swap false true, ?_, false, ?_⟩
    · intro x y h
      exact (h x).mp rfl
    · intro hw
      exact hw.irrefl.irrefl false rfl
    · intro x y
      exact (Equiv.swap false true).injective.eq_iff
    · simp
