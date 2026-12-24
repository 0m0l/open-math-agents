import OMAStatements.S_mo_394853
import Mathlib

-- Problem: mo-394853
-- Upstream: https://mathoverflow.net/questions/394853
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_394853

theorem OMA.solution : type_of% @OMA.S_mo_394853.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p x
    unfold lorentz
    ring
  · intro p h
    funext i
    fin_cases i
    · simpa [lorentz] using h ![1, 0, 0, 0]
    · simpa [lorentz] using h ![0, 1, 0, 0]
    · simpa [lorentz] using h ![0, 0, 1, 0]
    · simpa [lorentz] using h ![0, 0, 0, 1]
  · refine ⟨![1, 0, 0, 0], ![0, 1, 0, 0], ?_⟩
    simp [lorentz]
  · intro m hm p
    change lorentz p p = m ^ 2 ∧ 0 < p 0 ↔ _
    unfold lorentz
    constructor
    · rintro ⟨he, hp⟩
      rw [show m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = p 0 ^ 2 by linarith,
        Real.sqrt_sq hp.le]
    · intro he
      have hs : 0 < m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by positivity
      constructor
      · rw [he, ← pow_two, Real.sq_sqrt hs.le]
        ring
      · rw [he]
        exact Real.sqrt_pos.2 hs
