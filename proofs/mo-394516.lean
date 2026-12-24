import OMAStatements.S_mo_394516
import Mathlib

-- Problem: mo-394516
-- Upstream: https://mathoverflow.net/questions/394516
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_394516

theorem OMA.solution : type_of% @OMA.S_mo_394516.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ A U h i j
    simp only [flagMinor2, minor2, matMul, h.1, h.2 1 0 (by decide),
      h.2 2 0 (by decide), h.2 3 0 (by decide), h.2 2 1 (by decide),
      h.2 3 1 (by decide)]
    ring
  · intro R _ A t i j
    simp [flagMinor2, minor2, matMul, diagMat]
    ring
  · intro R _ A B i j
    unfold flagMinor2 minor2 matMul
    ring
  · intro R _ A
    unfold flagMinor2 minor2
    ring
  · intro R _ a b c d e f h
    let test (p q : Fin 4) : Mat4 R := fun i j =>
      if j = 0 then (if i = p then 1 else 0) else (if i = q then 1 else 0)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [flagMinor2, minor2, test] using h (test 0 1)
    · simpa [flagMinor2, minor2, test] using h (test 0 2)
    · simpa [flagMinor2, minor2, test] using h (test 0 3)
    · simpa [flagMinor2, minor2, test] using h (test 1 2)
    · simpa [flagMinor2, minor2, test] using h (test 1 3)
    · simpa [flagMinor2, minor2, test] using h (test 2 3)
