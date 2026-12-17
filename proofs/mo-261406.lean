import OMAStatements.S_mo_261406
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_261406.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k k' h
    have h2 := congrFun h 2
    simpa [OMA.S_mo_261406.root] using h2
  · intro k
    simp [OMA.S_mo_261406.pair, OMA.S_mo_261406.root]
  · intro k x y
    simp [OMA.S_mo_261406.reflect, OMA.S_mo_261406.pair, OMA.S_mo_261406.root]
    ring
  · intro k x
    ext i
    fin_cases i <;> simp [OMA.S_mo_261406.reflect, OMA.S_mo_261406.pair, OMA.S_mo_261406.root]
      <;> ring
