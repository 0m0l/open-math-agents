import OMAStatements.S_mo_103137

open OMA.S_mo_103137

theorem OMA.solution : type_of% @OMA.S_mo_103137.main := by
  intro n _ a b _ _
  refine ⟨fun i => if i % 2 = 0 then a else b, fun i => by simp [Int.add_emod],
    fun i => by simp [Int.add_emod], fun t i => ?_⟩
  have e (k : ℤ) : (i - k) % 2 = (i + k) % 2 := by omega
  simp [rhs, d1, d3, e]
