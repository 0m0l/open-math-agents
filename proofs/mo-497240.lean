import OMAStatements.S_mo_497240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_497240.main := by
  intro P hZ hsum hq B _
  refine hq (B →₀ ℤ) B (Finsupp.linearCombination ℤ (id : B → B)).toAddMonoidHom ?_ (hsum B hZ)
  intro b
  exact ⟨Finsupp.single b 1, by simp⟩
