import OMAStatements.S_mo_245392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245392.main := by
  rintro ⟨G, h⟩
  obtain ⟨e⟩ := h Unit Unit
  have h1 := e.symm.injective (Subsingleton.elim (e.symm fun _ => (true, ())) (e.symm fun _ => (false, ())))
  have h2 := congrFun h1 ()
  simp at h2
