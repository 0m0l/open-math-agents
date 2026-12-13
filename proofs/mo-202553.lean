import OMAStatements.S_mo_202553
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202553.main) := by
  intro h
  have h1 := h ℚ ℚ Empty ⊥ (fun i => i.elim) (fun i => i.elim)
  have h2 : (1 : ℚ) ∈ OMA.S_mo_202553.closureIdeal (⊥ : Ideal ℚ) (⨆ j : Empty, (fun i => i.elim) j) := by
    intro s hs
    rw [Ideal.mem_bot] at hs
    exact ⟨1, by rw [hs]; simp⟩
  rw [h1, iSup_of_empty, Ideal.mem_bot] at h2
  exact one_ne_zero h2
