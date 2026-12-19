import OMAStatements.S_mo_133561
import Mathlib

open OMA.S_mo_133561 in
theorem OMA.solution : type_of% @OMA.S_mo_133561.main := by
  intro ε hε h
  obtain ⟨recover, hr⟩ := h (Fin 0) 0 0
  have hgood : pairwiseGood ε (fun _ _ : Fin 0 => (0 : ℝ))
      (Equiv.equivOfIsEmpty (Fin 0 × Fin 0) (Fin 0)) := by
    unfold pairwiseGood
    intro i
    exact i.elim0
  have h1 := hr (fun _ _ => 0) (Equiv.equivOfIsEmpty (Fin 0 × Fin 0) (Fin 0))
    (fun u v => ⟨le_rfl, rfl⟩) hgood
  simp at h1
