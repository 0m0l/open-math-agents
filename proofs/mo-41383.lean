import OMAStatements.S_mo_41383
import Mathlib

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41383.main) := by
  intro h
  obtain ⟨e⟩ := h (Fin 2) (Fin 2) (fun _ => 0) id (fun a => homOfLE (Fin.zero_le a))
  let m : (e.inverse.obj (1 : Fin 2) ⟶ e.inverse.obj (0 : Fin 2)) :=
    InducedCategory.homMk (homOfLE (le_refl (0 : Fin 2)))
  let k := e.inverse.preimage m
  exact absurd (leOfHom k.hom) (by decide)
