import OMAStatements.S_mo_408532
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408532.main) := by
  intro h
  obtain ⟨e, he, -⟩ := h PUnit (fun a => ⟨continuous_const, continuous_const⟩)
    (fun I _ _ => (Set.encard_le_one_iff_subsingleton.2 Set.subsingleton_of_subsingleton).trans (by norm_num))
  exact he (Subsingleton.elim _ _)

