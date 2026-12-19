import OMAStatements.S_mo_349202
import Mathlib
open CategoryTheory CategoryTheory.Limits
theorem OMA.solution : type_of% @OMA.S_mo_349202.main := fun C _ =>
  ⟨fun J => ⟨fun h => by
    obtain ⟨hΩ⟩ := h ⟨(Functor.closedSieves J).toFunctor, (isSheaf_iff_isSheaf_of_type J _).2 (classifier_isSheaf J)⟩
    have hU : IsTerminal (PUnit : Type _) := Types.isTerminalPUnit
    exact top_unique (le_topology_of_closedSieves_isSheaf ((isSheaf_iff_isSheaf_of_type ⊤ _).1 ((Presheaf.isSheaf_of_iso_iff (J := ⊤) ((sheafToPresheaf J _).mapIso (hΩ.uniqueUpToIso (Sheaf.isTerminalTerminal J hU)))).2 (Presheaf.isSheaf_of_isTerminal ⊤ hU)))),
    fun h F => ⟨F.isTerminalOfEqTop h⟩⟩,
   fun J K h => ⟨fun _ hP => hP.of_le h.le, _, (isSheaf_iff_isSheaf_of_type J _).2 (classifier_isSheaf J), fun hP => h.not_ge (le_topology_of_closedSieves_isSheaf ((isSheaf_iff_isSheaf_of_type K _).1 hP))⟩,
   fun J => ⟨fun h => topology_eq_iff_same_sheaves.2 fun P => ⟨fun _ => (isSheaf_iff_isSheaf_of_type ⊥ P).1 (Presheaf.isSheaf_bot P), fun _ => (isSheaf_iff_isSheaf_of_type J P).1 (h P)⟩, by rintro rfl P; exact Presheaf.isSheaf_bot P⟩⟩
