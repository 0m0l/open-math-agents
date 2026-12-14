import OMAStatements.S_mo_303995
import Mathlib

theorem OMA.mo303995_lifts {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (A : Set X) (hA : IsClosed A) : OMA.S_mo_303995.Lifts A := by
  intro L hL
  have hcm : IsClosedMap (Subtype.val : A → X) := hA.isClosedMap_subtype_val
  obtain ⟨C, hC, hZC, hCU⟩ := exists_clopen_of_closed_subset_open (hcm _ hL.1)
    (hcm _ hL.compl.1).isOpen_compl (by
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      exact hb (by rwa [Subtype.ext hab]))
  refine ⟨C, hC, Set.ext fun a => ⟨fun h => ?_, fun h => hZC ⟨a, h, rfl⟩⟩⟩
  by_contra hn
  exact hCU h ⟨a, hn, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_303995.main := by
  intro X _ _ _ _ Y Z hY hZ
  exact ⟨OMA.mo303995_lifts _ (hY.inter hZ), OMA.mo303995_lifts _ (hY.union hZ)⟩
