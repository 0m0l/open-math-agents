import OMAStatements.S_mo_42771
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_42771.main := by
  intro V G I target htarget p hpath hdisj S hS
  have hex : ∀ v : S, ∃ d : G.Dart, d ∈ (p ⟨v.1, hS v.2⟩).darts ∧ d.fst ∈ S ∧ d.snd ∉ S :=
    fun v => (p ⟨v.1, hS v.2⟩).exists_boundary_dart S v.2 (fun h => htarget _ (hS h))
  choose d hd hdS using hex
  have hmem : ∀ v : S, (d v).edge ∈ (p ⟨v.1, hS v.2⟩).edgeSet := fun v =>
    SimpleGraph.Walk.mem_edgeSet.mpr (List.mem_map_of_mem (hd v))
  refine ⟨⟨fun v => ⟨(d v).edge, (d v).fst, (hdS v).1, (d v).snd, (hdS v).2, (d v).adj, rfl⟩, ?_⟩⟩
  intro v w hvw
  have hvw' : (d v).edge = (d w).edge := congrArg Subtype.val hvw
  by_contra hne
  have hne' : (⟨v.1, hS v.2⟩ : I) ≠ ⟨w.1, hS w.2⟩ :=
    fun h => hne (Subtype.ext (congrArg (fun z : I => (z : V)) h))
  have h2 := hmem w
  rw [← hvw'] at h2
  exact Set.disjoint_left.mp (hdisj hne') (hmem v) h2
