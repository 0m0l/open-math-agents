import OMAStatements.S_mo_409117
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_409117.main := by
  intro V E _ _ _ _ N edges hedges optimize hopt
  intro f
  -- value of optimize s is at most value of optimize univ
  have hfeas_univ : ∀ (s : Finset E) (g : E → ℝ), N.Feasible s g → N.Feasible univ g :=
    fun s g h => ⟨h.1, h.2.1, subset_univ _⟩
  have hle : ∀ s : Finset E, N.balance (optimize s) N.source ≤ N.balance (optimize univ) N.source :=
    fun s => (hopt univ).2 _ (hfeas_univ s _ (hopt s).1)
  have hmem : ∀ s ∈ N.preservingSublists edges optimize,
      N.balance (optimize s.toFinset) N.source = N.balance (optimize univ) N.source := by
    intro s hs
    unfold OMA.S_mo_409117.Network.preservingSublists at hs
    simpa using (List.mem_filter.1 hs).2
  have hf : f = N.minSupportMaxFlow edges optimize := rfl
  have key1 : N.Optimal univ f := by
    rw [hf]
    unfold OMA.S_mo_409117.Network.minSupportMaxFlow
    split
    · rename_i s hs
      have hsP := List.argmin_mem hs
      refine ⟨hfeas_univ _ _ (hopt _).1, fun g hg => ?_⟩
      rw [hmem s hsP]
      exact (hopt univ).2 g hg
    · exact hopt univ
  refine ⟨key1, fun g hg => ?_⟩
  set S := OMA.S_mo_409117.positiveEdges g with hS
  set l := edges.filter (fun e => decide (e ∈ S)) with hl
  have hlt : l.toFinset = S := by
    ext e
    simp [hl, hedges e]
  have hlP : l ∈ N.preservingSublists edges optimize := by
    unfold OMA.S_mo_409117.Network.preservingSublists
    rw [List.mem_filter]
    refine ⟨List.mem_sublists.2 List.filter_sublist, ?_⟩
    rw [decide_eq_true_iff, hlt]
    refine le_antisymm (hle S) ?_
    have hgS : N.Feasible S g := ⟨hg.1.1, hg.1.2.1, subset_refl _⟩
    calc N.balance (optimize univ) N.source ≤ N.balance g N.source := hg.2 _ (hopt univ).1
      _ ≤ _ := (hopt S).2 g hgS
  have hne : (N.preservingSublists edges optimize).argmin (fun s => s.toFinset.card) ≠ none := by
    rw [Ne, List.argmin_eq_none]
    intro h; rw [h] at hlP; simp at hlP
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hne
  have hfs : f = optimize s.toFinset := by
    rw [hf]; unfold OMA.S_mo_409117.Network.minSupportMaxFlow; rw [hs]
  have hcard : s.toFinset.card ≤ l.toFinset.card :=
    not_lt.1 (List.not_lt_of_mem_argmin (f := fun s : List E => s.toFinset.card) hlP hs)
  rw [hlt] at hcard
  calc (OMA.S_mo_409117.positiveEdges f).card ≤ s.toFinset.card := by
        rw [hfs]; exact card_le_card (hopt _).1.2.2
    _ ≤ S.card := hcard
