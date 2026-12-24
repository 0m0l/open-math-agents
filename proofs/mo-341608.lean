import OMAStatements.S_mo_341608
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_341608.main := by
  intro V edge A B hAB sink choices hch hall
  letI : DecidableEq (V ⊕ A) := Classical.decEq _
  obtain ⟨f, hfi, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).1 hall
  let mid : A → Option V := fun a => match f a with
    | .inl m => some m
    | .inr _ => none
  have hvalid : ∀ a : A, OMA.S_mo_341608.validRoute edge A B a (sink a) (mid a) := by
    intro a
    have h := hch a (f a) (hfm a)
    rcases hfa : f a with m | a'
    · rw [hfa] at h
      simpa [mid, hfa] using h
    · rw [hfa] at h
      simpa [mid, hfa] using h.2
  have hmid : ∀ (a : A) (m : V), mid a = some m → m ∉ A ∧ m ∉ B ∧ f a = Sum.inl m := by
    intro a m hm
    have hv := hvalid a
    rcases hfa : f a with m' | a'
    · have hm' : m' = m := by simpa [mid, hfa] using hm
      subst hm'
      rw [hm] at hv
      exact ⟨hv.1, hv.2.1, rfl⟩
    · simp [mid, hfa] at hm
  refine ⟨mid, hvalid, fun a b hab => ?_⟩
  have hneq : (a : V) ≠ (b : V) := fun h => hab (Subtype.ext h)
  have hsink : (sink a : V) ≠ (sink b : V) := fun h => hab (sink.injective (Subtype.ext h))
  show Disjoint _ _
  rw [Set.disjoint_left]
  intro v hva hvb
  simp only [OMA.S_mo_341608.routeVertices, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_setOf_eq] at hva hvb
  rcases hva with (h1 | h1) | h1 <;> rcases hvb with (h2 | h2) | h2
  · exact hneq (h1.symm.trans h2)
  · exact Set.disjoint_left.1 hAB (h1 ▸ a.2) (h2 ▸ (sink b).2)
  · exact (hmid b v h2).1 (h1 ▸ a.2)
  · exact Set.disjoint_left.1 hAB (h2 ▸ b.2) (h1 ▸ (sink a).2)
  · exact hsink (h1.symm.trans h2)
  · exact (hmid b v h2).2.1 (h1 ▸ (sink a).2)
  · exact (hmid a v h1).1 (h2 ▸ b.2)
  · exact (hmid a v h1).2.1 (h2 ▸ (sink b).2)
  · exact hab (hfi ((hmid a v h1).2.2.trans (hmid b v h2).2.2.symm))
