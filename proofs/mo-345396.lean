import OMAStatements.S_mo_345396

open OMA.S_mo_345396

open Set

private theorem separate {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [TotallyDisconnectedSpace Y] (s t : Set Y)
    (hs : IsClosed s) (ht : IsClosed t) (h : Disjoint s t) :
    ∃ u : Set Y, IsClopen u ∧ s ⊆ u ∧ u ⊆ tᶜ := by
  exact exists_clopen_of_closed_subset_open hs ht.isOpen_compl
    (fun _ hx hy => Set.disjoint_left.mp h hx hy)

theorem OMA.solution : type_of% @OMA.S_mo_345396.main := by
  intro X Y _ _ _ _ _ _ _ _ f hf
  have a : Function.Injective (HZero f hf) ↔ Function.Surjective f := by
    constructor
    · intro inj y
      by_contra miss
      obtain ⟨u, hu, sub, out⟩ := separate {y} (range f) isClosed_singleton
        (isCompact_range hf).isClosed (Set.disjoint_singleton_left.mpr miss)
      have eq : HZero f hf ⟨u, hu⟩ = HZero f hf ⟨∅, isClopen_empty⟩ := by
        apply Subtype.ext
        exact Set.eq_empty_of_forall_notMem (fun x hx => out hx ⟨x, rfl⟩)
      have e : u = ∅ := congrArg Subtype.val (inj eq)
      exact (show y ∉ u by simp [e]) (sub rfl)
    · intro surj s t e
      apply Subtype.ext
      ext y
      obtain ⟨x, rfl⟩ := surj y
      exact Set.ext_iff.mp (congrArg Subtype.val e) x
  have b : Function.Surjective (HZero f hf) ↔ Function.Injective f := by
    constructor
    · intro surj x y eq
      by_contra ne
      obtain ⟨u, hu, sub, out⟩ := separate {x} {y} isClosed_singleton
        isClosed_singleton (Set.disjoint_singleton.mpr ne)
      obtain ⟨v, hv⟩ := surj ⟨u, hu⟩
      have e : f ⁻¹' v.val = u := congrArg Subtype.val hv
      have m : f x ∈ v.val := (show x ∈ f ⁻¹' v.val by rw [e]; exact sub rfl)
      rw [eq] at m
      exact out (show y ∈ u by rw [← e]; exact m) rfl
    · intro inj s
      obtain ⟨u, hu, sub, out⟩ := separate (f '' s.val) (f '' s.valᶜ)
        (s.property.isClosed.isCompact.image hf).isClosed
        (s.property.isOpen.isClosed_compl.isCompact.image hf).isClosed (by
          apply Set.disjoint_left.mpr
          rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
          exact hy ((inj e).symm ▸ hx))
      refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
      change f ⁻¹' u = s.val
      ext x
      exact ⟨fun hx => Classical.byContradiction fun h => out hx ⟨x, h, rfl⟩,
        fun hx => sub ⟨x, hx, rfl⟩⟩
  refine ⟨a, b, ?_, ?_⟩
  · intro h
    exact ⟨Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective f ⟨b.mp h.2, a.mp h.1⟩) hf, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨a.mpr e.surjective, b.mpr e.injective⟩
