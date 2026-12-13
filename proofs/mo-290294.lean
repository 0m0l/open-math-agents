import OMAStatements.S_mo_290294
import Mathlib

open CategoryTheory

theorem OMA.setLemma {α β : Type _} (g : α → β) (A B : Set α) (hAB : A ≠ B)
    (h : g '' A = g '' B) : ∃ C : Set α, C ≠ A ∧ C ≠ B ∧ g '' C = g '' A := by
  by_cases hBA : B ⊆ A
  · have hne : ¬ A ⊆ B := fun h' => hAB (Set.Subset.antisymm h' hBA)
    obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp hne
    have : g x ∈ g '' B := h ▸ Set.mem_image_of_mem g hxA
    obtain ⟨y, hyB, hgy⟩ := this
    have hxy : x ≠ y := fun e => hxB (e ▸ hyB)
    refine ⟨A \ {y}, ?_, ?_, ?_⟩
    · intro e
      have : y ∈ A \ {y} := by rw [e]; exact hBA hyB
      exact this.2 rfl
    · intro e
      have : y ∈ A \ {y} := by rw [e]; exact hyB
      exact this.2 rfl
    · apply Set.Subset.antisymm (Set.image_mono Set.sdiff_subset)
      rintro _ ⟨w, hwA, rfl⟩
      by_cases hw : w = y
      · subst hw
        exact ⟨x, ⟨hxA, hxy⟩, hgy.symm⟩
      · exact ⟨w, ⟨hwA, hw⟩, rfl⟩
  · by_cases hAB' : A ⊆ B
    · obtain ⟨x, hxB, hxA⟩ := Set.not_subset.mp hBA
      have : g x ∈ g '' A := h.symm ▸ Set.mem_image_of_mem g hxB
      obtain ⟨y, hyA, hgy⟩ := this
      have hxy : x ≠ y := fun e => hxA (e ▸ hyA)
      refine ⟨B \ {y}, ?_, ?_, ?_⟩
      · intro e
        have : y ∈ B \ {y} := by rw [e]; exact hyA
        exact this.2 rfl
      · intro e
        have : y ∈ B \ {y} := by rw [e]; exact hAB' hyA
        exact this.2 rfl
      · rw [h]
        apply Set.Subset.antisymm (Set.image_mono Set.sdiff_subset)
        rintro _ ⟨w, hwB, rfl⟩
        by_cases hw : w = y
        · subst hw
          exact ⟨x, ⟨hxB, hxy⟩, hgy.symm⟩
        · exact ⟨w, ⟨hwB, hw⟩, rfl⟩
    · refine ⟨A ∪ B, ?_, ?_, ?_⟩
      · intro e; exact hBA (e ▸ Set.subset_union_right)
      · intro e; exact hAB' (e ▸ Set.subset_union_left)
      · rw [Set.image_union, h, Set.union_self]

theorem OMA.solution : type_of% @OMA.S_mo_290294.main := by
  intro T G e X Y f a b hab hfab
  have key : ∀ t, e.hom.app Y (T.map f t) = (fun x => G.map f x) '' (e.hom.app X t) :=
    fun t => by rw [NatTrans.naturality_apply]; rfl
  have hA : e.hom.app X a ≠ e.hom.app X b := by
    intro h
    apply hab
    have := congrArg (e.inv.app X) h
    simpa using this
  have himg : (fun x => G.map f x) '' (e.hom.app X a) = (fun x => G.map f x) '' (e.hom.app X b) := by
    rw [← key, ← key, hfab]
  have rt : ∀ (s : Set (G.obj X)), e.hom.app X (e.inv.app X s) = s :=
    fun s => Iso.inv_hom_id_app_apply e X s
  have rtY : ∀ t, e.inv.app Y (e.hom.app Y t) = t :=
    fun t => Iso.hom_inv_id_app_apply e Y t
  obtain ⟨C, h1, h2, h3⟩ := OMA.setLemma _ _ _ hA himg
  refine ⟨e.inv.app X C, ?_, ?_, ?_⟩
  · intro h; apply h1; rw [← h, rt]
  · intro h; apply h2; rw [← h, rt]
  · have hh : e.hom.app Y (T.map f (e.inv.app X C)) = e.hom.app Y (T.map f a) := by
      rw [key, key, rt]; exact h3
    rw [← rtY (T.map f (e.inv.app X C)), hh, rtY]
