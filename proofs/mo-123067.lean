import OMAStatements.S_mo_123067
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_123067.main := by
  intro X _ s
  let P : Set X → Prop := fun s =>
    (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ s = ⋃ i, u i) ∨
      (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ sᶜ = ⋃ i, u i)
  constructor
  · intro hs
    refine MeasurableSpace.generateFrom_induction _ (fun s _ => P s) ?_ ?_ ?_ ?_ s hs
    · intro t ht _
      exact Or.inl ⟨fun _ => t, fun _ => ht, (iUnion_const t).symm⟩
    · exact Or.inl ⟨fun _ => ∅, fun _ => Bornology.isBounded_empty, by simp⟩
    · intro t _ h
      rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, hc⟩
      · exact Or.inr ⟨u, hu, by simp⟩
      · exact Or.inl ⟨u, hu, hc⟩
    · intro f _ hf
      by_cases h2 : ∃ n, ∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ (f n)ᶜ = ⋃ i, u i
      · obtain ⟨n, u, hu, hn⟩ := h2
        refine Or.inr ⟨fun i => (⋃ j, f j)ᶜ ∩ u i, fun i => (hu i).subset inter_subset_right, ?_⟩
        rw [← inter_iUnion, ← hn]
        refine (inter_eq_left.mpr ?_).symm
        exact compl_subset_compl.mpr (subset_iUnion f n)
      · push Not at h2
        have h1 : ∀ n, ∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ f n = ⋃ i, u i := by
          intro n
          rcases hf n with h | ⟨u, hu, hc⟩
          · exact h
          · exact absurd hc (h2 n u hu)
        choose u hu hfu using h1
        refine Or.inl ⟨fun k => u (Nat.unpair k).1 (Nat.unpair k).2,
          fun k => hu _ _, ?_⟩
        ext x
        simp only [mem_iUnion, hfu]
        constructor
        · rintro ⟨n, i, hx⟩
          exact ⟨Nat.pair n i, by simpa [Nat.unpair_pair] using hx⟩
        · rintro ⟨k, hx⟩
          exact ⟨_, _, hx⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, hc⟩)
    · exact MeasurableSpace.GenerateMeasurable.iUnion _
        fun i => MeasurableSpace.GenerateMeasurable.basic _ (hu i)
    · have h : MeasurableSpace.GenerateMeasurable {t : Set X | Bornology.IsBounded t} sᶜ := by
        rw [hc]
        exact MeasurableSpace.GenerateMeasurable.iUnion _
          fun i => MeasurableSpace.GenerateMeasurable.basic _ (hu i)
      have := MeasurableSpace.GenerateMeasurable.compl _ h
      rwa [compl_compl] at this
