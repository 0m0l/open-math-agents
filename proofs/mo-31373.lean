import OMAStatements.S_mo_31373
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_31373.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _ f
    constructor
    · rintro ⟨hc, hs, hq⟩
      refine ⟨hc, hs, fun s hsr => ?_⟩
      have h := hq (closure (Set.range s)) isClosed_closure (by
        apply Set.eq_univ_of_forall
        intro y
        exact ⟨s y, subset_closure ⟨y, rfl⟩, hsr y⟩)
      exact dense_iff_closure_eq.2 h
    · rintro ⟨hc, hs, hd⟩
      refine ⟨hc, hs, fun C hC hCf => ?_⟩
      have hy : ∀ y, ∃ x, x ∈ C ∧ f x = y := fun y => by
        have : y ∈ f '' C := hCf ▸ Set.mem_univ y
        exact this
      choose s hsC hsf using hy
      have hdense := hd s hsf
      have hsub : closure (Set.range s) ⊆ C :=
        closure_minimal (by rintro _ ⟨y, rfl⟩; exact hsC y) hC
      rw [hdense.closure_eq] at hsub
      exact Set.eq_univ_of_univ_subset hsub
  · intro X Y _ _ _ f s hf hs hr
    obtain ⟨hc, hsurj, hq⟩ := hf
    have hclosed : IsClosed {x | s (f x) = x} := isClosed_eq (hs.comp hc) continuous_id
    have himg : f '' {x | s (f x) = x} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      exact ⟨s y, by simp only [Set.mem_setOf_eq, hr y], hr y⟩
    have hall := hq _ hclosed himg
    intro x
    have hx : x ∈ {x | s (f x) = x} := hall ▸ Set.mem_univ x
    exact hx
  · refine ⟨Bool, Bool, ⊥, ⊤, id, ⟨continuous_bot, Function.surjective_id, ?_⟩, ?_⟩
    · intro C _ h
      simpa using h
    · intro h
      have h1 : @IsClosed Bool ⊥ {true} := ⟨trivial⟩
      have h2 := h {true} h1
      rw [Set.image_id] at h2
      have h3 := h2.isOpen_compl
      rw [TopologicalSpace.isOpen_top_iff] at h3
      rcases h3 with h3 | h3
      · have : false ∈ ({true}ᶜ : Set Bool) := by simp
        rw [h3] at this
        exact this
      · have : true ∈ ({true}ᶜ : Set Bool) := by rw [h3]; trivial
        simp at this
