import OMAStatements.S_mo_405567
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_405567.main := by
  have h1 : ∀ (α : Type) (f : α → Set α), {a : α | a ∉ f a} ∉ Set.range f := by
    rintro α f ⟨a, ha⟩
    have : a ∈ f a ↔ a ∉ f a := by
      constructor
      · intro h
        have h' := h
        rw [ha] at h'
        exact h'
      · intro h
        rw [ha]
        exact h
    exact (iff_not_self this).elim
  have h2 : ∀ (α : Type) (f : α → Set α), ¬ Function.Surjective f :=
    fun α f hf => h1 α f (hf _)
  refine ⟨h1, h2, fun α => ⟨fun e => h2 α e e.surjective⟩, fun α β j => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · intro S
    exact j.symm_image_image S
  · intro T
    exact j.image_symm_image T
  · intro z
    rw [Sym2.map_map]
    simp
  · intro z
    rw [Sym2.map_map]
    simp
