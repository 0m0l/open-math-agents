import OMAStatements.S_mo_285931
import Mathlib
-- Credit: @pankajarm

namespace OMA.X285931

theorem fwd (α : Type) [Finite α] (s : Set α) (hs : s ⊂ Set.univ) : IsEmpty (α ≃ s) := by
  refine ⟨fun e => ?_⟩
  have hi : Function.Injective (fun x => (e x : α)) :=
    Subtype.val_injective.comp e.injective
  have hsurj := Finite.injective_iff_surjective.mp hi
  obtain ⟨y, -, hy⟩ := Set.exists_of_ssubset hs
  obtain ⟨x, hx⟩ := hsurj y
  exact hy (hx ▸ (e x).2)

open Classical in
theorem bwd (α : Type) [Infinite α] : ∃ s : Set α, s ⊂ Set.univ ∧ Nonempty (α ≃ s) := by
  let e := Infinite.natEmbedding α
  let f : α → α := fun x => if h : ∃ n, e n = x then e (Classical.choose h + 1) else x
  have hf0 : ∀ x, f x ≠ e 0 := by
    intro x hx
    by_cases h : ∃ n, e n = x
    · simp only [f, dif_pos h] at hx
      exact absurd (e.injective hx) (by omega)
    · simp only [f, dif_neg h] at hx
      exact h ⟨0, hx.symm⟩
  have hfi : Function.Injective f := by
    intro x y hxy
    by_cases hx : ∃ n, e n = x <;> by_cases hy : ∃ n, e n = y
    · simp only [f, dif_pos hx, dif_pos hy] at hxy
      have := e.injective hxy
      rw [← Classical.choose_spec hx, ← Classical.choose_spec hy]
      congr 1; omega
    · simp only [f, dif_pos hx, dif_neg hy] at hxy
      exact absurd ⟨_, hxy⟩ hy
    · simp only [f, dif_neg hx, dif_pos hy] at hxy
      exact absurd ⟨_, hxy.symm⟩ hx
    · simpa only [f, dif_neg hx, dif_neg hy] using hxy
  refine ⟨Set.range f, ?_, ⟨Equiv.ofInjective f hfi⟩⟩
  refine Set.ssubset_univ_iff.mpr ?_
  intro h
  have : e 0 ∈ Set.range f := h ▸ Set.mem_univ _
  obtain ⟨x, hx⟩ := this
  exact hf0 x hx

theorem solve : ∀ (α : Type), Finite α ↔ ∀ (s : Set α), s ⊂ Set.univ → IsEmpty (α ≃ s) := by
  intro α
  constructor
  · intro _ s hs; exact fwd α s hs
  · intro H
    by_contra hfin
    rw [not_finite_iff_infinite] at hfin
    obtain ⟨s, hs, ⟨e⟩⟩ := bwd α
    exact (H s hs).false e

end OMA.X285931

theorem OMA.solution : type_of% @OMA.S_mo_285931.main := OMA.X285931.solve
