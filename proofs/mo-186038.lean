import OMAStatements.S_mo_186038
import Mathlib
-- Credit: @pankajarm

open Set

theorem OMA.solution : type_of% @OMA.S_mo_186038.main := by
  refine ⟨fun x => x.Finite, ?_, ?_⟩
  · intro block x y hxy hout
    apply propext
    constructor
    · intro hx
      apply (hx.union block.finite_toSet).subset
      intro n hn
      by_cases hb : n ∈ block
      · exact Or.inr hb
      · exact Or.inl ((hout n hb).2 hn)
    · intro hy
      exact hy.subset hxy
  · intro h
    have := h ∅ univ (empty_subset _)
    have h2 : (univ : Set ℕ).Finite := by
      have h3 : (∅ : Set ℕ).Finite = (univ : Set ℕ).Finite := this
      rw [← h3]; exact finite_empty
    exact infinite_univ h2
