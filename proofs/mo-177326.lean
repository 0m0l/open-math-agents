import OMAStatements.S_mo_177326
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_177326.main := by
  intro L _ D hD
  rw [← Cardinal.mk_set]
  refine Cardinal.mk_le_of_injective (f := fun x : L => {d : D | d.1 < x}) ?_
  intro x y hxy
  simp only at hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨d, hd, h1, h2⟩ := hD x y h
    have : (⟨d, hd⟩ : D) ∈ {d : D | d.1 < y} := h2
    rw [← hxy] at this
    exact absurd (lt_trans h1 this) (lt_irrefl _)
  · obtain ⟨d, hd, h1, h2⟩ := hD y x h
    have : (⟨d, hd⟩ : D) ∈ {d : D | d.1 < x} := h2
    rw [hxy] at this
    exact absurd (lt_trans h1 this) (lt_irrefl _)
