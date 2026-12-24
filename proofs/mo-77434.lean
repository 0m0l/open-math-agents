import OMAStatements.S_mo_77434
import Mathlib

open OMA.S_mo_77434 in
theorem OMA.solution : type_of% @OMA.S_mo_77434.main := by
  intro a d b e f g x y z w c s u v hleft hright h₁ h₂
  simp only
  rw [h₁, h₂]
  unfold crossBlock
  linear_combination 2 * (x^2+y^2+z^2+w^2) * (u^2+v^2) * hleft + 2 * (x^2+y^2+z^2+w^2) * hright
