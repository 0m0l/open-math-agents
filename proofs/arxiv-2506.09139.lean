import OMAStatements.S_arxiv_2506_09139
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_09139.main := by
  intro R _ M N _ _ _ _ T f e p a w α n _ hT hT1 hα
  set u : Rˣ := α ^ (-((n + 1 : ℕ) : ℤ)) with hu
  have h1 : α ^ (1 - ((n + 1 : ℕ) : ℤ)) = u * α := by
    rw [hu, ← zpow_add_one]; congr 1
  have h2 : α ^ (-(n : ℤ)) = u * α := by
    rw [hu, ← zpow_add_one]; congr 1; push_cast; ring
  have h3 : α ^ (1 - (n : ℤ)) = u * α * α := by
    rw [hu, ← zpow_add_one, ← zpow_add_one]; congr 1; push_cast; ring
  rw [h1, h2, h3, map_sub, map_smul, map_smul, map_smul, hT1, hT n le_rfl]
  push_cast
  have hα' : ((u : R) * α * α) = (u : R) * (a * α - w * p) := by
    linear_combination (u : R) * hα
  rw [hα']
  module
