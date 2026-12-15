import OMAStatements.S_mo_64404
import Mathlib

open OMA.S_mo_64404

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64404.main) := by
  intro H
  have h := H 2 2 le_rfl (by norm_num) 2 le_rfl
  simp [Finset.sum_range_succ, HF, P, binPoly, Finset.prod_range_succ, Nat.choose] at h
  norm_num at h
