import OMAStatements.S_mo_286132
import Mathlib
open OMA.S_mo_286132
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286132.main) := by
  intro h
  have := convexHull_min (t := {N | (0:ℝ) ≤ N (0,1) (0,1)}) (by rintro _ ⟨σ, rfl⟩; simp [permPoint]; split_ifs <;> norm_num) (convex_halfSpace_ge (f := fun N : Matrix _ _ ℝ => N (0,1) (0,1)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0) (h 2 (2 • permPoint 2 1 - permPoint 2 (Equiv.swap 0 1)) ?_)
  · norm_num [permPoint] at this
  · simp only [ListedEquations, Matrix.IsSymm.ext_iff, Fin.sum_univ_two, Fin.forall_fin_two, Prod.forall]
    norm_num [permPoint]
