import OMAStatements.S_mo_79528
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Nonsingular

theorem OMA.solution : type_of% @OMA.S_mo_79528.main := by
  intro m n hmn
  rintro ⟨f, hf⟩
  have h := LinearMap.finrank_le_finrank_of_injective (f := f.toIntLinearMap) hf
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  exact (Nat.not_le_of_gt hmn) h
