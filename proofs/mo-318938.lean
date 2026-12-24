import OMAStatements.S_mo_318938
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_318938.main := by
  intro ι dim weight hd hw h
  have h1 : ∀ i, weight i = (dim i : ℝ) := by
    intro i
    simpa using h (Finsupp.single i 1)
  refine ⟨h1, ?_⟩
  constructor
  · intro H i
    have a := H i
    rw [h1] at a
    have p : (0:ℝ) < dim i := by exact_mod_cast hd i
    have : (dim i : ℝ) * dim i = 1 := by
      field_simp at a; linarith
    have : dim i * dim i = 1 := by exact_mod_cast this
    exact Nat.eq_one_of_mul_eq_one_right this
  · intro H i
    rw [h1, H i]; simp
