import OMAStatements.S_mo_318938
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_318938.main := by
  intro ι dim weight hdim _ h
  have hw : ∀ i, weight i = (dim i : ℝ) := by
    intro i
    have := h (Finsupp.single i 1)
    simpa using this
  refine ⟨hw, ?_⟩
  constructor
  · intro h' i
    have e := h' i
    rw [hw i] at e
    have hp : (0:ℝ) < dim i := by exact_mod_cast hdim i
    have : (dim i : ℝ) * dim i = 1 := by
      calc (dim i : ℝ) * dim i = (dim i : ℝ) * (dim i : ℝ)⁻¹ := by rw [← e]
        _ = 1 := mul_inv_cancel₀ hp.ne'
    have : (dim i : ℝ) = 1 := by nlinarith
    exact_mod_cast this
  · intro h' i
    rw [hw i, h' i]
    simp
