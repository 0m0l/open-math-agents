import OMAStatements.S_mo_106256
import Mathlib

open OMA.S_mo_106256 in
theorem OMA.detorb (M N : Matrix (Fin 2) (Fin 2) ℂ) (h : N ∈ orbit M) : N.det = M.det := by
  obtain ⟨g, rfl⟩ := h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
    Matrix.SpecialLinearGroup.det_coe (g⁻¹)]
  ring

open OMA.S_mo_106256 in
theorem OMA.solution : type_of% @OMA.S_mo_106256.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have hsub : closure (orbit !![0, 0; 1, 0]) ⊆ {M : Matrix (Fin 2) (Fin 2) ℂ | M.det = 0} :=
      closure_minimal (fun N hN => by
        rw [Set.mem_setOf_eq, OMA.detorb _ _ hN]; simp [Matrix.det_fin_two])
        (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const)
    have hh : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ sl2 := by
      simp [sl2, Matrix.trace_fin_two]
    rw [← h] at hh
    simpa [Matrix.det_fin_two] using hsub hh
  · intro h
    have h0 : (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈
        {N | ∃ c : ℂ, N = c • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)} := ⟨0, by simp⟩
    rw [← h] at h0
    simpa [Matrix.det_fin_two] using OMA.detorb _ _ h0
