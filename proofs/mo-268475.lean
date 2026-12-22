import OMAStatements.S_mo_268475

open OMA.S_mo_268475 in
theorem OMA.solution : type_of% @OMA.S_mo_268475.main := by
  intro k _ _ _
  refine ⟨LinearMap.proj 1, ?_, ?_⟩
  · intro h
    have := LinearMap.congr_fun h (Pi.single 1 1)
    simp at this
  · intro g f f' h
    have h2 : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
    have hdet := Matrix.SpecialLinearGroup.det_coe g
    rw [Matrix.det_fin_two] at hdet
    have h1 := h ![1,1]
    have h2' := h ![1,0]
    have h3 := h ![0,1]
    simp [quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2' h3
    simp
    linear_combination h1 - h2' - h3 + (f 0 * (g 0 0 * g 1 0) + f 2 * (g 0 1 * g 1 1) + f 1 * (g 0 1 * g 1 0)) * h2 - f 1 * hdet + (f 1 * (g 0 0 * g 1 1 - g 0 1 * g 1 0 - 1)) * h2
