import OMAStatements.S_mo_401531

open OMA.S_mo_401531

-- Initial is the continuous linear map L, so its second derivative vanishes and the initial curvature is 0.
theorem OMA.solution : type_of% @OMA.S_mo_401531.main := by
  rintro ⟨F, n, hF, h⟩
  let L : (Fin 2 → ℝ) →L[ℝ] Event := .pi ![.proj 0, .proj 1, 0]
  rw [← show ⇑L = Initial by ext p i; fin_cases i <;> rfl] at hF
  simpa [hF, curvature, Lorentz, (funext fun _ => L.fderiv : fderiv ℝ L = fun _ => L)] using h 1 one_pos
