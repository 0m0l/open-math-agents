import OMAStatements.S_mo_467036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467036.main := by
  intro X P Z _ _ _ _ _ _ D G hQ hP hK
  let B := D.toLinearMap.range.mkQ.comp G.toLinearMap
  have : FiniteDimensional ℝ B.ker := Submodule.finiteDimensional_of_le (show B.ker ≤ (LinearMap.ker (D.toLinearMap.coprod G.toLinearMap)).map (LinearMap.snd ℝ X P) from fun p hp => by
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hp
    exact ⟨⟨-x, p⟩, by simp; exact neg_add_eq_zero.2 hx, rfl⟩)
  have := B.quotKerEquivRange.symm.finiteDimensional
  exact hP (Module.Finite.of_submodule_quotient B.ker)
