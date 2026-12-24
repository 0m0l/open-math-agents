import OMAStatements.S_mo_345725
import Mathlib
/-- ℝ is free and nontrivial over ℚ, hence faithfully flat; a ℚ-algebra map ℝ → B into a nontrivial finite-type algebra would make ℝ finite over ℚ by Zariski's lemma, contradicting rank ℚ ℝ = 𝔠. -/
theorem OMA.solution : type_of% @OMA.S_mo_345725.main := by
  refine ⟨inferInstance, ⟨AlgHom.id ℚ ℝ⟩, ?_⟩
  rintro B _ _ _ _ ⟨f⟩
  have := finite_of_algHom_finiteType_of_isJacobsonRing f
  have h := Module.rank_lt_aleph0 (R := ℚ) (M := ℝ)
  rw [Real.rank_rat_real] at h
  exact absurd h (not_lt.mpr Cardinal.aleph0_lt_continuum.le)
