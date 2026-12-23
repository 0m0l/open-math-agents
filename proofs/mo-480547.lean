-- Upstream: statements/mo-480547.lean (declaration OMA.S_mo_480547.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_480547
import Mathlib

open OMA.S_mo_480547

theorem OMA.solution : type_of% @OMA.S_mo_480547.main := by
  constructor
  · intro f hf c x
    have := map_real_smul f hf c x
    simpa using this
  · intro f hf x
    let g : ℝ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp f
    have hg : Continuous g := hf
    have key : ∀ x : ℝ, ((f x : ℚ) : ℝ) = x * ((f 1 : ℚ) : ℝ) := by
      intro x
      have := map_real_smul g hg x 1
      simpa [g] using this
    have h1 : ((f 1 : ℚ) : ℝ) = 0 := by
      by_contra hne
      have hx : (Real.sqrt 2 / ((f 1 : ℚ) : ℝ)) * ((f 1 : ℚ) : ℝ) = Real.sqrt 2 := by
        field_simp
      apply irrational_sqrt_two
      refine ⟨f (Real.sqrt 2 / ((f 1 : ℚ) : ℝ)), ?_⟩
      rw [key, hx]
    have h2 : ((f x : ℚ) : ℝ) = 0 := by rw [key, h1, mul_zero]
    exact_mod_cast h2
