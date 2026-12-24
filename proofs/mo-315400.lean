import OMAStatements.S_mo_315400
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_315400.main := by
  intro L T _ _ v s hvs z
  refine ⟨z.comp v, ⟨fun t h => by simp [h], fun x => by simp [hvs]⟩, ?_⟩
  rintro μ ⟨h1, h2⟩
  refine MonoidHom.ext fun t => ?_
  have h : v (t * (s (v t))⁻¹) = 1 := by simp [hvs]
  have := h1 _ h
  rw [map_mul, map_inv, h2] at this
  simp only [MonoidHom.comp_apply]
  exact (mul_inv_eq_one (G := ℂˣ)).mp this
