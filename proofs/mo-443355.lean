import OMAStatements.S_mo_443355
import Mathlib
open OMA.S_mo_443355
theorem OMA.solution : type_of% @OMA.S_mo_443355.main := by
  refine ⟨inferInstance, ⟨.fst ℚ ℚ ℚ + .snd ℚ ℚ ℚ, fun a b => by rw [mul_comm], fun a ha => Prod.ext (by simpa using ha (1, 0)) (by simpa using ha (0, 1))⟩, ?_⟩
  rintro B _ _ _ ⟨e⟩
  have : Subsingleton H := ⟨fun f g => Subtype.ext (LinearMap.ext fun x => by have := f.2 (1, 0) x; have := g.2 (1, 0) x; simp_all)⟩
  have := e.injective.subsingleton
  obtain ⟨x, hx⟩ := exists_ne (0 : T)
  exact hx (LinearMap.congr_fun (Subsingleton.elim (LinearMap.id : T →ₗ[B] T) 0) x)
