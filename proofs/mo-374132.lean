import OMAStatements.S_mo_374132
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_374132.main := by
  intro K R M N _ _ _ _ _ _ _ _ _ _ _ φ ψ hφ
  refine ⟨⟨{ (φ : R →ₐ[K] M).prod (ψ : R →ₐ[K] N) with
      map_star' := fun r => by ext <;> simp [map_star] }, ?_, fun r => rfl⟩, ?_⟩
  · intro a b h
    exact hφ (congrArg Prod.fst h)
  · intro ι F _ _ _ ψs
    refine ⟨{ (φ : R →ₐ[K] M).prod (AlgHom.pi fun i => (ψs i : R →ₐ[K] F i)) with
      map_star' := fun r => by
        ext
        · simp [map_star]
        · simp [map_star] }, ?_, fun r => rfl⟩
    intro a b h
    exact hφ (congrArg Prod.fst h)
