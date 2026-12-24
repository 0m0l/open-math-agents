import OMAStatements.S_mo_119341
import Mathlib
-- Credit: @pankajarm

theorem OMA.mo119341_mem_ker (k R M : Type) [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] (f : R →ₗ[k] M) :
    f ∈ LinearMap.ker (OMA.S_mo_119341.hochschildD1 k R M) ↔
      ∀ a b : R, f (a * b) = a • f b + b • f a := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h a b
    have := LinearMap.congr_fun (LinearMap.congr_fun h a) b
    change f (a * b) - a • f b - b • f a = 0 at this
    rw [sub_sub, sub_eq_zero] at this
    exact this
  · intro h
    ext a b
    change f (a * b) - a • f b - b • f a = 0
    rw [sub_sub, sub_eq_zero]
    exact h a b

theorem OMA.solution : type_of% @OMA.S_mo_119341.main := by
  intro k R M _ _ _ _ _ _ _
  refine ⟨⟨?_⟩, ⟨(KaehlerDifferential.linearMapEquivDerivation k R).symm⟩⟩
  exact
    { toFun := fun f => Derivation.mk' f.1 ((OMA.mo119341_mem_ker k R M f.1).1 f.2)
      invFun := fun D => ⟨(D : R →ₗ[k] M), (OMA.mo119341_mem_ker k R M _).2 (fun a b => D.leibniz a b)⟩
      map_add' := fun f g => by ext; rfl
      map_smul' := fun c f => by ext; rfl
      left_inv := fun f => by ext; rfl
      right_inv := fun D => by ext; rfl }
