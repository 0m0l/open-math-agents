import OMAStatements.S_mo_315407
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315407.main := by
  intro k _
  have key : ∀ {M A : Type} [AddCommGroup M] [Module k M] [CommRing A] [Algebra k A]
      (f : SymmetricAlgebra k M →ₐ[k] A) (m : M),
      (SymmetricAlgebra.lift (R := k) (M := M) (A := A)).symm f m = f (SymmetricAlgebra.ι k M m) := by
    intro M A _ _ _ _ f m
    have h := SymmetricAlgebra.lift_ι_apply ((SymmetricAlgebra.lift (R := k) (M := M) (A := A)).symm f) m
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  refine ⟨fun {M A} _ _ _ _ => (SymmetricAlgebra.lift (R := k) (M := M) (A := A)).symm, ?_, ?_⟩
  · intro M A B _ _ _ _ _ _ f ψ
    ext m
    simp only [key, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply]
  · intro M M' A _ _ _ _ _ _ f g
    ext m
    simp only [key, LinearMap.comp_apply, AlgHom.comp_apply, OMA.S_mo_315407.symMap,
      SymmetricAlgebra.lift_ι_apply]
