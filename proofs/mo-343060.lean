import OMAStatements.S_mo_343060
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343060.main := by
  refine ⟨fun R _ M _ _ => ⟨SymmetricAlgebra.lift 0, ⟨fun m => SymmetricAlgebra.lift_ι_apply _ _, AlgHom.comp_algebraMap _, fun A _ _ => SymmetricAlgebra.algHom_ext (by ext; simp)⟩, fun φ hφ => SymmetricAlgebra.algHom_ext (by ext m; simp [hφ.1])⟩, fun h => ?_⟩
  obtain ⟨e⟩ := h ℤ (ZMod 2) (ZMod 2)
  have : Subsingleton (Module.Dual ℤ (ZMod 2)) := subsingleton_of_forall_eq 0 fun f => LinearMap.ext fun x => by simpa using (f.map_smul 2 x).symm.trans (congrArg f (by revert x; decide : (2 : ℤ) • x = 0))
  have := congrArg (· (SymmetricAlgebra.ι ℤ (ZMod 2) 1)) (e.injective (Subsingleton.elim (e (SymmetricAlgebra.lift (0 : ZMod 2 →ₗ[ℤ] ZMod 2))) (e (SymmetricAlgebra.lift LinearMap.id))))
  simp at this
