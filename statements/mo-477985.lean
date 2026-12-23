import Mathlib

namespace OMA.S_mo_477985

theorem main :
    ∀ (A B C M : Type) [CommRing A] [CommRing B] [CommRing C]
      [Algebra A B] [Algebra A C] [AddCommGroup M] [Module B M] [Module Bᵐᵒᵖ M]
      [IsCentralScalar B M] [Module A M] [IsScalarTower A B M] (f : C →ₐ[A] B),
      letI : Module C M := Module.compHom M f.toRingHom
      letI : Module Cᵐᵒᵖ M := Module.compHom M f.toRingHom.op
      letI : IsCentralScalar C M := ⟨fun c m => op_smul_eq_smul (f c) m⟩
      letI : IsScalarTower A C M :=
        ⟨fun a c m => (map_smul f a c ▸ smul_assoc a (f c) m : f (a • c) • m = a • (f c • m))⟩
      Nonempty
        ({ φ : C →ₐ[A] TrivSqZeroExt B M //
            (TrivSqZeroExt.fstHom A B M).comp φ = f } ≃
         { ψ : C →ₐ[A] TrivSqZeroExt C M //
            (TrivSqZeroExt.fstHom A C M).comp ψ = AlgHom.id A C }) := by
  sorry

end OMA.S_mo_477985
