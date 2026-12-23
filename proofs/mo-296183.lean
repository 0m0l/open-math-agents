import OMAStatements.S_mo_296183
import Mathlib

open AlgebraicGeometry CategoryTheory OMA.S_mo_296183

-- Present the dual, then take the annihilator of its relations.
private theorem matrix_kernel (R M : Type*) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsReflexive R M] :
    ∃ (n m : ℕ) (A : Matrix (Fin m) (Fin n) R),
      Nonempty (M ≃ₗ[R] LinearMap.ker (Matrix.toLin' A)) := by
  classical
  have : Module.Finite R (Module.Dual R M) :=
    inferInstanceAs (Module.Finite R (M →ₗ[R] R))
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R (Module.Dual R M)
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' R (LinearMap.ker f)
  let d := (LinearMap.ker f).subtype.comp g
  have hd : LinearMap.range d = LinearMap.ker f := by
    unfold d
    rw [LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr hg), Submodule.range_subtype]
  have h : LinearMap.range f.dualMap = LinearMap.ker d.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective f hf,
      LinearMap.ker_dualMap_eq_dualAnnihilator_range, hd]
  let e := (Pi.basisFun R (Fin n)).toDualEquiv.symm
  let b := (Pi.basisFun R (Fin m)).toDualEquiv.symm
  let L := b.toLinearMap.comp (d.dualMap.comp e.symm.toLinearMap)
  refine ⟨n, m, LinearMap.toMatrix' L, ?_⟩
  rw [Matrix.toLin'_toMatrix']
  refine ⟨(Module.evalEquiv R M).trans ((LinearEquiv.ofInjective f.dualMap
    (LinearMap.dualMap_injective_of_surjective hf)).trans (e.ofSubmodules _ _ ?_))⟩
  rw [h]
  ext x
  simp [L]

theorem OMA.solution : type_of% @OMA.S_mo_296183.main := by
  intro k _ R _ j _ F _ _ _
  obtain ⟨n, m, A, ⟨e⟩⟩ := matrix_kernel R (affineSections (F.restrict j))
  have : (F.restrict j).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor j F
  exact ⟨n, m, A, ⟨(asIso (Scheme.Modules.fromTildeΓ (F.restrict j))).symm ≪≫
    (tilde.functor R).mapIso e.toModuleIso⟩⟩
