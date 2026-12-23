import OMAStatements.S_mo_296183

open AlgebraicGeometry CategoryTheory OMA.S_mo_296183

namespace OMA.P_mo_296183

private theorem finiteMatrixKernel (R M : Type*) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsReflexive R M] :
    ∃ (n m : ℕ) (A : Matrix (Fin m) (Fin n) R),
      Nonempty (M ≃ₗ[R] LinearMap.ker (Matrix.toLin' A)) := by
  let _ : Module.Finite R (Module.Dual R M) := Module.IsNoetherian.finite R _
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R (Module.Dual R M)
  let _ : Module.Finite R (LinearMap.ker p) := Module.IsNoetherian.finite R _
  obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' R (LinearMap.ker p)
  let relations := (LinearMap.ker p).subtype.comp q
  have hr : LinearMap.range relations = LinearMap.ker p := by
    change LinearMap.range ((LinearMap.ker p).subtype.comp q) = LinearMap.ker p
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hq),
      Submodule.range_subtype]
  have exactDual : LinearMap.range p.dualMap = LinearMap.ker relations.dualMap := by
    rw [p.range_dualMap_eq_dualAnnihilator_ker_of_surjective hp,
      relations.ker_dualMap_eq_dualAnnihilator_range, hr]
  let sourceCoords := LinearEquiv.piRing R R (Fin n) R
  let targetCoords := LinearEquiv.piRing R R (Fin m) R
  let f := targetCoords.toLinearMap.comp
    (relations.dualMap.comp sourceCoords.symm.toLinearMap)
  have pullbackKer : (LinearMap.ker f).comap sourceCoords.toLinearMap =
      LinearMap.ker relations.dualMap := by
    ext x
    change targetCoords (relations.dualMap (sourceCoords.symm (sourceCoords x))) = 0 ↔
      relations.dualMap x = 0
    rw [sourceCoords.symm_apply_apply, ← targetCoords.map_zero]
    exact targetCoords.injective.eq_iff
  let intoRange := LinearEquiv.ofInjective p.dualMap
    (LinearMap.dualMap_injective_of_surjective hp)
  let intoKernel := (LinearEquiv.ofEq _ _ (exactDual.trans pullbackKer.symm)).trans
    (sourceCoords.ofSubmodule' (LinearMap.ker f))
  refine ⟨n, m, LinearMap.toMatrix' f, ?_⟩
  rw [Matrix.toLin'_toMatrix']
  exact ⟨(Module.evalEquiv R M).trans (intoRange.trans intoKernel)⟩

end OMA.P_mo_296183

open OMA.P_mo_296183

theorem OMA.solution : type_of% @OMA.S_mo_296183.main := by
  intro k _ R _ j _ F _ hFinite hReflexive
  let G := F.restrict j
  let M := affineSections G
  let _ : Module.Finite R M := hFinite
  let _ : Module.IsReflexive R M := hReflexive
  obtain ⟨n, m, A, ⟨e⟩⟩ := finiteMatrixKernel R M
  have hQuasicoherent : G.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor j F
  let sectionsIso : tilde M ≅ G :=
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (R := R) G)
      ((isQuasicoherent_iff_isIso_fromTildeΓ (R := R) G).mp hQuasicoherent)
  exact ⟨n, m, A, ⟨sectionsIso.symm ≪≫ (tilde.functor R).mapIso e.toModuleIso⟩⟩
