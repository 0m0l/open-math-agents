import OMAReductions.R_mo_394045_R1

-- Adapted from @bigdegenenergy’s scheme_open_case in the landed parent reduction.
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_394045 (ComplexSpectrum)

theorem OMA.solution : OMA.R_mo_394045_R1.H1 := by
  intro W U u g hu hg h
  have : LocallyOfFiniteType u := hu
  have : IsOpenImmersion g := hg
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace u
  refine (isIso_iff_isOpenImmersion_and_surjective g).2 ⟨hg, ⟨?_⟩⟩
  by_contra hns
  have hn : (Set.range g)ᶜ.Nonempty := by
    by_contra he
    apply hns
    intro z
    by_contra hz
    exact he ⟨z, hz⟩
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints hn
    (IsOpenImmersion.isOpen_range g).isClosed_compl.isLocallyClosed
  let e := residueFieldIsoBase u z (mem_closedPoints_iff.mp hzc)
  let y : ComplexSpectrum ⟶ U := Spec.map e.hom ≫ U.fromSpecResidueField z
  have hy : y ≫ u = 𝟙 _ := by
    change Spec.map e.hom ≫ U.fromSpecResidueField z ≫ u = _
    rw [← SpecMap_residueFieldIsoBase_inv u z (mem_closedPoints_iff.mp hzc)]
    change Spec.map e.hom ≫ Spec.map e.inv = _
    rw [← Spec.map_comp, e.inv_hom_id, Spec.map_id]
  obtain ⟨x, hx⟩ := h y hy
  apply hz
  let c : ComplexSpectrum := IsLocalRing.closedPoint ℂ
  refine ⟨x c, ?_⟩
  change (x ≫ g) c = z
  rw [hx]
  exact U.fromSpecResidueField_apply z _
