import OMAStatements.S_mo_346975
import Mathlib

-- Problem: mo-346975
-- Upstream: https://mathoverflow.net/questions/346975
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_346975.main := by
  let J := TopCat.grothendieckTopology.{0}
  refine ⟨J, inferInstance, ?_⟩
  intro A B R p q _ hp x
  have := (Sheaf.isLocallySurjective_iff_epi p).mpr hp
  let y := J.uliftYoneda.{1}
  let a := J.uliftYonedaEquiv (𝟙 (y.obj A))
  have h := Presheaf.imageSieve_mem J p.hom (U := Opposite.op A) a
  obtain ⟨S, hS, hle⟩ :=
    (TopCat.precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition).mp h
  obtain ⟨E, rfl⟩ := TopCat.precoverage.mem_iff_exists_zeroHypercover.mp hS
  obtain ⟨i, hi⟩ := TopCat.exists_mem_zeroHypercover_range E x
  obtain ⟨t, ht⟩ := hle _ (E.f i) ⟨i⟩
  let s : y.obj (E.X i) ⟶ R := J.uliftYonedaEquiv.symm t
  refine ⟨E.X i, E.f i, y.preimage (s ≫ q), s,
    TopCat.isOpenEmbedding_f_zeroHypercover E i, hi, ?_, (y.map_preimage _).symm⟩
  apply J.uliftYonedaEquiv.injective
  change p.hom.app _ (J.uliftYonedaEquiv (J.uliftYonedaEquiv.symm t)) = _
  rw [Equiv.apply_symm_apply]
  exact ht.trans ((J.uliftYonedaEquiv_naturality (𝟙 (y.obj A)) (E.f i)).trans
    (congrArg J.uliftYonedaEquiv (Category.comp_id _)))
