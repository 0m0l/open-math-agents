import OMAStatements.S_mo_296236
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

open OMA.S_mo_296236
open CategoryTheory DerivedCategory

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_296236.main := by
  intro C _ _ _ D _ _ _ _ F _ X Y f I J φ hφ
  haveI : (imageComplex F J).IsStrictlyGE 0 := by
    dsimp [imageComplex]
    infer_instance
  obtain ⟨T, j, hj, hinj, hT⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (imageComplex F J) 0
  letI : T.IsStrictlyGE 0 := hT
  letI : ∀ n, Injective (T.X n) := hinj
  letI : T.IsKInjective := CochainComplex.isKInjective_of_injective T 0
  letI : QuasiIso j := hj
  haveI : IsIso (DerivedCategory.Q.map j) := inferInstance
  haveI : IsIso ((localizeComplex D).map j) :=
    (NatIso.isIso_map_iff (quotientCompQhIso D) j).2 inferInstance
  have hbij := CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient D (.up ℤ)).obj (imageComplex F I)) T
  have hnat := congrArg ((localizeNonnegative D).map)
    (InjectiveResolution.isoRightDerivedToHomotopyCategoryObj_hom_naturality f I J φ hφ F)
  simp only [Functor.map_comp] at hnat
  have hnat' : (derivedOnObjects F).map f ≫ (comparison F J).hom =
      (comparison F I).hom ≫ (localizeComplex D).map (imageMap F φ) := by
    exact hnat
  have hbase : (comparison F I).inv ≫ (derivedOnObjects F).map f ≫
      (comparison F J).hom ≫ (localizeComplex D).map j =
      (localizeComplex D).map (imageMap F φ ≫ j) := by
    rw [← Category.assoc ((derivedOnObjects F).map f), hnat']
    simp [Functor.map_comp]
  refine ⟨T, hT, hinj, j, hj, ?_⟩
  intro g
  dsimp only
  constructor
  · obtain ⟨q, hq⟩ := hbij.surjective
      ((comparison F I).inv ≫ g ≫ (comparison F J).hom ≫ (localizeComplex D).map j)
    refine ⟨q.out, ?_⟩
    change _ = Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map q.out)
    rw [HomotopyCategory.quotient_map_out]
    exact hq.symm
  · intro ψ hψ
    constructor
    · intro hg
      rw [hg, hbase] at hψ
      exact ⟨HomotopyCategory.homotopyOfEq _ _ (hbij.injective hψ.symm)⟩
    · rintro ⟨h⟩
      have he := congrArg (Qh.map)
        (HomotopyCategory.eq_of_homotopy _ _ h)
      have hh : (comparison F I).inv ≫ g ≫ (comparison F J).hom ≫
          (localizeComplex D).map j =
          (comparison F I).inv ≫ (derivedOnObjects F).map f ≫
          (comparison F J).hom ≫ (localizeComplex D).map j :=
        hψ.trans (he.trans hbase.symm)
      have hh₁ := (cancel_epi (comparison F I).inv).mp hh
      simpa only [← Category.assoc, cancel_mono] using hh₁
