import OMAStatements.S_mo_366246

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits AlgebraicGeometry
open Opposite OMA.S_mo_366246
open scoped ZeroObject

namespace OMA.P_mo_366246

noncomputable section

local instance (k : Type) [Field k] : HasDerivedCategory (AbelianSheaves k) :=
  HasDerivedCategory.standard _

private lemma constantInt_id_ne_zero (k : Type) [Field k] :
    let F := (constantSheaf (baseScheme k).smallEtaleTopology AddCommGrpCat).obj
      (AddCommGrpCat.of ℤ)
    (𝟙 F : F ⟶ F) ≠ 0 := by
  let S := baseScheme k
  let J := S.smallEtaleTopology
  let U : S.Etale := Scheme.Etale.mk (𝟙 S)
  let P : S.Etaleᵒᵖ ⥤ AddCommGrpCat := (Functor.const _).obj (AddCommGrpCat.of ℤ)
  let F := (presheafToSheaf J AddCommGrpCat).obj P
  let η := toSheafify J P
  change (𝟙 F : F ⟶ F) ≠ 0
  intro h
  let one : P.obj (op U) := (1 : ℤ)
  have hη : η.app (op U) one = η.app (op U) 0 := by
    have he := congrArg (fun f : F ⟶ F => f.hom.app (op U) (η.app (op U) one)) h
    simpa using he
  have hCover := Presheaf.equalizerSieve_mem J η one 0 hη
  obtain ⟨I, W, f, hf⟩ := (Presheaf.equalizerSieve one 0).exists_eq_ofArrows
  rw [hf, Scheme.ofArrows_mem_smallEtaleTopology_iff] at hCover
  have hx : (default : S) ∈ ⋃ i, Set.range (f i).left := by rw [hCover]; trivial
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx
  have hi : Presheaf.equalizerSieve one 0 (f i) := by
    rw [hf]
    exact Sieve.ofArrows_mk _ _ i
  exact one_ne_zero (show (1 : ℤ) = 0 from hi)

private lemma coefficients_id_ne_zero (k : Type) [Field k] :
    (𝟙 (coefficients k) : coefficients k ⟶ coefficients k) ≠ 0 := by
  intro h
  apply constantInt_id_ne_zero k
  apply (DerivedCategory.singleFunctor (AbelianSheaves k) 0).map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact h

lemma noninjective_points (k : Type) [Field k] :
    ∃ T : Triangle (D k), IsStackExtension T ∧
      ¬ Mono (((hypercohomology k).shift (0 : ℤ)).map T.mor₁) := by
  let X := coefficients k
  have hGE : X.IsGE 0 := by dsimp [X, coefficients]; infer_instance
  have hLE : X.IsLE 0 := by dsimp [X, coefficients]; infer_instance
  let T : Triangle (D k) := Triangle.mk (0 : X ⟶ 0) 0 (𝟙 (X⟦(1 : ℤ)⟧))
  refine ⟨T, ⟨contractible_distinguished₂ X, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨DerivedCategory.TStructure.t.isGE_of_ge X (-1) 0, hLE⟩
  · change (0 : D k).IsGE (-1) ∧ (0 : D k).IsLE 0
    rw [DerivedCategory.isGE_iff, DerivedCategory.isLE_iff]
    exact ⟨fun i _ => (DerivedCategory.homologyFunctor _ i).map_isZero (isZero_zero _),
      fun i _ => (DerivedCategory.homologyFunctor _ i).map_isZero (isZero_zero _)⟩
  · have h : (X⟦(1 : ℤ)⟧).IsLE (-1) :=
      DerivedCategory.TStructure.t.isLE_shift X 0 1 (-1)
    exact ⟨DerivedCategory.TStructure.t.isGE_shift X 0 1 (-1),
      DerivedCategory.TStructure.t.isLE_of_le (X⟦(1 : ℤ)⟧) (-1) 0⟩
  · let F := (hypercohomology k).shift (0 : ℤ)
    intro h
    change Mono (F.map (0 : X ⟶ 0)) at h
    rw [Functor.map_zero] at h
    have hzero := IsZero.of_mono_zero (F.obj X) (F.obj 0)
    have hs := AddCommGrpCat.subsingleton_of_isZero hzero
    let e := (shiftFunctorZero (D k) ℤ).app X
    have he : e.inv = 0 := by
      exact @Subsingleton.elim (X ⟶ X⟦(0 : ℤ)⟧) hs e.inv 0
    apply coefficients_id_ne_zero k
    have hid := e.inv_hom_id
    rw [he, zero_comp] at hid
    exact hid.symm

end

end OMA.P_mo_366246

theorem OMA.solution : type_of% @OMA.S_mo_366246.main := by
  intro k _ _
  refine ⟨?_, OMA.P_mo_366246.noninjective_points k⟩
  intro T hT
  exact ⟨fun n => (hypercohomology k).homologySequenceComposableArrows₅_exact
      T hT.1 n (n + 1) rfl,
    (hypercohomology k).homologySequence_mono_shift_map_mor₁_iff
      T hT.1 (-1) 0 (by norm_num)⟩
