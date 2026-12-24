import OMAStatements.S_mo_195711

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty HomotopicalAlgebra

namespace OMA.P_mo_195711

universe w

private lemma strictMap_rlp {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U) (K : MorphismProperty C) :
    (K.strictMap L).rlp = K.rlp.inverseImage U := by
  ext X Y p
  constructor
  · intro hp A B i hi
    exact (adj.hasLiftingProperty_iff i p).mp (hp _ ⟨hi⟩)
  · intro hp A B i hi
    cases hi with
    | map hi => exact (adj.hasLiftingProperty_iff _ _).mpr (hp _ hi)

private lemma generatedWfs {D : Type*} [Category* D] (K R : MorphismProperty D)
    [HasSmallObjectArgument.{w} K] (h : K.rlp = R) : IsWeakFactorizationSystem R.llp R := by
  subst R
  obtain ⟨κ, hRegular, hBot, hSmall⟩ := HasSmallObjectArgument.exists_cardinal.{w} (I := K)
  have : HasFunctorialFactorization K.rlp.llp K.rlp :=
    @SmallObject.hasFunctorialFactorization _ _ K κ hRegular hBot hSmall
  exact ⟨K.rlp_llp_rlp, rfl, inferInstance⟩

private lemma transfer {D : Type*} [Category* D] [HasFiniteLimits D] [HasFiniteColimits D]
    (W P : MorphismProperty D) [W.HasTwoOutOfThreeProperty]
    [IsWeakFactorizationSystem (P ⊓ W).llp (P ⊓ W)]
    [IsWeakFactorizationSystem P.llp P] :
    (∃ M : ModelCategory D, @weakEquivalences D _ M.categoryWithWeakEquivalences = W ∧
      @fibrations D _ M.categoryWithFibrations = P) ↔ P.llp ≤ W := by
  constructor
  · rintro ⟨M, hw, hp⟩
    let _ := M
    change weakEquivalences D = W at hw
    change fibrations D = P at hp
    rw [← hp, ← hw, llp_eq_of_wfs (trivialCofibrations D) (fibrations D)]
    exact trivialCofibrations_sub_weakEquivalences D
  · intro hAcyclic
    let _ : CategoryWithWeakEquivalences D := ⟨W⟩
    let _ : CategoryWithFibrations D := ⟨P⟩
    let _ : CategoryWithCofibrations D := ⟨(P ⊓ W).llp⟩
    have hTrivial : trivialCofibrations D = P.llp := by
      change (P ⊓ W).llp ⊓ W = P.llp
      apply le_antisymm
      · intro X Y f hf
        let d := factorizationData P.llp P f
        have hComp : W (d.i ≫ d.p) := by rw [d.fac]; exact hf.2
        have hpw : W d.p := W.of_precomp d.i d.p (hAcyclic _ d.hi) hComp
        have : HasLiftingProperty f d.p := hf.1 _ ⟨d.hp, hpw⟩
        exact of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi
      · exact le_inf (fun _ _ _ hf _ _ p hp => hf p hp.1) hAcyclic
    have : IsWeakFactorizationSystem (cofibrations D) (trivialFibrations D) :=
      inferInstanceAs (IsWeakFactorizationSystem (P ⊓ W).llp (P ⊓ W))
    have : IsWeakFactorizationSystem (trivialCofibrations D) (fibrations D) := by
      rw [hTrivial]
      exact inferInstanceAs (IsWeakFactorizationSystem P.llp P)
    have : (weakEquivalences D).HasTwoOutOfThreeProperty :=
      inferInstanceAs W.HasTwoOutOfThreeProperty
    exact ⟨ModelCategory.mk' D, rfl, rfl⟩

lemma criterion {C D : Type*} [Category* C] [Category* D]
    [ModelCategory C] [HasFiniteLimits D] [HasFiniteColimits D]
    {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U) (I J : MorphismProperty C)
    (hI : I.rlp = trivialFibrations C) (hJ : J.rlp = fibrations C)
    [HasSmallObjectArgument.{w} (I.strictMap L)] [HasSmallObjectArgument.{w} (J.strictMap L)] :
    (∃ M : ModelCategory D,
      @weakEquivalences D _ M.categoryWithWeakEquivalences = (weakEquivalences C).inverseImage U ∧
      @fibrations D _ M.categoryWithFibrations = (fibrations C).inverseImage U) ↔
    transfiniteCompositions.{w} (coproducts.{w} (J.strictMap L)).pushouts ≤
      (weakEquivalences C).inverseImage U := by
  let W := (weakEquivalences C).inverseImage U
  let P := (fibrations C).inverseImage U
  have hi : (I.strictMap L).rlp = P ⊓ W := by
    rw [strictMap_rlp adj, hI, trivialFibrations, inverseImage_inf]
  have hj : (J.strictMap L).rlp = P := by
    rw [strictMap_rlp adj, hJ]
  have : IsWeakFactorizationSystem (P ⊓ W).llp (P ⊓ W) := generatedWfs.{w} _ _ hi
  have : IsWeakFactorizationSystem P.llp P := generatedWfs.{w} _ _ hj
  have : W.HasTwoOutOfThreeProperty :=
    inferInstanceAs (((weakEquivalences C).inverseImage U).HasTwoOutOfThreeProperty)
  have : W.IsStableUnderRetracts :=
    inferInstanceAs (((weakEquivalences C).inverseImage U).IsStableUnderRetracts)
  change _ ↔ transfiniteCompositions.{w} (coproducts.{w} (J.strictMap L)).pushouts ≤ W
  rw [← retracts_le_iff, ← llp_rlp_of_hasSmallObjectArgument, hj]
  exact transfer W P

end OMA.P_mo_195711

theorem OMA.solution : type_of% @OMA.S_mo_195711.main := by
  exact @OMA.P_mo_195711.criterion
