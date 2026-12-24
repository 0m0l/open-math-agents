import OMAStatements.S_mo_108437

namespace OMA.P_mo_108437

open AlgebraicGeometry CategoryTheory Limits Opposite OMA.S_mo_108437

noncomputable section

private theorem padicHenselian (p : ℕ) [Fact p.Prime] : HenselianLocalRing ℤ_[p] where
  is_henselian f _ a hroot hunit := by
    have ha : ‖f.eval a‖ < 1 :=
      PadicInt.not_isUnit_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hroot)
    have hd : ‖f.derivative.eval a‖ = 1 := PadicInt.isUnit_iff.mp hunit
    have h : ‖f.aeval a‖ < ‖f.derivative.aeval a‖ ^ 2 := by
      simpa [Polynomial.aeval_def, hd] using ha
    obtain ⟨z, hz, hzdist, _, _⟩ := hensels_lemma h
    refine ⟨z, ?_, (IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.not_isUnit_iff.mpr ?_)⟩
    · simpa [Polynomial.aeval_def, Polynomial.IsRoot] using hz
    · simpa [Polynomial.aeval_def, hd] using hzdist

private def testObjectTopology {C : Type*} [Category C] (T : C) :
    GrothendieckTopology C where
  sieves U := { S | ∀ g : T ⟶ U, S g }
  top_mem' _ _ := trivial
  pullback_stable' := by
    intro U V S f h g
    exact h (g ≫ f)
  transitive' := by
    intro U S hS R h g
    have hg : R (𝟙 T ≫ g) := h (hS g) (𝟙 T)
    simpa using hg

private abbrev fieldScheme (K : Type) [Field K] := Spec (CommRingCat.of K)

private abbrev identityObject (X : Scheme.{0}) : X.Etale :=
  Scheme.Etale.mk (𝟙 X)

private def identityTerminal (X : Scheme.{0}) : IsTerminal (identityObject X) :=
  IsTerminal.ofUniqueHom
    (fun U ↦ MorphismProperty.Over.homMk U.hom (Category.comp_id _))
    (fun U f ↦ MorphismProperty.Over.Hom.ext (by
      change f.left = U.hom
      have hf : f.left ≫ 𝟙 X = U.hom := MorphismProperty.Over.w f
      exact (Category.comp_id _).symm.trans hf))

private theorem fieldLifts {K : Type} [Field K] {U V : (fieldScheme K).Etale}
    (f : V ⟶ U) (g : identityObject (fieldScheme K) ⟶ U)
    (x : U.left) (a : U.left.residueField x ⟶ CommRingCat.of K)
    (ha : Spec.map a ≫ U.left.fromSpecResidueField x = g.left)
    (y : V.left) (hy : f.left y = x) [IsIso (f.left.residueFieldMap y)] :
    ∃ k : identityObject (fieldScheme K) ⟶ V, k ≫ f = g := by
  let b := inv (f.left.residueFieldMap y) ≫ (U.left.residueFieldCongr hy).hom ≫ a
  let j := Spec.map b ≫ V.left.fromSpecResidueField y
  have hj : j ≫ f.left = g.left := by
    simp only [j, Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    rw [← Spec.map_comp_assoc]
    simpa [b, Spec.map_comp] using ha
  have hf' : f.left ≫ U.hom = V.hom := MorphismProperty.Over.w f
  have hg' : g.left ≫ U.hom = (identityObject (fieldScheme K)).hom :=
    MorphismProperty.Over.w g
  have hk : j ≫ V.hom = (identityObject (fieldScheme K)).hom :=
    (congrArg (j ≫ ·) hf'.symm).trans
      ((Category.assoc j f.left U.hom).symm.trans ((congrArg (· ≫ U.hom) hj).trans hg'))
  let k : identityObject (fieldScheme K) ⟶ V := MorphismProperty.Over.homMk j hk
  exact ⟨k, MorphismProperty.Over.Hom.ext hj⟩

private theorem fieldTopologyLE (K : Type) [Field K] :
    nisnevichTopology (fieldScheme K) ≤ testObjectTopology (identityObject (fieldScheme K)) := by
  apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
  intro U R hR
  change ∀ x : U.left, ∃ (V : (fieldScheme K).Etale) (f : V ⟶ U),
    R f ∧ ∃ y : V.left, f.left y = x ∧ IsIso (f.left.residueFieldMap y) at hR
  intro g
  obtain ⟨⟨x, a⟩, ha⟩ := (Scheme.SpecToEquivOfField K U.left).symm.surjective g.left
  obtain ⟨V, f, hf, y, hy, hi⟩ := hR x
  obtain ⟨k, hk⟩ := fieldLifts f g x a ha y hy
  exact ⟨V, k, f, hf, hk⟩

private def fieldPoint (K : Type) [Field K] :
    (nisnevichTopology (fieldScheme K)).Point where
  fiber := coyoneda.obj (op (identityObject (fieldScheme K)))
  jointly_surjective R hR g :=
    ⟨identityObject (fieldScheme K), g, fieldTopologyLE K _ hR g, 𝟙 _, Category.id_comp g⟩

private def coeff : AddCommGrpCat.{1} := AddCommGrpCat.of (ULift.{1} ℤ)

private def witness (K : Type) [Field K] :
    Sheaf (nisnevichTopology (fieldScheme K)) AddCommGrpCat.{1} :=
  (fieldPoint K).skyscraperSheaf coeff

private theorem sectionsNonzero (K : Type) [Field K] :
    ¬ Subsingleton ((witness K).obj.obj (op (identityObject (fieldScheme K)))) := by
  let T := identityObject (fieldScheme K)
  letI : Unique (T ⟶ T) :=
    ⟨⟨𝟙 T⟩, fun g ↦ (identityTerminal _).hom_ext _ _⟩
  let e : (witness K).obj.obj (op T) ≅ coeff :=
    productUniqueIso (fun _ : T ⟶ T ↦ coeff)
  intro h
  letI := h
  exact not_subsingleton (ULift.{1} ℤ)
    (((forget AddCommGrpCat).mapIso e).toEquiv.symm.injective.subsingleton)

private def residuePointIso {X : Scheme.{0}} (x : X)
    (q : X ⟶ Spec (X.residueField x)) (hq : q ≫ X.fromSpecResidueField x = 𝟙 X) :
    Spec (X.residueField x) ≅ X where
  hom := X.fromSpecResidueField x
  inv := q
  hom_inv_id := by
    let m := X.fromSpecResidueField x
    haveI : Mono m := inferInstance
    apply (cancel_mono m).mp
    change (m ≫ q) ≫ m = 𝟙 _ ≫ m
    rw [Category.assoc, hq, Category.comp_id, Category.id_comp]
  inv_hom_id := hq

set_option maxHeartbeats 800000 in
private def residueIso (K : Type) [Field K] :
    Spec ((fieldScheme K).residueField (IsLocalRing.closedPoint K)) ≅ fieldScheme K := by
  let X := fieldScheme K
  let g : Spec (CommRingCat.of K) ⟶ X := 𝟙 X
  letI := Scheme.isLocalHom_stalkClosedPointTo' (R := K) g
  let q := Spec.map (Scheme.descResidueField (K := K) (Scheme.stalkClosedPointTo g))
  have hq := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X g
  exact residuePointIso (X := X) (g (IsLocalRing.closedPoint K)) q hq

private def stalkIso (K : Type) [Field K]
    (F : Sheaf (nisnevichTopology (fieldScheme K)) AddCommGrpCat.{1}) :
    stalk F (IsLocalRing.closedPoint K) ≅ F.obj.obj (op (identityObject (fieldScheme K))) := by
  let X := fieldScheme K
  let T := identityObject X
  let x : X := IsLocalRing.closedPoint K
  let G := Scheme.Etale.forget X
  let e : Over.mk (X.fromSpecResidueField x) ≅ G.obj T :=
    Over.isoMk (residueIso K) (by
      change X.fromSpecResidueField x ≫ 𝟙 X = X.fromSpecResidueField x
      exact Category.comp_id _)
  let t : (neighborhoods x).Elements := ⟨T, e.hom⟩
  let pointing (U : (neighborhoods x).Elements) :
      Over.mk (X.fromSpecResidueField x) ⟶ G.obj U.1 := U.2
  have ht : IsInitial t := IsInitial.ofUniqueHom
    (fun U ↦ CategoryOfElements.homMk t U (G.preimage (e.inv ≫ pointing U)) (by
      change e.hom ≫ G.map (G.preimage (e.inv ≫ pointing U)) = pointing U
      rw [Functor.map_preimage]
      exact e.hom_inv_id_assoc (pointing U)))
    (fun U f ↦ by
      apply CategoryOfElements.ext
      apply G.map_injective
      change G.map f.val = G.map (G.preimage (e.inv ≫ pointing U))
      rw [Functor.map_preimage]
      apply (cancel_epi e.hom).mp
      exact f.property.trans (e.hom_inv_id_assoc (pointing U)).symm)
  exact (colimit.isColimit _).coconePointUniqueUpToIso (colimitOfDiagramTerminal ht.op _)

end

end OMA.P_mo_108437

open AlgebraicGeometry CategoryTheory Limits Opposite OMA.S_mo_108437 OMA.P_mo_108437 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_108437.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R := ℤ_[2]
  letI : HenselianLocalRing R := padicHenselian 2
  let K := IsLocalRing.ResidueField R
  let X := fieldScheme K
  let η : X := IsLocalRing.closedPoint K
  let p : X ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  haveI : IsClosedImmersion p :=
    IsClosedImmersion.spec_of_surjective _ (IsLocalRing.residue_surjective (R := R))
  have hp : IsProper p := inferInstance
  have hη : IsGenericPoint η Set.univ := by
    rw [isGenericPoint_def, Set.eq_univ_of_forall (fun x : X ↦
      Set.mem_singleton_iff.mpr (Subsingleton.elim x η)), closure_univ]
  let F := witness K
  have hs := sectionsNonzero K
  have hsη : ¬ Subsingleton (stalk F η) := by
    intro hstalk
    letI := hstalk
    exact hs (((forget AddCommGrpCat).mapIso (stalkIso K F)).toEquiv.symm.injective.subsingleton)
  have hsx (x : X) (hx : x ≠ η) : Subsingleton (stalk F x) :=
    (hx (Subsingleton.elim x η)).elim
  haveI hz := h R X p hp η hη F hsη hsx 0
  exact hs ((Sheaf.H.equiv₀ F (identityTerminal X)).symm.injective.subsingleton)
