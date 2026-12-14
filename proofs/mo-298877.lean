import OMAStatements.S_mo_298877
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_298877

private theorem finiteWeyl {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] (P : RootPairing ι ℤ X Y)
    (hspan : ∀ x : X, ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ Submodule.span ℤ (Set.range P.root)) :
    Finite P.weylGroup := by
  apply Finite.of_injective P.weylGroupToPerm
  intro g h heq
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  ext x
  obtain ⟨a, ha, hx⟩ := hspan x
  have hroots : ∀ y ∈ Submodule.span ℤ (Set.range P.root), g • y = h • y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [P.weylGroup_apply_root, P.weylGroup_apply_root, heq]
    | zero => simp
    | add y z hy hz ihy ihz => rw [smul_add, smul_add, ihy, ihz]
    | smul c y hy ih => simp only [smul_comm g c y, smul_comm h c y, ih]
  change g • x = h • x
  apply smul_right_injective (M := X) ha
  simpa only [smul_comm g a x, smul_comm h a x] using hroots (a • x) hx

private theorem fixedCocharacters {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ Y] (P : RootPairing ι ℤ X Y)
    (hspan : ∀ x : X, ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ Submodule.span ℤ (Set.range P.root)) :
    Subsingleton (groupCohomology (cocharacters P) 0) := by
  have : Subsingleton (cocharacters P).ρ.invariants := by
    apply subsingleton_of_forall_eq 0
    intro v
    apply Subtype.ext
    let y : Y := v.1
    change y = 0
    apply P.flip.toPerfPair.injective
    ext x
    obtain ⟨a, ha, hx⟩ := hspan x
    have vanishes : ∀ i, P.toLinearMap (P.root i) y = 0 := by
      intro i
      have hv := (Representation.mem_invariants (cocharacters P).ρ v.1).1 v.2
        (RootPairing.weylGroup.ofIdx P i)⁻¹
      change (RootPairing.Equiv.coweightHom P (((RootPairing.weylGroup.ofIdx P i)⁻¹)⁻¹).1).unop
        y = v.1 at hv
      rw [inv_inv] at hv
      change RootPairing.Equiv.coweightEquiv P P (RootPairing.Equiv.reflection P i) y = y at hv
      rw [RootPairing.Equiv.reflection_coweightEquiv, RootPairing.coreflection_apply] at hv
      have ht : P.toLinearMap (P.root i) y • P.coroot i = 0 := by
        simpa only [RootPairing.root', sub_eq_self] using hv
      exact (smul_eq_zero.mp ht).resolve_right (by
        intro h
        have htwo := P.root_coroot_two i
        rw [h, map_zero] at htwo
        norm_num at htwo)
    have hmem : Submodule.span ℤ (Set.range P.root) ≤ LinearMap.ker (P.flip.toPerfPair y) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact vanishes i
    have ht := LinearMap.mem_ker.mp (hmem hx)
    rw [map_smul, smul_eq_zero] at ht
    simpa using ht.resolve_left ha
  exact Function.Injective.subsingleton
    (groupCohomology.H0Iso (cocharacters P)).toLinearEquiv.injective

/-- Multiplication by a natural number lifts to multiplication by the same number on a
projective resolution. -/
private theorem leftDerived_map_nsmul_id {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasProjectiveResolutions C]
    (F : C ⥤ D) [F.Additive] (X : C) (n r : ℕ) :
    (F.leftDerived n).map (r • 𝟙 X) = r • 𝟙 ((F.leftDerived n).obj X) := by
  let P : ProjectiveResolution X := projectiveResolution X
  let J := F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
    HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n
  have hw : (r • 𝟙 P.complex) ≫ P.π = P.π ≫ (ChainComplex.single₀ C).map (r • 𝟙 X) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    simp
  rw [F.leftDerived_map_eq n _ (r • 𝟙 P.complex) hw]
  change _ ≫ J.map (r • 𝟙 P.complex) ≫ _ = _
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  simp

private theorem nsmul_id_of_iso {X Y : ModuleCat.{0} ℤ} (i : X ≅ Y) (r : ℕ)
    (h : r • 𝟙 X = 0) : r • 𝟙 Y = 0 := by
  calc
    r • 𝟙 Y = i.inv ≫ (r • 𝟙 X) ≫ i.hom := by simp
    _ = 0 := by simp [h]

private theorem nsmul_eq_zero_of_nsmul_id {X : ModuleCat.{0} ℤ} (r : ℕ)
    (h : r • 𝟙 X = 0) (x : X) : r • x = 0 := by
  have hx := congrArg (fun f : X ⟶ X => f.hom x) h
  change (r • LinearMap.id : X →ₗ[ℤ] X) x = 0 at hx
  exact hx

/-- The norm and augmentation factor multiplication by the group order through
the projective regular representation. -/
private theorem card_nsmul_id_groupCohomology {G : Type} [Group G] [Finite G]
    (A : Rep ℤ G) (n : ℕ) :
    Nat.card G • 𝟙 (groupCohomology A (n + 1)) = 0 := by
  classical
  let _ := Fintype.ofFinite G
  let T := Rep.trivial ℤ G ℤ
  let R := Rep.leftRegular ℤ G
  let z : R := R.ρ.norm (MonoidAlgebra.single 1 1)
  let inclusion : T ⟶ R := Rep.ofHom
    (LinearMap.intertwiningMap_of_isIntertwiningMap T.ρ R.ρ (LinearMap.toSpanSingleton ℤ R z)
      (fun g (a : ℤ) => by
        change a • z = R.ρ g (a • z)
        rw [map_smul, Representation.self_norm_apply]))
  let augmentation : R ⟶ T := Rep.leftRegularHom T 1
  have hz : augmentation z = (Nat.card G : ℤ) := by
    change augmentation.hom (R.ρ.norm (MonoidAlgebra.single 1 1)) = _
    simp [Representation.norm, augmentation, R, T, Nat.card_eq_fintype_card]
  have hfactor : inclusion ≫ augmentation = Nat.card G • 𝟙 T := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    change augmentation.hom (a • z) = Nat.card G • a
    rw [map_smul, show augmentation.hom z = _ from hz]
    exact mul_comm _ _
  let F := ((@linearYoneda ℤ Int.instCommRing.toRing (Rep ℤ G) Rep.instCategory
    (Rep.instAbelian ℤ G).toPreadditive Rep.instLinear).obj A).rightOp
  let D := F.leftDerived (n + 1)
  have hprojective : IsZero (D.obj R) := F.isZero_leftDerived_obj_projective_succ n R
  have hmap : Nat.card G • 𝟙 (D.obj T) = 0 := by
    rw [← leftDerived_map_nsmul_id F T, ← hfactor, D.map_comp]
    rw [hprojective.eq_of_tgt (D.map inclusion) 0, zero_comp]
  have h := congrArg Quiver.Hom.unop hmap
  change Nat.card G • 𝟙 ((D.obj T).unop) = 0 at h
  let iso : groupCohomology A (n + 1) ≅ (D.obj T).unop := by
    simpa only [Ext, CategoryTheory.Functor.flip_obj_obj, CategoryTheory.Functor.leftOp_obj,
      Opposite.unop_op, D, T, F] using groupCohomologyIsoExt A (n + 1)
  exact nsmul_id_of_iso iso.symm (Nat.card G) h

/-- The homology is the part of the cokernel killed by the integer annihilating
the homology, provided the next term is torsion-free. -/
private noncomputable def shortComplexHomologyTorsion
    (S : ShortComplex (ModuleCat.{0} ℤ)) [IsAddTorsionFree S.X₃]
    (m : ℕ) (hm : m ≠ 0) (ht : m • 𝟙 S.homology = 0) :
    S.homology ≃+ AddSubgroup.torsionBy (cokernel S.f : ModuleCat ℤ) (m : ℤ) := by
  let g := cokernel.desc S.f S.g S.zero
  let iso := S.homologyIsoKernelDesc ≪≫ ModuleCat.kernelIsoKer g
  let e := ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapIso iso).addCommGroupIsoToAddEquiv
  have hker (x : (cokernel S.f : ModuleCat ℤ)) :
      x ∈ LinearMap.ker g.hom ↔ x ∈ AddSubgroup.torsionBy (cokernel S.f : ModuleCat ℤ) (m : ℤ) := by
    rw [LinearMap.mem_ker, AddSubgroup.torsionBy.nsmul_iff]
    constructor
    · intro hx
      have h := nsmul_eq_zero_of_nsmul_id m (nsmul_id_of_iso iso m ht)
        (⟨x, hx⟩ : LinearMap.ker g.hom)
      exact congrArg (fun y : LinearMap.ker g.hom => y.1) h
    · intro hx
      apply nsmul_right_injective hm
      change m • g.hom x = m • (0 : S.X₃)
      rw [← map_nsmul, hx, map_zero, nsmul_zero]
  exact e.trans
    { toFun := fun x => ⟨x.1, (hker x.1).1 x.2⟩
      invFun := fun x => ⟨x.1, (hker x.1).2 x.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }

set_option maxHeartbeats 800000 in
private noncomputable def groupCohomologyTorsionOfCokernel {G : Type} [Group G] [Finite G]
    (A : Rep ℤ G) [IsAddTorsionFree A] (n : ℕ) :
    groupCohomology A (n + 1) ≃+
      AddSubgroup.torsionBy (differentialCokernel A n) (Nat.card G : ℤ) := by
  let f := inhomogeneousCochains.d A n
  let g := inhomogeneousCochains.d A (n + 1)
  have hfg : f ≫ g = 0 := groupCohomology.inhomogeneousCochains.d_comp_d n A
  let S := ShortComplex.mk f g hfg
  let K := groupCohomology.inhomogeneousCochains A
  let iS : K.sc' n (n + 1) (n + 2) ≅ S :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        change 𝟙 _ ≫ f = K.d n (n + 1) ≫ 𝟙 _
        rw [Category.comp_id, Category.id_comp]
        exact (groupCohomology.inhomogeneousCochains.d_def (A := A) (n := n)).symm)
      (by
        change 𝟙 _ ≫ g = K.d (n + 1) (n + 2) ≫ 𝟙 _
        rw [Category.comp_id, Category.id_comp]
        exact (groupCohomology.inhomogeneousCochains.d_def (A := A) (n := n + 1)).symm)
  let iso : groupCohomology A (n + 1) ≅ S.homology :=
    (ShortComplex.homologyFunctor (ModuleCat ℤ)).mapIso
      (K.isoSc' n (n + 1) (n + 2) (by simp) (by simp) ≪≫ iS)
  have hfree : IsAddTorsionFree S.X₃ := by
    change IsAddTorsionFree ((Fin (n + 2) → G) → A)
    constructor
    intro m hm x y hxy
    funext a
    exact nsmul_right_injective hm (congrFun hxy a)
  have hm : Nat.card G ≠ 0 := (Nat.card_pos (α := G)).ne'
  have ht := nsmul_id_of_iso iso (Nat.card G) (card_nsmul_id_groupCohomology A n)
  let e := ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapIso iso).addCommGroupIsoToAddEquiv
  exact e.trans (@shortComplexHomologyTorsion S hfree _ hm ht)

end OMA.S_mo_298877

open OMA.S_mo_298877

theorem OMA.solution : type_of% @OMA.S_mo_298877.main := by
  intro ι X Y hι hX hY hXFree hXFinite hYFree hYFinite P hspan
  let _ : Finite P.weylGroup := finiteWeyl P hspan
  have : IsAddTorsionFree (cocharacters P) :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp (inferInstance : Module.IsTorsionFree ℤ Y)
  exact ⟨inferInstance, fixedCocharacters P hspan, fun n =>
    ⟨groupCohomologyTorsionOfCokernel (cocharacters P) n⟩⟩
