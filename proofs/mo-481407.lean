import OMAStatements.S_mo_481407

/- Crux (preservation of projective covers).
For every algebraically closed field k, every k-linear rigid abelian monoidal category C with
bilinear tensor product satisfying FusionConditions k C, every algebra
object A in C, every X in C, every pair of right A-modules P and M, and
every epimorphism p : P ⟶ M with P projective such that for every right
A-module T and every f : T ⟶ P, f ≫ p epic implies f epic, the induced
morphism X ⊗ p : X ⊗ P ⟶ X ⊗ M has the same property: its source is
projective, it is epic, and for every right A-module T and every
g : T ⟶ X ⊗ P, g ≫ (X ⊗ p) epic implies g epic.
-/

namespace OMA.Mo481407
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite
open CategoryTheory.Category
open OMA.S_mo_481407
open scoped MonObj ModObj

universe u v w

section Monad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (A : C) [MonObj A]

private abbrev tensorMonad : CategoryTheory.Monad C where
  toFunctor := tensorRight A
  «η» :=
    { app := fun X => (ρ_ X).inv ≫ X ◁ η[A]
      naturality := by
        intro X Y f
        change f ≫ (ρ_ Y).inv ≫ Y ◁ η[A] = ((ρ_ X).inv ≫ X ◁ η[A]) ≫ f ▷ A
        rw [rightUnitor_inv_naturality_assoc, assoc, whisker_exchange] }
  «μ» :=
    { app := fun X => (α_ X A A).hom ≫ X ◁ μ[A]
      naturality := by
        intro X Y f
        change (f ▷ A) ▷ A ≫ (α_ Y A A).hom ≫ Y ◁ μ[A] =
          ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ f ▷ A
        rw [associator_naturality_left_assoc, assoc, whisker_exchange] }
  assoc X := by
    change ((α_ X A A).hom ≫ X ◁ μ[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
      ((α_ (X ⊗ A) A A).hom ≫ (X ⊗ A) ◁ μ[A]) ≫ (α_ X A A).hom ≫ X ◁ μ[A]
    rw [comp_whiskerRight_assoc, assoc, associator_naturality_middle_assoc,
      associator_naturality_right_assoc, ← pentagon_assoc]
    simp only [← whiskerLeft_comp, MonObj.mul_assoc]
  left_unit X := by
    change ((ρ_ (X ⊗ A)).inv ≫ (X ⊗ A) ◁ η[A]) ≫
      (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 _
    rw [assoc, associator_naturality_right_assoc, rightUnitor_tensor_inv, assoc, Iso.inv_hom_id_assoc]
    simp [← whiskerLeft_comp]
  right_unit X := by
    change ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 _
    rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← whiskerLeft_comp, MonObj.one_mul]
    simp

private def toAlgebra : RightModule A ⥤ (tensorMonad A).Algebra where
  obj M :=
    { A := M.X.unmop
      a := (ModObj.smul (M := mop A) (X := M.X)).unmop
      unit := by
        change ((ρ_ M.X.unmop).inv ≫ M.X.unmop ◁ η[A]) ≫ _ = _
        have h := congrArg Quiver.Hom.unmop (ModObj.one_smul_self (mop A) M.X)
        change M.X.unmop ◁ η[A] ≫ _ = (ρ_ M.X.unmop).hom at h
        calc
          _ = (ρ_ M.X.unmop).inv ≫ (M.X.unmop ◁ η[A] ≫ (γ[mop A, M.X]).unmop) := assoc _ _ _
          _ = _ := (congrArg ((ρ_ M.X.unmop).inv ≫ ·) h).trans (Iso.inv_hom_id _)
      assoc := by
        have h := congrArg Quiver.Hom.unmop (ModObj.mul_smul_self_flip (M := mop A) (X := M.X))
        change _ ▷ A ≫ _ = (α_ M.X.unmop A A).hom ≫ M.X.unmop ◁ μ[A] ≫ _ at h
        exact (assoc _ _ _).trans h.symm }
  map f :=
    { f := f.hom.unmop
      h := (congrArg Quiver.Hom.unmop (IsModHom.smul_hom (A := mop A) (f := f.hom))).symm }

private def toRightModule : (tensorMonad A).Algebra ⥤ RightModule A where
  obj M :=
    { X := mop M.A
      mod :=
        { smul := M.a.mop
          one_smul := by
            apply Quiver.Hom.unmop_inj
            change M.A ◁ η[A] ≫ M.a = (ρ_ M.A).hom
            have h := M.unit
            change ((ρ_ M.A).inv ≫ M.A ◁ η[A]) ≫ M.a = 𝟙 _ at h
            rw [assoc, Iso.inv_comp_eq] at h
            simpa using h
          mul_smul := by
            apply Quiver.Hom.unmop_inj
            change M.A ◁ μ[A] ≫ M.a = (α_ M.A A A).inv ≫ M.a ▷ A ≫ M.a
            have h := M.assoc
            change ((α_ M.A A A).hom ≫ M.A ◁ μ[A]) ≫ M.a = M.a ▷ A ≫ M.a at h
            calc
              _ = (α_ M.A A A).inv ≫ ((α_ M.A A A).hom ≫ M.A ◁ μ[A]) ≫ M.a := by
                rw [← assoc, ← assoc, Iso.inv_hom_id, id_comp]
              _ = _ := congrArg ((α_ M.A A A).inv ≫ ·) h } }
  map f := Mod.Hom.mk' f.f.mop (Quiver.Hom.unmop_inj f.h.symm)

private def moduleEquiv : RightModule A ≌ (tensorMonad A).Algebra where
  functor := toAlgebra A
  inverse := toRightModule A
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    apply Mod.hom_ext
    change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom
    simp)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    apply CategoryTheory.Monad.Algebra.Hom.ext
    change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f
    simp)
  functor_unitIso_comp X := by
    change (toAlgebra A).map (𝟙 X) ≫ 𝟙 _ = 𝟙 _
    simp

private abbrev forgetR : RightModule A ⥤ C :=
  (moduleEquiv A).functor ⋙ (tensorMonad A).forget

private abbrev freeR : C ⥤ RightModule A :=
  (tensorMonad A).free ⋙ (moduleEquiv A).inverse

private def freeAdj : freeR A ⊣ forgetR A :=
  (tensorMonad A).adj.comp (moduleEquiv A).symm.toAdjunction

private def regularIso : (freeR A).obj (𝟙_ C) ≅ regularRightModule A := by
  apply (moduleEquiv A).fullyFaithfulFunctor.preimageIso
  refine CategoryTheory.Monad.Algebra.isoMk (λ_ A) ?_
  change (λ_ A).hom ▷ A ≫ μ[A] =
    ((α_ (𝟙_ C) A A).hom ≫ (𝟙_ C) ◁ μ[A]) ≫ (λ_ A).hom
  rw [assoc, leftUnitor_naturality, ← leftUnitor_whiskerRight_assoc]

section Additive

variable [Preadditive C] [MonoidalPreadditive C]

private abbrev action (M : RightModule A) : M.X.unmop ⊗ A ⟶ M.X.unmop :=
  (γ[mop A, M.X]).unmop

private def linearHomSet (M N : RightModule A) : AddSubgroup (M.X.unmop ⟶ N.X.unmop) where
  carrier := {f | f ▷ A ≫ action A N = action A M ≫ f}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change f ▷ A ≫ action A N = action A M ≫ f at hf
    change g ▷ A ≫ action A N = action A M ≫ g at hg
    change (f + g) ▷ A ≫ action A N = action A M ≫ (f + g)
    simp [hf, hg]
  neg_mem' {f} hf := by
    change f ▷ A ≫ action A N = action A M ≫ f at hf
    change (-f) ▷ A ≫ action A N = action A M ≫ (-f)
    rw [show (-f) ▷ A = -(f ▷ A) from (tensorRight A).map_neg]
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, hf]

private def rightHomEquiv (M N : RightModule A) : (M ⟶ N) ≃ linearHomSet A M N where
  toFun f := ⟨f.hom.unmop, (congrArg Quiver.Hom.unmop (IsModHom.smul_hom (A := mop A) (f := f.hom))).symm⟩
  invFun f := Mod.Hom.mk' f.val.mop (Quiver.Hom.unmop_inj f.property.symm)
  left_inv f := Mod.hom_ext _ _ rfl
  right_inv := fun _ => Subtype.ext rfl

private instance rightPreadditive : Preadditive (RightModule A) where
  homGroup M N := (rightHomEquiv A M N).addCommGroup
  add_comp M N P f g h := (forgetR A).map_injective (by
    change (f.hom.unmop + g.hom.unmop) ≫ h.hom.unmop =
      f.hom.unmop ≫ h.hom.unmop + g.hom.unmop ≫ h.hom.unmop
    simp)
  comp_add M N P f g h := (forgetR A).map_injective (by
    change f.hom.unmop ≫ (g.hom.unmop + h.hom.unmop) =
      f.hom.unmop ≫ g.hom.unmop + f.hom.unmop ≫ h.hom.unmop
    simp)

private instance forgetRAdditive : (forgetR A).Additive where
  map_add := by intros; rfl

end Additive

section Abelian

variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C]

private instance tensorMonadLeftAdjoint : ((tensorMonad A : CategoryTheory.Monad C) : C ⥤ C).IsLeftAdjoint :=
  ⟨_, ⟨tensorRightAdjunction A (HasRightDual.rightDual (X := A))⟩⟩

private instance forgetRFiniteLimits : PreservesFiniteLimits (forgetR A) where
  preservesFiniteLimits J := by
    intro _ _
    letI : HasLimitsOfShape J (tensorMonad A).Algebra :=
      hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (tensorMonad A).forget
    infer_instance

private instance forgetRFiniteColimits : PreservesFiniteColimits (forgetR A) where
  preservesFiniteColimits J := by
    intro _ _
    letI : HasColimitsOfShape J (tensorMonad A).Algebra :=
      hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (tensorMonad A).forget
    infer_instance

private instance rightFiniteLimits : HasFiniteLimits (RightModule A) where
  out J := by
    intro _ _
    letI : HasLimitsOfShape J (tensorMonad A).Algebra :=
      hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (tensorMonad A).forget
    exact Adjunction.hasLimitsOfShape_of_equivalence (moduleEquiv A).functor

private instance rightFiniteColimits : HasFiniteColimits (RightModule A) where
  out J := by
    intro _ _
    letI : HasColimitsOfShape J (tensorMonad A).Algebra :=
      hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (tensorMonad A).forget
    exact Adjunction.hasColimitsOfShape_of_equivalence (moduleEquiv A).functor

private noncomputable instance rightAbelian : Abelian (RightModule A) := by
  letI cmp : ∀ {X Y : RightModule A} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    let e := Abelian.PreservesCoimageImageComparison.iso (forgetR A) f
    have : IsIso ((forgetR A).map (Abelian.coimageImageComparison f)) :=
      (Arrow.isIso_iff_isIso_of_isIso e.hom).2 inferInstance
    exact isIso_of_reflects_iso _ (forgetR A)
  exact @Abelian.ofCoimageImageComparisonIsIso (RightModule A) _ _ _ _ cmp _

end Abelian

section TensorAction

variable {A} 

private def moduleHom {M N : RightModule A} (f : (forgetR A).obj M ⟶ (forgetR A).obj N)
    (hf : f ▷ A ≫ action A N = action A M ≫ f) : M ⟶ N :=
  Mod.Hom.mk' f.mop (Quiver.Hom.unmop_inj hf.symm)

private def moduleIso {M N : RightModule A} (e : (forgetR A).obj M ≅ (forgetR A).obj N)
    (he : e.hom ▷ A ≫ action A N = action A M ≫ e.hom) : M ≅ N :=
  { hom := moduleHom e.hom he
    inv := moduleHom e.inv ((CategoryTheory.Monad.Algebra.isoMk e he).inv.h)
    hom_inv_id := (forgetR A).map_injective e.hom_inv_id
    inv_hom_id := (forgetR A).map_injective e.inv_hom_id }

private theorem action_natural {M N : RightModule A} (f : M ⟶ N) :
    (forgetR A).map f ▷ A ≫ action A N = action A M ≫ (forgetR A).map f :=
  ((moduleEquiv A).functor.map f).h

private def tensorActionObj (X : C) (M : RightModule A) : RightModule A :=
  (toRightModule A).obj
    { A := X ⊗ M.X.unmop
      a := (α_ X M.X.unmop A).hom ≫ X ◁ action A M
      unit := by
        let Y := M.X.unmop
        change ((ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ η[A]) ≫ (α_ X Y A).hom ≫ X ◁ action A M = 𝟙 _
        rw [assoc, associator_naturality_right_assoc, ← whiskerLeft_rightUnitor_inv_assoc,
          ← whiskerLeft_comp, ← whiskerLeft_comp]
        have h := ((toAlgebra A).obj M).unit
        change ((ρ_ Y).inv ≫ Y ◁ η[A]) ≫ action A M = 𝟙 Y at h
        exact (congrArg (X ◁ ·) ((assoc _ _ _).symm.trans h)).trans (whiskerLeft_id _ _)
      assoc := by
        let Y := M.X.unmop
        change ((α_ (X ⊗ Y) A A).hom ≫ (X ⊗ Y) ◁ μ[A]) ≫ (α_ X Y A).hom ≫
            X ◁ action A M =
          ((α_ X Y A).hom ≫ X ◁ action A M) ▷ A ≫ (α_ X Y A).hom ≫ X ◁ action A M
        rw [assoc, associator_naturality_right_assoc, ← pentagon_assoc,
          comp_whiskerRight_assoc, associator_naturality_middle_assoc]
        simp only [← whiskerLeft_comp]
        exact congrArg (fun f => (α_ X Y A).hom ▷ A ≫ (α_ X (Y ⊗ A) A).hom ≫ X ◁ f)
          ((Category.assoc _ _ _).symm.trans ((toAlgebra A).obj M).assoc) }

private def tensorAction (X : C) : RightModule A ⥤ RightModule A where
  obj := tensorActionObj X
  map {M N} f := moduleHom (X ◁ (forgetR A).map f) (by
    change (X ◁ (forgetR A).map f) ▷ A ≫ (α_ X _ A).hom ≫ X ◁ action A N =
      ((α_ X _ A).hom ≫ X ◁ action A M) ≫ X ◁ (forgetR A).map f
    let g : M.X.unmop ⟶ N.X.unmop := (forgetR A).map f
    change (X ◁ g) ▷ A ≫ (α_ X N.X.unmop A).hom ≫ X ◁ action A N = _
    change _ = ((α_ X M.X.unmop A).hom ≫ X ◁ action A M) ≫ X ◁ g
    rw [associator_naturality_middle_assoc, assoc, ← whiskerLeft_comp, ← whiskerLeft_comp]
    exact congrArg (fun h => (α_ X M.X.unmop A).hom ≫ X ◁ h) (action_natural f))
  map_id M := (forgetR A).map_injective (whiskerLeft_id _ _)
  map_comp f g := (forgetR A).map_injective (whiskerLeft_comp _ _ _)

private def tensorOnModule (M : RightModule A) : C ⥤ RightModule A where
  obj X := tensorActionObj X M
  map {X Y} f := moduleHom (f ▷ M.X.unmop) (by
    change (f ▷ M.X.unmop) ▷ A ≫ (α_ Y _ A).hom ≫ Y ◁ action A M =
      ((α_ X _ A).hom ≫ X ◁ action A M) ≫ f ▷ M.X.unmop
    rw [associator_naturality_left_assoc, assoc, whisker_exchange])
  map_id X := (forgetR A).map_injective (id_whiskerRight _ _)
  map_comp f g := (forgetR A).map_injective (comp_whiskerRight _ _ _)

private def tensorActionUnit (M : RightModule A) : (tensorAction (A := A) (𝟙_ C)).obj M ≅ M :=
  moduleIso (λ_ M.X.unmop) (by
    change (λ_ M.X.unmop).hom ▷ A ≫ action A M =
      ((α_ (𝟙_ C) _ A).hom ≫ (𝟙_ C) ◁ action A M) ≫ (λ_ M.X.unmop).hom
    rw [leftUnitor_whiskerRight_assoc, assoc, leftUnitor_naturality])

private def tensorActionAssoc (X Y : C) (M : RightModule A) :
    (tensorAction (A := A) (X ⊗ Y)).obj M ≅
      (tensorAction X).obj ((tensorAction Y).obj M) :=
  moduleIso (α_ X Y M.X.unmop) (by
    change (α_ X Y M.X.unmop).hom ▷ A ≫ (α_ X (Y ⊗ M.X.unmop) A).hom ≫
      X ◁ ((α_ Y M.X.unmop A).hom ≫ Y ◁ action A M) =
      ((α_ (X ⊗ Y) M.X.unmop A).hom ≫ (X ⊗ Y) ◁ action A M) ≫ (α_ X Y M.X.unmop).hom
    rw [whiskerLeft_comp, pentagon_assoc, assoc, associator_naturality_right])

private def tensorActionFree (X : C) :
    (tensorAction (A := A) X).obj (regularRightModule A) ≅ (freeR A).obj X :=
  moduleIso (Iso.refl _) (by
    change 𝟙 _ ▷ A ≫ ((α_ X A A).hom ≫ X ◁ μ[A]) = ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ 𝟙 _
    simp)

private theorem forget_tensorAction_map (X : C) {M N : RightModule A} (f : M ⟶ N) :
    (forgetR A).map ((tensorAction X).map f) = X ◁ (forgetR A).map f := rfl

private theorem forget_tensorOnModule_map (M : RightModule A) {X Y : C} (f : X ⟶ Y) :
    (forgetR A).map ((tensorOnModule M).map f) = f ▷ M.X.unmop := rfl

private theorem forget_tensorActionUnit_hom (M : RightModule A) :
    (forgetR A).map (tensorActionUnit M).hom = (λ_ M.X.unmop).hom := rfl

private theorem forget_tensorActionUnit_inv (M : RightModule A) :
    (forgetR A).map (tensorActionUnit M).inv = (λ_ M.X.unmop).inv := rfl

private theorem forget_tensorActionAssoc_hom (X Y : C) (M : RightModule A) :
    (forgetR A).map (tensorActionAssoc X Y M).hom = (α_ X Y M.X.unmop).hom := rfl

private theorem forget_tensorActionAssoc_inv (X Y : C) (M : RightModule A) :
    (forgetR A).map (tensorActionAssoc X Y M).inv = (α_ X Y M.X.unmop).inv := rfl

private def tensorActionHomEquiv (Y Z : C) [ExactPairing Y Z] (M N : RightModule A) :
    ((tensorAction Z).obj M ⟶ N) ≃ (M ⟶ (tensorAction Y).obj N) where
  toFun f := (tensorActionUnit M).inv ≫ (tensorOnModule M).map (ExactPairing.coevaluation Y Z) ≫
    (tensorActionAssoc Y Z M).hom ≫ (tensorAction Y).map f
  invFun f := (tensorAction Z).map f ≫ (tensorActionAssoc Z Y N).inv ≫
    (tensorOnModule N).map (ExactPairing.evaluation Y Z) ≫ (tensorActionUnit N).hom
  left_inv f := (forgetR A).map_injective
    ((tensorLeftHomEquiv M.X.unmop Y Z N.X.unmop).left_inv ((forgetR A).map f))
  right_inv f := (forgetR A).map_injective
    ((tensorLeftHomEquiv M.X.unmop Y Z N.X.unmop).right_inv ((forgetR A).map f))

private def tensorActionAdj (Y Z : C) [ExactPairing Y Z] :
    tensorAction (A := A) Z ⊣ tensorAction Y :=
  Adjunction.mkOfHomEquiv
    { homEquiv := tensorActionHomEquiv Y Z
      homEquiv_naturality_left_symm := by
        intro M M' N f g
        simp only [tensorActionHomEquiv, Equiv.symm_mk, Equiv.coe_fn_mk, Functor.map_comp, assoc]
      homEquiv_naturality_right := by
        intro M N N' f g
        apply (forgetR A).map_injective
        change (λ_ M.X.unmop).inv ≫ (ExactPairing.coevaluation Y Z) ▷ M.X.unmop ≫
          (α_ Y Z M.X.unmop).hom ≫ Y ◁ ((forgetR A).map f ≫ (forgetR A).map g) =
          ((λ_ M.X.unmop).inv ≫ (ExactPairing.coevaluation Y Z) ▷ M.X.unmop ≫
          (α_ Y Z M.X.unmop).hom ≫ Y ◁ (forgetR A).map f) ≫ Y ◁ (forgetR A).map g
        let f' : Z ⊗ M.X.unmop ⟶ N.X.unmop := (forgetR A).map f
        let g' : N.X.unmop ⟶ N'.X.unmop := (forgetR A).map g
        change _ ≫ _ ≫ _ ≫ Y ◁ (f' ≫ g') = (_ ≫ _ ≫ _ ≫ Y ◁ f') ≫ Y ◁ g'
        rw [whiskerLeft_comp]
        simp only [assoc] }

private instance tensorActionLeftAdjoint [RigidCategory C] (X : C) :
    (tensorAction (A := A) X).IsLeftAdjoint :=
  ⟨_, ⟨tensorActionAdj (HasLeftDual.leftDual (Y := X)) X⟩⟩

private instance tensorActionRightAdjoint [RigidCategory C] (X : C) :
    (tensorAction (A := A) X).IsRightAdjoint :=
  ⟨_, ⟨tensorActionAdj X (HasRightDual.rightDual (X := X))⟩⟩

private theorem tensorAction_map_zero [Preadditive C] [MonoidalPreadditive C]
    (X : C) {M N : RightModule A} : (tensorAction X).map (0 : M ⟶ N) = 0 := by
  apply (forgetR A).map_injective
  change X ◁ (0 : M.X.unmop ⟶ N.X.unmop) = 0
  simp

private instance tensorActionAdditive [Abelian C] [MonoidalPreadditive C] (X : C) :
    (tensorAction (A := A) X).Additive where
  map_add := by
    intro M N f g
    apply (forgetR A).map_injective
    let f' : M.X.unmop ⟶ N.X.unmop := (forgetR A).map f
    let g' : M.X.unmop ⟶ N.X.unmop := (forgetR A).map g
    change X ◁ (f' + g') = X ◁ f' + X ◁ g'
    exact (tensorLeft X).map_add

private instance tensorOnModuleAdditive [Abelian C] [MonoidalPreadditive C] (M : RightModule A) :
    (tensorOnModule M).Additive where
  map_add := by
    intro X Y f g
    apply (forgetR A).map_injective
    change (f + g) ▷ M.X.unmop = f ▷ M.X.unmop + g ▷ M.X.unmop
    simp

end TensorAction

end Monad

section Matrix

private theorem commute_of_nonneg_commutator {I : Type*} [Fintype I] [DecidableEq I]
    (N T : Matrix I I ℤ) (hN : ∀ i j, 0 < N i j)
    (h : ∀ i j, (T * N) i j ≤ (N * T) i j) : N * T = T * N := by
  let D := N * T - T * N
  have hD : ∀ i j, 0 ≤ D i j := fun i j => sub_nonneg.mpr (h i j)
  have ht : Matrix.trace (D * N) = 0 := by
    dsimp [D]
    rw [sub_mul, Matrix.trace_sub, Matrix.mul_assoc N T N, Matrix.trace_mul_comm N (T * N), sub_self]
  have hs : (∑ i, ∑ j, D i j * N j i) = 0 := by
    simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply] using ht
  ext i j
  have hd : D i j * N j i ≤ 0 := by
    rw [← hs]
    calc
      _ ≤ ∑ a, D i a * N a i :=
        Finset.single_le_sum (fun a _ => mul_nonneg (hD i a) (hN a i).le) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum
        (fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hD a b) (hN b a).le)
        (Finset.mem_univ i)
  have he : D i j = 0 := by
    exact le_antisymm (nonpos_of_mul_nonpos_left hd (hN j i)) (hD i j)
  exact sub_eq_zero.mp he

end Matrix

end OMA.Mo481407


namespace OMA.Mo481407
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category OMA.S_mo_481407
open scoped BigOperators
universe u v w

section General

variable {D : Type u} [Category.{v} D] [Abelian D]

private theorem projective_bicone {I : Type*} {S : I → D} {B : Bicone S} (hB : B.IsBilimit)
    (hS : ∀ j, Projective (S j)) : Projective B.pt where
  factors f e _ := by
    letI : ∀ j, Projective (S j) := hS
    refine ⟨hB.isColimit.desc (Cofan.mk _ fun j => Projective.factorThru (B.ι j ≫ f) e), ?_⟩
    apply hB.isColimit.hom_ext
    intro j
    have h := hB.isColimit.fac (Cofan.mk _ fun j => Projective.factorThru (B.ι j ≫ f) e) j
    change B.ι j.as ≫ _ = Projective.factorThru (B.ι j.as ≫ f) e at h
    change B.ι j.as ≫ _ = B.ι j.as ≫ f
    exact (assoc _ _ _).symm.trans ((congrArg (· ≫ e) h).trans (Projective.factorThru_comp _ _))

private theorem semisimple_to_projective (h : ∀ X : D, SemisimpleObject X) (X : D) :
    Projective X := by
  classical
  have hs (S : D) [Simple S] : Projective S := by
    constructor
    intro Y E f e he
    by_cases hf : f = 0
    · exact ⟨0, by simp [hf]⟩
    haveI : Epi (pullback.snd e f) := inferInstance
    obtain ⟨n, T, hT, B, ⟨hB⟩, ⟨i⟩⟩ := h (pullback e f)
    letI : ∀ j, Simple (T j) := hT
    let q : B.pt ⟶ S := i.inv ≫ pullback.snd e f
    haveI : Epi q := epi_comp _ _
    have hn : ∃ j, B.ι j ≫ q ≠ 0 := by
      by_contra! hc
      have hq : q = 0 := hB.isColimit.hom_ext (by
        intro j
        exact (hc j.as).trans (by simp))
      have hid : 𝟙 S = 0 := (cancel_epi q).mp (by simp [hq])
      exact id_nonzero S hid
    obtain ⟨j, hj⟩ := hn
    haveI : IsIso (B.ι j ≫ q) := by
      haveI := mono_of_nonzero_from_simple hj
      haveI := epi_of_nonzero_to_simple hj
      exact isIso_of_mono_of_epi _
    refine ⟨inv (B.ι j ≫ q) ≫ B.ι j ≫ i.inv ≫ pullback.fst e f, ?_⟩
    rw [assoc, assoc, assoc, pullback.condition]
    have hsec : inv (B.ι j ≫ q) ≫ B.ι j ≫ q = 𝟙 S := IsIso.inv_hom_id _
    simpa only [q, assoc, id_comp] using congrArg (· ≫ f) hsec
  obtain ⟨n, S, hS, B, ⟨hB⟩, ⟨i⟩⟩ := h X
  exact Projective.of_iso i.symm (projective_bicone hB (fun j => @hs (S j) (hS j)))

private def IsProjectiveCover {P M : D} (p : P ⟶ M) : Prop :=
  Projective P ∧ Epi p ∧ ∀ (T : D) (f : T ⟶ P), Epi (f ≫ p) → Epi f

private theorem cover_of_fixed_endo {P M : D} (p : P ⟶ M) [Projective P] [Epi p]
    (h : ∀ e : P ⟶ P, e ≫ p = p → IsIso e) : IsProjectiveCover p := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro T f hf
  letI : Epi (f ≫ p) := hf
  let e := Projective.factorThru p (f ≫ p)
  haveI : IsIso (e ≫ f) := h _ (by simp [e, assoc])
  exact epi_of_epi e f

private theorem cover_fixed_endo {P M : D} {p : P ⟶ M} (hp : IsProjectiveCover p)
    (e : P ⟶ P) (he : e ≫ p = p) : IsIso e := by
  haveI : Projective P := hp.1
  haveI : Epi (e ≫ p) := by rw [he]; exact hp.2.1
  haveI : Epi e := hp.2.2 _ _ inferInstance
  let s := Projective.factorThru (𝟙 P) e
  haveI : Epi (s ≫ p) := by
    rw [← he, ← assoc, show s ≫ e = 𝟙 P from Projective.factorThru_comp _ _, id_comp]
    exact hp.2.1
  haveI : Epi s := hp.2.2 _ _ inferInstance
  exact ⟨⟨s, (cancel_epi s).mp (by simp [s, ← assoc]), Projective.factorThru_comp _ _⟩⟩

private theorem cover_congr {P Q M N : D} {p : P ⟶ M} {q : Q ⟶ N}
    (hp : IsProjectiveCover p) (e : P ≅ Q) (i : M ≅ N)
    (h : e.hom ≫ q = p ≫ i.hom) : IsProjectiveCover q := by
  haveI : Epi p := hp.2.1
  haveI : Epi (e.hom ≫ q) := h.symm ▸ epi_comp p i.hom
  refine ⟨Projective.of_iso e hp.1, epi_of_epi e.hom q, ?_⟩
  intro T f hf
  have hd : f ≫ e.inv ≫ p = (f ≫ q) ≫ i.inv := by
    apply (cancel_mono i.hom).mp
    simp only [assoc, Iso.inv_hom_id, comp_id]
    rw [← h, Iso.inv_hom_id_assoc]
  haveI : Epi (f ≫ q) := hf
  haveI : Epi ((f ≫ e.inv) ≫ p) := by rw [assoc, hd]; infer_instance
  haveI : Epi (f ≫ e.inv) := hp.2.2 _ _ inferInstance
  haveI : Epi ((f ≫ e.inv) ≫ e.hom) := inferInstance
  simpa using (inferInstance : Epi ((f ≫ e.inv) ≫ e.hom))

private theorem cover_codomain {P M N : D} {p : P ⟶ M}
    (hp : IsProjectiveCover p) (e : M ≅ N) : IsProjectiveCover (p ≫ e.hom) :=
  cover_congr hp (Iso.refl _) e (by simp)

private theorem projective_of_retract {P Q : D} (i : P ⟶ Q) (r : Q ⟶ P)
    (h : i ≫ r = 𝟙 P) [Projective Q] : Projective P where
  factors f e _ := ⟨i ≫ Projective.factorThru (r ≫ f) e, by rw [assoc, Projective.factorThru_comp, ← assoc, h, id_comp]⟩

private theorem cover_comparison {P Q M : D} {p : P ⟶ M} (hp : IsProjectiveCover p)
    (q : Q ⟶ M) [Epi q] [Projective Q] :
    ∃ (i : P ⟶ Q) (r : Q ⟶ P), i ≫ q = p ∧ r ≫ p = q ∧ i ≫ r = 𝟙 P := by
  haveI : Projective P := hp.1
  haveI : Epi p := hp.2.1
  let i := Projective.factorThru p q
  let r := Projective.factorThru q p
  have hi : i ≫ q = p := Projective.factorThru_comp _ _
  have hr : r ≫ p = q := Projective.factorThru_comp _ _
  haveI : IsIso (i ≫ r) := cover_fixed_endo hp _ (by simp [assoc, hr, hi])
  refine ⟨inv (i ≫ r) ≫ i, r, ?_, hr, ?_⟩
  · rw [assoc, hi, ← cancel_epi (i ≫ r), IsIso.hom_inv_id_assoc, assoc, hr, hi]
  · rw [assoc, IsIso.inv_hom_id]

private theorem kill_to_projective_simple {P M S T : D} {p : P ⟶ M}
    (hp : IsProjectiveCover p) (f : P ⟶ S) [Projective S] [Simple S]
    (j : T ⟶ P) (hj : j ≫ p = 0) : j ≫ f = 0 := by
  by_contra h
  haveI : Epi (j ≫ f) := epi_of_nonzero_to_simple h
  let s : S ⟶ T := Projective.factorThru (𝟙 S) (j ≫ f)
  have hs : s ≫ j ≫ f = 𝟙 S := Projective.factorThru_comp _ _
  let e : P ⟶ P := 𝟙 P - f ≫ s ≫ j
  have he : e ≫ p = p := by simp [e, hj, assoc]
  haveI : Epi (e ≫ p) := by rw [he]; exact hp.2.1
  haveI : Epi e := hp.2.2 _ _ inferInstance
  have hz : e ≫ f = 0 := by simp [e, assoc, hs]
  exact h (by rw [zero_of_epi_comp e hz, comp_zero])

private theorem kill_to_semisimple_projective {P M Z T : D} {p : P ⟶ M}
    (hp : IsProjectiveCover p) (f : P ⟶ Z) [Projective Z]
    (hZ : SemisimpleObject Z) (j : T ⟶ P) (hj : j ≫ p = 0) : j ≫ f = 0 := by
  obtain ⟨n, S, hS, B, ⟨hB⟩, ⟨e⟩⟩ := hZ
  rw [← cancel_mono e.hom, zero_comp, assoc]
  apply hB.isLimit.hom_ext
  intro t
  letI : Simple (S t.as) := hS _
  haveI : Projective (S t.as) := projective_of_retract (B.ι t.as ≫ e.inv)
    (e.hom ≫ B.π t.as) (by
      rw [assoc, Iso.inv_hom_id_assoc]
      exact bicone_ι_π_self B _)
  change (j ≫ f ≫ e.hom) ≫ B.π t.as = 0 ≫ B.π t.as
  simpa only [assoc, zero_comp] using
    kill_to_projective_simple hp (f ≫ e.hom ≫ B.π t.as) j hj

private theorem exists_projective_cover [EnoughProjectives D]
    (r : D → ℕ)
    (hr : ∀ {X Y : D} (f : X ⟶ Y) [Mono f], ¬ IsIso f → r X < r Y)
    (he : ∀ {X : D} (f : X ⟶ X) [Epi f], IsIso f)
    (M : D) : ∃ (P : D) (p : P ⟶ M), IsProjectiveCover p := by
  classical
  obtain ⟨pres⟩ := (EnoughProjectives.presentation M : Nonempty (ProjectivePresentation M))
  let good (n : ℕ) := ∃ (Q : D) (q : Q ⟶ M), Projective Q ∧ Epi q ∧ r Q = n
  have hex : ∃ n, good n := ⟨r pres.p, pres.p, pres.f, pres.projective, pres.epi, rfl⟩
  obtain ⟨P, p, hp, hep, hrp⟩ := Nat.find_spec hex
  letI : Projective P := hp
  letI : Epi p := hep
  refine ⟨P, p, cover_of_fixed_endo p ?_⟩
  intro e h
  by_contra hne
  let sz (n : ℕ) := r (image (End.of e ^ (n + 1)))
  have hz : ∃ i, ∃ n : ℕ, sz n = i := ⟨sz 0, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec hz
  let en : P ⟶ P := End.of e ^ (n + 1)
  have hen : en ≫ p = p := by
    suffices ∀ m : ℕ, (End.of e ^ m) ≫ p = p from this _
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', End.mul_def, assoc, h, ih]
  let m : image (en ≫ en) ⟶ image en := image.preComp _ _
  haveI : Mono m := mono_of_mono_fac (image.preComp_ι _ _)
  have hlen : r (image en) ≤ r (image (en ≫ en)) := by
    rw [show r (image en) = Nat.find hz from hn]
    apply Nat.find_min'
    refine ⟨n + (n + 1), ?_⟩
    unfold sz
    rw [show n + (n + 1) + 1 = (n + 1) + (n + 1) by omega]
    rw [pow_add]
    rfl
  haveI : IsIso m := by
    by_contra hn
    exact (Nat.not_lt_of_ge hlen) (hr m hn)
  let d := image.ι en ≫ factorThruImage en
  have hd : factorThruImage en ≫ d = factorThruImage (en ≫ en) ≫ m := by
    rw [show factorThruImage en ≫ d = en ≫ factorThruImage en by simp [d, ← assoc]]
    exact (image.factorThruImage_preComp _ _).symm
  haveI : Epi (factorThruImage en ≫ d) := hd.symm ▸ (epi_comp _ m)
  haveI : Epi d := epi_of_epi (factorThruImage en) d
  haveI : IsIso d := he d
  letI : Projective (image en) := projective_of_retract (image.ι en)
    (factorThruImage en ≫ inv d) (by simp [← assoc, d])
  let q := image.ι en ≫ p
  have hq : factorThruImage en ≫ q = p := by simpa [q, ← assoc] using hen
  haveI : Epi (factorThruImage en ≫ q) := hq.symm ▸ inferInstance
  haveI : Epi q := epi_of_epi (factorThruImage en) q
  have hmin : r P ≤ r (image en) := by
    rw [hrp]
    exact Nat.find_min' hex ⟨_, q, inferInstance, inferInstance, rfl⟩
  haveI : IsIso (image.ι en) := by
    by_contra hn
    exact (Nat.not_lt_of_ge hmin) (hr _ hn)
  haveI : Epi en := by
    rw [← image.fac en]
    infer_instance
  haveI : Epi ((End.of e ^ n) ≫ e) := by
    change Epi (End.of e * End.of e ^ n)
    rw [← pow_succ']
    exact ‹Epi en›
  haveI : Epi e := epi_of_epi (End.of e ^ n) e
  exact hne (he e)

private theorem exists_simple_quotient (r : D → ℕ)
    (hr : ∀ {X Y : D} (f : X ⟶ Y) [Epi f], ¬ IsIso f → r Y < r X)
    {X : D} (hX : ¬ IsZero X) : ∃ (S : D) (p : X ⟶ S), Epi p ∧ Simple S := by
  classical
  let good (n : ℕ) := ∃ (S : D) (p : X ⟶ S), Epi p ∧ ¬ IsZero S ∧ r S = n
  have hex : ∃ n, good n := ⟨r X, X, 𝟙 X, inferInstance, hX, rfl⟩
  obtain ⟨S, p, hep, hS, hrs⟩ := Nat.find_spec hex
  letI : Epi p := hep
  refine ⟨S, p, hep, simple_of_cosimple S ?_⟩
  intro Z q hq
  constructor
  · intro hi he
    haveI : IsIso q := hi
    apply hS
    apply (IsZero.iff_id_eq_zero _).2
    calc
      _ = q ≫ inv q := (IsIso.hom_inv_id q).symm
      _ = 0 := congrArg (· ≫ inv q) he |>.trans zero_comp
  · intro hn
    by_contra hni
    have hz : ¬ IsZero Z := fun hz => hn (hz.eq_of_tgt _ _)
    have hm := Nat.find_min' hex (show good (r Z) from ⟨Z, p ≫ q, inferInstance, hz, rfl⟩)
    exact (Nat.not_lt_of_ge (hrs ▸ hm)) (hr q hni)

private theorem cover_kills_to_simple {P M S T : D} {p : P ⟶ M}
    (hp : IsProjectiveCover p) (f : P ⟶ S) [Simple S] (j : T ⟶ P)
    (hj : j ≫ p = 0) : j ≫ f = 0 := by
  by_contra h
  haveI : Epi (j ≫ f) := epi_of_nonzero_to_simple h
  haveI : Epi f := epi_of_epi j f
  haveI : Epi (kernel.ι f ≫ p) := Preadditive.epi_of_cancel_zero _ (fun g hg => by
    have hfg : kernel.ι f ≫ p ≫ g = 0 := by simpa only [assoc] using hg
    let t := Abelian.epiDesc f (p ≫ g) hfg
    have ht : f ≫ t = p ≫ g := Abelian.comp_epiDesc _ _ _
    have hz : (j ≫ f) ≫ t = 0 := by rw [assoc, ht, ← assoc, hj, zero_comp]
    haveI : Epi p := hp.2.1
    apply zero_of_epi_comp p
    rw [← ht, zero_of_epi_comp (j ≫ f) hz, comp_zero])
  haveI : Epi (kernel.ι f) := hp.2.2 _ _ inferInstance
  exact h (by rw [zero_of_epi_comp (kernel.ι f) (kernel.condition f), comp_zero])

private theorem cover_of_kills_to_simple {P M : D} (p : P ⟶ M) [Projective P] [Epi p]
    (hquot : ∀ {X : D}, ¬ IsZero X → ∃ (S : D) (q : X ⟶ S), Epi q ∧ Simple S)
    (hk : ∀ (S : D) [Simple S] (f : P ⟶ S), kernel.ι p ≫ f = 0) :
    IsProjectiveCover p := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro T e he
  haveI : Epi (e ≫ p) := he
  apply Preadditive.epi_of_cokernel_zero
  by_contra hz
  have hc : ¬ IsZero (cokernel e) := fun t => hz (t.eq_of_tgt _ _)
  obtain ⟨S, q, hq, hs⟩ := hquot hc
  letI : Epi q := hq
  letI : Simple S := hs
  let f := cokernel.π e ≫ q
  let g := Abelian.epiDesc p f (hk S f)
  have hg : p ≫ g = f := Abelian.comp_epiDesc _ _ _
  have hg0 : g = 0 := zero_of_epi_comp (e ≫ p) (by rw [assoc, hg]; simp [f])
  have hf : f = 0 := by rw [← hg, hg0, comp_zero]
  exact id_nonzero S (zero_of_epi_comp f (by simpa only [comp_id, comp_zero] using hf))

private theorem cover_bicone_map {I : Type*} [Fintype I]
    {P M : I → D} {BP : Bicone P} {BM : Bicone M}
    (hP : BP.IsBilimit) (hM : BM.IsBilimit)
    {p : ∀ i, P i ⟶ M i} (hp : ∀ i, IsProjectiveCover (p i))
    (hquot : ∀ {X : D}, ¬ IsZero X → ∃ (S : D) (q : X ⟶ S), Epi q ∧ Simple S)
    (f : BP.pt ⟶ BM.pt) (hf : ∀ i, BP.ι i ≫ f = p i ≫ BM.ι i) :
    IsProjectiveCover f := by
  haveI : Projective BP.pt := projective_bicone hP (fun i => (hp i).1)
  haveI : ∀ i, Epi (p i) := fun i => (hp i).2.1
  haveI : Epi f := ⟨fun g h he => hM.isColimit.hom_ext (fun i => (cancel_epi (p i.as)).mp (by
    change p i.as ≫ BM.ι i.as ≫ g = p i.as ≫ BM.ι i.as ≫ h
    simpa only [← assoc, hf] using congrArg (BP.ι i.as ≫ ·) he))⟩
  apply cover_of_kills_to_simple f hquot
  intro S _ q
  have hproj (i : I) : f ≫ BM.π i = BP.π i ≫ p i := by
    classical
    apply hP.isColimit.hom_ext
    intro j
    change BP.ι j.as ≫ f ≫ BM.π i = BP.ι j.as ≫ BP.π i ≫ p i
    by_cases h : j.as = i
    · subst i
      rw [← assoc, hf, assoc, bicone_ι_π_self, comp_id, ← assoc, bicone_ι_π_self, id_comp]
    · rw [← assoc, hf, assoc, bicone_ι_π_ne _ h, comp_zero, ← assoc,
        bicone_ι_π_ne _ h, zero_comp]
  have hk (i : I) : (kernel.ι f ≫ BP.π i) ≫ p i = 0 := by simp [assoc, ← hproj]
  have htotal := IsBilimit.total hP
  calc
    _ = kernel.ι f ≫ (∑ i, BP.π i ≫ BP.ι i) ≫ q := by rw [htotal, id_comp]
    _ = 0 := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, assoc]
      exact Finset.sum_eq_zero fun i _ => by
        simpa only [assoc] using cover_kills_to_simple (hp i) (BP.ι i ≫ q)
          (kernel.ι f ≫ BP.π i) (hk i)

private theorem semisimple_of_projectives (r : D → ℕ)
    (hr : ∀ {X Y : D} (f : X ⟶ Y) [Mono f], ¬ IsIso f → r X < r Y)
    (hquot : ∀ {X : D}, ¬ IsZero X → ∃ (S : D) (q : X ⟶ S), Epi q ∧ Simple S)
    (hproj : ∀ X : D, Projective X) (X : D) : SemisimpleObject X := by
  classical
  induction X using (measure r).wf.induction with
  | h X ih =>
    by_cases hz : IsZero X
    · let T : Fin 0 → D := Fin.elim0
      let B : Bicone T := { pt := X, π := fun i => i.elim0, ι := fun i => i.elim0, ι_π := fun i => i.elim0 }
      exact ⟨0, T, (fun i => i.elim0), B, ⟨isBilimitOfTotal B (by
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        exact (hz.eq_of_src _ _))⟩, ⟨Iso.refl _⟩⟩
    obtain ⟨S, p, hp, hs⟩ := hquot hz
    letI : Epi p := hp
    letI : Projective S := hproj S
    letI : IsSplitEpi p := IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 S) p, Projective.factorThru_comp _ _⟩
    have hni : ¬ IsIso (kernel.ι p) := by
      intro hi
      haveI : Epi (kernel.ι p) := by infer_instance
      letI : Simple S := hs
      exact id_nonzero S (zero_of_epi_comp p (by
        simpa only [comp_id] using zero_of_epi_comp (kernel.ι p) (kernel.condition p)))
    obtain ⟨n, T, ht, B, ⟨hB⟩, ⟨e⟩⟩ :=
      ih (kernel p) (hr (kernel.ι p) hni)
    let K := binaryBiconeOfIsSplitEpiOfKernel (kernelIsKernel p)
    have hK : K.IsBilimit := isBilimitBinaryBiconeOfIsSplitEpiOfKernel (kernelIsKernel p)
    let U : Fin (n + 1) → D := Fin.cons S T
    let Cb : Bicone U :=
      { pt := X
        π := Fin.cases (motive := fun i => X ⟶ U i) K.snd (fun i => K.fst ≫ e.hom ≫ B.π i)
        ι := Fin.cases (motive := fun i => U i ⟶ X) K.inr (fun i => B.ι i ≫ e.inv ≫ K.inl)
        ι_π := by
          intro i j
          refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
          · change K.inr ≫ K.snd = _
            rw [dif_pos rfl, eqToHom_refl]
            exact K.inr_snd
          · change K.inr ≫ K.fst ≫ e.hom ≫ B.π j = _
            rw [reassoc_of% K.inr_fst, zero_comp, dif_neg (Fin.succ_ne_zero j).symm]
            <;> rfl
          · change (B.ι i ≫ e.inv ≫ K.inl) ≫ K.snd = _
            rw [assoc, assoc, K.inl_snd, comp_zero, comp_zero, dif_neg (Fin.succ_ne_zero i)]
            <;> rfl
          · change (B.ι i ≫ e.inv ≫ K.inl) ≫ K.fst ≫ e.hom ≫ B.π j = _
            rw [assoc, assoc, reassoc_of% K.inl_fst, Iso.inv_hom_id_assoc, B.ι_π]
            by_cases h : i = j
            · subst j; simp [U] <;> rfl
            · simp [h] <;> rfl }
    refine ⟨n + 1, U, Fin.cases (motive := fun i => Simple (U i)) hs ht, Cb, ⟨isBilimitOfTotal Cb ?_⟩, ⟨Iso.refl _⟩⟩
    rw [Fin.sum_univ_succ]
    change K.snd ≫ K.inr + (∑ i, (K.fst ≫ e.hom ≫ B.π i) ≫ B.ι i ≫ e.inv ≫ K.inl) = _
    have hsumm (i : Fin n) :
        (K.fst ≫ e.hom ≫ B.π i) ≫ B.ι i ≫ e.inv ≫ K.inl =
        (K.fst ≫ e.hom) ≫ (B.π i ≫ B.ι i) ≫ (e.inv ≫ K.inl) := by simp only [assoc]
    simp_rw [hsumm]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hB, id_comp]
    change _ = 𝟙 X
    rw [assoc, Iso.hom_inv_id_assoc, add_comm]
    exact IsBilimit.binary_total hK

end General

end OMA.Mo481407


namespace OMA.Mo481407
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category OMA.S_mo_481407
open MonoidalCategory
open scoped BigOperators

universe u v w
noncomputable section

private instance finiteBiproductsOfAbelian {D : Type u} [Category.{v} D] [Abelian D] :
    HasFiniteBiproducts D := Abelian.hasFiniteBiproducts

section SimpleClasses

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

private def simpleIsoSetoid : Setoid {X : C // Simple X} where
  r X Y := Nonempty (X.val ≅ Y.val)
  iseqv := ⟨fun X => ⟨Iso.refl X.val⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

private abbrev SimpleClass := Quotient (simpleIsoSetoid C)

private abbrev simpleRep (i : SimpleClass C) : C := i.out.val

private instance simpleRep_simple (i : SimpleClass C) : Simple (simpleRep C i) := i.out.property

private theorem simpleRep_iso (X : C) (hX : Simple X) :
    ∃ i : SimpleClass C, Nonempty (X ≅ simpleRep C i) := by
  let i : SimpleClass C := Quotient.mk _ ⟨X, hX⟩
  exact ⟨i, Quotient.exact (Quotient.out_eq i).symm⟩

private theorem simpleRep_distinct {i j : SimpleClass C} (e : simpleRep C i ≅ simpleRep C j) : i = j := by
  calc
    i = Quotient.mk _ i.out := (Quotient.out_eq i).symm
    _ = Quotient.mk _ j.out := Quotient.sound (s := simpleIsoSetoid C) ⟨e⟩
    _ = j := Quotient.out_eq j

private theorem finite_simpleClass (h : ∃ n : ℕ, ∃ S : Fin n → C, (∀ i, Simple (S i)) ∧
    ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) : Finite (SimpleClass C) := by
  obtain ⟨n, S, hS, hC⟩ := h
  let f (i : Fin n) : SimpleClass C := Quotient.mk _ ⟨S i, hS i⟩
  apply Finite.of_surjective f
  intro i
  obtain ⟨j, ⟨e⟩⟩ := hC i.out.val i.out.property
  exact ⟨j, (Quotient.sound (s := simpleIsoSetoid C) ⟨e.symm⟩).trans (Quotient.out_eq i)⟩

end SimpleClasses

section Dimensions

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
variable [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

private theorem finrank_hom_iso (T : C) {X Y : C} (e : X ≅ Y) :
    Module.finrank k (T ⟶ X) = Module.finrank k (T ⟶ Y) := (Linear.homCongr k (Iso.refl T) e).finrank_eq

private theorem finrank_hom_bicone {I : Type*} [Fintype I] {S : I → C} (B : Bicone S)
    (hB : B.IsBilimit) (T : C) :
    Module.finrank k (T ⟶ B.pt) = ∑ j, Module.finrank k (T ⟶ S j) := by
  let e : (T ⟶ B.pt) ≃ₗ[k] (∀ j, T ⟶ S j) :=
    { toFun := fun f j => f ≫ B.π j
      invFun := fun f => hB.isLimit.lift (Fan.mk T f)
      left_inv := fun f => hB.isLimit.hom_ext (fun j => hB.isLimit.fac (Fan.mk T _) j)
      right_inv := fun f => funext fun j => hB.isLimit.fac (Fan.mk T _) ⟨j⟩
      map_add' := fun f g => funext fun j => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c f => funext fun j => Linear.smul_comp _ _ _ _ _ _ }
  exact e.finrank_eq.trans (Module.finrank_pi_fintype k)

private theorem simple_generator [Finite (SimpleClass C)] (h : ∀ X : C, SemisimpleObject X)
    {X Y : C} (g : X ⟶ Y) (hg : ∀ f : (⨁ simpleRep C) ⟶ X, f ≫ g = 0) :
    g = 0 := by
  obtain ⟨n, S, hS, B, ⟨hB⟩, ⟨e⟩⟩ := h X
  rw [← cancel_epi e.inv, comp_zero]
  apply hB.isColimit.hom_ext
  intro j
  change B.ι j.as ≫ e.inv ≫ g = B.ι j.as ≫ 0
  obtain ⟨i, ⟨q⟩⟩ := simpleRep_iso C _ (hS j.as)
  have hq := hg (biproduct.π (simpleRep C) i ≫ q.inv ≫ B.ι j.as ≫ e.inv)
  simpa [assoc] using congrArg (fun t => (q.hom ≫ biproduct.ι (simpleRep C) i) ≫ t) hq

private theorem length_strict_mono [Finite (SimpleClass C)] (h : ∀ X : C, SemisimpleObject X)
    {X Y : C} (f : X ⟶ Y) [Mono f] (hf : ¬ IsIso f) :
    Module.finrank k ((⨁ simpleRep C) ⟶ X) < Module.finrank k ((⨁ simpleRep C) ⟶ Y) := by
  let G := ⨁ simpleRep C
  let L := Linear.rightComp k G f
  have hL : Function.Injective L := fun a b eq => (cancel_mono f).mp eq
  have hs : ¬ Function.Surjective L := by
    intro hs
    haveI : Epi f := Preadditive.epi_of_cancel_zero f (fun g hg => by
      apply simple_generator h g
      intro b
      obtain ⟨a, (hab : a ≫ f = b)⟩ := hs b
      rw [← hab, assoc, hg, comp_zero])
    exact hf (isIso_of_mono_of_epi f)
  have hle := L.finrank_le_finrank_of_injective hL
  exact lt_of_le_of_ne hle (fun he => hs ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).1 hL))

private theorem length_strict_epi [Finite (SimpleClass C)] (h : ∀ X : C, SemisimpleObject X)
    (pG : Projective (⨁ simpleRep C))
    {X Y : C} (f : X ⟶ Y) [Epi f] (hf : ¬ IsIso f) :
    Module.finrank k ((⨁ simpleRep C) ⟶ Y) < Module.finrank k ((⨁ simpleRep C) ⟶ X) := by
  let G := ⨁ simpleRep C
  let L := Linear.rightComp k G f
  haveI : Projective G := pG
  have hL : Function.Surjective L := fun b => Projective.factors b f
  have hi : ¬ Function.Injective L := by
    intro hinj
    haveI : Mono f := Preadditive.mono_of_cancel_zero f (fun g hg => by
      apply simple_generator h g
      intro b
      apply hinj
      change (b ≫ g) ≫ f = 0 ≫ f
      simp [assoc, hg])
    exact hf (isIso_of_mono_of_epi f)
  have hle := L.finrank_le_finrank_of_surjective hL
  exact lt_of_le_of_ne hle (fun he => hi ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he.symm).2 hL))

private theorem dimension_expansion [IsAlgClosed k] [Fintype (SimpleClass C)]
    (h : ∀ X : C, SemisimpleObject X) (d : C → ℤ)
    (hi : ∀ {X Y}, (X ≅ Y) → d X = d Y)
    (hb : ∀ {n : ℕ} {S : Fin n → C} (B : Bicone S), B.IsBilimit → d B.pt = ∑ j, d (S j))
    (X : C) : d X = ∑ j, (Module.finrank k (simpleRep C j ⟶ X) : ℤ) * d (simpleRep C j) := by
  classical
  obtain ⟨n, S, hS, B, ⟨hB⟩, ⟨e⟩⟩ := h X
  letI : ∀ j, Simple (S j) := hS
  rw [hi e, hb B hB]
  conv_rhs =>
    enter [2, j, 1, 1]
    rw [finrank_hom_iso k _ e, finrank_hom_bicone k B hB]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨i, ⟨q⟩⟩ := simpleRep_iso C (S j) (hS j)
  rw [hi q]
  symm
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro a _ ha
    rw [(finrank_hom_simple_simple_eq_zero_iff k (simpleRep C a) (S j)).2
      ⟨fun p => ha (simpleRep_distinct C (p.trans q))⟩, Nat.cast_zero, zero_mul]
  · simp
  · rw [(finrank_hom_simple_simple_eq_one_iff k _ _).2 ⟨q.symm⟩]
    simp

private theorem exists_nonzero_to_generator [Fintype (SimpleClass C)] (h : ∀ X : C, SemisimpleObject X)
    {X : C} (hx : ¬ IsZero X) : ∃ f : X ⟶ ⨁ simpleRep C, f ≠ 0 := by
  obtain ⟨n, S, hS, B, ⟨hB⟩, ⟨e⟩⟩ := h X
  have hπ : ∃ j, B.π j ≠ 0 := by
    by_contra! hn
    apply hx
    rw [IsZero.iff_id_eq_zero, ← e.hom_inv_id, ← id_comp e.inv, ← IsBilimit.total hB]
    simp [hn]
  obtain ⟨j, hj⟩ := hπ
  obtain ⟨i, ⟨q⟩⟩ := simpleRep_iso C (S j) (hS j)
  refine ⟨e.hom ≫ B.π j ≫ q.hom ≫ biproduct.ι (simpleRep C) i, ?_⟩
  intro hz
  apply hj
  have h := congrArg (fun f => e.inv ≫ f ≫ biproduct.π (simpleRep C) i ≫ q.inv) hz
  simpa [assoc] using h

private theorem positive_matrix [Fintype (SimpleClass C)] [MonoidalCategory C] [MonoidalPreadditive C]
    [RigidCategory C] [Simple (𝟙_ C)] (h : ∀ X : C, SemisimpleObject X)
    (i j : SimpleClass C) :
    0 < Module.finrank k (simpleRep C i ⟶ (⨁ simpleRep C) ⊗ simpleRep C j) := by
  let X := simpleRep C i
  let Y := simpleRep C j
  let Z := HasLeftDual.leftDual (Y := Y)
  haveI : Simple Y := simpleRep_simple C j
  haveI : Simple X := simpleRep_simple C i
  haveI : ExactPairing Z Y := inferInstanceAs (ExactPairing (HasLeftDual.leftDual (Y := Y)) Y)
  let η := ExactPairing.coevaluation Z Y
  have hn : η ≠ 0 := by
    intro hv
    have he := ExactPairing.coevaluation_evaluation Z Y
    rw [show ExactPairing.coevaluation Z Y = 0 from hv] at he
    have hi : IsIso ((ρ_ Y).hom ≫ (λ_ Y).inv) := inferInstance
    have hzero : (ρ_ Y).hom ≫ (λ_ Y).inv = 0 := by simpa using he.symm
    exact id_nonzero Y (by
      simpa using congrArg (fun f => (ρ_ Y).inv ≫ f ≫ (λ_ Y).hom) hzero)
  haveI : Mono η := mono_of_nonzero_from_simple hn
  haveI : (tensorLeft X).IsRightAdjoint :=
    ⟨_, ⟨tensorLeftAdjunction X (HasRightDual.rightDual (X := X))⟩⟩
  haveI : Mono (X ◁ η) := Functor.map_mono (tensorLeft X) η
  have hXZ : ¬ IsZero (X ⊗ Z) := by
    intro hz
    haveI : Mono ((ρ_ X).inv ≫ X ◁ η) := mono_comp _ _
    have ht : (ρ_ X).inv ≫ X ◁ η = 0 := by
      have h0 : (𝟙 (X ⊗ Z)) ▷ Y = 0 := by rw [(IsZero.iff_id_eq_zero _).mp hz, MonoidalPreadditive.zero_whiskerRight]
      have h1 : 𝟙 ((X ⊗ Z) ⊗ Y) = 0 := (id_whiskerRight _ _).symm.trans h0
      have hz' : IsZero ((X ⊗ Z) ⊗ Y) := (IsZero.iff_id_eq_zero _).mpr h1
      have hzero : ((ρ_ X).inv ≫ X ◁ η) ≫ (α_ X Z Y).inv = 0 := hz'.eq_of_tgt _ _
      exact zero_of_comp_mono _ hzero
    have hw : 𝟙 X ≫ ((ρ_ X).inv ≫ X ◁ η) = 0 := by simpa only [id_comp] using ht
    exact id_nonzero X (zero_of_comp_mono _ hw)
  obtain ⟨f, hf⟩ := exists_nonzero_to_generator h hXZ
  let e := (tensorRightAdjunction Z Y).homAddEquiv X (⨁ simpleRep C)
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  exact ⟨e f, fun he => hf (e.injective (he.trans e.map_zero.symm))⟩

end Dimensions
end
end OMA.Mo481407

namespace OMA.Mo481407

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category OMA.S_mo_481407
open MonoidalCategory
open scoped BigOperators MonObj
universe u v w
noncomputable section

private def bilimit_map_additive {C : Type u} {D : Type*} [Category.{v} C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] {I : Type*} [Fintype I]
    {S : I → C} {B : Bicone S} (h : B.IsBilimit) : (F.mapBicone B).IsBilimit := by
  apply isBilimitOfTotal
  change (∑ j, F.map (B.π j) ≫ F.map (B.ι j)) = 𝟙 _
  simp only [← Functor.map_comp, ← Functor.map_sum, IsBilimit.total h]
  exact F.map_id _

section Fusion

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
variable (A : C) [MonObj A]
variable [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Fintype (SimpleClass C)]

private abbrev moduleLength (M : RightModule A) :=
  Module.finrank k ((⨁ simpleRep C) ⟶ (forgetR A).obj M)

private theorem moduleLength_strict_mono (h : ∀ X : C, SemisimpleObject X)
    {X Y : RightModule A} (f : X ⟶ Y) [Mono f] (hf : ¬ IsIso f) :
    moduleLength (k := k) A X < moduleLength (k := k) A Y :=
  length_strict_mono k h ((forgetR A).map f) (fun hi => by
    letI := hi
    exact hf (isIso_of_reflects_iso f (forgetR A)))

private theorem moduleLength_strict_epi (h : ∀ X : C, SemisimpleObject X)
    {X Y : RightModule A} (f : X ⟶ Y) [Epi f] (hf : ¬ IsIso f) :
    moduleLength (k := k) A Y < moduleLength (k := k) A X :=
  length_strict_epi k h (semisimple_to_projective h _) ((forgetR A).map f) (fun hi => by
    letI := hi
    exact hf (isIso_of_reflects_iso f (forgetR A)))

private theorem module_enough_projectives (h : ∀ X : C, SemisimpleObject X) :
    EnoughProjectives (RightModule A) where
  presentation M := by
    letI : Projective ((forgetR A ⋙ freeR A).obj M) :=
      (freeAdj A).map_projective _ (semisimple_to_projective h _)
    exact ⟨⟨_, (freeAdj A).counit.app M⟩⟩

include k in
private theorem module_cover_exists (h : ∀ X : C, SemisimpleObject X) (M : RightModule A) :
    ∃ (P : RightModule A) (p : P ⟶ M), IsProjectiveCover p := by
  letI := module_enough_projectives A h
  exact exists_projective_cover (moduleLength (k := k) A)
    (fun f _ hf => moduleLength_strict_mono (k := k) A h f hf)
    (fun f _ => by
      by_contra hf
      exact (Nat.lt_irrefl _) (moduleLength_strict_epi (k := k) A h f hf)) M

private theorem regular_projective (h : ∀ X : C, SemisimpleObject X) :
    Projective (regularRightModule A) :=
  Projective.of_iso (regularIso A) ((freeAdj A).map_projective _ (semisimple_to_projective h _))

private theorem tensorAction_projective (X : C) (P : RightModule A) (hp : Projective P) :
    Projective ((tensorAction X).obj P) :=
  (tensorActionAdj (A := A) (HasLeftDual.leftDual (Y := X)) X).map_projective P hp

private theorem covers_preserved [IsAlgClosed k] [Simple (𝟙_ C)] (h : ∀ X : C, SemisimpleObject X)
    (X : C) {P M : RightModule A} (p : P ⟶ M) (hp : IsProjectiveCover p) :
    IsProjectiveCover ((tensorAction X).map p) := by
  classical
  let D := RightModule A
  letI : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
  let I := SimpleClass C
  let S := simpleRep C
  let G := ⨁ S
  let F (Y : C) := tensorAction (A := A) Y
  let d (i : I) (Y : C) : ℤ := Module.finrank k (S i ⟶ Y)
  let hquot {Q : D} := exists_simple_quotient (moduleLength (k := k) A)
    (fun f _ hf => moduleLength_strict_epi (k := k) A h f hf) (X := Q)
  let Q (V : D) : D := Classical.choose (module_cover_exists (k := k) A h V)
  let q (V : D) : Q V ⟶ V := Classical.choose (Classical.choose_spec (module_cover_exists (k := k) A h V))
  have hq (V : D) : IsProjectiveCover (q V) :=
    Classical.choose_spec (Classical.choose_spec (module_cover_exists (k := k) A h V))
  let r (i : I) (V : D) : ℤ := d i ((forgetR A).obj (Q V))
  have rd {V W : D} (i : I) (g : V ⟶ W) [Mono g] :
      d i ((forgetR A).obj V) ≤ d i ((forgetR A).obj W) := by
    dsimp only [d]
    exact_mod_cast (Linear.rightComp k (S i) ((forgetR A).map g)).finrank_le_finrank_of_injective
      (fun _ _ eq => (cancel_mono ((forgetR A).map g)).mp eq)
  have rquot {L V : D} (t : L ⟶ V) (ht : IsProjectiveCover t) (i : I) :
      r i V = d i ((forgetR A).obj L) := by
    haveI : Epi t := ht.2.1
    haveI : Projective L := ht.1
    haveI : Epi (q V) := (hq V).2.1
    haveI : Projective (Q V) := (hq V).1
    obtain ⟨a, b, _, _, hab⟩ := cover_comparison (hq V) t
    obtain ⟨c, e, _, _, hce⟩ := cover_comparison ht (q V)
    haveI : Mono a := mono_of_mono_fac hab
    haveI : Mono c := mono_of_mono_fac hce
    exact le_antisymm (rd i a) (rd i c)
  have ri {V W : D} (e : V ≅ W) (i : I) : r i V = r i W :=
    (rquot (q V ≫ e.hom) (cover_codomain (hq V) e) i).symm
  have rb {J : Type} [Fintype J] {V : J → D} {B : Bicone V} (hB : B.IsBilimit) (i : I) :
      r i B.pt = ∑ j, r i (V j) := by
    let U (j : J) := Q (V j)
    let E := biproduct.bicone U
    let t : E.pt ⟶ B.pt := biproduct.desc (fun j => q (V j) ≫ B.ι j)
    have ht := cover_bicone_map (biproduct.isBilimit U) hB (fun j => hq (V j)) hquot t
      (by intro j; exact biproduct.ι_desc _ _)
    rw [rquot t ht i]
    dsimp only [r, d]
    exact_mod_cast finrank_hom_bicone k ((forgetR A).mapBicone E)
      (bilimit_map_additive (forgetR A) (biproduct.isBilimit U)) (S i)
  have heR (i : I) (V : D) (Y : C) :
      r i ((F Y).obj V) = ∑ j, d j Y * r i ((F (S j)).obj V) :=
    dimension_expansion k h (fun Y => r i ((tensorOnModule V).obj Y))
      (fun e => ri ((tensorOnModule V).mapIso e) i)
      (fun B hB => rb (bilimit_map_additive (tensorOnModule V) hB) i) Y
  have heD (i : I) (Y : C) :
      d i (G ⊗ Y) = ∑ j, d j Y * d i (G ⊗ S j) :=
    dimension_expansion k h (fun Y => d i (G ⊗ Y))
      (fun e => by
        dsimp only [d]
        exact_mod_cast finrank_hom_iso k (S i) ((tensorLeft G).mapIso e))
      (by
        intro n R B hB
        dsimp only [d]
        exact_mod_cast finrank_hom_bicone k ((tensorLeft G).mapBicone B)
          (bilimit_map_additive (tensorLeft G) hB) (S i)) Y
  let N : Matrix I I ℤ := fun i j => d i (G ⊗ S j)
  let T : Matrix I I ℤ := fun i j => r i ((F (S j)).obj M)
  have eqTN (i j : I) :
      (T * N) i j = r i ((F G).obj ((F (S j)).obj M)) := by
    calc
      _ = r i ((F (G ⊗ S j)).obj M) := by
        rw [heR, Matrix.mul_apply]
        exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
      _ = _ := ri (tensorActionAssoc G (S j) M) i
  have eqNT (i j : I) :
      (N * T) i j = d i ((forgetR A).obj ((F G).obj (Q ((F (S j)).obj M)))) := by
    change _ = d i (G ⊗ (forgetR A).obj (Q ((F (S j)).obj M)))
    rw [heD, Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
  have matrix_eq : N * T = T * N := by
    apply commute_of_nonneg_commutator N T
    · intro i j
      dsimp only [N, d]
      exact_mod_cast positive_matrix k h i j
    · intro i j
      rw [eqTN, eqNT]
      let V := (F (S j)).obj M
      haveI : Projective ((F G).obj (Q V)) := tensorAction_projective A G _ (hq V).1
      haveI : Epi (q V) := (hq V).2.1
      obtain ⟨a, b, _, _, hab⟩ := cover_comparison (hq ((F G).obj V)) ((F G).map (q V))
      haveI : Mono a := mono_of_mono_fac hab
      exact rd i a
  obtain ⟨j, ⟨e⟩⟩ := simpleRep_iso C (𝟙_ C) inferInstance
  let eM : (F (S j)).obj M ≅ M := ((tensorOnModule M).mapIso e.symm).trans (tensorActionUnit M)
  let eP : (F (S j)).obj P ≅ P := ((tensorOnModule P).mapIso e.symm).trans (tensorActionUnit P)
  have hG (i : I) : r i ((F G).obj M) = d i ((forgetR A).obj ((F G).obj P)) := by
    calc
      _ = (T * N) i j := by rw [eqTN, ri ((F G).mapIso eM) i]
      _ = (N * T) i j := by rw [matrix_eq]
      _ = d i ((forgetR A).obj ((F G).obj (Q ((F (S j)).obj M)))) := eqNT i j
      _ = _ := by
        change d i (G ⊗ (forgetR A).obj (Q ((F (S j)).obj M))) =
          d i (G ⊗ (forgetR A).obj P)
        rw [heD, heD]
        apply Finset.sum_congr rfl
        intro a _
        rw [show d a ((forgetR A).obj (Q ((F (S j)).obj M))) = r a M from ri eM a,
          rquot p hp a]
  have hGp : IsProjectiveCover ((F G).map p) := by
    haveI : Projective ((F G).obj P) := tensorAction_projective A G P hp.1
    haveI : Epi p := hp.2.1
    obtain ⟨a, b, ha, _, hab⟩ := cover_comparison (hq ((F G).obj M)) ((F G).map p)
    haveI : Mono a := mono_of_mono_fac hab
    let U := (forgetR A).map a
    haveI : Mono U := (forgetR A).map_mono a
    haveI : Epi U := Preadditive.epi_of_cancel_zero U (fun g hg => by
      apply simple_generator h g
      intro v
      apply biproduct.hom_ext' _ _
      intro i
      let L := Linear.rightComp k (S i) U
      have eq : Module.finrank k (S i ⟶ (forgetR A).obj (Q ((F G).obj M))) =
          Module.finrank k (S i ⟶ (forgetR A).obj ((F G).obj P)) := by
        have hEq := hG i
        dsimp only [r, d] at hEq
        exact_mod_cast hEq
      have surj : Function.Surjective L :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp
          (fun x y hxy => (cancel_mono U).mp hxy)
      obtain ⟨x, (hx : x ≫ U = biproduct.ι S i ≫ v)⟩ := surj (biproduct.ι S i ≫ v)
      rw [← assoc, hx.symm, assoc, hg, comp_zero, comp_zero])
    haveI : IsIso U := isIso_of_mono_of_epi U
    haveI : IsIso a := isIso_of_reflects_iso a (forgetR A)
    exact cover_congr (hq ((F G).obj M)) (asIso a) (Iso.refl _) (by simpa using ha)
  have hnatur {Y Z : C} (f : Y ⟶ Z) :
      (tensorOnModule P).map f ≫ (F Z).map p = (F Y).map p ≫ (tensorOnModule M).map f := by
    apply (forgetR A).map_injective
    change (f ▷ P.X.unmop) ≫ Z ◁ p.hom.unmop = Y ◁ p.hom.unmop ≫ f ▷ M.X.unmop
    exact (whisker_exchange _ _).symm
  have hs (i : I) : IsProjectiveCover ((F (S i)).map p) := by
    haveI : Projective ((F (S i)).obj P) := tensorAction_projective A _ P hp.1
    haveI : Epi p := hp.2.1
    apply cover_of_kills_to_simple _ hquot
    intro L _ f
    let t := (F (S i)).map p
    let a : (F (S i)).obj P ⟶ (F G).obj P := (tensorOnModule P).map (biproduct.ι S i)
    let b : (F G).obj P ⟶ (F (S i)).obj P := (tensorOnModule P).map (biproduct.π S i)
    let m : (F (S i)).obj M ⟶ (F G).obj M := (tensorOnModule M).map (biproduct.ι S i)
    have hι : a ≫ (F G).map p = t ≫ m := hnatur (biproduct.ι S i)
    have hzero : (kernel.ι t ≫ a) ≫ (F G).map p = 0 := by
      rw [assoc, hι, ← assoc, kernel.condition t, zero_comp]
    have e := cover_kills_to_simple hGp (b ≫ f) (kernel.ι t ≫ a) hzero
    have hab : a ≫ b = 𝟙 ((F (S i)).obj P) := by
      change (tensorOnModule P).map (biproduct.ι S i) ≫
        (tensorOnModule P).map (biproduct.π S i) = 𝟙 ((tensorOnModule P).obj (S i))
      rw [← Functor.map_comp, biproduct.ι_π_self]
      exact (tensorOnModule P).map_id (S i)
    change kernel.ι t ≫ f = 0
    rwa [assoc, ← assoc a b f, hab, id_comp] at e
  obtain ⟨n, R, hR, B, ⟨hB⟩, ⟨e⟩⟩ := h X
  have hall (i : Fin n) : IsProjectiveCover ((F (R i)).map p) := by
    obtain ⟨j, ⟨e⟩⟩ := simpleRep_iso C (R i) (hR i)
    exact cover_congr (hs j) ((tensorOnModule P).mapIso e.symm) ((tensorOnModule M).mapIso e.symm)
      (hnatur e.inv)
  have coverB := cover_bicone_map (bilimit_map_additive (tensorOnModule P) hB)
    (bilimit_map_additive (tensorOnModule M) hB) hall hquot ((F B.pt).map p) (fun i => hnatur (B.ι i))
  exact cover_congr coverB ((tensorOnModule P).mapIso e.symm) ((tensorOnModule M).mapIso e.symm)
    (hnatur e.inv)

private theorem all_modules_projective [IsAlgClosed k] [Simple (𝟙_ C)]
    (h : ∀ X : C, SemisimpleObject X) (hA : SemisimpleObject (regularRightModule A))
    (M : RightModule A) : Projective M := by
  obtain ⟨P, p, hp⟩ := module_cover_exists (k := k) A h M
  letI : Projective P := hp.1
  letI : Epi p := hp.2.1
  let X := (forgetR A).obj P
  let e := (freeAdj A).counit.app P
  let i := Projective.factorThru (𝟙 P) e
  haveI : Mono i := mono_of_mono_fac (Projective.factorThru_comp (𝟙 P) e)
  let Y := HasRightDual.rightDual (X := X)
  let F := tensorAction (A := A) Y
  let adj := tensorActionAdj (A := A) X Y
  let f : F.obj P ⟶ regularRightModule A :=
    (adj.homEquiv P (regularRightModule A)).symm (i ≫ (tensorActionFree X).inv)
  have hf : F.map (kernel.ι p) ≫ f = 0 := by
    have hp' : IsProjectiveCover (F.map p) := covers_preserved (k := k) A h Y p hp
    letI : Projective (regularRightModule A) := regular_projective A h
    apply kill_to_semisimple_projective hp' f hA (F.map (kernel.ι p))
    simp only [← F.map_comp, kernel.condition, F.map_zero] <;> rfl
  have hzero := congrArg (adj.homEquiv (kernel p) (regularRightModule A)) hf
  rw [adj.homEquiv_naturality_left] at hzero
  have hf' : adj.homEquiv P (regularRightModule A) f = i ≫ (tensorActionFree X).inv :=
    Equiv.apply_symm_apply _ _
  rw [hf'] at hzero
  have hzero' := hzero.trans (adj.homAddEquiv_zero (kernel p) (regularRightModule A))
  have hker : kernel.ι p = 0 := by
    apply zero_of_comp_mono i
    apply zero_of_comp_mono (tensorActionFree X).inv
    exact (assoc _ _ _).trans hzero'
  haveI : Mono p := Preadditive.mono_of_kernel_zero hker
  haveI : IsIso ((forgetR A).map p) := isIso_of_mono_of_epi _
  haveI : IsIso p := isIso_of_reflects_iso p (forgetR A)
  exact Projective.of_iso (asIso p) hp.1

end Fusion
end
end OMA.Mo481407

open CategoryTheory OMA.S_mo_481407 OMA.Mo481407
open CategoryTheory.Limits MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_481407.main := by
  intro k _ _ C _ _ _ _ _ _ _ A _ hC
  constructor
  · intro hA
    letI : Simple (𝟙_ C) := hC.1
    letI : ∀ X Y : C, FiniteDimensional k (X ⟶ Y) := hC.2.1
    letI : Finite (SimpleClass C) := finite_simpleClass C hC.2.2.2
    letI : Fintype (SimpleClass C) := Fintype.ofFinite _
    let h := hC.2.2.1
    refine ⟨⟨rightAbelian A⟩, fun M => ?_⟩
    apply semisimple_of_projectives (moduleLength (k := k) A)
    · exact fun f _ hf => moduleLength_strict_mono (k := k) A h f hf
    · exact exists_simple_quotient (moduleLength (k := k) A)
        (fun f _ hf => moduleLength_strict_epi (k := k) A h f hf)
    · exact all_modules_projective (k := k) A h hA
  · intro h
    exact h.2 _
