import OMAStatements.S_mo_359626

open OMA.S_mo_359626

namespace OMA.P_mo_359626

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe v u w w'

section RigidPreserves

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

lemma tensorLeft_isRightAdjoint (X : C) : (tensorLeft X).IsRightAdjoint :=
  (tensorLeftAdjunction X (HasRightDual.rightDual X)).isRightAdjoint

lemma tensorLeft_isLeftAdjoint (X : C) : (tensorLeft X).IsLeftAdjoint :=
  (tensorLeftAdjunction (HasLeftDual.leftDual X) X).isLeftAdjoint

lemma tensorRight_isRightAdjoint (X : C) : (tensorRight X).IsRightAdjoint :=
  (tensorRightAdjunction (HasLeftDual.leftDual X) X).isRightAdjoint

lemma tensorRight_isLeftAdjoint (X : C) : (tensorRight X).IsLeftAdjoint :=
  (tensorRightAdjunction X (HasRightDual.rightDual X)).isLeftAdjoint

lemma tensorLeft_preservesLimits (X : C) :
    PreservesLimitsOfSize.{w, w'} (tensorLeft X) := by
  have := tensorLeft_isRightAdjoint X
  infer_instance

lemma tensorLeft_preservesColimits (X : C) :
    PreservesColimitsOfSize.{w, w'} (tensorLeft X) := by
  have := tensorLeft_isLeftAdjoint X
  infer_instance

lemma tensorRight_preservesLimits (X : C) :
    PreservesLimitsOfSize.{w, w'} (tensorRight X) := by
  have := tensorRight_isRightAdjoint X
  infer_instance

lemma tensorRight_preservesColimits (X : C) :
    PreservesColimitsOfSize.{w, w'} (tensorRight X) := by
  have := tensorRight_isLeftAdjoint X
  infer_instance

end RigidPreserves

section PreadditiveCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Abelian C]

lemma tensorLeft_additive (X : C) : (tensorLeft X).Additive := by
  have := tensorLeft_isRightAdjoint X
  exact (tensorLeft X).additive_of_preserves_binary_products

lemma tensorRight_additive (X : C) : (tensorRight X).Additive := by
  have := tensorRight_isRightAdjoint X
  exact (tensorRight X).additive_of_preserves_binary_products

lemma whiskerLeft_zero (U : C) {X Y : C} : U ◁ (0 : X ⟶ Y) = 0 := by
  have := tensorLeft_additive U
  exact (tensorLeft U).map_zero X Y

lemma whiskerRight_zero {X Y : C} (U : C) : (0 : X ⟶ Y) ▷ U = 0 := by
  have := tensorRight_additive U
  exact (tensorRight U).map_zero X Y

lemma whiskerLeft_add (U : C) {X Y : C} (f g : X ⟶ Y) :
    U ◁ (f + g) = U ◁ f + U ◁ g := by
  have := tensorLeft_additive U
  exact (tensorLeft U).map_add

lemma whiskerRight_add {X Y : C} (f g : X ⟶ Y) (U : C) :
    (f + g) ▷ U = f ▷ U + g ▷ U := by
  have := tensorRight_additive U
  exact (tensorRight U).map_add

lemma whiskerLeft_neg (U : C) {X Y : C} (f : X ⟶ Y) :
    U ◁ (-f) = -(U ◁ f) := by
  have := tensorLeft_additive U
  exact (tensorLeft U).map_neg

lemma whiskerRight_neg {X Y : C} (f : X ⟶ Y) (U : C) :
    (-f) ▷ U = -(f ▷ U) := by
  have := tensorRight_additive U
  exact (tensorRight U).map_neg

lemma whiskerLeft_sub (U : C) {X Y : C} (f g : X ⟶ Y) :
    U ◁ (f - g) = U ◁ f - U ◁ g := by
  have := tensorLeft_additive U
  exact (tensorLeft U).map_sub

lemma whiskerRight_sub {X Y : C} (f g : X ⟶ Y) (U : C) :
    (f - g) ▷ U = f ▷ U - g ▷ U := by
  have := tensorRight_additive U
  exact (tensorRight U).map_sub

noncomputable def centerHomAddCommGroup (X Y : Center C) : AddCommGroup (X ⟶ Y) := by
  letI : Zero (X ⟶ Y) :=
    ⟨{ f := 0
       comm := fun U => by simp [whiskerRight_zero, whiskerLeft_zero] }⟩
  letI : Add (X ⟶ Y) :=
    ⟨fun g h =>
      { f := g.f + h.f
        comm := fun U => by
          rw [whiskerRight_add, whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
            g.comm U, h.comm U] }⟩
  letI : Neg (X ⟶ Y) :=
    ⟨fun g =>
      { f := -g.f
        comm := fun U => by
          rw [whiskerRight_neg, whiskerLeft_neg, Preadditive.neg_comp, Preadditive.comp_neg,
            g.comm U] }⟩
  letI : Sub (X ⟶ Y) :=
    ⟨fun g h =>
      { f := g.f - h.f
        comm := fun U => by
          rw [whiskerRight_sub, whiskerLeft_sub, Preadditive.sub_comp, Preadditive.comp_sub,
            g.comm U, h.comm U] }⟩
  exact
    { add_assoc := fun a b c => by ext; exact add_assoc a.f b.f c.f
      zero_add := fun a => by ext; exact zero_add a.f
      add_zero := fun a => by ext; exact add_zero a.f
      neg_add_cancel := fun a => by ext; exact neg_add_cancel a.f
      add_comm := fun a b => by ext; exact add_comm a.f b.f
      sub_eq_add_neg := fun a b => by ext; exact sub_eq_add_neg a.f b.f
      nsmul := nsmulRec
      zsmul := zsmulRec }

noncomputable def centerPreadditive : Preadditive (Center C) where
  homGroup := centerHomAddCommGroup
  add_comp _ _ _ f f' g := by
    ext
    exact Preadditive.add_comp _ _ _ f.f f'.f g.f
  comp_add _ _ _ f g g' := by
    ext
    exact Preadditive.comp_add _ _ _ f.f g.f g'.f

end PreadditiveCenter

section LimitsCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
variable {J : Type w} [Category.{w'} J]

noncomputable def halfBraidingNatIso (K : J ⥤ Center C) (U : C) :
    (K ⋙ Center.forget C) ⋙ tensorRight U ≅ (K ⋙ Center.forget C) ⋙ tensorLeft U :=
  NatIso.ofComponents (fun j => (K.obj j).2.β U) (fun g => (K.map g).comm U)

noncomputable def liftLimitCone (K : J ⥤ Center C) (c : Cone (K ⋙ Center.forget C))
    (t : IsLimit c) : LiftsToLimit K (Center.forget C) c t := by
  have hL : ∀ U : C, PreservesLimitsOfSize.{w', w} (tensorLeft U) := tensorLeft_preservesLimits
  have hR : ∀ U : C, PreservesLimitsOfSize.{w', w} (tensorRight U) := tensorRight_preservesLimits
  let tL : ∀ U : C, IsLimit ((tensorLeft U).mapCone c) := fun U => by
    haveI := hL U
    exact isLimitOfPreserves (tensorLeft U) t
  let tR : ∀ U : C, IsLimit ((tensorRight U).mapCone c) := fun U => by
    haveI := hR U
    exact isLimitOfPreserves (tensorRight U) t
  let β : ∀ U : C, c.pt ⊗ U ≅ U ⊗ c.pt := fun U =>
    IsLimit.conePointUniqueUpToIso
      ((IsLimit.postcomposeHomEquiv (halfBraidingNatIso K U) ((tensorRight U).mapCone c)).symm (tR U))
      (tL U)
  have hβ : ∀ (U : C) (j : J),
      (β U).hom ≫ (U ◁ c.π.app j) = (c.π.app j ▷ U) ≫ ((K.obj j).2.β U).hom := fun U j =>
    IsLimit.conePointUniqueUpToIso_hom_comp
      ((IsLimit.postcomposeHomEquiv (halfBraidingNatIso K U) ((tensorRight U).mapCone c)).symm (tR U))
      (tL U) j
  let hb : HalfBraiding c.pt :=
    { β := β
      naturality := fun {U U'} f => by
        apply (tL U').hom_ext
        intro j
        let kj : Σ X : C, HalfBraiding X := K.obj j
        let pj : c.pt ⟶ kj.1 := c.π.app j
        have hβU : (β U).hom ≫ (U ◁ pj) = (pj ▷ U) ≫ (kj.2.β U).hom := hβ U j
        have hβU' : (β U').hom ≫ (U' ◁ pj) = (pj ▷ U') ≫ (kj.2.β U').hom := hβ U' j
        change ((c.pt ◁ f) ≫ (β U').hom) ≫ (U' ◁ pj) =
          ((β U).hom ≫ (f ▷ c.pt)) ≫ (U' ◁ pj)
        calc
          ((c.pt ◁ f) ≫ (β U').hom) ≫ (U' ◁ pj)
              = (c.pt ◁ f) ≫ (pj ▷ U') ≫ (kj.2.β U').hom := by rw [Category.assoc, hβU']
          _ = (pj ▷ U) ≫ (kj.1 ◁ f) ≫ (kj.2.β U').hom := by rw [whisker_exchange_assoc]
          _ = (pj ▷ U) ≫ (kj.2.β U).hom ≫ (f ▷ kj.1) := by rw [HalfBraiding.naturality]
          _ = ((pj ▷ U) ≫ (kj.2.β U).hom) ≫ (f ▷ kj.1) := by rw [Category.assoc]
          _ = ((β U).hom ≫ (U ◁ pj)) ≫ (f ▷ kj.1) := by rw [hβU]
          _ = (β U).hom ≫ (U ◁ pj) ≫ (f ▷ kj.1) := by rw [Category.assoc]
          _ = (β U).hom ≫ (f ▷ c.pt) ≫ (U' ◁ pj) := by rw [whisker_exchange]
          _ = ((β U).hom ≫ (f ▷ c.pt)) ≫ (U' ◁ pj) := by rw [Category.assoc]
      monoidal := fun U U' => by
        apply (tL (U ⊗ U')).hom_ext
        intro j
        let kj : Σ X : C, HalfBraiding X := K.obj j
        let pj : c.pt ⟶ kj.1 := c.π.app j
        have hβU : (β U).hom ≫ (U ◁ pj) = (pj ▷ U) ≫ (kj.2.β U).hom := hβ U j
        have hβU' : (β U').hom ≫ (U' ◁ pj) = (pj ▷ U') ≫ (kj.2.β U').hom := hβ U' j
        have hβUU' : (β (U ⊗ U')).hom ≫ ((U ⊗ U') ◁ pj) =
            (pj ▷ (U ⊗ U')) ≫ (kj.2.β (U ⊗ U')).hom := hβ (U ⊗ U') j
        change (β (U ⊗ U')).hom ≫ ((U ⊗ U') ◁ pj) =
          ((α_ c.pt U U').inv ≫ ((β U).hom ▷ U') ≫ (α_ U c.pt U').hom ≫
            (U ◁ (β U').hom) ≫ (α_ U U' c.pt).inv) ≫ ((U ⊗ U') ◁ pj)
        rw [hβUU', HalfBraiding.monoidal]
        simp only [Category.assoc]
        rw [← associator_inv_naturality_right]
        rw [← whiskerLeft_comp_assoc, hβU', whiskerLeft_comp_assoc]
        rw [← associator_naturality_middle_assoc]
        rw [← comp_whiskerRight_assoc, hβU, comp_whiskerRight_assoc]
        rw [← associator_inv_naturality_left_assoc] }
  let pt : Center C := ⟨c.pt, hb⟩
  let c' : Cone K :=
    { pt := pt
      π :=
        { app := fun j => ⟨c.π.app j, fun U => (hβ U j).symm⟩
          naturality := fun j₁ j₂ g => by
            ext
            exact c.π.naturality g } }
  refine
    { liftedCone := c'
      validLift := Cone.ext (Iso.refl _) (fun j => by dsimp [c']; exact (Category.id_comp _).symm)
      makesLimit :=
        { lift := fun s =>
            let spt : Σ X : C, HalfBraiding X := s.pt
            let m : spt.1 ⟶ c.pt := t.lift ((Center.forget C).mapCone s)
            { f := m
              comm := fun U => by
                apply (tL U).hom_ext
                intro j
                let kj : Σ X : C, HalfBraiding X := K.obj j
                let pj : c.pt ⟶ kj.1 := c.π.app j
                let fj : spt.1 ⟶ kj.1 := (s.π.app j).f
                have hfac : m ≫ pj = fj := t.fac ((Center.forget C).mapCone s) j
                have hβj : (β U).hom ≫ (U ◁ pj) = (pj ▷ U) ≫ (kj.2.β U).hom := hβ U j
                have hcomm : (fj ▷ U) ≫ (kj.2.β U).hom = (spt.2.β U).hom ≫ (U ◁ fj) :=
                  (s.π.app j).comm U
                change ((m ▷ U) ≫ (β U).hom) ≫ (U ◁ pj) =
                  ((spt.2.β U).hom ≫ (U ◁ m)) ≫ (U ◁ pj)
                rw [Category.assoc, hβj, ← comp_whiskerRight_assoc, hfac, hcomm,
                  Category.assoc, ← whiskerLeft_comp, hfac] }
          fac := fun s j => by
            ext
            exact t.fac ((Center.forget C).mapCone s) j
          uniq := fun s m hm => by
            ext
            exact t.uniq ((Center.forget C).mapCone s) m.f (fun j => congrArg Center.Hom.f (hm j)) } }

noncomputable def liftColimitCocone (K : J ⥤ Center C) (c : Cocone (K ⋙ Center.forget C))
    (t : IsColimit c) : LiftsToColimit K (Center.forget C) c t := by
  have hL : ∀ U : C, PreservesColimitsOfSize.{w', w} (tensorLeft U) := tensorLeft_preservesColimits
  have hR : ∀ U : C, PreservesColimitsOfSize.{w', w} (tensorRight U) := tensorRight_preservesColimits
  let tL : ∀ U : C, IsColimit ((tensorLeft U).mapCocone c) := fun U => by
    haveI := hL U
    exact isColimitOfPreserves (tensorLeft U) t
  let tR : ∀ U : C, IsColimit ((tensorRight U).mapCocone c) := fun U => by
    haveI := hR U
    exact isColimitOfPreserves (tensorRight U) t
  let β : ∀ U : C, c.pt ⊗ U ≅ U ⊗ c.pt := fun U =>
    IsColimit.coconePointUniqueUpToIso
      (tR U)
      ((IsColimit.precomposeHomEquiv (halfBraidingNatIso K U) ((tensorLeft U).mapCocone c)).symm (tL U))
  have hβ : ∀ (U : C) (j : J),
      (c.ι.app j ▷ U) ≫ (β U).hom = ((K.obj j).2.β U).hom ≫ (U ◁ c.ι.app j) := fun U j =>
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (tR U)
      ((IsColimit.precomposeHomEquiv (halfBraidingNatIso K U) ((tensorLeft U).mapCocone c)).symm (tL U)) j
  let hb : HalfBraiding c.pt :=
    { β := β
      naturality := fun {U U'} f => by
        apply (tR U).hom_ext
        intro j
        let kj : Σ X : C, HalfBraiding X := K.obj j
        let ij : kj.1 ⟶ c.pt := c.ι.app j
        have hβU : (ij ▷ U) ≫ (β U).hom = (kj.2.β U).hom ≫ (U ◁ ij) := hβ U j
        have hβU' : (ij ▷ U') ≫ (β U').hom = (kj.2.β U').hom ≫ (U' ◁ ij) := hβ U' j
        change (ij ▷ U) ≫ ((c.pt ◁ f) ≫ (β U').hom) =
          (ij ▷ U) ≫ ((β U).hom ≫ (f ▷ c.pt))
        calc
          (ij ▷ U) ≫ ((c.pt ◁ f) ≫ (β U').hom)
              = (kj.1 ◁ f) ≫ (ij ▷ U') ≫ (β U').hom := by rw [← whisker_exchange_assoc]
          _ = (kj.1 ◁ f) ≫ (kj.2.β U').hom ≫ (U' ◁ ij) := by rw [hβU']
          _ = (kj.2.β U).hom ≫ (f ▷ kj.1) ≫ (U' ◁ ij) := by rw [HalfBraiding.naturality_assoc]
          _ = (kj.2.β U).hom ≫ (U ◁ ij) ≫ (f ▷ c.pt) := by rw [← whisker_exchange]
          _ = ((kj.2.β U).hom ≫ (U ◁ ij)) ≫ (f ▷ c.pt) := by rw [Category.assoc]
          _ = ((ij ▷ U) ≫ (β U).hom) ≫ (f ▷ c.pt) := by rw [hβU]
          _ = (ij ▷ U) ≫ ((β U).hom ≫ (f ▷ c.pt)) := by rw [Category.assoc]
      monoidal := fun U U' => by
        apply (tR (U ⊗ U')).hom_ext
        intro j
        let kj : Σ X : C, HalfBraiding X := K.obj j
        let ij : kj.1 ⟶ c.pt := c.ι.app j
        have hβU : (ij ▷ U) ≫ (β U).hom = (kj.2.β U).hom ≫ (U ◁ ij) := hβ U j
        have hβU' : (ij ▷ U') ≫ (β U').hom = (kj.2.β U').hom ≫ (U' ◁ ij) := hβ U' j
        have hβUU' : (ij ▷ (U ⊗ U')) ≫ (β (U ⊗ U')).hom =
            (kj.2.β (U ⊗ U')).hom ≫ ((U ⊗ U') ◁ ij) := hβ (U ⊗ U') j
        change (ij ▷ (U ⊗ U')) ≫ (β (U ⊗ U')).hom =
          (ij ▷ (U ⊗ U')) ≫
            ((α_ c.pt U U').inv ≫ ((β U).hom ▷ U') ≫ (α_ U c.pt U').hom ≫
              (U ◁ (β U').hom) ≫ (α_ U U' c.pt).inv)
        rw [hβUU', HalfBraiding.monoidal]
        simp only [Category.assoc]
        rw [associator_inv_naturality_left_assoc]
        rw [← comp_whiskerRight_assoc, hβU, comp_whiskerRight_assoc]
        rw [associator_naturality_middle_assoc]
        rw [← whiskerLeft_comp_assoc, hβU', whiskerLeft_comp_assoc]
        rw [associator_inv_naturality_right] }
  let pt : Center C := ⟨c.pt, hb⟩
  let c' : Cocone K :=
    { pt := pt
      ι :=
        { app := fun j => ⟨c.ι.app j, fun U => hβ U j⟩
          naturality := fun j₁ j₂ g => by
            ext
            exact c.ι.naturality g } }
  refine
    { liftedCocone := c'
      validLift := Cocone.ext (Iso.refl _) (fun j => by dsimp [c']; exact Category.comp_id _)
      makesColimit :=
        { desc := fun s =>
            let spt : Σ X : C, HalfBraiding X := s.pt
            let m : c.pt ⟶ spt.1 := t.desc ((Center.forget C).mapCocone s)
            { f := m
              comm := fun U => by
                apply (tR U).hom_ext
                intro j
                let kj : Σ X : C, HalfBraiding X := K.obj j
                let ij : kj.1 ⟶ c.pt := c.ι.app j
                let fj : kj.1 ⟶ spt.1 := (s.ι.app j).f
                have hfac : ij ≫ m = fj := t.fac ((Center.forget C).mapCocone s) j
                have hβj : (ij ▷ U) ≫ (β U).hom = (kj.2.β U).hom ≫ (U ◁ ij) := hβ U j
                have hcomm : (fj ▷ U) ≫ (spt.2.β U).hom = (kj.2.β U).hom ≫ (U ◁ fj) :=
                  (s.ι.app j).comm U
                change (ij ▷ U) ≫ ((m ▷ U) ≫ (spt.2.β U).hom) =
                  (ij ▷ U) ≫ ((β U).hom ≫ (U ◁ m))
                rw [← comp_whiskerRight_assoc, hfac, hcomm,
                  ← Category.assoc, hβj, Category.assoc, ← whiskerLeft_comp, hfac] }
          fac := fun s j => by
            ext
            exact t.fac ((Center.forget C).mapCocone s) j
          uniq := fun s m hm => by
            ext
            exact t.uniq ((Center.forget C).mapCocone s) m.f (fun j => congrArg Center.Hom.f (hm j)) } }

noncomputable def forgetCreatesLimitsOfShape :
    CreatesLimitsOfShape J (Center.forget C) where
  CreatesLimit := fun {K} => createsLimitOfReflectsIso (liftLimitCone K)

noncomputable def forgetCreatesColimitsOfShape :
    CreatesColimitsOfShape J (Center.forget C) where
  CreatesColimit := fun {K} => createsColimitOfReflectsIso (liftColimitCocone K)

end LimitsCenter

section AbelianCenter

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Abelian C]

noncomputable def centerAbelian : Abelian (Center C) := by
  letI : Preadditive (Center C) := centerPreadditive
  haveI : (Center.forget C).Additive := { map_add := rfl }
  haveI : CreatesLimitsOfShape WalkingParallelPair (Center.forget C) :=
    forgetCreatesLimitsOfShape
  haveI : CreatesColimitsOfShape WalkingParallelPair (Center.forget C) :=
    forgetCreatesColimitsOfShape
  have : HasLimitsOfShape WalkingParallelPair (Center C) :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (Center.forget C)
  have : HasColimitsOfShape WalkingParallelPair (Center C) :=
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Center.forget C)
  have : HasKernels (Center C) := ⟨fun _ => inferInstance⟩
  have : HasCokernels (Center C) := ⟨fun _ => inferInstance⟩
  have : HasFiniteProducts (Center C) :=
    ⟨fun n =>
      letI : CreatesLimitsOfShape (Discrete (Fin n)) (Center.forget C) :=
        forgetCreatesLimitsOfShape
      hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (Center.forget C)⟩
  have : ∀ {X Y : Center C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    let e := Abelian.PreservesCoimageImageComparison.iso (Center.forget C) f
    have : IsIso ((Center.forget C).map (Abelian.coimageImageComparison f)) :=
      (Arrow.isIso_iff_isIso_of_isIso e.hom).mpr inferInstance
    exact isIso_of_reflects_iso (Abelian.coimageImageComparison f) (Center.forget C)
  exact Abelian.ofCoimageImageComparisonIsIso

end AbelianCenter

end OMA.P_mo_359626

theorem OMA.solution : type_of% @OMA.S_mo_359626.main :=
  fun C _ _ _ _ => ⟨OMA.P_mo_359626.centerAbelian C⟩
